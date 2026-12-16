/*
 * polya_3d_oblate_fast_compact_cuda.cu : standalone CUDA FP64 port of polya_3d_oblate_fast_compact_bench.c
 * (Pass 14). Same certified upper bound on N_D(lambda) for the volume-normalized 3D oblate
 * spheroid: interval Sturm counts on the associated-Legendre tridiagonal (Schur tail) and a
 * piecewise-constant Prufer comparison propagator. See the C99 reference for the mathematics.
 *
 * Rounding map (the C99 reference runs with FE_UPWARD active everywhere):
 *   a+b, a-b, a*b, a/b, sqrt(a)  ->  __dadd_ru, __dsub_ru, __dmul_ru, __ddiv_ru, __dsqrt_ru
 *   dn_add, dn_sub, dn_mul, dn_div (the -((-a) op b) trick) -> __dadd_rd, __dsub_rd, __dmul_rd, __ddiv_rd
 * Each pair is bit-identical to the CPU operation (round-up of the negation equals the negation of
 * round-down), so every directed-rounding step matches the reference exactly. The only operations
 * not bit-matched are the round-to-nearest libm calls sin, cos, atan2: the CUDA math library
 * guarantees <= 2 ulp for each (CUDA C Programming Guide, Table "Double-Precision Mathematical
 * Functions"), glibc <= 1 ulp; both are covered by the 64*DBL_EPSILON absolute pad applied after
 * every call (64 eps >= 2 ulp of any value in [-pi, pi]). So the GPU result is an independently
 * certified upper bound, and agreement with the CPU integer N_ub is checked, not assumed.
 *
 * Contraction: build with --fmad=false (no FMA contraction of the remaining plain expressions; all
 * certified arithmetic uses the intrinsics above, which are never contracted).
 *
 * Parallelism: one thread per (evaluation, m, parity) column. The k loop inside a column is
 * sequential exactly as in the reference (each bisection is bracketed by the previous lower bound),
 * which is what makes integer agreement possible. Batched mode packs many lambda evaluations into
 * one launch to fill the GPU. The m loop runs in blocks of 64 m values per evaluation, summed in
 * the same order and with the same stop rule (first m whose two parities are zero at k = 0; the
 * whole 64-block containing it is still added) as the reference.
 *
 * Build: nvcc -O3 --fmad=false -arch=sm_80 -Xcompiler -frounding-math,-fno-fast-math,-ffp-contract=off \
 *             -o fast_compact_cuda polya_3d_oblate_fast_compact_cuda.cu -lm
 * Usage: fast_compact_cuda <gamma> <R> [slab_factor=4]               (one JSON line, as the reference)
 *        fast_compact_cuda --batch <gamma> <R0> <R1> <n> [slab_factor=4] (n evaluations, R0..R1 linear)
 */
#pragma STDC FENV_ACCESS ON
#include <cuda_runtime.h>
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
    fprintf(stderr, "CUDA %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(4); } } while (0)

__device__ __constant__ double D_PI_LO = 3.141592653589793115997963468544185161590576171875;
__device__ __constant__ double D_PI_UP = 3.141592653589793560087173318606801331043243408203;
#define EPS64 (64.0 * DBL_EPSILON)
#define MB 64

/* ---- directed rounding (bit-identical to the C99 FE_UPWARD helpers) ---- */
__device__ __forceinline__ double up_add(double a, double b) { return __dadd_ru(a, b); }
__device__ __forceinline__ double dn_add(double a, double b) { return __dadd_rd(a, b); }
__device__ __forceinline__ double up_sub(double a, double b) { return __dsub_ru(a, b); }
__device__ __forceinline__ double dn_sub(double a, double b) { return __dsub_rd(a, b); }
__device__ __forceinline__ double up_mul(double a, double b) { return __dmul_ru(a, b); }
__device__ __forceinline__ double dn_mul(double a, double b) { return __dmul_rd(a, b); }
__device__ __forceinline__ double up_div(double a, double b) { return __ddiv_ru(a, b); }
__device__ __forceinline__ double dn_div(double a, double b) { return __ddiv_rd(a, b); }

/* reference: s = sqrt(a) under FE_UPWARD (= __dsqrt_ru), then the same self-verifying loops */
__device__ __forceinline__ double d_up_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = __dsqrt_ru(a);
    while (dn_mul(s, s) < a) s = nextafter(s, (double)INFINITY);
    return s;
}
__device__ __forceinline__ double d_dn_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = __dsqrt_ru(a);
    while (s > 0.0 && up_mul(s, s) > a) s = nextafter(s, 0.0);
    return s;
}

__device__ __forceinline__ void sin_cos_iv(double x, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    double s, c;
    sincos(x, &s, &c); /* round-to-nearest library call, <= 2 ulp each; padded below */
    *s_lo = dn_sub(s, EPS64); *s_hi = up_add(s, EPS64);
    if (*s_lo < -1.0) *s_lo = -1.0;
    if (*s_hi > 1.0) *s_hi = 1.0;
    *c_lo = dn_sub(c, EPS64); *c_hi = up_add(c, EPS64);
    if (*c_lo < -1.0) *c_lo = -1.0;
    if (*c_hi > 1.0) *c_hi = 1.0;
}

__device__ __forceinline__ double atan2_iv_up(double y_lo, double y_hi, double x_lo, double x_hi) {
    (void)x_hi;
    if (y_lo < 0.0) y_lo = 0.0;
    double y_use = (x_lo < 0.0) ? y_lo : y_hi;
    double x_use = x_lo;
    if (y_use <= 0.0) return (x_use >= 0.0) ? 0.0 : D_PI_UP;
    double a = atan2(y_use, x_use);
    double res = up_add(a, up_mul(EPS64, up_add(1.0, D_PI_UP)));
    if (res > D_PI_UP) res = D_PI_UP;
    return res;
}

/* ---- angular: rows held in strided per-thread scratch (row j of thread t at j*T + t) ---- */
typedef struct {
    int N; double tail_lb, e2_last_hi, dmax, emax, ewid;
    double *d_lo; double *e_pt; long long T; /* stride */
} AngMat;

__device__ void ang_mat_build(AngMat *M, int m, int p, double c2_lo, double c2_hi, int N) {
    M->N = N;
    int rN = m + p + 2 * N;
    M->tail_lb = dn_sub(up_mul((double)rN, (double)(rN + 1)), c2_hi);
    double c4_lo = dn_mul(c2_lo, c2_lo), c4_hi = up_mul(c2_hi, c2_hi);
    M->dmax = 0.0; M->emax = 0.0; M->ewid = 0.0;
    for (int j = 0; j < N; j++) {
        int r = m + p + 2 * j;
        double rr = up_mul((double)r, (double)(r + 1));
        double a0_lo = 0.0, a0_hi = 0.0;
        if (r > m) {
            double num = up_mul((double)(r - m), (double)(r + m));
            double den = up_mul((double)(2 * r - 1), (double)(2 * r + 1));
            a0_lo = dn_div(num, den); a0_hi = up_div(num, den);
        }
        double num1 = up_mul((double)(r + 1 - m), (double)(r + 1 + m));
        double den1 = up_mul((double)(2 * r + 1), (double)(2 * r + 3));
        double a1_lo = dn_div(num1, den1), a1_hi = up_div(num1, den1);
        double sa_lo = dn_add(a0_lo, a1_lo), sa_hi = up_add(a0_hi, a1_hi);
        double dlo = dn_sub(rr, up_mul(c2_hi, sa_hi));
        double dhi = up_sub(rr, dn_mul(c2_lo, sa_lo));
        double num2 = up_mul((double)(r + 2 - m), (double)(r + 2 + m));
        double den2 = up_mul((double)(2 * r + 3), (double)(2 * r + 5));
        double a2_lo = dn_div(num2, den2), a2_hi = up_div(num2, den2);
        double e2lo = dn_mul(c4_lo, dn_mul(a1_lo, a2_lo));
        double e2hi = up_mul(c4_hi, up_mul(a1_hi, a2_hi));
        if (j == N - 1) M->e2_last_hi = e2hi;
        double eh = d_up_sqrt(e2hi), el = d_dn_sqrt(e2lo);
        M->d_lo[(long long)j * M->T] = dlo;
        M->e_pt[(long long)j * M->T] = eh;
        if (eh > M->emax) M->emax = eh;
        double w = up_sub(eh, el); if (w > M->ewid) M->ewid = w;
        double ad = fabs(dlo); if (fabs(dhi) > ad) ad = fabs(dhi);
        if (ad > M->dmax) M->dmax = ad;
    }
}

__device__ int ang_sturm_count_ub(const AngMat *M, double lam, long long *rows) {
    double gap = dn_sub(M->tail_lb, lam);
    if (gap <= 0.0) return -1;
    double schur_hi = up_div(M->e2_last_hi, gap);
    double alam = up_add(fabs(lam), 1.0);
    double delta = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), alam), up_mul(2.0, M->emax))),
                                 up_mul(2.0, M->ewid)), 1e-150);
    double mu = up_add(lam, delta);
    double delta2 = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), up_add(fabs(mu), 1.0)), up_mul(2.0, M->emax))),
                                  up_mul(2.0, M->ewid)), 1e-150);
    if (delta2 > delta) mu = up_add(lam, delta2);
    *rows += M->N;
    int neg = 0;
    double q = up_sub(M->d_lo[0], mu);
    if (M->N == 1) q = up_sub(q, schur_hi);
    if (q == 0.0) q = -1e-200;
    if (q < 0.0) neg++;
    for (int j = 1; j < M->N; j++) {
        double d = M->d_lo[(long long)j * M->T];
        if (j == M->N - 1) d = up_sub(d, schur_hi);
        double e = M->e_pt[(long long)(j - 1) * M->T];
        q = up_sub(up_sub(d, mu), up_div(up_mul(e, e), q));
        if (q == 0.0) q = -1e-200;
        if (q < 0.0) neg++;
    }
    return neg;
}

__device__ double ang_eig_lb(const AngMat *M, int k, double lo0, double hi0, long long *rows) {
    double lo = lo0, hi = hi0;
    int c = ang_sturm_count_ub(M, lo, rows);
    double step = up_add(1.0, up_mul(fabs(lo), 1e-9));
    while (c < 0 || c > k) { lo = dn_sub(lo, step); step = up_mul(step, 2.0); c = ang_sturm_count_ub(M, lo, rows); }
    for (int it = 0; it < 64; it++) {
        if (up_sub(hi, lo) <= up_mul(1e-9, up_add(1.0, fabs(hi)))) break;
        double mid = up_mul(0.5, up_add(lo, hi));
        if (mid <= lo || mid >= hi) break;
        int cnt = ang_sturm_count_ub(M, mid, rows);
        if (cnt >= 0 && cnt <= k) lo = mid; else hi = mid;
    }
    return lo;
}

/* ---- radial: piecewise-constant Prufer comparison ---- */
typedef struct { int k_pi; double rem; } PruferPhase;

__device__ __forceinline__ void phase_normalize(PruferPhase *ph) {
    while (ph->rem >= D_PI_LO) { ph->rem = up_sub(ph->rem, D_PI_LO); ph->k_pi++; }
    if (ph->rem < 0.0) ph->rem = 0.0;
}

__device__ void phase_step_const_up(PruferPhase *ph, double h_hi, double k_lo, double k_hi, double w_hi) {
    phase_normalize(ph);
    double s_lo, s_hi, c_lo, c_hi;
    sin_cos_iv(ph->rem, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    double phi = atan2_iv_up(dn_mul(k_lo, s_lo), up_mul(k_hi, s_hi), c_lo, c_hi);
    double phi_tot = up_add(phi, up_mul(w_hi, h_hi));
    while (phi_tot >= D_PI_LO) { phi_tot = up_sub(phi_tot, D_PI_LO); ph->k_pi++; }
    sin_cos_iv(phi_tot, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    double x_lo = (c_lo >= 0.0) ? dn_mul(k_lo, c_lo) : -up_mul(k_hi, -c_lo);
    double x_hi = (c_hi >= 0.0) ? up_mul(k_hi, c_hi) : -dn_mul(k_lo, -c_hi);
    ph->rem = atan2_iv_up(s_lo, s_hi, x_lo, x_hi);
    phase_normalize(ph);
}

__device__ void phase_step_free_up(PruferPhase *ph, double t_hi) {
    phase_normalize(ph);
    double s_lo, s_hi, c_lo, c_hi;
    sin_cos_iv(ph->rem, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    if (c_lo >= 0.0) {
        double y_hi = up_add(s_hi, up_mul(c_hi, t_hi));
        ph->rem = atan2_iv_up(dn_add(s_lo, dn_mul(c_lo, t_hi)), y_hi, c_lo, c_hi);
    } else {
        double y_lo = dn_sub(s_lo, up_mul(-c_lo, t_hi));
        if (y_lo > 0.0) {
            ph->rem = atan2_iv_up(y_lo, y_lo, c_lo, c_hi);
        } else {
            ph->k_pi++;
            double half = up_mul(0.5, D_PI_UP);
            double ny_hi = up_sub(up_mul(-c_lo, t_hi), s_lo);
            double nx_lo = (c_hi < 0.0) ? -c_hi : 0.0;
            if (nx_lo <= 0.0) ph->rem = half;
            else ph->rem = atan2_iv_up(ny_hi, ny_hi, nx_lo, nx_lo);
            if (ph->rem > half) ph->rem = half;
        }
    }
    phase_normalize(ph);
}

__device__ int radial_zeros_ub(int m, int p, double Lam_lb, double c2_hi, double s0_hi, double slab_fac, long long *slabs) {
    double m2 = up_mul((double)m, (double)m);
    double qmax = up_sub(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), m2), Lam_lb);
    if (qmax <= 0.0) return 0;
    double phase = up_mul(d_up_sqrt(qmax), s0_hi);
    int S = (int)ceil(up_mul(slab_fac, phase)) + 16;
    double h = up_div(s0_hi, (double)S);
    PruferPhase ph;
    ph.k_pi = 0;
    ph.rem = p ? 0.0 : up_mul(0.5, D_PI_UP);
    double sL = 0.0;
    for (int i = 0; i < S; i++) {
        double sR = (i == S - 1) ? s0_hi : up_mul((double)(i + 1), h);
        if (sR > s0_hi) sR = s0_hi;
        double hh = up_sub(sR, sL);
        double P_lo = dn_add(1.0, dn_mul(sL, sL));
        double Q_hi = up_add(up_sub(up_mul(c2_hi, up_mul(sR, sR)), Lam_lb), up_div(m2, P_lo));
        if (Q_hi <= 0.0) {
            phase_step_free_up(&ph, up_div(hh, P_lo));
        } else {
            double k_lo = d_dn_sqrt(dn_mul(P_lo, Q_hi)), k_hi = d_up_sqrt(up_mul(P_lo, Q_hi));
            double w_hi = d_up_sqrt(up_div(Q_hi, P_lo));
            phase_step_const_up(&ph, hh, k_lo, k_hi, w_hi);
        }
        sL = sR;
    }
    *slabs += S;
    return ph.k_pi;
}

typedef struct { double c2_lo, c2_hi, s0_hi; } Eval;
typedef struct { long long cnt, rows, slabs, pairs; int kz, err; } ColOut;

__device__ int col_N(int m, int p, double c2_hi, double s0_hi, double *Lam_cap_out) {
    double m2 = up_mul((double)m, (double)m);
    double Lam_cap = up_add(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), m2), 1.0);
    double target = up_add(up_add(Lam_cap, c2_hi), 400.0);
    int r_need = (int)ceil(__dsqrt_ru(target)) + 24;
    int N = (r_need - (m + p)) / 2 + 12;
    if (N < 16) N = 16;
    *Lam_cap_out = Lam_cap;
    return N;
}

/* columns: for evaluation e (of ne), m = m0 + i/2, p = i%2, i in [0, 2*nm) */
__global__ void k_columns(const Eval *ev, int ne, int m0, int nm, double slab_fac,
                          double *scr_d, double *scr_e, long long T, int Nmax, ColOut *out) {
    long long t = (long long)blockIdx.x * blockDim.x + threadIdx.x;
    if (t >= (long long)ne * 2 * nm) return;
    int e = (int)(t / (2 * nm)), i = (int)(t % (2 * nm));
    int m = m0 + i / 2, p = i % 2;
    double c2_lo = ev[e].c2_lo, c2_hi = ev[e].c2_hi, s0_hi = ev[e].s0_hi;
    ColOut o; o.cnt = 0; o.rows = 0; o.slabs = 0; o.pairs = 0; o.kz = 0; o.err = 0;
    double Lam_cap;
    int N = col_N(m, p, c2_hi, s0_hi, &Lam_cap);
    if (N > Nmax) { o.err = 5; out[t] = o; return; }
    AngMat M; M.T = T; M.d_lo = scr_d + t; M.e_pt = scr_e + t;
    ang_mat_build(&M, m, p, c2_lo, c2_hi, N);
    if (M.tail_lb <= up_add(Lam_cap, 10.0)) { o.err = 2; out[t] = o; return; }
    double prev = dn_sub(dn_sub(up_mul((double)m, (double)(m + 1)), c2_hi), 1.0);
    for (int k = 0;; k++) {
        int ccap = ang_sturm_count_ub(&M, Lam_cap, &o.rows);
        if (ccap >= 0 && ccap <= k) { if (k == 0) o.kz = 1; break; }
        double lb = ang_eig_lb(&M, k, prev, Lam_cap, &o.rows);
        if (k > M.N) { o.err = 3; break; }
        prev = lb;
        int z = radial_zeros_ub(m, p, lb, c2_hi, s0_hi, slab_fac, &o.slabs);
        o.pairs++;
        if (z == 0) { if (k == 0) o.kz = 1; break; }
        o.cnt += z;
    }
    out[t] = o;
}

/* ---- host: identical setup to the C99 reference (FE_UPWARD + self-verifying pow) ---- */
static double h_dn_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = sqrt(a);
    while (s > 0.0 && s * s > a) s = nextafter(s, 0.0);
    return s;
}
static Eval host_eval(double g, double R) {
    fesetround(FE_UPWARD);
    volatile double Rv = R;
    double lam_hi = Rv * Rv, lam_lo = -((-Rv) * Rv);
    fesetround(FE_TONEAREST);
    double a2n = pow(g, -2.0 / 3.0);
    fesetround(FE_UPWARD);
    volatile double gv = g;
    double g2_hi = gv * gv, g2_lo = -((-gv) * gv);
    double a2_lo = a2n, a2_hi = a2n;
    while (a2_lo > 0.0 && ((a2_lo * a2_lo) * a2_lo) * g2_hi > 1.0) a2_lo = nextafter(a2_lo, 0.0);
    while (-((-(-((-(-((-a2_hi) * a2_hi))) * a2_hi))) * g2_lo) < 1.0) a2_hi = nextafter(a2_hi, INFINITY);
    double e2_hi = 1.0 - g2_lo, e2_lo = -(g2_hi - 1.0);
    Eval E;
    E.c2_hi = (e2_hi * a2_hi) * lam_hi;
    E.c2_lo = -((-(-((-e2_lo) * a2_lo))) * lam_lo);
    E.s0_hi = gv / h_dn_sqrt(e2_lo);
    return E;
}

static double wall(void) { struct timeval tv; gettimeofday(&tv, NULL); return tv.tv_sec + 1e-6 * tv.tv_usec; }

/* Runs ne evaluations to completion; N_ub[e] etc. Returns wall seconds. */
static double run_evals(const Eval *hev, int ne, double slab_fac, long long *N_ub, int *m_end,
                        long long *pairs, long long *rows, long long *slabs) {
    double t0 = wall();
    const int NMB = 16;            /* 64-blocks of m per evaluation per launch */
    const int nm = NMB * MB;
    Eval *dev; CK(cudaMalloc(&dev, ne * sizeof(Eval)));
    CK(cudaMemcpy(dev, hev, ne * sizeof(Eval), cudaMemcpyHostToDevice));
    /* Nmax over all columns: m = 0 is the largest N (bound computed on host in the same way) */
    int Nmax = 16;
    fesetround(FE_UPWARD);
    for (int e = 0; e < ne; e++) {
        double Lam_cap = (hev[e].c2_hi * (hev[e].s0_hi * hev[e].s0_hi)) + 1.0;
        int r_need = (int)ceil(sqrt((Lam_cap + hev[e].c2_hi) + 400.0)) + 24;
        int N = r_need / 2 + 12 + 2;
        if (N > Nmax) Nmax = N;
    }
    long long T = (long long)ne * 2 * nm;
    double *scr_d, *scr_e; ColOut *dout;
    CK(cudaMalloc(&scr_d, (size_t)T * Nmax * sizeof(double)));
    CK(cudaMalloc(&scr_e, (size_t)T * Nmax * sizeof(double)));
    CK(cudaMalloc(&dout, (size_t)T * sizeof(ColOut)));
    ColOut *hout = (ColOut *)malloc((size_t)T * sizeof(ColOut));
    int *done = (int *)calloc(ne, sizeof(int));
    for (int e = 0; e < ne; e++) { N_ub[e] = 0; m_end[e] = -1; pairs[e] = rows[e] = slabs[e] = 0; }
    for (int m0 = 0;; m0 += nm) {
        int alive = 0;
        for (int e = 0; e < ne; e++) alive += !done[e];
        if (!alive) break;
        int th = 128; long long nb = (T + th - 1) / th;
        k_columns<<<(unsigned)nb, th>>>(dev, ne, m0, nm, slab_fac, scr_d, scr_e, T, Nmax, dout);
        CK(cudaGetLastError());
        CK(cudaMemcpy(hout, dout, (size_t)T * sizeof(ColOut), cudaMemcpyDeviceToHost));
        for (int e = 0; e < ne; e++) {
            if (done[e]) continue;
            for (int b = 0; b < NMB && !done[e]; b++) {     /* same 64-block order as the reference */
                for (int j = 0; j < MB; j++) {
                    int mloc = b * MB + j;
                    ColOut *c0 = &hout[(long long)e * 2 * nm + 2 * mloc], *c1 = c0 + 1;
                    if (c0->err || c1->err) { fprintf(stderr, "FATAL err=%d/%d e=%d m=%d\n", c0->err, c1->err, e, m0 + mloc); exit(c0->err ? c0->err : c1->err); }
                    long long mult = (m0 + mloc == 0) ? 1 : 2;
                    N_ub[e] += mult * (c0->cnt + c1->cnt);
                    pairs[e] += c0->pairs + c1->pairs; rows[e] += c0->rows + c1->rows; slabs[e] += c0->slabs + c1->slabs;
                    if (c0->kz && c1->kz && m_end[e] < 0) m_end[e] = m0 + mloc;
                }
                if (m_end[e] >= 0) done[e] = 1;
            }
        }
    }
    CK(cudaDeviceSynchronize());
    cudaFree(dev); cudaFree(scr_d); cudaFree(scr_e); cudaFree(dout); free(hout); free(done);
    return wall() - t0;
}

int main(int argc, char **argv) {
    /* --list FILE [slab_factor]: one "gamma R" pair per line, printed with %.17g so the
       decimal strings round-trip to the exact doubles; mixed gamma per batch is allowed
       (every Eval carries its own c2/s0). The evaluation math is identical to the
       single and --batch modes. */
    if (argc >= 3 && strcmp(argv[1], "--list") == 0) {
        FILE *f = fopen(argv[2], "r");
        if (!f) { fprintf(stderr, "FATAL open %s\n", argv[2]); return 1; }
        double sf = argc > 3 ? strtod(argv[3], NULL) : 4.0;
        int cap = 1024, n = 0;
        double *gs = (double *)malloc(cap * sizeof(double)), *Rs = (double *)malloc(cap * sizeof(double));
        double gi, Ri;
        while (fscanf(f, "%lf %lf", &gi, &Ri) == 2) {
            if (!(gi > 0.0 && gi < 1.0 && Ri > 0.0)) { fprintf(stderr, "FATAL args line %d\n", n + 1); return 1; }
            if (n == cap) { cap *= 2; gs = (double *)realloc(gs, cap * sizeof(double)); Rs = (double *)realloc(Rs, cap * sizeof(double)); }
            gs[n] = gi; Rs[n] = Ri; n++;
        }
        fclose(f);
        if (n == 0) { fprintf(stderr, "FATAL empty list\n"); return 1; }
        Eval *ev = (Eval *)malloc(n * sizeof(Eval));
        long long *N = (long long *)malloc(n * 8), *pr = (long long *)malloc(n * 8), *ro = (long long *)malloc(n * 8), *sl = (long long *)malloc(n * 8);
        int *me = (int *)malloc(n * sizeof(int));
        for (int e = 0; e < n; e++) ev[e] = host_eval(gs[e], Rs[e]);
        fesetround(FE_TONEAREST);
        double w = run_evals(ev, n, sf, N, me, pr, ro, sl);
        fesetround(FE_TONEAREST);
        for (int e = 0; e < n; e++)
            printf("{\"gamma\":\"%.17g\",\"R\":\"%.17g\",\"N_ub\":%lld,\"m_end\":%d,\"pairs\":%lld,\"slabs\":%lld}\n", gs[e], Rs[e], N[e], me[e], pr[e], sl[e]);
        printf("{\"batch_n\":%d,\"wall_s\":%.3f}\n", n, w);
        return 0;
    }
    if (argc >= 6 && strcmp(argv[1], "--batch") == 0) {
        double g = atof(argv[2]), R0 = atof(argv[3]), R1 = atof(argv[4]);
        int n = atoi(argv[5]);
        double sf = argc > 6 ? atof(argv[6]) : 4.0;
        Eval *ev = (Eval *)malloc(n * sizeof(Eval));
        long long *N = (long long *)malloc(n * 8), *pr = (long long *)malloc(n * 8), *ro = (long long *)malloc(n * 8), *sl = (long long *)malloc(n * 8);
        int *me = (int *)malloc(n * sizeof(int));
        double *Rs = (double *)malloc(n * sizeof(double));
        for (int e = 0; e < n; e++) { Rs[e] = n > 1 ? R0 + (R1 - R0) * e / (n - 1) : R0; ev[e] = host_eval(g, Rs[e]); }
        fesetround(FE_TONEAREST);
        double w = run_evals(ev, n, sf, N, me, pr, ro, sl);
        fesetround(FE_TONEAREST);
        for (int e = 0; e < n; e++) printf("{\"gamma\":%.6f,\"R\":%.3f,\"N_ub\":%lld,\"m_end\":%d,\"pairs\":%lld,\"slabs\":%lld}\n", g, Rs[e], N[e], me[e], pr[e], sl[e]);
        printf("{\"batch_n\":%d,\"wall_s\":%.3f}\n", n, w);
        return 0;
    }
    if (argc < 3) { fprintf(stderr, "usage: fast_compact_cuda gamma R [slab_factor] | --batch gamma R0 R1 n [slab_factor]\n"); return 1; }
    double g = atof(argv[1]), R = atof(argv[2]);
    double sf = argc > 3 ? atof(argv[3]) : 4.0;
    if (!(g > 0.0 && g < 1.0 && R > 0.0)) { fprintf(stderr, "FATAL args\n"); return 1; }
    Eval ev = host_eval(g, R);
    long long N, pr, ro, sl; int me;
    double w = run_evals(&ev, 1, sf, &N, &me, &pr, &ro, &sl);
    fesetround(FE_TONEAREST);
    double weyl = 2.0 / (9.0 * M_PI) * pow(R, 3.0);
    printf("{\"gamma\":%.6f,\"R\":%.3f,\"slab_fac\":%.3f,\"device\":\"cuda\",\"N_ub\":%lld,\"weyl\":%.3f,"
           "\"N_ub_over_weyl\":%.6f,\"m_end\":%d,\"pairs\":%lld,\"sturm_rows\":%lld,\"slabs\":%lld,\"wall_s\":%.3f}\n",
           g, R, sf, N, weyl, (double)N / weyl, me, pr, ro, sl, w);
    return 0;
}
