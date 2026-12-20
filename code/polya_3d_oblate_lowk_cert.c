/*
 * polya_3d_oblate_lowk_cert.c
 *
 * 100% zero-libm directed-rounding C99 certifier for low-frequency finite-k
 * upper bounds on N_D(E_gamma, k^2) for the volume-normalized 3D oblate spheroid
 * E_gamma = {(x^2+y^2)/a^2 + z^2/c^2 < 1}, a = gamma^{-1/3}, c = gamma^{2/3},
 * |E_gamma| = 4*pi/3, W_3(k) = (2 / (9*pi)) k^3, and adaptive backward k-march
 * closing [g_a, g_b] x (0, k_end].
 *
 * Method:
 *   1. Associated-Legendre tridiagonal parity blocks with Haynsworth Schur tail
 *      and Kahan backward-stable LDL^T Sturm inertia sweep for certified lower
 *      bounds on angular eigenvalues Lambda_{m,k}^{(p)}.
 *   2. Piecewise-constant Prufer comparison propagator on [0, s_0] with exact
 *      zero-libm Taylor enclosures for sin, cos, atan2, and cbrt (only +, -, *,
 *      /, sqrt under pure FE_UPWARD directed rounding; zero libm transcendentals,
 *      zero FMA instructions, byte-identical -O0 == -O2).
 *   3. Domain monotonicity & scaling cell lemma: for g in [g_a, g_b],
 *      E_g subset t E_{g_b} with t = (g_b / g_a)^{1/3}, so
 *      N_D(E_g, k^2) <= N_D(E_{g_b}, (t K_1)^2) <= N_ub for all k <= K_1;
 *      setting K_0 >= ((9*pi/2) N_ub)^{1/3} closes [K_0, K_1].
 *
 * Build:
 *   gcc -std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math \
 *       -ffp-contract=off -mno-fma -fno-builtin -O0|-O2 \
 *       polya_3d_oblate_lowk_cert.c -o lowk_cert -lm
 *
 * Usage:
 *   ./lowk_cert eval  <gamma> <k> [slab_fac=4]
 *   ./lowk_cert cover <g_a> <g_b> <k_start> <k_end> [slab_fac=4]
 */
#pragma STDC FENV_ACCESS ON

#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static volatile double PI_LO = 3.141592653589793115997963468544185161590576171875;
static volatile double PI_UP = 3.141592653589793560087173318606801331043243408203;

/* Pure FE_UPWARD outward-rounded arithmetic */
static inline double up_add(double a, double b) { return a + b; }
static inline double dn_add(double a, double b) { return -((-a) + (-b)); }
static inline double up_sub(double a, double b) { return a - b; }
static inline double dn_sub(double a, double b) { return -(b - a); }
static inline double up_mul(double a, double b) { return a * b; }
static inline double dn_mul(double a, double b) { return -((-a) * b); }
static inline double up_div(double a, double b) { return a / b; }
static inline double dn_div(double a, double b) { return -((-a) / b); }

static inline double up_sqrt(double a) {
    if (!(a > 0.0)) return 0.0;
    return sqrt(a);
}
static inline double dn_sqrt(double a) {
    if (!(a > 0.0)) return 0.0;
    double s = sqrt(a);
    return -((-a) / s);
}

static double up_cbrt(double a) {
    if (!(a > 0.0)) return 0.0;
    double lo = 0.0, hi = (a > 1.0) ? a : 1.0;
    while (dn_mul(dn_mul(hi, hi), hi) < a) hi = up_mul(hi, 2.0);
    for (int it = 0; it < 58; it++) {
        double md = 0.5 * up_add(lo, hi);
        if (!(md > lo && md < hi)) break;
        if (dn_mul(dn_mul(md, md), md) >= a) hi = md; else lo = md;
    }
    return hi;
}

static double dn_cbrt(double a) {
    if (!(a > 0.0)) return 0.0;
    double lo = 0.0, hi = (a > 1.0) ? a : 1.0;
    while (dn_mul(dn_mul(hi, hi), hi) < a) hi = up_mul(hi, 2.0);
    for (int it = 0; it < 58; it++) {
        double md = 0.5 * up_add(lo, hi);
        if (!(md > lo && md < hi)) break;
        if (up_mul(up_mul(md, md), md) <= a) lo = md; else hi = md;
    }
    return lo;
}

typedef struct { double lo, hi; } iv;
static inline iv iv_pt(double x) { iv r = {x, x}; return r; }
static inline iv iv_add(iv a, iv b) { return (iv){ dn_add(a.lo, b.lo), up_add(a.hi, b.hi) }; }
static inline iv iv_sub(iv a, iv b) { return (iv){ dn_sub(a.lo, b.hi), up_sub(a.hi, b.lo) }; }
static inline iv iv_mul(iv a, iv b) {
    double l1 = dn_mul(a.lo, b.lo), l2 = dn_mul(a.lo, b.hi);
    double l3 = dn_mul(a.hi, b.lo), l4 = dn_mul(a.hi, b.hi);
    double lo = l1 < l2 ? l1 : l2; if (l3 < lo) lo = l3; if (l4 < lo) lo = l4;
    double h1 = up_mul(a.lo, b.lo), h2 = up_mul(a.lo, b.hi);
    double h3 = up_mul(a.hi, b.lo), h4 = up_mul(a.hi, b.hi);
    double hi = h1 > h2 ? h1 : h2; if (h3 > hi) hi = h3; if (h4 > hi) hi = h4;
    return (iv){ lo, hi };
}
static inline iv iv_div(iv a, iv b) {
    double l1 = dn_div(a.lo, b.lo), l2 = dn_div(a.lo, b.hi);
    double l3 = dn_div(a.hi, b.lo), l4 = dn_div(a.hi, b.hi);
    double lo = l1 < l2 ? l1 : l2; if (l3 < lo) lo = l3; if (l4 < lo) lo = l4;
    double h1 = up_div(a.lo, b.lo), h2 = up_div(a.lo, b.hi);
    double h3 = up_div(a.hi, b.lo), h4 = up_div(a.hi, b.hi);
    double hi = h1 > h2 ? h1 : h2; if (h3 > hi) hi = h3; if (h4 > hi) hi = h4;
    return (iv){ lo, hi };
}
static inline iv iv_sqrt(iv a) {
    return (iv){ a.lo > 0.0 ? dn_sqrt(a.lo) : 0.0, a.hi > 0.0 ? up_sqrt(a.hi) : 0.0 };
}

/* Zero-libm outward-rounded sin/cos on [0, pi] (pure FE_UPWARD) */
static void sin_cos_q1(double x, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    if (x <= 0.0) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = 1.0; *c_hi = 1.0; return; }
    iv xv = iv_pt(x), x2 = iv_mul(xv, xv);
    iv st = xv, ss = xv;
    iv ct = iv_pt(1.0), cs = iv_pt(1.0);
    for (int k = 1; k <= 10; k++) {
        st = iv_div(iv_mul(st, x2), iv_pt((double)(2 * k) * (double)(2 * k + 1)));
        ct = iv_div(iv_mul(ct, x2), iv_pt((double)(2 * k - 1) * (double)(2 * k)));
        if (k & 1) { ss = iv_sub(ss, st); cs = iv_sub(cs, ct); }
        else       { ss = iv_add(ss, st); cs = iv_add(cs, ct); }
    }
    iv srem = iv_div(iv_mul(st, x2), iv_pt(22.0 * 23.0));
    iv crem = iv_div(iv_mul(ct, x2), iv_pt(21.0 * 22.0));
    *s_lo = dn_sub(ss.lo, srem.hi); if (*s_lo < 0.0) *s_lo = 0.0;
    *s_hi = up_add(ss.hi, srem.hi); if (*s_hi > 1.0) *s_hi = 1.0;
    *c_lo = dn_sub(cs.lo, crem.hi); if (*c_lo < 0.0) *c_lo = 0.0;
    *c_hi = up_add(cs.hi, crem.hi); if (*c_hi > 1.0) *c_hi = 1.0;
}

static void sin_cos_iv(double x, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    double hp_lo = dn_mul(0.5, PI_LO);
    double hp_hi = up_mul(0.5, PI_UP);
    if (x <= 0.0) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = 1.0; *c_hi = 1.0; return; }
    if (x >= PI_UP) { *s_lo = 0.0; *s_hi = 0.0; *c_lo = -1.0; *c_hi = -1.0; return; }
    if (x <= hp_lo) {
        sin_cos_q1(x, s_lo, s_hi, c_lo, c_hi);
        return;
    }
    if (x >= hp_hi) {
        double y_lo = dn_sub(PI_LO, x); if (y_lo < 0.0) y_lo = 0.0;
        double y_hi = up_sub(PI_UP, x); if (y_hi < 0.0) y_hi = 0.0;
        double sl1, sh1, cl1, ch1, sl2, sh2, cl2, ch2;
        sin_cos_q1(y_lo, &sl1, &sh1, &cl1, &ch1);
        sin_cos_q1(y_hi, &sl2, &sh2, &cl2, &ch2);
        *s_lo = sl1 < sl2 ? sl1 : sl2;
        *s_hi = sh1 > sh2 ? sh1 : sh2;
        double ca = ch1 > ch2 ? ch1 : ch2;
        double cb = cl1 < cl2 ? cl1 : cl2;
        *c_lo = -ca;
        *c_hi = -cb;
        return;
    }
    /* Straddles pi/2 */
    double sl1, sh1, cl1, ch1;
    sin_cos_q1(hp_lo, &sl1, &sh1, &cl1, &ch1);
    *s_lo = sl1; *s_hi = 1.0;
    *c_lo = -ch1; *c_hi = ch1;
}

/* Zero-libm outward-rounded atan(u) for u >= 0 (pure FE_UPWARD) */
static iv iv_atan_pos(iv u) {
    if (u.hi <= 0.0) return iv_pt(0.0);
    if (u.lo < 0.0) u.lo = 0.0;
    /* Reduce u <= 1 via atan(u) = pi/2 - atan(1/u) if u.lo > 1 */
    if (u.lo > 1.0) {
        iv inv = iv_div(iv_pt(1.0), u);
        iv a = iv_atan_pos(inv);
        iv hp = { dn_mul(0.5, PI_LO), up_mul(0.5, PI_UP) };
        iv r = iv_sub(hp, a);
        if (r.lo < 0.0) r.lo = 0.0;
        return r;
    }
    /* Three half-angle reductions: u -> u / (1 + sqrt(1 + u^2)), brings u <= 1 (or slightly > 1) below 0.13 */
    iv w = u;
    for (int j = 0; j < 3; j++) {
        iv d = iv_add(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_mul(w, w))));
        w = iv_div(w, d);
    }
    iv w2 = iv_mul(w, w), p = w, s = iv_pt(0.0);
    for (int k = 0; k < 12; k++) {
        iv t = iv_div(p, iv_pt((double)(2 * k + 1)));
        s = (k & 1) ? iv_sub(s, t) : iv_add(s, t);
        p = iv_mul(p, w2);
    }
    iv rem = iv_div(p, iv_pt(25.0));
    iv r = { dn_sub(s.lo, rem.hi), up_add(s.hi, rem.hi) };
    r = iv_mul(iv_pt(8.0), r);
    if (r.lo < 0.0) r.lo = 0.0;
    return r;
}

static inline double atan2_iv_up(double y_lo, double y_hi, double x_lo, double x_hi) {
    (void)x_hi;
    if (y_lo < 0.0) y_lo = 0.0;
    double y_use = (x_lo < 0.0) ? y_lo : y_hi;
    double x_use = x_lo;
    if (y_use <= 0.0) return (x_use >= 0.0) ? 0.0 : PI_UP;
    if (x_use == 0.0) return up_mul(0.5, PI_UP);
    if (x_use > 0.0) {
        double r_up = up_div(y_use, x_use);
        double a = iv_atan_pos(iv_pt(r_up)).hi;
        return a > PI_UP ? PI_UP : a;
    } else {
        double r_dn = dn_div(y_use, -x_use);
        double a_lo = iv_atan_pos(iv_pt(r_dn)).lo;
        double res = up_sub(PI_UP, a_lo);
        return res > PI_UP ? PI_UP : res;
    }
}

/* ---------------- angular: associated-Legendre tridiagonal with Schur tail ---------------- */
typedef struct {
    int N;
    double tail_lb;
    double *d_lo, *d_hi, *e2_lo, *e2_hi, *e_pt;
    double dmax, emax, ewid;
} AngMat;

static void ang_mat_build(AngMat *M, int m, int p, double c2_lo, double c2_hi, int N) {
    M->N = N;
    int rN = m + p + 2 * N;
    M->tail_lb = dn_sub((double)rN * (double)(rN + 1), c2_hi);
    M->d_lo  = (double *)malloc((size_t)N * sizeof(double));
    M->d_hi  = (double *)malloc((size_t)N * sizeof(double));
    M->e2_lo = (double *)malloc((size_t)N * sizeof(double));
    M->e2_hi = (double *)malloc((size_t)N * sizeof(double));
    double c4_lo = dn_mul(c2_lo, c2_lo), c4_hi = up_mul(c2_hi, c2_hi);
    for (int j = 0; j < N; j++) {
        int r = m + p + 2 * j;
        double rr = (double)r * (double)(r + 1);
        double a0_lo = 0.0, a0_hi = 0.0;
        if (r > m) {
            double num = (double)(r - m) * (double)(r + m);
            double den = (double)(2 * r - 1) * (double)(2 * r + 1);
            a0_lo = dn_div(num, den); a0_hi = up_div(num, den);
        }
        double num1 = (double)(r + 1 - m) * (double)(r + 1 + m);
        double den1 = (double)(2 * r + 1) * (double)(2 * r + 3);
        double a1_lo = dn_div(num1, den1), a1_hi = up_div(num1, den1);
        double sa_lo = dn_add(a0_lo, a1_lo), sa_hi = up_add(a0_hi, a1_hi);
        M->d_lo[j] = dn_sub(rr, up_mul(c2_hi, sa_hi));
        M->d_hi[j] = up_sub(rr, dn_mul(c2_lo, sa_lo));
        double num2 = (double)(r + 2 - m) * (double)(r + 2 + m);
        double den2 = (double)(2 * r + 3) * (double)(2 * r + 5);
        double a2_lo = dn_div(num2, den2), a2_hi = up_div(num2, den2);
        M->e2_lo[j] = dn_mul(c4_lo, dn_mul(a1_lo, a2_lo));
        M->e2_hi[j] = up_mul(c4_hi, up_mul(a1_hi, a2_hi));
    }
    M->e_pt = (double *)malloc((size_t)N * sizeof(double));
    M->dmax = 0.0; M->emax = 0.0; M->ewid = 0.0;
    for (int j = 0; j < N; j++) {
        double eh = up_sqrt(M->e2_hi[j]), el = dn_sqrt(M->e2_lo[j]);
        M->e_pt[j] = eh;
        if (eh > M->emax) M->emax = eh;
        double w = up_sub(eh, el); if (w > M->ewid) M->ewid = w;
        double ad = fabs(M->d_lo[j]); if (fabs(M->d_hi[j]) > ad) ad = fabs(M->d_hi[j]);
        if (ad > M->dmax) M->dmax = ad;
    }
}

static void ang_mat_free(AngMat *M) {
    free(M->e_pt); free(M->d_lo); free(M->d_hi); free(M->e2_lo); free(M->e2_hi);
}

static int ang_sturm_count_ub(const AngMat *M, double lam, long long *rows) {
    double gap = dn_sub(M->tail_lb, lam);
    if (gap <= 0.0) return -1;
    double schur_hi = up_div(M->e2_hi[M->N - 1], gap);
    double alam = fabs(lam) + 1.0;
    double delta = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), alam), up_mul(2.0, M->emax))),
                                 up_mul(2.0, M->ewid)), 1e-150);
    double mu = up_add(lam, delta);
    double delta2 = up_add(up_add(up_mul(0x1p-49, up_add(up_add(up_add(M->dmax, schur_hi), fabs(mu) + 1.0), up_mul(2.0, M->emax))),
                                  up_mul(2.0, M->ewid)), 1e-150);
    if (delta2 > delta) mu = up_add(lam, delta2);
    *rows += M->N;
    int neg = 0;
    double q = M->d_lo[0] - mu;
    if (M->N == 1) q = q - schur_hi;
    if (q == 0.0) q = -1e-200;
    if (q < 0.0) neg++;
    for (int j = 1; j < M->N; j++) {
        double d = M->d_lo[j];
        if (j == M->N - 1) d = d - schur_hi;
        double e = M->e_pt[j - 1];
        q = (d - mu) - (e * e) / q;
        if (q == 0.0) q = -1e-200;
        if (q < 0.0) neg++;
    }
    return neg;
}

static double ang_eig_lb(const AngMat *M, int k, double lo0, double hi0, long long *rows) {
    double lo = lo0, hi = hi0;
    int c = ang_sturm_count_ub(M, lo, rows);
    double step = 1.0 + fabs(lo) * 1e-9;
    while (c < 0 || c > k) {
        lo = dn_sub(lo, step); step = up_mul(step, 2.0);
        c = ang_sturm_count_ub(M, lo, rows);
    }
    for (int it = 0; it < 64; it++) {
        if (up_sub(hi, lo) <= 1e-9 * (1.0 + fabs(hi))) break;
        double mid = 0.5 * up_add(lo, hi);
        if (mid <= lo || mid >= hi) break;
        int cnt = ang_sturm_count_ub(M, mid, rows);
        if (cnt >= 0 && cnt <= k) lo = mid; else hi = mid;
    }
    return lo;
}

/* ---------------- radial: piecewise-constant Prufer comparison ---------------- */
typedef struct { int k_pi; double rem; } PruferPhase;

static inline void phase_normalize(PruferPhase *ph) {
    while (ph->rem >= PI_LO) { ph->rem = up_sub(ph->rem, PI_LO); ph->k_pi++; }
    if (ph->rem < 0.0) ph->rem = 0.0;
}

static inline void phase_step_const_up(PruferPhase *ph, double h_hi, double k_lo, double k_hi, double w_hi) {
    phase_normalize(ph);
    double s_lo, s_hi, c_lo, c_hi;
    sin_cos_iv(ph->rem, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    double phi = atan2_iv_up(dn_mul(k_lo, s_lo), up_mul(k_hi, s_hi), c_lo, c_hi);
    double phi_tot = up_add(phi, up_mul(w_hi, h_hi));
    while (phi_tot >= PI_LO) { phi_tot = up_sub(phi_tot, PI_LO); ph->k_pi++; }
    sin_cos_iv(phi_tot, &s_lo, &s_hi, &c_lo, &c_hi);
    if (s_lo < 0.0) s_lo = 0.0;
    double x_lo = (c_lo >= 0.0) ? dn_mul(k_lo, c_lo) : -up_mul(k_hi, -c_lo);
    double x_hi = (c_hi >= 0.0) ? up_mul(k_hi, c_hi) : -dn_mul(k_lo, -c_hi);
    ph->rem = atan2_iv_up(s_lo, s_hi, x_lo, x_hi);
    phase_normalize(ph);
}

static inline void phase_step_free_up(PruferPhase *ph, double t_hi) {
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
            double half = up_mul(0.5, PI_UP);
            double ny_hi = up_sub(up_mul(-c_lo, t_hi), s_lo);
            double nx_lo = (c_hi < 0.0) ? -c_hi : 0.0;
            if (nx_lo <= 0.0) ph->rem = half;
            else ph->rem = atan2_iv_up(ny_hi, ny_hi, nx_lo, nx_lo);
            if (ph->rem > half) ph->rem = half;
        }
    }
    phase_normalize(ph);
}

static double SLAB_FAC = 4.0;

static int radial_zeros_ub(int m, int p, double Lam_lb, double c2_hi, double s0_hi, long long *slabs) {
    double m2 = (double)m * (double)m;
    double qmax = up_sub(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), m2), Lam_lb);
    if (qmax <= 0.0) return 0;
    double phase = up_mul(up_sqrt(qmax), s0_hi);
    int S = (int)ceil(up_mul(SLAB_FAC, phase)) + 16;
    double h = up_div(s0_hi, (double)S);
    PruferPhase ph;
    ph.k_pi = 0;
    ph.rem = p ? 0.0 : up_mul(0.5, PI_UP);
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
            double k_lo = dn_sqrt(dn_mul(P_lo, Q_hi)), k_hi = up_sqrt(up_mul(P_lo, Q_hi));
            double w_hi = up_sqrt(up_div(Q_hi, P_lo));
            phase_step_const_up(&ph, hh, k_lo, k_hi, w_hi);
        }
        sL = sR;
    }
    *slabs += S;
    return ph.k_pi;
}

static long long column_count(int m, int p, double c2_lo, double c2_hi, double s0_hi,
                              long long *rows, long long *slabs, long long *pairs, int *k0_zero) {
    double m2 = (double)m * (double)m;
    double Lam_cap = up_add(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), m2), 1.0);
    double target = up_add(up_add(Lam_cap, c2_hi), 400.0);
    int r_need = (int)ceil(up_sqrt(target)) + 24;
    int N = (r_need - (m + p)) / 2 + 12;
    if (N < 16) N = 16;
    AngMat M;
    ang_mat_build(&M, m, p, c2_lo, c2_hi, N);
    if (M.tail_lb <= up_add(Lam_cap, 10.0)) { fprintf(stderr, "FATAL tail m=%d p=%d\n", m, p); exit(2); }
    long long tot = 0;
    double prev = dn_sub(dn_sub((double)m * (double)(m + 1), c2_hi), 1.0);
    *k0_zero = 0;
    int ccap = ang_sturm_count_ub(&M, Lam_cap, rows);
    for (int k = 0;; k++) {
        if (ccap >= 0 && ccap <= k) { if (k == 0) *k0_zero = 1; break; }
        double lb = ang_eig_lb(&M, k, prev, Lam_cap, rows);
        if (k > M.N) { fprintf(stderr, "FATAL kloop m=%d p=%d k=%d\n", m, p, k); exit(3); }
        prev = lb;
        int z = radial_zeros_ub(m, p, lb, c2_hi, s0_hi, slabs);
        (*pairs)++;
        if (z == 0) { if (k == 0) *k0_zero = 1; break; }
        tot += z;
    }
    ang_mat_free(&M);
    return tot;
}

typedef struct { long long N_ub, rows, slabs, pairs; int m_end; } EvalRes;

static EvalRes eval_nub(double g, double R) {
    EvalRes res = {0, 0, 0, 0, -1};
    fesetround(FE_UPWARD);
    double lam_hi = up_mul(R, R), lam_lo = dn_mul(R, R);
    double g2_hi = up_mul(g, g), g2_lo = dn_mul(g, g);
    double gc3_dn = dn_cbrt(g), gc3_up = up_cbrt(g);
    double a2_lo = dn_div(1.0, up_mul(gc3_up, gc3_up));
    double a2_hi = up_div(1.0, dn_mul(gc3_dn, gc3_dn));
    double e2_hi = up_sub(1.0, g2_lo), e2_lo = dn_sub(1.0, g2_hi);
    double c2_hi = up_mul(up_mul(e2_hi, a2_hi), lam_hi);
    double c2_lo = dn_mul(dn_mul(e2_lo, a2_lo), lam_lo);
    double s0_hi = up_div(g, dn_sqrt(e2_lo));
    for (int m = 0;; m++) {
        int kz0 = 0, kz1 = 0;
        long long c0 = column_count(m, 0, c2_lo, c2_hi, s0_hi, &res.rows, &res.slabs, &res.pairs, &kz0);
        long long c1 = column_count(m, 1, c2_lo, c2_hi, s0_hi, &res.rows, &res.slabs, &res.pairs, &kz1);
        res.N_ub += (m == 0 ? 1LL : 2LL) * (c0 + c1);
        if (kz0 && kz1) { res.m_end = m; break; }
    }
    return res;
}

/* K0 >= ((9*pi/2) * N)^{1/3}, explicitly verified so W_3,dn(K0) >= N */
static double k0_of(long long N) {
    if (N <= 0) return 0.0;
    double Bd = (double)N;
    double rhs_up = up_mul(up_mul(4.5, PI_UP), Bd);
    double k0 = up_cbrt(rhs_up);
    while (dn_div(dn_mul(2.0, dn_mul(dn_mul(k0, k0), k0)), up_mul(9.0, PI_UP)) < Bd) {
        k0 = nextafter(k0, INFINITY);
    }
    return k0;
}

static int run_cover(double ga_in, double gb_in, double k_start, double k_end) {
    fesetround(FE_TONEAREST);
    double ga = nextafter(ga_in, 0.0);
    double gb = nextafter(gb_in, 2.0);
    if (!(ga > 0.0 && gb < 1.0 && ga < gb && k_start >= 0.0 && k_end > k_start)) return 2;
    fesetround(FE_UPWARD);
    /* E_g subset t E_{gb} with t = (gb / ga)^{1/3} >= a(g)/a(gb) and >= c(g)/c(gb) */
    double t_hi = up_cbrt(up_div(gb, ga));
    double K1 = k_end;
    int step = 0, ok = 0;
    long long tot_slabs = 0;
    unsigned long long chk = 1469598103934665603ULL;
    for (;;) {
        fesetround(FE_UPWARD);
        double R = up_mul(K1, t_hi);
        EvalRes r = eval_nub(gb, R);
        double K0 = k0_of(r.N_ub);
        tot_slabs += r.slabs;
        chk = (chk ^ (unsigned long long)r.N_ub) * 1099511628211ULL;
        step++;
        if (r.N_ub == 0 || K0 <= k_start) { K1 = K0; ok = 1; break; }
        if (!(K0 < K1)) { ok = 0; break; }
        K1 = K0;
    }
    fesetround(FE_TONEAREST);
    printf("lowk_cover g=[%.6f,%.6f] k=[%.3f,%.3f] slab=%.1f steps=%d k_reached=%.4f slabs=%lld chk=%016llx %s\n",
           ga_in, gb_in, k_start, k_end, SLAB_FAC, step, K1, tot_slabs, chk, ok ? "CERTIFIED" : "STALLED");
    fflush(stdout);
    return ok ? 0 : 5;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s eval g k [slab] | cover g_a g_b k_start k_end [slab] | batch <file>\n", argv[0]);
        return 1;
    }
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "FATAL fesetround\n"); return 1; }
    if (strcmp(argv[1], "eval") == 0 && argc >= 4) {
        double g = atof(argv[2]), R = atof(argv[3]);
        if (argc > 4) SLAB_FAC = atof(argv[4]);
        EvalRes r = eval_nub(g, R);
        double W_dn = dn_div(dn_mul(2.0, dn_mul(dn_mul(R, R), R)), up_mul(9.0, PI_UP));
        fesetround(FE_TONEAREST);
        printf("lowk_eval g=%.6f k=%.4f N_ub=%lld W_dn=%.4f m_end=%d pairs=%lld slabs=%lld\n",
               g, R, r.N_ub, W_dn, r.m_end, r.pairs, r.slabs);
        return ((double)r.N_ub <= W_dn) ? 0 : 1;
    }
    if (strcmp(argv[1], "cover") == 0 && argc >= 6) {
        if (argc > 6) SLAB_FAC = atof(argv[6]);
        return run_cover(atof(argv[2]), atof(argv[3]), atof(argv[4]), atof(argv[5]));
    }
    if (strcmp(argv[1], "batch") == 0 && argc >= 3) {
        FILE *fp = fopen(argv[2], "r");
        if (!fp) return 2;
        char line[256];
        int nfail = 0;
        while (fgets(line, sizeof(line), fp)) {
            if (line[0] == '#' || line[0] == '\n') continue;
            double ga, gb, ks, ke, sf = 4.0;
            int nf = sscanf(line, "%lf %lf %lf %lf %lf", &ga, &gb, &ks, &ke, &sf);
            if (nf < 4) continue;
            SLAB_FAC = sf;
            if (run_cover(ga, gb, ks, ke) != 0) nfail++;
        }
        fclose(fp);
        return nfail ? 1 : 0;
    }
    return 1;
}
