/*
 * polya_3d_oblate_fast_compact_bench.c : fast directed-rounding upper bound on N_D(lambda) for the
 * volume-normalized 3D oblate spheroid (Pass 13, Pincer B). It replaces the Pass 12 validated
 * interval RK4 radial integrator (about 3,000 flop per step) with the prolate-spheroid P4
 * pattern: interval Sturm counts on the associated-Legendre tridiagonal (Schur tail) give
 * certified lower bounds on the angular eigenvalues, and a piecewise-constant Prufer
 * comparison propagator (about 100 flop per slab) gives certified upper bounds on the
 * radial zero counts.
 *
 * Geometry: a = g^{-1/3}, c_ax = g^{2/3}, e = sqrt(1-g^2), c^2 = e^2 a^2 lambda, s0 = g/e.
 * Angular:  -((1-eta^2)S')' + m^2/(1-eta^2) S - c^2 eta^2 S = Lam S, parity p,
 *           tridiagonal d_j = r(r+1) - c^2 (a0+a1), e_j^2 = c^4 a1 a2, r = m+p+2j,
 *           tail compression >= r_N(r_N+1) - c^2 (0 <= eta^2 <= 1), Haynsworth inertia.
 * Radial:   ((1+s^2)R')' + Q R = 0, Q = c^2 s^2 - Lam + m^2/(1+s^2) on [0, s0]; smoothness across
 *           the focal disk forces R to have parity p: p = 0 R'(0) = 0 (theta(0) = pi/2),
 *           p = 1 R(0) = 0 (theta(0) = 0), with tan(theta) = R/((1+s^2)R').
 * Counting: dQ/dc^2 = s^2 + <eta^2> > 0, so N_D(lambda) = sum_{m,p,k} mult(m) * #zeros in (0, s0]
 *           of the radial solution at (c, Lam_k). Upper bounds: Lam_lb from Sturm; on each slab
 *           P_lo = 1+s_L^2, Q_hi = c2_hi s_R^2 - Lam_lb + m^2/P_lo; theta' = cos^2/P + Q sin^2 is
 *           increasing in 1/P and Q, so the constant-coefficient flow dominates. Q_hi <= 0 slabs use
 *           the q = 0 flow tan(theta) += h/P_lo.
 * Loop stops: k stops at the first zero count (Lam_k increasing in k); m stops at the first m with
 *           both parities zero at k = 0 (Lam_k^{(p)}(m+1) >= Lam_k^{(p)}(m) + 2m+1 by min-max, so
 *           Q decreases in m pointwise).
 *
 * Build: gcc -O2 -fopenmp -frounding-math -fno-fast-math -ffp-contract=off \
 *            -o fast_p4 polya_3d_oblate_fast_compact_bench.c -lm
 * Usage: fast_p4 <gamma> <R> [slab_factor=4] [threads]     (lambda = R^2)
 * Output: one JSON line with N_ub, Weyl, Sturm rows, slabs, (m,k) pairs and wall time.
 */
#pragma STDC FENV_ACCESS ON

#include <fenv.h>
#include <float.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Certified IEEE-754 bounds on pi */
static const double PI_LO = 3.141592653589793115997963468544185161590576171875; /* <= pi */
static const double PI_UP = 3.141592653589793560087173318606801331043243408203; /* >= pi */

/* All arithmetic helpers assume FE_UPWARD is active unless switching briefly to FE_TONEAREST for libm/IO */
static inline double up_add(double a, double b) { return a + b; }
static inline double dn_add(double a, double b) { return -((-a) + (-b)); }
static inline double up_sub(double a, double b) { return a - b; }
static inline double dn_sub(double a, double b) { return -(b - a); }
static inline double up_mul(double a, double b) { return a * b; }
static inline double dn_mul(double a, double b) { return -((-a) * b); }
static inline double up_div(double a, double b) { return a / b; }           /* b > 0 */
static inline double dn_div(double a, double b) { return -((-a) / b); }     /* b > 0 */

/* Self-verifying sqrt bounds (zero trust in libm rounding mode) */
static inline double up_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = sqrt(a);
    while (dn_mul(s, s) < a) s = nextafter(s, INFINITY);
    return s;
}

static inline double dn_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = sqrt(a);
    while (s > 0.0 && up_mul(s, s) > a) s = nextafter(s, 0.0);
    return s;
}

/* Self-verifying pow(x, 4/3) upper bound: returns g >= x^{4/3} certified via g^3 >= x^4 */
static inline double up_pow_4_3(double x_hi) {
    fesetround(FE_TONEAREST);
    double g = pow(x_hi, 4.0 / 3.0);
    fesetround(FE_UPWARD);
    double x2 = up_mul(x_hi, x_hi);
    double x4 = up_mul(x2, x2);
    while (dn_mul(dn_mul(g, g), g) < x4) g = nextafter(g, INFINITY);
    return g;
}

/* Self-verifying a^2 = rho^{-4/3} interval [a2_lo, a2_hi] certified via a2^3 * rho^4 */
static inline void iv_a2_from_rho(double rho_lo, double rho_hi, double *a2_lo, double *a2_hi) {
    fesetround(FE_TONEAREST);
    double lo = pow(rho_hi, -4.0 / 3.0);
    double hi = pow(rho_lo, -4.0 / 3.0);
    fesetround(FE_UPWARD);
    double rhi4 = up_mul(up_mul(rho_hi, rho_hi), up_mul(rho_hi, rho_hi));
    double rlo4 = dn_mul(dn_mul(rho_lo, rho_lo), dn_mul(rho_lo, rho_lo));
    while (lo > 0.0 && up_mul(up_mul(up_mul(lo, lo), lo), rhi4) > 1.0) lo = nextafter(lo, 0.0);
    while (dn_mul(dn_mul(dn_mul(hi, hi), hi), rlo4) < 1.0) hi = nextafter(hi, INFINITY);
    *a2_lo = lo;
    *a2_hi = hi;
}

/* Padded libm trig/hyperbolic enclosures (64*DBL_EPSILON safety padding on top of glibc <= 0.51 ULP) */
static inline void sin_cos_iv(double x, double *s_lo, double *s_hi, double *c_lo, double *c_hi) {
    fesetround(FE_TONEAREST);
    double s = sin(x);
    double c = cos(x);
    fesetround(FE_UPWARD);
    const double pad = 64.0 * DBL_EPSILON;
    *s_lo = dn_sub(s, pad);
    *s_hi = up_add(s, pad);
    if (*s_lo < -1.0) *s_lo = -1.0;
    if (*s_hi > 1.0) *s_hi = 1.0;
    *c_lo = dn_sub(c, pad);
    *c_hi = up_add(c, pad);
    if (*c_lo < -1.0) *c_lo = -1.0;
    if (*c_hi > 1.0) *c_hi = 1.0;
}

static inline void sinh_cosh_iv(double x, double *sh_lo, double *sh_hi, double *ch_lo, double *ch_hi) {
    if (x <= 0.0) {
        *sh_lo = 0.0; *sh_hi = 0.0;
        *ch_lo = 1.0; *ch_hi = 1.0;
        return;
    }
    fesetround(FE_TONEAREST);
    double sh = sinh(x);
    double ch = cosh(x);
    fesetround(FE_UPWARD);
    double pad_sh = up_mul(64.0 * DBL_EPSILON, up_add(1.0, sh));
    double pad_ch = up_mul(64.0 * DBL_EPSILON, up_add(1.0, ch));
    *sh_lo = dn_sub(sh, pad_sh);
    if (*sh_lo < 0.0) *sh_lo = 0.0;
    *sh_hi = up_add(sh, pad_sh);
    *ch_lo = dn_sub(ch, pad_ch);
    if (*ch_lo < 1.0) *ch_lo = 1.0;
    *ch_hi = up_add(ch, pad_ch);
}

/* Certified upper bound on mu_0 = asinh(sh0_hi) verified by sinh_lo(mu0_hi) >= sh0_hi */
static inline double up_asinh(double sh0_hi) {
    fesetround(FE_TONEAREST);
    double m = asinh(sh0_hi);
    fesetround(FE_UPWARD);
    double sh_lo, sh_hi, ch_lo, ch_hi;
    sinh_cosh_iv(m, &sh_lo, &sh_hi, &ch_lo, &ch_hi);
    while (sh_lo < sh0_hi) {
        m = up_add(m, up_mul(64.0 * DBL_EPSILON, up_add(1.0, m)));
        sinh_cosh_iv(m, &sh_lo, &sh_hi, &ch_lo, &ch_hi);
    }
    return m;
}

/* Certified lower bound on asinh(sh_lo) verified by sinh_hi(m) <= sh_lo */
static inline double dn_asinh(double sh_lo) {
    if (sh_lo <= 0.0) return 0.0;
    fesetround(FE_TONEAREST);
    double m = asinh(sh_lo);
    fesetround(FE_UPWARD);
    double sh_l, sh_h, ch_l, ch_h;
    sinh_cosh_iv(m, &sh_l, &sh_h, &ch_l, &ch_h);
    while (m > 0.0 && sh_h > sh_lo) {
        m = dn_sub(m, up_mul(64.0 * DBL_EPSILON, up_add(1.0, m)));
        if (m < 0.0) { m = 0.0; break; }
        sinh_cosh_iv(m, &sh_l, &sh_h, &ch_l, &ch_h);
    }
    return m;
}

/* Certified upper bound on atan2(y, x) for y in [y_lo, y_hi] (y_lo >= 0), x in [x_lo, x_hi] */
static inline double atan2_iv_up(double y_lo, double y_hi, double x_lo, double x_hi) {
    (void)x_hi;
    if (y_lo < 0.0) y_lo = 0.0;
    double y_use = (x_lo < 0.0) ? y_lo : y_hi;
    double x_use = x_lo;
    if (y_use <= 0.0) {
        return (x_use >= 0.0) ? 0.0 : PI_UP;
    }
    fesetround(FE_TONEAREST);
    double a = atan2(y_use, x_use);
    fesetround(FE_UPWARD);
    double res = up_add(a, up_mul(64.0 * DBL_EPSILON, up_add(1.0, PI_UP)));
    if (res > PI_UP) res = PI_UP;
    return res;
}

/* ---------------- angular: oblate tridiagonal with Schur tail ---------------- */
typedef struct {
    int N;
    double tail_lb;
    double *d_lo, *d_hi, *e2_lo, *e2_hi;
    double *e_pt;          /* sqrt(e2_hi), used by the point Sturm sweep */
    double dmax, emax, ewid; /* max |d|, max e, max (e_hi - e_lo): upper bounds */
} AngMat;

static void ang_mat_build(AngMat *M, int m, int p, double c2_lo, double c2_hi, int N) {
    M->N = N;
    int rN = m + p + 2 * N;
    M->tail_lb = dn_sub((double)rN * (double)(rN + 1), c2_hi);
    M->d_lo = (double *)malloc((size_t)N * sizeof(double));
    M->d_hi = (double *)malloc((size_t)N * sizeof(double));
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
        M->e2_lo[j] = dn_mul(c4_lo, dn_mul(a1_lo, a2_lo)); /* coupling j <-> j+1 */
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

static void ang_mat_free(AngMat *M) { free(M->e_pt); free(M->d_lo); free(M->d_hi); free(M->e2_lo); free(M->e2_hi); }

/* Certified upper bound on #eigenvalues < lam of the infinite parity block; -1 if not decidable.
 * Point LDL^T Sturm sweep (Kahan 1966 backward stability). With every operation rounded upward the
 * computed pivots q_j are, up to positive factors (1+a3_j), the exact pivots of a tridiagonal T' with
 * d'_j - mu = (d_j - mu)(1+a1_j) and e'^2_j = e^2_j (1+a2_j)/(1+a3_{j-1}), |a_i| <= 2^-52. So the
 * computed negative count is exactly #eig(T') < mu, and by Weyl ||T' - T_lo|| <= delta with
 *   delta = 2^-49 (dmax + schur + |mu| + 2 emax) + 2 ewid + 1e-150,
 * where T_lo is the truncation with diagonal d_lo, last diagonal lowered by the Schur bound and
 * any off-diagonal in [e_lo, e_hi]. T_lo is below the true operator in the Schur/Loewner sense
 * (as in the interval version), so #eig_true < lam <= #eig(T_lo) < lam <= #eig(T') < lam + delta.
 * We therefore sweep at mu = lam + delta. A zero pivot is replaced by -1e-200 (one more diagonal
 * perturbation of 1e-200, covered by the 1e-150 slack). */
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
    while (c < 0 || c > k) { lo = dn_sub(lo, step); step = up_mul(step, 2.0); c = ang_sturm_count_ub(M, lo, rows); }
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
typedef struct { int k_pi; double rem; } PruferPhase; /* angle <= k_pi*pi + rem, rem in [0, pi) */

static inline void phase_normalize(PruferPhase *ph) {
    while (ph->rem >= PI_LO) { ph->rem = up_sub(ph->rem, PI_LO); ph->k_pi++; }
    if (ph->rem < 0.0) ph->rem = 0.0;
}

/* Exact flow of (p y')' + q y = 0, p = P_lo, q = Q_hi > 0, kappa = sqrt(pq) in [k_lo,k_hi], omega <= w_hi
 * (verbatim logic of the prolate P4 phase_step_const_up). */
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

/* Exact flow of (P_lo y')' = 0 (dominates Q <= 0): (sin, cos) -> (sin + t cos, cos), t = h/P_lo <= t_hi.
 * theta' = cos^2/P_lo >= 0 never passes pi/2 from below nor 3pi/2 from (pi/2, pi). */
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
            /* may cross pi: theta_new - pi = atan(-y/|c|) <= atan((|c_lo| t - s_lo)/max(0,-c_hi)) < pi/2 */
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

/* Upper bound on #zeros in (0, s0] of the parity-p radial solution with Lam >= Lam_lb. */
static int radial_zeros_ub(int m, int p, double Lam_lb, double c2_hi, double s0_hi, long long *slabs) {
    double m2 = (double)m * (double)m;
    double qmax = up_sub(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), m2), Lam_lb);
    if (qmax <= 0.0) return 0; /* Q < 0 on [0, s0]: theta stays below pi from either start */
    double phase = up_mul(up_sqrt(qmax), s0_hi);
    int S = (int)ceil(SLAB_FAC * phase) + 16;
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
        sL = sR; /* next slab starts exactly at this sR: slabs cover [0, s0] */
    }
    *slabs += S;
    return ph.k_pi; /* floor(theta(s0)/pi) <= k_pi */
}

/* One (m, p) column: sum over k of radial zero upper bounds. */
static long long column_count(int m, int p, double c2_lo, double c2_hi, double s0_hi,
                              long long *rows, long long *slabs, long long *pairs, int *k0_zero) {
    double m2 = (double)m * (double)m;
    double Lam_cap = up_add(up_add(up_mul(c2_hi, up_mul(s0_hi, s0_hi)), m2), 1.0);
    double target = up_add(up_add(Lam_cap, c2_hi), 400.0);
    int r_need = (int)ceil(sqrt(target)) + 24;
    int N = (r_need - (m + p)) / 2 + 12;
    if (N < 16) N = 16;
    AngMat M;
    ang_mat_build(&M, m, p, c2_lo, c2_hi, N);
    if (M.tail_lb <= up_add(Lam_cap, 10.0)) { fprintf(stderr, "FATAL tail m=%d p=%d\n", m, p); exit(2); }
    long long tot = 0;
    double prev = dn_sub(dn_sub((double)m * (double)(m + 1), c2_hi), 1.0);
    *k0_zero = 0;
    for (int k = 0;; k++) {
        int ccap = ang_sturm_count_ub(&M, Lam_cap, rows);
        if (ccap >= 0 && ccap <= k) { if (k == 0) *k0_zero = 1; break; } /* Lam_k >= Lam_cap */
        double lb = ang_eig_lb(&M, k, prev, Lam_cap, rows);
        if (k > M.N) { fprintf(stderr, "FATAL kloop m=%d p=%d k=%d lb=%.6g cap=%.6g ccap=%d\n", m, p, k, lb, Lam_cap, ccap); exit(3); }
        prev = lb;
        int z = radial_zeros_ub(m, p, lb, c2_hi, s0_hi, slabs);
        (*pairs)++;
        if (z == 0) { if (k == 0) *k0_zero = 1; break; }
        tot += z;
    }
    ang_mat_free(&M);
    return tot;
}

#define MB 64
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: fast_p4 gamma R [slab_factor] [threads]\n"); return 1; }
    double g = atof(argv[1]), R = atof(argv[2]);
    if (argc > 3) SLAB_FAC = atof(argv[3]);
    if (argc > 4) omp_set_num_threads(atoi(argv[4]));
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "FATAL fesetround\n"); return 1; }
    if (!(g > 0.0 && g < 1.0 && R > 0.0)) { fprintf(stderr, "FATAL args\n"); return 1; }
    double lam_hi = up_mul(R, R), lam_lo = dn_mul(R, R);
    /* a^2 = g^{-2/3}: certified via a2^3 g^2 vs 1 */
    fesetround(FE_TONEAREST);
    double a2n = pow(g, -2.0 / 3.0);
    fesetround(FE_UPWARD);
    double g2_hi = up_mul(g, g), g2_lo = dn_mul(g, g);
    double a2_lo = a2n, a2_hi = a2n;
    while (a2_lo > 0.0 && up_mul(up_mul(up_mul(a2_lo, a2_lo), a2_lo), g2_hi) > 1.0) a2_lo = nextafter(a2_lo, 0.0);
    while (dn_mul(dn_mul(dn_mul(a2_hi, a2_hi), a2_hi), g2_lo) < 1.0) a2_hi = nextafter(a2_hi, INFINITY);
    double e2_hi = up_sub(1.0, g2_lo), e2_lo = dn_sub(1.0, g2_hi);
    double c2_hi = up_mul(up_mul(e2_hi, a2_hi), lam_hi);
    double c2_lo = dn_mul(dn_mul(e2_lo, a2_lo), lam_lo);
    double s0_hi = up_div(g, dn_sqrt(e2_lo));
    double t0 = omp_get_wtime();
    long long N_ub = 0, rows = 0, slabs = 0, pairs = 0;
    int m_end = -1;
    for (int m0 = 0; m_end < 0; m0 += MB) {
        long long cnt[2 * MB];
        int kz[2 * MB];
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:rows, slabs, pairs)
        for (int i = 0; i < 2 * MB; i++) {
            fesetround(FE_UPWARD);
            long long r = 0, s = 0, pr = 0;
            int z = 0;
            cnt[i] = column_count(m0 + i / 2, i % 2, c2_lo, c2_hi, s0_hi, &r, &s, &pr, &z);
            kz[i] = z;
            rows += r; slabs += s; pairs += pr;
        }
        fesetround(FE_UPWARD);
        for (int j = 0; j < MB; j++) {
            int m = m0 + j;
            long long mult = (m == 0) ? 1 : 2;
            N_ub += mult * (cnt[2 * j] + cnt[2 * j + 1]);
            if (kz[2 * j] && kz[2 * j + 1] && m_end < 0) m_end = m;
        }
    }
    double t1 = omp_get_wtime();
    fesetround(FE_TONEAREST);
    double weyl = 2.0 / (9.0 * M_PI) * pow(R, 3.0);
    printf("{\"gamma\":%.6f,\"R\":%.3f,\"slab_fac\":%.3f,\"threads\":%d,\"N_ub\":%lld,\"weyl\":%.3f,"
           "\"N_ub_over_weyl\":%.6f,\"m_end\":%d,\"pairs\":%lld,\"sturm_rows\":%lld,\"slabs\":%lld,"
           "\"wall_s\":%.3f}\n",
           g, R, SLAB_FAC, omp_get_max_threads(), N_ub, weyl, (double)N_ub / weyl, m_end, pairs, rows,
           slabs, t1 - t0);
    return 0;
}
