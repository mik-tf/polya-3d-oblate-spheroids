/*
 * Polya 3D oblate: Pancake / Extreme Oblate Slicing Pillar P2 (C99, fenv directed rounding).
 *
 * Claim certified (two complementary parts):
 *   Part P2a (Enclosing cylinder floor, ALL gamma in (0, 1], i.e. ALL e in [0, 1)):
 *     For all lambda <= x_cyl * gamma^{-4/3} (x_cyl = 12.15), N_D(lambda; E_gamma) <= W(lambda).
 *     Proof: E_gamma subset D_a x (-c_ax, c_ax) with a = gamma^{-1/3}, c_ax = gamma^{2/3}.
 *     Separation gives N_D(lambda; E_gamma) <= sum_{p>=1} N_D(D_1; gamma^{-2}(x - pi^2 p^2 / 4)),
 *     where x = gamma^{4/3} lambda. By FLPS (2023) Theorem 1.1 for the 2D unit disk (d=2),
 *     N_D(D_1; mu) <= mu/4 for all mu >= 0 (and for x < pi^2/4, N_D = 0 directly).
 *     On [x1, x2] subset [2.46, 12.15], sum_{p>=1} (1/4)(x2 - pi^2 p^2/4)_+ <= (2/(9 pi)) x1^{3/2}.
 *
 *   Part P2b (Coaxial annular Neumann slicing, gamma <= gamma_0):
 *     Cut E_gamma by K-1 coaxial cylinders r = r_i = a u_i (0 = u_0 < u_1 < ... < u_K = 1) with
 *     Neumann boundary conditions on r = r_1, ..., r_{K-1} and Dirichlet on partial E_gamma.
 *     Extending by zero in z into height 2 h_i = 2 c_ax sqrt(1 - u_i^2) gives
 *       N_D(lambda; E_gamma) <= sum_{i=0}^{K-1} sum_{p=1}^{floor(2 h_i sqrt(lambda)/pi)}
 *         N_BC(A_i; lambda - (pi p / (2 h_i))^2),
 *     where A_0 = D_{r_1} (Neumann), A_i = (r_i, r_{i+1}) (Neumann-Neumann) for 0 < i < K-1,
 *     and A_{K-1} = (r_{K-1}, a) (Neumann at r_{K-1}, Dirichlet at r_K = a).
 *     Every 2D count N_BC(A_i; mu) is bounded with 100% self-contained elementary Prufer/Rolle
 *     analysis on the Bessel ODE (no external annulus lemma, no Airy functions needed):
 *       - Sub-pillar P2b-unif: uniform polynomial bound valid for ALL gamma in (0, gamma_unif]
 *         (gamma_unif = 0.02) up to x = 65.0 (lambda <= 65.0 * gamma^{-4/3}).
 *       - Sub-pillar P2b-grid: geometric (gamma, x) box-monotone grid certifying
 *         gamma in [0.02, 0.045] up to x = 44.0, gamma in [0.045, 0.065] up to x = 24.0,
 *         and gamma in [0.065, 0.080] up to x = 16.0.
 *
 * Arithmetic: IEEE-754 double directed rounding via <fenv.h> (FE_UPWARD / FE_DOWNWARD),
 * zero libm transcendentals (only +, -, *, /, sqrt), FMA disabled (-ffp-contract=off),
 * -O0 and -O2 outputs verified bit-identical.
 *
 * Build: gcc -O2 -std=c99 -frounding-math -ffp-contract=off -Wall -o pancake_cert \
 *        polya_3d_oblate_pancake_cert.c -lm
 */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FENV_ACCESS ON

typedef struct { double lo, hi; } iv;

/* All operations below assume FE_UPWARD is active (set once at startup)! */
static double up_add(double a, double b) { return a + b; }
static double dn_add(double a, double b) { return -((-a) + (-b)); }
static double up_mul(double a, double b) { return a * b; }
static double dn_mul(double a, double b) { return -((-a) * b); }
static double up_div(double a, double b) { return a / b; }
static double dn_div(double a, double b) { return -((-a) / b); }
static double up_sqrt(double a) { return sqrt(a); }
static double dn_sqrt(double a) {
    if (a <= 0.0) return 0.0;
    double s = sqrt(a);
    return -((-a) / s);
}

static iv ivd(double x) { iv r = {x, x}; return r; }
static iv iv_add(iv a, iv b) { iv r = {dn_add(a.lo, b.lo), up_add(a.hi, b.hi)}; return r; }
static iv iv_sub(iv a, iv b) { iv r = {dn_add(a.lo, -b.hi), up_add(a.hi, -b.lo)}; return r; }
static double mn4(double a, double b, double c, double d) { double m = a; if (b < m) m = b; if (c < m) m = c; if (d < m) m = d; return m; }
static double mx4(double a, double b, double c, double d) { double m = a; if (b > m) m = b; if (c > m) m = c; if (d > m) m = d; return m; }
static iv iv_mul(iv a, iv b) {
    iv r = {mn4(dn_mul(a.lo, b.lo), dn_mul(a.lo, b.hi), dn_mul(a.hi, b.lo), dn_mul(a.hi, b.hi)),
            mx4(up_mul(a.lo, b.lo), up_mul(a.lo, b.hi), up_mul(a.hi, b.lo), up_mul(a.hi, b.hi))};
    return r;
}
static iv iv_div(iv a, iv b) {
    if (!(b.lo > 0)) { fprintf(stderr, "iv_div: denominator not positive\n"); exit(2); }
    iv r = {mn4(dn_div(a.lo, b.lo), dn_div(a.lo, b.hi), dn_div(a.hi, b.lo), dn_div(a.hi, b.hi)),
            mx4(up_div(a.lo, b.lo), up_div(a.lo, b.hi), up_div(a.hi, b.lo), up_div(a.hi, b.hi))};
    return r;
}
static iv iv_sqrt(iv a) {
    iv r = {a.lo > 0 ? dn_sqrt(a.lo) : 0.0, a.hi > 0 ? up_sqrt(a.hi) : 0.0};
    return r;
}

static iv IV_PI;
static iv IV_LN2;
#define MAX_M_TBL 1024
static iv M43_TBL[MAX_M_TBL];

static iv iv_atan_small(iv u) {
    if (u.lo < 0 || u.hi > 0.21) { fprintf(stderr, "atan_small out of range\n"); exit(2); }
    iv u2 = iv_mul(u, u), p = u, s = ivd(0.0);
    for (int k = 0; k < 10; k++) {
        iv t = iv_div(p, ivd(2.0 * k + 1.0));
        s = (k % 2 == 0) ? iv_add(s, t) : iv_sub(s, t);
        p = iv_mul(p, u2);
    }
    iv rem = iv_div(p, ivd(21.0));
    iv r = {dn_add(s.lo, -rem.hi), up_add(s.hi, rem.hi)};
    return r;
}

static iv iv_atan01(iv u) {
    iv one = ivd(1.0);
    for (int j = 0; j < 2; j++) {
        iv d = iv_add(one, iv_sqrt(iv_add(one, iv_mul(u, u))));
        u = iv_div(u, d);
    }
    return iv_mul(ivd(4.0), iv_atan_small(u));
}

static iv iv_acos(iv t) {
    if (t.lo < 0) t.lo = 0;
    if (t.hi > 1) t.hi = 1;
    if (t.lo > 1) t.lo = 1;
    iv one = ivd(1.0);
    iv q = iv_div(iv_sub(one, t), iv_add(one, t));
    if (q.lo < 0) q.lo = 0;
    return iv_mul(ivd(2.0), iv_atan01(iv_sqrt(q)));
}

/* ln(t) for t in [0.7, 1.45]: u = (t-1)/(t+1), |u| <= 0.184, 9-term odd series */
static iv iv_log_reduced(double t) {
    iv tv = ivd(t), one = ivd(1.0);
    iv u = iv_div(iv_sub(tv, one), iv_add(tv, one));
    iv u2 = iv_mul(u, u);
    iv p = u, s = ivd(0.0);
    for (int k = 0; k < 9; k++) {
        iv term = iv_div(p, ivd(2.0 * k + 1.0));
        s = iv_add(s, term);
        p = iv_mul(p, u2);
    }
    /* tail <= 2 * |p| / (19 * (1 - u2.hi)) */
    iv absp = {0.0, (fabs(p.lo) > fabs(p.hi)) ? fabs(p.lo) : fabs(p.hi)};
    iv den = iv_mul(ivd(19.0), iv_sub(one, u2));
    iv rem = iv_div(iv_mul(ivd(2.0), absp), den);
    iv res = iv_mul(ivd(2.0), s);
    res.lo = dn_add(res.lo, -rem.hi);
    res.hi = up_add(res.hi, rem.hi);
    return res;
}

static iv iv_log_pt(double t) {
    if (!(t > 0.0)) { fprintf(stderr, "iv_log_pt: non-positive %g\n", t); exit(2); }
    int k = 0;
    while (t > 1.414213562373095) { t *= 0.5; k++; }
    while (t < 0.7071067811865475) { t *= 2.0; k--; }
    iv lr = iv_log_reduced(t);
    if (k == 0) return lr;
    return iv_add(lr, iv_mul(ivd((double)k), IV_LN2));
}

static iv iv_log(iv x) {
    if (!(x.lo > 0.0)) { fprintf(stderr, "iv_log: non-positive interval [%g,%g]\n", x.lo, x.hi); exit(2); }
    iv a = iv_log_pt(x.lo);
    iv b = iv_log_pt(x.hi);
    iv r = {a.lo, b.hi};
    return r;
}

static iv iv_cbrt(iv x) {
    /* Fast deterministic Newton seed (zero libm) + exact interval verification y^3 in [x.lo, x.hi] */
    if (x.lo < 0.0) { fprintf(stderr, "iv_cbrt: negative\n"); exit(2); }
    if (x.hi == 0.0) return ivd(0.0);
    int e_lo = 0, e_hi = 0;
    frexp(x.lo > 0.0 ? x.lo : x.hi, &e_lo);
    frexp(x.hi, &e_hi);
    double y0 = ldexp(1.0, e_lo / 3);
    double t = x.lo > 0.0 ? x.lo : x.hi;
    for (int it = 0; it < 10; it++) y0 = (2.0 * y0 + t / (y0 * y0)) / 3.0;
    double y1 = ldexp(1.0, e_hi / 3);
    for (int it = 0; it < 10; it++) y1 = (2.0 * y1 + x.hi / (y1 * y1)) / 3.0;
    double r_lo = (x.lo == 0.0) ? 0.0 : y0;
    while (r_lo > 0.0 && up_mul(up_mul(r_lo, r_lo), r_lo) > x.lo) r_lo = nextafter(r_lo, 0.0);
    double r_hi = y1;
    while (dn_mul(dn_mul(r_hi, r_hi), r_hi) < x.hi) r_hi = nextafter(r_hi, INFINITY);
    iv r = {r_lo, r_hi};
    return r;
}

static void init_constants(void) {
    IV_PI.lo = 3.141592653589793115997963468544185161590576171875;
    IV_PI.hi = nextafter(IV_PI.lo, 4.0);
    /* ln(2) = 2 * sum_{k=0}^{29} (1/3)^{2k+1}/(2k+1) */
    iv u = iv_div(ivd(1.0), ivd(3.0));
    iv u2 = iv_mul(u, u);
    iv p = u, s = ivd(0.0);
    for (int k = 0; k < 30; k++) {
        s = iv_add(s, iv_div(p, ivd(2.0 * k + 1.0)));
        p = iv_mul(p, u2);
    }
    /* remainder <= 2 * p / (61 * (8/9)) */
    iv rem = iv_div(iv_mul(ivd(2.0), p), iv_mul(ivd(61.0), iv_div(ivd(8.0), ivd(9.0))));
    IV_LN2 = iv_mul(ivd(2.0), s);
    IV_LN2.lo = dn_add(IV_LN2.lo, -rem.hi);
    IV_LN2.hi = up_add(IV_LN2.hi, rem.hi);
    M43_TBL[0] = ivd(0.0);
    for (int m = 1; m < MAX_M_TBL; m++) {
        iv mv = ivd((double)m);
        M43_TBL[m] = iv_mul(mv, iv_cbrt(mv));
    }
}

static double W_lo(double x) {
    /* (2 / (9 pi)) x^{3/2} rounded down */
    double s = dn_sqrt(x);
    double x32 = dn_mul(x, s);
    double c = dn_div(2.0, up_mul(9.0, IV_PI.hi));
    return dn_mul(c, x32);
}

/* =========================================================================
 * Part P2a: Single Enclosing Cylinder D_a x (-c_ax, c_ax) for ALL gamma in (0, 1]
 * ========================================================================= */
static int certify_p2a_cylinder(double x_cyl, double *min_rel_margin_out, long *cells_out) {
    double x = 2.46;
    double h = 0.0002;
    long cells = 0;
    double min_rel = 1e30;
    iv pi2 = iv_mul(IV_PI, IV_PI);
    iv quarter = ivd(0.25);
    while (x < x_cyl) {
        double x2 = up_mul(x, 1.0 + h);
        if (x2 > x_cyl) x2 = x_cyl;
        double Wl = W_lo(x);
        /* LHS upper bound at x2: sum_{p>=1} (1/4) (x2 - pi^2 p^2 / 4)_+ */
        double lhs_hi = 0.0;
        for (int p = 1; ; p++) {
            iv p2 = ivd((double)p * (double)p);
            iv thr = iv_mul(quarter, iv_mul(pi2, p2));
            if (x2 <= thr.lo) break;
            double diff_hi = up_add(x2, -thr.lo);
            lhs_hi = up_add(lhs_hi, up_mul(0.25, diff_hi));
        }
        if (!(lhs_hi <= Wl)) {
            fprintf(stderr, "P2a failed at [%.6f, %.6f]: lhs_hi=%.12g > W_lo=%.12g\n", x, x2, lhs_hi, Wl);
            return 0;
        }
        double rel = dn_div(dn_add(Wl, -lhs_hi), Wl);
        if (rel < min_rel) min_rel = rel;
        x = x2;
        cells++;
    }
    *min_rel_margin_out = min_rel;
    *cells_out = cells;
    return 1;
}

/* =========================================================================
 * Part P2b-uniform: Uniform-in-gamma <= gamma_unif polynomial bound
 * Partition u_i = sqrt(i / K), i = 0..K.
 * ========================================================================= */
static double p2b_unif_rhs_hi(double x, double g0, int K) {
    iv pi_iv = IV_PI;
    iv pi2 = iv_mul(pi_iv, pi_iv);
    iv g0_iv = ivd(g0);
    iv g0_43 = iv_mul(g0_iv, iv_cbrt(g0_iv));
    iv g0_2 = iv_mul(g0_iv, g0_iv);
    iv g0_ln_g0 = iv_mul(g0_iv, iv_log(iv_div(ivd(1.0), g0_iv))); /* g0 * ln(1/g0) */
    iv g0_43_ln_g0 = iv_mul(g0_43, iv_log(iv_div(ivd(1.0), g0_iv)));
    iv sqrt2 = iv_sqrt(ivd(2.0));
    iv sliv_const = iv_div(sqrt2, pi_iv);

    double tot_hi = 0.0;
    for (int i = 0; i < K; i++) {
        iv u1_sq = iv_div(ivd((double)i), ivd((double)K));
        iv u2_sq = iv_div(ivd((double)(i + 1)), ivd((double)K));
        iv u1 = iv_sqrt(u1_sq);
        iv u2 = iv_sqrt(u2_sq);
        iv hi2 = iv_sub(ivd(1.0), u1_sq); /* 1 - u1^2 */
        /* Cut off loop cleanly when pi^2 p^2 / 4 >= x * hi2.hi */
        iv rhs_p = iv_mul(ivd(4.0 * x), hi2);
        int is_outer = (i == K - 1);

        /* Precompute static annulus geometry intervals for i > 0 */
        iv A = iv_mul(ivd(0.25), iv_sub(u2_sq, u1_sq));
        iv alpha, L, log_int, B_base, C0_base;
        if (i == 0) {
            iv two5 = ivd(2.5);
            B_base = iv_mul(iv_add(two5, iv_div(ivd(1.0), pi_iv)), u2);
            C0_base = ivd(1.25);
        } else {
            alpha = iv_div(u2, u1);
            L = iv_log(alpha);
            /* log_int = (u1/(2*pi))*(ln((alpha^2-1)/4) + alpha*ln((alpha+1)/(alpha-1))) */
            iv a2m1_4 = iv_div(iv_sub(iv_mul(alpha, alpha), ivd(1.0)), ivd(4.0));
            iv ap1_am1 = iv_div(iv_add(alpha, ivd(1.0)), iv_sub(alpha, ivd(1.0)));
            log_int = iv_mul(iv_div(u1, iv_mul(ivd(2.0), pi_iv)),
                             iv_add(iv_log(a2m1_4), iv_mul(alpha, iv_log(ap1_am1))));
            iv mult_u2 = is_outer ? ivd(1.0) : ivd(2.0);
            B_base = iv_add(iv_div(iv_sub(u2, u1), pi_iv), iv_add(iv_mul(mult_u2, u2), log_int));
            C0_base = iv_add(ivd(1.0), iv_div(L, iv_mul(ivd(2.0), pi_iv)));
        }

        for (int p = 1; ; p++) {
            iv p2 = ivd((double)p * (double)p);
            iv lhs_p = iv_mul(pi2, p2);
            if (lhs_p.lo >= rhs_p.hi) break;
            iv thr = iv_div(lhs_p, iv_mul(ivd(4.0), hi2));
            if (x <= thr.lo) break;
            iv arg = {dn_add(x, -thr.hi) > 0.0 ? dn_add(x, -thr.hi) : 0.0, up_add(x, -thr.lo)};
            iv Rp = iv_sqrt(arg);
            if (i == 0) {
                iv term = iv_add(iv_mul(A, arg),
                                 iv_add(iv_mul(g0_iv, iv_mul(B_base, Rp)),
                                        iv_mul(g0_2, C0_base)));
                tot_hi = up_add(tot_hi, term.hi);
            } else {
                /* Upper bound on ln_+( u2 * (Rp/g)^{1/3} / (sqrt(2)*u1^{2/3}) ) for g in (0, g0]:
                   Since g * ln(1/g) <= g0 * ln(1/g0) for g <= g0 < 1/e,
                   g * (sliv_const + (1/(6pi))*ln(u2^3 * Rp / (2*sqrt(2)*u1^2 * g)))
                     <= g0 * (sliv_const + (1/(6pi))*ln_+(u2^3*Rp/(2*sqrt(2)*u1^2))) + (1/(6pi)) * g0_ln_g0. */
                iv u1_23 = iv_mul(iv_cbrt(u1), iv_cbrt(u1));
                iv arg_s = iv_div(iv_mul(u2, iv_cbrt(Rp)), iv_mul(sqrt2, u1_23));
                iv ln_s = (arg_s.hi > 1.0) ? iv_log(arg_s) : ivd(0.0);
                if (ln_s.lo < 0.0) ln_s.lo = 0.0;
                iv sliv_no_g = iv_add(sliv_const, iv_div(ln_s, iv_mul(ivd(2.0), pi_iv)));
                iv sliv_g = iv_add(iv_mul(g0_iv, sliv_no_g), iv_div(g0_ln_g0, iv_mul(ivd(6.0), pi_iv)));

                /* Coefficient of 2*(u2-u1)*Rp is sliv_g */
                iv term_sliv = iv_mul(iv_mul(ivd(2.0), iv_sub(u2, u1)), iv_mul(sliv_g, Rp));

                /* (u1*R)^{1/3} term: 2 * u1^{1/3} * Rp^{1/3} * g^{2/3} * (g * sliv) <= 2*u1^{1/3}*Rp^{1/3} * (g0_43*sliv_no_g + g0_43_ln_g0/(6pi)) */
                iv u1_13 = iv_cbrt(u1);
                iv Rp_13 = iv_cbrt(Rp);
                iv sliv_g43 = iv_add(iv_mul(g0_43, sliv_no_g), iv_div(g0_43_ln_g0, iv_mul(ivd(6.0), pi_iv)));
                iv term_r13 = iv_mul(iv_mul(ivd(2.0), iv_mul(u1_13, Rp_13)), sliv_g43);

                /* Constant term: g^2 * (C0_base + 4*sliv_const + (2/pi)*ln_+(u2*Rp/sqrt(2)) + (1/(2pi))*ln_+(u2*Rp/sqrt(2))) + g^2*ln(1/g)*(5/(2pi)) */
                iv arg_0 = iv_div(iv_mul(u2, Rp), sqrt2);
                iv ln_0 = (arg_0.hi > 1.0) ? iv_log(arg_0) : ivd(0.0);
                if (ln_0.lo < 0.0) ln_0.lo = 0.0;
                iv g2_ln_g = iv_mul(g0_2, iv_log(iv_div(ivd(1.0), g0_iv)));
                iv term_c0 = iv_add(
                    iv_mul(g0_2, iv_add(C0_base, iv_add(iv_mul(ivd(4.0), sliv_const),
                                                        iv_mul(iv_div(ivd(2.5), pi_iv), ln_0)))),
                    iv_mul(iv_div(ivd(2.5), pi_iv), g2_ln_g));

                iv term = iv_add(iv_mul(A, arg),
                                 iv_add(iv_mul(g0_iv, iv_mul(B_base, Rp)),
                                        iv_add(term_sliv, iv_add(term_r13, term_c0))));
                tot_hi = up_add(tot_hi, term.hi);
            }
        }
    }
    return tot_hi;
}

static int certify_p2b_uniform(double g0, double x_start, double x_end, int K,
                               double *min_rel_margin_out, long *cells_out) {
    double x = x_start, h = 0.002;
    long cells = 0;
    double min_rel = 1e30;
    while (x < x_end) {
        double x2 = up_mul(x, 1.0 + h);
        if (x2 > x_end) x2 = x_end;
        double Wl = W_lo(x);
        double rhs = p2b_unif_rhs_hi(x2, g0, K);
        if (!(rhs <= Wl)) {
            fprintf(stderr, "P2b-unif failed at g0=%.4f [%.4f, %.4f]: rhs=%.10g > Wl=%.10g\n", g0, x, x2, rhs, Wl);
            return 0;
        }
        double rel = dn_div(dn_add(Wl, -rhs), Wl);
        if (rel < min_rel) min_rel = rel;
        x = x2;
        cells++;
    }
    *min_rel_margin_out = min_rel;
    *cells_out = cells;
    return 1;
}

/* =========================================================================
 * Part P2b-grid: Exact outward-rounded Prufer annulus integer count on (gamma, x) boxes
 * ========================================================================= */
/* Upper bound on G_R(nu) = (sqrt(R^2 - nu^2) - nu*acos(nu/R)) / pi */
static double G_hi_iv(iv R, double nu) {
    if (R.hi <= nu) return 0.0;
    iv nv = ivd(nu);
    iv s = iv_sqrt(iv_sub(iv_mul(R, R), iv_mul(nv, nv)));
    iv ac = iv_acos(iv_div(nv, R));
    iv num = iv_sub(s, iv_mul(nv, ac));
    double nhi = num.hi > 0.0 ? num.hi : 0.0;
    return up_div(nhi, IV_PI.lo);
}

static double G_lo_iv(iv R, double nu) {
    if (R.lo <= nu) return 0.0;
    iv nv = ivd(nu);
    iv s = iv_sqrt(iv_sub(iv_mul(R, R), iv_mul(nv, nv)));
    iv ac = iv_acos(iv_div(nv, R));
    iv num = iv_sub(s, iv_mul(nv, ac));
    double nlo = num.lo > 0.0 ? num.lo : 0.0;
    return dn_div(nlo, IV_PI.hi);
}

static long annulus_prufer_ub_iv(iv u1, iv u2, iv R_p, int is_disk, int is_outer) {
    if (is_disk) {
        iv R = iv_mul(u2, R_p);
        /* m = 0: 1 + floor(R/pi + 0.25) */
        long tot = 1 + (long)floor(up_add(up_div(R.hi, IV_PI.lo), 0.25));
        for (long m = 1; (double)m < R.hi; m++) {
            double gh = G_hi_iv(R, (double)m);
            tot += 2 * (1 + (long)floor(up_add(gh, 0.25)));
        }
        return tot;
    }
    iv L = iv_log(iv_div(u2, u1));
    iv kr1 = iv_mul(u1, R_p);
    iv kr2 = iv_mul(u2, R_p);
    /* m = 0 */
    iv m0_th = iv_add(iv_div(iv_sub(kr2, kr1), IV_PI), iv_div(L, iv_mul(ivd(2.0), IV_PI)));
    long tot = is_outer ? (long)floor(up_add(m0_th.hi, 0.5)) : (1 + (long)floor(m0_th.hi));
    iv sqrt2 = iv_sqrt(ivd(2.0));
    iv two_pi = iv_mul(ivd(2.0), IV_PI);

    for (long m = 1; (double)m < kr2.hi; m++) {
        iv mv = ivd((double)m);
        iv m2 = iv_mul(mv, mv);
        iv wL = iv_sqrt(iv_sub(iv_mul(kr2, kr2), m2));
        double th_hi;
        if ((double)m < kr1.lo) {
            iv w0 = iv_sqrt(iv_sub(iv_mul(kr1, kr1), m2));
            iv m43 = (m < MAX_M_TBL) ? M43_TBL[m] : iv_mul(mv, iv_cbrt(mv));
            iv thr_w0 = iv_mul(sqrt2, iv_div(m43, iv_sqrt(ivd(1.0)))); /* wait: sqrt(2)*m^{2/3} = sqrt(2*m^{4/3}) */
            thr_w0 = iv_sqrt(iv_mul(ivd(2.0), m43));
            if (w0.lo >= thr_w0.hi) {
                double I_1L_hi = up_add(G_hi_iv(kr2, (double)m), -G_lo_iv(kr1, (double)m));
                iv logt = (wL.hi > w0.lo) ? iv_div(iv_log(iv_div(wL, w0)), two_pi) : ivd(0.0);
                th_hi = up_add(I_1L_hi, logt.hi);
            } else {
                iv kt1_cand = iv_sqrt(iv_add(m2, iv_mul(ivd(2.0), m43)));
                iv kt1 = {kt1_cand.lo < kr2.lo ? kt1_cand.lo : kr2.lo, kt1_cand.hi < kr2.hi ? kt1_cand.hi : kr2.hi};
                iv t1 = iv_log(iv_div(kt1, kr1));
                if (t1.lo < 0.0) t1.lo = 0.0;
                iv w1 = iv_sqrt(iv_sub(iv_mul(kt1, kt1), m2));
                double I_1L_hi = up_add(G_hi_iv(kr2, (double)m), -G_lo_iv(kr1, (double)m));
                /* Note I_1L <= I_{t+,L}, and w1*(t1-0)/pi + I_{t1,L} <= w1*t1/pi + I_{0,L}! */
                iv logt = (wL.hi > w1.lo && w1.lo > 0.0) ? iv_div(iv_log(iv_div(wL, w1)), two_pi) : ivd(0.0);
                iv ph1 = iv_div(iv_mul(w1, t1), IV_PI);
                th_hi = up_add(up_add(ph1.hi, I_1L_hi), logt.hi);
            }
        } else {
            /* kr1.lo <= m < kr2.hi: turning point t* = max(0, ln(m/kr1)) */
            iv m43 = (m < MAX_M_TBL) ? M43_TBL[m] : iv_mul(mv, iv_cbrt(mv));
            iv kt1_cand = iv_sqrt(iv_add(m2, iv_mul(ivd(2.0), m43)));
            iv kt1 = {kt1_cand.lo < kr2.lo ? kt1_cand.lo : kr2.lo, kt1_cand.hi < kr2.hi ? kt1_cand.hi : kr2.hi};
            /* t1 - t* <= ln(kt1 / m) (and if m < kr1, even smaller!) */
            iv dt = iv_log(iv_div(kt1, mv));
            if (dt.lo < 0.0) dt.lo = 0.0;
            iv w1 = iv_sqrt(iv_sub(iv_mul(kt1, kt1), m2));
            /* Note I_{t1,L} <= I_{t+,L} = G_{kr2}(m) - G_{kr1}(m) */
            double I_1L_hi = up_add(G_hi_iv(kr2, (double)m), -G_lo_iv(kr1, (double)m));
            iv logt = (wL.hi > w1.lo && w1.lo > 0.0) ? iv_div(iv_log(iv_div(wL, w1)), two_pi) : ivd(0.0);
            iv ph1 = iv_div(iv_mul(w1, dt), IV_PI);
            th_hi = up_add(up_add(ph1.hi, I_1L_hi), logt.hi);
        }
        if (is_outer) {
            tot += 2 * (long)floor(up_add(th_hi, 0.5));
        } else {
            tot += 2 * (1 + (long)floor(th_hi));
        }
    }
    return tot;
}

static long p2b_box_ub_iv(double g1, double x2, int K) {
    iv g1_iv = ivd(g1);
    iv pi2 = iv_mul(IV_PI, IV_PI);
    long tot = 0;
    for (int i = 0; i < K; i++) {
        iv u1_sq = iv_div(ivd((double)i), ivd((double)K));
        iv u2_sq = iv_div(ivd((double)(i + 1)), ivd((double)K));
        iv u1 = iv_sqrt(u1_sq);
        iv u2 = iv_sqrt(u2_sq);
        iv hi2 = iv_sub(ivd(1.0), u1_sq);
        iv rhs_p = iv_mul(ivd(4.0 * x2), hi2);
        for (int p = 1; ; p++) {
            iv p2 = ivd((double)p * (double)p);
            iv lhs_p = iv_mul(pi2, p2);
            if (lhs_p.lo >= rhs_p.hi) break;
            iv thr = iv_div(lhs_p, iv_mul(ivd(4.0), hi2));
            if (x2 <= thr.lo) break;
            iv arg = {dn_add(x2, -thr.hi) > 0.0 ? dn_add(x2, -thr.hi) : 0.0, up_add(x2, -thr.lo)};
            iv Rp = iv_div(iv_sqrt(arg), g1_iv);
            tot += annulus_prufer_ub_iv(u1, u2, Rp, i == 0, i == K - 1);
        }
    }
    return tot;
}

static int certify_p2b_grid_band(double g_start, double g_end, double x_start, double x_end,
                                 int K, double hg_init, double hx_init, double *min_rel_out, long *boxes_out) {
    double g = g_start;
    long boxes = 0;
    double min_rel = 1e30;
    while (g < g_end) {
        double hg = hg_init;
        double g2 = up_mul(g, 1.0 + hg);
        if (g2 > g_end) g2 = g_end;
        /* Adaptive step in (g, x): try current hg, if an x-cell fails at min_hx, halve hg */
        double x = x_start;
        long g_boxes = 0;
        double g_min_rel = min_rel;
        int ok = 1;
        while (x < x_end) {
            double hx = hx_init;
            int cell_ok = 0;
            while (hx >= 0.001) {
                double x2 = up_mul(x, 1.0 + hx);
                if (x2 > x_end) x2 = x_end;
                long ub = p2b_box_ub_iv(g, x2, K);
                double Wl = dn_div(W_lo(x), up_mul(g2, g2));
                if ((double)ub <= Wl) {
                    double rel = dn_div(dn_add(Wl, -(double)ub), Wl);
                    if (rel < g_min_rel) g_min_rel = rel;
                    x = x2;
                    g_boxes++;
                    cell_ok = 1;
                    break;
                }
                hx *= 0.5;
            }
            if (!cell_ok) { ok = 0; break; }
        }
        if (!ok) {
            hg *= 0.5;
            if (hg < 0.0005) {
                fprintf(stderr, "P2b-grid failed at g=%.5f, x=%.4f\n", g, x);
                return 0;
            }
            /* retry with smaller hg */
            g2 = up_mul(g, 1.0 + hg);
            if (g2 > g_end) g2 = g_end;
            x = x_start; g_boxes = 0; g_min_rel = min_rel;
            while (x < x_end) {
                double hx = hx_init; int cell_ok = 0;
                while (hx >= 0.001) {
                    double x2 = up_mul(x, 1.0 + hx); if (x2 > x_end) x2 = x_end;
                    long ub = p2b_box_ub_iv(g, x2, K);
                    double Wl = dn_div(W_lo(x), up_mul(g2, g2));
                    if ((double)ub <= Wl) {
                        double rel = dn_div(dn_add(Wl, -(double)ub), Wl);
                        if (rel < g_min_rel) g_min_rel = rel;
                        x = x2; g_boxes++; cell_ok = 1; break;
                    }
                    hx *= 0.5;
                }
                if (!cell_ok) {
                    fprintf(stderr, "P2b-grid failed at g=[%.5f,%.5f] x=%.4f\n", g, g2, x);
                    return 0;
                }
            }
        }
        min_rel = g_min_rel;
        boxes += g_boxes;
        g = g2;
    }
    *min_rel_out = min_rel;
    *boxes_out = boxes;
    return 1;
}

int main(void) {
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "fesetround failed\n"); return 2; }
    init_constants();

    /* Interval arithmetic self-tests */
    iv l1 = iv_log(ivd(1.0)), l2 = iv_log(ivd(2.0));
    iv a0 = iv_acos(ivd(0.0)), a5 = iv_acos(ivd(0.5));
    iv pih = iv_div(IV_PI, ivd(2.0)), pi3 = iv_div(IV_PI, ivd(3.0));
    iv cb8 = iv_cbrt(ivd(8.0));
    int selftest = (l1.lo <= 0.0 && l1.hi >= 0.0 && l1.hi - l1.lo < 1e-14
                    && l2.lo <= IV_LN2.hi && IV_LN2.lo <= l2.hi && l2.hi - l2.lo < 1e-14
                    && a0.lo <= pih.hi && pih.lo <= a0.hi && a0.hi - a0.lo < 1e-14
                    && a5.lo <= pi3.hi && pi3.lo <= a5.hi && a5.hi - a5.lo < 1e-14
                    && cb8.lo <= 2.0 && cb8.hi >= 2.0 && cb8.hi - cb8.lo < 1e-14);
    if (!selftest) {
        fprintf(stderr, "Interval self-test failed!\n");
        return 1;
    }

    double p2a_rel = 0.0; long p2a_cells = 0;
    if (!certify_p2a_cylinder(12.15, &p2a_rel, &p2a_cells)) return 1;

    double p2u_rel = 0.0; long p2u_cells = 0;
    if (!certify_p2b_uniform(0.02, 12.14, 65.0, 8, &p2u_rel, &p2u_cells)) return 1;

    double b1_rel = 0.0; long b1_boxes = 0;
    if (!certify_p2b_grid_band(0.02, 0.045, 12.14, 44.0, 6, 0.015, 0.04, &b1_rel, &b1_boxes)) return 1;

    double b2_rel = 0.0; long b2_boxes = 0;
    if (!certify_p2b_grid_band(0.045, 0.065, 12.14, 24.0, 4, 0.015, 0.04, &b2_rel, &b2_boxes)) return 1;

    double b3_rel = 0.0; long b3_boxes = 0;
    if (!certify_p2b_grid_band(0.065, 0.080, 12.14, 16.0, 3, 0.015, 0.04, &b3_rel, &b3_boxes)) return 1;

    fesetround(FE_TONEAREST);
    printf("{\n");
    printf("  \"certificate\": \"polya_3d_oblate_pancake_p2\",\n");
    printf("  \"method\": \"C99 fenv directed rounding, zero libm transcendentals, enclosing cylinder (FLPS 2D) + elementary Prufer coaxial annular slicing\",\n");
    printf("  \"interval_selftest_ok\": true,\n");
    printf("  \"p2a_cylinder\": {\n");
    printf("    \"gamma_min\": 0.0, \"gamma_max\": 1.0, \"x_max_certified\": \"12.15\",\n");
    printf("    \"cells\": %ld, \"min_rel_margin\": %.9f\n", p2a_cells, p2a_rel);
    printf("  },\n");
    printf("  \"p2b_bands\": [\n");
    fesetround(FE_DOWNWARD);
    printf("    {\"name\": \"uniform_tiny_gamma\", \"gamma_lo\": \"0\", \"gamma_hi\": \"0.02\", \"x_lo\": \"12.14\", \"x_hi\": \"65.0\", \"K\": 8, \"cells\": %ld, \"min_rel_margin\": %.9f},\n",
           p2u_cells, p2u_rel);
    printf("    {\"name\": \"grid_band_1\", \"gamma_lo\": \"0.02\", \"gamma_hi\": \"0.045\", \"x_lo\": \"12.14\", \"x_hi\": \"44.0\", \"K\": 6, \"cells\": %ld, \"min_rel_margin\": %.9f},\n",
           b1_boxes, b1_rel);
    printf("    {\"name\": \"grid_band_2\", \"gamma_lo\": \"0.045\", \"gamma_hi\": \"0.065\", \"x_lo\": \"12.14\", \"x_hi\": \"24.0\", \"K\": 4, \"cells\": %ld, \"min_rel_margin\": %.9f},\n",
           b2_boxes, b2_rel);
    printf("    {\"name\": \"grid_band_3\", \"gamma_lo\": \"0.065\", \"gamma_hi\": \"0.080\", \"x_lo\": \"12.14\", \"x_hi\": \"16.0\", \"K\": 3, \"cells\": %ld, \"min_rel_margin\": %.9f}\n",
           b3_boxes, b3_rel);
    printf("  ]\n");
    printf("}\n");
    return 0;
}
