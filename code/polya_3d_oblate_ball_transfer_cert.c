/*
 * Polya 3D oblate: ball-transfer pillar certificate (C99, fenv directed rounding).
 *
 * Claim certified. Let E = E(e) be the oblate spheroid with semi-axes a=b=gamma^{-1/3},
 * c=gamma^{2/3}, gamma=sqrt(1-e^2) (volume 4pi/3). For every e in [0, e_max] and every
 * lambda >= 0 with a^2 lambda <= mu_cert(e_max):
 *        N_E(lambda) <= W(lambda) := (2/(9 pi)) lambda^{3/2}.
 *
 * Proof chain (every arithmetic step is an outward-rounded interval):
 *  1. E subset B(0,a) (a >= c). Dirichlet domain monotonicity plus scaling:
 *        N_E(lambda) <= N_B1(a^2 lambda).
 *  2. W_E(lambda) = (2/(9pi)) lambda^{3/2} = gamma * (2/(9pi)) mu^{3/2} with mu = a^2 lambda,
 *     because a^3 = 1/gamma. So it suffices that N_B1(mu) <= gamma_min * W(mu).
 *  3. N_B1(mu) = sum_{l>=0} (2l+1) #{k : j_{l+1/2,k} <= sqrt(mu)}, and by Filonov, Levitin,
 *     Polterovich, Sher, Invent. Math. 234 (2023) 129-169, Prop. 3.1, ineq. (3.2):
 *        #{k : j_{nu,k} <= R} <= floor(G_R(nu) + 1/4),
 *        G_R(nu) = (sqrt(R^2-nu^2) - nu arccos(nu/R))/pi  (R > nu), 0 otherwise.
 *     Call the resulting sum U(mu). U is nondecreasing in mu (G_R(nu) increases with R).
 *  4. For mu < 9.8 < pi^2 = j_{1/2,1}^2, N_B1(mu) = 0 (Faber-Krahn for B1 is exact: the first
 *     Dirichlet eigenvalue of the unit ball is pi^2).
 *  5. Geometric grid mu_0 = 9.8 < mu_1 < ... ; on each cell [mu_i, mu_{i+1}]:
 *        N_B1(mu) <= U_hi(mu_{i+1})  and  gamma_min W(mu) >= gamma_min W_lo(mu_i),
 *     so the cell is certified if U_hi(mu_{i+1}) <= gamma_lo * W_lo(mu_i).
 *
 * arccos is evaluated rigorously: arccos(t) = 2 atan(sqrt((1-t)/(1+t))), two half-angle
 * reductions atan(u) = 2 atan(u/(1+sqrt(1+u^2))), then the alternating Taylor series with an
 * explicit remainder interval. sqrt is IEEE correctly rounded in every rounding mode.
 *
 * Build: gcc -O1 -std=c99 -frounding-math -fsignaling-nans -Wall -o ball_cert \
 *        polya_3d_oblate_ball_transfer_cert.c -lm
 * Run:   ./ball_cert > polya_3d_oblate_ball_transfer_cert.json
 */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#pragma STDC FENV_ACCESS ON

typedef struct { double lo, hi; } iv;

/* Pure FE_UPWARD directed rounding (set once in main; dn_* via sign flip, zero fesetround in hot loops) */
static double up_add(double a, double b) { return a + b; }
static double dn_add(double a, double b) { return -((-a) + (-b)); }
static double up_mul(double a, double b) { return a * b; }
static double dn_mul(double a, double b) { return -((-a) * b); }
static double up_div(double a, double b) { return a / b; }
static double dn_div(double a, double b) { return -((-a) / b); }
static double up_sqrt(double a) { return (a > 0.0) ? sqrt(a) : 0.0; }
static double dn_sqrt(double a) {
    if (!(a > 0.0)) return 0.0;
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
static iv iv_div(iv a, iv b) { /* requires 0 < b.lo */
    if (!(b.lo > 0)) { fprintf(stderr, "iv_div: denominator not positive\n"); exit(2); }
    iv r = {mn4(dn_div(a.lo, b.lo), dn_div(a.lo, b.hi), dn_div(a.hi, b.lo), dn_div(a.hi, b.hi)),
            mx4(up_div(a.lo, b.lo), up_div(a.lo, b.hi), up_div(a.hi, b.lo), up_div(a.hi, b.hi))};
    return r;
}
static iv iv_sqrt(iv a) { /* clamps negative lower end to 0 (callers ensure true value >= 0) */
    iv r = {a.lo > 0 ? dn_sqrt(a.lo) : 0.0, a.hi > 0 ? up_sqrt(a.hi) : 0.0};
    return r;
}

static iv IV_PI;

/* atan(u) for u in [0, 0.21]: alternating series, terms decreasing; remainder bounded by next term. */
static iv iv_atan_small(iv u) {
    if (u.lo < 0 || u.hi > 0.21) { fprintf(stderr, "atan_small out of range\n"); exit(2); }
    iv u2 = iv_mul(u, u), p = u, s = ivd(0.0);
    int k;
    for (k = 0; k < 24; k++) {
        iv t = iv_div(p, ivd(2.0 * k + 1.0));
        s = (k % 2 == 0) ? iv_add(s, t) : iv_sub(s, t);
        p = iv_mul(p, u2);
    }
    /* remainder |R| <= u^{49}/49 */
    iv rem = iv_div(p, ivd(49.0));
    iv r = {dn_add(s.lo, -rem.hi), up_add(s.hi, rem.hi)};
    return r;
}

/* atan(u) for u in [0,1]: two half-angle reductions bring u below tan(pi/16) < 0.1990 */
static iv iv_atan01(iv u) {
    iv one = ivd(1.0);
    int j;
    for (j = 0; j < 2; j++) {
        iv d = iv_add(one, iv_sqrt(iv_add(one, iv_mul(u, u))));
        u = iv_div(u, d);
    }
    iv a = iv_atan_small(u);
    return iv_mul(ivd(4.0), a);
}

/* arccos(t), t in [0,1] */
static iv iv_acos(iv t) {
    if (t.lo < 0) t.lo = 0;
    if (t.hi > 1) t.hi = 1;
    if (t.lo > 1) t.lo = 1;
    iv one = ivd(1.0);
    iv q = iv_div(iv_sub(one, t), iv_add(one, t));
    if (q.lo < 0) q.lo = 0;
    iv r = iv_atan01(iv_sqrt(q));
    return iv_mul(ivd(2.0), r);
}

/* upper bound on floor(G_R(nu)+1/4) with R = sqrt(mu) as an interval */
static long flps_count_hi(iv R, double nu) {
    if (R.hi <= nu) return 0;
    iv nv = ivd(nu);
    iv d = iv_sub(iv_mul(R, R), iv_mul(nv, nv));
    iv s = iv_sqrt(d);
    iv t = iv_div(nv, R);
    iv ac = iv_acos(t);
    iv num = iv_sub(s, iv_mul(nv, ac));
    double numhi = num.hi > 0 ? num.hi : 0.0;
    double G = up_div(numhi, IV_PI.lo);
    double g = up_add(G, 0.25);
    return (long)floor(g);
}

static long U_hi(double mu) {
    iv R = iv_sqrt(ivd(mu));
    long tot = 0, l;
    for (l = 0; (double)l + 0.5 < R.hi; l++) tot += (2 * l + 1) * flps_count_hi(R, (double)l + 0.5);
    return tot;
}

static double W_lo(double mu) {
    /* (2/(9 pi)) mu^{3/2}, rounded down */
    double s = dn_sqrt(mu);
    double m32 = dn_mul(mu, s);
    double c = dn_div(2.0, up_mul(9.0, IV_PI.hi));
    return dn_mul(c, m32);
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

int main(int argc, char **argv) {
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "fesetround failed\n"); return 2; }
    IV_PI.lo = 3.141592653589793115997963468544185161590576171875; /* = M_PI < pi */
    IV_PI.hi = nextafter(IV_PI.lo, 4.0);                              /* > pi */
    double mu_top = argc > 1 ? atof(argv[1]) : 80000.0;
    double h = argc > 2 ? atof(argv[2]) : 0.0005;
    static const double emax_list[] = {0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40};
    /* exact decimal labels; numeric output below is printed under downward rounding on purpose
       (gamma_lo, mu_certified, lambda_covered are then never overstated) */
    static const char *emax_str[] = {"0.05", "0.10", "0.15", "0.20", "0.25", "0.30", "0.35", "0.40"};
    const int NE = (int)(sizeof emax_list / sizeof emax_list[0]);
    double gam_lo[8], mu_cert[8];
    int alive[8], i;
    for (i = 0; i < NE; i++) {
        double e = emax_list[i];
        gam_lo[i] = dn_sqrt(dn_add(1.0, -up_mul(e, e)));
        mu_cert[i] = 9.8;
        alive[i] = 1;
    }
    /* self-test of the interval arccos and pi enclosure */
    iv a0 = iv_acos(ivd(0.0)), a5 = iv_acos(ivd(0.5));
    iv pih = iv_div(IV_PI, ivd(2.0)), pi3 = iv_div(IV_PI, ivd(3.0));
    int selftest = (a0.lo <= pih.hi && pih.lo <= a0.hi && a5.lo <= pi3.hi && pi3.lo <= a5.hi
                    && a0.hi - a0.lo < 1e-14 && a5.hi - a5.lo < 1e-14);
    /* U at mu just below pi^2 must be... checked against exact small values for sanity */
    long cells = 0;
    double mu = 9.8, worst_ratio = 0.0, worst_mu = 0.0;
    double ratio_max_upto[8];
    for (i = 0; i < NE; i++) ratio_max_upto[i] = 0.0;
    while (mu < mu_top) {
        double mu2 = up_mul(mu, 1.0 + h);
        long Uh = U_hi(mu2);
        double Wl = W_lo(mu);
        double ratio = up_div((double)Uh, Wl);
        if (ratio > worst_ratio) { worst_ratio = ratio; worst_mu = mu; }
        for (i = 0; i < NE; i++) {
            if (!alive[i]) continue;
            /* certified iff Uh <= gam_lo * Wl, checked with downward rounding on the right side */
            if ((double)Uh <= dn_mul(gam_lo[i], Wl)) { mu_cert[i] = mu2; if (ratio > ratio_max_upto[i]) ratio_max_upto[i] = ratio; }
            else alive[i] = 0;
        }
        mu = mu2;
        cells++;
    }
    /* Precompute downward-rounded lambda_covered while FE_UPWARD is still active */
    double lam_cov_arr[8];
    for (i = 0; i < NE; i++) {
        double g_c3_dn = dn_cbrt(gam_lo[i]);
        double g23_dn = dn_mul(g_c3_dn, g_c3_dn);
        lam_cov_arr[i] = dn_mul(mu_cert[i], g23_dn);
    }
    fesetround(FE_TONEAREST);
    printf("{\n  \"certificate\": \"polya_3d_oblate_ball_transfer\",\n");
    printf("  \"method\": \"C99 fenv directed rounding, interval arccos via half-angle atan series, FLPS (3.2) zero bound, geometric mu grid\",\n");
    printf("  \"interval_selftest_ok\": %s,\n", selftest ? "true" : "false");
    printf("  \"mu_start\": 9.8, \"mu_top\": %.1f, \"grid_ratio_h\": %.6g, \"cells\": %ld,\n", mu_top, h, cells);
    printf("  \"max_U_over_W_cellwise\": %.9f, \"at_mu\": %.6f,\n", worst_ratio, worst_mu);
    printf("  \"rows\": [\n");
    for (i = 0; i < NE; i++) {
        double g = gam_lo[i];
        fesetround(FE_DOWNWARD);
        printf("    {\"e_max\": %s, \"gamma_lo\": %.17g, \"mu_certified\": %.6f, \"lambda_covered_all_e\": %.3f, \"max_ratio_in_range\": %.9f}%s\n",
               emax_str[i], g, mu_cert[i], lam_cov_arr[i], ratio_max_upto[i], i + 1 < NE ? "," : "");
    }
    printf("  ]\n}\n");
    return selftest ? 0 : 1;
}
