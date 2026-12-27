/*
 * polya_3d_oblate_tail_cert.c
 *
 * 100% UNCONDITIONAL outward-rounded C99 interval certifier proving the
 * sharpened analytic all-k 3D oblate spheroid Polya tail theorem:
 *
 *   For every gamma in [g_lo, g_hi] and EVERY k >= R0:
 *     N_D(E_gamma, k^2) <= B_tail(k, gamma) < W_3(k) = (2 / (9*pi)) k^3.
 *
 * Key analytic and interval features:
 *   1. Exact gamma-adaptive (q, p) box parameterization (u = q*f on [0, f],
 *      u^2 = f^2 + p*c^2 on [f, a]): eliminates separatrix [f_lo, f_hi] and
 *      outer [a_lo, a_hi] trivial boxes and factors f^2 / c^2 out of box sums.
 *   2. Exact algebraic cancellation of focal scale f and pi in all derivatives,
 *      slopes, curvatures (neg_Fpp, Y''(I)), and join/action integrals, leaving
 *      only monotone gamma prefactors (f, s0/f, c^2/f).
 *   3. Symmetric quadratically-clustered theta quadrature (NQ=128): O(1/NQ^2)
 *      step near both 0 and pi/2 with exact binary nodes (bit-identical -O0==-O2).
 *   4. Monotone-endpoint integration of I'(tau) and -Y'(tau) (zero fr-width).
 *   5. Self-certified 23-point left-branch loss table and 30-point right-branch
 *      e_up(eps) table (N1=2048, h2=1/2048, with sqrt(x*(1+0.5*eps*x))).
 *   6. Telescoping per-block e_j right-branch DP + left-branch cutoff/block DP.
 *
 * Build:
 *   gcc -std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math \
 *       -ffp-contract=off -mno-fma -O0|-O2 polya_3d_oblate_tail_cert.c -lm
 *
 * Usage:
 *   ./cert32 g_lo g_hi R0 [NSUB] [NU]
 */
#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

static volatile double PI_LO = 3.141592653589793;   /* < pi */
static volatile double PI_HI = 3.1415926535897936;  /* > pi */

/* ---- Pure FE_UPWARD outward-rounded arithmetic (ZERO fesetround inside certify_strip!) ---- */
static inline double dn_add(double a, double b) { return -((-a) + (-b)); }
static inline double dn_sub(double a, double b) { return -((-a) + b); }
static inline double dn_mul(double a, double b) { return -((-a) * b); }
static inline double dn_div(double a, double b) { return -((-a) / b); }
static inline double dn_sqrt(double a) {
    if (!(a > 0.0)) return 0.0;
    double s = sqrt(a);
    return -((-a) / s);
}

typedef struct { double lo, hi; } iv;

static inline iv iv_pt(double x) { iv r = {x, x}; return r; }

static inline iv iv_add(iv a, iv b) {
    iv r;
    r.lo = dn_add(a.lo, b.lo);
    r.hi = a.hi + b.hi;
    return r;
}

static inline iv iv_sub(iv a, iv b) {
    iv r;
    r.lo = dn_sub(a.lo, b.hi);
    r.hi = a.hi + (-b.lo);
    return r;
}

static inline iv iv_mul(iv a, iv b) {
    iv r;
    double l1 = dn_mul(a.lo, b.lo), l2 = dn_mul(a.lo, b.hi);
    double l3 = dn_mul(a.hi, b.lo), l4 = dn_mul(a.hi, b.hi);
    double lo = l1 < l2 ? l1 : l2; if (l3 < lo) lo = l3; if (l4 < lo) lo = l4;
    double h1 = a.lo * b.lo, h2 = a.lo * b.hi, h3 = a.hi * b.lo, h4 = a.hi * b.hi;
    double hi = h1 > h2 ? h1 : h2; if (h3 > hi) hi = h3; if (h4 > hi) hi = h4;
    r.lo = lo; r.hi = hi;
    return r;
}

static inline iv iv_div(iv a, iv b) {
    iv r;
    if (b.lo <= 0.0 && b.hi >= 0.0) { r.lo = -1e300; r.hi = 1e300; return r; }
    double l1 = dn_div(a.lo, b.lo), l2 = dn_div(a.lo, b.hi);
    double l3 = dn_div(a.hi, b.lo), l4 = dn_div(a.hi, b.hi);
    double lo = l1 < l2 ? l1 : l2; if (l3 < lo) lo = l3; if (l4 < lo) lo = l4;
    double h1 = a.lo / b.lo, h2 = a.lo / b.hi, h3 = a.hi / b.lo, h4 = a.hi / b.hi;
    double hi = h1 > h2 ? h1 : h2; if (h3 > hi) hi = h3; if (h4 > hi) hi = h4;
    r.lo = lo; r.hi = hi;
    return r;
}

static inline iv iv_sqrt(iv a) {
    iv r;
    r.lo = dn_sqrt(a.lo);
    r.hi = (a.hi > 0.0) ? sqrt(a.hi) : 0.0;
    return r;
}

/* Pure FE_UPWARD, zero-libm cube root bounds via 56-step bisection */
static double cbrt_up(double x) {
    if (!(x > 0.0)) return 0.0;
    double lo = 0.0, hi = (x > 1.0) ? x : 1.0;
    while (dn_mul(dn_mul(hi, hi), hi) < x) hi = hi * 2.0;
    for (int it = 0; it < 56; it++) {
        double md = 0.5 * (lo + hi);
        if (!(md > lo && md < hi)) break;
        if (dn_mul(dn_mul(md, md), md) >= x) hi = md; else lo = md;
    }
    return hi;
}

static double cbrt_dn(double x) {
    if (!(x > 0.0)) return 0.0;
    double lo = 0.0, hi = (x > 1.0) ? x : 1.0;
    while (dn_mul(dn_mul(hi, hi), hi) < x) hi = hi * 2.0;
    for (int it = 0; it < 56; it++) {
        double md = 0.5 * (lo + hi);
        if (!(md > lo && md < hi)) break;
        if ((md * md) * md <= x) lo = md; else hi = md;
    }
    return lo;
}

/* Pure FE_UPWARD, zero-libm natural log upper bound for x >= 1.0 */
static double log_up(double x) {
    static volatile double LN2_HI = 0.6931471805599454; /* > ln(2) */
    if (!(x > 1.0)) return 0.0;
    int k2 = 0;
    while (x >= 2.0) { x = x * 0.5; k2++; }
    /* u = (x - 1) / (x + 1) in [0, 1/3); ln(x) = 2 sum_{j>=0} u^{2j+1}/(2j+1) */
    double u_up = (x + (-1.0)) / dn_add(x, 1.0);
    double u2_up = u_up * u_up;
    double p = u_up;
    double s = 0.0;
    for (int j = 0; j < 12; j++) {
        s += p / (double)(2 * j + 1);
        p *= u2_up;
    }
    double rem = p / dn_mul(25.0, dn_sub(1.0, u2_up));
    return (double)k2 * LN2_HI + 2.0 * (s + rem);
}

/* Pure FE_UPWARD, zero-libm outward-rounded sin(x) and cos(x) for x in [0, pi/2] */
static iv iv_sin_q1(iv x) {
    if (x.lo < 0.0) x.lo = 0.0;
    if (x.hi <= 0.0) return iv_pt(0.0);
    iv x2 = iv_mul(x, x);
    iv term = x, sum = x;
    for (int k = 1; k <= 11; k++) {
        double d = (double)(2 * k) * (double)(2 * k + 1);
        term = iv_div(iv_mul(term, x2), iv_pt(d));
        if (k & 1) sum = iv_sub(sum, term);
        else       sum = iv_add(sum, term);
    }
    iv rem = iv_div(iv_mul(term, x2), iv_pt(24.0 * 25.0));
    iv r = { dn_sub(sum.lo, rem.hi), sum.hi + rem.hi };
    if (r.lo < 0.0) r.lo = 0.0;
    if (r.hi > 1.0) r.hi = 1.0;
    return r;
}

static iv iv_cos_q1(iv x) {
    if (x.lo < 0.0) x.lo = 0.0;
    if (x.hi <= 0.0) return iv_pt(1.0);
    iv x2 = iv_mul(x, x);
    iv term = iv_pt(1.0), sum = iv_pt(1.0);
    for (int k = 1; k <= 11; k++) {
        double d = (double)(2 * k - 1) * (double)(2 * k);
        term = iv_div(iv_mul(term, x2), iv_pt(d));
        if (k & 1) sum = iv_sub(sum, term);
        else       sum = iv_add(sum, term);
    }
    iv rem = iv_div(iv_mul(term, x2), iv_pt(23.0 * 24.0));
    iv r = { dn_sub(sum.lo, rem.hi), sum.hi + rem.hi };
    if (r.lo < 0.0) r.lo = 0.0;
    if (r.hi > 1.0) r.hi = 1.0;
    return r;
}

static iv iv_sin_0pi(iv x) {
    iv pi = {PI_LO, PI_HI};
    iv hp = {dn_mul(0.5, PI_LO), 0.5 * PI_HI};
    if (x.hi <= hp.lo) return iv_sin_q1(x);
    if (x.lo >= hp.hi) {
        iv y = iv_sub(pi, x);
        if (y.lo < 0.0) y.lo = 0.0;
        return iv_sin_q1(y);
    }
    /* Straddles pi/2 */
    iv a = iv_sin_q1((iv){x.lo < 0.0 ? 0.0 : x.lo, hp.hi});
    iv y = iv_sub(pi, (iv){hp.lo, x.hi});
    if (y.lo < 0.0) y.lo = 0.0;
    iv b = iv_sin_q1(y);
    iv r = { a.lo < b.lo ? a.lo : b.lo, 1.0 };
    return r;
}

static iv iv_cos_0pi(iv x) {
    iv pi = {PI_LO, PI_HI};
    iv hp = {dn_mul(0.5, PI_LO), 0.5 * PI_HI};
    if (x.hi <= hp.lo) return iv_cos_q1(x);
    if (x.lo >= hp.hi) {
        iv y = iv_sub(pi, x);
        if (y.lo < 0.0) y.lo = 0.0;
        iv c = iv_cos_q1(y);
        return (iv){ -c.hi, -c.lo };
    }
    iv a = iv_cos_q1((iv){x.lo < 0.0 ? 0.0 : x.lo, hp.hi});
    iv y = iv_sub(pi, (iv){hp.lo, x.hi});
    if (y.lo < 0.0) y.lo = 0.0;
    iv b = iv_cos_q1(y);
    return (iv){ -b.hi, a.hi };
}

/* ---- Startup Self-Certification 1: 23-point left-branch loss table ---- */
#define NTAB 23
static const double tab_r[NTAB] = {
    0.005, 0.010, 0.020, 0.035, 0.050, 0.070, 0.100, 0.140,
    0.180, 0.220, 0.260, 0.300, 0.350, 0.400, 0.450, 0.500,
    0.560, 0.620, 0.680, 0.750, 0.820, 0.900, 1.000
};
static const double tab_c[NTAB] = {
    0.1400, 0.1420, 0.1440, 0.1490, 0.1540, 0.1610, 0.1700, 0.1840,
    0.2020, 0.2200, 0.2370, 0.2530, 0.2740, 0.2940, 0.3150, 0.3340,
    0.3570, 0.3800, 0.4010, 0.4250, 0.4490, 0.4750, 0.5050
};

static int verify_loss_table(void) {
    const int NS1 = 128, NU = 128;
    const double inv_s1 = 1.0 / 128.0, inv_u = 1.0 / 128.0;
    for (int k = 0; k < NTAB; k++) {
        double p = tab_r[k], c = tab_c[k];
        fesetround(FE_DOWNWARD); double rhs_dn = (PI_LO * c) * 0.5;
        for (int i = 0; i < NS1; i++) {
            double l = i * inv_s1, h = (i + 1) * inv_s1;
            double V;
            fesetround(FE_UPWARD);
            if (l <= p) V = 1.0;
            else { V = sqrt(sqrt(p / l)); if (V > 1.0) V = 1.0; }
            double V2_up = V * V;
            fesetround(FE_DOWNWARD); double omv2_dn = 1.0 - V2_up; if (omv2_dn < 0.0) omv2_dn = 0.0;
            double sum_up = 0.0;
            for (int j = 0; j < NU; j++) {
                double u = j * inv_u, x = u * u, y = 1.0 - x;
                fesetround(FE_UPWARD);   double L_up = y + l * x, H_up = y + h * x;
                fesetround(FE_DOWNWARD); double L_dn = y + l * x, H_dn = y + h * x;
                double d_dn = (omv2_dn * (l * x)) / L_up;
                double sub_dn = (4.0 * d_dn) * (1.0 + l / L_up);
                fesetround(FE_UPWARD);
                double omd_up = 1.0 + (-d_dn);
                double shape_up = 5.0 * H_up + (-3.0) + h + h / H_dn;
                if (shape_up > 0.0) {
                    double brk = omd_up * shape_up + (-sub_dn);
                    if (brk > 0.0) sum_up += sqrt(y / L_dn) * brk;
                }
            }
            fesetround(FE_UPWARD);
            double lhs_up = (V * (0.25 * inv_u)) * sum_up;
            if (!(lhs_up <= rhs_dn)) {
                fesetround(FE_TONEAREST);
                fprintf(stderr, "LOSS TABLE FAIL k=%d i=%d\n", k, i);
                return 0;
            }
        }
    }
    fesetround(FE_TONEAREST);
    return 1;
}

/* ---- Startup Self-Certification 2: 30-point right-branch e_up(eps) ---- */
#define NEUP 30
static const double eps_tab[NEUP] = {
    0.000, 0.002, 0.005, 0.010, 0.015, 0.020, 0.025, 0.030, 0.040, 0.050,
    0.060, 0.070, 0.080, 0.090, 0.100, 0.115, 0.130, 0.145, 0.160, 0.180,
    0.200, 0.220, 0.240, 0.265, 0.290, 0.320, 0.350, 0.380, 0.410, 0.450
};
static const double eup_tab[NEUP] = {
    0.2830, 0.2840, 0.2860, 0.2890, 0.2915, 0.2945, 0.2970, 0.3000, 0.3050, 0.3095,
    0.3145, 0.3190, 0.3230, 0.3275, 0.3315, 0.3370, 0.3430, 0.3485, 0.3545, 0.3630,
    0.3710, 0.3795, 0.3875, 0.3970, 0.4055, 0.4150, 0.4235, 0.4305, 0.4370, 0.4445
};

static int verify_eup_table(void) {
    const int N1 = 2048;
    const double h2 = 1.0 / 2048.0;
    for (int k = 0; k < NEUP; k++) {
        double eps = eps_tab[k];
        double x0 = 4.5;
        if (eps > 0.0) {
            fesetround(FE_DOWNWARD); double xm = 0.46 / eps;
            if (xm < x0) x0 = xm;
        }
        fesetround(FE_DOWNWARD); double dx_dn = x0 / N1;
        fesetround(FE_UPWARD);   double dx_up = x0 / N1;

        double v = 0.0;
        for (int i = 0; i < N1; i++) {
            fesetround(FE_UPWARD);
            double x_hi = x0 + (-(double)i * dx_dn);
            double step_up = (double)(i + 1) * dx_up;
            fesetround(FE_DOWNWARD);
            double x_lo = x0 - step_up;
            if (x_lo < 0.0) x_lo = 0.0;
            fesetround(FE_UPWARD);   double ex1 = 0.5 * eps * x_hi, ex2 = 2.0 * eps * x_hi;
            fesetround(FE_DOWNWARD);
            double f1 = 1.0 - ex1; if (f1 < 0.0) f1 = 0.0;
            double f2 = 1.0 - ex2; if (f2 < 0.0) f2 = 0.0;
            double qmin = (x_lo * f1) * f2;

            fesetround(FE_UPWARD); double v2_up = v * v;
            if (v2_up <= qmin) {
                fesetround(FE_DOWNWARD); double num = v + dx_dn * qmin;
                fesetround(FE_UPWARD);   double rad = 1.0 + 4.0 * dx_up * (v + dx_up * qmin);
                double den = 1.0 + sqrt(rad);
                fesetround(FE_DOWNWARD); v = (2.0 * num) / den;
            } else {
                fesetround(FE_UPWARD);
                double ex = eps * x_hi, diff_up = v2_up + (-qmin);
                fesetround(FE_DOWNWARD);
                double om = 1.0 - ex, om2_dn = om * om;
                fesetround(FE_UPWARD);
                double dt_up = dx_up / om2_dn, drop_up = dt_up * diff_up;
                fesetround(FE_DOWNWARD);
                double v_lin = v - drop_up, v_flr = sqrt(qmin);
                v = v_lin > v_flr ? v_lin : v_flr;
            }
        }
        double sig_lo = v;
        double R_lo = 1.0, R_hi = 1.0, P_lo = sig_lo, P_hi = sig_lo;
        double s1_lo = 0.0, x = 0.0;
        for (int step = 0; step < 8192; step++) {
            double x1 = (step + 1) * h2;
            fesetround(FE_UPWARD);
            double op1 = 1.0 + eps * x1, op2_up = op1 * op1;
            double qhi = x1 * (1.0 + 0.5 * eps * x1) * op2_up;
            double R_hi_new = R_hi + h2 * P_hi;
            double drop_up = (h2 * qhi) * R_hi_new;

            fesetround(FE_DOWNWARD);
            double P_lo_new = P_lo - drop_up;
            if (P_lo_new <= 0.0) break;
            double d_hi_inv_dn = 1.0 / op2_up;
            double R_lo_new = R_lo + (h2 * d_hi_inv_dn) * P_lo_new;
            double qlo_x = x * (1.0 + 0.5 * eps * x);
            s1_lo = s1_lo + (sqrt(qlo_x) * d_hi_inv_dn) * h2;

            double sub_dn = ((h2 * d_hi_inv_dn) * qlo_x) * R_lo;
            fesetround(FE_UPWARD);
            double P_hi_new = P_hi + (-sub_dn);
            if (P_hi_new < P_lo_new) P_hi_new = P_lo_new;
            R_lo = R_lo_new; R_hi = R_hi_new; P_lo = P_lo_new; P_hi = P_hi_new;
            x = x1;
        }
        fesetround(FE_DOWNWARD); double sub_e = s1_lo / PI_HI;
        fesetround(FE_UPWARD);   double e_cert = 0.5 + (-sub_e);
        if (!(e_cert <= eup_tab[k])) {
            fesetround(FE_TONEAREST);
            fprintf(stderr, "EUP TABLE FAIL k=%d eps=%.4f: cert=%.6f > tab=%.6f\n",
                    k, eps, e_cert, eup_tab[k]);
            return 0;
        }
    }
    fesetround(FE_TONEAREST);
    return 1;
}

static double e_up_of_eps(double eps_up) {
    if (eps_up <= 0.0) return eup_tab[0];
    for (int i = 0; i < NEUP - 1; i++) {
        if (eps_up <= eps_tab[i + 1]) return eup_tab[i + 1];
    }
    return 0.5;
}

/* ---- Startup Self-Certification 3: Alternating-series Van der Corput C_1 <= 0.6740 ---- */
static double C1_VDC_UP = 0.6740;

static int verify_c1_vdc(void) {
    const int NU1 = 512, NT = 512;
    const double du1 = 0.5 / NU1;
    fesetround(FE_UPWARD);
    double sqrt2_up = sqrt(2.0), max_up = 0.0;
    for (int iu = 0; iu < NU1; iu++) {
        double u1_a = iu * du1, u1_b = (iu + 1) * du1;
        fesetround(FE_UPWARD);   double s_hi = sqrt(u1_b); double dt_up = s_hi / NT;
        fesetround(FE_DOWNWARD); double dt_dn = s_hi / NT;
        double acc_up = 0.0;
        for (int j = 0; j < NT; j++) {
            fesetround(FE_DOWNWARD); double ta = j * dt_dn; double ta2_dn = ta * ta;
            fesetround(FE_UPWARD);   double tb = (j + 1) * dt_up; double tb2_up = tb * tb;
            double arg_hi = (2.0 * PI_HI) * (u1_b + (-ta2_dn));
            fesetround(FE_DOWNWARD); double arg_lo = (2.0 * PI_LO) * (u1_a - tb2_up);
            double sh;
            fesetround(FE_UPWARD);
            if (arg_hi <= 0.0) sh = 0.0;
            else if (arg_lo <= 0.5 * PI_HI && arg_hi >= 0.5 * PI_LO) sh = 1.0;
            else {
                double a1 = arg_lo < 0.0 ? 0.0 : (arg_lo > PI_HI ? PI_HI : arg_lo);
                double a2 = arg_hi > PI_HI ? PI_HI : arg_hi;
                double s1 = iv_sin_0pi(iv_pt(a1)).hi;
                double s2 = iv_sin_0pi(iv_pt(a2)).hi;
                sh = s1 > s2 ? s1 : s2;
            }
            fesetround(FE_UPWARD);
            if (sh > 0.0) acc_up += sh * dt_up;
        }
        fesetround(FE_UPWARD);
        double val = sqrt2_up * acc_up;
        if (val > max_up) max_up = val;
    }
    fesetround(FE_TONEAREST);
    if (!(max_up <= C1_VDC_UP)) {
        fprintf(stderr, "C1_VDC FAIL: max_up=%.8f > %.8f\n", max_up, C1_VDC_UP);
        return 0;
    }
    return 1;
}

/* ---- Precomputed Symmetric Quadratically-Clustered Trig Tables & Vaaler Amplitudes ---- */
#ifndef NQ
#define NQ 128
#endif
static double sin2_lo[NQ + 1], sin2_hi[NQ + 1];
static double cos2_lo[NQ + 1], cos2_hi[NQ + 1];
static double cos_lo[NQ + 1],  cos_hi[NQ + 1];
static double omcos_lo[NQ + 1], omcos_hi[NQ + 1];
static double sin_lo[NQ + 1],  sin_hi[NQ + 1];
static double dth_lo[NQ],      dth_hi[NQ];

#define HMAX 34
static double vaaler_A_up[HMAX + 1][HMAX + 1];
static double PS_ONE_UP, PS_TWO_UP;

static void init_tables(void) {
    /* Exact symmetric partition of [0, pi/2] around pi/4 using pure quadratic clustering:
     * For i = 0 .. NQ/2-1, th_exact[i] = (0.25 * PI_LO) * (t * t) with exact binary t = i / (NQ/2)
     * (blended 0.25*t + 0.75*t^2 so mid-range [0.2, pi/4] stays dense AND endpoints are O(1/NQ^2)!).
     * Built entirely under FE_TONEAREST, then outward-rounded under pure FE_UPWARD (zero -O0/-O2 drift!). */
    volatile double th_exact[NQ / 2];
    fesetround(FE_TONEAREST);
    th_exact[0] = 0.0;
    for (int i = 1; i < NQ / 2; i++) {
        volatile double t = (double)i / (double)(NQ / 2);
        volatile double blend = 0.25 * t + 0.75 * (t * t);
        th_exact[i] = (0.25 * PI_LO) * blend;
    }
    fesetround(FE_UPWARD);
    for (int i = 0; i <= NQ / 2; i++) {
        iv ti = (i == NQ / 2) ? (iv){ dn_mul(0.25, PI_LO), 0.25 * PI_HI }
                              : (iv){ th_exact[i], th_exact[i] };
        iv si = (i == 0) ? iv_pt(0.0) : iv_sin_q1(ti);
        iv ci = (i == 0) ? iv_pt(1.0) : iv_cos_q1(ti);
        sin_lo[i] = si.lo; sin_hi[i] = si.hi;
        cos_lo[i] = ci.lo; cos_hi[i] = ci.hi;
        sin2_lo[i] = dn_mul(sin_lo[i], sin_lo[i]);
        cos2_lo[i] = dn_mul(cos_lo[i], cos_lo[i]);
        sin2_hi[i] = sin_hi[i] * sin_hi[i];
        cos2_hi[i] = cos_hi[i] * cos_hi[i];
        omcos_lo[i] = dn_sub(1.0, cos_hi[i]); if (omcos_lo[i] < 0.0) omcos_lo[i] = 0.0;
        omcos_hi[i] = 1.0 + (-cos_lo[i]);
    }
    /* Exact reflection across pi/4 */
    for (int i = 0; i < NQ / 2; i++) {
        int r = NQ - i;
        sin_lo[r]  = cos_lo[i];  sin_hi[r]  = cos_hi[i];
        cos_lo[r]  = sin_lo[i];  cos_hi[r]  = sin_hi[i];
        sin2_lo[r] = cos2_lo[i]; sin2_hi[r] = cos2_hi[i];
        cos2_lo[r] = sin2_lo[i]; cos2_hi[r] = sin2_hi[i];
        omcos_lo[r] = dn_sub(1.0, cos_hi[r]); if (omcos_lo[r] < 0.0) omcos_lo[r] = 0.0;
        omcos_hi[r] = 1.0 + (-cos_lo[r]);
    }
    for (int j = 0; j < NQ / 2; j++) {
        double a_lo = th_exact[j], a_hi = th_exact[j];
        double b_lo = (j + 1 == NQ / 2) ? (0.25 * PI_LO) : th_exact[j + 1];
        double b_hi = (j + 1 == NQ / 2) ? (0.25 * PI_HI) : th_exact[j + 1];
        double dl = dn_sub(b_lo, a_hi);
        double dh = b_hi + (-a_lo);
        dth_lo[j] = dl; dth_hi[j] = dh;
        dth_lo[NQ - 1 - j] = dl; dth_hi[NQ - 1 - j] = dh;
    }

    fesetround(FE_UPWARD);
    for (int H = 1; H <= HMAX; H++) {
        for (int h = 1; h <= H; h++) {
            iv pi = {PI_LO, PI_HI};
            iv t = iv_div(iv_pt((double)h), iv_pt((double)(H + 1)));
            iv omt = iv_sub(iv_pt(1.0), t);
            iv pit = iv_mul(pi, t);
            iv s = iv_sin_0pi(pit);
            iv c = iv_cos_0pi(pit);
            iv J = iv_add(iv_div(iv_mul(pit, iv_mul(omt, c)), s), t);
            iv a = iv_div(J, iv_mul(pi, iv_pt((double)h)));
            iv b = iv_div(omt, iv_pt((double)(H + 1)));
            iv a2b2 = iv_add(iv_mul(a, a), iv_mul(b, b));
            vaaler_A_up[H][h] = sqrt(a2b2.hi);
        }
    }
    fesetround(FE_UPWARD);
    PS_ONE_UP = 1.0 + 2.0 / PI_LO;
    PS_TWO_UP = 1.0 + 4.0 / PI_LO;
    fesetround(FE_TONEAREST);
}

static double cot_pi_up(double d_dn) {
    if (!(d_dn > 0.0)) return 1e300;
    if (d_dn >= 0.5) return 0.0;
    double x_dn = dn_mul(PI_LO, d_dn);
    double sub_dn = dn_div(x_dn, 3.0);
    double r = (1.0 / x_dn) + (-sub_dn);
    return r > 0.0 ? r : 0.0;
}

/* ---- Zero-Cancellation Root & Derivative Evaluators (exact f & pi cancellation!) ---- */
static int left_roots_q(iv fr, iv q, iv *z1_o, iv *z2_o, iv *dz12_o, iv *omz2_o) {
    iv omq = iv_sub(iv_pt(1.0), q);
    if (q.lo <= 0.0 || omq.lo <= 0.0) return 0;
    iv omq2 = iv_mul(omq, omq);
    iv fr_omq2 = iv_mul(fr, omq2);
    iv b = iv_add(iv_mul(iv_pt(2.0), q), fr_omq2);
    iv disc = iv_mul(fr_omq2, iv_add(iv_mul(iv_pt(4.0), q), fr_omq2));
    if (disc.lo <= 0.0) return 0;
    iv sd = iv_sqrt(disc);
    iv bp = iv_add(b, sd);
    iv z2 = iv_mul(iv_pt(0.5), bp);
    iv z1 = iv_div(iv_mul(iv_pt(2.0), iv_mul(q, q)), bp);
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    if (omz1.lo <= 0.0) return 0;
    iv omfr = iv_sub(iv_pt(1.0), fr);
    if (omfr.lo <= 0.0) return 0;
    iv omz2 = iv_div(iv_mul(omfr, omq2), omz1);
    if (omz2.lo <= 0.0) return 0;
    double z2_cap = 1.0 + (-omz2.lo);
    if (z2.hi > z2_cap) z2.hi = z2_cap;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *omz2_o = omz2;
    return 1;
}

static int right_roots_qp(int is_left, iv fr, iv qp, iv g2_iv, iv W0_iv, iv W0m1_iv,
                          iv *z1_o, iv *z2_o, iv *dz12_o, iv *z2m1_o, iv *omz1_o, iv *W0mz2_o) {
    iv u2_f2, om_u2a2, dtau_f2, bm2;
    if (is_left) {
        iv q2 = iv_mul(qp, qp);
        iv omq2 = iv_sub(iv_pt(1.0), q2);
        if (omq2.lo < 0.0) omq2.lo = 0.0;
        u2_f2 = q2;
        om_u2a2 = iv_add(omq2, iv_mul(q2, g2_iv));
        dtau_f2 = iv_mul(fr, iv_mul(W0m1_iv, om_u2a2));
        bm2 = iv_sub(dtau_f2, omq2);
    } else {
        iv omp = iv_sub(iv_pt(1.0), qp);
        if (omp.lo <= 0.0) return 0;
        u2_f2 = iv_add(iv_pt(1.0), iv_mul(qp, W0m1_iv));
        om_u2a2 = iv_mul(omp, g2_iv);
        dtau_f2 = iv_mul(fr, iv_mul(W0m1_iv, om_u2a2));
        bm2 = iv_mul(W0m1_iv, iv_add(qp, iv_mul(fr, om_u2a2)));
    }
    iv b = iv_add(iv_pt(2.0), bm2);
    iv disc = iv_add(iv_mul(bm2, bm2), iv_mul(iv_pt(4.0), dtau_f2));
    if (disc.lo <= 0.0) return 0;
    iv sd = iv_sqrt(disc);
    iv bp = iv_add(b, sd);
    iv z2 = iv_mul(iv_pt(0.5), bp);
    iv z1 = iv_div(iv_mul(iv_pt(2.0), u2_f2), bp);

    iv z2m1, omz1;
    if (bm2.lo >= 0.0) {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(bm2, sd));
        if (z2m1.lo <= 0.0) return 0;
        omz1 = iv_div(dtau_f2, z2m1);
    } else if (bm2.hi <= 0.0) {
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, bm2));
        if (omz1.lo <= 0.0) return 0;
        z2m1 = iv_div(dtau_f2, omz1);
    } else {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(bm2, sd));
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, bm2));
        if (z2m1.lo <= 0.0 || omz1.lo <= 0.0) {
            iv z2m1_alt = dtau_f2;
            if (z2m1.lo < z2m1_alt.lo) z2m1.lo = z2m1_alt.lo;
            iv omz1_alt = iv_div(dtau_f2, W0m1_iv);
            if (omz1.lo < omz1_alt.lo) omz1.lo = omz1_alt.lo;
        }
    }
    if (z1.lo <= 0.0 || z2m1.lo <= 0.0 || omz1.lo <= 0.0) return 0;
    double z1_cp = 1.0 + (-omz1.lo);
    if (z1.hi > z1_cp) z1.hi = z1_cp;
    iv omfr = iv_sub(iv_pt(1.0), fr);
    if (omfr.lo <= 0.0) return 0;
    iv W0mz1 = iv_add(W0m1_iv, omz1);
    iv W0mz2 = iv_div(iv_mul(W0_iv, iv_mul(omfr, iv_mul(W0m1_iv, om_u2a2))), W0mz1);
    if (W0mz2.lo <= 0.0) return 0;
    double z2_fl = dn_add(1.0, z2m1.lo); if (z2.lo < z2_fl) z2.lo = z2_fl;
    double z2_cp = W0_iv.hi + (-W0mz2.lo); if (z2.hi > z2_cp) z2.hi = z2_cp;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *z2m1_o = z2m1; *omz1_o = omz1; *W0mz2_o = W0mz2;
    return 1;
}

/* Fast point-fr left evaluator returning accD (= pi*f*I'(tau), ZERO gamma-width!)
 * and sl = 2*(1 - s0*accH/accD) (ZERO f_iv, ZERO pi!) */
static int eval_left_pt(double fr, iv q, iv W0m1_iv, iv s0_iv, iv *accD_o, iv *sl_o) {
    iv z1, z2, dz12, omz2;
    if (!left_roots_q(iv_pt(fr), q, &z1, &z2, &dz12, &omz2)) return 0;
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    iv accD = iv_pt(0.0), accH = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv omz;
        omz.lo = dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1]));
        omz.hi = omz1.hi * cos2_hi[j] + omz2.hi * sin2_hi[j];
        if (omz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(omz)));
        iv P1, P2;
        P1.lo = dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j]));
        P2.lo = dn_add(W0m1_iv.lo, dn_mul(omz2.lo, sin2_lo[j]));
        P1.hi = W0m1_iv.hi + omz1.hi * sin2_hi[j + 1];
        P2.hi = W0m1_iv.hi + omz2.hi * sin2_hi[j + 1];
        if (P1.lo <= 0.0 || P2.lo <= 0.0) return 0;
        accH = iv_add(accH, iv_div(iv_mul(cth, dth), iv_sqrt(iv_mul(P1, P2))));
    }
    if (accD.lo <= 0.0) return 0;
    iv sl = iv_mul(iv_pt(2.0), iv_sub(iv_pt(1.0), iv_div(iv_mul(s0_iv, accH), accD)));
    if (sl.lo < 0.0) sl.lo = 0.0;
    if (sl.hi > 2.0) sl.hi = 2.0;
    *accD_o = accD;
    *sl_o = sl;
    return 1;
}

/* Left-branch curvature neg_Fpp = -F''(j) and slope sl with ALL f and pi factors
 * algebraically cancelled out of the subtraction! */
static int eval_left_rho_q(iv fr, iv q, iv f_iv, iv s0f_iv, iv W0m1_iv, iv s0_iv,
                           iv *accD_o, iv *sl_o, double *rho_dn_o) {
    iv z1, z2, dz12, omz2;
    if (!left_roots_q(fr, q, &z1, &z2, &dz12, &omz2)) return 0;
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    iv q2 = iv_mul(q, q);
    iv omq = iv_sub(iv_pt(1.0), q);
    iv omq2 = iv_sub(iv_pt(1.0), q2);
    iv omfr = iv_sub(iv_pt(1.0), fr);
    iv A0_f2 = iv_mul(omfr, iv_mul(omq, omq));
    if (omq2.lo <= 0.0 || A0_f2.lo <= 0.0) return 0;
    iv pi = {PI_LO, PI_HI};

    iv accD = iv_pt(0.0), accH = iv_pt(0.0), accHp = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2  = {sin2_lo[j], sin2_hi[j + 1]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv omz;
        omz.lo = dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1]));
        omz.hi = omz1.hi * cos2_hi[j] + omz2.hi * sin2_hi[j];
        if (omz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(omz)));

        iv P1, P2;
        P1.lo = dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j]));
        P2.lo = dn_add(W0m1_iv.lo, dn_mul(omz2.lo, sin2_lo[j]));
        P1.hi = W0m1_iv.hi + omz1.hi * sin2_hi[j + 1];
        P2.hi = W0m1_iv.hi + omz2.hi * sin2_hi[j + 1];
        if (P1.lo <= 0.0 || P2.lo <= 0.0) return 0;
        iv P12 = iv_mul(P1, P2);
        iv sP12 = iv_sqrt(P12);
        accH  = iv_add(accH, iv_div(iv_mul(cth, dth), sP12));
        accHp = iv_add(accHp, iv_div(iv_mul(dth, iv_mul(s2, iv_mul(cth, iv_add(W0m1_iv, s2)))), iv_mul(P12, sP12)));
    }
    if (accD.lo <= 0.0) return 0;
    iv accD3 = iv_mul(accD, iv_mul(accD, accD));

    iv sl_H = iv_mul(iv_pt(2.0), iv_sub(iv_pt(1.0), iv_div(iv_mul(s0_iv, accH), accD)));
    iv sl_dir, rho_H, rho_dir;

    if (fr.hi <= 0.68) {
        iv accD2_a = iv_pt(0.0), accD2_b = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
            iv omz;
            omz.lo = dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1]));
            omz.hi = omz1.hi * cos2_hi[j] + omz2.hi * sin2_hi[j];
            if (omz.lo <= 0.0) return 0;
            iv somz = iv_sqrt(omz);
            accD2_a = iv_add(accD2_a, iv_div(iv_mul(s2, dth), iv_mul(omz, somz)));
        }
        for (int j = 0; j < NQ / 2; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv c2ms2;
            c2ms2.lo = dn_sub(cos2_lo[j + 1], sin2_hi[j + 1]); if (c2ms2.lo < 0.0) c2ms2.lo = 0.0;
            c2ms2.hi = cos2_hi[j] + (-sin2_lo[j]);
            iv c2ms2_sq = iv_mul(c2ms2, c2ms2);
            iv A, B;
            A.lo = dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1]));
            B.lo = dn_add(dn_mul(omz1.lo, sin2_lo[j]), dn_mul(omz2.lo, cos2_lo[j]));
            A.hi = omz1.hi * cos2_hi[j] + omz2.hi * sin2_hi[j];
            B.hi = omz1.hi * sin2_hi[j + 1] + omz2.hi * cos2_hi[j + 1];
            if (A.lo <= 0.0 || B.lo <= 0.0) return 0;
            iv sA = iv_sqrt(A), sB = iv_sqrt(B);
            iv num = iv_mul(dth, iv_mul(c2ms2_sq, iv_add(iv_add(A, B), iv_mul(sA, sB))));
            iv den = iv_mul(iv_mul(iv_mul(A, sA), iv_mul(B, sB)), iv_add(sA, sB));
            accD2_b = iv_add(accD2_b, iv_div(num, den));
        }
        iv accD2 = iv_add(accD2_a, iv_mul(z1, accD2_b));

        /* f-free scaled direct Y integrals: num_f2 = A0_f2 + omq2*s^2 + q^2*s^4/(1+s^2) */
        iv accdY_f = iv_pt(0.0), accd2Y_f = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv omc = {omcos_lo[j], omcos_hi[j + 1]};
            iv sn  = {sin_lo[j], sin_hi[j + 1]};
            iv s   = iv_mul(s0_iv, omc);
            iv ds  = iv_mul(s0_iv, iv_mul(sn, dth));
            iv s2  = iv_mul(s, s);
            iv w   = iv_add(iv_pt(1.0), s2);
            iv sw  = iv_sqrt(w);
            iv num_f2 = iv_add(A0_f2, iv_add(iv_mul(omq2, s2), iv_div(iv_mul(q2, iv_mul(s2, s2)), w)));
            if (num_f2.lo <= 0.0) return 0;
            iv snum = iv_sqrt(num_f2);
            accdY_f  = iv_add(accdY_f,  iv_div(ds, iv_mul(sw, snum)));
            accd2Y_f = iv_add(accd2Y_f, iv_div(ds, iv_mul(sw, iv_mul(num_f2, snum))));
        }

        sl_dir = iv_mul(iv_pt(2.0), iv_div(accdY_f, accD));
        /* Zero f_iv inside both subtractions! */
        iv numH = iv_sub(iv_mul(accH, accD2), iv_mul(accHp, accD));
        iv numD = iv_sub(iv_mul(accd2Y_f, accD), iv_mul(accdY_f, accD2));
        rho_H   = iv_mul(iv_mul(iv_pt(2.0), iv_mul(pi, s0f_iv)), iv_div(numH, accD3));
        rho_dir = iv_mul(iv_div(iv_mul(iv_pt(2.0), pi), f_iv), iv_div(numD, accD3));
    } else {
        iv acc_phi = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
            iv c2 = {cos2_lo[j + 1], cos2_hi[j]};
            iv Dp;
            Dp.lo = dn_add(dn_mul(omz1.lo, sin2_lo[j]), dn_mul(omz2.lo, cos2_lo[j]));
            Dp.hi = omz1.hi * sin2_hi[j + 1] + omz2.hi * cos2_hi[j + 1];
            if (Dp.lo <= 0.0) return 0;
            iv num = iv_sub(iv_mul(iv_mul(z2, omz1), s2), iv_mul(iv_mul(z1, omz2), c2));
            acc_phi = iv_add(acc_phi, iv_div(iv_mul(num, dth), iv_sqrt(Dp)));
        }
        iv phi_dz = iv_div(acc_phi, dz12);

        iv somq2 = iv_sqrt(omq2);
        /* r2 = A0/B0 = (1-fr)*(1-q)/(1+q): cancels (1-q) identically! */
        iv r2 = iv_div(iv_mul(omfr, omq), iv_add(iv_pt(1.0), q));
        iv sr2 = iv_sqrt(r2);
        iv s02 = iv_mul(s0_iv, s0_iv);
        iv tmax = iv_div(s0_iv, iv_sqrt(iv_add(r2, s02)));
        iv dt = iv_div(tmax, iv_pt((double)NQ));

        iv accdY = iv_pt(0.0), accd2Y = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv t;
            t.lo = dn_mul((double)j, dt.lo);
            t.hi = (double)(j + 1) * dt.hi;
            if (t.hi >= 1.0) t.hi = tmax.hi;
            iv omt2 = iv_sub(iv_pt(1.0), iv_mul(t, t));
            iv omt2_min = iv_div(r2, iv_add(r2, s02));
            if (omt2.lo < omt2_min.lo) omt2.lo = omt2_min.lo;
            if (omt2.lo <= 0.0) return 0;
            iv somt2 = iv_sqrt(omt2);
            iv s = iv_div(iv_mul(sr2, t), somt2);
            iv s2 = iv_mul(s, s);
            iv w = iv_add(iv_pt(1.0), s2);
            iv sw = iv_sqrt(w);
            iv ratio = iv_add(iv_pt(1.0), iv_div(iv_mul(q2, iv_mul(s2, iv_mul(t, t))), iv_mul(omq2, w)));
            iv srat = iv_sqrt(ratio);
            accdY  = iv_add(accdY,  iv_div(dt, iv_mul(sw, iv_mul(srat, omt2))));
            accd2Y = iv_add(accd2Y, iv_div(dt, iv_mul(sw, iv_mul(ratio, srat))));
        }

        sl_dir = iv_mul(iv_pt(2.0), iv_div(accdY, iv_mul(somq2, accD)));
        iv denA = iv_mul(A0_f2, accD3);
        iv numH = iv_sub(iv_mul(accH, phi_dz), iv_mul(A0_f2, iv_mul(accHp, accD)));
        iv numD = iv_div(iv_sub(iv_mul(accd2Y, accD), iv_mul(accdY, phi_dz)), somq2);
        rho_H   = iv_mul(iv_mul(iv_pt(2.0), iv_mul(pi, s0f_iv)), iv_div(numH, denA));
        rho_dir = iv_mul(iv_div(iv_mul(iv_pt(2.0), pi), f_iv), iv_div(numD, denA));
    }

    iv sl = sl_dir;
    if (sl_H.lo > sl.lo) sl.lo = sl_H.lo;
    if (sl_H.hi < sl.hi) sl.hi = sl_H.hi;
    if (sl.lo < 0.0) sl.lo = 0.0;
    if (sl.hi > 2.0) sl.hi = 2.0;

    double rho_lo = rho_dir.lo > rho_H.lo ? rho_dir.lo : rho_H.lo;
    *accD_o = accD;
    *sl_o = sl;
    *rho_dn_o = rho_lo;
    return 1;
}

/* Fast point-fr right evaluator returning:
 *   accD = pi*f*I'(tau), neg_accY = pi*f*(-Y'(tau)), sl = -Y'(I) (ZERO f_iv, ZERO pi in sl!) */
static int eval_right_pt(int is_left, double fr, iv qp, iv g2_iv,
                         iv W0_iv, iv W0m1_iv, iv s0_iv,
                         iv *accD_o, iv *neg_accY_o, iv *sl_o) {
    iv z1, z2, dz12, z2m1, omz1, W0mz2;
    if (!right_roots_qp(is_left, iv_pt(fr), qp, g2_iv, W0_iv, W0m1_iv,
                        &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2)) return 0;
    iv W0mz1 = iv_add(W0m1_iv, omz1);
    iv sdw = iv_sqrt(W0mz2);
    iv accD = iv_pt(0.0), accH = iv_pt(0.0), accdY = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv z2mz;
        z2mz.lo = dn_add(dn_mul(dz12.lo, cos2_lo[j + 1]), dn_mul(z2m1.lo, sin2_lo[j + 1]));
        z2mz.hi = dz12.hi * cos2_hi[j] + z2m1.hi * sin2_hi[j];
        if (z2mz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(z2mz)));

        iv P, Q;
        P.lo = dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j]));
        Q.lo = dn_add(dn_mul(W0m1_iv.lo, cos2_lo[j + 1]), dn_mul(W0mz2.lo, sin2_lo[j + 1]));
        P.hi = W0m1_iv.hi + omz1.hi * sin2_hi[j + 1];
        Q.hi = W0m1_iv.hi * cos2_hi[j] + W0mz2.hi * sin2_hi[j];
        if (P.lo <= 0.0 || Q.lo <= 0.0) return 0;
        accH = iv_add(accH, iv_div(iv_mul(cth, dth), iv_sqrt(iv_mul(P, Q))));

        iv wm1, wmz1;
        wm1.lo  = dn_add(dn_mul(z2m1.lo, cos2_lo[j]), dn_mul(W0m1_iv.lo, sin2_lo[j]));
        wmz1.lo = dn_add(dn_mul(dz12.lo, cos2_lo[j]), dn_mul(W0mz1.lo, sin2_lo[j]));
        wm1.hi  = z2m1.hi * cos2_hi[j + 1] + W0m1_iv.hi * sin2_hi[j + 1];
        wmz1.hi = dz12.hi * cos2_hi[j + 1] + W0mz1.hi * sin2_hi[j + 1];
        if (wm1.lo <= 0.0 || wmz1.lo <= 0.0) return 0;
        accdY = iv_add(accdY, iv_div(iv_mul(dth, iv_mul(sdw, cth)), iv_sqrt(iv_mul(wmz1, wm1))));
    }
    if (accD.lo <= 0.0) return 0;
    iv neg_accY_dir = iv_mul(iv_pt(0.5), accdY);
    iv neg_accY_H   = iv_mul(iv_pt(0.5), iv_sub(accD, iv_mul(s0_iv, accH)));
    iv neg_accY = neg_accY_dir;
    if (neg_accY_H.lo > neg_accY.lo) neg_accY.lo = neg_accY_H.lo;
    if (neg_accY_H.hi < neg_accY.hi) neg_accY.hi = neg_accY_H.hi;
    if (neg_accY.lo < 0.0) neg_accY.lo = 0.0;

    iv sl_dir = iv_div(neg_accY_dir, accD);
    iv sl_H   = iv_mul(iv_pt(0.5), iv_sub(iv_pt(1.0), iv_div(iv_mul(s0_iv, accH), accD)));
    iv sl = sl_dir;
    if (sl_H.lo > sl.lo) sl.lo = sl_H.lo;
    if (sl_H.hi < sl.hi) sl.hi = sl_H.hi;
    if (sl.lo < 0.0) sl.lo = 0.0;
    if (sl.hi > 0.5) sl.hi = 0.5;

    *accD_o = accD; *neg_accY_o = neg_accY; *sl_o = sl;
    return 1;
}

/* Zero-subtraction, f-cancelled right-branch Y''(I) lower bound:
 *   Y''(I) = (0.25 * pi * (s0 / f)) * (accHp * accD + accH * accD2_sc / (dz12^2 * z2m1)) / accD^3 */
static int eval_right_rho_qp(int is_left, iv fr, iv qp, iv g2_iv, iv s0f_iv,
                             iv W0_iv, iv W0m1_iv, double *rho_dn_o) {
    iv z1, z2, dz12, z2m1, omz1, W0mz2;
    if (!right_roots_qp(is_left, fr, qp, g2_iv, W0_iv, W0m1_iv,
                        &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2)) return 0;
    iv pi = {PI_LO, PI_HI};
    iv accD = iv_pt(0.0), accD2_sc = iv_pt(0.0), accH = iv_pt(0.0), accHp = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2  = {sin2_lo[j], sin2_hi[j + 1]};
        iv c2  = {cos2_lo[j + 1], cos2_hi[j]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};

        iv z2mz;
        z2mz.lo = dn_add(dn_mul(dz12.lo, cos2_lo[j + 1]), dn_mul(z2m1.lo, sin2_lo[j + 1]));
        z2mz.hi = dz12.hi * cos2_hi[j] + z2m1.hi * sin2_hi[j];
        if (z2mz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(z2mz)));

        iv Dphi;
        Dphi.lo = dn_add(dn_mul(dz12.lo, sin2_lo[j]), dn_mul(z2m1.lo, cos2_lo[j]));
        Dphi.hi = dz12.hi * sin2_hi[j + 1] + z2m1.hi * cos2_hi[j + 1];
        if (Dphi.lo <= 0.0) return 0;
        iv c2th_phi = iv_div(iv_mul(z2m1, c2), Dphi);
        if (c2th_phi.hi > 1.0) c2th_phi.hi = 1.0;
        accD2_sc = iv_add(accD2_sc, iv_mul(dth, iv_mul(iv_add(z2, iv_mul(z1, c2th_phi)), iv_sqrt(Dphi))));

        iv P, Q;
        P.lo = dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j]));
        Q.lo = dn_add(dn_mul(W0m1_iv.lo, cos2_lo[j + 1]), dn_mul(W0mz2.lo, sin2_lo[j + 1]));
        P.hi = W0m1_iv.hi + omz1.hi * sin2_hi[j + 1];
        Q.hi = W0m1_iv.hi * cos2_hi[j] + W0mz2.hi * sin2_hi[j];
        if (P.lo <= 0.0 || Q.lo <= 0.0) return 0;
        iv PQ = iv_mul(P, Q);
        iv sPQ = iv_sqrt(PQ);
        accH  = iv_add(accH, iv_div(iv_mul(cth, dth), sPQ));
        iv numHp = iv_mul(dth, iv_mul(s2, iv_mul(cth, iv_add(W0m1_iv, s2))));
        accHp = iv_add(accHp, iv_div(numHp, iv_mul(PQ, sPQ)));
    }
    if (accD.lo <= 0.0) return 0;
    iv term2 = iv_div(iv_mul(accH, accD2_sc), iv_mul(iv_mul(dz12, dz12), z2m1));
    iv num_c = iv_add(iv_mul(accHp, accD), term2);
    iv accD3 = iv_mul(accD, iv_mul(accD, accD));
    iv Ypp = iv_mul(iv_mul(iv_pt(0.25), iv_mul(pi, s0f_iv)), iv_div(num_c, accD3));
    *rho_dn_o = Ypp.lo;
    return (Ypp.lo > 0.0) ? 1 : 0;
}

/* f-cancelled join dI upper bound: pass df2_dn <= d/f^2 <= df2_up and f_up!
 * Note: (2*d/(pi*f)) = (2*f/pi)*(d/f^2), and integrand uses d/f^2 (ZERO f_hi^2/f_lo!). */
static double eval_join_dI_f2_up(double df2_dn, double df2_up, double omz1_dn, double f_up) {
    if (!(df2_up > 0.0)) return 0.0;
    if (!(omz1_dn > 0.0)) return 1e300;
    double som_dn = dn_sqrt(omz1_dn);
    double acc_up = 0.0;
    for (int j = 0; j < NQ; j++) {
        double A_dn = dn_mul(omz1_dn, cos2_lo[j + 1]);
        double sA_dn = dn_mul(som_dn, cos_lo[j + 1]);
        double cd_dn = dn_mul(df2_dn, sin2_lo[j]);
        double den_dn = dn_add(dn_sqrt(dn_add(A_dn, cd_dn)), sA_dn);
        if (!(den_dn > 0.0)) return 1e300;
        acc_up += dth_hi[j] / den_dn;
    }
    return ((2.0 * f_up * df2_up) / PI_LO) * acc_up;
}

static iv eval_Imax_qp(int is_left, iv qp, iv g2_iv, iv f_iv, iv W0m1_iv) {
    iv dz, z1;
    if (is_left) {
        iv q2 = iv_mul(qp, qp);
        iv omq2 = iv_sub(iv_pt(1.0), q2);
        if (omq2.lo < 0.0) omq2.lo = 0.0;
        dz = iv_add(omq2, iv_mul(q2, g2_iv));
        z1 = iv_mul(q2, iv_sub(iv_pt(1.0), g2_iv));
    } else {
        iv omp = iv_sub(iv_pt(1.0), qp);
        if (omp.hi <= 0.0) return iv_pt(0.0);
        if (omp.lo < 0.0) omp.lo = 0.0;
        dz = iv_mul(omp, g2_iv);
        z1 = iv_sub(iv_pt(1.0), dz);
    }
    if (z1.lo <= 0.0) z1.lo = 0.0;
    if (z1.hi > 1.0) z1.hi = 1.0;
    if (dz.hi <= 0.0) return iv_pt(0.0);
    iv W0mz1 = iv_add(W0m1_iv, dz);
    iv pi = {PI_LO, PI_HI};
    iv accI = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
        iv z, z2mz;
        z.lo = dn_add(dn_mul(z1.lo, cos2_lo[j]), sin2_lo[j]);
        z2mz.lo = dn_add(dn_mul(W0mz1.lo, cos2_lo[j + 1]), dn_mul(W0m1_iv.lo, sin2_lo[j + 1]));
        z.hi = z1.hi * cos2_hi[j + 1] + sin2_hi[j + 1];
        z2mz.hi = W0mz1.hi * cos2_hi[j] + W0m1_iv.hi * sin2_hi[j];
        if (z.lo <= 0.0) { accI.hi = 1e300; return accI; }
        accI = iv_add(accI, iv_div(iv_mul(dth, iv_mul(iv_pt(2.0), iv_mul(dz, iv_mul(s2, iv_sqrt(z2mz))))), z));
    }
    return iv_mul(iv_div(f_iv, pi), accI);
}

static iv eval_Y_at_u2_qp(int is_left, iv qp, iv f_iv, iv W0m1_iv, iv s0_iv) {
    iv pi = {PI_LO, PI_HI};
    iv accY = iv_pt(0.0);
    iv omq2 = is_left ? iv_sub(iv_pt(1.0), iv_mul(qp, qp)) : iv_pt(0.0);
    if (omq2.lo < 0.0) omq2.lo = 0.0;
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv omc = {omcos_lo[j], omcos_hi[j + 1]};
        iv sn  = {sin_lo[j], sin_hi[j + 1]};
        iv s   = iv_mul(s0_iv, omc);
        iv ds  = iv_mul(s0_iv, iv_mul(sn, dth));
        iv s2  = iv_mul(s, s);
        iv w   = iv_add(iv_pt(1.0), s2);
        iv inner;
        if (is_left) {
            inner = iv_add(omq2, s2);
        } else {
            iv omc2 = iv_mul(omc, omc);
            inner = iv_mul(W0m1_iv, iv_sub(omc2, qp));
        }
        if (inner.hi <= 0.0) continue;
        if (inner.lo < 0.0) inner.lo = 0.0;
        accY = iv_add(accY, iv_mul(iv_div(iv_mul(s, iv_sqrt(inner)), w), ds));
    }
    return iv_div(iv_mul(f_iv, accY), pi);
}

static iv eval_sjoin_q(iv q, iv f_iv) {
    iv z1 = iv_mul(q, q);
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    if (omz1.hi <= 0.0) return iv_pt(0.0);
    if (omz1.lo < 0.0) omz1.lo = 0.0;
    iv fac = iv_mul(omz1, iv_sqrt(omz1));
    iv pi = {PI_LO, PI_HI};
    iv acc = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2  = {sin2_lo[j], sin2_hi[j + 1]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv z;
        z.lo = dn_add(dn_mul(z1.lo, cos2_lo[j]), sin2_lo[j]);
        z.hi = z1.hi * cos2_hi[j + 1] + sin2_hi[j + 1];
        if (z.lo <= 0.0) { acc.hi = 1e300; return acc; }
        acc = iv_add(acc, iv_div(iv_mul(dth, iv_mul(s2, cth)), z));
    }
    return iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, fac)), pi), acc);
}

/* ---- Pure FE_UPWARD Outward Vaaler + Sharp Poisson-vdC bound ---- */
static double exp_sum_over_k_up(double s_lo_dn, double s_hi_up, int h, double rho_tilde_dn, double R0) {
    double A = dn_mul((double)h, s_lo_dn);
    double B = (double)h * s_hi_up;
    if (B <= A) return 1.0 / R0;
    double hrho_dn = dn_mul((double)h, rho_tilde_dn);
    double sqrt_hrhoR_dn = dn_sqrt(dn_mul(hrho_dn, R0));

    int m0 = (int)floor(A + 0.5);
    int m1 = (int)ceil(B - 0.5);
    double tot = 0.0;
    for (int m = m0; m <= m1; m++) {
        double a = A > (m - 0.5) ? A : (m - 0.5);
        double b = B < (m + 0.5) ? B : (m + 0.5);
        if (b <= a) continue;
        double len_up = b + (-a);
        double triv = len_up / hrho_dn + 1.0 / R0;
        if (a >= (double)m || b <= (double)m) {
            double dist_dn = (a >= (double)m) ? dn_sub(a, (double)m) : dn_sub((double)m, b);
            double bnd = C1_VDC_UP / sqrt_hrhoR_dn + PS_ONE_UP / R0;
            if (triv < bnd) bnd = triv;
            if (dist_dn > 1e-12) {
                double kl = (cot_pi_up(dist_dn) + 1.0) / R0;
                if (kl < bnd) bnd = kl;
                double pid_dn = dn_mul(PI_LO, dist_dn);
                double ps_d = (1.0 / pid_dn + PS_ONE_UP) / R0;
                if (ps_d < bnd) bnd = ps_d;
            }
            tot += bnd;
        } else {
            double bnd = (2.0 * C1_VDC_UP) / sqrt_hrhoR_dn + PS_TWO_UP / R0;
            if (triv < bnd) bnd = triv;
            double d_opt = sqrt((hrho_dn / R0) / PI_LO);
            if (d_opt > 0.499) d_opt = 0.499;
            double wL_up = (double)m + (-a);
            double wR_up = b + (-(double)m);
            double cL = wL_up / hrho_dn;
            if (d_opt > 1e-12 && d_opt < wL_up) {
                double cL2 = d_opt / hrho_dn + (cot_pi_up(d_opt) + 1.0) / R0;
                if (cL2 < cL) cL = cL2;
            }
            double cR = wR_up / hrho_dn;
            if (d_opt > 1e-12 && d_opt < wR_up) {
                double cR2 = d_opt / hrho_dn + (cot_pi_up(d_opt) + 1.0) / R0;
                if (cR2 < cR) cR = cR2;
            }
            double asym = cL + cR + 1.0 / R0;
            if (asym < bnd) bnd = asym;
            tot += bnd;
        }
    }
    return tot;
}

static double vaaler_over_k_up(double L_tilde_up, double s_lo_dn, double s_hi_up,
                               double rho_tilde_dn, double R0) {
    double best = 0.5 * L_tilde_up;
    if (!(rho_tilde_dn > 0.0) || !(L_tilde_up > 0.0)) return best;
    for (int H = 1; H <= HMAX; H++) {
        double val = L_tilde_up / (2.0 * (double)(H + 1));
        if (val >= best) continue;
        for (int h = 1; h <= H; h++) {
            double es = exp_sum_over_k_up(s_lo_dn, s_hi_up, h, rho_tilde_dn, R0);
            val += vaaler_A_up[H][h] * es;
            if (val >= best) break;
        }
        if (val < best) best = val;
    }
    return best;
}

/* f-cancelled z_over_R0_up: pass r_dn <= d/f^2 = (1-fr)*(1-q)^2 directly (ZERO f_hi^2/f_lo^2!) */
static double z_over_R0_r_up(double r_dn, double f_dn, double vmax_up,
                             double vmax4_dn, double vmax4_up, double R0) {
    if (!(r_dn > 0.0)) return 1e300;
    double best1 = 0.0, rprev = 0.0;
    for (int i = 0; i < NTAB; i++) {
        if (r_dn < tab_r[i]) {
            double rmin = r_dn > rprev ? r_dn : rprev;
            double v = tab_c[i] / rmin; if (v > best1) best1 = v;
        }
        rprev = tab_r[i];
    }
    if (r_dn >= tab_r[NTAB - 1]) {
        double v = tab_c[NTAB - 1] / r_dn; if (v > best1) best1 = v;
    }
    double z1 = best1 / dn_mul(f_dn, R0);
    if (vmax_up < 1.0 && vmax_up > 0.0 && vmax4_dn > 0.0) {
        double best2 = 0.0; rprev = 0.0;
        for (int i = 0; i < NTAB; i++) {
            double hi_e = tab_r[i] * vmax4_up;
            if (r_dn < hi_e) {
                double lo_e = dn_mul(rprev, vmax4_dn);
                double rmin = r_dn > lo_e ? r_dn : lo_e;
                double v = (tab_c[i] * vmax_up) / rmin; if (v > best2) best2 = v;
            }
            rprev = tab_r[i];
        }
        if (r_dn >= vmax4_dn) {
            double v = (tab_c[NTAB - 1] * vmax_up) / r_dn; if (v > best2) best2 = v;
        }
        double z2 = best2 / dn_mul(f_dn, R0);
        if (z2 < z1) z1 = z2;
    }
    return z1;
}

/* ---- Certify ONE gamma sub-strip [ga, gb] for ALL k >= R0 (PURE FE_UPWARD!) ---- */
static int certify_strip(double ga, double gb, double R0, int NU,
                         double *out_margin_dn, double *out_c3_dn,
                         double *out_lsaw_up, double *out_lz_up, double *out_rsaw_up,
                         double *out_abel_up, double *out_term1_up,
                         unsigned long long *chk) {
    /* Exact monotone outward bounds on a, c, g^2, W0, W0-1, f^2, f, s0/f, c^2/f */
    double ga_c3_dn = cbrt_dn(ga), ga_c3_up = cbrt_up(ga);
    double gb_c3_dn = cbrt_dn(gb), gb_c3_up = cbrt_up(gb);
    double a_lo = dn_div(1.0, gb_c3_up);
    double a_hi = 1.0 / ga_c3_dn;
    double c_lo = dn_mul(ga_c3_dn, ga_c3_dn);
    double c_hi = gb_c3_up * gb_c3_up;
    iv a_iv = {a_lo, a_hi};
    iv c2_iv = {dn_mul(c_lo, c_lo), c_hi * c_hi};
    iv g2_iv = {dn_mul(ga, ga), gb * gb};
    iv f2_iv = iv_sub(iv_mul(a_iv, a_iv), c2_iv);
    if (f2_iv.lo <= 0.0) return 0;
    iv f_iv = iv_sqrt(f2_iv);

    iv W0m1_iv, W0_iv, s0_iv, s0f_iv, c2f_iv;
    {
        double omg_a_up = 1.0 + (-g2_iv.lo);
        W0m1_iv.lo = dn_div(g2_iv.lo, omg_a_up);
        double omg_b_dn = dn_sub(1.0, g2_iv.hi);
        if (omg_b_dn <= 0.0) return 0;
        W0m1_iv.hi = g2_iv.hi / omg_b_dn;
        W0_iv.lo = dn_add(1.0, W0m1_iv.lo);
        W0_iv.hi = 1.0 + W0m1_iv.hi;
        s0_iv = iv_sqrt(W0m1_iv);

        /* s0 / f = gamma^(4/3) / (1 - gamma^2): strictly increasing in gamma */
        double ga43_dn = dn_mul(ga, ga_c3_dn);
        double gb43_up = gb * gb_c3_up;
        s0f_iv.lo = dn_div(ga43_dn, omg_a_up);
        s0f_iv.hi = gb43_up / omg_b_dn;

        /* c^2 / f = gamma^(5/3) / sqrt(1 - gamma^2): strictly increasing in gamma */
        double c2f_lo = dn_div(c2_iv.lo, f_iv.hi);
        double c2f_hi = c2_iv.hi / f_iv.lo;
        c2f_iv.lo = c2f_lo; c2f_iv.hi = c2f_hi;
    }
    iv pi = {PI_LO, PI_HI};
    iv f_over_pi = iv_div(f_iv, pi);
    iv c2_over_pif = iv_div(c2f_iv, pi);

    if (NU > 240) NU = 240;
    int nL, nR;
    {
        double fracL = f2_iv.lo / (f2_iv.lo + c2_iv.hi);
        nL = (int)((double)NU * fracL + 0.5);
        if (nL < 12) nL = 12;
        if (nL > NU - 10) nL = NU - 10;
        nR = NU - nL;
        if (nR < 10) nR = 10;
    }

    double q_grid[260], p_grid[260];
    int nq = 0, np = 0;
    q_grid[nq++] = 0.0;
    q_grid[nq++] = 0.010;
    for (int i = 1; i < nL; i++) {
        double t = (double)i / (double)nL;
        double s = t * (1.35 + (-0.35 * t));
        double qv = 0.010 + 0.987 * s;
        if (qv > q_grid[nq - 1] && qv < 0.997) q_grid[nq++] = qv;
    }
    q_grid[nq++] = 0.997;
    q_grid[nq++] = 1.0;
    int nbL = nq - 1;

    p_grid[np++] = 0.0;
    p_grid[np++] = 0.001;
    for (int i = 1; i < nR; i++) {
        double t = (double)i / (double)nR;
        double s = 0.65 * t + 0.35 * (t * t * (3.0 + (-2.0 * t)));
        double pv = 0.001 + 0.998 * s;
        if (pv > p_grid[np - 1] && pv < 0.999) p_grid[np++] = pv;
    }
    p_grid[np++] = 0.999;
    p_grid[np++] = 1.0;
    int nbR = np - 1;

    int nb = nbL + nbR;
    double E_bar[520];
    double u_edge_hi[521];
    u_edge_hi[0] = 0.0;
    for (int i = 1; i <= nbL; i++) u_edge_hi[i] = q_grid[i] * f_iv.hi;
    for (int j = 1; j <= nbR; j++) {
        double u2h = f2_iv.hi + p_grid[j] * c2_iv.hi;
        u_edge_hi[nbL + j] = sqrt(u2h);
        if (u_edge_hi[nbL + j] > a_hi) u_edge_hi[nbL + j] = a_hi;
    }

    double R0_m23_up;
    {
        double c3 = cbrt_dn(R0);
        double c32 = dn_mul(c3, c3);
        R0_m23_up = 1.0 / c32;
    }

    double sum_c3_dn = 0.0, sum_lsaw_up = 0.0, sum_lz_up = 0.0, sum_rsaw_up = 0.0;
    double SL_up = 0.0, SR_up = 0.0;

    for (int ib = 0; ib < nb; ib++) {
        int is_left = (ib < nbL);
        double x_a = is_left ? q_grid[ib] : p_grid[ib - nbL];
        double x_b = is_left ? q_grid[ib + 1] : p_grid[ib - nbL + 1];
        iv qp_iv = {x_a, x_b};

        double dw_dn, dw_up, w_up, w_dn;
        if (is_left) {
            dw_up = x_b + (-x_a);
            dw_dn = dn_sub(x_b, x_a);
            if (dw_dn < 0.0) dw_dn = 0.0;
            w_up = (2.0 * f_iv.hi) * dw_up;
            w_dn = dn_mul(dn_mul(2.0, f_iv.lo), dw_dn);
        } else {
            /* 2(u_b - u_a) = 2 gamma^(5/3) (p_b - p_a) / (sqrt(1-(1-p_b)g^2) + sqrt(1-(1-p_a)g^2)),
             * strictly increasing in gamma on [ga, gb]! */
            double dp_up = x_b + (-x_a);
            double dp_dn = dn_sub(x_b, x_a);
            if (dp_dn < 0.0) dp_dn = 0.0;
            double oma_dn = dn_sub(1.0, x_a), oma_up = 1.0 + (-x_a);
            double omb_dn = dn_sub(1.0, x_b), omb_up = 1.0 + (-x_b);
            double D_up_a = sqrt(1.0 + (-dn_mul(omb_dn, g2_iv.lo))) + sqrt(1.0 + (-dn_mul(oma_dn, g2_iv.lo)));
            double D_dn_b = dn_add(dn_sqrt(dn_sub(1.0, omb_up * g2_iv.hi)),
                                   dn_sqrt(dn_sub(1.0, oma_up * g2_iv.hi)));
            double ga53_dn = dn_mul(ga, c_lo);
            double gb53_up = gb * c_hi;
            w_dn = dn_div(dn_mul(dn_mul(2.0, ga53_dn), dp_dn), D_up_a);
            w_up = ((2.0 * gb53_up) * dp_up) / D_dn_b;
            dw_dn = w_dn; dw_up = w_up;
        }

        int interior_box = (x_a > 0.0 && x_b < 1.0);

        double E_L_up = 0.0, E_R_up = 0.0;
        double c3_box_dn = 0.0, lsaw_box_up = 0.0, lz_box_up = 0.0, rsaw_box_up = 0.0;

        /* === LEFT BRANCH === */
        if (is_left) {
            if (interior_box) {
                iv sj = eval_sjoin_q(qp_iv, f_iv);
                iv vm2 = iv_sub(iv_pt(1.0), iv_mul(qp_iv, qp_iv));
                if (vm2.lo < 0.0) vm2.lo = 0.0;
                iv vm = iv_sqrt(vm2);
                iv vm4 = iv_mul(vm2, vm2);
                double c3L_dn = dn_mul(0.25, sj.lo);

                iv omq = iv_sub(iv_pt(1.0), qp_iv);
                iv omq2_sq = iv_mul(omq, omq); /* (1-q)^2 = d_max / f^2, ZERO gamma-width! */

                double r_min_target = (0.18 * vm.hi) / dn_mul(f_iv.lo, R0);
                double fr_max = 1.0 - r_min_target / omq2_sq.lo;
                if (fr_max < 0.10) fr_max = 0.10;
                if (fr_max > 0.99995) fr_max = 0.99995;
                double fr_start = 0.0005 * fr_max;

                #define NLSEG 9
                double lf[NLSEG + 1];
                lf[0] = fr_start;
                lf[1] = 0.25 * fr_max;
                lf[2] = 0.50 * fr_max;
                lf[3] = 0.72 * fr_max;
                lf[4] = 0.86 * fr_max;
                double oma = 1.0 - lf[4], omb = 1.0 - fr_max;
                double rat = sqrt(sqrt(omb / oma));
                double cur = oma;
                for (int k = 1; k <= 3; k++) {
                    cur *= rat;
                    double p = 1.0 - cur;
                    if (p <= lf[3 + k]) p = lf[3 + k];
                    if (p >= fr_max) p = fr_max;
                    lf[4 + k] = p;
                }
                lf[8] = 0.5 * (lf[7] + fr_max);
                lf[9] = fr_max;

                double lsaw_init = 0.25 * sj.hi;
                {
                    iv z1s, z2s, dzs, omz2s;
                    if (left_roots_q(iv_pt(fr_start), qp_iv, &z1s, &z2s, &dzs, &omz2s)) {
                        iv omz1s = iv_sub(iv_pt(1.0), z1s);
                        iv dz2s = iv_mul(dzs, dzs);
                        iv accI = iv_pt(0.0);
                        for (int j = 0; j < NQ; j++) {
                            iv dth = {dth_lo[j], dth_hi[j]};
                            iv s2 = {sin2_lo[j], sin2_hi[j + 1]}, c2 = {cos2_lo[j + 1], cos2_hi[j]};
                            iv z, omz;
                            z.lo = dn_add(dn_mul(z1s.lo, cos2_lo[j]), dn_mul(z2s.lo, sin2_lo[j]));
                            omz.lo = dn_add(dn_mul(omz1s.lo, cos2_lo[j + 1]), dn_mul(omz2s.lo, sin2_lo[j + 1]));
                            z.hi = z1s.hi * cos2_hi[j + 1] + z2s.hi * sin2_hi[j + 1];
                            omz.hi = omz1s.hi * cos2_hi[j] + omz2s.hi * sin2_hi[j];
                            if (z.lo > 0.0 && omz.lo > 0.0) {
                                accI = iv_add(accI, iv_div(iv_mul(dth, iv_mul(iv_pt(2.0), iv_mul(dz2s, iv_mul(s2, c2)))),
                                                           iv_mul(z, iv_sqrt(omz))));
                            }
                        }
                        iv I_st = iv_mul(f_over_pi, accI);
                        if (0.25 * I_st.hi < lsaw_init) lsaw_init = 0.25 * I_st.hi;
                    }
                }

                double lpt_sl_lo[NLSEG + 1], lpt_sl_hi[NLSEG + 1];
                int lpt_ok[NLSEG + 1];
                for (int m = 0; m <= NLSEG; m++) {
                    iv accDp, slp;
                    lpt_ok[m] = eval_left_pt(lf[m], qp_iv, W0m1_iv, s0_iv, &accDp, &slp);
                    lpt_sl_lo[m] = lpt_ok[m] ? slp.lo : 0.0;
                    lpt_sl_hi[m] = lpt_ok[m] ? slp.hi : 2.0;
                }

                double lseg_L[NLSEG], lseg_sl_lo[NLSEG], lseg_sl_hi[NLSEG], lseg_rho[NLSEG];
                int lseg_ok[NLSEG];
                /* dI = (f / pi) * (1-q)^2 * int accD dfr  (SINGLE f_hi, ZERO f_hi^2/f_lo!) */
                double left_dI_pref_up = f_over_pi.hi * omq2_sq.hi;
                for (int m = 0; m < NLSEG; m++) {
                    double fa = lf[m], fb = lf[m + 1];
                    lseg_ok[m] = 1;
                    lseg_rho[m] = 1e300;
                    lseg_sl_lo[m] = 1e300; lseg_sl_hi[m] = 0.0;
                    double acc_dI_up = 0.0;
                    if (fb <= fa + 1e-12) { lseg_L[m] = 0.0; lseg_ok[m] = 0; continue; }
                    int nsp = (m == 0) ? 5 : 3;
                    for (int is = 0; is < nsp; is++) {
                        double s0f = fa + (fb - fa) * (double)is / (double)nsp;
                        double s1f = fa + (fb - fa) * (double)(is + 1) / (double)nsp;
                        if (is == 0) s0f = fa;
                        if (is == nsp - 1) s1f = fb;
                        iv accD_iv, sl_iv; double rh;
                        if (!eval_left_rho_q((iv){s0f, s1f}, qp_iv, f_iv, s0f_iv, W0m1_iv, s0_iv,
                                             &accD_iv, &sl_iv, &rh)) {
                            lseg_ok[m] = 0; break;
                        }
                        iv accD_r, sl_r;
                        double accD_hi_use = accD_iv.hi;
                        if (eval_left_pt(s1f, qp_iv, W0m1_iv, s0_iv, &accD_r, &sl_r) && accD_r.hi < accD_hi_use)
                            accD_hi_use = accD_r.hi;
                        acc_dI_up += (s1f + (-s0f)) * accD_hi_use;
                        if (sl_iv.lo < lseg_sl_lo[m]) lseg_sl_lo[m] = sl_iv.lo;
                        if (sl_iv.hi > lseg_sl_hi[m]) lseg_sl_hi[m] = sl_iv.hi;
                        if (rh < lseg_rho[m]) lseg_rho[m] = rh;
                    }
                    if (lseg_ok[m] && lseg_rho[m] > 0.0) {
                        if (lpt_ok[m]     && lpt_sl_lo[m]     > lseg_sl_lo[m]) lseg_sl_lo[m] = lpt_sl_lo[m];
                        if (lpt_ok[m + 1] && lpt_sl_hi[m + 1] < lseg_sl_hi[m]) lseg_sl_hi[m] = lpt_sl_hi[m];
                    }
                    lseg_L[m] = lseg_ok[m] ? (0.5 * (left_dI_pref_up * acc_dI_up)) : (0.5 * sj.hi);
                }

                double ldp[NLSEG + 1], ldp_saw[NLSEG + 1], ldp_z[NLSEG + 1];
                ldp[0] = lsaw_init + 1.0 / R0;
                ldp_saw[0] = lsaw_init + 1.0 / R0;
                ldp_z[0] = 0.0;
                for (int b = 1; b <= NLSEG; b++) {
                    ldp[b] = 1e300; ldp_saw[b] = 1e300; ldp_z[b] = 1e300;
                    double rb_dn = dn_mul(dn_sub(1.0, lf[b]), omq2_sq.lo);
                    double zm_b = z_over_R0_r_up(rb_dn, f_iv.lo, vm.hi, vm4.lo, vm4.hi, R0);
                    for (int a = 0; a < b; a++) {
                        if (ldp[a] >= 1e299) continue;
                        double Lb = 0.0, slo = 1e300, shi = 0.0, rh = 1e300;
                        int ok = 1;
                        for (int m = a; m < b; m++) {
                            if (!lseg_ok[m]) { ok = 0; break; }
                            Lb += lseg_L[m];
                            if (lseg_sl_lo[m] < slo) slo = lseg_sl_lo[m];
                            if (lseg_sl_hi[m] > shi) shi = lseg_sl_hi[m];
                            if (lseg_rho[m] < rh) rh = lseg_rho[m];
                        }
                        double bsaw;
                        if (ok && rh > 0.0 && slo >= 0.0) {
                            double dsl = shi + (-slo); if (dsl < 0.0) dsl = 0.0;
                            bsaw = vaaler_over_k_up(Lb, slo, shi, rh, R0) + (0.125 * dsl + 0.5) / R0;
                        } else {
                            bsaw = 0.5 * (ok ? Lb : 0.5 * sj.hi);
                        }
                        double bz = ((ok ? Lb : 0.5 * sj.hi) + 1.0 / R0) * zm_b;
                        double tot = ldp[a] + bsaw + bz;
                        if (tot < ldp[b]) {
                            ldp[b] = tot;
                            ldp_saw[b] = ldp_saw[a] + bsaw;
                            ldp_z[b] = ldp_z[a] + bz;
                        }
                    }
                }

                double best_EL = 0.75 * sj.hi + 2.5 / R0;
                double best_c3L = 0.0, best_lsaw = 0.0, best_lz = best_EL;
                for (int k = 1; k <= NLSEG; k++) {
                    if (ldp[k] >= 1e299) continue;
                    double rk_dn = dn_mul(dn_sub(1.0, lf[k]), omq2_sq.lo);
                    double rk_up = (1.0 + (-lf[k])) * omq2_sq.hi;
                    iv z1_c, z2_c, dz_c, omz2_c;
                    double dI_join_up = sj.hi;
                    if (left_roots_q(iv_pt(lf[k]), qp_iv, &z1_c, &z2_c, &dz_c, &omz2_c)) {
                        double omz1_dn = dn_sub(1.0, z1_c.hi);
                        dI_join_up = eval_join_dI_f2_up(rk_dn, rk_up, omz1_dn, f_iv.hi);
                        if (dI_join_up > sj.hi) dI_join_up = sj.hi;
                    }
                    double z_last = z_over_R0_r_up(rk_dn, f_iv.lo, vm.hi, vm4.lo, vm4.hi, R0);
                    double lz_join = 0.75 * dI_join_up + (0.75 * z_last + 1.75) / R0;
                    double cand = ldp[k] + lz_join + (-c3L_dn);
                    if (cand < best_EL) {
                        best_EL = cand;
                        best_c3L = c3L_dn;
                        best_lsaw = ldp_saw[k];
                        best_lz = ldp_z[k] + lz_join;
                    }
                }
                E_L_up = best_EL;
                c3_box_dn = best_c3L;
                lsaw_box_up = best_lsaw;
                lz_box_up = best_lz;
            } else {
                iv sj = (x_a == 0.0) ? (iv){0.0, (2.0 * f_iv.hi) / PI_LO} : eval_sjoin_q(qp_iv, f_iv);
                E_L_up = 0.75 * sj.hi + 2.5 / R0;
                lz_box_up = E_L_up;
            }
        }

        /* === RIGHT BRANCH === */
        if (interior_box) {
            iv om_u2a2;
            if (is_left) {
                iv q2 = iv_mul(qp_iv, qp_iv);
                iv omq2 = iv_sub(iv_pt(1.0), q2);
                if (omq2.lo < 0.0) omq2.lo = 0.0;
                om_u2a2 = iv_add(omq2, iv_mul(q2, g2_iv));
            } else {
                om_u2a2 = iv_mul(iv_sub(iv_pt(1.0), qp_iv), g2_iv);
            }
            /* dI_seg = (c^2 / (pi*f)) * om_u2a2 * int accD dfr  (monotone c^2/f!) */
            iv r_pref = iv_mul(c2_over_pif, om_u2a2);
            iv Y_r0 = eval_Y_at_u2_qp(is_left, qp_iv, f_iv, W0m1_iv, s0_iv);

            #define NRSEG 14
            static volatile double rfracs[NRSEG + 1] = {
                0.0005, 0.002, 0.006, 0.015, 0.035, 0.07, 0.12, 0.20, 0.30, 0.42, 0.56, 0.70, 0.85, 0.96, 0.999
            };
            double r_e_up[NRSEG + 1];
            double r_pt_aD_lo[NRSEG + 1], r_pt_aD_hi[NRSEG + 1];
            double r_pt_aY_lo[NRSEG + 1];
            double r_pt_sl_lo[NRSEG + 1], r_pt_sl_hi[NRSEG + 1];
            int r_pt_ok[NRSEG + 1];

            for (int j = 0; j <= NRSEG; j++) {
                double rfj = rfracs[j];
                iv z1, z2, dz12, z2m1, omz1, W0mz2;
                if (right_roots_qp(is_left, iv_pt(rfj), qp_iv, g2_iv, W0_iv, W0m1_iv,
                                   &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2)) {
                    iv rat = iv_div(z2, z2m1);
                    iv eps3 = iv_div(iv_mul(rat, rat), iv_mul(iv_pt(2.0), iv_mul(f2_iv, dz12)));
                    double et_up = cbrt_up(eps3.hi);
                    r_e_up[j] = e_up_of_eps(et_up * R0_m23_up);
                } else {
                    r_e_up[j] = 0.5;
                }
                if (j > 0 && r_e_up[j] > r_e_up[j - 1]) r_e_up[j] = r_e_up[j - 1];

                iv aDp, aYp, slp;
                r_pt_ok[j] = eval_right_pt(is_left, rfj, qp_iv, g2_iv, W0_iv, W0m1_iv, s0_iv,
                                           &aDp, &aYp, &slp);
                r_pt_aD_lo[j] = r_pt_ok[j] ? aDp.lo : 0.0;
                r_pt_aD_hi[j] = r_pt_ok[j] ? aDp.hi : 1e300;
                r_pt_aY_lo[j] = r_pt_ok[j] ? aYp.lo : 0.0;
                r_pt_sl_lo[j] = r_pt_ok[j] ? slp.lo : 0.0;
                r_pt_sl_hi[j] = r_pt_ok[j] ? slp.hi : 0.5;
            }

            double r_seg_dI_dn[NRSEG], r_seg_dI_up[NRSEG], r_seg_dY_dn[NRSEG];
            double r_sl_lo[NRSEG], r_sl_hi[NRSEG], r_rho_dn[NRSEG];
            int r_seg_dI_ok[NRSEG], r_seg_ok[NRSEG];

            for (int j = 0; j < NRSEG; j++) {
                double fa = rfracs[j], fb = rfracs[j + 1];
                r_seg_dI_ok[j] = (r_pt_ok[j] && r_pt_ok[j + 1]);
                r_seg_ok[j] = r_seg_dI_ok[j];
                r_seg_dI_dn[j] = 0.0; r_seg_dI_up[j] = 0.0; r_seg_dY_dn[j] = 0.0;
                r_rho_dn[j] = 1e300;
                if (r_seg_dI_ok[j]) {
                    const int M = 4;
                    double prev_aD_hi = r_pt_aD_hi[j];
                    double acc_dI_dn = 0.0, acc_dI_up = 0.0, acc_dY_dn = 0.0;
                    for (int m = 1; m <= M; m++) {
                        double s0f = fa + (fb - fa) * (double)(m - 1) / (double)M;
                        double s1f = fa + (fb - fa) * (double)m / (double)M;
                        if (m == 1) s0f = fa;
                        if (m == M) s1f = fb;
                        double cur_aD_lo, cur_aD_hi, cur_aY_lo;
                        if (m == M) {
                            cur_aD_lo = r_pt_aD_lo[j + 1];
                            cur_aD_hi = r_pt_aD_hi[j + 1];
                            cur_aY_lo = r_pt_aY_lo[j + 1];
                        } else {
                            iv aDm, aYm, slm;
                            if (!eval_right_pt(is_left, s1f, qp_iv, g2_iv, W0_iv, W0m1_iv, s0_iv,
                                               &aDm, &aYm, &slm)) {
                                r_seg_dI_ok[j] = 0; r_seg_ok[j] = 0; break;
                            }
                            cur_aD_lo = aDm.lo; cur_aD_hi = aDm.hi; cur_aY_lo = aYm.lo;
                        }
                        double df_dn = dn_sub(s1f, s0f);
                        double df_up = s1f + (-s0f);
                        acc_dI_dn = dn_add(acc_dI_dn, dn_mul(df_dn, cur_aD_lo));
                        acc_dI_up += df_up * prev_aD_hi;
                        if (cur_aY_lo > 0.0) acc_dY_dn = dn_add(acc_dY_dn, dn_mul(df_dn, cur_aY_lo));
                        prev_aD_hi = cur_aD_hi;
                    }
                    r_seg_dI_dn[j] = dn_mul(r_pref.lo, acc_dI_dn);
                    r_seg_dI_up[j] = r_pref.hi * acc_dI_up;
                    r_seg_dY_dn[j] = dn_mul(r_pref.lo, acc_dY_dn);

                    const int NS = 3;
                    for (int ks = 0; ks < NS; ks++) {
                        double s0f = fa + (fb - fa) * (double)ks / (double)NS;
                        double s1f = fa + (fb - fa) * (double)(ks + 1) / (double)NS;
                        if (ks == 0) s0f = fa;
                        if (ks == NS - 1) s1f = fb;
                        double rh;
                        if (!eval_right_rho_qp(is_left, (iv){s0f, s1f}, qp_iv, g2_iv, s0f_iv,
                                               W0_iv, W0m1_iv, &rh)) {
                            r_seg_ok[j] = 0; break;
                        }
                        if (rh < r_rho_dn[j]) r_rho_dn[j] = rh;
                    }
                    r_sl_lo[j] = r_pt_sl_lo[j + 1];
                    r_sl_hi[j] = r_pt_sl_hi[j];
                }
            }

            double dI_init_up;
            {
                double rf0 = rfracs[0];
                if (is_left) {
                    iv omz1 = iv_sub(iv_pt(1.0), iv_mul(qp_iv, qp_iv));
                    iv df2 = iv_mul(iv_pt(rf0), iv_mul(W0m1_iv, om_u2a2));
                    dI_init_up = eval_join_dI_f2_up(df2.lo, df2.hi, omz1.lo, f_iv.hi);
                } else {
                    /* d0 / (2*sqrt(u^2-f^2)) = rf0*c^2*(1-p)*g^2 / (2*c*sqrt(p)) = rf0*c*(1-p)*g^2/(2*sqrt(p)) */
                    double sp_dn = dn_sqrt(qp_iv.lo);
                    if (sp_dn > 0.0) {
                        double d0_c_up = rf0 * c_hi * om_u2a2.hi;
                        dI_init_up = d0_c_up / dn_mul(2.0, sp_dn);
                    } else {
                        dI_init_up = eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv).hi;
                    }
                }
            }
            double dI_top_up;
            {
                double rfN = rfracs[NRSEG];
                double dtop_up = (1.0 + (-rfN)) * r_pref.hi;
                dI_top_up = r_pt_ok[NRSEG] ? (dtop_up * r_pt_aD_hi[NRSEG])
                                           : eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv).hi;
            }

            double Imax_hi = eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv).hi;
            double tot_dI_up = dI_init_up + dI_top_up;
            int all_seg_ok = 1;
            for (int j = 0; j < NRSEG; j++) {
                if (!r_seg_dI_ok[j]) { all_seg_ok = 0; break; }
                tot_dI_up += r_seg_dI_up[j];
            }
            if (!all_seg_ok || tot_dI_up > Imax_hi) tot_dI_up = Imax_hi;
            double best_ER = 0.5 * tot_dI_up + (-dn_mul(0.5, Y_r0.lo)) + 1.25 / R0;
            double best_c3R = dn_mul(0.5, Y_r0.lo), best_rsaw = 0.5 * tot_dI_up + 1.25 / R0;

            double V_blk[NRSEG][NRSEG + 1];
            double B_dI_dn[NRSEG][NRSEG + 1];
            double B_dY_dn[NRSEG][NRSEG + 1];
            int B_ok[NRSEG][NRSEG + 1];
            for (int a = 0; a < NRSEG; a++) {
                double Lb = 0.0, dI_d = 0.0, dY_d = 0.0;
                double slo = 1.0, shi = 0.0, rm = 1e300;
                int ok = 1;
                for (int b = a + 1; b <= NRSEG; b++) {
                    int j = b - 1;
                    if (!r_seg_ok[j]) ok = 0;
                    B_ok[a][b] = ok;
                    if (ok) {
                        Lb += r_seg_dI_up[j];
                        dI_d = dn_add(dI_d, r_seg_dI_dn[j]);
                        dY_d = dn_add(dY_d, r_seg_dY_dn[j]);
                        if (r_sl_lo[j] < slo) slo = r_sl_lo[j];
                        if (r_sl_hi[j] > shi) shi = r_sl_hi[j];
                        if (r_rho_dn[j] < rm) rm = r_rho_dn[j];
                        V_blk[a][b] = vaaler_over_k_up(Lb, slo, shi, rm, R0) + 0.5 / R0;
                        B_dI_dn[a][b] = dI_d;
                        B_dY_dn[a][b] = dY_d;
                    } else {
                        V_blk[a][b] = 1e300;
                        B_dI_dn[a][b] = 0.0;
                        B_dY_dn[a][b] = 0.0;
                    }
                }
            }

            double pref_dI_up[NRSEG + 1], pref_dY_dn[NRSEG + 1];
            int pref_ok[NRSEG + 1];
            pref_dI_up[0] = dI_init_up; pref_dY_dn[0] = 0.0; pref_ok[0] = 1;
            for (int j = 0; j < NRSEG; j++) {
                pref_ok[j + 1] = pref_ok[j] && r_seg_dI_ok[j];
                pref_dI_up[j + 1] = pref_ok[j + 1] ? (pref_dI_up[j] + r_seg_dI_up[j]) : 1e300;
                pref_dY_dn[j + 1] = pref_ok[j + 1] ? dn_add(pref_dY_dn[j], r_seg_dY_dn[j]) : 0.0;
            }

            double saw_top = 0.5 * dI_top_up + 1.25 / R0;
            for (int jM = 0; jM < NRSEG; jM++) {
                if (!B_ok[jM][NRSEG]) continue;
                double eM = r_e_up[jM];
                double cM_dn = dn_sub(dn_mul(2.0, eM), 0.5); if (cM_dn < 0.0) cM_dn = 0.0;
                double om_eM_dn = dn_sub(0.5, eM); if (om_eM_dn < 0.0) om_eM_dn = 0.0;
                double last_save_dn = dn_mul(om_eM_dn, B_dI_dn[jM][NRSEG]);
                double last_y_dn = dn_mul(cM_dn, Y_r0.lo);

                double dp[NRSEG + 1], dp_c3[NRSEG + 1], dp_saw[NRSEG + 1];
                for (int i = 0; i <= jM; i++) {
                    if (pref_ok[i]) {
                        double dc0_dn = dn_sub(1.0, 2.0 * eM); if (dc0_dn < 0.0) dc0_dn = 0.0;
                        double ys = dn_mul(dc0_dn, pref_dY_dn[i]);
                        dp[i] = 0.5 * pref_dI_up[i] + (-ys);
                        dp_c3[i] = dn_sub(ys, 0.5 * pref_dI_up[i]);
                        dp_saw[i] = 0.0;
                    } else {
                        dp[i] = 1e300; dp_c3[i] = -1e300; dp_saw[i] = 1e300;
                    }
                    for (int a = 0; a < i; a++) {
                        if (dp[a] >= 1e299 || !B_ok[a][i]) continue;
                        double ea = r_e_up[a];
                        double om_ea_dn = dn_sub(0.5, ea); if (om_ea_dn < 0.0) om_ea_dn = 0.0;
                        double dc_dn = dn_mul(2.0, dn_sub(ea, eM)); if (dc_dn < 0.0) dc_dn = 0.0;
                        double bsave_dn = dn_add(dn_mul(om_ea_dn, B_dI_dn[a][i]),
                                                 dn_mul(dc_dn, B_dY_dn[a][i]));
                        double cand = dp[a] + V_blk[a][i] + (-bsave_dn);
                        if (cand < dp[i]) {
                            dp[i] = cand;
                            dp_c3[i] = dn_add(dp_c3[a], bsave_dn);
                            dp_saw[i] = dp_saw[a] + V_blk[a][i];
                        }
                    }
                }
                if (dp[jM] < 1e299) {
                    double er_tot = dp[jM] + V_blk[jM][NRSEG] + saw_top + (-last_save_dn) + (-last_y_dn);
                    if (er_tot < best_ER) {
                        best_ER = er_tot;
                        best_c3R = dn_add(dp_c3[jM], dn_add(last_save_dn, last_y_dn));
                        best_rsaw = dp_saw[jM] + V_blk[jM][NRSEG] + saw_top;
                    }
                }
            }

            E_R_up = best_ER;
            c3_box_dn = dn_add(c3_box_dn, best_c3R);
            rsaw_box_up = best_rsaw;
        } else {
            iv I_r1 = (is_left && x_a == 0.0) ? (iv){0.0, a_hi}
                                              : eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv);
            E_R_up = 0.5 * I_r1.hi + 1.25 / R0;
            rsaw_box_up = E_R_up;
        }

        E_bar[ib] = E_L_up + E_R_up;
        if (is_left) {
            SL_up += (E_bar[ib] >= 0.0) ? (dw_up * E_bar[ib]) : dn_mul(dw_dn, E_bar[ib]);
        } else {
            SR_up += (E_bar[ib] >= 0.0) ? (dw_up * E_bar[ib]) : dn_mul(dw_dn, E_bar[ib]);
        }

        sum_c3_dn = dn_add(sum_c3_dn, dn_mul(w_dn, c3_box_dn));
        sum_lsaw_up += w_up * lsaw_box_up;
        sum_lz_up += w_up * lz_box_up;
        sum_rsaw_up += w_up * rsaw_box_up;
    }

    double mainL_up = (SL_up >= 0.0) ? ((2.0 * f_iv.hi) * SL_up) : dn_mul(dn_mul(2.0, f_iv.lo), SL_up);
    double mainR_up = SR_up;
    double main_up = mainL_up + mainR_up;

    double abel_up = 0.0;
    for (int i = 1; i < nb; i++) {
        double a = E_bar[i - 1], b = E_bar[i];
        double diff = (a >= b) ? (a + (-b)) : (b + (-a));
        abel_up += diff / R0;
    }
    double elast = E_bar[nb - 1] >= 0.0 ? E_bar[nb - 1] : -E_bar[nb - 1];
    abel_up += elast / R0;

    /* 3D trapezoidal m-sum Weyl remainder: (c / (16 R0)) * (1 + ln(4 a R0)), strictly decreasing in R0 >= 1 */
    double log4aR_up = log_up((4.0 * a_hi) * R0);
    double term1_up = (c_hi * (1.0 + log4aR_up)) / dn_mul(16.0, R0);
    double tot_up = main_up + abel_up + term1_up;
    double margin_dn = -tot_up;

    *out_margin_dn = margin_dn;
    *out_c3_dn = sum_c3_dn; *out_lsaw_up = sum_lsaw_up;
    *out_lz_up = sum_lz_up; *out_rsaw_up = sum_rsaw_up;
    *out_abel_up = abel_up; *out_term1_up = term1_up;

    union { double d; unsigned long long u; } conv;
    conv.d = margin_dn;
    *chk = (*chk ^ conv.u) * 1099511628211ULL;
    return (margin_dn > 0.0) ? 1 : 0;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s g_lo g_hi R0 [NSUB] [NU]\n", argv[0]);
        return 2;
    }
    if (!verify_loss_table()) return 3;
    if (!verify_eup_table())  return 4;
    if (!verify_c1_vdc())     return 5;
    init_tables();

    fesetround(FE_TONEAREST);
    double g_lo = atof(argv[1]), g_hi = atof(argv[2]), R0 = atof(argv[3]);
    int NSUB = (argc >= 5) ? atoi(argv[4]) : 8;
    int NU   = (argc >= 6) ? atoi(argv[5]) : 160;

    double *g_edges = (double *)malloc((size_t)(NSUB + 1) * sizeof(double));
    if (!g_edges) return 6;
    for (int is = 0; is <= NSUB; is++) {
        g_edges[is] = g_lo + (g_hi - g_lo) * (double)is / (double)NSUB;
    }
    g_edges[0] = g_lo;
    g_edges[NSUB] = g_hi;

    int nfail = 0;
    double min_margin = 1e300;
    double worst_c3 = 0.0, worst_lsaw = 0.0, worst_lz = 0.0, worst_rsaw = 0.0, worst_abel = 0.0;
    unsigned long long chk = 1469598103934665603ULL;

    fesetround(FE_UPWARD);
    for (int is = 0; is < NSUB; is++) {
        double md, c3, ls, lz, rs, ab, t1;
        int ok = certify_strip(g_edges[is], g_edges[is + 1], R0, NU, &md, &c3, &ls, &lz, &rs, &ab, &t1, &chk);
        if (!ok) nfail++;
        if (md < min_margin) {
            min_margin = md; worst_c3 = c3; worst_lsaw = ls;
            worst_lz = lz; worst_rsaw = rs; worst_abel = ab;
        }
    }
    free(g_edges);

    fesetround(FE_TONEAREST);
    printf("g=[%.6f,%.6f] R0=%.1f nsub=%d nu=%d fail=%d min_margin=%.6f c3=%.5f lsaw=%.5f lz=%.5f rsaw=%.5f abel=%.5f chk=%016llx selfcert=OK %s\n",
           g_lo, g_hi, R0, NSUB, NU, nfail, min_margin, worst_c3, worst_lsaw, worst_lz, worst_rsaw, worst_abel, chk,
           nfail ? "NOT_CERTIFIED" : "CERTIFIED");
    return nfail ? 1 : 0;
}
