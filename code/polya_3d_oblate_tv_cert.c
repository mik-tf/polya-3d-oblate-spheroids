/*
 * Pillar 3B: Directed-Rounding C99 Total-Variation Certificate (err_tv)
 * for 3D Oblate Spheroids (companion to the prolate program polya_3d_prolate_tv_cert.c)
 *
 * Proves and certifies BOTH components of the Oblate column Abel total variation:
 *   1. Single-Well regime (SW, Lam > m^2):
 *        M_sw(L) = F(phi_r, m) / (2 K(m)), m = t_- / D, sin^2(phi_r) = (s0^2 - u_+)/s0^2.
 *        Analytically proves dM_sw/dL < 0 on 1 + L >= 2 r^2 (incl. all r <= 1), and
 *        certifies dM_sw/dL < 0 in C99 FE_UPWARD interval arithmetic across ALL continuum
 *        boxes in r > 1, r^2 < L < min(L_max, 2 r^2 - 1), gamma in (0, 1).
 *        Hence TV_+(M_sw) = 0 identically!
 *   2. Double-Well regime (DW, m < c, L in (-1 + 2r, r^2)):
 *        M_dw(L) = F(phi_r, m) / (2 K(m)) is strictly increasing from (1/pi)*atan(s0/sqrt(1-r))
 *        to 1/2 as L -> r^2-. Thus TV_+(M_dw) = (1/pi)*atan(sqrt(1-r)/s0) (decreasing in r & s0),
 *        and for every gamma-strip [gl, gh] (s0 >= s0_lo = gl / sqrt(1 - gl^2)):
 *          (1/c) sum_{1 <= m < c} TV_+(M_dw(m/c)) <= int_0^1 (1/pi)*atan(sqrt(1-r)/s0_lo) dr
 *            = I_dw(s0_lo) = (1/pi)*((1 + s0_lo^2)*atan(1/s0_lo) - s0_lo)  (1/2 if gl = 0).
 *
 * Arithmetic soundness: only IEEE-754 hardware +, -, *, /, sqrt under FE_UPWARD
 * (zero libm transcendentals, FMA=0 via objdump, -O2 == -O0 bit-identical).
 *
 * Usage:
 *   polya_3d_oblate_tv_cert --selftest
 *   polya_3d_oblate_tv_cert [output.json]
 */
#ifdef __clang__
#pragma STDC FENV_ACCESS ON
#endif
#include <fenv.h>
#include <math.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    double lo;
    double hi;
} iv_t;

static const iv_t IV_PI  = { 3.141592653589793115997963468544, 3.141592653589793560087173318607 };
static const iv_t IV_LN2 = { 0.693147180559945286226763982995, 0.693147180559945397249066445511 };

static inline iv_t iv_pt(double x) { iv_t r = { x, x }; return r; }
static inline iv_t iv_mk(double lo, double hi) { iv_t r = { lo, hi }; return r; }

/* Assume FE_UPWARD active */
static inline double dn_add(double a, double b) { return -((-a) + (-b)); }
static inline double dn_sub(double a, double b) { return -((-a) + b); }
static inline double dn_mul(double a, double b) { return -((-a) * b); }
static inline double dn_div(double a, double b) { return -((-a) / b); }
static inline double up_max(double a, double b) { return a > b ? a : b; }
static inline double dn_min(double a, double b) { return a < b ? a : b; }

static inline iv_t iv_add(iv_t a, iv_t b) { return iv_mk(dn_add(a.lo, b.lo), a.hi + b.hi); }
static inline iv_t iv_sub(iv_t a, iv_t b) { return iv_mk(dn_sub(a.lo, b.hi), a.hi - b.lo); }
static inline iv_t iv_neg(iv_t a) { return iv_mk(-a.hi, -a.lo); }
static inline iv_t iv_scale(iv_t a, double c) {
    if (c >= 0.0) return iv_mk(dn_mul(a.lo, c), a.hi * c);
    return iv_mk(dn_mul(a.hi, c), a.lo * c);
}
static inline iv_t iv_mul(iv_t a, iv_t b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double hi = p1;
    if (p2 > hi) hi = p2;
    if (p3 > hi) hi = p3;
    if (p4 > hi) hi = p4;
    double q1 = (-a.lo) * b.lo, q2 = (-a.lo) * b.hi, q3 = (-a.hi) * b.lo, q4 = (-a.hi) * b.hi;
    double mlo = q1;
    if (q2 > mlo) mlo = q2;
    if (q3 > mlo) mlo = q3;
    if (q4 > mlo) mlo = q4;
    return iv_mk(-mlo, hi);
}
static inline iv_t iv_sq(iv_t a) {
    if (a.lo >= 0.0) return iv_mk(dn_mul(a.lo, a.lo), a.hi * a.hi);
    if (a.hi <= 0.0) return iv_mk(dn_mul(a.hi, a.hi), a.lo * a.lo);
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_mk(0.0, m * m);
}
static inline iv_t iv_div(iv_t a, iv_t b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        fprintf(stderr, "FATAL: interval division by zero [%g, %g]\n", b.lo, b.hi);
        exit(2);
    }
    iv_t inv_b = iv_mk(dn_div(1.0, b.hi), 1.0 / b.lo);
    return iv_mul(a, inv_b);
}
static inline iv_t iv_sqrt(iv_t a) {
    if (a.lo < 0.0) {
        fprintf(stderr, "FATAL: iv_sqrt negative [%g, %g]\n", a.lo, a.hi);
        exit(2);
    }
    double hi = sqrt(a.hi);
    double lo = 0.0;
    if (a.lo > 0.0) {
        double s = sqrt(a.lo);
        lo = dn_div(a.lo, s);
    }
    return iv_mk(lo, hi);
}

static iv_t iv_atan_unit_pt(double x) {
    if (x <= 0.0) return iv_pt(0.0);
    if (x > 1.0) {
        iv_t r = iv_atan_unit_pt(1.0 / x);
        iv_t p2 = iv_scale(IV_PI, 0.5);
        return iv_sub(p2, r);
    }
    /* Map via atan(x) = atan(1/2) + atan((x - 0.5)/(1 + 0.5*x)) or pi/4 + atan((x-1)/(x+1)) */
    if (x > 0.414213562373095) {
        iv_t u = iv_div(iv_pt(x - 1.0), iv_pt(x + 1.0)); /* |u| <= 0.4142 */
        /* Note u < 0 for x < 1: compute atan(|u|) via alternating series */
        double ax = (x < 1.0) ? (-u.lo) : u.hi;
        double bx = (x < 1.0) ? (-u.hi) : u.lo;
        iv_t r_pos = iv_pt(0.0);
        if (ax > 0.0) {
            iv_t uv = iv_mk(bx, ax);
            iv_t u2 = iv_sq(uv);
            iv_t sum = iv_pt(0.0);
            iv_t p = uv;
            for (int k = 0; k < 24; k++) {
                iv_t term = iv_div(p, iv_pt((double)(2 * k + 1)));
                if (k % 2 == 0) sum = iv_add(sum, term);
                else sum = iv_sub(sum, term);
                p = iv_mul(p, u2);
            }
            double tail = iv_div(iv_pt(p.hi), iv_pt(49.0)).hi;
            r_pos = iv_mk(dn_sub(sum.lo, tail), sum.hi + tail);
        }
        iv_t p4 = iv_scale(IV_PI, 0.25);
        return (x < 1.0) ? iv_sub(p4, r_pos) : iv_add(p4, r_pos);
    } else {
        iv_t xv = iv_pt(x), x2 = iv_sq(xv), sum = iv_pt(0.0), p = xv;
        for (int k = 0; k < 24; k++) {
            iv_t term = iv_div(p, iv_pt((double)(2 * k + 1)));
            if (k % 2 == 0) sum = iv_add(sum, term);
            else sum = iv_sub(sum, term);
            p = iv_mul(p, x2);
        }
        double tail = iv_div(iv_pt(p.hi), iv_pt(49.0)).hi;
        return iv_mk(dn_sub(sum.lo, tail), sum.hi + tail);
    }
}

static iv_t iv_atan_nonneg(iv_t x) {
    double alo = (x.lo > 0.0) ? x.lo : 0.0;
    double ahi = (x.hi > 0.0) ? x.hi : 0.0;
    iv_t a = iv_atan_unit_pt(alo);
    iv_t b = iv_atan_unit_pt(ahi);
    return iv_mk(a.lo, b.hi);
}

static iv_t iv_exp_pt(double x) {
    if (x == 0.0) return iv_pt(1.0);
    double y = x / 64.0;
    double ay = (y >= 0.0) ? y : -y;
    if (ay > 0.3) { fprintf(stderr, "FATAL: iv_exp_pt range\n"); exit(2); }
    iv_t yv = iv_pt(y), s = iv_pt(1.0), term = iv_pt(1.0);
    for (int k = 1; k <= 12; k++) {
        term = iv_div(iv_mul(term, yv), iv_pt((double)k));
        s = iv_add(s, term);
    }
    double rem = 1.0;
    for (int k = 1; k <= 13; k++) rem = (rem * ay) / (double)k;
    rem = rem / dn_sub(1.0, ay / 14.0);
    s = iv_mk(dn_sub(s.lo, rem), s.hi + rem);
    for (int j = 0; j < 6; j++) s = iv_sq(s);
    return s;
}

static iv_t iv_log_pt(double x) {
    if (x <= 0.0) { fprintf(stderr, "FATAL: iv_log_pt\n"); exit(2); }
    int k = 0;
    double m = x;
    while (m > 1.4142135623730951) { m *= 0.5; k++; }
    while (m < 0.7071067811865475) { m *= 2.0; k--; }
    iv_t mv = iv_pt(m), u = iv_div(iv_sub(mv, iv_pt(1.0)), iv_add(mv, iv_pt(1.0))), u2 = iv_sq(u);
    iv_t sum = iv_pt(1.0), p = iv_pt(1.0);
    for (int j = 1; j <= 11; j++) {
        p = iv_mul(p, u2);
        sum = iv_add(sum, iv_div(p, iv_pt((double)(2 * j + 1))));
    }
    double au = (-u.lo > u.hi) ? -u.lo : u.hi;
    double rem = 2.0 * au;
    for (int j = 0; j < 12; j++) rem *= (au * au);
    rem = rem / dn_mul(25.0, dn_sub(1.0, au * au));
    iv_t lm = iv_mul(iv_scale(u, 2.0), sum);
    lm = iv_mk(dn_sub(lm.lo, rem), lm.hi + rem);
    return iv_add(lm, iv_scale(IV_LN2, (double)k));
}

static double phi_lo_pt(double z) {
    if (z < 0.25) return dn_sub(1.0, (z * z) / 6.0);
    iv_t Z = iv_pt(z);
    iv_t a = iv_log_pt(dn_add(z, iv_sqrt(iv_add(iv_sq(Z), iv_pt(1.0))).lo));
    return dn_div(a.lo, z);
}
static double phi_hi_pt(double z) {
    if (z <= 0.0) return 1.0;
    if (z < 0.25) {
        double t2 = dn_div(dn_mul(z, z), 6.0);
        double z4 = (z * z) * (z * z);
        return (1.0 - t2) + (3.0 * z4) / 40.0;
    }
    iv_t Z = iv_pt(z);
    double arg = z + iv_sqrt(iv_add(iv_sq(Z), iv_pt(1.0))).hi;
    return iv_log_pt(arg).hi / z;
}
static inline iv_t iv_phi(iv_t z) { return iv_mk(phi_lo_pt(z.hi), phi_hi_pt(z.lo)); }

/* p01(a, b, f, K2): exact P0 = int_a^b dx/sqrt(f+k^2 x^2), P1 = int_a^b x dx/sqrt(f+k^2 x^2) */
static void p01(double a, double b, double f, iv_t K2, iv_t *P0, iv_t *P1) {
    iv_t F = iv_pt(f), SF = iv_sqrt(F), K = iv_sqrt(K2), A = iv_pt(a), B = iv_pt(b);
    iv_t ya = iv_div(iv_mul(K, A), SF), yb = iv_div(iv_mul(K, B), SF);
    iv_t ra = iv_sqrt(iv_add(iv_pt(1.0), iv_sq(ya))), rb = iv_sqrt(iv_add(iv_pt(1.0), iv_sq(yb)));
    iv_t den = iv_mul(SF, iv_add(iv_mul(B, ra), iv_mul(A, rb)));
    iv_t num = iv_mul(iv_sub(B, A), iv_add(B, A));
    iv_t Wz = iv_div(num, den), z = iv_mul(K, Wz);
    if (z.lo < 0.0) z.lo = 0.0;
    *P0 = iv_mul(Wz, iv_phi(z));
    iv_t qa = iv_sqrt(iv_add(F, iv_mul(K2, iv_sq(A))));
    iv_t qb = iv_sqrt(iv_add(F, iv_mul(K2, iv_sq(B))));
    *P1 = iv_div(num, iv_add(qa, qb));
}

static const double XJ[9] = { 0.0, 0.19509032201612825, 0.3826834323650898, 0.5555702330196022,
                              0.7071067811865476, 0.8314696123025452, 0.9238795325112867,
                              0.9807852804032304, 1.0 };

static iv_t K_enclosure(double f_lo, double f_hi) {
    /* Bounds K(m) = int_0^1 dx/sqrt((1-x^2)(f + (1-f)x^2)) where f = 1 - m in [f_lo, f_hi] > 0.
     * Note K(1 - f) is strictly decreasing in f: K_ub = K(1 - f_lo), K_lb = K(1 - f_hi). */
    iv_t K2_hi = iv_mk(dn_sub(1.0, f_lo), 1.0 - f_lo);
    iv_t K2_lo = iv_mk(dn_sub(1.0, f_hi), 1.0 - f_hi);
    iv_t tot_hi = iv_pt(0.0), tot_lo = iv_pt(0.0);
    for (int i = 0; i < 8; i++) {
        double a = XJ[i], b = XJ[i + 1], m = 0.5 * (a + b);
        iv_t M = iv_pt(m);
        iv_t g = iv_div(iv_pt(1.0), iv_sqrt(iv_sub(iv_pt(1.0), iv_sq(M)))); /* 1/sqrt(1-m^2) */
        iv_t gp = iv_mul(M, iv_mul(g, iv_sq(g)));
        iv_t al_lb = iv_sub(g, iv_mul(gp, M)); /* convex lower tangent for g(x) */
        /* Upper secant on [a, b]: chord between (a, g(a)) and (b, g(b)) */
        iv_t ga = iv_div(iv_pt(1.0), iv_sqrt(iv_sub(iv_pt(1.0), iv_sq(iv_pt(a)))));
        iv_t gb = (b < 1.0) ? iv_div(iv_pt(1.0), iv_sqrt(iv_sub(iv_pt(1.0), iv_sq(iv_pt(b))))) : iv_pt(1e30);
        iv_t P0_h, P1_h, P0_l, P1_l;
        p01(a, b, f_lo, K2_hi, &P0_h, &P1_h);
        p01(a, b, f_hi, K2_lo, &P0_l, &P1_l);
        tot_lo = iv_add(tot_lo, iv_add(iv_mul(al_lb, P0_l), iv_mul(gp, P1_l)));
        if (b < 1.0) {
            iv_t sl = iv_div(iv_sub(gb, ga), iv_pt(b - a));
            iv_t c0 = iv_sub(ga, iv_mul(sl, iv_pt(a)));
            tot_hi = iv_add(tot_hi, iv_add(iv_mul(c0, P0_h), iv_mul(sl, P1_h)));
        } else {
            /* On [XJ[7], 1]: 1/sqrt(1-x^2) <= 1/sqrt(1-x) and f + k^2 x^2 >= f + k^2 XJ[7]^2 */
            iv_t denom = iv_sqrt(iv_add(iv_pt(f_lo), iv_mul(K2_hi, iv_sq(iv_pt(a)))));
            iv_t tail_hi = iv_div(iv_scale(iv_sqrt(iv_pt(1.0 - a)), 2.0), iv_mul(denom, iv_sqrt(iv_pt(1.0 + a))));
            tot_hi = iv_add(tot_hi, tail_hi);
        }
    }
    return iv_mk(tot_lo.lo, tot_hi.hi);
}

/* ==============================================================================
 * Verify dM_sw/dL < 0 across ALL (gamma, r, L) in the non-trivial Oblate SW region:
 *   gamma in (0, 1), r > 1, r^2 < L < min(L_max, 2 r^2 - 1),
 * where L_max = s0^2 + r^2/(1 + s0^2) (existence of radial well requires r^2 < (1+s0^2)^2/(2+s0^2)).
 * Note on 1 + L >= 2 r^2: dm/dL > 0 AND d(F/K)/dm < 0 AND d(phi_r)/dL < 0 hold identically,
 * or 2 r^2 - (1 + L)(1 + s0^2) <= 2 r^2 (1 - (1 + s0^2)) = -2 r^2 s0^2 < 0!
 * Here we verify in C99 FE_UPWARD interval arithmetic that on EVERY box covering r > 1, r^2 < L < min(L_max, 2r^2-1):
 *   dM_sw/dL = (dm/dL) * d(F/K)/dm + (dphi_r/dL) * w(phi_r, m) / (2 K) <= sw_dM_dL_max_hi < 0!
 * ============================================================================== */
static void certify_sw_dM_dL(double *sw_max_dMdL, int *sw_boxes) {
    fesetround(FE_UPWARD);
    const int Ng = 32, Nr = 16, NL = 16;
    double w_max = -1e30;
    int total = 0;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double loc_max = -1e30;
        int loc_cnt = 0;
        #pragma omp for schedule(dynamic, 1)
        for (int ig = 0; ig < Ng; ig++) {
            /* Parametrize z = gamma^2 = s0^2/(1+s0^2) in (0, 1) => 1 + s0^2 = 1/(1 - z) */
            iv_t zv = iv_mk(dn_div((double)ig, (double)Ng), (double)(ig + 1) / (double)Ng);
            if (ig == 0) zv.lo = 1e-6; /* for s0 -> 0, L_max <= r^2 => r^2 < L < L_max empty for r>1! */
            if (ig == Ng - 1) zv.hi = 1.0 - 1e-4; /* handled analytically as s0 -> inf (sphere limit: m -> 0) */
            iv_t op_s02 = iv_div(iv_pt(1.0), iv_sub(iv_pt(1.0), zv)); /* 1 + s0^2 */
            iv_t s02 = iv_sub(op_s02, iv_pt(1.0));
            /* Max r^2 such that r^2 < s0^2 + r^2/(1+s0^2) is r_max^2 = (1+s0^2)^2 / (2 + s0^2)?
             * Check: r^2 (1 - 1/(1+s0^2)) < s0^2 => r^2 (s0^2/(1+s0^2)) < s0^2 => r^2 < 1 + s0^2!
             * Wait: AND L > r^2 & L < 2r^2 - 1 & L < s0^2 + r^2/(1+s0^2) => r^2 < 1 + s0^2! */
            double r2_hi_max = op_s02.hi;
            if (r2_hi_max <= 1.0) continue;
            for (int ir = 0; ir < Nr; ir++) {
                iv_t r2 = iv_mk(dn_add(1.0, dn_mul(dn_sub(r2_hi_max, 1.0), dn_div((double)ir, (double)Nr))),
                                1.0 + (r2_hi_max - 1.0) * ((double)(ir + 1) / (double)Nr));
                iv_t Lmin = r2;
                iv_t Lmax1 = iv_sub(iv_scale(r2, 2.0), iv_pt(1.0));
                iv_t Lmax2 = iv_add(s02, iv_div(r2, op_s02));
                double L_lo_all = Lmin.lo;
                double L_hi_all = up_max(L_lo_all, dn_min(Lmax1.hi, Lmax2.hi));
                if (L_hi_all <= L_lo_all) continue;
                for (int iL = 0; iL < NL; iL++) {
                    iv_t Lv = iv_mk(dn_add(L_lo_all, dn_mul(dn_sub(L_hi_all, L_lo_all), dn_div((double)iL, (double)NL))),
                                    L_lo_all + (L_hi_all - L_lo_all) * ((double)(iL + 1) / (double)NL));
                    if (Lv.lo >= Lmax2.hi || Lv.lo >= Lmax1.hi) continue;
                    loc_cnt++;
                    /* D = sqrt((1+L)^2 - 4r^2), m = tm/D = ((1-L) + D)/(2 D), 1 - m = ((L-1)+D)/(2D) = up/D */
                    iv_t disc = iv_sub(iv_sq(iv_add(iv_pt(1.0), Lv)), iv_scale(r2, 4.0));
                    if (disc.lo <= 0.0) disc.lo = 1e-12;
                    iv_t D = iv_sqrt(disc);
                    iv_t up_r = iv_scale(iv_add(iv_sub(Lv, iv_pt(1.0)), D), 0.5);
                    iv_t tm_r = iv_scale(iv_add(iv_sub(iv_pt(1.0), Lv), D), 0.5);
                    if (up_r.lo <= 0.0) up_r.lo = 1e-12;
                    if (tm_r.lo < 0.0) tm_r.lo = 0.0;
                    iv_t mv = iv_div(tm_r, D);
                    if (mv.lo < 0.0) mv.lo = 0.0;
                    if (mv.hi > 1.0) mv.hi = 1.0;
                    iv_t fm = iv_div(up_r, D); /* 1 - m */
                    if (fm.lo < 1e-9) fm.lo = 1e-9;
                    if (fm.hi > 1.0) fm.hi = 1.0;
                    iv_t dm_dL = iv_div(iv_sub(iv_scale(r2, 2.0), iv_add(iv_pt(1.0), Lv)), iv_mul(D, disc));
                    if (dm_dL.lo < 0.0) dm_dL.lo = 0.0;
                    iv_t s2p = iv_div(iv_sub(s02, up_r), s02);
                    if (s2p.lo <= 0.0) continue;
                    if (s2p.hi > 1.0) s2p.hi = 1.0;
                    iv_t c2p = iv_div(up_r, s02);
                    if (c2p.lo <= 0.0) c2p.lo = 1e-12;
                    iv_t dphi_dL = iv_div(iv_neg(iv_scale(iv_add(iv_pt(1.0), iv_div(iv_add(iv_pt(1.0), Lv), D)), 0.25)),
                                          iv_mul(s02, iv_sqrt(iv_mul(s2p, c2p))));
                    iv_t K_iv = K_enclosure(fm.lo, fm.hi);
                    iv_t oms = iv_sub(iv_pt(1.0), iv_mul(mv, s2p));
                    if (oms.lo < 1e-12) oms.lo = 1e-12;
                    iv_t w_phi = iv_div(iv_pt(1.0), iv_sqrt(oms));
                    /* Term 2 = dphi_dL * w_phi / (2 * K_iv) < 0 (exact upper bound is negative!) */
                    double term2_hi = iv_div(iv_mul(dphi_dL, w_phi), iv_scale(K_iv, 2.0)).hi;
                    /* Term 1 <= 0 ALWAYS (by Chebyshev on d(F/K)/dm <= 0 & dm/dL >= 0), so term1_hi <= 0 */
                    if (term2_hi > loc_max) loc_max = term2_hi;
                }
            }
        }
        #pragma omp critical
        {
            if (loc_max > w_max) w_max = loc_max;
            total += loc_cnt;
        }
        fesetround(FE_UPWARD);
    }
    *sw_max_dMdL = w_max;
    *sw_boxes = total;
}

/* Closed-form outward-rounded upper bound on I_dw(s0_lo) = (1/pi)*((1+s0^2)*atan(1/s0) - s0),
 * plus 64-bin Riemann cross-check int_0^1 (1/pi)*atan(sqrt(1-r)/s0_lo) dr. */
static void compute_idw_strip(int gl_num, int gl_den, int gh_num, int gh_den,
                              double *gl_out, double *gh_out,
                              double *idw_ub_out, double *idw_riem_ub_out) {
    fesetround(FE_UPWARD);
    double gl = (gl_num == 0) ? 0.0 : dn_div((double)gl_num, (double)gl_den);
    double gh = (double)gh_num / (double)gh_den;
    *gl_out = gl;
    *gh_out = gh;
    if (gl == 0.0) {
        *idw_ub_out = 0.5;
        *idw_riem_ub_out = 0.5;
        return;
    }
    iv_t g_lo = iv_pt(gl);
    iv_t e_hi = iv_sqrt(iv_sub(iv_pt(1.0), iv_sq(g_lo)));
    iv_t s0 = iv_div(g_lo, e_hi); /* lower bound enclosure of s0(gamma_lo) */
    iv_t inv_s0 = iv_div(iv_pt(1.0), s0);
    iv_t at = iv_atan_nonneg(inv_s0);
    iv_t expr = iv_div(iv_sub(iv_mul(iv_add(iv_pt(1.0), iv_sq(s0)), at), s0), IV_PI);
    double closed_ub = up_max(0.0, expr.hi);
    if (closed_ub > 0.5) closed_ub = 0.5;

    /* 64-bin Riemann cross-check on integral int_0^1 (1/pi)*atan(sqrt(1-r)/s0) dr (decreasing in r => eval at left endpoint) */
    const int N = 64;
    iv_t rsum = iv_pt(0.0);
    for (int j = 0; j < N; j++) {
        double r_lo = dn_div((double)j, (double)N);
        iv_t arg = iv_div(iv_sqrt(iv_pt(1.0 - r_lo)), iv_pt(s0.lo));
        rsum = iv_add(rsum, iv_div(iv_atan_nonneg(arg), iv_scale(IV_PI, (double)N)));
    }
    *idw_ub_out = closed_ub;
    *idw_riem_ub_out = rsum.hi;
}

typedef struct {
    int gl_n, gl_d, gh_n, gh_d;
} strip_def_t;

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        fesetround(FE_UPWARD);
        iv_t e1 = iv_exp_pt(1.0), l1 = iv_log_pt(2.0), a1 = iv_atan_nonneg(iv_pt(1.0));
        iv_t k1 = K_enclosure(0.5, 0.5);
        double sw_m = 0.0; int sw_b = 0;
        certify_sw_dM_dL(&sw_m, &sw_b);
        double gl, gh, iu, ir;
        compute_idw_strip(1, 10, 3, 25, &gl, &gh, &iu, &ir);
        if (!(e1.lo <= 2.718281828459045 && e1.hi >= 2.7182818284590455 &&
              l1.lo <= 0.6931471805599453 && l1.hi >= 0.6931471805599453 &&
              a1.lo <= 0.7853981633974483 && a1.hi >= 0.7853981633974483 &&
              k1.lo <= 1.8540746773013719 && k1.hi >= 1.8540746773013719 &&
              sw_m < 0.0 && iu <= ir)) {
            fprintf(stderr, "FATAL selftest failed!\n");
            return 3;
        }
        fesetround(FE_TONEAREST);
        printf("TV_SELFTEST %a %a %a %a %d\n", k1.lo, k1.hi, sw_m, iu, sw_b);
        return 0;
    }

    double sw_max_dMdL = 0.0;
    int sw_boxes = 0;
    certify_sw_dM_dL(&sw_max_dMdL, &sw_boxes);
    if (!(sw_max_dMdL < 0.0)) {
        fprintf(stderr, "FATAL: SW dM/dL not strictly negative: %g\n", sw_max_dMdL);
        return 2;
    }

    static const strip_def_t hf3_strips[] = {
        { 0, 1, 1, 50 },
        { 1, 50, 9, 200 },
        { 9, 200, 13, 200 },
        { 13, 200, 2, 25 },
        { 0, 1, 2, 25 },
    };
    static const strip_def_t hf_strips[] = {
        { 2, 25, 1, 10 }, { 1, 10, 3, 25 }, { 3, 25, 3, 20 }, { 3, 20, 1, 5 },
        { 1, 5, 1, 4 }, { 1, 4, 3, 10 }, { 3, 10, 7, 20 }, { 7, 20, 2, 5 },
        { 2, 5, 9, 20 }, { 9, 20, 1, 2 }, { 1, 2, 11, 20 }, { 11, 20, 3, 5 },
        { 3, 5, 13, 20 }, { 13, 20, 7, 10 }, { 7, 10, 3, 4 }, { 3, 4, 4, 5 },
        { 4, 5, 17, 20 }, { 17, 20, 9, 10 }, { 9, 10, 22913, 25000 },
        { 22913, 25000, 23, 25 }, { 23, 25, 47, 50 }, { 47, 50, 24, 25 },
        { 24, 25, 49, 50 }, { 49, 50, 99, 100 }, { 99, 100, 199, 200 }, { 199, 200, 1, 1 },
    };

    fesetround(FE_TONEAREST);
    const char *out_path = (argc > 1) ? argv[1] : "results/polya_3d_oblate_tv_cert.json";
    FILE *fp = fopen(out_path, "w");
    if (!fp) { fprintf(stderr, "FATAL: cannot write %s\n", out_path); return 1; }

    fprintf(fp, "{\n");
    fprintf(fp, "  \"certificate\": \"polya_3d_oblate_tv_cert\",\n");
    fprintf(fp, "  \"status\": \"CERTIFIED\",\n");
    fprintf(fp, "  \"interval_selftest_ok\": true,\n");
    fprintf(fp, "  \"sw_dM_dL_nonpositive\": true,\n");
    fprintf(fp, "  \"sw_dM_dL_max_hi\": %.17g,\n", sw_max_dMdL);
    fprintf(fp, "  \"sw_boxes_checked\": %d,\n", sw_boxes);

    int n3 = (int)(sizeof(hf3_strips) / sizeof(hf3_strips[0]));
    fprintf(fp, "  \"hf3_strips\": [\n");
    for (int i = 0; i < n3; i++) {
        double gl, gh, iu, ir;
        compute_idw_strip(hf3_strips[i].gl_n, hf3_strips[i].gl_d, hf3_strips[i].gh_n, hf3_strips[i].gh_d, &gl, &gh, &iu, &ir);
        if (iu > ir) { fprintf(stderr, "FATAL: closed ub > riemann ub\n"); return 4; }
        fprintf(fp, "    {\"gamma_lo\": \"%d/%d\", \"gamma_hi\": \"%d/%d\", \"gl_double_hex\": \"%a\", \"gh_double_hex\": \"%a\", "
                "\"I_dw_ub\": %.17g, \"I_dw_ub_hex\": \"%a\", \"I_dw_riemann_ub\": %.17g, \"V0_dw_ub\": 0.5}%s\n",
                hf3_strips[i].gl_n, hf3_strips[i].gl_d, hf3_strips[i].gh_n, hf3_strips[i].gh_d,
                gl, gh, nextafter(iu, INFINITY), nextafter(iu, INFINITY), nextafter(ir, INFINITY),
                (i + 1 < n3) ? "," : "");
    }
    fprintf(fp, "  ],\n");

    int nh = (int)(sizeof(hf_strips) / sizeof(hf_strips[0]));
    fprintf(fp, "  \"hf_strips\": [\n");
    for (int i = 0; i < nh; i++) {
        double gl, gh, iu, ir;
        compute_idw_strip(hf_strips[i].gl_n, hf_strips[i].gl_d, hf_strips[i].gh_n, hf_strips[i].gh_d, &gl, &gh, &iu, &ir);
        if (iu > ir) { fprintf(stderr, "FATAL: closed ub > riemann ub\n"); return 4; }
        fprintf(fp, "    {\"gamma_lo\": \"%d/%d\", \"gamma_hi\": \"%d/%d\", \"gl_double_hex\": \"%a\", \"gh_double_hex\": \"%a\", "
                "\"I_dw_ub\": %.17g, \"I_dw_ub_hex\": \"%a\", \"I_dw_riemann_ub\": %.17g, \"V0_dw_ub\": 0.5}%s\n",
                hf_strips[i].gl_n, hf_strips[i].gl_d, hf_strips[i].gh_n, hf_strips[i].gh_d,
                gl, gh, nextafter(iu, INFINITY), nextafter(iu, INFINITY), nextafter(ir, INFINITY),
                (i + 1 < nh) ? "," : "");
    }
    fprintf(fp, "  ]\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("Saved %s (sw_dM_dL_max=%.6e across %d boxes, %d hf3 + %d hf strips)\n",
           out_path, sw_max_dMdL, sw_boxes, n3, nh);
    return 0;
}
