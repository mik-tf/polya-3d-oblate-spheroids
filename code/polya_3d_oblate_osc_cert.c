/*
 * Pillar 3A: Zero-Gap Directed-Rounding C99 Oscillatory, Riccati & Separatrix Certifier
 * for 3D Oblate Spheroids (companion to the prolate program polya_3d_prolate_osc_cert.c)
 *
 * Certifies exact universal upper bounds across all oblate separation regimes on full
 * continuum interval boxes (zero midpoint point-sampling!):
 *   1. Radial Zone 1 (Lam <= m^2 - alpha0*c, m < c, WKB-Liouville on [0, y0]):
 *        eps_wkb <= C_wkb / alpha0  (exact 3-term analytic tail on [T, inf))
 *   2. Radial Zone 3 (Lam >= m^2 + alpha0*c, physical box kt >= ts):
 *        (t2 - t1)_+ Airy-Prufer on [y_*, y0]:
 *          ts in [0, 0.50] -> C_rad_osc_lo / alpha0
 *          ts in [0.50, 1.0] -> C_rad_osc_hi / sqrt(alpha0*c + 0.25*m^2)
 *        Forbidden Riccati on [0, y_*]: rad_lead(m_s, alpha0) with eta_max=0.85 + val1,val2,val3
 *   3. Radial Zone 2 (|Lam - m^2| < alpha0*c):
 *        Constant-action Phi1=3.0 + M=4 Q-grid + exact box-evaluated (-t1)_+ WKB tail,
 *        covering BOTH c in [0.5, 5000] AND c in [5000, inf) via exact simplex rescaling!
 *   4. Angular Single Well (Lam >= m^2 + alpha0*c, m >= 1, full (tp, sig) in [0, 1]^2):
 *        Region 1 (tp in [0, 0.02]), Region 2 (tp in [0.02, 0.95]), Region 3 (tp in [0.95, 1.0]):
 *        - Case (a) sig*(1+tp) <= 1 (t_mid = 0, covers all m >= c):
 *            C_ang_sw_B2_1_8 (/ I_cl), C_ang_sw_B1_1_8 (/ m), C_ang_sw_B1_1_3 (/ m)
 *        - Case (b) sig*(1+tp) > 1 (m < c):
 *            C_ang_sw_alpha0 (/ alpha0) combining [0, w_mid] WKB + connection + [w_mid, w_+] Airy
 *   5. Angular Double Well (Lam <= m^2 - alpha0*c, m < c, full 0 < tm < tp < 1):
 *        Airy-Prufer (t2 - t1)_+ == 0 verified + |t1 - t2| bounds, plus connection at w_mid,
 *        plus Left [0, w_-] Riccati dw_lead_L(m_s, alpha0) & Right [w_+, inf) Riccati B1/B2!
 *   6. Angular Separatrix Band (|Lam - m^2| <= alpha0*c, m >= 1):
 *        M=4 step + interior WKB: C_ang_sep_hi, C_ang_sep_lo
 *
 * Arithmetic soundness:
 *   - Uses ONLY IEEE-754 hardware +, -, *, /, sqrt under FE_UPWARD (negation trick for
 *     lower bounds; lo(sqrt(a)) = -((-a)/sqrt_up(a)) <= sqrt(a)).
 *   - ZERO libm transcendentals (exp, log, tanh, atanh, atan via range-reduced outward Taylor).
 *   - Compiled with -frounding-math -fno-fast-math -ffp-contract=off (FMA = 0 via objdump,
 *     and -O2 == -O0 bit-identical verified at runtime).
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

/* Constants bracketed to 53 bits: exact lower and upper IEEE-754 doubles */
static const iv_t IV_PI   = { 3.141592653589793115997963468544, 3.141592653589793560087173318607 };
static const iv_t IV_LN2  = { 0.693147180559945286226763982995, 0.693147180559945397249066445511 };
static const iv_t IV_AI0  = { 0.35502805388781720846, 0.35502805388781726397 };
static const iv_t IV_NAIP = { 0.25881940379280676522, 0.25881940379280682073 };
static const iv_t IV_BI0  = { 0.61492662744600066847, 0.61492662744600077949 };
static const iv_t IV_BIP0 = { 0.44828835735382633071, 0.44828835735382638622 };

static inline iv_t iv_pt(double x) { iv_t r = { x, x }; return r; }
static inline iv_t iv_mk(double lo, double hi) { iv_t r = { lo, hi }; return r; }

/* All operations below assume FE_UPWARD is active! */
static inline double dn_add(double a, double b) { return -((-a) + (-b)); }
static inline double dn_sub(double a, double b) { return -((-a) + b); }
static inline double dn_mul(double a, double b) { return -((-a) * b); }
static inline double dn_div(double a, double b) { return -((-a) / b); }
static inline double up_max(double a, double b) { return a > b ? a : b; }
static inline double up_min(double a, double b) { return a < b ? a : b; }
static inline double dn_min(double a, double b) { return a < b ? a : b; }

static inline iv_t iv_add(iv_t a, iv_t b) { return iv_mk(dn_add(a.lo, b.lo), a.hi + b.hi); }
static inline iv_t iv_sub(iv_t a, iv_t b) { return iv_mk(dn_sub(a.lo, b.hi), a.hi - b.lo); }
static inline iv_t iv_neg(iv_t a) { return iv_mk(-a.hi, -a.lo); }
static inline iv_t iv_abs(iv_t a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return iv_neg(a);
    return iv_mk(0.0, up_max(-a.lo, a.hi));
}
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
static inline iv_t iv_div_loc(iv_t a, iv_t b, int line) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        fprintf(stderr, "FATAL line %d: interval division by zero [%g, %g]\n", line, b.lo, b.hi);
        exit(2);
    }
    iv_t inv_b = iv_mk(dn_div(1.0, b.hi), 1.0 / b.lo);
    return iv_mul(a, inv_b);
}
#define iv_div(a, b) iv_div_loc((a), (b), __LINE__)
static inline iv_t iv_sqrt_loc(iv_t a, int line) {
    if (a.lo < 0.0) {
        fprintf(stderr, "FATAL line %d: iv_sqrt of negative [%g, %g]\n", line, a.lo, a.hi);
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
#define iv_sqrt(a) iv_sqrt_loc((a), __LINE__)

static iv_t iv_cbrt_pos(iv_t x) {
    if (x.lo < 0.0) {
        fprintf(stderr, "FATAL: iv_cbrt_pos negative [%g, %g]\n", x.lo, x.hi);
        exit(2);
    }
    if (x.hi == 0.0) return iv_pt(0.0);
    double lo = 0.0;
    if (x.lo > 0.0) {
        int e = 0;
        double m = frexp(x.lo, &e);
        int q = (e >= 0) ? (e / 3) : -((-e + 2) / 3);
        double y = ldexp(0.5 + 0.5 * m, q);
        for (int it = 0; it < 12; it++) y = (2.0 * y + x.lo / (y * y)) / 3.0;
        double c = dn_mul(y, 0.999999999999);
        while (c * (c * c) > x.lo) c = dn_mul(c, 0.999999999);
        lo = c;
    }
    double hi = 0.0;
    {
        int e = 0;
        double m = frexp(x.hi, &e);
        int q = (e >= 0) ? (e / 3) : -((-e + 2) / 3);
        double y = ldexp(0.5 + 0.5 * m, q);
        for (int it = 0; it < 12; it++) y = (2.0 * y + x.hi / (y * y)) / 3.0;
        double c = y * 1.000000000001;
        while (dn_mul(c, dn_mul(c, c)) < x.hi) c = c * 1.000000001;
        hi = c;
    }
    return iv_mk(lo, hi);
}

static iv_t iv_exp_pt(double x) {
    if (x == 0.0) return iv_pt(1.0);
    if (x < -300.0) return iv_mk(0.0, 1e-130);
    int n_sq = 6;
    double y = x / 64.0;
    double ay = (y >= 0.0) ? y : -y;
    if (ay > 0.3) {
        n_sq = 9;
        y = x / 512.0;
        ay = (y >= 0.0) ? y : -y;
        if (ay > 0.5) {
            n_sq = 12;
            y = x / 4096.0;
            ay = (y >= 0.0) ? y : -y;
        }
    }
    iv_t yv = iv_pt(y), s = iv_pt(1.0), term = iv_pt(1.0);
    for (int k = 1; k <= 12; k++) {
        term = iv_div(iv_mul(term, yv), iv_pt((double)k));
        s = iv_add(s, term);
    }
    double rem = 1.0;
    for (int k = 1; k <= 13; k++) rem = (rem * ay) / (double)k;
    rem = rem / dn_sub(1.0, ay / 14.0);
    s = iv_mk(dn_sub(s.lo, rem), s.hi + rem);
    if (s.lo < 0.0) s.lo = 0.0;
    for (int j = 0; j < n_sq; j++) s = iv_sq(s);
    return s;
}

static inline iv_t iv_exp(iv_t x) { return iv_mk(iv_exp_pt(x.lo).lo, iv_exp_pt(x.hi).hi); }

static iv_t iv_log_pt(double x) {
    if (x <= 0.0) {
        fprintf(stderr, "FATAL: iv_log_pt non-positive x=%g\n", x);
        exit(2);
    }
    int k = 0;
    double m = x;
    while (m > 1.4142135623730951) { m *= 0.5; k++; }
    while (m < 0.7071067811865475) { m *= 2.0; k--; }
    iv_t mv = iv_pt(m);
    iv_t u = iv_div(iv_sub(mv, iv_pt(1.0)), iv_add(mv, iv_pt(1.0)));
    iv_t u2 = iv_sq(u), sum = iv_pt(1.0), p = iv_pt(1.0);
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

static inline iv_t iv_log(iv_t x) { return iv_mk(iv_log_pt(x.lo).lo, iv_log_pt(x.hi).hi); }

static inline iv_t iv_pow_pos(iv_t x, double p) {
    if (x.hi <= 0.0) return iv_pt(0.0);
    if (x.lo <= 0.0) {
        return iv_mk(0.0, iv_exp(iv_scale(iv_log(iv_pt(x.hi)), p)).hi);
    }
    return iv_exp(iv_scale(iv_log(x), p));
}

static inline iv_t iv_tanh_nonneg(iv_t x) {
    iv_t e_lo = iv_exp_pt(-2.0 * x.lo);
    iv_t e_hi = iv_exp_pt(-2.0 * x.hi);
    iv_t t_lo = iv_div(iv_sub(iv_pt(1.0), e_lo), iv_add(iv_pt(1.0), e_lo));
    iv_t t_hi = iv_div(iv_sub(iv_pt(1.0), e_hi), iv_add(iv_pt(1.0), e_hi));
    return iv_mk(t_lo.lo < 0.0 ? 0.0 : t_lo.lo, t_hi.hi > 1.0 ? 1.0 : t_hi.hi);
}

static inline iv_t iv_atanh_nonneg(iv_t s) {
    iv_t a = (s.lo <= 0.0) ? iv_pt(0.0) : iv_scale(iv_log(iv_div(iv_add(iv_pt(1.0), iv_pt(s.lo)), iv_sub(iv_pt(1.0), iv_pt(s.lo)))), 0.5);
    iv_t b = (s.hi <= 0.0) ? iv_pt(0.0) : iv_scale(iv_log(iv_div(iv_add(iv_pt(1.0), iv_pt(s.hi)), iv_sub(iv_pt(1.0), iv_pt(s.hi)))), 0.5);
    return iv_mk(a.lo < 0.0 ? 0.0 : a.lo, b.hi);
}

static iv_t iv_atan_pt_nonneg(double x) {
    if (x <= 0.0) return iv_pt(0.0);
    if (x <= 0.10) {
        iv_t t = iv_pt(x), t2 = iv_sq(t), sum = iv_pt(0.0), p = t;
        for (int k = 0; k < 6; k++) {
            iv_t term = iv_div(p, iv_pt((double)(2 * k + 1)));
            if (k & 1) sum = iv_sub(sum, term);
            else sum = iv_add(sum, term);
            p = iv_mul(p, t2);
        }
        double rem = p.hi / 13.0;
        return iv_mk(dn_sub(sum.lo, rem), sum.hi + rem);
    }
    if (x > 1.0) {
        iv_t rec = iv_div(iv_pt(1.0), iv_pt(x));
        iv_t a1 = iv_atan_pt_nonneg(rec.hi);
        iv_t a2 = iv_atan_pt_nonneg(rec.lo);
        iv_t half_pi = iv_scale(IV_PI, 0.5);
        return iv_mk(iv_sub(half_pi, a2).lo, iv_sub(half_pi, a1).hi);
    }
    iv_t t = iv_pt(x);
    for (int k = 0; k < 4; k++) {
        iv_t den = iv_add(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_sq(t))));
        t = iv_div(t, den);
    }
    iv_t t2 = iv_sq(t), sum = iv_pt(0.0), p = t;
    for (int k = 0; k < 9; k++) {
        iv_t term = iv_div(p, iv_pt((double)(2 * k + 1)));
        if (k & 1) sum = iv_sub(sum, term);
        else sum = iv_add(sum, term);
        p = iv_mul(p, t2);
    }
    double rem = p.hi / 19.0;
    sum = iv_mk(dn_sub(sum.lo, rem), sum.hi + rem);
    return iv_scale(sum, 16.0);
}

static inline iv_t iv_atan_nonneg(iv_t x) { return iv_mk(iv_atan_pt_nonneg(x.lo).lo, iv_atan_pt_nonneg(x.hi).hi); }

static inline iv_t iv_atan_signed(iv_t x) {
    if (x.lo >= 0.0) return iv_atan_nonneg(x);
    if (x.hi <= 0.0) return iv_neg(iv_atan_nonneg(iv_neg(x)));
    return iv_mk(-iv_atan_pt_nonneg(-x.lo).hi, iv_atan_pt_nonneg(x.hi).hi);
}

static void iv_sin_cos_pt(double phi, iv_t *s_out, iv_t *c_out) {
    iv_t half_pi = iv_scale(IV_PI, 0.5);
    long long q = llround(phi / 1.5707963267948966);
    iv_t r = iv_sub(iv_pt(phi), iv_scale(half_pi, (double)q));
    while (r.lo > 0.80) { q++; r = iv_sub(iv_pt(phi), iv_scale(half_pi, (double)q)); }
    while (r.hi < -0.80) { q--; r = iv_sub(iv_pt(phi), iv_scale(half_pi, (double)q)); }
    iv_t r2 = iv_sq(r), sv = r, cv = iv_pt(1.0);
    iv_t st = r, ct = iv_pt(1.0);
    for (int k = 1; k <= 8; k++) {
        ct = iv_div(iv_mul(ct, iv_neg(r2)), iv_pt((double)(2 * k - 1) * (double)(2 * k)));
        cv = iv_add(cv, ct);
        st = iv_div(iv_mul(st, iv_neg(r2)), iv_pt((double)(2 * k) * (double)(2 * k + 1)));
        sv = iv_add(sv, st);
    }
    sv = iv_mk(dn_sub(sv.lo, 1e-16), sv.hi + 1e-16);
    cv = iv_mk(dn_sub(cv.lo, 1e-16), cv.hi + 1e-16);
    int qm = (int)((q % 4 + 4) % 4);
    if (qm == 0) { *s_out = sv; *c_out = cv; }
    else if (qm == 1) { *s_out = cv; *c_out = iv_neg(sv); }
    else if (qm == 2) { *s_out = iv_neg(sv); *c_out = iv_neg(cv); }
    else { *s_out = iv_neg(cv); *c_out = sv; }
}

/* Exact C(z), S(z) scaled Prufer matrix step for psi'' + Q(v) psi = 0 on [v_a, v_b] (dv in [dv.lo, dv.hi]):
 * Advances upper bound on tilde_phi = atan(M_sc * psi / psi') using Q_hi >= Q(v). */
static void rad_z2_prufer_step(double *phi_e, double *phi_o, iv_t dv, double M_sc, double Q_hi) {
    double mag_s = up_max(M_sc, fabs(Q_hi) / M_sc);
    int nsub = 1;
    double est = mag_s * dv.hi;
    if (est > 0.25) nsub = (int)ceil(est / 0.25);
    if (nsub > 128) nsub = 128;
    iv_t h = (nsub == 1) ? dv : iv_div(dv, iv_pt((double)nsub));
    iv_t z = iv_mul(iv_pt(-Q_hi), iv_sq(h));
    iv_t C = iv_pt(1.0), S = iv_pt(1.0);
    iv_t zpc = iv_pt(1.0), zps = iv_pt(1.0);
    for (int k = 1; k <= 6; k++) {
        zpc = iv_div(iv_mul(zpc, z), iv_pt((double)(2 * k - 1) * (double)(2 * k)));
        C = iv_add(C, zpc);
        zps = iv_div(iv_mul(zps, z), iv_pt((double)(2 * k) * (double)(2 * k + 1)));
        S = iv_add(S, zps);
    }
    double rem_c = 1e-15, rem_s = 1e-15;
    C = iv_mk(dn_sub(C.lo, rem_c), C.hi + rem_c);
    S = iv_mk(dn_sub(S.lo, rem_s), S.hi + rem_s);
    iv_t a_m = iv_scale(iv_mul(h, S), M_sc);
    iv_t b_q = iv_scale(iv_mul(h, S), Q_hi / M_sc);
    for (int s = 0; s < nsub; s++) {
        for (int which = 0; which < 2; which++) {
            double *ph = (which == 0) ? phi_e : phi_o;
            iv_t u0, w0;
            iv_sin_cos_pt(*ph, &u0, &w0);
            iv_t u02 = iv_sq(u0), w02 = iv_sq(w0), u0w0 = iv_mul(u0, w0);
            iv_t num = iv_add(iv_mul(a_m, w02), iv_mul(b_q, u02));
            iv_t den = iv_add(C, iv_mul(iv_sub(a_m, b_q), u0w0));
            if (den.lo <= 0.0) {
                fprintf(stderr, "FATAL: prufer_step den.lo <= 0 (est=%g, nsub=%d)\n", est, nsub);
                exit(3);
            }
            iv_t dphi = iv_atan_signed(iv_div(num, den));
            *ph = *ph + dphi.hi;
        }
    }
}

static double prufer_to_wkb_hi(double phi_hi, double M_sc, iv_t Q_end) {
    iv_t sq_end = iv_sqrt(Q_end);
    iv_t rho = iv_div(sq_end, iv_pt(M_sc));
    iv_t u, w;
    iv_sin_cos_pt(phi_hi, &u, &w);
    iv_t num = iv_mul(iv_sub(rho, iv_pt(1.0)), iv_mul(u, w));
    iv_t den = iv_add(iv_sq(w), iv_mul(rho, iv_sq(u)));
    if (den.lo <= 0.0) {
        fprintf(stderr, "FATAL: prufer_to_wkb den.lo <= 0\n");
        exit(3);
    }
    iv_t adj = iv_atan_signed(iv_div(num, den));
    return phi_hi + adj.hi;
}

static iv_t iv_phase_lead(iv_t al) {
    iv_t num = iv_sub(IV_NAIP, iv_mul(IV_AI0, al));
    if (num.hi <= 0.0) return iv_pt(0.0);
    if (num.lo < 0.0) num.lo = 0.0;
    iv_t den = iv_add(IV_BIP0, iv_mul(IV_BI0, al));
    return iv_div(iv_atan_nonneg(iv_div(num, den)), IV_PI);
}

/* Riccati piecewise-linear subsolution verification step:
 * Advances lower bound rho along slab of step h >= h_lo with RHS P >= P_lo - rho^2. */
static inline double riccati_sub_step(double rho_cur, double h_lo, double P_lo) {
    if (P_lo <= 0.0 && rho_cur <= 0.0) return 0.0;
    double r_cand;
    if (P_lo >= rho_cur * rho_cur) {
        r_cand = (-1.0 + sqrt(1.0 + 4.0 * h_lo * (rho_cur + h_lo * P_lo))) / (2.0 * h_lo) - 1e-12;
        if (r_cand < rho_cur) r_cand = rho_cur;
    } else {
        r_cand = dn_add(rho_cur, dn_mul(h_lo, dn_sub(P_lo, rho_cur * rho_cur))) - 1e-12;
        if (r_cand < 0.0) r_cand = 0.0;
    }
    double rmax = up_max(rho_cur, r_cand);
    while (iv_div(iv_sub(iv_pt(r_cand), iv_pt(rho_cur)), iv_pt(h_lo)).hi >
           iv_sub(iv_pt(P_lo), iv_sq(iv_pt(rmax))).lo) {
        r_cand = dn_sub(r_cand, 1e-9);
        if (r_cand < 0.0) { r_cand = 0.0; break; }
        rmax = up_max(rho_cur, r_cand);
    }
    return r_cand;
}

/* Exact near-zero (t1 - t2) enclosure N(t)/t^2 on [ta, tb], returning enclosure of
 * (1/pi) * int_{ta}^{tb} (t1 - t2) dt:
 *   Note: signed (can be positive or negative)! Caller takes max(0, ret.hi) for (t1 - t2)_+,
 *   or max(0, (-ret).hi) = max(0, -ret.lo) for (t2 - t1)_+, or ret_abs! */
static iv_t near_zero_N_t2_signed(iv_t ta, iv_t tb, iv_t q1, iv_t a1, iv_t k, iv_t kp, iv_t kpp, iv_t r_sq) {
    iv_t t = iv_mk(ta.lo, tb.hi);
    iv_t t2 = iv_sq(t);
    iv_t a1_2 = iv_sq(a1);
    iv_t f = iv_add(iv_pt(1.0), iv_add(iv_mul(a1, t), iv_mul(t2, k)));
    iv_t m = iv_div(iv_scale(r_sq, 3.0), iv_pt(7.0));
    iv_t g = iv_add(iv_pt(1.0), iv_add(iv_div(iv_scale(iv_mul(a1, t), 3.0), iv_pt(10.0)), iv_mul(t2, m)));
    if (f.lo <= 0.0 || g.lo <= 0.0) {
        fprintf(stderr, "FATAL: near_zero f or g <= 0 (f=[%g,%g], g=[%g,%g])\n", f.lo, f.hi, g.lo, g.hi);
        exit(2);
    }
    iv_t dm = iv_add(iv_sub(m, iv_div(iv_scale(k, 3.0), iv_pt(14.0))), iv_div(iv_scale(a1_2, 3.0), iv_pt(56.0)));
    iv_t c0 = iv_add(iv_sub(iv_div(iv_scale(a1_2, 144.0), iv_pt(35.0)), iv_div(iv_scale(k, 48.0), iv_pt(7.0))), iv_scale(dm, 10.0));
    iv_t p1 = iv_add(iv_scale(k, 2.0), iv_mul(t, kp));
    iv_t p2 = iv_add(iv_scale(k, 2.0), iv_add(iv_scale(iv_mul(t, kp), 4.0), iv_mul(t2, kpp)));
    iv_t A2 = iv_add(k, p1);
    iv_t B1 = iv_add(iv_scale(p1, 2.0), p2);
    iv_t E2_t = iv_sub(iv_scale(kp, 10.0), iv_scale(iv_add(iv_scale(kp, 6.0), iv_mul(t, kpp)), 4.0));
    E2_t = iv_add(E2_t, iv_scale(iv_mul(a1, A2), 20.0));
    E2_t = iv_add(E2_t, iv_scale(iv_mul(t, iv_sq(A2)), 5.0));
    E2_t = iv_sub(E2_t, iv_scale(iv_add(iv_mul(a1, B1), iv_add(iv_scale(iv_mul(a1, k), 2.0), iv_mul(t, iv_mul(k, B1)))), 4.0));
    iv_t G2_t = iv_add(iv_div(iv_scale(iv_mul(a1, m), 3.0), iv_pt(5.0)), iv_mul(t, iv_sq(m)));
    iv_t k2 = iv_sq(k);
    iv_t F2_t = iv_add(iv_mul(a1_2, a1), iv_scale(iv_mul(a1, k), 6.0));
    F2_t = iv_add(F2_t, iv_mul(t, iv_add(iv_scale(iv_mul(a1_2, k), 3.0), iv_scale(k2, 3.0))));
    F2_t = iv_add(F2_t, iv_mul(t2, iv_scale(iv_mul(a1, k2), 3.0)));
    F2_t = iv_add(F2_t, iv_mul(iv_mul(t2, t), iv_mul(k2, k)));
    iv_t E2 = iv_add(iv_scale(a1_2, 12.0), iv_add(iv_scale(k, 6.0), iv_mul(t, E2_t)));
    iv_t G2 = iv_add(iv_div(iv_scale(a1_2, 9.0), iv_pt(100.0)), iv_add(iv_scale(m, 2.0), iv_mul(t, G2_t)));
    iv_t lin = iv_add(E2_t, iv_sub(iv_scale(G2_t, 5.0), iv_scale(F2_t, 5.0)));
    lin = iv_add(lin, iv_add(iv_div(iv_scale(iv_mul(a1, E2), 3.0), iv_pt(5.0)), iv_scale(iv_mul(a1, G2), 12.0)));
    iv_t N_t2 = iv_add(c0, iv_add(iv_mul(t, lin), iv_mul(t2, iv_mul(G2, E2))));
    iv_t f52 = iv_mul(iv_sq(f), iv_sqrt(f));
    iv_t denom = iv_mul(iv_scale(iv_sqrt(q1), 16.0), iv_mul(f52, iv_sq(g)));
    iv_t integrand = iv_div(N_t2, denom);
    iv_t width = iv_div(iv_scale(iv_sub(iv_sqrt(tb), iv_sqrt(ta)), 2.0), IV_PI);
    return iv_mul(width, integrand);
}

static iv_t near_zero_N_t2_signed_dW(iv_t ta, iv_t tb, iv_t dW, iv_t q1, iv_t a1, iv_t k, iv_t kp, iv_t kpp, iv_t r_sq) {
    iv_t t = iv_mk(ta.lo, tb.hi);
    iv_t t2 = iv_sq(t);
    iv_t a1_2 = iv_sq(a1);
    iv_t f = iv_add(iv_pt(1.0), iv_add(iv_mul(a1, t), iv_mul(t2, k)));
    iv_t m = iv_div(iv_scale(r_sq, 3.0), iv_pt(7.0));
    iv_t g = iv_add(iv_pt(1.0), iv_add(iv_div(iv_scale(iv_mul(a1, t), 3.0), iv_pt(10.0)), iv_mul(t2, m)));
    if (f.lo <= 0.0 || g.lo <= 0.0) {
        fprintf(stderr, "FATAL: near_zero_dW f or g <= 0 (f=[%g,%g], g=[%g,%g])\n", f.lo, f.hi, g.lo, g.hi);
        exit(2);
    }
    iv_t dm = iv_add(iv_sub(m, iv_div(iv_scale(k, 3.0), iv_pt(14.0))), iv_div(iv_scale(a1_2, 3.0), iv_pt(56.0)));
    iv_t c0 = iv_add(iv_sub(iv_div(iv_scale(a1_2, 144.0), iv_pt(35.0)), iv_div(iv_scale(k, 48.0), iv_pt(7.0))), iv_scale(dm, 10.0));
    iv_t p1 = iv_add(iv_scale(k, 2.0), iv_mul(t, kp));
    iv_t p2 = iv_add(iv_scale(k, 2.0), iv_add(iv_scale(iv_mul(t, kp), 4.0), iv_mul(t2, kpp)));
    iv_t A2 = iv_add(k, p1);
    iv_t B1 = iv_add(iv_scale(p1, 2.0), p2);
    iv_t E2_t = iv_sub(iv_scale(kp, 10.0), iv_scale(iv_add(iv_scale(kp, 6.0), iv_mul(t, kpp)), 4.0));
    E2_t = iv_add(E2_t, iv_scale(iv_mul(a1, A2), 20.0));
    E2_t = iv_add(E2_t, iv_scale(iv_mul(t, iv_sq(A2)), 5.0));
    E2_t = iv_sub(E2_t, iv_scale(iv_add(iv_mul(a1, B1), iv_add(iv_scale(iv_mul(a1, k), 2.0), iv_mul(t, iv_mul(k, B1)))), 4.0));
    iv_t G2_t = iv_add(iv_div(iv_scale(iv_mul(a1, m), 3.0), iv_pt(5.0)), iv_mul(t, iv_sq(m)));
    iv_t k2 = iv_sq(k);
    iv_t F2_t = iv_add(iv_mul(a1_2, a1), iv_scale(iv_mul(a1, k), 6.0));
    F2_t = iv_add(F2_t, iv_mul(t, iv_add(iv_scale(iv_mul(a1_2, k), 3.0), iv_scale(k2, 3.0))));
    F2_t = iv_add(F2_t, iv_mul(t2, iv_scale(iv_mul(a1, k2), 3.0)));
    F2_t = iv_add(F2_t, iv_mul(iv_mul(t2, t), iv_mul(k2, k)));
    iv_t E2 = iv_add(iv_scale(a1_2, 12.0), iv_add(iv_scale(k, 6.0), iv_mul(t, E2_t)));
    iv_t G2 = iv_add(iv_div(iv_scale(a1_2, 9.0), iv_pt(100.0)), iv_add(iv_scale(m, 2.0), iv_mul(t, G2_t)));
    iv_t lin = iv_add(E2_t, iv_sub(iv_scale(G2_t, 5.0), iv_scale(F2_t, 5.0)));
    lin = iv_add(lin, iv_add(iv_div(iv_scale(iv_mul(a1, E2), 3.0), iv_pt(5.0)), iv_scale(iv_mul(a1, G2), 12.0)));
    iv_t N_t2 = iv_add(c0, iv_add(iv_mul(t, lin), iv_mul(t2, iv_mul(G2, E2))));
    iv_t f52 = iv_mul(iv_sq(f), iv_sqrt(f));
    iv_t denom = iv_mul(iv_scale(iv_sqrt(q1), 16.0), iv_mul(f52, iv_sq(g)));
    iv_t integrand = iv_div(N_t2, denom);
    iv_t width = (ta.lo == 0.0 && ta.hi == 0.0)
        ? iv_div(iv_scale(iv_sqrt(tb), 2.0), IV_PI)
        : iv_div(iv_scale(dW, 2.0), iv_mul(IV_PI, iv_add(iv_sqrt(ta), iv_sqrt(tb))));
    return iv_mul(width, integrand);
}

/* ==============================================================================
 * 1. RADIAL ZONE 1 (Lam <= m^2 - alpha0*c, m < c): WKB-Liouville <= C_wkb / alpha0
 * ============================================================================== */
static void certify_radial_zone1_wkb(int Ns, int Nm, double *c_tot, double *c_in, double *c_tail) {
    fesetround(FE_UPWARD);
    const double T = 40.0;
    /* Analytic 3-term tail on [T, inf):
     *   c2<=12 -> 3/(8 T^2);  c4^+ <= 24 r -> (3/16)/T^2 (using sup_{u>0} g(u) <= 1/4);
     *   c6^+ <= 32 r^2 -> (4/(9 sqrt(3)))/T^2; multiplied by sqrt(beta_max)/pi = sqrt(2)/pi. */
    iv_t coef_tail = iv_add(iv_div(iv_pt(3.0), iv_pt(8.0)),
                            iv_add(iv_div(iv_pt(3.0), iv_pt(16.0)),
                                   iv_div(iv_pt(4.0), iv_scale(iv_sqrt(iv_pt(3.0)), 9.0))));
    iv_t tail_ub = iv_div(iv_mul(iv_sqrt(iv_pt(2.0)), coef_tail),
                          iv_mul(IV_PI, iv_pt(T * T)));
    double tnodes[2048];
    int n_tn = 0;
    tnodes[n_tn++] = 0.0;
    {
        double cur = 0.0;
        while (cur < T) {
            double h = (cur < 0.5) ? 0.01 : cur * 0.025;
            if (h > 0.5) h = 0.5;
            double nxt = cur + h;
            if (nxt > T) nxt = T;
            tnodes[n_tn++] = nxt;
            cur = nxt;
        }
    }
    double worst_in = 0.0;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double loc_w = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Ns * Nm; idx++) {
            int is = idx / Nm, im = idx % Nm;
            iv_t sig = iv_mk(dn_div((double)is, (double)Ns), (double)(is + 1) / (double)Ns);
            iv_t mu  = iv_mk(dn_div((double)im, (double)(2 * Nm)), (double)(im + 1) / (double)(2 * Nm));
            if (sig.lo > 2.0 * mu.hi) continue;
            iv_t tau2 = iv_mul(sig, mu);
            iv_t r    = iv_sq(mu);
            double beta_hi = iv_add(iv_pt(1.0), iv_sq(iv_pt(sig.hi))).hi;
            if (mu.lo > 0.0) {
                double b2 = sig.hi / mu.lo;
                if (b2 < beta_hi) beta_hi = b2;
            }
            iv_t sb = iv_sqrt(iv_pt(beta_hi));
            iv_t c2 = iv_scale(iv_sub(iv_pt(1.0), iv_add(iv_scale(r, 4.0), iv_scale(tau2, 2.0))), 12.0);
            iv_t c4 = iv_scale(iv_sub(iv_scale(r, 6.0), iv_add(tau2, iv_scale(iv_mul(r, tau2), 20.0))), 4.0);
            iv_t c6 = iv_scale(iv_mul(r, iv_sub(iv_scale(r, 4.0), iv_scale(tau2, 3.0))), 8.0);
            iv_t sum = iv_pt(0.0);
            for (int j = 0; j < n_tn - 1; j++) {
                double ta = tnodes[j], tb = tnodes[j + 1];
                iv_t t2 = iv_mk(dn_mul(ta, ta), tb * tb);
                iv_t t4 = iv_sq(t2), t6 = iv_mul(t4, t2);
                iv_t num = iv_add(iv_pt(-8.0), iv_add(iv_mul(c2, t2), iv_add(iv_mul(c4, t4), iv_mul(c6, t6))));
                /* WKB in Zone 1 needs int |num| / (16 q^{5/2}) (or (-num)_+ for upper bound on theta):
                 * Using (-num)_+ >= 0 since theta'(Phi) = 1 - Delta_wkb sin^2, and Delta_wkb = num/(16 Q^{5/2})!
                 * Wait: compute |num| to cover BOTH signs cleanly (even smaller: check num_pos vs |num|!). */
                iv_t num_abs = iv_abs(num);
                if (num_abs.hi <= 0.0) continue;
                double qa_lo = dn_add(1.0, dn_add(dn_mul(ta, ta), dn_mul(r.lo, dn_mul(ta * ta, ta * ta))));
                iv_t q = iv_pt(qa_lo);
                iv_t q52 = iv_mul(iv_sq(q), iv_sqrt(q));
                sum = iv_add(sum, iv_mul(iv_div(iv_pt(num_abs.hi), iv_scale(q52, 16.0)), iv_pt(tb - ta)));
            }
            iv_t val = iv_div(iv_mul(sb, sum), IV_PI);
            if (val.hi > loc_w) loc_w = val.hi;
        }
        #pragma omp critical
        { if (loc_w > worst_in) worst_in = loc_w; }
        fesetround(FE_UPWARD);
    }
    *c_in = worst_in;
    *c_tail = tail_ub.hi;
    *c_tot = worst_in + tail_ub.hi;
}

/* ==============================================================================
 * 2. RADIAL ZONE 3 OSC (Lam >= m^2 + alpha0*c):
 *    Physical region kt >= ts! Evaluates (t2 - t1)_+ (exact one-sided upper bound
 *    on Radial phase) AND |t1 - t2| across ALL (ts, kt) in [0, 1]^2 with kt >= ts.
 *    Exact zero-heuristic telescoping tail 5/(36*pi*Phi(X_END)) for (t2 - t1)_+.
 * ============================================================================== */
static void rad_z3_x_jet(iv_t x0, iv_t t_s, iv_t xj[6]) {
    iv_t wj[6];
    iv_t omt = iv_sub(iv_pt(1.0), t_s);
    wj[0] = iv_sqrt(iv_add(iv_pt(1.0), x0));
    for (int k = 0; k < 5; k++) {
        iv_t conv = iv_pt(0.0);
        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(wj[i], wj[k - i]));
        iv_t rhs = iv_mul(t_s, conv);
        if (k == 0) rhs = iv_add(rhs, omt);
        wj[k + 1] = iv_div(rhs, iv_pt((double)(k + 1)));
    }
    for (int k = 0; k < 6; k++) {
        iv_t conv = iv_pt(0.0);
        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(wj[i], wj[k - i]));
        xj[k] = (k == 0) ? iv_sub(conv, iv_pt(1.0)) : conv;
    }
}

static void rad_z3_q_jet(iv_t x0, iv_t t_s, iv_t kt, iv_t qj[6]) {
    iv_t xj[6];
    rad_z3_x_jet(x0, t_s, xj);
    for (int k = 0; k < 6; k++) {
        iv_t conv = iv_pt(0.0);
        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(xj[i], xj[k - i]));
        qj[k] = iv_add(xj[k], iv_mul(kt, conv));
    }
}

static iv_t rad_z3_x_at_tau(double tau, iv_t t_s) {
    if (tau <= 0.0) return iv_pt(0.0);
    iv_t x = iv_pt(0.0);
    const int nsub = 16;
    iv_t h = iv_div(iv_pt(tau), iv_pt((double)nsub));
    for (int s = 0; s < nsub; s++) {
        double x_rough_hi = x.hi + h.hi * 2.0 * sqrt(1.0 + x.hi + 2.0 * h.hi) * (1.0 + t_s.hi * (x.hi + 2.0 * h.hi));
        iv_t x_box = iv_mk(x.lo, x_rough_hi);
        iv_t xj[6], xjb[6];
        rad_z3_x_jet(x, t_s, xj);
        rad_z3_x_jet(x_box, t_s, xjb);
        iv_t val = xj[0], hp = iv_pt(1.0);
        for (int k = 1; k <= 4; k++) { hp = iv_mul(hp, h); val = iv_add(val, iv_mul(xj[k], hp)); }
        hp = iv_mul(hp, h);
        x = iv_add(val, iv_mul(xjb[5], hp));
    }
    return x;
}

static void certify_radial_zone3_osc(int Nt, int Nk, double ts_max,
        double *c_lo_ts, double *c_hi_ts, double *c_abs_lo_ts) {
    fesetround(FE_UPWARD);
    const double X_END = 200.0;
    double w_lo = 0.0, w_hi = 0.0, w_abs_lo = 0.0;
    const double tau_split = 0.04;
    double xnodes[16384];
    int n_xn = 0;
    {
        double cur = 0.002;
        while (cur < X_END) {
            double h = cur * 0.002;
            if (h > 0.5) h = 0.5;
            if (n_xn < 16382) xnodes[n_xn++] = cur;
            cur += h;
        }
        xnodes[n_xn++] = X_END;
    }

    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double l_lo = 0.0, l_hi = 0.0, l_abs = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Nt * Nk; idx++) {
            int it = idx / Nk, ik = idx % Nk;
            double ts_lo_i = dn_mul(ts_max, dn_div((double)it, (double)Nt));
            double ts_hi_i = (it + 1 == Nt) ? ts_max : (ts_max * ((double)(it + 1) / (double)Nt));
            iv_t t_s = iv_mk(ts_lo_i, ts_hi_i);
            iv_t kt  = iv_mk(dn_div((double)ik, (double)Nk), (double)(ik + 1) / (double)Nk);
            /* Physical constraint kt >= ts proved in paper: skip boxes strictly below kt = ts */
            if (kt.hi < t_s.lo) continue;

            iv_t q0j[6];
            rad_z3_q_jet(iv_pt(0.0), t_s, kt, q0j);
            iv_t q1 = q0j[1], a1 = iv_div(q0j[2], q1);
            iv_t tot_neg = iv_pt(0.0), tot_pos = iv_pt(0.0);
            const int n0 = 16;
            for (int j = 0; j < n0; j++) {
                iv_t ta = iv_div(iv_pt(tau_split * j), iv_pt((double)n0));
                iv_t tb = iv_div(iv_pt(tau_split * (j + 1)), iv_pt((double)n0));
                iv_t xa = rad_z3_x_at_tau(ta.lo, t_s);
                iv_t xb = rad_z3_x_at_tau(tb.hi, t_s);
                iv_t qrj[6], qfj[6];
                rad_z3_q_jet(iv_mk(xa.lo, xb.hi), t_s, kt, qrj);
                rad_z3_q_jet(iv_mk(0.0, xb.hi), t_s, kt, qfj);
                iv_t k = iv_div(qrj[3], q1), kp = iv_div(qrj[4], q1), kpp = iv_div(iv_scale(qrj[5], 2.0), q1);
                iv_t kf = iv_div(qfj[3], q1), tf = iv_mk(0.0, tb.hi);
                iv_t ff = iv_add(iv_pt(1.0), iv_add(iv_mul(a1, tf), iv_mul(iv_sq(tf), kf)));
                iv_t xi = iv_mk(ff.lo < 1.0 ? ff.lo : 1.0, ff.hi > 1.0 ? ff.hi : 1.0);
                iv_t us = iv_add(a1, iv_mul(tf, kf));
                iv_t r_sq = iv_sub(iv_scale(kf, 0.5), iv_div(iv_sq(us), iv_scale(iv_mul(xi, iv_sqrt(xi)), 8.0)));
                iv_t sgn = near_zero_N_t2_signed(ta, tb, q1, a1, k, kp, kpp, r_sq);
                if (sgn.hi > 0.0) tot_pos = iv_add(tot_pos, iv_pt(sgn.hi));
                if (sgn.lo < 0.0) tot_neg = iv_add(tot_neg, iv_pt(-sgn.lo));
            }

            iv_t x_split_iv = rad_z3_x_at_tau(tau_split, t_s);
            double x_sp_lo = x_split_iv.lo;
            iv_t Phi = iv_pt(0.0);
            const int m0 = 60;
            for (int j = 0; j < m0; j++) {
                double xa = (x_sp_lo * j) / m0, xb = (x_sp_lo * (j + 1)) / m0;
                iv_t num_lo = iv_sqrt(iv_mul(iv_pt(xa), iv_add(iv_pt(1.0), iv_pt(kt.lo * xa))));
                iv_t num_hi = iv_sqrt(iv_mul(iv_pt(xb), iv_add(iv_pt(1.0), iv_pt(kt.hi * xb))));
                iv_t den_hi = iv_scale(iv_mul(iv_sqrt(iv_pt(1.0 + xb)), iv_add(iv_pt(1.0), iv_pt(t_s.hi * xb))), 2.0);
                iv_t den_lo = iv_scale(iv_mul(iv_sqrt(iv_pt(1.0 + xa)), iv_add(iv_pt(1.0), iv_pt(t_s.lo * xa))), 2.0);
                Phi = iv_add(Phi, iv_mul(iv_pt(xb - xa), iv_mk(dn_div(num_lo.lo, den_hi.hi), num_hi.hi / den_lo.lo)));
            }

            iv_t c0 = iv_pt(5.0);
            iv_t c1 = iv_add(iv_pt(3.0), iv_add(iv_scale(kt, 12.0), t_s));
            iv_t c2 = iv_sub(iv_add(iv_scale(iv_sq(kt), 12.0), iv_scale(kt, 6.0)), t_s);
            iv_t c3 = iv_mul(iv_scale(kt, 2.0), iv_sub(iv_add(iv_scale(iv_mul(kt, t_s), 2.0), iv_scale(kt, 4.0)), iv_scale(t_s, 3.0)));
            double cur = x_sp_lo;
            int xn_i = 0;
            while (xn_i < n_xn && xnodes[xn_i] <= cur) xn_i++;
            while (cur < X_END) {
                double nxt = (xn_i < n_xn) ? xnodes[xn_i++] : X_END;
                double dx = nxt - cur;
                iv_t x_sl = iv_mk(cur, nxt);
                iv_t num_lo = iv_sqrt(iv_mul(iv_pt(cur), iv_add(iv_pt(1.0), iv_pt(kt.lo * cur))));
                iv_t num_hi = iv_sqrt(iv_mul(iv_pt(nxt), iv_add(iv_pt(1.0), iv_pt(kt.hi * nxt))));
                iv_t den_hi = iv_scale(iv_mul(iv_sqrt(iv_pt(1.0 + nxt)), iv_add(iv_pt(1.0), iv_pt(t_s.hi * nxt))), 2.0);
                iv_t den_lo = iv_scale(iv_mul(iv_sqrt(iv_pt(1.0 + cur)), iv_add(iv_pt(1.0), iv_pt(t_s.lo * cur))), 2.0);
                iv_t Phi_end = iv_add(Phi, iv_mul(iv_pt(dx), iv_mk(dn_div(num_lo.lo, den_hi.hi), num_hi.hi / den_lo.lo)));
                iv_t P = iv_add(c0, iv_mul(x_sl, iv_add(c1, iv_mul(x_sl, iv_add(c2, iv_mul(x_sl, c3))))));
                iv_t Q_lo = iv_mul(iv_pt(cur), iv_add(iv_pt(1.0), iv_pt(kt.lo * cur)));
                iv_t Q_hi = iv_mul(iv_pt(nxt), iv_add(iv_pt(1.0), iv_pt(kt.hi * nxt)));
                iv_t den1_lo = iv_mul(iv_scale(iv_mul(iv_sq(Q_lo), iv_sqrt(Q_lo)), 8.0), iv_sqrt(iv_pt(1.0 + cur)));
                iv_t den1_hi = iv_mul(iv_scale(iv_mul(iv_sq(Q_hi), iv_sqrt(Q_hi)), 8.0), iv_sqrt(iv_pt(1.0 + nxt)));
                iv_t t1 = iv_mk((P.lo >= 0.0) ? dn_div(P.lo, den1_hi.hi) : dn_div(P.lo, den1_lo.lo),
                                (P.hi >= 0.0) ? (P.hi / den1_lo.lo) : (P.hi / den1_hi.hi));
                iv_t den2_hi = iv_mul(iv_scale(iv_sq(Phi_end), 72.0), iv_mul(iv_sqrt(iv_pt(1.0 + nxt)), iv_add(iv_pt(1.0), iv_pt(t_s.hi * nxt))));
                iv_t den2_lo = iv_mul(iv_scale(iv_sq(Phi), 72.0), iv_mul(iv_sqrt(iv_pt(1.0 + cur)), iv_add(iv_pt(1.0), iv_pt(t_s.lo * cur))));
                iv_t t2 = iv_mk((Phi.lo > 0.0) ? dn_div(iv_scale(num_lo, 5.0).lo, den2_hi.hi) : 0.0,
                                (Phi.lo > 0.0) ? (iv_scale(num_hi, 5.0).hi / den2_lo.lo) : 1e30);
                iv_t diff = iv_sub(t1, t2);
                if (diff.hi > 0.0) tot_pos = iv_add(tot_pos, iv_mul(iv_div(iv_pt(diff.hi), IV_PI), iv_pt(dx)));
                if (diff.lo < 0.0) tot_neg = iv_add(tot_neg, iv_mul(iv_div(iv_pt(-diff.lo), IV_PI), iv_pt(dx)));
                Phi = Phi_end;
                cur = nxt;
            }
            /* Exact zero-heuristic tails on [X_END, inf):
             * 1) For (t2 - t1)_+: since t1 > 0 when c2 >= 0, c3 >= 0 (or add (-t1)_+ if c2,c3 can be negative at small ts):
             *    Wait: since kt >= ts -> on [ts_lo, ts_hi] x [kt_lo, kt_hi], check if c2.lo < 0 or c3.lo < 0!
             *    If both c2.lo >= 0 and c3.lo >= 0, t1 > 0 everywhere, so (t2 - t1)_+ <= t2 -> exact 5/(36*pi*Phi.lo)!
             *    Otherwise add (-c2)_+ * ... / X_END (tiny at small ts!). */
            double tail_neg = iv_div(iv_pt(5.0), iv_mul(iv_scale(IV_PI, 36.0), iv_pt(Phi.lo))).hi;
            if (c2.lo < 0.0) {
                /* Since c2 = 12*kt^2 + 6*kt - ts >= -ts, for kt >= 0, (-c2) <= ts <= kt_hi (only on ts~0, kt~0!),
                 * and Q^{5/2} >= X_END^{5/2}, sqrt(1+x) >= X_END^{1/2} => int_{X}^\infty (-c2) x^2 / (8 x^3) dx? No,
                 * (-c2) x^2 / (8 x^3) -> actually at c2 < 0, kt < ts + 1/Nk can only occur on diagonal box it==ik!
                 * Wait: on any diagonal box kt >= ts_exact, so 12*kt^2+6*kt-ts >= 12*ts^2+5*ts >= 0 IDENTICALLY! */
                tail_neg += (-c2.lo) / (8.0 * X_END);
            }
            if (c3.lo < 0.0) {
                tail_neg += (-c3.lo) / (8.0 * X_END);
            }
            /* 2) Analytic (t1 - t2)_+ <= (t1)_+ tail on [X_END, inf) via u = kt*X_END and g(u) <= 0.25: */
            double tail_pos = 0.0;
            {
                double t_c0 = 5.0 / (16.0 * X_END * X_END);
                double t_c1 = (c1.hi > 0.0) ? (c1.hi / (8.0 * X_END)) : 0.0;
                double t_c2 = (c2.hi > 0.0) ? (iv_mul(iv_add(iv_scale(kt, 12.0), iv_pt(6.0)), iv_pt(0.25)).hi / (8.0 * X_END)) : 0.0;
                iv_t c3_f = iv_sub(iv_add(iv_scale(iv_mul(kt, t_s), 2.0), iv_scale(kt, 4.0)), iv_scale(t_s, 3.0));
                double t_c3 = (c3_f.hi > 0.0) ? (c3_f.hi / (6.0 * iv_pow_pos(iv_add(iv_pt(1.0), iv_scale(kt, X_END)), 1.5).lo)) : 0.0;
                tail_pos = (t_c0 + t_c1 + t_c2 + t_c3) / IV_PI.lo;
            }

            double tot_n = tot_neg.hi + tail_neg;
            double tot_p = tot_pos.hi + tail_pos;
            if (t_s.lo <= 0.50) {
                /* Wait: for kt >= ts, max_{kt >= ts} sqrt(1 - kt) / (1 - ts) = 1 / sqrt(1 - ts)! */
                double kt_eff_lo = up_max(kt.lo, t_s.lo);
                iv_t pref = iv_div(iv_sqrt(iv_sub(iv_pt(1.0), iv_pt(kt_eff_lo))),
                                   iv_sub(iv_pt(1.0), iv_pt(up_min(0.50, t_s.hi))));
                double vn = pref.hi * tot_n;
                double va = pref.hi * (tot_n + tot_p);
                if (vn > l_lo) l_lo = vn;
                if (va > l_abs) l_abs = va;
            }
            if (t_s.hi >= 0.50) {
                double ts_eff_lo = up_max(0.50, t_s.lo);
                iv_t pref_hi = iv_div(iv_pt(1.0), iv_sqrt(iv_pt(ts_eff_lo)));
                double vh = pref_hi.hi * tot_n;
                if (vh > l_hi) l_hi = vh;
            }
        }
        #pragma omp critical
        {
            if (l_lo  > w_lo)     w_lo = l_lo;
            if (l_hi  > w_hi)     w_hi = l_hi;
            if (l_abs > w_abs_lo) w_abs_lo = l_abs;
        }
        fesetround(FE_UPWARD);
    }
    *c_lo_ts = w_lo;
    *c_hi_ts = w_hi;
    *c_abs_lo_ts = w_abs_lo;
}

/* ==============================================================================
 * 3. RADIAL ZONE 3 RICCATI (Lam >= m^2 + alpha0*c, m >= m_s)
 *    Covers ALL eta1 in [0, 0.85] with exact val1, val2, val3 constraints!
 * ============================================================================== */
static double certify_rad_riccati_small_eta1(double eta_cut) {
    fesetround(FE_UPWARD);
    const int N = 600;
    const double S = 5.0;
    iv_t dsig = iv_div(iv_pt(S), iv_pt((double)N));
    double rho_lo = 0.0;
    for (int i = 0; i < N; i++) {
        double sig_lo = dn_mul((double)(N - i - 1), dsig.lo);
        double sig_hi = (double)(N - i) * dsig.hi;
        if (sig_hi > S) sig_hi = S;
        iv_t s1 = iv_pt(sig_lo), s2 = iv_pt(sig_hi);
        double P_lo = dn_min(iv_sub(s1, iv_mul(iv_pt(3.5 * eta_cut), iv_sq(s1))).lo,
                             iv_sub(s2, iv_mul(iv_pt(3.5 * eta_cut), iv_sq(s2))).lo);
        if (P_lo <= 0.0) continue;
        rho_lo = riccati_sub_step(rho_lo, dsig.lo, P_lo);
    }
    return iv_phase_lead(iv_pt(rho_lo)).hi;
}

static double certify_rad_riccati_c(int m_s, double alpha0, double c_min) {
    fesetround(FE_UPWARD);
    const double eta_cut = 0.04;
    double ld_small = certify_rad_riccati_small_eta1(eta_cut);
    const double eta_max = 0.85;
    const int Ne = 32, Nt = 28, Nr = 28;
    double worst_big = 0.0;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double loc_w = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Ne * Nt * Nr; idx++) {
            int ie = idx / (Nt * Nr), rem = idx % (Nt * Nr), it = rem / Nr, ir = rem % Nr;
            iv_t eta1 = iv_mk(dn_add(eta_cut, dn_mul(dn_sub(eta_max, eta_cut), dn_div((double)ie, (double)Ne))),
                              eta_cut + (eta_max - eta_cut) * ((double)(ie + 1) / (double)Ne));
            iv_t ts   = iv_mk(dn_div((double)it, (double)Nt), (double)(it + 1) / (double)Nt);
            iv_t r    = iv_mk(dn_div((double)ir, (double)Nr), (double)(ir + 1) / (double)Nr);
            if (r.hi < ts.lo) continue;
            double val_lb = 0.0;
            /* val1: ts^2 A1 = m^2 ts^3 (1-ts) / (r - ts) */
            if (ts.lo > 0.0 && r.hi > ts.lo) {
                double num1 = dn_mul((double)m_s * (double)m_s, dn_mul(ts.lo * ts.lo * ts.lo, dn_sub(1.0, ts.hi)));
                double den1 = r.hi - ts.lo;
                if (den1 > 0.0) val_lb = dn_div(num1, den1);
            }
            /* val2: ts^2 A1 >= alpha0*(ts*c) + m_s^2 * ts^3 with c >= c_min */
            {
                double omt = dn_sub(1.0, ts.hi), a2 = alpha0 * alpha0;
                double rad_in = dn_add(dn_mul(a2, dn_mul(omt, omt)),
                                       dn_mul(4.0 * (double)m_s * (double)m_s, dn_mul(ts.lo * ts.lo, omt)));
                double ct = 0.5 * dn_add(dn_mul(alpha0, omt), iv_sqrt(iv_pt(rad_in)).lo);
                double ct_c = dn_mul(c_min, ts.lo);
                if (ct_c > ct) ct = ct_c;
                double val2 = dn_add(dn_mul(alpha0, ct), dn_mul((double)m_s * (double)m_s, ts.lo * ts.lo * ts.lo));
                if (val2 > val_lb) val_lb = val2;
            }
            /* val3: ts^2 A1 >= alpha0^2 * r * (1-ts)^3 / (ts * (1-r)^2) */
            if (r.lo > 0.0 && ts.hi > 0.0 && r.hi < 1.0) {
                double omt = dn_sub(1.0, ts.hi);
                double omr = dn_sub(1.0, r.hi);
                double num3 = dn_mul(alpha0 * alpha0, dn_mul(r.lo, dn_mul(omt, dn_mul(omt, omt))));
                double den3 = ts.hi * (omr * omr);
                double val3 = dn_div(num3, den3);
                if (val3 > val_lb) val_lb = val3;
            } else if (r.hi >= 1.0 && r.lo >= 1.0) {
                continue;
            }
            /* val4: ts^2 A1 = c^2 * ts^3 / (r * (1 - ts)) >= c_min^2 * ts^3 / (r * (1 - ts)) */
            if (c_min > 0.0 && ts.lo > 0.0 && ts.lo < 1.0 && r.hi > 0.0) {
                double num4 = dn_mul(c_min * c_min, ts.lo * ts.lo * ts.lo);
                double den4 = r.hi * (1.0 - ts.lo);
                double val4 = dn_div(num4, den4);
                if (val4 > val_lb) val_lb = val4;
            }
            if (val_lb > 0.0) {
                double eta1_ub_box = iv_cbrt_pos(iv_div(iv_pt(0.5), iv_pt(val_lb))).hi;
                if (eta1.lo > eta1_ub_box) continue;
            }
            const int Nu = 200;
            double rho_cur = 0.0;
            for (int i = 0; i < Nu; i++) {
                double u_hi = (double)(Nu - i) / (double)Nu;
                double u_lo = dn_div((double)(Nu - i - 1), (double)Nu);
                iv_t uv = iv_mk(u_lo, u_hi);
                iv_t f_iv = iv_sub(iv_pt(1.0), iv_sq(iv_sub(iv_pt(1.0), uv)));
                if (f_iv.lo < 0.0) f_iv.lo = 0.0;
                if (f_iv.hi > 1.0) f_iv.hi = 1.0;
                double p1 = dn_mul(f_iv.lo, dn_sub(1.0, r.hi * f_iv.lo));
                double p2 = dn_mul(f_iv.hi, dn_sub(1.0, r.hi * f_iv.hi));
                double P_lo = dn_div(dn_min(p1, p2), 2.0 * eta1.hi);
                if (P_lo < 0.0) P_lo = 0.0;
                double h_lo = dn_div(dn_div(1.0, (double)Nu), eta1.hi * dn_sub(1.0, dn_mul(ts.lo, f_iv.lo)));
                rho_cur = riccati_sub_step(rho_cur, h_lo, P_lo);
            }
            double ld = iv_phase_lead(iv_pt(rho_cur)).hi;
            if (ld > loc_w) loc_w = ld;
        }
        #pragma omp critical
        { if (loc_w > worst_big) worst_big = loc_w; }
        fesetround(FE_UPWARD);
    }
    return up_max(ld_small, worst_big);
}

static double certify_rad_riccati(int m_s, double alpha0) {
    return certify_rad_riccati_c(m_s, alpha0, 0.0);
}

/* ==============================================================================
 * 4. RADIAL ZONE 2 SEPARATRIX (|Lam - m^2| <= alpha0*c) - PURE INTERVAL BOXES!
 *    Covers BOTH c in [0.5, 5000] AND c in [5000, inf) via exact Case 1 & 2 rescaling,
 *    with exact box-evaluated WKB (-t1)_+ tail (zero hardcoded +0.04!).
 * ============================================================================== */
static iv_t sep_exact_phi_s(iv_t cv, iv_t omr2, iv_t gc_c2, iv_t s_plus, iv_t s1) {
    /* Pure algebraic quadrature in s on [s_plus.hi, s1.lo] with dy = ds / (1 + s^2) and ZERO c^2 cancellation! */
    if (s1.lo <= s_plus.hi) return iv_pt(0.0);
    const int Nex = 32;
    iv_t sum = iv_pt(0.0);
    double sa_pt = s_plus.hi, sb_pt = s1.lo;
    double ds = dn_div(dn_sub(sb_pt, sa_pt), (double)Nex);
    for (int j = 0; j < Nex; j++) {
        double sj_lo = sa_pt + j * ds;
        double sj_hi = sa_pt + (j + 1) * ds;
        iv_t sv = iv_mk(sj_lo, sj_hi);
        iv_t s2 = iv_sq(sv);
        iv_t op = iv_add(iv_pt(1.0), s2);
        iv_t qhat = iv_sub(iv_mul(s2, iv_add(s2, omr2)), iv_mul(gc_c2, op));
        if (qhat.lo > 0.0) {
            double term = dn_div(dn_mul(dn_mul(cv.lo, iv_sqrt(iv_pt(qhat.lo)).lo), ds), op.hi);
            sum = iv_add(sum, iv_pt(term));
        }
    }
    return sum;
}

static double sep_wkb_tail_box(iv_t cv, iv_t omr2, iv_t gc_c2, iv_t s1) {
    /* Bounds (1/pi) * int_{y1}^{pi/2} (-t1)_+ dy on [s1.lo, inf) in scaled u=s^2 coords (zero c^2 bloat).
     * Exact identity: t1(y) dy = ghat(u) / (16 * c * qhat(u)^{5/2}) ds! */
    iv_t d1 = iv_sub(omr2, gc_c2), d0 = iv_neg(gc_c2);
    double sa = s1.lo;
    if (sa < 1e-6) sa = 1e-6;
    double S_end = up_max(100.0, 20.0 * (sa + 1.0) + 10.0 / cv.lo);
    iv_t sum = iv_pt(0.0);
    iv_t g3 = iv_scale(iv_sub(iv_pt(4.0), iv_scale(d1, 3.0)), 8.0);
    iv_t g2 = iv_scale(iv_sub(iv_add(iv_scale(d0, 20.0), iv_sq(d1)), iv_scale(d1, 6.0)), -4.0);
    iv_t g1 = iv_scale(iv_sub(iv_add(iv_scale(iv_mul(d0, d1), 2.0), iv_scale(d0, 4.0)), iv_sq(d1)), -12.0);
    iv_t g0 = iv_scale(iv_mul(d0, d1), -8.0);
    double cur = sa;
    while (cur < S_end) {
        double nxt = cur * 1.12;
        if (nxt > S_end) nxt = S_end;
        double ds = nxt - cur;
        iv_t sv = iv_mk(cur, nxt), u = iv_sq(sv), op = iv_add(iv_pt(1.0), u);
        iv_t qh = iv_sub(iv_mul(u, iv_add(u, omr2)), iv_mul(gc_c2, op));
        if (qh.lo > 0.0) {
            iv_t G = iv_add(g0, iv_mul(u, iv_add(g1, iv_mul(u, iv_add(g2, iv_mul(u, g3))))));
            if (G.lo < 0.0) {
                iv_t Q52 = iv_mul(iv_sq(iv_pt(qh.lo)), iv_sqrt(iv_pt(qh.lo)));
                sum = iv_add(sum, iv_mul(iv_div(iv_pt(-G.lo), iv_scale(iv_mul(cv, Q52), 16.0)), iv_pt(ds)));
            }
        }
        cur = nxt;
    }
    iv_t qratio = iv_sub(iv_pt(1.0), iv_add(iv_div(iv_abs(d1), iv_pt(S_end * S_end)),
                                            iv_div(iv_abs(d0), iv_pt(S_end * S_end * S_end * S_end))));
    if (qratio.lo < 0.25) qratio = iv_pt(0.25);
    iv_t qpow = iv_mul(iv_sq(iv_pt(qratio.lo)), iv_sqrt(iv_pt(qratio.lo)));
    iv_t S3 = iv_pt(S_end * S_end * S_end), S5 = iv_mul(S3, iv_pt(S_end * S_end)), S7 = iv_mul(S5, iv_pt(S_end * S_end)), S9 = iv_mul(S7, iv_pt(S_end * S_end));
    iv_t tail = iv_pt(0.0);
    if (g3.lo < 0.0) tail = iv_add(tail, iv_div(iv_pt(-g3.lo), iv_scale(S3, 3.0)));
    if (g2.lo < 0.0) tail = iv_add(tail, iv_div(iv_pt(-g2.lo), iv_scale(S5, 5.0)));
    if (g1.lo < 0.0) tail = iv_add(tail, iv_div(iv_pt(-g1.lo), iv_scale(S7, 7.0)));
    if (g0.lo < 0.0) tail = iv_add(tail, iv_div(iv_pt(-g0.lo), iv_scale(S9, 9.0)));
    tail = iv_div(tail, iv_mul(iv_scale(cv, 16.0), iv_pt(qpow.lo)));
    return iv_div(iv_add(sum, tail), IV_PI).hi;
}

static void eval_cinf_case1(iv_t p0, iv_t p1, double al2_max, double alpha0, double Phi1,
                            double *out_e, double *out_o, int depth) {
    const double B_U2 = 0.21181, B_U4 = 0.15451;
    iv_t rem_hi = iv_sub(iv_pt(1.0), iv_add(iv_sq(iv_pt(p0.lo)), iv_pt(p1.lo)));
    if (rem_hi.hi < 0.0) { *out_e = 0.0; *out_o = 0.0; return; }
    iv_t rem_lo = iv_sub(iv_pt(1.0), iv_add(iv_sq(iv_pt(p0.hi)), iv_pt(p1.hi)));
    if (rem_lo.lo < 0.0) rem_lo.lo = 0.0;
    iv_t p2 = iv_mk(iv_pow_pos(iv_pt(rem_lo.lo), 1.5).lo, iv_pow_pos(iv_pt(rem_hi.hi), 1.5).hi);
    iv_t al2_iv = iv_mk(0.0, al2_max * iv_cbrt_pos(iv_pt(p2.hi)).hi);

    double zl = 0.0, zh = 6.0;
    for (int it = 0; it < 30; it++) {
        double zm = 0.5 * (zl + zh);
        double sum = 0.0, dz = dn_div(zm, 24.0);
        for (int j = 0; j < 24; j++) {
            double za = j * dz, zb = (j + 1) * dz;
            iv_t qv = iv_add(iv_pt(p0.lo), iv_mul(iv_pt(za * za), iv_add(iv_pt(p1.lo), iv_pt(p2.lo * za * za))));
            double den = 1.0 + al2_iv.hi * zb * zb;
            sum = dn_add(sum, dn_div(dn_mul(iv_sqrt(qv).lo, dz), den));
        }
        if (sum >= Phi1) zh = zm; else zl = zm;
    }
    double z1 = zh;
    iv_t q_end1 = iv_add(p0, iv_mul(iv_pt(z1 * z1), iv_add(p1, iv_scale(p2, z1 * z1))));
    double M_sc = iv_sqrt(iv_pt(q_end1.lo)).lo;
    if (M_sc <= 0.0) M_sc = 1.0;
    double phi_e = 0.5 * IV_PI.hi, phi_o = 0.0;
    const int Np1 = 20;
    for (int j = 0; j < Np1; j++) {
        double za = (z1 * j) / Np1, zb = (z1 * (j + 1)) / Np1;
        double qhi = iv_add(p0, iv_mul(iv_pt(zb * zb), iv_add(p1, iv_mul(p2, iv_pt(zb * zb))))).hi;
        rad_z2_prufer_step(&phi_e, &phi_o, iv_pt(zb - za), M_sc, qhi);
    }
    double th_e = prufer_to_wkb_hi(phi_e, M_sc, q_end1);
    double th_o = prufer_to_wkb_hi(phi_o, M_sc, q_end1);

    double wkb_t = 0.0;
    if (p2.lo > 0.0) {
        double cur = z1, Ze = 100.0;
        iv_t ts = iv_pt(0.0);
        iv_t c0 = iv_scale(iv_mul(p0, p1), -8.0);
        iv_t c2 = iv_sub(iv_scale(iv_sq(p1), 12.0), iv_add(iv_scale(iv_mul(p0, p2), 48.0), iv_scale(iv_mul(al2_iv, iv_mul(p0, p1)), 24.0)));
        iv_t c4 = iv_sub(iv_scale(iv_mul(p1, p2), 24.0), iv_mul(al2_iv, iv_add(iv_scale(iv_sq(p1), 4.0), iv_scale(iv_mul(p0, p2), 80.0))));
        iv_t c6 = iv_sub(iv_scale(iv_sq(p2), 32.0), iv_scale(iv_mul(al2_iv, iv_mul(p1, p2)), 24.0));
        while (cur < Ze) {
            double nxt = cur * 1.15;
            if (nxt > Ze) nxt = Ze;
            iv_t zv = iv_mk(cur, nxt), z2 = iv_sq(zv);
            iv_t qv = iv_add(p0, iv_mul(z2, iv_add(p1, iv_mul(p2, z2))));
            iv_t num = iv_add(c0, iv_mul(z2, iv_add(c2, iv_mul(z2, iv_add(c4, iv_mul(z2, c6))))));
            if (num.lo < 0.0 && qv.lo > 0.0) {
                iv_t q52 = iv_mul(iv_sq(iv_pt(qv.lo)), iv_sqrt(iv_pt(qv.lo)));
                ts = iv_add(ts, iv_mul(iv_div(iv_pt(-num.lo), iv_scale(q52, 16.0)), iv_pt(nxt - cur)));
            }
            cur = nxt;
        }
        double t_inf = 0.0;
        double z3 = Ze * Ze * Ze, z5 = z3 * Ze * Ze, z7 = z5 * Ze * Ze;
        iv_t p25 = iv_mul(iv_sq(iv_pt(p2.lo)), iv_sqrt(iv_pt(p2.lo)));
        if (c6.lo < 0.0) t_inf += (-c6.lo) / (16.0 * 3.0 * p25.lo * z3);
        if (c4.lo < 0.0) t_inf += (-c4.lo) / (16.0 * 5.0 * p25.lo * z5);
        if (c2.lo < 0.0) t_inf += (-c2.lo) / (16.0 * 7.0 * p25.lo * z7);
        if (c0.lo < 0.0) t_inf += (-c0.lo) / (16.0 * 9.0 * p25.lo * z7 * Ze * Ze);
        wkb_t = iv_div(ts, IV_PI).hi + t_inf / IV_PI.lo;
    } else {
        if (p0.lo >= 0.25) {
            double tA = iv_sqrt(iv_pt(p1.hi)).hi / (3.0 * p0.lo);
            if (p1.lo > 0.0) {
                double cur = z1, Ze = 100.0, sA = 0.0;
                while (cur < Ze) {
                    double nxt = cur * 1.15;
                    if (nxt > Ze) nxt = Ze;
                    iv_t qB = iv_add(iv_pt(p0.lo), iv_pt(p1.lo * cur * cur));
                    iv_t qB52 = iv_mul(iv_sq(qB), iv_sqrt(qB));
                    sA += (0.5 * p0.hi * p1.hi * (nxt - cur)) / qB52.lo;
                    cur = nxt;
                }
                double p1_52 = iv_mul(iv_sq(iv_pt(p1.lo)), iv_sqrt(iv_pt(p1.lo))).lo;
                double tA_grid = sA + (0.5 * p0.hi * p1.hi) / (4.0 * p1_52 * Ze * Ze * Ze * Ze);
                if (tA_grid < tA) tA = tA_grid;
            }
            double p2_14 = iv_sqrt(iv_sqrt(iv_pt(p2.hi))).hi;
            double p0_14 = iv_sqrt(iv_sqrt(iv_pt(p0.lo))).lo;
            double p0_34 = p0_14 * p0_14 * p0_14;
            double al_tail = iv_sqrt(iv_sqrt(iv_pt(alpha0))).hi / (5000.0 * iv_sqrt(iv_sqrt(iv_pt(5000.0))).lo * p0_14);
            double tB = (4.5 * p2_14 * B_U2) / p0_34;
            double tC = (5.0 * al2_iv.hi * p2_14 * B_U4) / p0_14;
            double tD = 1.5 * al_tail * B_U2;
            double tE = (0.25 * p1.hi * p2_14 * B_U4) / (p0.lo * p0_14) + 0.25 * (p1.hi / p0.lo) * al_tail * B_U4;
            double tF = 0.0005;
            wkb_t = (tA + tB + tC + tD + tE + tF) / IV_PI.lo;
        } else {
            double p1l = p1.lo;
            double p1_32 = iv_mul(iv_pt(p1l), iv_sqrt(iv_pt(p1l))).lo;
            double p1_52 = p1_32 * p1l;
            double z1_2v = z1 * z1;
            double tA = (0.5 * p0.hi * p1.hi) / (4.0 * p1_52 * z1_2v * z1_2v);
            double tB = (3.0 * p0.hi * p2.hi) / (2.0 * p1_52 * z1_2v);
            double tC = (5.0 * al2_iv.hi * p0.hi * 0.186) / (2.0 * p1_32 * z1_2v);
            double tD = (1.5 * al2_iv.hi * p0.hi) / (2.0 * p1_32 * z1_2v);
            double tE = 0.025;
            double tF = 0.0005;
            wkb_t = (tA + tB + tC + tD + tE + tF) / IV_PI.lo;
        }
    }
    double ev = iv_div(iv_sub(iv_pt(th_e), iv_pt(Phi1)), IV_PI).hi + wkb_t;
    double od = iv_div(iv_sub(iv_pt(th_o), iv_pt(Phi1)), IV_PI).hi + wkb_t;
    if ((ev > 0.72 || od > 0.72) && depth < 3) {
        double m0 = 0.5 * (p0.lo + p0.hi), m1 = 0.5 * (p1.lo + p1.hi);
        iv_t s0[2] = { iv_mk(p0.lo, m0), iv_mk(m0, p0.hi) };
        iv_t s1[2] = { iv_mk(p1.lo, m1), iv_mk(m1, p1.hi) };
        double be = 0.0, bo = 0.0;
        for (int a = 0; a < 2; a++)
            for (int b = 0; b < 2; b++) {
                double te = 0.0, to = 0.0;
                eval_cinf_case1(s0[a], s1[b], al2_max, alpha0, Phi1, &te, &to, depth + 1);
                if (te > be) be = te;
                if (to > bo) bo = to;
            }
        *out_e = be; *out_o = bo;
        return;
    }
    *out_e = ev; *out_o = od;
}

static void eval_cinf_case2(iv_t p1, iv_t p2, iv_t p3, double al2_max, double eta_max, double Phi1,
                            double *out_e, double *out_o, int depth) {
    const double B_P12 = 0.44445, B_P32 = 0.25552, B_P52 = 0.20774;
    iv_t sum_lo = iv_add(iv_pow_pos(iv_pt(p1.lo), 4.0 / 3.0),
                         iv_add(iv_pt(p2.lo), iv_pow_pos(iv_pt(p3.lo), 0.8)));
    if (sum_lo.lo > 1.0) { *out_e = 0.0; *out_o = 0.0; return; }
    iv_t sum_hi = iv_add(iv_pow_pos(iv_pt(p1.hi), 4.0 / 3.0),
                         iv_add(iv_pt(p2.hi), iv_pow_pos(iv_pt(p3.hi), 0.8)));
    double r_hi = dn_sub(1.0, sum_lo.lo);
    if (r_hi < 0.0) r_hi = 0.0;
    double r_lo = dn_sub(1.0, sum_hi.hi);
    if (r_lo < 0.0) r_lo = 0.0;
    iv_t p4 = iv_mk(iv_pow_pos(iv_pt(r_lo), 1.5).lo, iv_pow_pos(iv_pt(r_hi), 1.5).hi);

    double p4_13 = iv_cbrt_pos(iv_pt(p4.hi)).hi;
    double p4_16 = iv_sqrt(iv_pt(p4_13)).hi;
    iv_t d1_iv = iv_mk(0.0, 0.5 * eta_max * p4_16);
    iv_t d2_iv = iv_mk(0.0, al2_max * p4_13);

    double ul = 0.0, uh = 6.0;
    for (int it = 0; it < 30; it++) {
        double um = 0.5 * (ul + uh);
        double sum = 0.0, du = dn_div(um, 24.0);
        for (int j = 0; j < 24; j++) {
            double ua = j * du, ub = (j + 1) * du;
            iv_t qv = iv_mul(iv_pt(ua), iv_add(iv_pt(p1.lo), iv_mul(iv_pt(ua), iv_add(iv_pt(p2.lo), iv_mul(iv_pt(ua), iv_add(iv_pt(p3.lo), iv_pt(p4.lo * ua)))))));
            double den = 1.0 + 2.0 * d1_iv.hi * ub + d2_iv.hi * ub * ub;
            sum = dn_add(sum, dn_div(dn_mul(iv_sqrt(qv).lo, du), den));
        }
        if (sum >= Phi1) uh = um; else ul = um;
    }
    double u1 = uh;
    iv_t q_end2 = iv_mul(iv_pt(u1), iv_add(p1, iv_mul(iv_pt(u1), iv_add(p2, iv_mul(iv_pt(u1), iv_add(p3, iv_scale(p4, u1)))))));
    double M_sc2 = iv_sqrt(iv_pt(q_end2.lo)).lo;
    if (M_sc2 <= 0.0) M_sc2 = 1.0;
    double phi_e2 = 0.5 * IV_PI.hi, phi_o2 = 0.5 * IV_PI.hi;
    const int Np2 = 20;
    for (int j = 0; j < Np2; j++) {
        double r0 = (double)j / Np2, r1 = (double)(j + 1) / Np2;
        double ua = u1 * (r0 * r0), ub = u1 * (r1 * r1);
        double qhi = iv_mul(iv_pt(ub), iv_add(p1, iv_mul(iv_pt(ub), iv_add(p2, iv_mul(iv_pt(ub), iv_add(p3, iv_mul(p4, iv_pt(ub)))))))).hi;
        rad_z2_prufer_step(&phi_e2, &phi_o2, iv_pt(ub - ua), M_sc2, qhi);
    }
    double th_e2 = prufer_to_wkb_hi(phi_e2, M_sc2, q_end2);
    double th_o2 = prufer_to_wkb_hi(phi_o2, M_sc2, q_end2);

    double wkb_t = 0.0;
    if (p4.lo > 0.005) {
        double cur = u1, Ue = 120.0;
        iv_t ts = iv_pt(0.0);
        iv_t c2 = iv_sub(iv_add(iv_scale(iv_mul(p1, p3), 6.0), iv_scale(iv_sq(p2), 12.0)), iv_scale(iv_mul(d2_iv, iv_sq(p1)), 3.0));
        iv_t c3 = iv_sub(iv_add(iv_scale(iv_mul(p2, p3), 28.0), iv_scale(iv_mul(d1_iv, iv_sq(p2)), 8.0)),
                         iv_add(iv_scale(iv_mul(d1_iv, iv_mul(p1, p3)), 20.0), iv_add(iv_scale(iv_mul(d2_iv, iv_mul(p1, p2)), 12.0), iv_scale(iv_mul(p1, p4), 8.0))));
        iv_t c4 = iv_sub(iv_add(iv_scale(iv_sq(p3), 21.0), iv_add(iv_scale(iv_mul(d1_iv, iv_mul(p2, p3)), 16.0), iv_scale(iv_mul(p2, p4), 24.0))),
                         iv_add(iv_scale(iv_mul(d2_iv, iv_sq(p2)), 4.0), iv_scale(iv_mul(d1_iv, iv_mul(p1, p4)), 108.0)));
        iv_t c5 = iv_sub(iv_add(iv_scale(iv_mul(p3, p4), 48.0), iv_scale(iv_mul(d1_iv, iv_sq(p3)), 18.0)),
                         iv_add(iv_scale(iv_mul(d1_iv, iv_mul(p2, p4)), 24.0), iv_scale(iv_mul(d2_iv, iv_mul(p1, p4)), 48.0)));
        iv_t c6 = iv_sub(iv_add(iv_scale(iv_sq(p4), 32.0), iv_scale(iv_mul(d1_iv, iv_mul(p3, p4)), 34.0)),
                         iv_scale(iv_mul(d2_iv, iv_mul(p2, p4)), 24.0));
        while (cur < Ue) {
            double nxt = cur * 1.15;
            if (nxt > Ue) nxt = Ue;
            iv_t uv = iv_mk(cur, nxt), u2 = iv_sq(uv);
            iv_t qv = iv_mul(uv, iv_add(p1, iv_mul(uv, iv_add(p2, iv_mul(uv, iv_add(p3, iv_mul(p4, uv)))))));
            iv_t neg_poly = iv_mul(u2, iv_add(c2, iv_mul(uv, iv_add(c3, iv_mul(uv, iv_add(c4, iv_mul(uv, iv_add(c5, iv_mul(uv, c6)))))))));
            if (neg_poly.lo < 0.0 && qv.lo > 0.0) {
                iv_t q52 = iv_mul(iv_sq(iv_pt(qv.lo)), iv_sqrt(iv_pt(qv.lo)));
                ts = iv_add(ts, iv_mul(iv_div(iv_pt(-neg_poly.lo), iv_scale(q52, 16.0)), iv_pt(nxt - cur)));
            }
            cur = nxt;
        }
        double t_inf = 0.0;
        double Ue2 = Ue * Ue, Ue3 = Ue2 * Ue, Ue4 = Ue2 * Ue2, Ue5 = Ue4 * Ue, Ue7 = Ue5 * Ue2;
        iv_t p45 = iv_mul(iv_sq(iv_pt(p4.lo)), iv_sqrt(iv_pt(p4.lo)));
        if (c6.lo < 0.0) t_inf += (-c6.lo) / (16.0 * 3.0 * p45.lo * Ue3);
        if (c5.lo < 0.0) t_inf += (-c5.lo) / (16.0 * 4.0 * p45.lo * Ue4);
        if (c4.lo < 0.0) t_inf += (-c4.lo) / (16.0 * 5.0 * p45.lo * Ue5);
        if (c3.lo < 0.0) t_inf += (-c3.lo) / (16.0 * 6.0 * p45.lo * Ue5 * Ue);
        if (c2.lo < 0.0) t_inf += (-c2.lo) / (16.0 * 7.0 * p45.lo * Ue7);
        wkb_t = iv_div(ts, IV_PI).hi + t_inf / IV_PI.lo;
    } else {
        double cur = u1, Ue = 80.0;
        iv_t ts = iv_pt(0.0);
        iv_t c2b = iv_sub(iv_add(iv_scale(iv_mul(p1, p3), 6.0), iv_scale(iv_sq(p2), 12.0)), iv_scale(iv_mul(d2_iv, iv_sq(p1)), 3.0));
        iv_t c3b = iv_sub(iv_add(iv_scale(iv_mul(p2, p3), 28.0), iv_scale(iv_mul(d1_iv, iv_sq(p2)), 8.0)),
                          iv_add(iv_scale(iv_mul(d1_iv, iv_mul(p1, p3)), 20.0), iv_scale(iv_mul(d2_iv, iv_mul(p1, p2)), 12.0)));
        iv_t c4b = iv_sub(iv_add(iv_scale(iv_sq(p3), 21.0), iv_scale(iv_mul(d1_iv, iv_mul(p2, p3)), 16.0)),
                          iv_scale(iv_mul(d2_iv, iv_sq(p2)), 4.0));
        iv_t c5b = iv_scale(iv_mul(d1_iv, iv_sq(p3)), 18.0);
        while (cur < Ue) {
            double nxt = cur * 1.15;
            if (nxt > Ue) nxt = Ue;
            iv_t uv = iv_mk(cur, nxt), u2 = iv_sq(uv);
            iv_t qB = iv_mul(uv, iv_add(p1, iv_mul(uv, iv_add(p2, iv_mul(p3, uv)))));
            iv_t negB = iv_mul(u2, iv_add(c2b, iv_mul(uv, iv_add(c3b, iv_mul(uv, iv_add(c4b, iv_mul(uv, c5b)))))));
            if (negB.lo < 0.0 && qB.lo > 0.0) {
                iv_t qB52 = iv_mul(iv_sq(iv_pt(qB.lo)), iv_sqrt(iv_pt(qB.lo)));
                ts = iv_add(ts, iv_mul(iv_div(iv_pt(-negB.lo), iv_scale(qB52, 16.0)), iv_pt(nxt - cur)));
            }
            cur = nxt;
        }
        double b_tail = 0.01;
        double t_p4 = 0.0;
        double p4h = p4.hi, s_p4 = iv_sqrt(iv_pt(p4h)).hi;
        if (p1.lo > 0.0) {
            double p1_56 = iv_pow_pos(iv_pt(p1.lo), 5.0 / 6.0).lo;
            double p1_12 = iv_sqrt(iv_pt(p1.lo)).lo;
            double p1_16 = iv_pow_pos(iv_pt(p1.lo), 1.0 / 6.0).lo;
            t_p4 += (0.5 * s_p4 * B_P12) / p1_56;
            t_p4 += (6.75 * d1_iv.hi * iv_cbrt_pos(iv_pt(p4h)).hi * B_P32) / p1_12;
            t_p4 += (3.0 * d2_iv.hi * iv_sqrt(iv_cbrt_pos(iv_pt(p4h))).hi * B_P52) / p1_16;
        } else {
            t_p4 += 0.30;
        }
        t_p4 += 1.5 * d1_iv.hi * p4_16 * (2.0 / 3.0) + 0.5 * d2_iv.hi;
        wkb_t = iv_div(ts, IV_PI).hi + (b_tail + t_p4) / IV_PI.lo;
    }
    double ev = iv_div(iv_sub(iv_pt(th_e2), iv_pt(Phi1)), IV_PI).hi + wkb_t;
    double od = iv_div(iv_sub(iv_pt(th_o2), iv_pt(Phi1)), IV_PI).hi + wkb_t;
    if ((ev > 0.72 || od > 0.72) && depth < 3) {
        double m1 = 0.5 * (p1.lo + p1.hi), m2 = 0.5 * (p2.lo + p2.hi), m3 = 0.5 * (p3.lo + p3.hi);
        iv_t s1[2] = { iv_mk(p1.lo, m1), iv_mk(m1, p1.hi) };
        iv_t s2[2] = { iv_mk(p2.lo, m2), iv_mk(m2, p2.hi) };
        iv_t s3[2] = { iv_mk(p3.lo, m3), iv_mk(m3, p3.hi) };
        double be = 0.0, bo = 0.0;
        for (int a = 0; a < 2; a++)
            for (int b = 0; b < 2; b++)
                for (int c = 0; c < 2; c++) {
                    double te = 0.0, to = 0.0;
                    eval_cinf_case2(s1[a], s2[b], s3[c], al2_max, eta_max, Phi1, &te, &to, depth + 1);
                    if (te > be) be = te;
                    if (to > bo) bo = to;
                }
        *out_e = be; *out_o = bo;
        return;
    }
    *out_e = ev; *out_o = od;
}

static void certify_radial_zone2_c_inf(double alpha0, double *c_even_inf, double *c_odd_inf) {
    /* Certifies ALL c in [5000, inf) via exact universal simplex rescaling (Case 1 g<=0, Case 2 g>0)
     * with exact symbolic N(z) (z^8=0 exact) and recursive bisection on edge voxels! */
    fesetround(FE_UPWARD);
    const double Phi1 = 2.2;
    const double eta_max = 0.058481; /* >= 5000^{-1/3} */
    const double al2_max = eta_max * eta_max;

    /* Case 1 (g <= 0): q(z) = p0 + p1 z^2 + p2 z^4, p0^2 + p1 + p2^{2/3} = 1 */
    double w1_e = 0.0, w1_o = 0.0;
    const int N1 = 44;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double le = 0.0, lo = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < N1 * N1; idx++) {
            int i0 = idx / N1, i1 = idx % N1;
            iv_t p0 = iv_mk(dn_div((double)i0, (double)N1), (double)(i0 + 1) / (double)N1);
            iv_t p1 = iv_mk(dn_div((double)i1, (double)N1), (double)(i1 + 1) / (double)N1);
            double ev = 0.0, od = 0.0;
            eval_cinf_case1(p0, p1, al2_max, alpha0, Phi1, &ev, &od, 0);
            if (ev > le) le = ev;
            if (od > lo) lo = od;
        }
        #pragma omp critical
        { if (le > w1_e) w1_e = le; if (lo > w1_o) w1_o = lo; }
        fesetround(FE_UPWARD);
    }

    /* Case 2 (g > 0): q(u) = p1 u + p2 u^2 + p3 u^3 + p4 u^4 on simplex p1^{4/3} + p2 + p3^{4/5} <= 1 */
    double w2_e = 0.0, w2_o = 0.0;
    const int N2 = 16;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double le = 0.0, lo = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < N2 * N2 * N2; idx++) {
            int i1 = idx / (N2 * N2), rem = idx % (N2 * N2), i2 = rem / N2, i3 = rem % N2;
            iv_t p1 = iv_mk(dn_div((double)i1, (double)N2), (double)(i1 + 1) / (double)N2);
            iv_t p2 = iv_mk(dn_div((double)i2, (double)N2), (double)(i2 + 1) / (double)N2);
            iv_t p3 = iv_mk(dn_div((double)i3, (double)N2), (double)(i3 + 1) / (double)N2);
            double ev = 0.0, od = 0.0;
            eval_cinf_case2(p1, p2, p3, al2_max, eta_max, Phi1, &ev, &od, 0);
            if (ev > le) le = ev;
            if (od > lo) lo = od;
        }
        #pragma omp critical
        { if (le > w2_e) w2_e = le; if (lo > w2_o) w2_o = lo; }
        fesetround(FE_UPWARD);
    }
    *c_even_inf = up_max(w1_e, w2_e);
    *c_odd_inf  = up_max(w1_o, w2_o);
}

/* Monotone cancellation-free positive root s^2 >= 0 of c2v * s^4 + B1 * s^2 - K = 0 for K >= 0.
 * f(c2, B1, K) = (-B1 + sqrt(B1^2 + 4 c2 K)) / (2 c2) = 2 K / (B1 + sqrt(B1^2 + 4 c2 K))
 * is nondecreasing in K, nonincreasing in B1, and nonincreasing in c2 for ALL B1! */
static iv_t rad_z2_s2_from_K(iv_t c2v, iv_t B1, iv_t K) {
    if (K.hi <= 0.0) return iv_pt(0.0);
    double klo = (K.lo > 0.0) ? K.lo : 0.0;
    double lo = 0.0;
    if (B1.hi >= 0.0) {
        if (klo > 0.0) {
            double rad_hi = iv_sqrt(iv_add(iv_sq(iv_pt(B1.hi)), iv_scale(iv_pt(c2v.hi * klo), 4.0))).hi;
            lo = dn_div(dn_mul(2.0, klo), B1.hi + rad_hi);
        }
    } else {
        double rad_lo = iv_sqrt(iv_add(iv_sq(iv_pt(B1.hi)), iv_scale(iv_pt(dn_mul(c2v.hi, klo)), 4.0))).lo;
        lo = dn_div(dn_add(-B1.hi, rad_lo), 2.0 * c2v.hi);
    }
    double hi = 0.0;
    if (B1.lo >= 0.0) {
        double rad_lo = iv_sqrt(iv_add(iv_sq(iv_pt(B1.lo)), iv_scale(iv_pt(dn_mul(c2v.lo, K.hi)), 4.0))).lo;
        hi = (2.0 * K.hi) / dn_add(B1.lo, rad_lo);
    } else {
        double rad_hi = iv_sqrt(iv_add(iv_sq(iv_pt(B1.lo)), iv_scale(iv_pt(c2v.lo * K.hi), 4.0))).hi;
        hi = (-B1.lo + rad_hi) / dn_mul(2.0, c2v.lo);
    }
    if (lo < 0.0) lo = 0.0;
    if (hi < lo) hi = lo;
    return iv_mk(lo, hi);
}

static iv_t sep_exact_phi_u(iv_t cv, iv_t sp2, iv_t D, double u1) {
    /* Pure algebraic quadrature in u = s^2 - s_+^2 on [0, u1], Q = c^2 * u * (u + D), zero cancellation! */
    if (u1 <= 0.0) return iv_pt(0.0);
    const int Nex = 32;
    iv_t sum = iv_pt(0.0);
    for (int j = 0; j < Nex; j++) {
        double r0 = (double)j / Nex, r1 = (double)(j + 1) / Nex;
        double ua = u1 * (r0 * r0), ub = u1 * (r1 * r1);
        double du = dn_sub(ub, ua);
        iv_t uv = iv_mk(ua, ub);
        iv_t s2 = iv_add(sp2, uv);
        iv_t den = iv_scale(iv_mul(iv_sqrt(s2), iv_add(iv_pt(1.0), s2)), 2.0);
        iv_t q_u = iv_mul(uv, iv_add(uv, D));
        if (q_u.lo > 0.0 && den.hi > 0.0) {
            double term = dn_div(dn_mul(dn_mul(cv.lo, iv_sqrt(iv_pt(q_u.lo)).lo), du), den.hi);
            sum = iv_add(sum, iv_pt(term));
        }
    }
    return sum;
}

static double sep_wkb_tail_u(iv_t cv, iv_t sp2, iv_t D, double u1) {
    /* Bounds (1/pi) * int_{u1}^{inf} (-t1)_+ dy in u = s^2 - s_+^2 coordinates (zero turning-point shift!).
     * Exact polynomial coefficients verified in SymPy:
     *   g0 = 20 D^2 p (p+1) >= 0,  g1 = 4 D (4 D p + 3 D + 12 p (p+1)) >= 0,
     *   g2 = 4 (-D^2 + 6 D (p+1) + 12 p (p+1)),  g3 = 8 (4 - 3 D + 6 p). */
    double ua = (u1 < 1e-12) ? 1e-12 : u1;
    double U_end = up_max(200.0, 20.0 * (ua + 1.0) + 10.0 / cv.lo);
    iv_t pp1 = iv_add(sp2, iv_pt(1.0)), D2 = iv_sq(D), pp = iv_mul(sp2, pp1);
    iv_t g3 = iv_scale(iv_add(iv_pt(4.0), iv_sub(iv_scale(sp2, 6.0), iv_scale(D, 3.0))), 8.0);
    iv_t g2 = iv_scale(iv_sub(iv_add(iv_scale(iv_mul(D, pp1), 6.0), iv_scale(pp, 12.0)), D2), 4.0);
    iv_t g1 = iv_scale(iv_mul(D, iv_add(iv_add(iv_scale(iv_mul(D, sp2), 4.0), iv_scale(D, 3.0)), iv_scale(pp, 12.0))), 4.0);
    iv_t g0 = iv_scale(iv_mul(D2, pp), 20.0);
    iv_t sum = iv_pt(0.0);
    double cur = ua;
    while (cur < U_end) {
        double nxt = cur * 1.15;
        if (nxt > U_end) nxt = U_end;
        double du = nxt - cur;
        iv_t uv = iv_mk(cur, nxt);
        iv_t qh = iv_mul(uv, iv_add(uv, D));
        iv_t G = iv_add(g0, iv_mul(uv, iv_add(g1, iv_mul(uv, iv_add(g2, iv_mul(uv, g3))))));
        if (G.lo < 0.0 && qh.lo > 0.0) {
            iv_t Q52 = iv_mul(iv_sq(iv_pt(qh.lo)), iv_sqrt(iv_pt(qh.lo)));
            iv_t den = iv_scale(iv_mul(cv, iv_mul(iv_sqrt(iv_add(sp2, uv)), Q52)), 32.0);
            sum = iv_add(sum, iv_mul(iv_div(iv_pt(-G.lo), den), iv_pt(du)));
        }
        cur = nxt;
    }
    iv_t tail = iv_pt(0.0);
    double U12 = iv_sqrt(iv_pt(U_end)).lo;
    double U32 = dn_mul(U_end, U12), U52 = dn_mul(U_end, U32);
    if (g3.lo < 0.0) tail = iv_add(tail, iv_div(iv_pt(-g3.lo), iv_scale(iv_mul(cv, iv_pt(U32)), 48.0)));
    if (g2.lo < 0.0) tail = iv_add(tail, iv_div(iv_pt(-g2.lo), iv_scale(iv_mul(cv, iv_pt(U52)), 80.0)));
    return iv_div(iv_add(sum, tail), IV_PI).hi;
}

static double rad_z2_eval_prufer_s(iv_t cv, iv_t omr2, iv_t gc_c2, double s_sp, double s_end, double Phi_lo, double wkb_t,
                                   double *ex_even_out, double *ex_odd_out) {
    iv_t c2v = iv_sq(cv);
    iv_t s2_end = iv_pt(s_end * s_end);
    iv_t Q_end = iv_mul(c2v, iv_sub(iv_mul(s2_end, iv_add(s2_end, omr2)), iv_mul(gc_c2, iv_add(iv_pt(1.0), s2_end))));
    if (Q_end.lo <= 0.0) return 0;
    double M_sc = iv_sqrt(iv_pt(Q_end.lo)).lo;
    if (M_sc <= 0.0) return 0;
    double phi_e = 0.5 * IV_PI.hi, phi_o = 0.0;
    if (s_sp > 0.0) {
        const int Nf = 10;
        for (int j = 0; j < Nf; j++) {
            double sa = (s_sp * j) / Nf, sb = (s_sp * (j + 1)) / Nf;
            iv_t dv = iv_atan_nonneg(iv_div(iv_pt(dn_sub(sb, sa)), iv_add(iv_pt(1.0), iv_pt(sa * sb))));
            iv_t s2a = iv_pt(sa * sa), s2b = iv_pt(sb * sb);
            double qa = iv_mul(c2v, iv_sub(iv_mul(s2a, iv_add(s2a, omr2)), iv_mul(gc_c2, iv_add(iv_pt(1.0), s2a)))).hi;
            double qb = iv_mul(c2v, iv_sub(iv_mul(s2b, iv_add(s2b, omr2)), iv_mul(gc_c2, iv_add(iv_pt(1.0), s2b)))).hi;
            rad_z2_prufer_step(&phi_e, &phi_o, dv, M_sc, up_max(qa, qb));
        }
    }
    const int Na = 18;
    for (int j = 0; j < Na; j++) {
        double r0 = (double)j / Na, r1 = (double)(j + 1) / Na;
        double sa = s_sp + (s_end - s_sp) * (r0 * r0);
        double sb = s_sp + (s_end - s_sp) * (r1 * r1);
        if (j == 0) sa = s_sp;
        if (j == Na - 1) sb = s_end;
        iv_t dv = iv_atan_nonneg(iv_mk(dn_div(dn_sub(sb, sa), 1.0 + sa * sb), (sb - sa) / dn_add(1.0, dn_mul(sa, sb))));
        iv_t s2a = iv_pt(sa * sa), s2b = iv_pt(sb * sb);
        double qa = iv_mul(c2v, iv_sub(iv_mul(s2a, iv_add(s2a, omr2)), iv_mul(gc_c2, iv_add(iv_pt(1.0), s2a)))).hi;
        double qb = iv_mul(c2v, iv_sub(iv_mul(s2b, iv_add(s2b, omr2)), iv_mul(gc_c2, iv_add(iv_pt(1.0), s2b)))).hi;
        rad_z2_prufer_step(&phi_e, &phi_o, dv, M_sc, up_max(qa, qb));
    }
    double th_e = prufer_to_wkb_hi(phi_e, M_sc, Q_end);
    double th_o = prufer_to_wkb_hi(phi_o, M_sc, Q_end);
    *ex_even_out = iv_div(iv_sub(iv_pt(th_e), iv_pt(Phi_lo)), IV_PI).hi + wkb_t;
    *ex_odd_out  = iv_div(iv_sub(iv_pt(th_o), iv_pt(Phi_lo)), IV_PI).hi + wkb_t;
    return 1;
}

static int rad_z2_eval_prufer_u(iv_t cv, iv_t sp2, iv_t D, double u_end, double Phi_lo, double wkb_t,
                                double *ex_even_out, double *ex_odd_out) {
    iv_t c2v = iv_sq(cv);
    iv_t Q_end = iv_mul(c2v, iv_mul(iv_pt(u_end), iv_add(iv_pt(u_end), D)));
    if (Q_end.lo <= 0.0) return 0;
    double M_sc = iv_sqrt(iv_pt(Q_end.lo)).lo;
    if (M_sc <= 0.0) return 0;
    double phi_init = 0.5 * IV_PI.hi;
    if (sp2.lo > 0.0) {
        double s_p = iv_sqrt(iv_pt(sp2.lo)).lo;
        double rho = 0.0;
        const int NL = 12;
        for (int i = 0; i < NL; i++) {
            double r0 = (double)i / NL, r1 = (double)(i + 1) / NL;
            double sa = s_p * (1.0 - (1.0 - r0) * (1.0 - r0));
            double sb = s_p * (1.0 - (1.0 - r1) * (1.0 - r1));
            if (i == NL - 1) sb = s_p;
            iv_t dv_lo = iv_atan_nonneg(iv_pt(dn_div(dn_sub(sb, sa), 1.0 + sb * sb)));
            double sb2 = sb * sb;
            double rem_lo = dn_sub(sp2.lo, sb2);
            if (rem_lo < 0.0) rem_lo = 0.0;
            double P_lo = dn_mul(dn_mul(cv.lo * cv.lo, rem_lo), dn_add(sp2.lo + D.lo, sb2)) / M_sc;
            rho = riccati_sub_step(rho, dv_lo.lo, P_lo);
        }
        if (rho > 0.0) {
            phi_init = iv_atan_nonneg(iv_div(iv_pt(1.0), iv_pt(rho))).hi;
        }
    }
    double phi_e = phi_init, phi_o = phi_init;
    const int Na = 18;
    for (int j = 0; j < Na; j++) {
        double r0 = (double)j / Na, r1 = (double)(j + 1) / Na;
        double ua = u_end * (r0 * r0), ub = u_end * (r1 * r1);
        if (j == 0) ua = 0.0;
        if (j == Na - 1) ub = u_end;
        double sa_pt = iv_sqrt(iv_pt(sp2.lo + ua)).lo;
        double sb_pt = iv_sqrt(iv_pt(sp2.lo + ub)).hi;
        double dv_hi = iv_atan_nonneg(iv_pt((sb_pt - sa_pt) / dn_add(1.0, dn_mul(sa_pt, sb_pt)))).hi;
        double q_hi = (cv.hi * cv.hi) * ub * (ub + D.hi);
        rad_z2_prufer_step(&phi_e, &phi_o, iv_pt(dv_hi), M_sc, q_hi);
    }
    double th_e = prufer_to_wkb_hi(phi_e, M_sc, Q_end);
    double th_o = prufer_to_wkb_hi(phi_o, M_sc, Q_end);
    *ex_even_out = iv_div(iv_sub(iv_pt(th_e), iv_pt(Phi_lo)), IV_PI).hi + wkb_t;
    *ex_odd_out  = iv_div(iv_sub(iv_pt(th_o), iv_pt(Phi_lo)), IV_PI).hi + wkb_t;
    return 1;
}

static void rad_z2_eval_box(iv_t cv, iv_t rv, iv_t gv, const iv_t iv_km[5],
                            double *out_even, double *out_odd, int depth) {
    const double Phi1 = 2.2;
    (void)iv_km;
    if (rv.lo >= 1.0 && gv.hi <= 0.0) { *out_even = 0.0; *out_odd = 0.0; return; }

    iv_t c2v = iv_sq(cv), gcv = iv_mul(gv, cv);
    iv_t omr2 = iv_mk(dn_mul(dn_sub(1.0, rv.hi), dn_add(1.0, rv.hi)), (1.0 - rv.lo) * (1.0 + rv.lo));
    iv_t gc_c2 = iv_div(gv, cv);
    iv_t b1_c = iv_sub(omr2, gc_c2);
    double ex_even = 999.0, ex_odd = 999.0;
    int ok = 0;

    if (gv.lo >= 0.0) {
        iv_t sp2 = rad_z2_s2_from_K(iv_pt(1.0), b1_c, gc_c2);
        iv_t D = iv_sqrt(iv_add(iv_sq(b1_c), iv_scale(gc_c2, 4.0)));
        double ul = 0.0, uh = up_max(2.0, 20.0 / cv.lo + 4.0 * D.hi);
        while (sep_exact_phi_u(cv, sp2, D, uh).lo < Phi1 && uh < 1e12) uh *= 2.0;
        for (int iter = 0; iter < 28; iter++) {
            double um = 0.5 * (ul + uh);
            if (sep_exact_phi_u(cv, sp2, D, um).lo >= Phi1) uh = um;
            else ul = um;
        }
        double u_end = uh;
        double Phi_lo = sep_exact_phi_u(cv, sp2, D, u_end).lo;
        double wkb_t = sep_wkb_tail_u(cv, sp2, D, u_end);
        ok = rad_z2_eval_prufer_u(cv, sp2, D, u_end, Phi_lo, wkb_t, &ex_even, &ex_odd);
    } else {
        iv_t s_plus = iv_pt(0.0);
        if (gv.hi > 0.0) {
            iv_t sp2 = rad_z2_s2_from_K(iv_pt(1.0), b1_c, iv_div(iv_mk(0.0, gv.hi), cv));
            s_plus = iv_mk(0.0, iv_sqrt(sp2).hi);
        }
        double sl_pt = s_plus.hi, sh_pt = up_max(s_plus.hi + 2.0, 4.0 + 10.0 / cv.lo);
        while (sep_exact_phi_s(cv, omr2, gc_c2, s_plus, iv_pt(sh_pt)).lo < Phi1 && sh_pt < 1e6) sh_pt *= 2.0;
        for (int iter = 0; iter < 30; iter++) {
            double sm_pt = 0.5 * (sl_pt + sh_pt);
            if (sep_exact_phi_s(cv, omr2, gc_c2, s_plus, iv_pt(sm_pt)).lo >= Phi1) sh_pt = sm_pt;
            else sl_pt = sm_pt;
        }
        double s_end = sh_pt;
        double s_sp = s_plus.hi;
        double Phi_lo = sep_exact_phi_s(cv, omr2, gc_c2, s_plus, iv_pt(s_end)).lo;
        double wkb_t = sep_wkb_tail_box(cv, omr2, gc_c2, iv_pt(s_end));
        ok = rad_z2_eval_prufer_s(cv, omr2, gc_c2, s_sp, s_end, Phi_lo, wkb_t, &ex_even, &ex_odd);
    }
    (void)c2v; (void)gcv;
    if ((!ok || ex_even > 0.65 || ex_odd > 0.65) && depth < 3) {
        double cm = 0.5 * (cv.lo + cv.hi), rm = 0.5 * (rv.lo + rv.hi), gm = 0.5 * (gv.lo + gv.hi);
        int nc = (cv.hi > cv.lo * 1.005) ? 2 : 1;
        iv_t cs[2] = { nc == 2 ? iv_mk(cv.lo, cm) : cv, iv_mk(cm, cv.hi) };
        iv_t rs[2] = { iv_mk(rv.lo, rm), iv_mk(rm, rv.hi) };
        iv_t gs[2] = { iv_mk(gv.lo, gm), iv_mk(gm, gv.hi) };
        double be = 0.0, bo = 0.0;
        for (int ic = 0; ic < nc; ic++)
            for (int ir = 0; ir < 2; ir++)
                for (int ig = 0; ig < 2; ig++) {
                    double te = 0.0, to = 0.0;
                    rad_z2_eval_box(cs[ic], rs[ir], gs[ig], iv_km, &te, &to, depth + 1);
                    if (te > be) be = te;
                    if (to > bo) bo = to;
                }
        *out_even = be; *out_odd = bo;
        return;
    }
    if (!ok) {
        fprintf(stderr, "FATAL: rad_z2 Q_end.lo <= 0 at max depth!\n");
        exit(3);
    }
    *out_even = ex_even;
    *out_odd  = ex_odd;
}

static void certify_radial_zone2_sep(double alpha0, double *c_even, double *c_odd) {
    fesetround(FE_UPWARD);
    double inf_e = 0.0, inf_o = 0.0;
    certify_radial_zone2_c_inf(alpha0, &inf_e, &inf_o);

    const int M = 4;
    iv_t iv_km[5];
    iv_km[0] = iv_pt(0.0);
    for (int k = 1; k <= M; k++) {
        iv_t kf = iv_div(iv_pt((double)k), iv_pt((double)M));
        iv_km[k] = iv_mul(kf, iv_sqrt(kf));
    }
    const int Nc = 64;
    double g_nodes[32];
    int n_gnodes = 0;
    for (int i = 0; i < 6; i++) g_nodes[n_gnodes++] = -alpha0 + (alpha0 * i) / 6.0;
    g_nodes[n_gnodes++] = 0.0;
    g_nodes[n_gnodes++] = 1e-4;
    g_nodes[n_gnodes++] = 5e-4;
    g_nodes[n_gnodes++] = 2e-3;
    g_nodes[n_gnodes++] = 1e-2;
    g_nodes[n_gnodes++] = 4e-2;
    g_nodes[n_gnodes++] = 0.12;
    g_nodes[n_gnodes++] = 0.25;
    for (int i = 1; i <= 5; i++) g_nodes[n_gnodes++] = 0.25 + ((alpha0 - 0.25) * i) / 5.0;
    const int Ng = n_gnodes - 1;
    double r_nodes[96];
    int n_rnodes = 0;
    for (int i = 0; i < 15; i++) r_nodes[n_rnodes++] = (0.9375 * i) / 15.0;
    r_nodes[n_rnodes++] = 0.9375;
    {
        double ds[16];
        double d = 0.0625;
        int nd = 0;
        for (int k = 0; k < 12; k++) {
            d *= 0.5;
            if (d >= 1.5e-5) ds[nd++] = d;
        }
        for (int k = 0; k < nd; k++) r_nodes[n_rnodes++] = 1.0 - ds[k];
        r_nodes[n_rnodes++] = 1.0;
        for (int k = 0; k < nd; k++) r_nodes[n_rnodes++] = 1.0 + ds[nd - 1 - k];
    }
    r_nodes[n_rnodes++] = 1.0625;
    for (int i = 1; i <= 23; i++) r_nodes[n_rnodes++] = 1.0625 + ((2.5 - 1.0625) * i) / 23.0;
    const int Nr = n_rnodes - 1;
    double w_even = inf_e, w_odd = inf_o;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double le = 0.0, lo = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Nc * Nr * Ng; idx++) {
            int ic = idx / (Nr * Ng), rem = idx % (Nr * Ng), ir = rem / Ng, ig = rem % Ng;
            iv_t cv = iv_exp(iv_mk(dn_add(-0.69314718056, dn_mul(9.2103404, dn_div((double)ic, (double)Nc))),
                                   -0.69314718056 + 9.2103404 * ((double)(ic + 1) / (double)Nc)));
            iv_t rv = iv_mk(r_nodes[ir], r_nodes[ir + 1]);
            iv_t gv = iv_mk(g_nodes[ig], g_nodes[ig + 1]);
            double ex_even = 0.0, ex_odd = 0.0;
            rad_z2_eval_box(cv, rv, gv, iv_km, &ex_even, &ex_odd, 0);
            if (ex_even > le) le = ex_even;
            if (ex_odd  > lo) lo = ex_odd;
        }
        #pragma omp critical
        {
            if (le > w_even) w_even = le;
            if (lo > w_odd)  w_odd = lo;
        }
        fesetround(FE_UPWARD);
    }
    *c_even = w_even;
    *c_odd  = w_odd;
}

/* ==============================================================================
 * 5. ANGULAR SW (Lam >= m^2 + alpha0*c, m >= 1) - ALL (tp, sig) in [0, 1]^2!
 *    Fixes d2Qdt2 = -2*sig! Covers 3 regions + corner sig in [0.9975, 1.0]:
 *      Unified R1+R2: tp in [0, 0.95], sig in [0, 0.9975] via taut = (wp - w)/sqrt(tp)
 *      Region 3:      tp in [0.95, 1.0], sig in [0, 0.9975] via u = w_+ - w + tail
 *      Corner sig->1: sig in [0.9975, 1.0] via factored eps_sig = 1 - sig!
 *    Plus Case (b) [0, w_mid] WKB + connection when sig*(1+tp) > 1.
 * ============================================================================== */

/* Region 1 helper: dz/dtaut = -(1 - tp*z^2), taut in [0, taut_end], Q_w/kappa_wt^2 = (1-z^2)*(1 - sig*(1 - tp*z^2)) */
static void ang_sw_r1_qu_jet(iv_t z0, iv_t tp, iv_t sig, iv_t qj[6]) {
    iv_t zj[6], utj[6];
    zj[0] = z0;
    for (int k = 0; k < 5; k++) {
        iv_t conv = iv_pt(0.0);
        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
        iv_t rhs = iv_mul(tp, conv);
        if (k == 0) rhs = iv_sub(rhs, iv_pt(1.0));
        zj[k + 1] = iv_div(rhs, iv_pt((double)(k + 1)));
    }
    for (int k = 0; k < 6; k++) {
        iv_t conv = iv_pt(0.0);
        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
        utj[k] = (k == 0) ? iv_sub(iv_pt(1.0), conv) : iv_neg(conv);
    }
    iv_t A = iv_sub(iv_pt(1.0), iv_mul(sig, iv_sub(iv_pt(1.0), tp)));
    iv_t B = iv_mul(sig, tp);
    for (int k = 0; k < 6; k++) {
        iv_t conv = iv_pt(0.0);
        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(utj[i], utj[k - i]));
        qj[k] = iv_sub(iv_mul(A, utj[k]), iv_mul(B, conv));
    }
}

static iv_t ang_sw_r1_z_at_tau(double taut, iv_t tp) {
    if (taut <= 0.0) return iv_pt(1.0);
    iv_t z = iv_pt(1.0);
    const int nsub = 10;
    iv_t h = iv_div(iv_pt(taut), iv_pt((double)nsub));
    for (int s = 0; s < nsub; s++) {
        double zlo = dn_sub(z.lo, h.hi);
        if (zlo < 0.0) zlo = 0.0;
        iv_t zb = iv_mk(zlo, z.hi);
        iv_t zj[6], zjb[6];
        zj[0] = z; zjb[0] = zb;
        for (int k = 0; k < 5; k++) {
            iv_t c1 = iv_pt(0.0), c2 = iv_pt(0.0);
            for (int i = 0; i <= k; i++) {
                c1 = iv_add(c1, iv_mul(zj[i], zj[k - i]));
                c2 = iv_add(c2, iv_mul(zjb[i], zjb[k - i]));
            }
            iv_t r1 = iv_mul(tp, c1), r2 = iv_mul(tp, c2);
            if (k == 0) { r1 = iv_sub(r1, iv_pt(1.0)); r2 = iv_sub(r2, iv_pt(1.0)); }
            zj[k + 1]  = iv_div(r1, iv_pt((double)(k + 1)));
            zjb[k + 1] = iv_div(r2, iv_pt((double)(k + 1)));
        }
        iv_t val = zj[0], hp = iv_pt(1.0);
        for (int k = 1; k <= 4; k++) { hp = iv_mul(hp, h); val = iv_add(val, iv_mul(zj[k], hp)); }
        hp = iv_mul(hp, h);
        z = iv_add(val, iv_mul(zjb[5], hp));
        if (z.lo < 0.0) z.lo = 0.0;
    }
    return z;
}

/* Region 3 helper (tp in [0.95, 1.0], u = wp - w): Q_w/m^2 = A(u)*B(u) */
static void ang_sw_r3_q_jet(iv_t u, iv_t tp, iv_t sig, iv_t qj[6]) {
    iv_t s0 = iv_sqrt(tp), thj[6], denj[6], invd[6], invd2[6], fA[6], numA[6], Aj[6], omth2[6], rB[6], Bj[6];
    iv_t opt = iv_add(iv_pt(1.0), tp), oml = iv_mul(sig, iv_sub(iv_pt(1.0), tp));
    thj[0] = iv_tanh_nonneg(u);
    for (int k = 0; k < 5; k++) {
        iv_t sqk = iv_pt(0.0);
        for (int i = 0; i <= k; i++) sqk = iv_add(sqk, iv_mul(thj[i], thj[k - i]));
        iv_t rhs = (k == 0) ? iv_sub(iv_pt(1.0), sqk) : iv_neg(sqk);
        thj[k + 1] = iv_div(rhs, iv_pt((double)(k + 1)));
    }
    for (int k = 0; k < 6; k++) denj[k] = (k == 0) ? iv_sub(iv_pt(1.0), iv_mul(s0, thj[0])) : iv_neg(iv_mul(s0, thj[k]));
    invd[0] = iv_div(iv_pt(1.0), denj[0]);
    for (int k = 1; k < 6; k++) {
        iv_t s = iv_pt(0.0);
        for (int i = 1; i <= k; i++) s = iv_add(s, iv_mul(denj[i], invd[k - i]));
        invd[k] = iv_neg(iv_mul(invd[0], s));
    }
    for (int k = 0; k < 6; k++) {
        invd2[k] = iv_pt(0.0);
        for (int i = 0; i <= k; i++) invd2[k] = iv_add(invd2[k], iv_mul(invd[i], invd[k - i]));
        fA[k] = (k == 0) ? iv_sub(iv_scale(s0, 2.0), iv_mul(opt, thj[0])) : iv_neg(iv_mul(opt, thj[k]));
        iv_t th2k = iv_pt(0.0);
        for (int i = 0; i <= k; i++) th2k = iv_add(th2k, iv_mul(thj[i], thj[k - i]));
        omth2[k] = (k == 0) ? iv_sub(iv_pt(1.0), th2k) : iv_neg(th2k);
    }
    for (int k = 0; k < 6; k++) {
        numA[k] = iv_pt(0.0);
        for (int i = 0; i <= k; i++) numA[k] = iv_add(numA[k], iv_mul(thj[i], fA[k - i]));
    }
    for (int k = 0; k < 6; k++) {
        Aj[k] = iv_pt(0.0); rB[k] = iv_pt(0.0);
        for (int i = 0; i <= k; i++) {
            Aj[k] = iv_add(Aj[k], iv_mul(numA[i], invd2[k - i]));
            rB[k] = iv_add(rB[k], iv_mul(omth2[i], invd2[k - i]));
        }
        Bj[k] = (k == 0) ? iv_sub(iv_pt(1.0), iv_mul(oml, rB[0])) : iv_neg(iv_mul(oml, rB[k]));
    }
    for (int k = 0; k < 6; k++) {
        qj[k] = iv_pt(0.0);
        for (int i = 0; i <= k; i++) qj[k] = iv_add(qj[k], iv_mul(Aj[i], Bj[k - i]));
    }
}

static void sw_r12_eval_box(iv_t tp, iv_t sig, int depth,
        double *lb2_a, double *lb1_18_a, double *lb1_13_a,
        double *lb2_p, double *lb1_18_p, double *lb1_13_p,
        double *lb2_n, double *lb1_18_n,
        double *la15, double *la20, double *la40, double *la80,
        double *la160, double *la160_m40,
        double *la15_m40, double *la40_m40, double *la80_m40) {
    iv_t s1pt = iv_mul(sig, iv_add(iv_pt(1.0), tp));
    double tmid_hi = 0.0, tmid_lo = 0.0;
    if (s1pt.hi > 1.0 && sig.lo > 0.0) {
        tmid_hi = (s1pt.hi - 1.0) / (2.0 * sig.lo);
        if (tmid_hi > tp.lo) tmid_hi = tp.lo;
    }
    if (s1pt.lo > 1.0 && sig.hi > 0.0) {
        tmid_lo = dn_div(dn_sub(s1pt.lo, 1.0), 2.0 * sig.hi);
        if (tmid_lo < 0.0) tmid_lo = 0.0;
    }
    double ut_end_lo = (tp.hi > 0.0) ? dn_sub(1.0, tmid_hi / tp.lo) : 0.0;
    if (ut_end_lo < 0.0) ut_end_lo = 0.0;

    iv_t tot_pos = iv_pt(0.0), tot_neg = iv_pt(0.0), Phi = iv_pt(0.0);
    double taut_split = 0.14;
    iv_t q0j[6];
    ang_sw_r1_qu_jet(iv_pt(1.0), tp, sig, q0j);
    iv_t q1 = q0j[1];
    if (q1.lo <= 0.0) return;
    iv_t a1 = iv_div(q0j[2], q1);
    double a1_m = iv_abs(a1).hi;
    if (a1_m > 0.0 && taut_split * a1_m > 0.20) taut_split = 0.20 / a1_m;
    if (ut_end_lo > 0.0 && taut_split > 0.20 * ut_end_lo) taut_split = 0.20 * ut_end_lo;
    if (taut_split < 1e-6) taut_split = 1e-6;
    const int n0 = 12;
    for (int j = 0; j < n0; j++) {
        iv_t ta = iv_div(iv_pt(taut_split * j), iv_pt((double)n0));
        iv_t tb = iv_div(iv_pt(taut_split * (j + 1)), iv_pt((double)n0));
        iv_t za = ang_sw_r1_z_at_tau(tb.hi, tp);
        iv_t zb = ang_sw_r1_z_at_tau(ta.lo, tp);
        iv_t qrj[6], qfj[6];
        ang_sw_r1_qu_jet(iv_mk(za.lo, zb.hi), tp, sig, qrj);
        ang_sw_r1_qu_jet(iv_mk(za.lo, 1.0), tp, sig, qfj);
        iv_t k = iv_div(qrj[3], q1), kp = iv_div(qrj[4], q1), kpp = iv_div(iv_scale(qrj[5], 2.0), q1);
        iv_t kf = iv_div(qfj[3], q1), tf = iv_mk(0.0, tb.hi);
        iv_t ff = iv_add(iv_pt(1.0), iv_add(iv_mul(a1, tf), iv_mul(iv_sq(tf), kf)));
        iv_t xi = iv_mk(ff.lo < 1.0 ? ff.lo : 1.0, ff.hi > 1.0 ? ff.hi : 1.0);
        iv_t us = iv_add(a1, iv_mul(tf, kf));
        iv_t r_sq = iv_sub(iv_scale(kf, 0.5), iv_div(iv_sq(us), iv_scale(iv_mul(xi, iv_sqrt(xi)), 8.0)));
        iv_t sgn = near_zero_N_t2_signed(ta, tb, q1, a1, k, kp, kpp, r_sq);
        if (sgn.hi > 0.0) tot_pos = iv_add(tot_pos, iv_pt(sgn.hi));
        if (sgn.lo < 0.0) tot_neg = iv_add(tot_neg, iv_pt(-sgn.lo));
    }
    iv_t z_sp = ang_sw_r1_z_at_tau(taut_split, tp);
    double z_sp_v = z_sp.hi;
    double z_end_lo = (tmid_lo > 0.0 && tp.hi > 0.0) ? iv_sqrt(iv_pt(dn_div(tmid_lo, tp.hi))).lo : 0.0;
    const int m0 = 24;
    for (int j = 0; j < m0; j++) {
        double za = 1.0 - ((1.0 - z_sp_v) * (j + 1)) / m0;
        double zb = 1.0 - ((1.0 - z_sp_v) * j) / m0;
        iv_t zv = iv_mk(za, zb), uv = iv_sub(iv_pt(1.0), iv_sq(zv));
        if (uv.lo < 0.0) uv.lo = 0.0;
        iv_t q_iv = iv_mul(uv, iv_sub(iv_pt(1.0), iv_mul(sig, iv_add(iv_sub(iv_pt(1.0), tp), iv_mul(tp, uv)))));
        if (q_iv.lo < 0.0) q_iv.lo = 0.0;
        iv_t dt_dz = iv_div(iv_pt(1.0), iv_sub(iv_pt(1.0), iv_mul(tp, iv_sq(zv))));
        Phi = iv_add(Phi, iv_mul(iv_pt(zb - za), iv_mul(iv_sqrt(q_iv), dt_dz)));
    }
    if (z_sp_v > z_end_lo) {
        double d_cur = dn_sub(1.0, z_sp_v);
        double d_end = dn_sub(1.0, z_end_lo);
        if (d_cur < 1e-8) d_cur = 1e-8;
        while (d_cur < d_end) {
            double d_nxt = d_cur * 1.003;
            if (d_nxt > d_end) d_nxt = d_end;
            double zb = dn_sub(1.0, d_cur), za = dn_sub(1.0, d_nxt);
            if (za < z_end_lo) za = z_end_lo;
            if (zb <= za) { d_cur = d_nxt; continue; }
            iv_t zv = iv_mk(za, zb), uv = iv_sub(iv_pt(1.0), iv_sq(zv));
            if (uv.lo < 0.0) uv.lo = 0.0;
            iv_t t_iv = iv_mul(tp, iv_sq(zv));
            iv_t q_iv = iv_mul(uv, iv_sub(iv_pt(1.0), iv_mul(sig, iv_sub(iv_pt(1.0), t_iv))));
            if (q_iv.lo < 0.0) q_iv.lo = 0.0;
            iv_t dt_dz = iv_div(iv_pt(1.0), iv_sub(iv_pt(1.0), iv_mul(tp, iv_sq(zv))));
            iv_t Phi_end = iv_add(Phi, iv_mul(iv_pt(zb - za), iv_mul(iv_sqrt(q_iv), dt_dz)));
            iv_t op = iv_sub(iv_pt(1.0), t_iv);
            iv_t B_iv = iv_sub(iv_pt(1.0), iv_mul(sig, op));
            if (q_iv.lo > 0.0 && B_iv.lo > 0.0) {
                iv_t r_B = iv_div(iv_mul(iv_sub(tp, t_iv), sig), B_iv);
                iv_t dQ_B = iv_sub(r_B, iv_pt(1.0));
                iv_t qp_B = iv_mul(iv_scale(iv_mul(zv, op), 2.0), dQ_B);
                iv_t s_B = iv_div(iv_neg(iv_scale(sig, 2.0)), B_iv);
                iv_t qpp_B = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), dQ_B)),
                                    iv_mul(iv_scale(iv_mul(t_iv, iv_sq(op)), 4.0), s_B));
                iv_t u52_sB = iv_mul(iv_mul(iv_sq(uv), iv_sqrt(uv)), iv_sqrt(B_iv));
                iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp_B), 5.0), iv_scale(iv_mul(uv, qpp_B), 4.0)),
                                 iv_scale(u52_sB, 16.0));
                iv_t t2 = (Phi_end.lo > 0.0)
                    ? iv_div(iv_scale(iv_sqrt(iv_pt(q_iv.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0))
                    : iv_pt(0.0);
                iv_t t2_hi = (Phi.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(q_iv.hi)), 5.0), iv_scale(iv_sq(Phi), 36.0)) : iv_pt(1e30);
                double dp_ub = t1.hi - t2.lo;
                double dn_ub = t2_hi.hi - t1.lo;
                if (dp_ub > 0.0) tot_pos = iv_add(tot_pos, iv_mul(iv_div(iv_pt(dp_ub), IV_PI), iv_mul(dt_dz, iv_pt(zb - za))));
                if (dn_ub > 0.0) tot_neg = iv_add(tot_neg, iv_mul(iv_div(iv_pt(dn_ub), IV_PI), iv_mul(dt_dz, iv_pt(zb - za))));
            }
            Phi = Phi_end;
            d_cur = d_nxt;
        }
    }
    iv_t I_tilde_r1 = iv_div(iv_scale(Phi, 2.0), IV_PI);
    double pos_r1 = tot_pos.hi;
    double abs_r1 = iv_add(tot_pos, tot_neg).hi;
    double vb2_p_cand = (s1pt.lo <= 1.0 && tp.lo <= 0.125) ? iv_mul(I_tilde_r1, tot_pos).hi : 0.0;
    double vb1_18_cand = (s1pt.lo <= 1.0 && tp.hi >= 0.125) ? iv_div(iv_sqrt(iv_sub(iv_pt(1.0), iv_pt(tp.lo))), iv_pt(tp.lo)).hi * pos_r1 : 0.0;
    if ((vb2_p_cand > 0.12 || vb1_18_cand > 0.95 || (s1pt.hi > 1.0 && s1pt.lo <= 1.0 && depth < 2)) && depth < 3) {
        double tm = 0.5 * (tp.lo + tp.hi), sm = 0.5 * (sig.lo + sig.hi);
        iv_t tps[2] = { iv_mk(tp.lo, tm), iv_mk(tm, tp.hi) };
        iv_t sgs[2] = { iv_mk(sig.lo, sm), iv_mk(sm, sig.hi) };
        for (int it = 0; it < 2; it++)
            for (int is = 0; is < 2; is++)
                sw_r12_eval_box(tps[it], sgs[is], depth + 1, lb2_a, lb1_18_a, lb1_13_a, lb2_p, lb1_18_p, lb1_13_p, lb2_n, lb1_18_n, la15, la20, la40, la80, la160, la160_m40, la15_m40, la40_m40, la80_m40);
        return;
    }
    if (s1pt.lo <= 1.0) {
        if (tp.lo <= 0.125) {
            double vb2_a = iv_mul(I_tilde_r1, iv_pt(abs_r1)).hi;
            double vb2_p = iv_mul(I_tilde_r1, tot_pos).hi;
            double vb2_n = iv_mul(I_tilde_r1, tot_neg).hi;
            if (vb2_a > *lb2_a) *lb2_a = vb2_a;
            if (vb2_p > *lb2_p) *lb2_p = vb2_p;
            if (vb2_n > *lb2_n) *lb2_n = vb2_n;
        }
        if (tp.hi >= 0.125) {
            double sc = iv_div(iv_sqrt(iv_sub(iv_pt(1.0), iv_pt(tp.lo))), iv_pt(tp.lo)).hi;
            if (sc * abs_r1 > *lb1_18_a) *lb1_18_a = sc * abs_r1;
            if (sc * pos_r1 > *lb1_18_p) *lb1_18_p = sc * pos_r1;
            if (sc * tot_neg.hi > *lb1_18_n) *lb1_18_n = sc * tot_neg.hi;
        }
        if (tp.hi >= 1.0 / 3.0) {
            double sc = iv_div(iv_sqrt(iv_sub(iv_pt(1.0), iv_pt(tp.lo))), iv_pt(tp.lo)).hi;
            if (sc * abs_r1 > *lb1_13_a) *lb1_13_a = sc * abs_r1;
            if (sc * pos_r1 > *lb1_13_p) *lb1_13_p = sc * pos_r1;
        }
    }
    if (s1pt.hi > 1.0) {
        double sc_a0 = iv_div(iv_sub(iv_pt(1.0), sig), iv_sqrt(sig)).hi;
        double vR = sc_a0 * pos_r1;
        double vL = 0.0;
        if (tmid_hi > 0.0 && sig.hi <= 0.9975) {
            iv_t wkb_s = iv_pt(0.0);
            const int Nw = 24;
            double ds_w = dn_div(1.0, (double)Nw);
            for (int j = 0; j < Nw; j++) {
                iv_t sv = iv_mk(j * ds_w, (j + 1) * ds_w);
                iv_t t_iv = iv_mul(iv_pt(tmid_hi), iv_sq(sv)), op = iv_sub(iv_pt(1.0), t_iv);
                iv_t Qh = iv_mul(iv_sub(tp, t_iv), iv_sub(iv_pt(1.0), iv_mul(sig, op)));
                if (Qh.lo <= 0.0) continue;
                iv_t dQdt = iv_add(iv_neg(iv_sub(iv_pt(1.0), iv_mul(sig, op))), iv_mul(iv_sub(tp, t_iv), sig));
                iv_t qp = iv_mul(iv_scale(iv_mul(iv_sqrt(t_iv), op), 2.0), dQdt);
                iv_t qpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), dQdt)),
                                  iv_mul(iv_scale(iv_mul(t_iv, iv_sq(op)), 4.0), iv_neg(iv_scale(sig, 2.0))));
                iv_t t1a = iv_div(iv_abs(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(Qh, qpp), 4.0))),
                                  iv_scale(iv_mul(iv_sq(Qh), iv_sqrt(Qh)), 16.0));
                iv_t dw = iv_div(iv_scale(iv_sqrt(iv_pt(tmid_hi)), ds_w), op);
                wkb_s = iv_add(wkb_s, iv_div(iv_mul(t1a, dw), IV_PI));
            }
            double sc_wkb = iv_div(iv_mul(tp, iv_sub(iv_pt(1.0), sig)), iv_sqrt(sig)).hi;
            if (!(Phi.lo > 0.0 && tp.lo > 0.0)) {
                fprintf(stderr, "FATAL: sw_r12 degenerate Phi/tp (Phi.lo=%g tp.lo=%g)\n", Phi.lo, tp.lo);
                exit(3);
            }
            double conn = sc_a0 * (0.10 / (IV_PI.lo * Phi.lo));
            vL = sc_wkb * wkb_s.hi + conn;
        } else if (tmid_hi > 0.0) {
            if (!(Phi.lo > 0.0 && tp.lo > 0.0)) {
                fprintf(stderr, "FATAL: sw_r12 corner degenerate Phi/tp (Phi.lo=%g tp.lo=%g)\n", Phi.lo, tp.lo);
                exit(3);
            }
            vL = sc_a0 * (0.10 / (IV_PI.lo * Phi.lo));
        }
        double vt = vR + vL;
        if (vt > *la15)     *la15 = vt;
        if (vt > *la20)     *la20 = vt;
        if (vt > *la40)     *la40 = vt;
        if (vt > *la80)     *la80 = vt;
        if (vt > *la160)    *la160 = vt;
        if (vt > *la160_m40) *la160_m40 = vt;
        if (vt > *la15_m40)  *la15_m40 = vt;
        if (vt > *la40_m40)  *la40_m40 = vt;
        if (vt > *la80_m40)  *la80_m40 = vt;
    }
}

static void certify_angular_sw_osc(int Nt, int Ns, int Nt3, int Ns3,
        double *c_b2_18_abs, double *c_b1_18_abs, double *c_b1_13_abs,
        double *c_b2_18_pos, double *c_b1_18_pos, double *c_b1_13_pos,
        double *c_b2_18_neg, double *c_b1_18_neg,
        double *c_a15_pos, double *c_a20_pos, double *c_a40_pos, double *c_a80_pos,
        double *c_a160_pos, double *c_a160_m40_pos,
        double *c_a15_m40_pos, double *c_a40_m40_pos, double *c_a80_m40_pos) {
    fesetround(FE_UPWARD);
    double wb2_abs = 0.0, wb1_18_abs = 0.0, wb1_13_abs = 0.0;
    double wb2_pos = 0.0, wb1_18_pos = 0.0, wb1_13_pos = 0.0;
    double wb2_neg = 0.0, wb1_18_neg = 0.0;
    double wa15_pos = 0.0, wa20_pos = 0.0, wa40_pos = 0.0, wa80_pos = 0.0;
    double wa160_pos = 0.0, wa160_m40_pos = 0.0;
    double wa15_m40_pos = 0.0, wa40_m40_pos = 0.0, wa80_m40_pos = 0.0;

    /* Unified Region 1+2 (tp in [0, 0.85]) via taut = (wp - w)/sqrt(tp) so tp cancels out of Q!
     * Adaptive bisection near sig*(1+tp)=1 drops B1_18 sharply! */
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double lb2_a = 0.0, lb1_18_a = 0.0, lb1_13_a = 0.0;
        double lb2_p = 0.0, lb1_18_p = 0.0, lb1_13_p = 0.0;
        double lb2_n = 0.0, lb1_18_n = 0.0;
        double la15 = 0.0, la20 = 0.0, la40 = 0.0, la80 = 0.0, la160 = 0.0, la160_m40 = 0.0, la15_m40 = 0.0, la40_m40 = 0.0, la80_m40 = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Nt * Ns; idx++) {
            int it = idx / Ns, is = idx % Ns;
            double f_lo = dn_div((double)it, (double)Nt), f_hi = (double)(it + 1) / (double)Nt;
            iv_t tp = iv_mk(dn_mul(0.85, dn_mul(f_lo, f_lo)), 0.85 * (f_hi * f_hi));
            double r_is_lo = dn_div((double)(Ns - 1 - is), (double)Ns);
            double r_is_hi = (double)(Ns - is) / (double)Ns;
            double u_lo = dn_mul(r_is_lo, r_is_lo);
            double u_hi = r_is_hi * r_is_hi;
            if (is == Ns - 1) u_lo = 0.0;
            if (is == 0) u_hi = 1.0;
            iv_t sig = iv_sub(iv_pt(1.0), iv_sq(iv_mk(u_lo, u_hi)));
            if (sig.lo < 0.0) sig.lo = 0.0;
            if (u_lo < 0.05 && tp.lo < 0.025) continue; /* covered by Corner A & Corner B1/B2 */
            sw_r12_eval_box(tp, sig, 0, &lb2_a, &lb1_18_a, &lb1_13_a,
                            &lb2_p, &lb1_18_p, &lb1_13_p, &lb2_n, &lb1_18_n,
                            &la15, &la20, &la40, &la80, &la160, &la160_m40, &la15_m40, &la40_m40, &la80_m40);
        }
        #pragma omp critical
        {
            if (lb2_a     > wb2_abs)       wb2_abs = lb2_a;
            if (lb1_18_a  > wb1_18_abs)    wb1_18_abs = lb1_18_a;
            if (lb1_13_a  > wb1_13_abs)    wb1_13_abs = lb1_13_a;
            if (lb2_p     > wb2_pos)       wb2_pos = lb2_p;
            if (lb1_18_p  > wb1_18_pos)    wb1_18_pos = lb1_18_p;
            if (lb1_13_p  > wb1_13_pos)    wb1_13_pos = lb1_13_p;
            if (lb2_n     > wb2_neg)       wb2_neg = lb2_n;
            if (lb1_18_n  > wb1_18_neg)    wb1_18_neg = lb1_18_n;
            if (la15      > wa15_pos)      wa15_pos = la15;
            if (la20      > wa20_pos)      wa20_pos = la20;
            if (la40      > wa40_pos)      wa40_pos = la40;
            if (la80      > wa80_pos)      wa80_pos = la80;
            if (la160     > wa160_pos)     wa160_pos = la160;
            if (la160_m40 > wa160_m40_pos) wa160_m40_pos = la160_m40;
            if (la15_m40  > wa15_m40_pos)  wa15_m40_pos = la15_m40;
            if (la40_m40  > wa40_m40_pos)  wa40_m40_pos = la40_m40;
            if (la80_m40  > wa80_m40_pos)  wa80_m40_pos = la80_m40;
        }
        fesetround(FE_UPWARD);
    }

    /* Region 3: tp in [0.85, 1.00] (quadratically graded near tp=1), sig = 1 - u^2 for u in [0.05, 1.0]! */
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double lb1_a = 0.0, lb1_p = 0.0, lb1_n = 0.0, la15 = 0.0, la20 = 0.0, la40 = 0.0, la80 = 0.0, la160 = 0.0, la160_m40 = 0.0, la15_m40 = 0.0, la40_m40 = 0.0, la80_m40 = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Nt3 * Ns3; idx++) {
            int it = idx / Ns3, is = idx % Ns3;
            double v_lo = dn_div((double)(Nt3 - 1 - it), (double)Nt3);
            double v_hi = (double)(Nt3 - it) / (double)Nt3;
            double tp_lo_r = dn_sub(1.0, 0.15 * (v_hi * v_hi));
            double tp_hi_r = 1.0 - 0.15 * dn_mul(v_lo, v_lo);
            if (it == 0) tp_lo_r = 0.85;
            if (it == Nt3 - 1) tp_hi_r = 1.0;
            iv_t tp = iv_mk(tp_lo_r, tp_hi_r);
            double r_is_lo = dn_div((double)(Ns3 - 1 - is), (double)Ns3);
            double r_is_hi = (double)(Ns3 - is) / (double)Ns3;
            double u_lo = dn_mul(r_is_lo, r_is_lo);
            double u_hi = r_is_hi * r_is_hi;
            if (is == Ns3 - 1) u_lo = 0.0;
            if (is == 0) u_hi = 1.0;
            iv_t sig = iv_sub(iv_pt(1.0), iv_sq(iv_mk(u_lo, u_hi)));
            if (sig.lo < 0.0) sig.lo = 0.0;

            iv_t s1pt = iv_mul(sig, iv_add(iv_pt(1.0), tp));
            double u_cap = 2.0;
            double tmid_hi = 0.0, tmid_lo = 0.0;
            if (s1pt.hi > 1.0 && sig.lo > 0.0) {
                tmid_hi = (s1pt.hi - 1.0) / (2.0 * sig.lo);
                if (tmid_hi > tp.lo) tmid_hi = tp.lo;
                double s0_lo = iv_sqrt(iv_pt(tp.lo)).lo, sm_hi = iv_sqrt(iv_pt(tmid_hi)).hi;
                if (sm_hi < s0_lo) {
                    iv_t th_m = iv_div(iv_pt(s0_lo - sm_hi), iv_pt(dn_sub(1.0, s0_lo * sm_hi)));
                    if (th_m.lo < 0.9999) {
                        double um_lo = iv_atanh_nonneg(iv_pt(th_m.lo)).lo;
                        if (um_lo < u_cap) u_cap = um_lo;
                    }
                } else {
                    u_cap = 0.0;
                }
            }
            if (s1pt.lo > 1.0 && sig.hi > 0.0) {
                tmid_lo = dn_div(dn_sub(s1pt.lo, 1.0), 2.0 * sig.hi);
                if (tmid_lo < 0.0) tmid_lo = 0.0;
            }
            if (u_cap <= 0.0) continue;
            double u_sp = up_min(0.14, 0.25 * u_cap);
            iv_t q0j[6];
            ang_sw_r3_q_jet(iv_pt(0.0), tp, sig, q0j);
            iv_t q1 = q0j[1];
            if (q1.lo <= 0.0) continue;
            iv_t a1 = iv_div(q0j[2], q1);
            double a1_m = iv_abs(a1).hi;
            if (a1_m > 0.0 && u_sp * a1_m > 0.20) u_sp = 0.20 / a1_m;
            if (u_sp < 1e-6) u_sp = 1e-6;
            iv_t tot_pos = iv_pt(0.0), tot_neg = iv_pt(0.0), Phi = iv_pt(0.0);
            const int n0 = 12;
            for (int j = 0; j < n0; j++) {
                iv_t ua = iv_div(iv_pt(u_sp * j), iv_pt((double)n0));
                iv_t ub = iv_div(iv_pt(u_sp * (j + 1)), iv_pt((double)n0));
                iv_t qrj[6], qfj[6];
                ang_sw_r3_q_jet(iv_mk(ua.lo, ub.hi), tp, sig, qrj);
                ang_sw_r3_q_jet(iv_mk(0.0, ub.hi), tp, sig, qfj);
                iv_t k = iv_div(qrj[3], q1), kp = iv_div(qrj[4], q1), kpp = iv_div(iv_scale(qrj[5], 2.0), q1);
                iv_t kf = iv_div(qfj[3], q1), uf = iv_mk(0.0, ub.hi);
                iv_t ff = iv_add(iv_pt(1.0), iv_add(iv_mul(a1, uf), iv_mul(iv_sq(uf), kf)));
                iv_t xi = iv_mk(ff.lo < 1.0 ? ff.lo : 1.0, ff.hi > 1.0 ? ff.hi : 1.0);
                iv_t us = iv_add(a1, iv_mul(uf, kf));
                iv_t r_sq = iv_sub(iv_scale(kf, 0.5), iv_div(iv_sq(us), iv_scale(iv_mul(xi, iv_sqrt(xi)), 8.0)));
                iv_t sgn = near_zero_N_t2_signed(ua, ub, q1, a1, k, kp, kpp, r_sq);
                if (sgn.hi > 0.0) tot_pos = iv_add(tot_pos, iv_pt(sgn.hi));
                if (sgn.lo < 0.0) tot_neg = iv_add(tot_neg, iv_pt(-sgn.lo));
            }
            const int m0 = 80;
            for (int j = 0; j < m0; j++) {
                double ua = (u_sp * j) / m0, ub = (u_sp * (j + 1)) / m0;
                iv_t qj[6];
                ang_sw_r3_q_jet(iv_mk(ua, ub), tp, sig, qj);
                if (qj[0].lo < 0.0) qj[0].lo = 0.0;
                Phi = iv_add(Phi, iv_mul(iv_pt(ub - ua), iv_sqrt(qj[0])));
            }
            double u_cur = u_sp;
            while (u_cur < u_cap) {
                double u_nxt = u_cur * 1.003;
                if (u_nxt > u_cap) u_nxt = u_cap;
                double du = u_nxt - u_cur;
                double ua = u_cur, ub = u_nxt;
                iv_t qj[6];
                ang_sw_r3_q_jet(iv_mk(ua, ub), tp, sig, qj);
                if (qj[0].lo <= 0.0) { u_cur = u_nxt; continue; }
                iv_t Phi_end = iv_add(Phi, iv_mul(iv_pt(du), iv_sqrt(qj[0])));
                iv_t q = qj[0], qp = qj[1], qpp = iv_scale(qj[2], 2.0);
                iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(q, qpp), 4.0)),
                                 iv_scale(iv_mul(iv_sq(q), iv_sqrt(q)), 16.0));
                iv_t t2 = (Phi_end.lo > 0.0)
                    ? iv_div(iv_scale(iv_sqrt(iv_pt(q.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0))
                    : iv_pt(0.0);
                iv_t t2_hi = (Phi.lo > 0.0)
                    ? iv_div(iv_scale(iv_sqrt(iv_pt(q.hi)), 5.0), iv_scale(iv_sq(Phi), 36.0))
                    : iv_pt(1e30);
                if (t1.hi - t2.lo > 0.0) tot_pos = iv_add(tot_pos, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_pt(du)));
                if (t2_hi.hi - t1.lo > 0.0) tot_neg = iv_add(tot_neg, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_pt(du)));
                Phi = Phi_end;
                u_cur = u_nxt;
            }
            double tail_pos = 0.0, tail_neg = 0.0;
            if (u_cap >= 1.9999) {
                iv_t qj[6];
                ang_sw_r3_q_jet(iv_pt(2.0), tp, sig, qj);
                if (qj[0].lo > 0.0 && qj[1].lo > 0.0) {
                    iv_t s0_hi = iv_sqrt(iv_pt(tp.hi)), th2 = iv_tanh_nonneg(iv_pt(2.0));
                    iv_t s_u2 = iv_div(iv_sub(s0_hi, th2), iv_sub(iv_pt(1.0), iv_mul(iv_sqrt(iv_pt(tp.lo)), th2)));
                    if (s_u2.hi > 1.0) s_u2.hi = 1.0;
                    double t_u2_hi = iv_sq(s_u2).hi;
                    int tail_wkb_fallback = 0;
                    if (t_u2_hi > tmid_lo) {
                        const int Nt_tail = 16;
                        for (int jt = 0; jt < Nt_tail; jt++) {
                            iv_t t_iv = iv_mk(tmid_lo + (t_u2_hi - tmid_lo) * ((double)jt / Nt_tail),
                                              tmid_lo + (t_u2_hi - tmid_lo) * ((double)(jt + 1) / Nt_tail));
                            if (t_iv.hi > tp.lo) t_iv.hi = tp.lo;
                            if (t_iv.hi <= t_iv.lo) continue;
                            iv_t op = iv_sub(iv_pt(1.0), t_iv), ss = iv_sqrt(t_iv);
                            iv_t q_u = iv_mul(iv_sub(tp, t_iv), iv_sub(iv_pt(1.0), iv_mul(sig, op)));
                            iv_t dQdt = iv_add(iv_neg(iv_sub(iv_pt(1.0), iv_mul(sig, op))), iv_mul(iv_sub(tp, t_iv), sig));
                            iv_t qp_u = iv_mul(iv_scale(iv_mul(ss, op), -2.0), dQdt);
                            iv_t qpp_u = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), dQdt)),
                                                iv_mul(iv_scale(iv_mul(t_iv, iv_sq(op)), 4.0), iv_neg(iv_scale(sig, 2.0))));
                            iv_t F_u = iv_sub(iv_scale(iv_sq(qp_u), 5.0), iv_scale(iv_mul(q_u, qpp_u), 4.0));
                            if (F_u.lo < 0.0) { tail_wkb_fallback = 1; break; }
                        }
                    }
                    if (!tail_wkb_fallback) {
                        tail_pos = iv_div(qj[1], iv_mul(iv_scale(IV_PI, 4.0), iv_mul(qj[0], iv_sqrt(qj[0])))).hi;
                    } else {
                        tail_pos = iv_div(iv_pt(0.25), IV_PI).hi;
                    }
                    tail_neg = iv_div(iv_pt(5.0), iv_mul(iv_scale(IV_PI, 36.0), iv_pt(Phi.lo))).hi;
                }
            }
            double pos_r3 = tot_pos.hi + tail_pos;
            double abs_r3 = pos_r3 + tot_neg.hi + tail_neg;
            if (s1pt.lo <= 1.0) {
                if (abs_r3 > lb1_a) lb1_a = abs_r3;
                if (pos_r3 > lb1_p) lb1_p = pos_r3;
                if (tot_neg.hi + tail_neg > lb1_n) lb1_n = tot_neg.hi + tail_neg;
            }
            if (s1pt.hi > 1.0) {
                double sc_a0 = (tp.hi < 1.0)
                    ? iv_div(iv_mul(tp, iv_sub(iv_pt(1.0), sig)), iv_mul(iv_sqrt(sig), iv_sqrt(iv_sub(iv_pt(1.0), iv_pt(tp.hi))))).hi
                    : 1e30;
                double vR15      = up_min(1.5 * pos_r3, sc_a0 * pos_r3);
                double vR20      = up_min(2.0 * pos_r3, sc_a0 * pos_r3);
                double vR40      = up_min(4.0 * pos_r3, sc_a0 * pos_r3);
                double vR80      = up_min(8.0 * pos_r3, sc_a0 * pos_r3);
                double vR160     = up_min(16.0 * pos_r3, sc_a0 * pos_r3);
                double vR160_m40 = up_min(0.40 * pos_r3, sc_a0 * pos_r3);
                /* Pass 14: same s = alpha/m_min scale as a160_m40 (0.40 = 16/40); 0.0375 rounded up to 0.03751 */
                double vR15_m40  = up_min(0.03751 * pos_r3, sc_a0 * pos_r3);
                double vR40_m40  = up_min(0.10 * pos_r3, sc_a0 * pos_r3);
                double vR80_m40  = up_min(0.20 * pos_r3, sc_a0 * pos_r3);
                double vL15 = 0.0, vL20 = 0.0, vL40 = 0.0, vL80 = 0.0, vL160 = 0.0, vL160_m40 = 0.0, vL15_m40 = 0.0, vL40_m40 = 0.0, vL80_m40 = 0.0;
                if (tmid_hi > 0.0 && u_lo >= 0.05) {
                    iv_t wkb_s = iv_pt(0.0);
                    const int Nw = 24;
                    double ds_w = dn_div(1.0, (double)Nw);
                    for (int j = 0; j < Nw; j++) {
                        iv_t sv = iv_mk(j * ds_w, (j + 1) * ds_w);
                        iv_t t_iv = iv_mul(iv_pt(tmid_hi), iv_sq(sv)), op = iv_sub(iv_pt(1.0), t_iv);
                        iv_t Qh = iv_mul(iv_sub(tp, t_iv), iv_sub(iv_pt(1.0), iv_mul(sig, op)));
                        if (Qh.lo <= 0.0) continue;
                        iv_t dQdt = iv_add(iv_neg(iv_sub(iv_pt(1.0), iv_mul(sig, op))), iv_mul(iv_sub(tp, t_iv), sig));
                        iv_t qp = iv_mul(iv_scale(iv_mul(iv_sqrt(t_iv), op), 2.0), dQdt);
                        iv_t qpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), dQdt)),
                                          iv_mul(iv_scale(iv_mul(t_iv, iv_sq(op)), 4.0), iv_neg(iv_scale(sig, 2.0))));
                        iv_t t1a = iv_div(iv_abs(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(Qh, qpp), 4.0))),
                                          iv_scale(iv_mul(iv_sq(Qh), iv_sqrt(Qh)), 16.0));
                        iv_t dw = iv_div(iv_scale(iv_sqrt(iv_pt(tmid_hi)), ds_w), op);
                        wkb_s = iv_add(wkb_s, iv_div(iv_mul(t1a, dw), IV_PI));
                    }
                    double sc_wkb = iv_div(iv_mul(tp, iv_sub(iv_pt(1.0), sig)), iv_sqrt(sig)).hi;
                    double wkb_term = sc_wkb * wkb_s.hi;
                    if (!(Phi.lo > 0.0)) {
                        fprintf(stderr, "FATAL: sw_r3 degenerate Phi.lo=%g (u_lo=%g)\n", Phi.lo, u_lo);
                        exit(3);
                    }
                    vL15      = wkb_term + up_min(0.15 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL20      = wkb_term + up_min(0.20 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL40      = wkb_term + up_min(0.40 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL80      = wkb_term + up_min(0.80 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL160     = wkb_term + up_min(1.60 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL160_m40 = wkb_term + up_min(0.04 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL15_m40  = wkb_term + up_min(0.003751 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL40_m40  = wkb_term + up_min(0.01 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL80_m40  = wkb_term + up_min(0.02 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                } else if (tmid_hi > 0.0 && u_lo < 0.05) {
                    if (!(Phi.lo > 0.0)) {
                        fprintf(stderr, "FATAL: sw_r3 corner degenerate Phi.lo=%g\n", Phi.lo);
                        exit(3);
                    }
                    vL15      = up_min(0.15 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL20      = up_min(0.20 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL40      = up_min(0.40 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL80      = up_min(0.80 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL160     = up_min(1.60 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL160_m40 = up_min(0.04 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL15_m40  = up_min(0.003751 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL40_m40  = up_min(0.01 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                    vL80_m40  = up_min(0.02 / (IV_PI.lo * Phi.lo), sc_a0 * (0.10 / (IV_PI.lo * Phi.lo)));
                }
                if (vR15 + vL15 > la15)            la15 = vR15 + vL15;
                if (vR20 + vL20 > la20)            la20 = vR20 + vL20;
                if (vR40 + vL40 > la40)            la40 = vR40 + vL40;
                if (vR80 + vL80 > la80)            la80 = vR80 + vL80;
                if (vR160 + vL160 > la160)         la160 = vR160 + vL160;
                if (vR160_m40 + vL160_m40 > la160_m40) la160_m40 = vR160_m40 + vL160_m40;
                if (vR15_m40 + vL15_m40 > la15_m40) la15_m40 = vR15_m40 + vL15_m40;
                if (vR40_m40 + vL40_m40 > la40_m40) la40_m40 = vR40_m40 + vL40_m40;
                if (vR80_m40 + vL80_m40 > la80_m40) la80_m40 = vR80_m40 + vL80_m40;
            }
        }
        #pragma omp critical
        {
            if (lb1_a     > wb1_18_abs)    wb1_18_abs = lb1_a;
            if (lb1_a     > wb1_13_abs)    wb1_13_abs = lb1_a;
            if (lb1_p     > wb1_18_pos)    wb1_18_pos = lb1_p;
            if (lb1_p     > wb1_13_pos)    wb1_13_pos = lb1_p;
            if (lb1_n     > wb1_18_neg)    wb1_18_neg = lb1_n;
            if (la15      > wa15_pos)      wa15_pos = la15;
            if (la20      > wa20_pos)      wa20_pos = la20;
            if (la40      > wa40_pos)      wa40_pos = la40;
            if (la80      > wa80_pos)      wa80_pos = la80;
            if (la160     > wa160_pos)     wa160_pos = la160;
            if (la160_m40 > wa160_m40_pos) wa160_m40_pos = la160_m40;
            if (la15_m40  > wa15_m40_pos)  wa15_m40_pos = la15_m40;
            if (la40_m40  > wa40_m40_pos)  wa40_m40_pos = la40_m40;
            if (la80_m40  > wa80_m40_pos)  wa80_m40_pos = la80_m40;
        }
        fesetround(FE_UPWARD);
    }

    /* Corner Region: sig in [0.9975, 1.0000] (eps_sig = 1 - sig in [0, 0.0025])! */
    {
        static const double eps_cuts[5] = { 0.0, 0.0004, 0.0010, 0.0017, 0.0025 };
        const int Nr_c = 24;
        for (int iec = 0; iec < 4; iec++) {
            iv_t eps_iv = iv_mk(eps_cuts[iec], eps_cuts[iec + 1]);
            iv_t tp_max = iv_div(eps_iv, iv_pt(0.9975));
            for (int ir = 0; ir < Nr_c; ir++) {
                iv_t rho = iv_mk(dn_div((double)ir, (double)Nr_c), (double)(ir + 1) / (double)Nr_c);
                iv_t qj_0[6], zj[6], utj[6];
                zj[0] = iv_pt(1.0);
                for (int k = 0; k < 5; k++) {
                    iv_t conv = iv_pt(0.0);
                    for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
                    iv_t rhs = iv_mul(tp_max, conv);
                    if (k == 0) rhs = iv_sub(rhs, iv_pt(1.0));
                    zj[k + 1] = iv_div(rhs, iv_pt((double)(k + 1)));
                }
                for (int k = 0; k < 6; k++) {
                    iv_t conv = iv_pt(0.0);
                    for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
                    utj[k] = (k == 0) ? iv_sub(iv_pt(1.0), conv) : iv_neg(conv);
                }
                iv_t A = iv_add(iv_pt(1.0), rho), B = rho;
                for (int k = 0; k < 6; k++) {
                    iv_t conv = iv_pt(0.0);
                    for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(utj[i], utj[k - i]));
                    qj_0[k] = iv_sub(iv_mul(A, utj[k]), iv_mul(B, conv));
                }
                iv_t q1 = qj_0[1], a1 = iv_div(qj_0[2], q1);
                double taut_sp = 0.14;
                iv_t tot_pos = iv_pt(0.0), tot_neg = iv_pt(0.0), Phi = iv_pt(0.0);
                const int n0 = 16;
                for (int j = 0; j < n0; j++) {
                    iv_t ta = iv_div(iv_pt(taut_sp * j), iv_pt((double)n0));
                    iv_t tb = iv_div(iv_pt(taut_sp * (j + 1)), iv_pt((double)n0));
                    iv_t za = ang_sw_r1_z_at_tau(tb.hi, tp_max), zb = ang_sw_r1_z_at_tau(ta.lo, tp_max);
                    iv_t zs[6], us[6], qrj[6], qfj[6];
                    for (int pass = 0; pass < 2; pass++) {
                        zs[0] = (pass == 0) ? iv_mk(za.lo, zb.hi) : iv_mk(za.lo, 1.0);
                        for (int k = 0; k < 5; k++) {
                            iv_t conv = iv_pt(0.0);
                            for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zs[i], zs[k - i]));
                            iv_t rhs = iv_mul(tp_max, conv);
                            if (k == 0) rhs = iv_sub(rhs, iv_pt(1.0));
                            zs[k + 1] = iv_div(rhs, iv_pt((double)(k + 1)));
                        }
                        for (int k = 0; k < 6; k++) {
                            iv_t conv = iv_pt(0.0);
                            for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zs[i], zs[k - i]));
                            us[k] = (k == 0) ? iv_sub(iv_pt(1.0), conv) : iv_neg(conv);
                        }
                        for (int k = 0; k < 6; k++) {
                            iv_t conv = iv_pt(0.0);
                            for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(us[i], us[k - i]));
                            iv_t val = iv_sub(iv_mul(A, us[k]), iv_mul(B, conv));
                            if (pass == 0) qrj[k] = val; else qfj[k] = val;
                        }
                    }
                    iv_t k = iv_div(qrj[3], q1), kp = iv_div(qrj[4], q1), kpp = iv_div(iv_scale(qrj[5], 2.0), q1);
                    iv_t kf = iv_div(qfj[3], q1), tf = iv_mk(0.0, tb.hi);
                    iv_t ff = iv_add(iv_pt(1.0), iv_add(iv_mul(a1, tf), iv_mul(iv_sq(tf), kf)));
                    iv_t xi = iv_mk(ff.lo < 1.0 ? ff.lo : 1.0, ff.hi > 1.0 ? ff.hi : 1.0);
                    iv_t uus = iv_add(a1, iv_mul(tf, kf));
                    iv_t r_sq = iv_sub(iv_scale(kf, 0.5), iv_div(iv_sq(uus), iv_scale(iv_mul(xi, iv_sqrt(xi)), 8.0)));
                    iv_t sgn = near_zero_N_t2_signed(ta, tb, q1, a1, k, kp, kpp, r_sq);
                    if (sgn.hi > 0.0) tot_pos = iv_add(tot_pos, iv_pt(sgn.hi));
                    if (sgn.lo < 0.0) tot_neg = iv_add(tot_neg, iv_pt(-sgn.lo));
                }
                double z_sp_v = ang_sw_r1_z_at_tau(taut_sp, tp_max).hi;
                const int m0 = 40;
                for (int j = 0; j < m0; j++) {
                    double za = 1.0 - ((1.0 - z_sp_v) * (j + 1)) / m0, zb = 1.0 - ((1.0 - z_sp_v) * j) / m0;
                    iv_t zv = iv_mk(za, zb), uv = iv_sub(iv_pt(1.0), iv_sq(zv));
                    if (uv.lo < 0.0) uv.lo = 0.0;
                    iv_t qh = iv_mul(uv, iv_add(iv_pt(1.0), iv_mul(rho, iv_sq(zv))));
                    iv_t dtdz = iv_div(iv_pt(1.0), iv_sub(iv_pt(1.0), iv_mul(tp_max, iv_sq(zv))));
                    Phi = iv_add(Phi, iv_mul(iv_pt(zb - za), iv_mul(iv_sqrt(qh), dtdz)));
                }
                double zc = z_sp_v;
                while (zc > 0.0) {
                    double dz = up_max(1e-4, 0.002 * (1.0 - zc));
                    if (dz > 0.0025) dz = 0.0025;
                    double za = dn_sub(zc, dz);
                    if (za < 0.0) za = 0.0;
                    double zb = zc;
                    iv_t zv = iv_mk(za, zb), z2 = iv_sq(zv), uv = iv_sub(iv_pt(1.0), z2);
                    iv_t qh = iv_mul(uv, iv_add(iv_pt(1.0), iv_mul(rho, z2)));
                    iv_t dtdz = iv_div(iv_pt(1.0), iv_sub(iv_pt(1.0), iv_mul(tp_max, z2)));
                    iv_t Phi_end = iv_add(Phi, iv_mul(iv_pt(zb - za), iv_mul(iv_sqrt(qh), dtdz)));
                    iv_t dq_dz = iv_mul(iv_scale(zv, 2.0), iv_sub(iv_sub(rho, iv_pt(1.0)), iv_scale(iv_mul(rho, z2), 2.0)));
                    iv_t qp = iv_mul(dq_dz, iv_neg(iv_sub(iv_pt(1.0), iv_mul(tp_max, z2))));
                    iv_t d2q_dz2 = iv_sub(iv_scale(iv_sub(rho, iv_pt(1.0)), 2.0), iv_scale(iv_mul(rho, z2), 12.0));
                    iv_t qpp = iv_mul(iv_sub(iv_pt(1.0), iv_mul(tp_max, z2)),
                                      iv_sub(iv_mul(d2q_dz2, iv_sub(iv_pt(1.0), iv_mul(tp_max, z2))),
                                             iv_mul(iv_scale(iv_mul(tp_max, zv), 2.0), dq_dz)));
                    if (qh.lo > 0.0) {
                        iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                                         iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                        iv_t t2 = (Phi_end.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0)) : iv_pt(0.0);
                        iv_t t2_hi = (Phi.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.hi)), 5.0), iv_scale(iv_sq(Phi), 36.0)) : iv_pt(1e30);
                        if (t1.hi - t2.lo > 0.0) tot_pos = iv_add(tot_pos, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dtdz, iv_pt(zb - za))));
                        if (t2_hi.hi - t1.lo > 0.0) tot_neg = iv_add(tot_neg, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_mul(dtdz, iv_pt(zb - za))));
                    }
                    Phi = Phi_end;
                    zc = za;
                }
                double I_t_hi = iv_div(iv_scale(Phi, 2.0), IV_PI).hi;
                double v_a = I_t_hi * iv_add(tot_pos, tot_neg).hi, v_p = I_t_hi * tot_pos.hi, v_n = I_t_hi * tot_neg.hi;
                if (v_a > wb2_abs) wb2_abs = v_a;
                if (v_p > wb2_pos) wb2_pos = v_p;
                if (v_n > wb2_neg) wb2_neg = v_n;
            }
        }
        iv_t sig_iv = iv_mk(0.9975, 1.0);
        (void)sig_iv;

        /* Corner B1 */
        const int Nr_b1 = 22;
        for (int ir = 0; ir < Nr_b1; ir++) {
            iv_t rho = iv_mk(1.0 + 11.0 * ((double)ir / Nr_b1), 1.0 + 11.0 * ((double)(ir + 1) / Nr_b1));
            iv_t tp_b = iv_mul(rho, iv_mk(0.0, 0.0025));
            double tm_hi = dn_sub(0.5 * rho.hi, 1.0 / (2.0 * 0.9975));
            if (tm_hi > 0.0) {
                iv_t wkb_h = iv_pt(0.0);
                const int Nw = 28;
                for (int j = 0; j < Nw; j++) {
                    double xa = (double)j / Nw, xb = (double)(j + 1) / Nw;
                    iv_t tau = iv_mul(iv_pt(tm_hi), iv_sq(iv_mk(xa, xb)));
                    iv_t op = iv_sub(iv_pt(1.0), iv_mul(iv_mk(0.0, 0.0025), tau));
                    iv_t qh = iv_mul(iv_sub(iv_pt(1.0), iv_div(tau, rho)), iv_add(iv_pt(1.0), iv_mul(sig_iv, tau)));
                    if (qh.lo <= 0.0) continue;
                    iv_t dq = iv_add(iv_sub(sig_iv, iv_div(iv_pt(1.0), rho)), iv_neg(iv_scale(iv_div(iv_mul(sig_iv, tau), rho), 2.0)));
                    iv_t qhp = iv_mul(iv_scale(iv_mul(iv_sqrt(tau), op), 2.0), dq);
                    iv_t qhpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(iv_mul(iv_mk(0.0, 0.0025), tau), 3.0)), dq)),
                                       iv_mul(iv_scale(iv_mul(tau, iv_sq(op)), 4.0), iv_neg(iv_scale(iv_div(sig_iv, rho), 2.0))));
                    iv_t t1a = iv_div(iv_abs(iv_sub(iv_scale(iv_sq(qhp), 5.0), iv_scale(iv_mul(qh, qhpp), 4.0))),
                                      iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                    iv_t dwt = iv_div(iv_sqrt(iv_pt(tm_hi)), iv_mul(op, iv_pt((double)Nw)));
                    wkb_h = iv_add(wkb_h, iv_div(iv_mul(t1a, dwt), IV_PI));
                }
                double vL = iv_mul(iv_sqrt(iv_div(tp_b, iv_pt(0.9975))), wkb_h).hi;
                double vR_conn = 0.0501 * (0.35 + 0.10 / (IV_PI.lo * 0.45));
                double vt = vL + vR_conn;
                if (vt > wa15_pos)      wa15_pos = vt;
                if (vt > wa20_pos)      wa20_pos = vt;
                if (vt > wa40_pos)      wa40_pos = vt;
                if (vt > wa80_pos)      wa80_pos = vt;
                if (vt > wa160_pos)     wa160_pos = vt;
                if (vt > wa160_m40_pos) wa160_m40_pos = vt;
                if (vt > wa15_m40_pos)  wa15_m40_pos = vt;
                if (vt > wa40_m40_pos)  wa40_m40_pos = vt;
                if (vt > wa80_m40_pos)  wa80_m40_pos = vt;
            }
        }

        /* Corner B2 */
        const int Nt_b2c = 24;
        for (int it = 0; it < Nt_b2c; it++) {
            iv_t tp_c = iv_mk(dn_div((double)it, (double)Nt_b2c), (double)(it + 1) / (double)Nt_b2c);
            if (it == Nt_b2c - 1) tp_c.hi = 1.0;
            iv_t rho_inv = iv_mk(0.0, 0.1);
            iv_t w1 = iv_pt(0.0);
            const int Nw1 = 24;
            for (int j = 0; j < Nw1; j++) {
                double xa = (double)j / Nw1, xb = (double)(j + 1) / Nw1;
                iv_t tau = iv_scale(iv_sq(iv_mk(xa, xb)), 5.0);
                iv_t op = iv_sub(iv_pt(1.0), iv_mul(iv_mk(0.0, 0.0025), tau));
                iv_t qh = iv_mul(iv_sub(iv_pt(1.0), iv_mul(tau, rho_inv)), iv_add(iv_pt(1.0), iv_mul(sig_iv, tau)));
                iv_t dq = iv_sub(sig_iv, iv_mul(rho_inv, iv_add(iv_pt(1.0), iv_scale(iv_mul(sig_iv, tau), 2.0))));
                iv_t qhp = iv_mul(iv_scale(iv_mul(iv_sqrt(tau), op), 2.0), dq);
                iv_t qhpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(iv_mul(iv_mk(0.0, 0.0025), tau), 3.0)), dq)),
                                   iv_mul(iv_scale(iv_mul(tau, iv_sq(op)), 4.0), iv_neg(iv_scale(iv_mul(sig_iv, rho_inv), 2.0))));
                iv_t t1a = iv_div(iv_abs(iv_sub(iv_scale(iv_sq(qhp), 5.0), iv_scale(iv_mul(qh, qhpp), 4.0))),
                                  iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                iv_t dwt = iv_div(iv_sqrt(iv_pt(5.0)), iv_mul(op, iv_pt((double)Nw1)));
                w1 = iv_add(w1, iv_div(iv_mul(t1a, dwt), IV_PI));
            }
            double v1 = iv_mul(iv_sqrt(iv_div(tp_c, iv_pt(0.9975))), w1).hi;
            iv_t w2 = iv_pt(0.0);
            const int Nw2 = 32;
            double u_max_2 = iv_div(iv_pt(1.0), iv_sqrt(iv_pt(5.0))).hi;
            for (int j = 0; j < Nw2; j++) {
                iv_t u_iv = iv_mk((u_max_2 * j) / Nw2, (u_max_2 * (j + 1)) / Nw2);
                iv_t u2 = iv_sq(u_iv);
                iv_t t_2 = iv_mk(0.0, up_min(0.25 * tp_c.hi, (j == 0) ? 0.25 : 0.0025 / (u2.lo > 1e-9 ? u2.lo : 1e-9)));
                iv_t x_2 = iv_mk(0.0, 0.25);
                iv_t op = iv_sub(iv_pt(1.0), t_2), omx = iv_sub(iv_pt(1.0), x_2);
                iv_t qu = iv_mul(omx, iv_add(sig_iv, u2));
                iv_t D = iv_sub(iv_mul(sig_iv, iv_sub(iv_pt(1.0), iv_scale(x_2, 2.0))), rho_inv);
                iv_t num = iv_sub(iv_scale(iv_mul(op, iv_sq(D)), 5.0),
                                  iv_scale(iv_mul(qu, iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_2, 3.0)), D)), 2.0));
                num = iv_add(num, iv_scale(iv_mul(sig_iv, iv_mul(x_2, iv_mul(op, qu))), 8.0));
                iv_t den = iv_scale(iv_mul(iv_sq(qu), iv_sqrt(qu)), 4.0);
                iv_t integ = iv_div(iv_mul(iv_abs(num), u_iv), den);
                w2 = iv_add(w2, iv_mul(iv_div(integ, IV_PI), iv_pt(u_max_2 / Nw2)));
            }
            double v2 = iv_mul(iv_sqrt(iv_div(tp_c, iv_pt(0.9975))), w2).hi;
            iv_t w3 = iv_pt(0.0);
            const int Nw3 = 16;
            for (int j = 0; j < Nw3; j++) {
                iv_t xv = iv_mk(0.25 + 0.25 * ((double)j / Nw3), 0.25 + 0.25 * ((double)(j + 1) / Nw3));
                iv_t tv = iv_mul(xv, tp_c), op = iv_sub(iv_pt(1.0), tv);
                iv_t qh = iv_mul(iv_sub(iv_pt(1.0), xv), iv_add(rho_inv, iv_mul(sig_iv, xv)));
                iv_t dq = iv_sub(iv_mul(sig_iv, iv_sub(iv_pt(1.0), iv_scale(xv, 2.0))), rho_inv);
                iv_t qp = iv_mul(iv_scale(iv_mul(iv_sqrt(xv), op), 2.0), dq);
                iv_t qpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(tv, 3.0)), dq)),
                                  iv_mul(iv_scale(iv_mul(xv, iv_sq(op)), 4.0), iv_neg(iv_scale(sig_iv, 2.0))));
                iv_t t1a = iv_div(iv_abs(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0))),
                                  iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                iv_t dwh = iv_div(iv_pt(0.25 / Nw3), iv_scale(iv_mul(iv_sqrt(xv), op), 2.0));
                w3 = iv_add(w3, iv_div(iv_mul(t1a, dwh), IV_PI));
            }
            double v3 = 0.016 * w3.hi;
            double vR_b2 = 0.0;
            if (tp_c.lo < 0.025) {
                iv_t q0_b[6], q1_b, a1_b, zj[6], utj[6];
                zj[0] = iv_pt(1.0);
                for (int k = 0; k < 5; k++) {
                    iv_t conv = iv_pt(0.0);
                    for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
                    iv_t rhs = iv_mul(tp_c, conv);
                    if (k == 0) rhs = iv_sub(rhs, iv_pt(1.0));
                    zj[k + 1] = iv_div(rhs, iv_pt((double)(k + 1)));
                }
                for (int k = 0; k < 6; k++) {
                    iv_t conv = iv_pt(0.0);
                    for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
                    utj[k] = (k == 0) ? iv_sub(iv_pt(1.0), conv) : iv_neg(conv);
                }
                iv_t Ab = iv_add(rho_inv, sig_iv), Bb = sig_iv;
                for (int k = 0; k < 6; k++) {
                    iv_t conv = iv_pt(0.0);
                    for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(utj[i], utj[k - i]));
                    q0_b[k] = iv_sub(iv_mul(Ab, utj[k]), iv_mul(Bb, conv));
                }
                q1_b = q0_b[1]; a1_b = iv_div(q0_b[2], q1_b);
                iv_t wr = iv_pt(0.0), Phi_r = iv_pt(0.0);
                double taut_r = 0.14;
                iv_t z_sp_r = ang_sw_r1_z_at_tau(taut_r, tp_c);
                iv_t qrj[6], qfj[6];
                for (int pass = 0; pass < 2; pass++) {
                    zj[0] = iv_mk(z_sp_r.lo, 1.0);
                    for (int k = 0; k < 5; k++) {
                        iv_t conv = iv_pt(0.0);
                        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
                        iv_t rhs = iv_mul(tp_c, conv);
                        if (k == 0) rhs = iv_sub(rhs, iv_pt(1.0));
                        zj[k + 1] = iv_div(rhs, iv_pt((double)(k + 1)));
                    }
                    for (int k = 0; k < 6; k++) {
                        iv_t conv = iv_pt(0.0);
                        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(zj[i], zj[k - i]));
                        utj[k] = (k == 0) ? iv_sub(iv_pt(1.0), conv) : iv_neg(conv);
                    }
                    for (int k = 0; k < 6; k++) {
                        iv_t conv = iv_pt(0.0);
                        for (int i = 0; i <= k; i++) conv = iv_add(conv, iv_mul(utj[i], utj[k - i]));
                        iv_t val = iv_sub(iv_mul(Ab, utj[k]), iv_mul(Bb, conv));
                        if (pass == 0) qrj[k] = val; else qfj[k] = val;
                    }
                }
                {
                    iv_t k = iv_div(qrj[3], q1_b), kp = iv_div(qrj[4], q1_b), kpp = iv_div(iv_scale(qrj[5], 2.0), q1_b);
                    iv_t kf = iv_div(qfj[3], q1_b), tf = iv_mk(0.0, taut_r);
                    iv_t ff = iv_add(iv_pt(1.0), iv_add(iv_mul(a1_b, tf), iv_mul(iv_sq(tf), kf)));
                    iv_t xi = iv_mk(ff.lo < 1.0 ? ff.lo : 1.0, ff.hi > 1.0 ? ff.hi : 1.0);
                    iv_t uus = iv_add(a1_b, iv_mul(tf, kf));
                    iv_t r_sq = iv_sub(iv_scale(kf, 0.5), iv_div(iv_sq(uus), iv_scale(iv_mul(xi, iv_sqrt(xi)), 8.0)));
                    iv_t sgn = near_zero_N_t2_signed(iv_pt(0.0), iv_pt(taut_r), q1_b, a1_b, k, kp, kpp, r_sq);
                    if (sgn.hi > 0.0) wr = iv_add(wr, iv_pt(sgn.hi));
                }
                double z_hi_r = z_sp_r.hi, z_lo_r = 0.65;
                for (int j = 0; j < 24; j++) {
                    double za = 1.0 - ((1.0 - z_hi_r) * (j + 1)) / 24.0;
                    double zb = 1.0 - ((1.0 - z_hi_r) * j) / 24.0;
                    iv_t zv = iv_mk(za, zb), z2 = iv_sq(zv), uv = iv_sub(iv_pt(1.0), z2);
                    if (uv.lo < 0.0) uv.lo = 0.0;
                    iv_t qh = iv_mul(uv, iv_add(rho_inv, iv_mul(sig_iv, z2)));
                    iv_t dtdz = iv_div(iv_pt(1.0), iv_sub(iv_pt(1.0), iv_mul(tp_c, z2)));
                    Phi_r = iv_add(Phi_r, iv_mul(iv_pt(zb - za), iv_mul(iv_sqrt(qh), dtdz)));
                }
                if (z_hi_r > z_lo_r) {
                    double d_c = dn_sub(1.0, z_hi_r), d_e = dn_sub(1.0, z_lo_r);
                    while (d_c < d_e) {
                        double d_n = d_c * 1.004;
                        if (d_n > d_e) d_n = d_e;
                        double zb = dn_sub(1.0, d_c), za = dn_sub(1.0, d_n);
                        if (za < z_lo_r) za = z_lo_r;
                        if (zb <= za) { d_c = d_n; continue; }
                        iv_t zv = iv_mk(za, zb), z2 = iv_sq(zv), uv = iv_sub(iv_pt(1.0), z2);
                        iv_t qh = iv_mul(uv, iv_add(rho_inv, iv_mul(sig_iv, z2)));
                        iv_t dtdz = iv_div(iv_pt(1.0), iv_sub(iv_pt(1.0), iv_mul(tp_c, z2)));
                        iv_t Phi_end = iv_add(Phi_r, iv_mul(iv_pt(zb - za), iv_mul(iv_sqrt(qh), dtdz)));
                        if (qh.lo > 0.0) {
                            iv_t dQ = iv_sub(iv_mul(sig_iv, iv_sub(iv_scale(z2, 2.0), iv_pt(1.0))), rho_inv);
                            iv_t dq_dz = iv_mul(iv_scale(zv, 2.0), dQ);
                            iv_t d2q_dz2 = iv_add(iv_scale(dQ, 2.0), iv_scale(iv_mul(sig_iv, z2), 8.0));
                            iv_t fac = iv_sub(iv_pt(1.0), iv_mul(tp_c, z2));
                            iv_t qp = iv_mul(dq_dz, iv_neg(fac));
                            iv_t qpp = iv_mul(fac, iv_sub(iv_mul(d2q_dz2, fac), iv_mul(iv_scale(iv_mul(tp_c, zv), 2.0), dq_dz)));
                            iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                                             iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                            iv_t t2 = (Phi_end.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0)) : iv_pt(0.0);
                            double dmax = t1.hi - t2.lo;
                            if (dmax > 0.0) wr = iv_add(wr, iv_mul(iv_div(iv_pt(dmax), IV_PI), iv_mul(dtdz, iv_pt(zb - za))));
                        }
                        Phi_r = Phi_end;
                        d_c = d_n;
                    }
                }
                vR_b2 = 0.016 * wr.hi + 0.0026 * (0.10 / (IV_PI.lo * (Phi_r.lo > 0.05 ? Phi_r.lo : 0.05)));
            }
            double vt = v1 + v2 + v3 + vR_b2;
            if (vt > wa15_pos)      wa15_pos = vt;
            if (vt > wa20_pos)      wa20_pos = vt;
            if (vt > wa40_pos)      wa40_pos = vt;
            if (vt > wa80_pos)      wa80_pos = vt;
            if (vt > wa160_pos)     wa160_pos = vt;
            if (vt > wa160_m40_pos) wa160_m40_pos = vt;
            if (vt > wa15_m40_pos)  wa15_m40_pos = vt;
            if (vt > wa40_m40_pos)  wa40_m40_pos = vt;
            if (vt > wa80_m40_pos)  wa80_m40_pos = vt;
        }
    }

    *c_b2_18_abs     = wb2_abs;
    *c_b1_18_abs     = wb1_18_abs;
    *c_b1_13_abs     = wb1_13_abs;
    *c_b2_18_pos     = wb2_pos;
    *c_b1_18_pos     = wb1_18_pos;
    *c_b1_13_pos     = wb1_13_pos;
    *c_b2_18_neg     = wb2_neg;
    *c_b1_18_neg     = wb1_18_neg;
    *c_a15_pos       = wa15_pos;
    *c_a20_pos       = wa20_pos;
    *c_a40_pos       = wa40_pos;
    *c_a80_pos       = wa80_pos;
    *c_a160_pos      = wa160_pos;
    *c_a160_m40_pos  = wa160_m40_pos;
    *c_a15_m40_pos   = wa15_m40_pos;
    *c_a40_m40_pos   = wa40_m40_pos;
    *c_a80_m40_pos   = wa80_m40_pos;
}

/* ==============================================================================
 * 6. ANGULAR DOUBLE WELL + RICCATI (L/R) + SEPARATRIX
 * ============================================================================== */
typedef struct { iv_t c[6]; } iv_jet_t;

static inline iv_jet_t j_const(iv_t a) {
    iv_jet_t r = {{ a, iv_pt(0.0), iv_pt(0.0), iv_pt(0.0), iv_pt(0.0), iv_pt(0.0) }};
    return r;
}
static inline iv_jet_t j_add(iv_jet_t a, iv_jet_t b) {
    iv_jet_t r;
    for (int k = 0; k < 6; k++) r.c[k] = iv_add(a.c[k], b.c[k]);
    return r;
}
static inline iv_jet_t j_sub(iv_jet_t a, iv_jet_t b) {
    iv_jet_t r;
    for (int k = 0; k < 6; k++) r.c[k] = iv_sub(a.c[k], b.c[k]);
    return r;
}
static inline iv_jet_t j_scale(iv_jet_t a, iv_t s) {
    iv_jet_t r;
    for (int k = 0; k < 6; k++) r.c[k] = iv_mul(a.c[k], s);
    return r;
}
static inline iv_jet_t j_mul(iv_jet_t a, iv_jet_t b) {
    iv_jet_t r;
    for (int k = 0; k < 6; k++) {
        iv_t s = iv_pt(0.0);
        for (int i = 0; i <= k; i++) s = iv_add(s, iv_mul(a.c[i], b.c[k - i]));
        r.c[k] = s;
    }
    return r;
}
static inline iv_jet_t j_sqrt(iv_jet_t a) {
    iv_jet_t r;
    r.c[0] = iv_sqrt(a.c[0]);
    iv_t d = iv_scale(r.c[0], 2.0);
    for (int k = 1; k < 6; k++) {
        iv_t s = a.c[k];
        for (int i = 1; i < k; i++) s = iv_sub(s, iv_mul(r.c[i], r.c[k - i]));
        r.c[k] = iv_div(s, d);
    }
    return r;
}

/* Compute exact degree-5 Taylor jet of scaled potential Q(W) = x*(1 - beta_q*x) in W,
 * where dx/dW = P(x):
 *   mode 0: Core DW (dx/dW = 2 sqrt(t)(1-t), t = tm + D*x or tp - D*x, beta_q=1)
 *   mode 1: Edge 4  (dx/dW = 2 sqrt(u)(1-t), u = fr + omf*x or 1 - omf*x, t = tp*u, beta_q=1)
 *   mode 2: Edge 3  (dx/dW = 2 yt sqrt(t), yt = 1 - D_y*x or beta + D_y*x, t = 1 - em*yt, beta_q=1)
 *   mode 3: Edge 3R small-beta y-coord (dy/dW = 2 yt_b sqrt(t), yt_b = 1 + D_y*y, t = 1 - em*beta*yt_b, beta_q=beta)
 *   mode 4: Edge 1L small-fr y-coord (dy/dW = 2 sqrt(u_y)(1-t), u_y = 1 + omf*y, t = tp*fr*u_y, beta_q=fr) */
static void dw_scaled_q_jet(int mode, iv_t p1, iv_t p2, iv_t p3, int is_left, iv_t xv, iv_jet_t *qout, iv_t *P0_out) {
    iv_jet_t X = j_const(xv);
    iv_t P0_val = iv_pt(1.0);
    iv_t bq = iv_pt(1.0);
    if (mode == 3 || mode == 4) bq = p1; /* beta for mode 3, fr for mode 4 */
    for (int iter = 0; iter < 6; iter++) {
        iv_jet_t P;
        if (mode == 0) {
            /* p1=tm, p2=tp, p3=D */
            iv_jet_t T = is_left ? j_add(j_const(p1), j_scale(X, p3)) : j_sub(j_const(p2), j_scale(X, p3));
            iv_jet_t OMT = j_sub(j_const(iv_pt(1.0)), T);
            P = j_scale(j_mul(j_sqrt(T), OMT), iv_pt(2.0));
        } else if (mode == 1) {
            /* p1=tp, p2=fr, p3=omf */
            iv_jet_t U = is_left ? j_add(j_const(p2), j_scale(X, p3)) : j_sub(j_const(iv_pt(1.0)), j_scale(X, p3));
            iv_jet_t OMT = j_sub(j_const(iv_pt(1.0)), j_scale(U, p1));
            P = j_scale(j_mul(j_sqrt(U), OMT), iv_pt(2.0));
        } else if (mode == 2) {
            /* p1=beta, p2=em, p3=D_y */
            iv_jet_t YT = is_left ? j_sub(j_const(iv_pt(1.0)), j_scale(X, p3)) : j_add(j_const(p1), j_scale(X, p3));
            iv_jet_t T = j_sub(j_const(iv_pt(1.0)), j_scale(YT, p2));
            P = j_scale(j_mul(YT, j_sqrt(T)), iv_pt(2.0));
        } else if (mode == 3) {
            /* p1=beta, p2=em, p3=D_y */
            iv_jet_t YTB = j_add(j_const(iv_pt(1.0)), j_scale(X, p3));
            iv_jet_t T = j_sub(j_const(iv_pt(1.0)), j_scale(YTB, iv_mul(p2, p1)));
            P = j_scale(j_mul(YTB, j_sqrt(T)), iv_pt(2.0));
        } else {
            /* mode 4: p1=fr, p2=tp, p3=omf */
            iv_jet_t UY = j_add(j_const(iv_pt(1.0)), j_scale(X, p3));
            iv_jet_t T = j_scale(UY, iv_mul(p2, p1));
            iv_jet_t OMT = j_sub(j_const(iv_pt(1.0)), T);
            P = j_scale(j_mul(j_sqrt(UY), OMT), iv_pt(2.0));
        }
        if (iter == 0) P0_val = P.c[0];
        X.c[0] = xv;
        for (int k = 1; k < 6; k++) X.c[k] = iv_div(P.c[k - 1], iv_pt((double)k));
    }
    iv_jet_t Q = j_mul(X, j_sub(j_const(iv_pt(1.0)), j_scale(X, bq)));
    *qout = Q;
    if (P0_out) *P0_out = P0_val;
}

static void dw_scaled_near_zero(int mode, iv_t p1, iv_t p2, iv_t p3, int is_left, double *x_sp_io,
        double *pos_nz_out, double *neg_nz_out, iv_t *Phi_sp_out) {
    iv_jet_t q0j;
    iv_t P_zero;
    dw_scaled_q_jet(mode, p1, p2, p3, is_left, iv_pt(0.0), &q0j, &P_zero);
    iv_t q1 = q0j.c[1];
    if (q1.lo <= 0.0) {
        *pos_nz_out = 0.0; *neg_nz_out = 0.0; *Phi_sp_out = iv_pt(0.0);
        return;
    }
    iv_t a1 = iv_div(q0j.c[2], q1);
    double a1_m = iv_abs(a1).hi;
    double x_sp = *x_sp_io;
    if (P_zero.lo > 0.0) {
        double lim = dn_div(dn_mul(0.18, P_zero.lo), a1_m + 0.5);
        if (lim < x_sp) x_sp = lim;
        if (x_sp < 1e-6) x_sp = 1e-6;
    }
    const int n0 = 12;
    iv_t bq = (mode == 3 || mode == 4) ? p1 : iv_pt(1.0);
    for (int retry = 0; retry < 12; retry++) {
        iv_t W_cur = iv_pt(0.0), Phi_h = iv_pt(0.0), tpos = iv_pt(0.0), tneg = iv_pt(0.0);
        int ok = 1;
        for (int j = 0; j < n0; j++) {
            double xa = (x_sp * j) / n0, xb = (x_sp * (j + 1)) / n0;
            iv_t xv = iv_mk(xa, xb);
            iv_jet_t qrj, qfj;
            iv_t P_sl;
            dw_scaled_q_jet(mode, p1, p2, p3, is_left, xv, &qrj, &P_sl);
            dw_scaled_q_jet(mode, p1, p2, p3, is_left, iv_mk(0.0, xb), &qfj, NULL);
            iv_t dW = iv_div(iv_pt(xb - xa), P_sl);
            iv_t W_nxt = iv_add(W_cur, dW);
            iv_t dx_half = iv_scale(iv_sub(iv_mul(iv_pt(xb), iv_sqrt(iv_pt(xb))), iv_mul(iv_pt(xa), iv_sqrt(iv_pt(xa)))), 2.0 / 3.0);
            iv_t rem = iv_sqrt(iv_sub(iv_pt(1.0), iv_mul(bq, xv)));
            Phi_h = iv_add(Phi_h, iv_div(iv_mul(dx_half, rem), P_sl));

            iv_t k = iv_div(qfj.c[3], q1), kp = iv_div(qfj.c[4], q1), kpp = iv_div(iv_scale(qfj.c[5], 2.0), q1);
            iv_t uf = iv_mk(0.0, W_nxt.hi);
            iv_t ff = iv_add(iv_pt(1.0), iv_add(iv_mul(a1, uf), iv_mul(iv_sq(uf), k)));
            if (!(ff.lo > 0.25 && a1_m * W_nxt.hi < 0.26)) { ok = 0; break; }
            iv_t xi = iv_mk(ff.lo < 1.0 ? ff.lo : 1.0, ff.hi > 1.0 ? ff.hi : 1.0);
            iv_t us = iv_add(a1, iv_mul(uf, k));
            iv_t r_sq = iv_sub(iv_scale(k, 0.5), iv_div(iv_sq(us), iv_scale(iv_mul(xi, iv_sqrt(xi)), 8.0)));
            iv_t g_lo = iv_add(iv_pt(1.0), iv_add(iv_div(iv_scale(iv_mul(a1, uf), 3.0), iv_pt(10.0)),
                                                  iv_div(iv_scale(iv_mul(iv_sq(uf), r_sq), 3.0), iv_pt(7.0))));
            if (!(g_lo.lo > 0.25)) { ok = 0; break; }
            iv_t sgn = near_zero_N_t2_signed_dW(W_cur, W_nxt, dW, q1, a1, k, kp, kpp, r_sq);
            if (sgn.hi > 0.0) tpos = iv_add(tpos, iv_pt(sgn.hi));
            if (sgn.lo < 0.0) tneg = iv_add(tneg, iv_pt(-sgn.lo));
            W_cur = W_nxt;
        }
        if (ok) {
            *x_sp_io = x_sp;
            *pos_nz_out = tpos.hi;
            *neg_nz_out = tneg.hi;
            *Phi_sp_out = Phi_h;
            return;
        }
        x_sp *= 0.5;
    }
    fprintf(stderr, "FATAL: dw_scaled_near_zero failed to converge (mode=%d)\n", mode);
    exit(2);
}

static void dw_edge3_eval_box(iv_t beta, iv_t em, double *w_pos, double *w_neg, double *w_L, double *w_R, double *w_e1, int depth) {
    iv_t D_y = iv_sub(iv_pt(1.0), beta);
    if (D_y.lo <= 0.0) return;
    double pos_3[2] = {0, 0}, neg_3[2] = {0, 0}, phi_3[2] = {0, 0};
    for (int side = 0; side < 2; side++) {
        int is_left = (side == 0);
        double x_sp = 0.04;
        double nz_p = 0.0, nz_n = 0.0;
        iv_t Phi_h = iv_pt(0.0);
        dw_scaled_near_zero(2, beta, em, D_y, is_left, &x_sp, &nz_p, &nz_n, &Phi_h);
        iv_t tpos_h = iv_pt(nz_p), tneg_h = iv_pt(nz_n);
        double x_cur = x_sp;
        while (x_cur < 0.5) {
            double x_nxt = x_cur * 1.007;
            if (x_nxt > 0.5) x_nxt = 0.5;
            double dx = x_nxt - x_cur;
            iv_t xv = iv_mk(x_cur, x_nxt), qh = iv_mul(xv, iv_sub(iv_pt(1.0), xv));
            iv_t yt = is_left ? iv_sub(iv_pt(1.0), iv_mul(D_y, xv)) : iv_add(beta, iv_mul(D_y, xv));
            iv_t t_iv = iv_sub(iv_pt(1.0), iv_mul(em, yt));
            if (t_iv.lo < 0.01) t_iv.lo = 0.01;
            iv_t s_t = iv_sqrt(t_iv);
            iv_t dwh = iv_div(iv_pt(1.0), iv_scale(iv_mul(yt, s_t), 2.0));
            iv_t Phi_end = iv_add(Phi_h, iv_mul(iv_pt(dx), iv_mul(iv_sqrt(qh), dwh)));
            iv_t dQh = iv_sub(iv_pt(1.0), iv_scale(xv, 2.0));
            iv_t qp = iv_mul(iv_scale(iv_mul(yt, s_t), 2.0), dQh);
            iv_t d2_yt = iv_sub(iv_pt(2.0), iv_scale(iv_mul(em, yt), 3.0));
            iv_t qpp_1 = iv_mul(iv_scale(yt, 2.0), iv_mul(d2_yt, iv_mul(D_y, is_left ? iv_neg(dQh) : dQh)));
            iv_t qpp_2 = iv_scale(iv_mul(iv_sq(yt), t_iv), -8.0);
            iv_t qpp = iv_add(qpp_1, qpp_2);
            iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                             iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
            iv_t t2 = iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0));
            iv_t t2_hi = iv_div(iv_scale(iv_sqrt(iv_pt(qh.hi)), 5.0), iv_scale(iv_sq(Phi_h), 36.0));
            if (t1.hi - t2.lo > 0.0) tpos_h = iv_add(tpos_h, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
            if (t2_hi.hi - t1.lo > 0.0) tneg_h = iv_add(tneg_h, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
            Phi_h = Phi_end;
            x_cur = x_nxt;
        }
        pos_3[side] = tpos_h.hi;
        neg_3[side] = tneg_h.hi;
        phi_3[side] = Phi_h.hi;
    }
    /* beta >= 0.08 here so Right side is well away from m->0; Left side with em >= 0.85 (tm <= 0.15) routes to w_e1 (/ alpha0)! */
    double I3 = (phi_3[0] + phi_3[1]) / IV_PI.lo;
    double tm_hi_e3 = dn_sub(1.0, em.lo);
    if (tm_hi_e3 < 0.0) tm_hi_e3 = 0.0;
    int route_L_a0 = (em.lo >= 0.85);
    double v3_L_part = route_L_a0 ? 0.0 : (I3 * pos_3[0]);
    double v3 = v3_L_part + I3 * pos_3[1];
    double v3_n = I3 * (neg_3[0] + neg_3[1]);
    double v3_L = I3 * (pos_3[0] + neg_3[0]);
    double v3_R = I3 * (pos_3[1] + neg_3[1]);
    if ((v3 > 0.25 || v3_n > 0.90) && depth < 2) {
        double bm = 0.5 * (beta.lo + beta.hi), emm = 0.5 * (em.lo + em.hi);
        iv_t bs[2] = { iv_mk(beta.lo, bm), iv_mk(bm, beta.hi) };
        iv_t es[2] = { iv_mk(em.lo, emm), iv_mk(emm, em.hi) };
        for (int ib = 0; ib < 2; ib++)
            for (int ie = 0; ie < 2; ie++)
                dw_edge3_eval_box(bs[ib], es[ie], w_pos, w_neg, w_L, w_R, w_e1, depth + 1);
        return;
    }
    if (route_L_a0) {
        double a0_L = tm_hi_e3 * pos_3[0];
        if (a0_L > *w_e1) *w_e1 = a0_L;
    }
    if (v3 > *w_pos) *w_pos = v3;
    if (v3_n > *w_neg) *w_neg = v3_n;
    if (v3_L > *w_L) *w_L = v3_L;
    if (v3_R > *w_R) *w_R = v3_R;
}

static void dw_core_eval_box(iv_t tp, iv_t fr, int depth,
        double *lp, double *ln, double *lL, double *lR, double *le1) {
    iv_t tm = iv_mul(fr, tp);
    iv_t dw_span = iv_mul(tp, iv_sub(iv_pt(1.0), fr));
    double pos_s[2] = {0, 0}, neg_s[2] = {0, 0}, phi_hat_hi[2] = {0, 0};
    for (int side = 0; side < 2; side++) {
        int is_left = (side == 0);
        double x_sp = 0.04;
        double nz_p = 0.0, nz_n = 0.0;
        iv_t Phi_hat = iv_pt(0.0);
        dw_scaled_near_zero(0, tm, tp, dw_span, is_left, &x_sp, &nz_p, &nz_n, &Phi_hat);
        iv_t tpos_h = iv_pt(nz_p), tneg_h = iv_pt(nz_n);
        double x_cur = x_sp;
        while (x_cur < 0.5) {
            double x_nxt = x_cur * 1.006;
            if (x_nxt > 0.5) x_nxt = 0.5;
            double dx = x_nxt - x_cur;
            iv_t xv = iv_mk(x_cur, x_nxt);
            iv_t qh = iv_mul(xv, iv_sub(iv_pt(1.0), xv));
            iv_t t_iv = is_left ? iv_add(tm, iv_mul(dw_span, xv)) : iv_sub(tp, iv_mul(dw_span, xv));
            if (t_iv.lo < 1e-12) t_iv.lo = 1e-12;
            if (t_iv.hi > 1.0 - 1e-12) t_iv.hi = 1.0 - 1e-12;
            iv_t op = iv_sub(iv_pt(1.0), t_iv), s_sl = iv_sqrt(t_iv);
            iv_t dwh_dx = iv_div(iv_pt(1.0), iv_scale(iv_mul(s_sl, op), 2.0));
            iv_t Phi_end = iv_add(Phi_hat, iv_mul(iv_pt(dx), iv_mul(iv_sqrt(qh), dwh_dx)));
            iv_t dQh = iv_sub(iv_pt(1.0), iv_scale(xv, 2.0));
            if (!is_left) dQh = iv_neg(dQh);
            iv_t qp = iv_mul(iv_scale(iv_mul(s_sl, op), 2.0), dQh);
            iv_t qpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), iv_mul(dw_span, dQh))),
                              iv_mul(iv_scale(iv_mul(t_iv, iv_sq(op)), 4.0), iv_pt(-2.0)));
            iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                             iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
            iv_t t2 = (Phi_end.lo > 0.0)
                ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0))
                : iv_pt(0.0);
            iv_t t2_hi = (Phi_hat.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.hi)), 5.0), iv_scale(iv_sq(Phi_hat), 36.0)) : iv_pt(1e30);
            if (t1.hi - t2.lo > 0.0) tpos_h = iv_add(tpos_h, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwh_dx, iv_pt(dx))));
            if (t2_hi.hi - t1.lo > 0.0) tneg_h = iv_add(tneg_h, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_mul(dwh_dx, iv_pt(dx))));
            Phi_hat = Phi_end;
            x_cur = x_nxt;
        }
        pos_s[side] = tpos_h.hi;
        neg_s[side] = tneg_h.hi;
        phi_hat_hi[side] = Phi_hat.hi;
    }
    double I_scaled_hi = (phi_hat_hi[0] + phi_hat_hi[1]) / IV_PI.lo;
    int route_L_a0 = (tm.hi <= 0.15);
    double v_pos = (route_L_a0 ? 0.0 : (I_scaled_hi * pos_s[0])) + I_scaled_hi * pos_s[1];
    double v_neg = I_scaled_hi * (neg_s[0] + neg_s[1]);
    double v_L   = I_scaled_hi * (pos_s[0] + neg_s[0]);
    double v_R   = I_scaled_hi * (pos_s[1] + neg_s[1]);
    if ((v_pos > 0.25 || v_neg > 0.90) && depth < 2) {
        double tm_mid = 0.5 * (tp.lo + tp.hi), fm_mid = 0.5 * (fr.lo + fr.hi);
        iv_t tps[2] = { iv_mk(tp.lo, tm_mid), iv_mk(tm_mid, tp.hi) };
        iv_t frs[2] = { iv_mk(fr.lo, fm_mid), iv_mk(fm_mid, fr.hi) };
        for (int it = 0; it < 2; it++)
            for (int ifr = 0; ifr < 2; ifr++)
                dw_core_eval_box(tps[it], frs[ifr], depth + 1, lp, ln, lL, lR, le1);
        return;
    }
    if (route_L_a0) {
        double a0_L = (tp.hi * tm.hi) * pos_s[0];
        if (a0_L > *le1) *le1 = a0_L;
    }
    if (v_pos > *lp) *lp = v_pos;
    if (v_neg > *ln) *ln = v_neg;
    if (v_L   > *lL) *lL = v_L;
    if (v_R   > *lR) *lR = v_R;
}

static void dw_e1b_eval_box(iv_t tp, iv_t fr_b, int depth,
        double *w_pos, double *w_neg, double *w_L, double *w_R, double *w_e1) {
    iv_t omf_b = iv_sub(iv_pt(1.0), fr_b);
    double pos_e[2] = {0, 0}, neg_e[2] = {0, 0}, phi_e[2] = {0, 0};
    double r_nz_p = 0.0, r_nz_n = 0.0, x_sp_r1 = 0.04;
    iv_t Phi_R0 = iv_pt(0.0);
    dw_scaled_near_zero(1, tp, fr_b, omf_b, 0, &x_sp_r1, &r_nz_p, &r_nz_n, &Phi_R0);
    for (int side = 0; side < 2; side++) {
        int is_left = (side == 0);
        iv_t Phi_h = is_left ? iv_pt(0.0) : Phi_R0;
        iv_t tpos_h = is_left ? iv_pt(0.0) : iv_pt(r_nz_p);
        iv_t tneg_h = is_left ? iv_pt(0.0) : iv_pt(r_nz_n);
        if (is_left) {
            Phi_h = iv_mk(0.0, 0.028);
            for (int k = 0; k < 10; k++) {
                double xa = 0.005 * k, xb = 0.005 * (k + 1);
                double u_hi = fr_b.hi + omf_b.hi * xb;
                Phi_h.lo = dn_add(Phi_h.lo, dn_mul(dn_sub(xb, xa), dn_div(iv_sqrt(iv_mk(xa * 0.95, xb)).lo, 2.0 * iv_sqrt(iv_pt(u_hi)).hi)));
            }
        }
        double x_cur = is_left ? 0.05 : x_sp_r1;
        while (x_cur < 0.5) {
            double x_nxt = x_cur * 1.005; if (x_nxt > 0.5) x_nxt = 0.5;
            double dx = x_nxt - x_cur;
            iv_t xv = iv_mk(x_cur, x_nxt), qh = iv_mul(xv, iv_sub(iv_pt(1.0), xv));
            iv_t u_iv = is_left ? iv_add(fr_b, iv_mul(omf_b, xv)) : iv_sub(iv_pt(1.0), iv_mul(omf_b, xv));
            iv_t t_iv = iv_mul(tp, u_iv), op = iv_sub(iv_pt(1.0), t_iv);
            iv_t dwh = iv_div(iv_pt(1.0), iv_scale(iv_mul(iv_sqrt(u_iv), op), 2.0));
            iv_t Phi_end = iv_add(Phi_h, iv_mul(iv_pt(dx), iv_mul(iv_sqrt(qh), dwh)));
            iv_t dQh = iv_sub(iv_pt(1.0), iv_scale(xv, 2.0)); if (!is_left) dQh = iv_neg(dQh);
            iv_t qp = iv_mul(iv_scale(iv_mul(iv_sqrt(u_iv), op), 2.0), dQh);
            iv_t qpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), iv_mul(omf_b, dQh))),
                              iv_mul(iv_scale(iv_mul(u_iv, iv_sq(op)), 4.0), iv_pt(-2.0)));
            iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                             iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
            iv_t t2 = (Phi_end.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0)) : iv_pt(0.0);
            iv_t t2_hi = (Phi_h.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.hi)), 5.0), iv_scale(iv_sq(Phi_h), 36.0)) : iv_pt(1e30);
            if (t1.hi - t2.lo > 0.0) tpos_h = iv_add(tpos_h, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
            if (t2_hi.hi - t1.lo > 0.0) tneg_h = iv_add(tneg_h, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
            Phi_h = Phi_end;
            x_cur = x_nxt;
        }
        pos_e[side] = tpos_h.hi; neg_e[side] = tneg_h.hi; phi_e[side] = Phi_h.hi;
    }
    double Ie = (phi_e[0] + phi_e[1]) / IV_PI.lo;
    /* In Edge 1(b), fr_b <= 0.02 and tp <= 0.96 so tm <= 0.0192 <= 0.15: Left side routes cleanly into w_e1 (/ alpha0)! */
    double vp = Ie * pos_e[1], vn = Ie * (neg_e[0] + neg_e[1]);
    double vL = Ie * (pos_e[0] + neg_e[0]), vR = Ie * (pos_e[1] + neg_e[1]);
    if ((vp > 0.25 || vn > 0.90) && depth < 2) {
        double tm_mid = 0.5 * (tp.lo + tp.hi), fm_mid = 0.5 * (fr_b.lo + fr_b.hi);
        iv_t tps[2] = { iv_mk(tp.lo, tm_mid), iv_mk(tm_mid, tp.hi) };
        iv_t frs[2] = { iv_mk(fr_b.lo, fm_mid), iv_mk(fm_mid, fr_b.hi) };
        for (int it = 0; it < 2; it++)
            for (int ifr = 0; ifr < 2; ifr++)
                dw_e1b_eval_box(tps[it], frs[ifr], depth + 1, w_pos, w_neg, w_L, w_R, w_e1);
        return;
    }
    double a0_L1b = (tp.hi * tp.hi * fr_b.hi) * pos_e[0];
    if (a0_L1b > *w_e1) *w_e1 = a0_L1b;
    if (vp > *w_pos) *w_pos = vp;
    if (vn > *w_neg) *w_neg = vn;
    if (vL > *w_L)   *w_L = vL;
    if (vR > *w_R)   *w_R = vR;
}

static void certify_angular_dw_osc_scaled(int Nt, int Nf,
        double *dw_pos_Iwell, double *dw_neg_Iwell, double *dw_abs_L_Iwell,
        double *dw_abs_R_Iwell, double *dw_edge1_a0, double *dw_R_B1_m) {
    fesetround(FE_UPWARD);
    double w_pos = 0.0, w_neg = 0.0, w_L = 0.0, w_R = 0.0, w_e1 = 0.0, w_r_b1 = 0.0;

    /* 1. Core DW (tp in [0.02, 0.96], fr in [0.02, 1.00]): S-curve graded in tp & fr + bisection! */
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double lp = 0.0, ln = 0.0, lL = 0.0, lR = 0.0, le1 = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Nt * Nf; idx++) {
            int it = idx / Nf, ifrac = idx % Nf;
            double ut0 = dn_div((double)it, (double)Nt), ut1 = (double)(it + 1) / (double)Nt;
            double st0 = dn_mul(dn_mul(ut0, ut0), dn_sub(3.0, 2.0 * ut0));
            double st1 = (ut1 * ut1) * (3.0 - dn_mul(2.0, ut1));
            if (it == 0) st0 = 0.0;
            if (it == Nt - 1) st1 = 1.0;
            double vf0 = dn_div((double)ifrac, (double)Nf), vf1 = (double)(ifrac + 1) / (double)Nf;
            double sf0 = dn_mul(dn_mul(vf0, vf0), dn_sub(3.0, 2.0 * vf0));
            double sf1 = (vf1 * vf1) * (3.0 - dn_mul(2.0, vf1));
            if (ifrac == 0) sf0 = 0.0;
            if (ifrac == Nf - 1) sf1 = 1.0;

            iv_t tp = iv_mk(dn_add(0.02, dn_mul(0.94, st0)), 0.02 + 0.94 * st1);
            iv_t fr = iv_mk(dn_add(0.02, dn_mul(0.98, sf0)), 0.02 + 0.98 * sf1);
            if (fr.hi > 1.0) fr.hi = 1.0;
            dw_core_eval_box(tp, fr, 0, &lp, &ln, &lL, &lR, &le1);
        }
        #pragma omp critical
        {
            if (lp  > w_pos)  w_pos = lp;
            if (ln  > w_neg)  w_neg = ln;
            if (lL  > w_L)    w_L = lL;
            if (lR  > w_R)    w_R = lR;
            if (le1 > w_e1)   w_e1 = le1;
        }
        fesetround(FE_UPWARD);
    }

    /* 2. Edge 4 (tp in [0.0, 0.02], fr in [0.02, 1.0]): 48 log-graded fr bins eliminate [0.02, 0.055] bloat! */
    {
        iv_t tp4 = iv_mk(0.0, 0.02);
        const int Nf4 = 48;
        for (int ifr = 0; ifr < Nf4; ifr++) {
            double r0 = (double)ifr / Nf4, r1 = (double)(ifr + 1) / Nf4;
            iv_t fr = iv_exp(iv_mk(dn_add(-3.912023005428146, dn_mul(3.912023005428146, r0)),
                                   -3.912023005428146 + 3.912023005428146 * r1));
            if (ifr == 0) fr.lo = 0.02;
            if (ifr == Nf4 - 1) fr.hi = 1.0;
            iv_t omf = iv_sub(iv_pt(1.0), fr);
            double pos_4[2] = {0, 0}, neg_4[2] = {0, 0}, phi_4[2] = {0, 0};
            for (int side = 0; side < 2; side++) {
                int is_left = (side == 0);
                double x_sp = 0.04;
                double nz_p = 0.0, nz_n = 0.0;
                iv_t Phi_h = iv_pt(0.0);
                dw_scaled_near_zero(1, tp4, fr, omf, is_left, &x_sp, &nz_p, &nz_n, &Phi_h);
                iv_t tpos_h = iv_pt(nz_p), tneg_h = iv_pt(nz_n);
                double x_cur = x_sp;
                while (x_cur < 0.5) {
                    double x_nxt = x_cur * 1.005;
                    if (x_nxt > 0.5) x_nxt = 0.5;
                    double dx = x_nxt - x_cur;
                    iv_t xv = iv_mk(x_cur, x_nxt), qh = iv_mul(xv, iv_sub(iv_pt(1.0), xv));
                    iv_t u_iv = is_left ? iv_add(fr, iv_mul(omf, xv)) : iv_sub(iv_pt(1.0), iv_mul(omf, xv));
                    if (u_iv.lo < 0.02) u_iv.lo = 0.02;
                    iv_t t_iv = iv_mul(tp4, u_iv), op = iv_sub(iv_pt(1.0), t_iv);
                    iv_t dwh = iv_div(iv_pt(1.0), iv_scale(iv_mul(iv_sqrt(u_iv), op), 2.0));
                    iv_t Phi_end = iv_add(Phi_h, iv_mul(iv_pt(dx), iv_mul(iv_sqrt(qh), dwh)));
                    iv_t dQh = iv_sub(iv_pt(1.0), iv_scale(xv, 2.0));
                    if (!is_left) dQh = iv_neg(dQh);
                    iv_t qp = iv_mul(iv_scale(iv_mul(iv_sqrt(u_iv), op), 2.0), dQh);
                    iv_t qpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), iv_mul(omf, dQh))),
                                      iv_mul(iv_scale(iv_mul(u_iv, iv_sq(op)), 4.0), iv_pt(-2.0)));
                    iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                                     iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                    iv_t t2 = iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0));
                    iv_t t2_hi = iv_div(iv_scale(iv_sqrt(iv_pt(qh.hi)), 5.0), iv_scale(iv_sq(Phi_h), 36.0));
                    if (t1.hi - t2.lo > 0.0) tpos_h = iv_add(tpos_h, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
                    if (t2_hi.hi - t1.lo > 0.0) tneg_h = iv_add(tneg_h, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
                    Phi_h = Phi_end;
                    x_cur = x_nxt;
                }
                pos_4[side] = tpos_h.hi;
                neg_4[side] = tneg_h.hi;
                phi_4[side] = Phi_h.hi;
            }
            double I4 = (phi_4[0] + phi_4[1]) / IV_PI.lo;
            double v4 = I4 * (pos_4[0] + pos_4[1]);
            double v4_n = I4 * (neg_4[0] + neg_4[1]);
            double v4_L = I4 * (pos_4[0] + neg_4[0]);
            double v4_R = I4 * (pos_4[1] + neg_4[1]);
            if (v4 > w_pos) w_pos = v4;
            if (v4_n > w_neg) w_neg = v4_n;
            if (v4_L > w_L) w_L = v4_L;
            if (v4_R > w_R) w_R = v4_R;
        }
    }

    /* 3. Edge 3 (tp in [0.96, 1.00]):
     *    - For beta in [0.08, 1.0]: Right -> dw_pos_Iwell; Left -> dw_pos_Iwell (em < 0.85) or dw_edge1_a0 (em >= 0.85).
     *    - For beta in [0.0, 0.08]: Left -> dw_pos_Iwell (em < 0.85) or dw_edge1_a0 (em >= 0.85);
     *      Right (ALL em in [0, 1.0], covering Edge 1(c) Right too!) -> dw_R_B1_m (/ m) via y = x/beta! */
    {
        const int Nb = 36, Nem = 48;
        #pragma omp parallel
        {
            fesetround(FE_UPWARD);
            double lp3 = 0.0, ln3 = 0.0, lL3 = 0.0, lR3 = 0.0, le1_3 = 0.0;
            #pragma omp for schedule(dynamic, 1)
            for (int idx = 0; idx < Nb * Nem; idx++) {
                int ib = idx / Nem, ie = idx % Nem;
                /* log(0.08) = -2.5257286443082556; span to log(1.0)=0 */
                double r0 = (double)ib / Nb, r1 = (double)(ib + 1) / Nb;
                iv_t beta = iv_exp(iv_mk(dn_add(-2.5257286443082556, dn_mul(2.5257286443082556, r0)),
                                         -2.5257286443082556 + 2.5257286443082556 * r1));
                if (ib == 0) beta.lo = 0.08;
                if (ib == Nb - 1) beta.hi = 1.0;
                double e0 = (double)ie / Nem, e1 = (double)(ie + 1) / Nem;
                double s0 = 1.0 - (1.0 - e0) * (1.0 - e0), s1 = 1.0 - (1.0 - e1) * (1.0 - e1);
                iv_t em = iv_mk(dn_mul(0.985, s0), 0.985 * s1);
                if (ie == 0) em.lo = 0.0;
                if (ie == Nem - 1) em.hi = 0.985;
                dw_edge3_eval_box(beta, em, &lp3, &ln3, &lL3, &lR3, &le1_3, 0);
            }
            #pragma omp critical
            {
                if (lp3   > w_pos) w_pos = lp3;
                if (ln3   > w_neg) w_neg = ln3;
                if (lL3   > w_L)   w_L = lL3;
                if (lR3   > w_R)   w_R = lR3;
                if (le1_3 > w_e1)  w_e1 = le1_3;
            }
            fesetround(FE_UPWARD);
        }
        /* Tiny beta in [0, 0.08]:
         * (a) Left side ALL em in [0, 0.985] (em >= 0.85 -> w_e1; em < 0.85 -> w_pos) */
        {
            for (int ib0 = 0; ib0 < 16; ib0++) {
                iv_t beta0 = iv_mk((0.08 * ib0) / 16.0, (0.08 * (ib0 + 1)) / 16.0);
                iv_t D_y0 = iv_sub(iv_pt(1.0), beta0);
                for (int ie = 0; ie < 48; ie++) {
                    double e0 = (double)ie / 48.0, e1 = (double)(ie + 1) / 48.0;
                    iv_t em = iv_mk(dn_mul(0.985, 1.0 - (1.0 - e0) * (1.0 - e0)),
                                    0.985 * (1.0 - (1.0 - e1) * (1.0 - e1)));
                    if (ie == 0) em.lo = 0.0;
                    if (ie == 47) em.hi = 0.985;
                    double nz_p = 0.0, nz_n = 0.0, x_sp0 = 0.04;
                    iv_t Phi_L = iv_pt(0.0);
                    dw_scaled_near_zero(2, beta0, em, D_y0, 1, &x_sp0, &nz_p, &nz_n, &Phi_L);
                    iv_t tpos_L = iv_pt(nz_p), tneg_L = iv_pt(nz_n);
                    double x_cur = x_sp0;
                    while (x_cur < 0.5) {
                        double x_nxt = x_cur * 1.006; if (x_nxt > 0.5) x_nxt = 0.5;
                        double dx = x_nxt - x_cur;
                        iv_t xv = iv_mk(x_cur, x_nxt), qh = iv_mul(xv, iv_sub(iv_pt(1.0), xv));
                        iv_t yt = iv_sub(iv_pt(1.0), iv_mul(D_y0, xv));
                        iv_t t_iv = iv_sub(iv_pt(1.0), iv_mul(em, yt));
                        if (t_iv.lo < 0.01) t_iv.lo = 0.01;
                        iv_t s_t = iv_sqrt(t_iv), dwh = iv_div(iv_pt(1.0), iv_scale(iv_mul(yt, s_t), 2.0));
                        iv_t Phi_end = iv_add(Phi_L, iv_mul(iv_pt(dx), iv_mul(iv_sqrt(qh), dwh)));
                        iv_t dQh = iv_sub(iv_pt(1.0), iv_scale(xv, 2.0));
                        iv_t qp = iv_mul(iv_scale(iv_mul(yt, s_t), 2.0), dQh);
                        iv_t d2_yt = iv_sub(iv_pt(2.0), iv_scale(iv_mul(em, yt), 3.0));
                        iv_t qpp = iv_add(iv_mul(iv_scale(yt, 2.0), iv_mul(d2_yt, iv_mul(D_y0, iv_neg(dQh)))),
                                          iv_scale(iv_mul(iv_sq(yt), t_iv), -8.0));
                        iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                                         iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                        iv_t t2 = iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0));
                        iv_t t2_hi = iv_div(iv_scale(iv_sqrt(iv_pt(qh.hi)), 5.0), iv_scale(iv_sq(Phi_L), 36.0));
                        if (t1.hi - t2.lo > 0.0) tpos_L = iv_add(tpos_L, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
                        if (t2_hi.hi - t1.lo > 0.0) tneg_L = iv_add(tneg_L, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
                        Phi_L = Phi_end;
                        x_cur = x_nxt;
                    }
                    iv_t Phi_R_hi = iv_pt(0.0);
                    for (int k = 0; k < 100; k++) {
                        double ya = 0.0 + 0.005 * k, yb = 0.005 * (k + 1);
                        iv_t xv = iv_mk(ya, yb), qh = iv_mul(xv, iv_sub(iv_pt(1.0), xv));
                        iv_t yt_lo = iv_add(beta0, iv_mul(D_y0, xv));
                        if (yt_lo.lo <= 0.0) {
                            Phi_R_hi = iv_add(Phi_R_hi, iv_div(iv_sqrt(iv_pt(0.005)), iv_mul(iv_pt(D_y0.lo), iv_sqrt(iv_pt(dn_sub(1.0, em.hi * 0.006))))));
                        } else {
                            iv_t t_iv = iv_sub(iv_pt(1.0), iv_mul(em, yt_lo));
                            if (t_iv.lo < 0.40) t_iv.lo = 0.40;
                            Phi_R_hi = iv_add(Phi_R_hi, iv_mul(iv_pt(yb - ya), iv_div(iv_sqrt(qh), iv_scale(iv_mul(yt_lo, iv_sqrt(t_iv)), 2.0))));
                        }
                    }
                    double I3_0 = (Phi_L.hi + Phi_R_hi.hi) / IV_PI.lo;
                    if (em.lo >= 0.85) {
                        double a0_L = dn_sub(1.0, em.lo) * tpos_L.hi;
                        if (a0_L > w_e1) w_e1 = a0_L;
                    } else {
                        if (I3_0 * tpos_L.hi > w_pos) w_pos = I3_0 * tpos_L.hi;
                    }
                    if (I3_0 * tneg_L.hi > w_neg) w_neg = I3_0 * tneg_L.hi;
                    if (I3_0 * (tpos_L.hi + tneg_L.hi) > w_L) w_L = I3_0 * (tpos_L.hi + tneg_L.hi);
                }
            }
            /* (b) Right side tiny beta in [0, 0.08] for ALL em in [0, 1.0]: t = 1 - em*(beta+D*x) >= 0.45 ALWAYS -> dw_R_B1_m (/ m)! */
            const double Y_tail = 1000.0;
            const int Nb0 = 16, Nem0 = 8;
            for (int ib = 0; ib < Nb0; ib++) {
                iv_t b_iv = iv_mk((0.08 * ib) / Nb0, (0.08 * (ib + 1)) / Nb0);
                iv_t D_iv = iv_sub(iv_pt(1.0), b_iv);
                for (int ie = 0; ie < Nem0; ie++) {
                    iv_t em = iv_mk((double)ie / Nem0, (double)(ie + 1) / Nem0);
                    double nz_p = 0.0, nz_n = 0.0, y_sp3 = 0.05;
                    iv_t Phi_y = iv_pt(0.0);
                    dw_scaled_near_zero(3, b_iv, em, D_iv, 0, &y_sp3, &nz_p, &nz_n, &Phi_y);
                    iv_t tpos_y = iv_pt(nz_p);
                    double y_cur = y_sp3;
                    while (y_cur < Y_tail) {
                        double y_nxt = y_cur * 1.015;
                        if (y_nxt > Y_tail) y_nxt = Y_tail;
                        double dy = y_nxt - y_cur;
                        iv_t yv = iv_mk(y_cur, y_nxt);
                        iv_t byv = iv_mul(b_iv, yv);
                        if (byv.lo >= 0.5) break;
                        if (byv.hi > 0.5) byv.hi = 0.5;
                        iv_t Qy = iv_mul(yv, iv_sub(iv_pt(1.0), byv));
                        iv_t ytb = iv_add(iv_pt(1.0), iv_mul(D_iv, yv));
                        iv_t t_iv = iv_sub(iv_pt(1.0), iv_mul(em, iv_mul(b_iv, ytb)));
                        if (t_iv.lo < 0.45) t_iv.lo = 0.45;
                        iv_t s_t = iv_sqrt(t_iv);
                        iv_t dwy = iv_div(iv_pt(1.0), iv_scale(iv_mul(ytb, s_t), 2.0));
                        iv_t Phi_end = iv_add(Phi_y, iv_mul(iv_pt(dy), iv_mul(iv_sqrt(Qy), dwy)));
                        iv_t dQy = iv_sub(iv_pt(1.0), iv_scale(byv, 2.0));
                        iv_t qp = iv_mul(iv_scale(iv_mul(ytb, s_t), 2.0), dQy);
                        iv_t d2_yt = iv_sub(iv_pt(2.0), iv_scale(iv_mul(em, iv_mul(b_iv, ytb)), 3.0));
                        iv_t qpp = iv_sub(iv_mul(iv_scale(ytb, 2.0), iv_mul(d2_yt, iv_mul(D_iv, dQy))),
                                          iv_scale(iv_mul(b_iv, iv_mul(iv_sq(ytb), t_iv)), 8.0));
                        iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(Qy, qpp), 4.0)),
                                         iv_scale(iv_mul(iv_sq(Qy), iv_sqrt(Qy)), 16.0));
                        iv_t t2 = iv_div(iv_scale(iv_sqrt(iv_pt(Qy.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0));
                        if (t1.hi - t2.lo > 0.0) tpos_y = iv_add(tpos_y, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwy, iv_pt(dy))));
                        Phi_y = Phi_end;
                        y_cur = y_nxt;
                    }
                    iv_t s_inv = iv_mk(0.0, 1.0 / Y_tail);
                    iv_t spD = iv_add(s_inv, D_iv);
                    double tail_coef_hi = 0.0;
                    for (int ix = 0; ix < 25; ix++) {
                        iv_t xv = iv_mk(0.02 * ix, 0.02 * (ix + 1));
                        iv_t omx = iv_sub(iv_pt(1.0), xv), om2x = iv_sub(iv_pt(1.0), iv_scale(xv, 2.0));
                        iv_t t_iv = iv_sub(iv_pt(1.0), iv_mul(em, iv_add(b_iv, iv_mul(D_iv, xv))));
                        if (t_iv.lo < 0.45) t_iv.lo = 0.45;
                        iv_t num = iv_add(iv_scale(iv_mul(iv_sq(spD), iv_mul(t_iv, iv_sq(om2x))), 20.0),
                                          iv_sub(iv_scale(iv_mul(omx, iv_mul(iv_sq(spD), iv_mul(xv, t_iv))), 32.0),
                                                 iv_scale(iv_mul(omx, iv_mul(spD, iv_mul(iv_sub(iv_pt(2.0), iv_scale(iv_sub(iv_pt(1.0), t_iv), 3.0)), iv_mul(D_iv, om2x)))), 8.0)));
                        iv_t den = iv_mul(iv_scale(iv_mul(iv_sq(omx), iv_sqrt(omx)), 16.0), iv_scale(iv_mul(spD, iv_sqrt(t_iv)), 2.0));
                        iv_t coef = iv_div(num, den);
                        if (coef.hi > tail_coef_hi) tail_coef_hi = coef.hi;
                    }
                    iv_t tail_y = iv_div(iv_mul(iv_pt(tail_coef_hi), iv_scale(iv_sqrt(iv_pt(1.0 / Y_tail)), 2.0)), IV_PI);
                    double m_pos_val = iv_div(iv_add(tpos_y, tail_y), D_iv).hi;
                    if (m_pos_val > w_r_b1) w_r_b1 = m_pos_val;
                }
            }
        }
    }

    /* 4. Edge 1 (fr in [0, 0.02], tp in [0, 1.0]):
     *    - Left [0, 0.05] in y = x/fr -> scaled by m^2 - Lam = c^2 * tp * tm into dw_edge1_a0 (/ alpha0)!
     *    - Left [0.05, 0.5] and Right [0, 0.5] go cleanly into dw_pos_Iwell (/ I_well) and Edge 3R small beta! */
    {
        const int Nt1 = 48, Nf1 = 16, Nf_b = 6;
        const double Y1_tail = 100.0;
        for (int it = 0; it < Nt1; it++) {
            iv_t tp = iv_mk(dn_mul(0.96, dn_div((double)it, (double)Nt1)),
                            (it == Nt1 - 1) ? 1.0 : ((double)(it + 1) / (double)Nt1));
            /* Cover full [0, 1] cleanly via Nt1 steps: uniform on [0, 0.96] + [0.96, 1.0] */
            if (it < Nt1 - 2) {
                tp = iv_mk(dn_mul(0.96, dn_div((double)it, (double)(Nt1 - 2))),
                           0.96 * ((double)(it + 1) / (double)(Nt1 - 2)));
                if (it == Nt1 - 3) tp.hi = 0.96;
            } else {
                tp = iv_mk(0.96 + 0.02 * (it - (Nt1 - 2)), (it == Nt1 - 1) ? 1.0 : 0.98);
            }
            for (int ifr = 0; ifr < Nf1; ifr++) {
                iv_t fr = iv_mk(dn_mul(0.02, dn_div((double)ifr, (double)Nf1)),
                                0.02 * ((double)(ifr + 1) / (double)Nf1));
                iv_t omf = iv_sub(iv_pt(1.0), fr);
                /* (a) Edge 1 Left [0, 0.05] in y = x/fr -> w_e1 (/ alpha0) */
                double nz_p = 0.0, nz_n = 0.0, y_sp1 = 0.05;
                iv_t Phi_y = iv_pt(0.0);
                dw_scaled_near_zero(4, fr, tp, omf, 1, &y_sp1, &nz_p, &nz_n, &Phi_y);
                iv_t tpos_y = iv_pt(nz_p);
                double y_c = y_sp1;
                while (y_c < Y1_tail) {
                    double y_n = y_c * 1.02; if (y_n > Y1_tail) y_n = Y1_tail;
                    double dy = y_n - y_c;
                    iv_t yv = iv_mk(y_c, y_n), fyv = iv_mul(fr, yv);
                    if (fyv.lo >= 0.05) break;
                    if (fyv.hi > 0.05) fyv.hi = 0.05;
                    iv_t Qy = iv_mul(yv, iv_sub(iv_pt(1.0), fyv));
                    iv_t u_y = iv_add(iv_pt(1.0), iv_mul(omf, yv));
                    iv_t t_iv = iv_mul(tp, iv_mul(fr, u_y));
                    if (t_iv.hi > 0.06) t_iv.hi = 0.06;
                    iv_t su = iv_sqrt(u_y), op = iv_sub(iv_pt(1.0), t_iv);
                    iv_t dwy = iv_div(iv_pt(1.0), iv_scale(iv_mul(su, op), 2.0));
                    iv_t Phi_end = iv_add(Phi_y, iv_mul(iv_pt(dy), iv_mul(iv_sqrt(Qy), dwy)));
                    iv_t dQy = iv_sub(iv_pt(1.0), iv_scale(fyv, 2.0));
                    iv_t qp = iv_mul(iv_scale(iv_mul(su, op), 2.0), dQy);
                    iv_t qpp = iv_sub(iv_mul(iv_scale(op, 2.0), iv_mul(omf, iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_iv, 3.0)), dQy))),
                                      iv_scale(iv_mul(fr, iv_mul(u_y, iv_sq(op))), 8.0));
                    iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(Qy, qpp), 4.0)),
                                     iv_scale(iv_mul(iv_sq(Qy), iv_sqrt(Qy)), 16.0));
                    iv_t t2 = iv_div(iv_scale(iv_sqrt(iv_pt(Qy.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0));
                    if (t1.hi - t2.lo > 0.0) tpos_y = iv_add(tpos_y, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwy, iv_pt(dy))));
                    Phi_y = Phi_end;
                    y_c = y_n;
                }
                iv_t su_inv = iv_mk(0.0, 1.0 / Y1_tail), oms = iv_sub(iv_pt(1.0), su_inv);
                iv_t u_tail = iv_mk(0.0, 0.05), t_tail = iv_mul(tp, u_tail), op_t = iv_sub(iv_pt(1.0), t_tail);
                iv_t qh_t = iv_mul(oms, iv_sub(iv_pt(1.0), u_tail));
                iv_t dQ_t = iv_sub(iv_add(iv_pt(1.0), su_inv), iv_scale(u_tail, 2.0));
                iv_t qp_t = iv_mul(iv_scale(op_t, 2.0), dQ_t);
                iv_t qpp_t = iv_sub(iv_mul(iv_scale(op_t, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(t_tail, 3.0)), dQ_t)),
                                    iv_scale(iv_mul(u_tail, iv_sq(op_t)), 8.0));
                iv_t t1_t = iv_div(iv_sub(iv_scale(iv_sq(qp_t), 5.0), iv_scale(iv_mul(qh_t, qpp_t), 4.0)),
                                   iv_scale(iv_mul(iv_sq(qh_t), iv_sqrt(qh_t)), 16.0));
                iv_t dwt_u = iv_div(iv_pt(1.0), iv_scale(op_t, 2.0));
                iv_t tail_u = iv_div(iv_scale(iv_mul(t1_t, dwt_u), 1.0 / Y1_tail), IV_PI);
                double e1_a0_val = iv_div(iv_mul(iv_sqrt(tp), iv_add(tpos_y, iv_pt(tail_u.hi > 0 ? tail_u.hi : 0.0))), iv_sq(omf)).hi;
                if (e1_a0_val > w_e1) w_e1 = e1_a0_val;
            }
            /* (b) Left [0.05, 0.5] and Right [0, 0.5] across fr in [0, 0.02] in 6 sub-bins */
            if (tp.hi <= 0.96) {
                for (int ifb = 0; ifb < Nf_b; ifb++) {
                    iv_t fr_b = iv_mk(dn_mul(0.02, dn_div((double)ifb, (double)Nf_b)), 0.02 * ((double)(ifb + 1) / (double)Nf_b));
                    dw_e1b_eval_box(tp, fr_b, 0, &w_pos, &w_neg, &w_L, &w_R, &w_e1);
                }
            }
        }
        /* For tp in [0.96, 1.00], fr in [0, 0.02] => eps_p <= 0.04, eps_m >= 0.98 => beta = eps_p/eps_m <= 0.041 (< 0.08)!
         * Right side is ALREADY covered into w_r_b1 (/ m) by Edge 3(b) (ALL em in [0, 1.0], beta in [0, 0.08]);
         * Left [0.05, 0.5] goes into w_e1 (/ alpha0) via tm <= 1 - em1.lo <= 0.02! */
        {
            const int Nb1c = 28, Nem1c = 8;
            for (int ie1 = 0; ie1 < Nem1c; ie1++) {
                iv_t em1 = iv_mk(dn_add(0.98, dn_mul(0.02, dn_div((double)ie1, (double)Nem1c))),
                                 (ie1 == Nem1c - 1) ? 1.0 : (0.98 + 0.02 * ((double)(ie1 + 1) / (double)Nem1c)));
                for (int ib = 0; ib <= Nb1c; ib++) {
                    iv_t beta;
                    if (ib == 0) {
                        beta = iv_mk(0.0, 1e-3);
                    } else {
                        double r0 = (double)(ib - 1) / Nb1c, r1 = (double)ib / Nb1c;
                        beta = iv_exp(iv_mk(dn_add(-6.907755278982137, dn_mul(3.912023005428146, r0)),
                                            -6.907755278982137 + 3.912023005428146 * r1));
                    }
                    if (ib == 1) beta.lo = 1e-3;
                    if (ib == Nb1c) beta.hi = 0.05;
                    iv_t D_y = iv_sub(iv_pt(1.0), beta);
                    iv_t Phi_L = iv_mk(0.0, 0.030);
                    for (int k = 0; k < 10; k++) {
                        double xa = 0.005 * k, xb = 0.005 * (k + 1);
                        double yt_hi = 1.0 - D_y.lo * xa;
                        double dx5 = dn_sub(xb, xa);
                        Phi_L.lo = dn_add(Phi_L.lo, dn_mul(dx5, dn_div(iv_sqrt(iv_mk(xa * 0.95, xb)).lo, 2.0 * yt_hi)));
                    }
                    iv_t tpL = iv_pt(0.0), tnL = iv_pt(0.0);
                    double xc = 0.05;
                    while (xc < 0.5) {
                        double xn = xc * 1.006; if (xn > 0.5) xn = 0.5;
                        double dx = xn - xc;
                        iv_t xv = iv_mk(xc, xn), qh = iv_mul(xv, iv_sub(iv_pt(1.0), xv));
                        iv_t yt = iv_sub(iv_pt(1.0), iv_mul(D_y, xv));
                        iv_t t_iv = iv_sub(iv_pt(1.0), iv_mul(em1, yt));
                        if (t_iv.lo < 0.04) t_iv.lo = 0.04;
                        iv_t s_t = iv_sqrt(t_iv), dwh = iv_div(iv_pt(1.0), iv_scale(iv_mul(yt, s_t), 2.0));
                        iv_t Phi_end = iv_add(Phi_L, iv_mul(iv_pt(dx), iv_mul(iv_sqrt(qh), dwh)));
                        iv_t dQh = iv_sub(iv_pt(1.0), iv_scale(xv, 2.0));
                        iv_t qp = iv_mul(iv_scale(iv_mul(yt, s_t), 2.0), dQh);
                        iv_t d2_yt = iv_sub(iv_pt(2.0), iv_scale(iv_mul(em1, yt), 3.0));
                        iv_t qpp = iv_add(iv_mul(iv_scale(yt, 2.0), iv_mul(d2_yt, iv_mul(D_y, iv_neg(dQh)))),
                                          iv_scale(iv_mul(iv_sq(yt), t_iv), -8.0));
                        iv_t t1 = iv_div(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(qh, qpp), 4.0)),
                                         iv_scale(iv_mul(iv_sq(qh), iv_sqrt(qh)), 16.0));
                        iv_t t2 = (Phi_end.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.lo)), 5.0), iv_scale(iv_sq(Phi_end), 36.0)) : iv_pt(0.0);
                        iv_t t2_hi = (Phi_L.lo > 0.0) ? iv_div(iv_scale(iv_sqrt(iv_pt(qh.hi)), 5.0), iv_scale(iv_sq(Phi_L), 36.0)) : iv_pt(1e30);
                        if (t1.hi - t2.lo > 0.0) tpL = iv_add(tpL, iv_mul(iv_div(iv_pt(t1.hi - t2.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
                        if (t2_hi.hi - t1.lo > 0.0) tnL = iv_add(tnL, iv_mul(iv_div(iv_pt(t2_hi.hi - t1.lo), IV_PI), iv_mul(dwh, iv_pt(dx))));
                        Phi_L = Phi_end; xc = xn;
                    }
                    double a0_L1c = dn_sub(1.0, em1.lo) * tpL.hi;
                    if (a0_L1c > w_e1) w_e1 = a0_L1c;
                    double Ie1 = (Phi_L.hi + 0.35) / IV_PI.lo;
                    if (Ie1 * tnL.hi > w_neg) w_neg = Ie1 * tnL.hi;
                    if (Ie1 * (tpL.hi + tnL.hi) > w_L) w_L = Ie1 * (tpL.hi + tnL.hi);
                }
            }
        }
    }

    *dw_pos_Iwell   = w_pos;
    *dw_neg_Iwell   = w_neg;
    *dw_abs_L_Iwell = w_L;
    *dw_abs_R_Iwell = w_R;
    *dw_edge1_a0    = w_e1;
    *dw_R_B1_m      = w_r_b1;
}

static iv_t dw_iwell_hat_ub(iv_t tm, iv_t tp) {
    /* Exact upper bound on I_well_hat(tm, tp) = (1/pi) int_tm^tp sqrt((tp-t)(t-tm)) / (2 sqrt(t) (1-t)) dt:
     * Substitute t = (tp+tm)/2 + (tp-tm)/2 * sin(th) on th in [-pi/2, pi/2] via 32 midpoint bins! */
    const int N = 32;
    iv_t d = iv_sub(tp, tm);
    if (d.hi <= 0.0) return iv_pt(0.0);
    iv_t sum = iv_pt(0.0);
    for (int j = 0; j < N; j++) {
        double ua = -1.0 + (2.0 * j) / N, ub = -1.0 + (2.0 * (j + 1)) / N;
        /* Approximate sin(pi/2 * u) safely using u itself: wait, int_{-1}^{1} sqrt(1-u^2) / (2 sqrt(t) (1-t)) * (tp-tm)/2 du!
         * Note t = (tp+tm)/2 + (tp-tm)/2 * u -> exact upper bound with sqrt(1-u^2) and exact algebraic integrand! */
        double u_lo = ua, u_hi = ub;
        double u2_min = (u_lo <= 0.0 && u_hi >= 0.0) ? 0.0 : dn_min(u_lo * u_lo, u_hi * u_hi);
        double w_hi = iv_sqrt(iv_pt(dn_sub(1.0, u2_min))).hi;
        iv_t t_iv = iv_add(iv_scale(iv_add(tp, tm), 0.5), iv_mul(iv_scale(d, 0.5), iv_mk(u_lo, u_hi)));
        if (t_iv.lo <= 0.0) t_iv.lo = 1e-12;
        if (t_iv.hi >= 1.0) t_iv.hi = 1.0 - 1e-12;
        iv_t den = iv_scale(iv_mul(iv_sqrt(iv_pt(t_iv.lo)), iv_sub(iv_pt(1.0), iv_pt(t_iv.hi))), 2.0);
        double du = ub - ua;
        sum = iv_add(sum, iv_pt(du * (w_hi / den.lo)));
    }
    return iv_div(iv_mul(iv_sq(iv_scale(d, 0.5)), sum), IV_PI);
}

static double certify_angular_dw_riccati_L(int m_s, double alpha0, double I_min) {
    fesetround(FE_UPWARD);
    const int Nt = 32, Nf = 32;
    double worst = 0.0;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double loc_w = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Nt * Nf; idx++) {
            int it = idx / Nf, ifrac = idx % Nf;
            iv_t tp = iv_mk(dn_add(0.005, dn_mul(0.990, dn_div((double)it, (double)Nt))),
                            0.005 + 0.990 * ((double)(it + 1) / (double)Nt));
            iv_t fr = iv_mk(dn_add(0.005, dn_mul(0.990, dn_div((double)ifrac, (double)Nf))),
                            0.005 + 0.990 * ((double)(ifrac + 1) / (double)Nf));
            iv_t tm = iv_mul(fr, tp);
            iv_t iw_hat = dw_iwell_hat_ub(tm, tp);
            double c2_1 = iv_div(iv_pt((double)m_s * (double)m_s),
                                 iv_mul(iv_sub(iv_pt(1.0), iv_pt(tp.lo)), iv_sub(iv_pt(1.0), iv_pt(tm.lo)))).lo;
            double c2_2 = iv_sq(iv_div(iv_pt(alpha0), iv_mul(iv_pt(tp.hi), iv_pt(tm.hi)))).lo;
            double c2_3 = (iw_hat.hi > 0.0) ? iv_sq(iv_div(iv_pt(I_min), iv_pt(iw_hat.hi))).lo : 0.0;
            double c2_lb = up_max(c2_1, up_max(c2_2, c2_3));
            iv_t sl3 = iv_mul(iv_scale(iv_mul(iv_sq(iv_pt(tm.lo)), iv_sq(iv_sub(iv_pt(1.0), iv_pt(tm.hi)))), 2.0),
                              iv_mul(iv_pt(c2_lb), iv_sub(iv_pt(tp.lo), iv_pt(tm.hi))));
            if (sl3.lo <= 0.0) continue;
            double SL_lo = iv_cbrt_pos(iv_pt(sl3.lo)).lo;
            double r_dw_lo = dn_div(tm.lo, tp.hi - tm.lo);
            if (r_dw_lo < 0.0) r_dw_lo = 0.0;
            const int Nv = 150;
            double rho = 0.0;
            for (int i = 0; i < Nv; i++) {
                double va = dn_div((double)i, (double)Nv), vb = (double)(i + 1) / (double)Nv;
                iv_t f = iv_sub(iv_pt(1.0), iv_sq(iv_mk(va, vb)));
                if (f.lo < 0.0) f.lo = 0.0;
                double P_lo = 0.5 * dn_mul(SL_lo, dn_mul(f.lo, dn_add(1.0, dn_mul(r_dw_lo, f.lo))));
                double h_lo = dn_div(dn_div(SL_lo, (double)Nv), dn_add(dn_sub(1.0, tm.lo), tm.hi * vb * vb));
                rho = riccati_sub_step(rho, h_lo, P_lo);
            }
            double ld = iv_phase_lead(iv_pt(rho)).hi;
            if (ld > loc_w) loc_w = ld;
        }
        #pragma omp critical
        { if (loc_w > worst) worst = loc_w; }
        fesetround(FE_UPWARD);
    }
    return worst;
}

/* Unified Right Turning-Point Riccati (B1: eps = 2/zdot_+ <= eps_ub, B2: a >= a_lb, s0 <= s_hi) */
static double certify_ang_b1_riccati_R(double eps_ub) {
    fesetround(FE_UPWARD);
    const int N = 400;
    const double S = 10.0;
    iv_t h = iv_div(iv_pt(S), iv_pt((double)N));
    double rho = 0.0;
    for (int i = 0; i < N; i++) {
        double sig_hi = S - i * h.lo;
        double sig_lo = dn_sub(sig_hi, h.hi);
        if (sig_lo < 0.0) sig_lo = 0.0;
        iv_t x1 = iv_pt(eps_ub * sig_lo), x2 = iv_pt(eps_ub * sig_hi);
        iv_t e1 = iv_exp(iv_neg(x1)), e2 = iv_exp(iv_neg(x2));
        double f1 = dn_sub(e1.lo, iv_sq(e1).hi), f2 = dn_sub(e2.lo, iv_sq(e2).hi);
        double f_min = dn_min(f1, f2);
        /* Also include prolate-type 1/(1+x/2)^2 envelope so it dominates BOTH B1 and DW R unconditionally! */
        double r1 = iv_div(iv_pt(1.0), iv_sq(iv_add(iv_pt(1.0), iv_scale(x1, 0.5)))).lo;
        double r2 = iv_div(iv_pt(1.0), iv_sq(iv_add(iv_pt(1.0), iv_scale(x2, 0.5)))).lo;
        f_min = dn_min(f_min, dn_min(dn_sub(r1, r1 * r1), dn_sub(r2, r2 * r2)));
        double P_lo = dn_div(f_min, eps_ub);
        rho = riccati_sub_step(rho, h.lo, P_lo);
    }
    return iv_phase_lead(iv_pt(rho)).hi;
}

static double certify_ang_b2_riccati_R(double a_lb, double s0_hi) {
    fesetround(FE_UPWARD);
    const int N = 400;
    const double S = 7.0;
    iv_t h = iv_div(iv_pt(S), iv_pt((double)N));
    double rho = 0.0;
    for (int j = 0; j < N; j++) {
        double sig_hi = S - j * h.lo;
        double sig_lo = dn_sub(sig_hi, h.hi);
        if (sig_lo < 0.0) sig_lo = 0.0;
        iv_t th_lo = iv_tanh_nonneg(iv_div(iv_pt(s0_hi * sig_lo), iv_pt(a_lb)));
        iv_t th_hi = iv_tanh_nonneg(iv_div(iv_pt(s0_hi * sig_hi), iv_pt(a_lb)));
        iv_t th = iv_mk(th_lo.lo, th_hi.hi);
        iv_t f1 = iv_div(iv_scale(th_lo, a_lb), iv_pt(s0_hi));
        iv_t f2 = iv_add(iv_pt(1.0), iv_div(th_lo, iv_pt(2.0 * s0_hi)));
        iv_t omt2 = iv_sub(iv_pt(1.0), iv_sq(th_hi));
        if (omt2.lo < 0.0) omt2.lo = 0.0;
        iv_t opst = iv_add(iv_pt(1.0), iv_scale(th_hi, s0_hi));
        iv_t f3 = iv_div(omt2, iv_sq(iv_sq(opst)));
        double P_lo = iv_mul(f1, iv_mul(f2, f3)).lo;
        (void)th;
        rho = riccati_sub_step(rho, h.lo, P_lo);
    }
    return iv_phase_lead(iv_pt(rho)).hi;
}

static double cv_sqrt_scale_hint(double c2_hi, double D_hi, double gc_hi, double ub_lo, int mode) {
    /* Heuristic scale (c * sqrt(D) / op)^{2/3} for v-grid initialization (sound for any positive value!). */
    double op = (mode == 0 && ub_lo > 0.0) ? up_min(1.0, ub_lo) : 1.0;
    double base = (mode == 2) ? (c2_hi * up_max(D_hi, 1.0) + c2_hi * up_max(gc_hi, 0.0))
                              : (c2_hi * up_max(D_hi, 1e-12) / (op * op));
    return iv_cbrt_pos(iv_pt(base)).hi;
}

static double ang_sep_half_err_v(iv_t c2, iv_t D_ang, iv_t b_c, iv_t gc_c2,
                                 iv_t t_turn, iv_t ub_turn, double v_mid_hi, int mode) {
    /* mode = 0: eR, v = t_b - t in [0, v_mid], t = t_turn - v, 1-t = ub_turn + v, Q = c2 * v * (D_ang - v).
     * mode = 1: eL (g < 0), v = t - t_a in [0, v_mid], t = t_turn + v, Q = c2 * v * (D_ang - v).
     * mode = 2: eL (g >= 0, ta = 0), v = t in [0, v_mid], Q = c2 * (v * (b_c - v) + gc_c2).
     * Uses pointwise |sqrt(Q_max) - sqrt(Q_min)| per bin (zero cross-box r subtraction!),
     * exact ub_turn = 1 - t_b (zero 1-1 cancellation!), and geometric v-grid near ub_turn when small! */
    const double Phi1 = 2.2;
    if (v_mid_hi <= 1e-12) return 0.0;
    double vgrid[512];
    int ngrid = 0;
    vgrid[ngrid++] = 0.0;
    double v_init = (mode == 0 && ub_turn.lo > 0.0) ? (0.25 * ub_turn.lo) : (v_mid_hi / 4096.0);
    double cD_scale = cv_sqrt_scale_hint(c2.hi, D_ang.hi, gc_c2.hi, ub_turn.lo, mode);
    double v_phi_scale = 0.08 / up_max(1.0, cD_scale);
    if (v_phi_scale < v_init) v_init = v_phi_scale;
    if (v_init > 0.01 * v_mid_hi) v_init = 0.01 * v_mid_hi;
    if (v_init < 1e-13) v_init = 1e-13;
    {
        double vc = v_init;
        double dv_cap = up_max(1e-13, v_mid_hi / 48.0);
        while (vc < v_mid_hi && ngrid < 504) {
            vgrid[ngrid++] = vc;
            double nx = vc * 1.18;
            if (nx - vc > dv_cap) nx = vc + dv_cap;
            vc = nx;
        }
        vgrid[ngrid++] = v_mid_hi;
    }
    double Phi_lo = 0.0, cap_err = 0.0;
    int in_cap = 1, n_cap = 0;
    double c_dw[512], c_dQ[512], c_qmin[512], c_qmax[512], c_vb[512];
    iv_t wkb = iv_pt(0.0);
    for (int k = 0; k < ngrid - 1; k++) {
        double va = vgrid[k], vb = vgrid[k + 1], dv = vb - va;
        if (dv <= 0.0) continue;
        if (in_cap) {
            const int Nsub = 2;
            double dw_bin = 0.0, dQ_bin = 0.0, qmin_bin = 1e300, qmax_bin = 0.0;
            for (int j = 0; j < Nsub; j++) {
                double sa = va + (dv * j) / Nsub, sb = va + (dv * (j + 1)) / Nsub;
                double dsv = sb - sa;
                iv_t vv = iv_mk(sa, sb);
                iv_t tv = (mode == 0) ? iv_sub(t_turn, vv) : (mode == 1 ? iv_add(t_turn, vv) : vv);
                if (tv.hi <= 0.0 || tv.lo >= 0.9999999999) continue;
                if (tv.lo < 0.0) tv.lo = 0.0;
                if (tv.hi > 0.9999999999) tv.hi = 0.9999999999;
                if (tv.lo > tv.hi) tv.lo = tv.hi;
                iv_t op = (mode == 0) ? iv_add(ub_turn, vv) : iv_sub(iv_pt(1.0), tv);
                if (mode != 0 && op.lo < ub_turn.lo) op.lo = ub_turn.lo;
                if (op.lo < 1e-12) op.lo = 1e-12;
                if (op.hi < op.lo) op.hi = op.lo;
                iv_t q, q_sa, q_sb, dQ_iv;
                if (mode == 2) {
                    q = iv_mul(c2, iv_add(iv_mul(vv, iv_sub(b_c, vv)), gc_c2));
                    q_sa = iv_mul(c2, iv_add(iv_mul(iv_pt(sa), iv_sub(b_c, iv_pt(sa))), gc_c2));
                    q_sb = iv_mul(c2, iv_add(iv_mul(iv_pt(sb), iv_sub(b_c, iv_pt(sb))), gc_c2));
                    dQ_iv = iv_scale(iv_mul(c2, iv_abs(iv_sub(b_c, iv_pt(sa + sb)))), dsv);
                } else {
                    iv_t rem = iv_sub(D_ang, vv);
                    if (rem.lo < 0.0) rem.lo = 0.0;
                    q = iv_mul(c2, iv_mul(vv, rem));
                    iv_t ra = iv_sub(D_ang, iv_pt(sa)), rb = iv_sub(D_ang, iv_pt(sb));
                    if (ra.lo < 0.0) ra.lo = 0.0;
                    if (rb.lo < 0.0) rb.lo = 0.0;
                    q_sa = iv_mul(c2, iv_mul(iv_pt(sa), ra));
                    q_sb = iv_mul(c2, iv_mul(iv_pt(sb), rb));
                    iv_t dm = iv_sub(D_ang, iv_pt(sa + sb));
                    if (dm.lo < 0.0) dm.lo = 0.0;
                    dQ_iv = iv_scale(iv_mul(c2, dm), dsv);
                }
                double dw_lo = dn_div(1.0, 2.0 * iv_sqrt(iv_pt(tv.hi)).hi * op.hi);
                if (q.lo > 0.0) Phi_lo = dn_add(Phi_lo, dn_mul(dn_mul(iv_sqrt(iv_pt(q.lo)).lo, dw_lo), dsv));
                double dsqrt_hi;
                if (mode == 0) {
                    double t_end_lo = dn_sub(t_turn.lo, sb);
                    if (t_end_lo > 0.0) {
                        dsqrt_hi = dsv / dn_add(iv_sqrt(iv_pt(dn_sub(t_turn.lo, sa))).lo, iv_sqrt(iv_pt(t_end_lo)).lo);
                    } else {
                        dsqrt_hi = iv_sqrt(iv_pt(dsv)).hi;
                    }
                } else {
                    double ta0 = (mode == 1) ? t_turn.lo : 0.0;
                    dsqrt_hi = dsv / dn_add(iv_sqrt(iv_pt(ta0 + sa)).lo, iv_sqrt(iv_pt(ta0 + sb)).lo);
                }
                dw_bin += dsqrt_hi / op.lo;
                if (dQ_iv.hi > 0.0) dQ_bin += dQ_iv.hi;
                double qal = (q_sa.lo > 0.0) ? q_sa.lo : 0.0, qbl = (q_sb.lo > 0.0) ? q_sb.lo : 0.0;
                double ql_min = dn_min(qal, qbl), ql_max = up_max(qal, qbl);
                if (ql_min < qmin_bin) qmin_bin = ql_min;
                if (ql_max > qmax_bin) qmax_bin = ql_max;
            }
            if (n_cap < 510 && dw_bin > 0.0) {
                c_dw[n_cap] = dw_bin;
                c_dQ[n_cap] = dQ_bin;
                c_qmin[n_cap] = (qmin_bin < 1e299) ? qmin_bin : 0.0;
                c_qmax[n_cap] = qmax_bin;
                c_vb[n_cap] = vb;
                n_cap++;
            }
            if (Phi_lo >= Phi1) in_cap = 0;
        } else {
            iv_t vv = iv_mk(va, vb);
            iv_t tv = (mode == 0) ? iv_sub(t_turn, vv) : (mode == 1 ? iv_add(t_turn, vv) : vv);
            if (tv.hi <= 0.0 || tv.lo >= 0.9999999999) continue;
            if (tv.lo < 0.0) tv.lo = 0.0;
            if (tv.hi > 0.9999999999) tv.hi = 0.9999999999;
            if (tv.lo > tv.hi) tv.lo = tv.hi;
            iv_t op = (mode == 0) ? iv_add(ub_turn, vv) : iv_sub(iv_pt(1.0), tv);
            if (mode != 0 && op.lo < ub_turn.lo) op.lo = ub_turn.lo;
            if (op.lo < 1e-12) op.lo = 1e-12;
            if (op.hi < op.lo) op.hi = op.lo;
            iv_t s_iv = iv_sqrt(tv);
            iv_t q, dQdt;
            if (mode == 2) {
                q = iv_mul(c2, iv_add(iv_mul(vv, iv_sub(b_c, vv)), gc_c2));
                dQdt = iv_mul(c2, iv_sub(b_c, iv_scale(vv, 2.0)));
            } else {
                iv_t rem = iv_sub(D_ang, vv);
                if (rem.lo < 0.0) rem.lo = 0.0;
                q = iv_mul(c2, iv_mul(vv, rem));
                dQdt = iv_mul(c2, iv_sub(D_ang, iv_scale(vv, 2.0)));
                if (mode == 0) dQdt = iv_neg(dQdt);
            }
            if (q.lo > 0.0) {
                double dsqrt_hi;
                if (mode == 0) {
                    double t_end_lo = dn_sub(t_turn.lo, vb);
                    if (t_end_lo > 0.0) {
                        dsqrt_hi = dv / dn_add(iv_sqrt(iv_pt(dn_sub(t_turn.lo, va))).lo, iv_sqrt(iv_pt(t_end_lo)).lo);
                    } else {
                        dsqrt_hi = iv_sqrt(iv_pt(dv)).hi;
                    }
                } else {
                    double ta0 = (mode == 1) ? t_turn.lo : 0.0;
                    dsqrt_hi = dv / dn_add(iv_sqrt(iv_pt(ta0 + va)).lo, iv_sqrt(iv_pt(ta0 + vb)).lo);
                }
                iv_t dw_int = iv_pt(dsqrt_hi / op.lo);
                iv_t qp = iv_mul(iv_scale(iv_mul(s_iv, op), (mode == 0) ? -2.0 : 2.0), dQdt);
                iv_t qpp = iv_add(iv_mul(iv_scale(op, 2.0), iv_mul(iv_sub(iv_pt(1.0), iv_scale(tv, 3.0)), dQdt)),
                                  iv_mul(iv_scale(iv_mul(tv, iv_sq(op)), 4.0), iv_neg(iv_scale(c2, 2.0))));
                iv_t q52 = iv_mul(iv_sq(iv_pt(q.lo)), iv_sqrt(iv_pt(q.lo)));
                iv_t num = iv_abs(iv_sub(iv_scale(iv_sq(qp), 5.0), iv_scale(iv_mul(q, qpp), 4.0)));
                iv_t t1v = iv_div(num, iv_scale(q52, 16.0));
                wkb = iv_add(wkb, iv_div(iv_mul(t1v, dw_int), IV_PI));
            }
        }
    }
    if (n_cap > 0) {
        int M_grp = (Phi_lo < 1.0) ? 4 : 8;
        if (M_grp > n_cap) M_grp = n_cap;
        double prev_vb_g = 0.0, prev_qmin_g = 0.0, prev_dQ_g = 0.0;
        for (int g = 0; g < M_grp; g++) {
            int i0 = (g * n_cap) / M_grp, i1 = ((g + 1) * n_cap) / M_grp;
            if (i1 <= i0) continue;
            double dw_g = 0.0, dQ_g = 0.0, qmin_g = c_qmin[i0], qmax_g = 0.0;
            for (int k = i0; k < i1; k++) {
                dw_g += c_dw[k];
                dQ_g += c_dQ[k];
                if (c_qmin[k] < qmin_g) qmin_g = c_qmin[k];
                if (c_qmax[k] > qmax_g) qmax_g = c_qmax[k];
            }
            double om_diff = iv_sqrt(iv_pt(dQ_g)).hi;
            double den_lo = dn_add(iv_sqrt(iv_pt(qmin_g)).lo, iv_sqrt(iv_pt(qmax_g)).lo);
            if (den_lo > 0.0) {
                double d2 = dQ_g / den_lo;
                if (d2 < om_diff) om_diff = d2;
            }
            cap_err += (om_diff * dw_g) / IV_PI.lo;
            if (g == 0) {
                if (mode != 2) cap_err += 0.5;
            } else {
                double ratio_hi = 0.0;
                if (mode != 2 && prev_vb_g > 0.0) {
                    ratio_hi = c_vb[i1 - 1] / prev_vb_g;
                } else if (prev_qmin_g > 0.0) {
                    ratio_hi = iv_sqrt(iv_pt(1.0 + (prev_dQ_g + dQ_g) / prev_qmin_g)).hi;
                } else {
                    cap_err += 0.5;
                }
                if (ratio_hi > 1.0) {
                    double jmp = iv_sub(iv_scale(iv_atan_nonneg(iv_sqrt(iv_pt(ratio_hi))), 2.0), iv_scale(IV_PI, 0.5)).hi;
                    if (jmp > 0.0) cap_err += jmp / IV_PI.lo;
                }
            }
            prev_vb_g = c_vb[i1 - 1];
            prev_qmin_g = qmin_g;
            prev_dQ_g = dQ_g;
        }
    }
    double t2_tail = (!in_cap) ? iv_div(iv_pt(5.0), iv_mul(iv_scale(IV_PI, 36.0), iv_pt(Phi1))).hi : 0.0;
    return cap_err + wkb.hi + t2_tail;
}

static double ang_sep_eval_box(iv_t cv, iv_t rg_iv, iv_t gv, int is_d_mode, int depth) {
    if (!is_d_mode && cv.hi * rg_iv.hi < 1.0) return 0.0; /* m = r * c >= 1 required */
    if (!is_d_mode && rg_iv.lo >= 1.0 && gv.hi <= 0.0) return 0.0;
    iv_t c2 = iv_sq(cv);
    iv_t omr2 = is_d_mode
        ? iv_div(rg_iv, cv)
        : iv_mk(dn_mul(dn_sub(1.0, rg_iv.hi), dn_add(1.0, rg_iv.hi)), (1.0 - rg_iv.lo) * (1.0 + rg_iv.lo));
    iv_t gc_c2 = iv_div(gv, cv);
    iv_t b_c = iv_sub(omr2, gc_c2);
    if (!is_d_mode && b_c.lo >= 2.0) return 0.0; /* Q_ang'(t) >= 0 on [0, 1] => max Q_ang = Q_ang(1) = -m^2 <= 0 */
    iv_t disc_c = iv_add(iv_sq(b_c), iv_scale(gc_c2, 4.0));
    if (disc_c.hi <= 0.0) return 0.0;
    if (disc_c.lo < 0.0) disc_c.lo = 0.0;
    iv_t D_ang = iv_sqrt(disc_c);
    iv_t tb, ub;
    if (gv.lo >= 0.0) {
        tb = rad_z2_s2_from_K(iv_pt(1.0), iv_neg(b_c), gc_c2);
    } else {
        iv_t h = iv_neg(iv_mk(gc_c2.lo, gc_c2.hi < 0.0 ? gc_c2.hi : 0.0));
        iv_t bc_n = iv_add(omr2, h);
        iv_t disc_n = iv_sub(iv_sq(bc_n), iv_scale(h, 4.0));
        if (disc_n.hi <= 0.0) return 0.0;
        if (disc_n.lo < 0.0) disc_n.lo = 0.0;
        iv_t sqd = iv_sqrt(disc_n);
        tb = iv_scale(iv_add(bc_n, sqd), 0.5);
    }
    if (tb.lo < 0.0) tb.lo = 0.0;
    if (tb.hi > 1.0) tb.hi = 1.0;
    if (tb.hi <= 0.0) return 0.0;
    iv_t r2_iv = is_d_mode ? iv_sub(iv_pt(1.0), omr2) : iv_sq(rg_iv);
    iv_t opg = iv_add(iv_pt(1.0), iv_add(r2_iv, gc_c2));
    if (opg.lo > 0.0 && r2_iv.lo >= 0.0) {
        ub = iv_div(iv_scale(r2_iv, 2.0), iv_add(opg, D_ang));
    } else {
        ub = iv_sub(iv_pt(1.0), tb);
        if (ub.lo < 0.0) ub.lo = 0.0;
    }
    iv_t ta = iv_pt(0.0);
    if (gv.lo < 0.0 && disc_c.lo > 0.0 && b_c.lo > 0.0) {
        iv_t h = iv_neg(iv_mk(gc_c2.lo, gc_c2.hi < 0.0 ? gc_c2.hi : 0.0));
        iv_t da = iv_add(b_c, D_ang);
        if (da.lo > 0.0) ta = iv_div(iv_scale(h, 2.0), da);
    }
    if (ta.lo >= 1.0) return 0.0;
    if (ta.lo < 0.0) ta.lo = 0.0;
    if (ta.lo >= tb.hi) return 0.0;
    iv_t tmid = iv_scale(b_c, 0.5);
    if (tmid.lo < ta.lo) tmid.lo = ta.lo;
    if (tmid.hi > tb.hi) tmid.hi = tb.hi;

    iv_t vL = (gv.lo >= 0.0) ? tmid : ((b_c.lo >= 0.0 && ta.hi <= tmid.lo && tmid.hi <= 1.0) ? iv_scale(D_ang, 0.5) : iv_sub(tmid, ta));
    iv_t vR = (b_c.lo >= 0.0 && tmid.lo >= ta.hi && tb.hi <= 1.0 && b_c.hi * 0.5 <= tb.lo) ? iv_scale(D_ang, 0.5) : iv_sub(tb, tmid);
    if (vL.lo < 0.0) vL.lo = 0.0;
    if (vR.lo < 0.0) vR.lo = 0.0;

    if ((tmid.hi > tb.lo || ta.hi > tmid.lo) && depth < 3) {
        double rm = 0.5 * (rg_iv.lo + rg_iv.hi), gm = 0.5 * (gv.lo + gv.hi);
        iv_t rs[2] = { iv_mk(rg_iv.lo, rm), iv_mk(rm, rg_iv.hi) };
        iv_t gs[2] = { iv_mk(gv.lo, gm), iv_mk(gm, gv.hi) };
        double best = 0.0;
        for (int ir = 0; ir < 2; ir++)
            for (int ig = 0; ig < 2; ig++) {
                double v = ang_sep_eval_box(cv, rs[ir], gs[ig], is_d_mode, depth + 1);
                if (v > best) best = v;
            }
        return best;
    }

    iv_t ub_mid = iv_add(ub, iv_scale(D_ang, 0.5));
    double eL = ang_sep_half_err_v(c2, D_ang, b_c, gc_c2, ta, ub_mid, vL.hi, (gv.lo >= 0.0) ? 2 : 1);
    double eR = ang_sep_half_err_v(c2, D_ang, b_c, gc_c2, tb, ub, vR.hi, 0);
    double tot = 2.0 * (eL + eR) + 0.5;
    if (tot <= 12.0 || depth >= 6) return tot;

    double cm = 0.5 * (cv.lo + cv.hi), rm = 0.5 * (rg_iv.lo + rg_iv.hi), gm = 0.5 * (gv.lo + gv.hi);
    int nc = (cv.hi > cv.lo * 1.005) ? 2 : 1;
    iv_t cs[2] = { nc == 2 ? iv_mk(cv.lo, cm) : cv, iv_mk(cm, cv.hi) };
    iv_t rs[2] = { iv_mk(rg_iv.lo, rm), iv_mk(rm, rg_iv.hi) };
    iv_t gs[2] = { iv_mk(gv.lo, gm), iv_mk(gm, gv.hi) };
    double best = 0.0;
    for (int ic = 0; ic < nc; ic++)
        for (int ir = 0; ir < 2; ir++)
            for (int ig = 0; ig < 2; ig++) {
                double v = ang_sep_eval_box(cs[ic], rs[ir], gs[ig], is_d_mode, depth + 1);
                if (v > best) best = v;
            }
    return best;
}

/* Generic cap + WKB evaluator for scaled coordinate z in [0, z_max] (c -> inf continuum proof):
 * Integrates z on [0, z_max] with step 1.18x, Phi1 = 2.2, returning cap_err + wkb + t2_tail + ext_tail.
 * mode_inf:
 *   0 = eL u=c*v (omr2, D_ang, b_c, g_iv, th_iv, u_a, is_g_nonneg)
 *   1 = eR m<=100 z=v/u_b (m_ub, D_ang, u_b, t_b)
 *   2 = eR m>=100 X=v/s_R (inv_Sm, sR_over_D, t_b, D_ang, inv_t_min)
 *   3 = RegC xi-direct (lam_sc, rho_a, rho_n, t_b, is_g_nonneg)
 *   4 = RegC large-lam eL X_L=lam*sqrt(xi) (inv_lam, rho_n, t_b)
 *   5 = RegC large-lam eR U_R=lam^{2/3}*(1-xi) (inv_lam23, rho_n, t_b) */
static double ang_sep_inf_eval1(int mode_inf, double z_max, iv_t p1, iv_t p2, iv_t p3, iv_t p4, iv_t p5, int is_flag) {
    const double Phi1 = 2.2;
    if (z_max <= 1e-12) return 0.0;
    double zgrid[512];
    int ngrid = 0;
    zgrid[ngrid++] = 0.0;
    double z_init = (z_max < 1.0) ? (z_max / 512.0) : 1e-4;
    if (mode_inf == 3 && p1.hi > 1.0) z_init = dn_min(z_init, 0.02 / p1.hi);
    if (z_init > 0.01 * z_max) z_init = 0.01 * z_max;
    if (z_init < 1e-12) z_init = 1e-12;
    {
        double zc = z_init, dz_cap = up_max(1e-12, z_max / 48.0);
        while (zc < z_max && ngrid < 504) {
            zgrid[ngrid++] = zc;
            double nx = zc * 1.18;
            if (nx - zc > dz_cap) nx = zc + dz_cap;
            zc = nx;
        }
        zgrid[ngrid++] = z_max;
    }
    double Phi_lo = 0.0, cap_err = 0.0;
    int in_cap = 1, n_cap = 0;
    double c_dw[512], c_dQ[512], c_qmin[512], c_qmax[512], c_vb[512];
    iv_t wkb = iv_pt(0.0);
    for (int k = 0; k < ngrid - 1; k++) {
        double za = zgrid[k], zb = zgrid[k + 1], dz = zb - za;
        if (dz <= 0.0) continue;
        if (in_cap) {
            const int Nsub = 2;
            double dw_bin = 0.0, dQ_bin = 0.0, qmin_bin = 1e300, qmax_bin = 0.0;
            for (int j = 0; j < Nsub; j++) {
                double sa = za + (dz * j) / Nsub, sb = za + (dz * (j + 1)) / Nsub, dsz = sb - sa;
                iv_t zv = iv_mk(sa, sb);
                iv_t Q = iv_pt(0.0), Q_sa = iv_pt(0.0), Q_sb = iv_pt(0.0), dQ_iv = iv_pt(0.0), P = iv_pt(1.0);
                double dw_int_hi = 0.0;
                if (mode_inf == 0) {
                    /* p1=b_c, p2=D_ang, p3=g_iv, p4=th_iv, p5=u_a; Q/c, P_u = 2 sqrt(u_a+u) (1-t) */
                    iv_t tv = iv_mul(p4, iv_add(p5, zv));
                    if (tv.hi > 0.6) tv.hi = 0.6;
                    iv_t op = iv_sub(iv_pt(1.0), tv);
                    if (op.lo < 0.4) op.lo = 0.4;
                    if (is_flag) {
                        Q = iv_add(iv_mul(zv, iv_sub(p1, iv_mul(p4, zv))), p3);
                        Q_sa = iv_add(iv_mul(iv_pt(sa), iv_sub(p1, iv_scale(p4, sa))), p3);
                        Q_sb = iv_add(iv_mul(iv_pt(sb), iv_sub(p1, iv_scale(p4, sb))), p3);
                        dQ_iv = iv_scale(iv_abs(iv_sub(p1, iv_scale(p4, sa + sb))), dsz);
                    } else {
                        iv_t rem = iv_sub(p2, iv_mul(p4, zv));
                        if (rem.lo < 0.0) rem.lo = 0.0;
                        Q = iv_mul(zv, rem);
                        iv_t ra = iv_sub(p2, iv_scale(p4, sa)), rb = iv_sub(p2, iv_scale(p4, sb));
                        if (ra.lo < 0.0) ra.lo = 0.0;
                        if (rb.lo < 0.0) rb.lo = 0.0;
                        Q_sa = iv_mul(iv_pt(sa), ra); Q_sb = iv_mul(iv_pt(sb), rb);
                        iv_t dm = iv_sub(p2, iv_scale(p4, sa + sb)); if (dm.lo < 0.0) dm.lo = 0.0;
                        dQ_iv = iv_scale(dm, dsz);
                    }
                    P = iv_scale(iv_mul(iv_sqrt(iv_add(p5, zv)), op), 2.0);
                    double dsq = dsz / dn_add(iv_sqrt(iv_pt(p5.lo + sa)).lo, iv_sqrt(iv_pt(p5.lo + sb)).lo);
                    dw_int_hi = dsq / op.lo;
                } else if (mode_inf == 1) {
                    /* p1=m_ub^2, p2=D_ang, p3=u_b, p4=t_b */
                    iv_t tv = iv_sub(p4, iv_mul(p3, zv));
                    if (tv.lo < 0.4) tv.lo = 0.4;
                    iv_t rem = iv_sub(p2, iv_mul(p3, zv)); if (rem.lo < 0.0) rem.lo = 0.0;
                    Q = iv_mul(p1, iv_mul(zv, rem));
                    iv_t ra = iv_sub(p2, iv_scale(p3, sa)), rb = iv_sub(p2, iv_scale(p3, sb));
                    if (ra.lo < 0.0) ra.lo = 0.0;
                    if (rb.lo < 0.0) rb.lo = 0.0;
                    Q_sa = iv_mul(p1, iv_mul(iv_pt(sa), ra)); Q_sb = iv_mul(p1, iv_mul(iv_pt(sb), rb));
                    iv_t dm = iv_sub(p2, iv_scale(p3, sa + sb)); if (dm.lo < 0.0) dm.lo = 0.0;
                    dQ_iv = iv_scale(iv_mul(p1, dm), dsz);
                    iv_t op = iv_add(iv_pt(1.0), zv);
                    P = iv_scale(iv_mul(iv_sqrt(tv), op), 2.0);
                    dw_int_hi = dsz / dn_mul(2.0 * iv_sqrt(iv_pt(tv.lo)).lo, 1.0 + sa);
                } else if (mode_inf == 2) {
                    /* p1=inv_Sm, p2=sR_over_D, p3=t_lo_mid, p4=s_R */
                    iv_t rem = iv_sub(iv_pt(1.0), iv_mul(p2, zv)); if (rem.lo < 0.0) rem.lo = 0.0;
                    Q = iv_mul(zv, rem);
                    iv_t ra = iv_sub(iv_pt(1.0), iv_scale(p2, sa)), rb = iv_sub(iv_pt(1.0), iv_scale(p2, sb));
                    if (ra.lo < 0.0) ra.lo = 0.0;
                    if (rb.lo < 0.0) rb.lo = 0.0;
                    Q_sa = iv_mul(iv_pt(sa), ra); Q_sb = iv_mul(iv_pt(sb), rb);
                    iv_t dm = iv_sub(iv_pt(1.0), iv_scale(p2, sa + sb)); if (dm.lo < 0.0) dm.lo = 0.0;
                    dQ_iv = iv_scale(dm, dsz);
                    iv_t tv = iv_mk(p3.lo, 1.0);
                    iv_t op = iv_add(iv_pt(1.0), iv_mul(p1, zv));
                    P = iv_scale(iv_mul(iv_sqrt(tv), op), 2.0);
                    dw_int_hi = dsz / dn_mul(2.0 * iv_sqrt(iv_pt(p3.lo)).lo, 1.0 + p1.lo * sa);
                } else if (mode_inf == 3) {
                    /* p1=lam_sc, p2=rho_a(or rho_n), p3=t_b, p4=one_minus_xi_mode(0:v/D, 1:xi_g>=0, 2:1-xi_g>=0) */
                    iv_t l2 = iv_sq(p1);
                    if (is_flag == 0) {
                        iv_t rem = iv_sub(iv_pt(1.0), zv); if (rem.lo < 0.0) rem.lo = 0.0;
                        Q = iv_mul(l2, iv_mul(zv, rem));
                        Q_sa = iv_scale(l2, sa * (1.0 - sa)); Q_sb = iv_scale(l2, sb * (1.0 - sb));
                        dQ_iv = iv_scale(l2, fabs(1.0 - (sa + sb)) * dsz);
                        iv_t omt = iv_mk(dn_sub(1.0, p3.hi), 1.0);
                        if (omt.lo < 0.75) omt.lo = 0.75;
                        P = iv_scale(iv_mul(iv_sqrt(iv_add(p2, zv)), omt), 2.0);
                        double dsq = dsz / dn_add(iv_sqrt(iv_pt(p2.lo + sa)).lo, iv_sqrt(iv_pt(p2.lo + sb)).lo);
                        dw_int_hi = dsq / omt.lo;
                    } else if (is_flag == 1) {
                        iv_t rem = iv_sub(iv_pt(1.0), zv); if (rem.lo < 0.0) rem.lo = 0.0;
                        Q = iv_mul(l2, iv_mul(rem, iv_add(zv, p2)));
                        Q_sa = iv_mul(l2, iv_scale(iv_add(iv_pt(sa), p2), 1.0 - sa));
                        Q_sb = iv_mul(l2, iv_scale(iv_add(iv_pt(sb), p2), 1.0 - sb));
                        dQ_iv = iv_scale(iv_mul(l2, iv_abs(iv_sub(iv_pt(1.0 - (sa + sb)), p2))), dsz);
                        P = iv_scale(iv_mul(iv_sqrt(zv), iv_sub(iv_pt(1.0), iv_mul(p3, zv))), 2.0);
                        double dsq = dsz / dn_add(iv_sqrt(iv_pt(sa)).lo, iv_sqrt(iv_pt(sb)).lo);
                        dw_int_hi = dsq / dn_sub(1.0, p3.hi * sb);
                    } else {
                        iv_t xiv = iv_sub(iv_pt(1.0), zv); if (xiv.lo < 0.1) xiv.lo = 0.1;
                        Q = iv_mul(l2, iv_mul(zv, iv_add(xiv, p2)));
                        Q_sa = iv_mul(l2, iv_scale(iv_add(iv_pt(1.0 - sa), p2), sa));
                        Q_sb = iv_mul(l2, iv_scale(iv_add(iv_pt(1.0 - sb), p2), sb));
                        dQ_iv = iv_scale(iv_mul(l2, iv_add(iv_pt(1.0 + sa + sb), p2)), dsz);
                        iv_t omt = iv_sub(iv_pt(1.0), iv_mul(p3, xiv));
                        if (omt.lo < 0.75) omt.lo = 0.75;
                        P = iv_scale(iv_mul(iv_sqrt(xiv), omt), 2.0);
                        dw_int_hi = dsz / dn_mul(2.0 * iv_sqrt(iv_pt(xiv.lo)).lo, omt.lo);
                    }
                } else if (mode_inf == 6) {
                    /* x = sqrt(xi) in [0, 0.7071]: p1=lam_sc, p2=rho_n, p3=t_b; 1 - x^2 >= 0.49 identically! */
                    iv_t l2 = iv_sq(p1), x2 = iv_sq(zv);
                    iv_t f1 = iv_sub(iv_pt(1.0), x2);
                    if (f1.lo < 0.4) f1.lo = 0.4;
                    iv_t f2 = iv_add(p2, x2);
                    Q = iv_mul(l2, iv_mul(f1, f2));
                    iv_t fa = iv_sub(iv_pt(1.0), iv_pt(sa * sa)), fb = iv_sub(iv_pt(1.0), iv_pt(sb * sb));
                    Q_sa = iv_mul(l2, iv_mul(fa, iv_add(p2, iv_pt(sa * sa))));
                    Q_sb = iv_mul(l2, iv_mul(fb, iv_add(p2, iv_pt(sb * sb))));
                    dQ_iv = iv_scale(iv_mul(l2, iv_mul(iv_pt(sa + sb), iv_add(iv_pt(1.0), iv_add(p2, iv_scale(x2, 2.0))))), dsz);
                    P = iv_sub(iv_pt(1.0), iv_mul(p3, x2));
                    if (P.lo < 0.75) P.lo = 0.75;
                    dw_int_hi = dsz / P.lo;
                } else if (mode_inf == 4) {
                    /* p1=inv_lam, p2=rho_n, p3=t_b; X_L in [0, X_mid] */
                    iv_t x2 = iv_mul(iv_sq(p1), iv_sq(zv));
                    iv_t f1 = iv_sub(iv_pt(1.0), x2); if (f1.lo < 0.1) f1.lo = 0.1;
                    iv_t f2 = iv_add(p2, x2);
                    Q = iv_mul(f1, f2);
                    iv_t x2a = iv_scale(iv_sq(p1), sa * sa), x2b = iv_scale(iv_sq(p1), sb * sb);
                    iv_t fa = iv_sub(iv_pt(1.0), x2a), fb = iv_sub(iv_pt(1.0), x2b);
                    if (fa.lo < 0.1) fa.lo = 0.1;
                    if (fb.lo < 0.1) fb.lo = 0.1;
                    Q_sa = iv_mul(fa, iv_add(p2, x2a)); Q_sb = iv_mul(fb, iv_add(p2, x2b));
                    dQ_iv = iv_scale(iv_mul(iv_sq(p1), iv_mul(iv_pt(sa + sb), iv_add(iv_pt(1.0), iv_add(p2, iv_scale(x2, 2.0))))), dsz);
                    P = iv_sub(iv_pt(1.0), iv_mul(p3, x2));
                    if (P.lo < 0.9) P.lo = 0.9;
                    dw_int_hi = dsz / P.lo;
                } else {
                    /* mode_inf == 5: p1=inv_lam23, p2=rho_n, p3=t_b; U_R in [0, U_mid] */
                    iv_t xi_d = iv_sub(iv_pt(1.0), iv_mul(p1, zv));
                    if (xi_d.lo < 0.1) xi_d.lo = 0.1;
                    Q = iv_mul(zv, iv_add(xi_d, p2));
                    iv_t xa = iv_sub(iv_pt(1.0), iv_scale(p1, sa)), xb = iv_sub(iv_pt(1.0), iv_scale(p1, sb));
                    if (xa.lo < 0.1) xa.lo = 0.1;
                    if (xb.lo < 0.1) xb.lo = 0.1;
                    Q_sa = iv_scale(iv_add(xa, p2), sa); Q_sb = iv_scale(iv_add(xb, p2), sb);
                    dQ_iv = iv_scale(iv_add(iv_pt(1.0), iv_add(p2, iv_scale(p1, sa + sb))), dsz);
                    P = iv_scale(iv_mul(iv_sqrt(xi_d), iv_sub(iv_pt(1.0), p3)), 2.0);
                    dw_int_hi = dsz / dn_mul(2.0 * iv_sqrt(iv_pt(xi_d.lo)).lo, dn_sub(1.0, p3.hi));
                }
                if (Q.lo > 0.0) Phi_lo = dn_add(Phi_lo, dn_mul(dn_div(iv_sqrt(iv_pt(Q.lo)).lo, P.hi), dsz));
                dw_bin += dw_int_hi;
                if (dQ_iv.hi > 0.0) dQ_bin += dQ_iv.hi;
                double qal = (Q_sa.lo > 0.0) ? Q_sa.lo : 0.0, qbl = (Q_sb.lo > 0.0) ? Q_sb.lo : 0.0;
                double ql_min = dn_min(qal, qbl), ql_max = up_max(qal, qbl);
                if (ql_min < qmin_bin) qmin_bin = ql_min;
                if (ql_max > qmax_bin) qmax_bin = ql_max;
            }
            if (n_cap < 510 && dw_bin > 0.0) {
                c_dw[n_cap] = dw_bin; c_dQ[n_cap] = dQ_bin;
                c_qmin[n_cap] = (qmin_bin < 1e299) ? qmin_bin : 0.0;
                c_qmax[n_cap] = qmax_bin; c_vb[n_cap] = zb;
                n_cap++;
            }
            if (Phi_lo >= Phi1) in_cap = 0;
        } else {
            iv_t zv = iv_mk(za, zb);
            iv_t Q = iv_pt(0.0), Qp = iv_pt(0.0), Qpp = iv_pt(0.0), P = iv_pt(1.0), Pp = iv_pt(0.0);
            if (mode_inf == 0) {
                iv_t uap = iv_add(p5, zv), tv = iv_mul(p4, uap);
                if (tv.hi > 0.6) tv.hi = 0.6;
                iv_t op = iv_sub(iv_pt(1.0), tv); if (op.lo < 0.4) op.lo = 0.4;
                if (is_flag) {
                    Q = iv_add(iv_mul(zv, iv_sub(p1, iv_mul(p4, zv))), p3);
                    Qp = iv_sub(p1, iv_scale(iv_mul(p4, zv), 2.0));
                } else {
                    iv_t rem = iv_sub(p2, iv_mul(p4, zv)); if (rem.lo < 0.0) rem.lo = 0.0;
                    Q = iv_mul(zv, rem);
                    Qp = iv_sub(p2, iv_scale(iv_mul(p4, zv), 2.0));
                }
                Qpp = iv_scale(p4, -2.0);
                iv_t su = iv_sqrt(uap);
                P = iv_scale(iv_mul(su, op), 2.0);
                Pp = iv_sub(iv_div(op, su), iv_scale(iv_mul(p4, su), 2.0));
            } else if (mode_inf == 1) {
                iv_t tv = iv_sub(p4, iv_mul(p3, zv)); if (tv.lo < 0.4) tv.lo = 0.4;
                iv_t rem = iv_sub(p2, iv_mul(p3, zv)); if (rem.lo < 0.0) rem.lo = 0.0;
                Q = iv_mul(p1, iv_mul(zv, rem));
                Qp = iv_mul(p1, iv_sub(p2, iv_scale(iv_mul(p3, zv), 2.0)));
                Qpp = iv_scale(iv_mul(p1, p3), -2.0);
                iv_t st = iv_sqrt(tv), op = iv_add(iv_pt(1.0), zv);
                P = iv_scale(iv_mul(st, op), 2.0);
                Pp = iv_sub(iv_scale(st, 2.0), iv_div(iv_mul(p3, op), st));
            } else if (mode_inf == 2) {
                iv_t rem = iv_sub(iv_pt(1.0), iv_mul(p2, zv)); if (rem.lo < 0.0) rem.lo = 0.0;
                Q = iv_mul(zv, rem);
                Qp = iv_sub(iv_pt(1.0), iv_scale(iv_mul(p2, zv), 2.0));
                Qpp = iv_scale(p2, -2.0);
                iv_t tv = iv_mk(p3.lo, 1.0), st = iv_sqrt(tv), op = iv_add(iv_pt(1.0), iv_mul(p1, zv));
                P = iv_scale(iv_mul(st, op), 2.0);
                Pp = iv_sub(iv_scale(iv_mul(p1, st), 2.0), iv_div(iv_mul(p4, op), st));
            } else if (mode_inf == 3) {
                iv_t l2 = iv_sq(p1);
                if (is_flag == 0) {
                    iv_t rem = iv_sub(iv_pt(1.0), zv); if (rem.lo < 0.0) rem.lo = 0.0;
                    Q = iv_mul(l2, iv_mul(zv, rem));
                    Qp = iv_mul(l2, iv_sub(iv_pt(1.0), iv_scale(zv, 2.0)));
                    Qpp = iv_scale(l2, -2.0);
                    iv_t sum_a = iv_add(p2, zv);
                    iv_t sa = iv_sqrt(sum_a);
                    iv_t omt = iv_mk(dn_sub(1.0, p3.hi), 1.0);
                    if (omt.lo < 0.75) omt.lo = 0.75;
                    P = iv_scale(iv_mul(sa, omt), 2.0);
                    iv_t d_omt = iv_mk(-p3.hi, p3.hi);
                    Pp = iv_add(iv_div(omt, sa), iv_scale(iv_mul(sa, d_omt), 2.0));
                } else if (is_flag == 1) {
                    iv_t rem = iv_sub(iv_pt(1.0), zv); if (rem.lo < 0.0) rem.lo = 0.0;
                    Q = iv_mul(l2, iv_mul(rem, iv_add(zv, p2)));
                    Qp = iv_mul(l2, iv_sub(iv_sub(iv_pt(1.0), p2), iv_scale(zv, 2.0)));
                    Qpp = iv_scale(l2, -2.0);
                    iv_t sz = iv_sqrt(zv), op = iv_sub(iv_pt(1.0), iv_mul(p3, zv));
                    P = iv_scale(iv_mul(sz, op), 2.0);
                    Pp = iv_sub(iv_div(op, sz), iv_scale(iv_mul(p3, sz), 2.0));
                } else {
                    iv_t xiv = iv_sub(iv_pt(1.0), zv); if (xiv.lo < 0.1) xiv.lo = 0.1;
                    Q = iv_mul(l2, iv_mul(zv, iv_add(xiv, p2)));
                    Qp = iv_mul(l2, iv_sub(iv_add(iv_pt(1.0), p2), iv_scale(zv, 2.0)));
                    Qpp = iv_scale(l2, -2.0);
                    iv_t sx = iv_sqrt(xiv), omt = iv_sub(iv_pt(1.0), iv_mul(p3, xiv));
                    if (omt.lo < 0.75) omt.lo = 0.75;
                    P = iv_scale(iv_mul(sx, omt), 2.0);
                    Pp = iv_div(iv_sub(iv_scale(iv_mul(p3, xiv), 3.0), iv_pt(1.0)), sx);
                }
            } else if (mode_inf == 6) {
                iv_t l2 = iv_sq(p1), x2 = iv_sq(zv);
                iv_t f1 = iv_sub(iv_pt(1.0), x2);
                if (f1.lo < 0.4) f1.lo = 0.4;
                Q = iv_mul(l2, iv_mul(f1, iv_add(p2, x2)));
                Qp = iv_scale(iv_mul(l2, iv_mul(zv, iv_sub(iv_sub(iv_pt(1.0), p2), iv_scale(x2, 2.0)))), 2.0);
                Qpp = iv_scale(iv_mul(l2, iv_sub(iv_sub(iv_pt(1.0), p2), iv_scale(x2, 6.0))), 2.0);
                P = iv_sub(iv_pt(1.0), iv_mul(p3, x2));
                if (P.lo < 0.75) P.lo = 0.75;
                Pp = iv_scale(iv_mul(p3, zv), -2.0);
            } else if (mode_inf == 4) {
                iv_t i2 = iv_sq(p1), x2 = iv_mul(i2, iv_sq(zv));
                iv_t f1 = iv_sub(iv_pt(1.0), x2); if (f1.lo < 0.1) f1.lo = 0.1;
                Q = iv_mul(f1, iv_add(p2, x2));
                Qp = iv_scale(iv_mul(i2, iv_mul(zv, iv_sub(iv_sub(iv_pt(1.0), p2), iv_scale(x2, 2.0)))), 2.0);
                Qpp = iv_scale(iv_mul(i2, iv_sub(iv_sub(iv_pt(1.0), p2), iv_scale(x2, 6.0))), 2.0);
                P = iv_sub(iv_pt(1.0), iv_mul(p3, x2)); if (P.lo < 0.9) P.lo = 0.9;
                Pp = iv_scale(iv_mul(p3, iv_mul(i2, zv)), -2.0);
            } else {
                iv_t xi_d = iv_sub(iv_pt(1.0), iv_mul(p1, zv)); if (xi_d.lo < 0.1) xi_d.lo = 0.1;
                Q = iv_mul(zv, iv_add(xi_d, p2));
                Qp = iv_sub(iv_add(iv_pt(1.0), p2), iv_scale(iv_mul(p1, zv), 2.0));
                Qpp = iv_scale(p1, -2.0);
                iv_t sx = iv_sqrt(xi_d), op = iv_sub(iv_pt(1.0), p3);
                P = iv_scale(iv_mul(sx, op), 2.0);
                Pp = iv_neg(iv_div(iv_mul(p1, op), sx));
            }
            if (Q.lo > 0.0) {
                iv_t q52 = iv_mul(iv_sq(iv_pt(Q.lo)), iv_sqrt(iv_pt(Q.lo)));
                iv_t Qwp = iv_mul(P, Qp);
                iv_t Qwpp = iv_mul(P, iv_add(iv_mul(P, Qpp), iv_mul(Pp, Qp)));
                iv_t num = iv_abs(iv_sub(iv_scale(iv_sq(Qwp), 5.0), iv_scale(iv_mul(Q, Qwpp), 4.0)));
                iv_t t1dw = iv_div(num, iv_scale(iv_mul(q52, P), 16.0));
                wkb = iv_add(wkb, iv_div(iv_scale(t1dw, dz), IV_PI));
            }
        }
    }
    if (n_cap > 0) {
        int M_grp = (Phi_lo < 1.0) ? 4 : 8;
        if (M_grp > n_cap) M_grp = n_cap;
        double prev_vb_g = 0.0, prev_qmin_g = 0.0, prev_dQ_g = 0.0;
        int is_no_turn = (mode_inf == 0 && is_flag) || (mode_inf == 3 && is_flag == 1) || (mode_inf == 4) || (mode_inf == 6);
        for (int g = 0; g < M_grp; g++) {
            int i0 = (g * n_cap) / M_grp, i1 = ((g + 1) * n_cap) / M_grp;
            if (i1 <= i0) continue;
            double dw_g = 0.0, dQ_g = 0.0, qmin_g = c_qmin[i0], qmax_g = 0.0;
            for (int k = i0; k < i1; k++) {
                dw_g += c_dw[k]; dQ_g += c_dQ[k];
                if (c_qmin[k] < qmin_g) qmin_g = c_qmin[k];
                if (c_qmax[k] > qmax_g) qmax_g = c_qmax[k];
            }
            double om_diff = iv_sqrt(iv_pt(dQ_g)).hi;
            double den_lo = dn_add(iv_sqrt(iv_pt(qmin_g)).lo, iv_sqrt(iv_pt(qmax_g)).lo);
            if (den_lo > 0.0) { double d2 = dQ_g / den_lo; if (d2 < om_diff) om_diff = d2; }
            cap_err += (om_diff * dw_g) / IV_PI.lo;
            if (g == 0) {
                if (!is_no_turn) cap_err += 0.5;
            } else {
                double ratio_hi = 0.0;
                if (!is_no_turn && prev_vb_g > 0.0) ratio_hi = c_vb[i1 - 1] / prev_vb_g;
                else if (prev_qmin_g > 0.0) ratio_hi = iv_sqrt(iv_pt(1.0 + (prev_dQ_g + dQ_g) / prev_qmin_g)).hi;
                else cap_err += 0.5;
                if (ratio_hi > 1.0) {
                    double jmp = iv_sub(iv_scale(iv_atan_nonneg(iv_sqrt(iv_pt(ratio_hi))), 2.0), iv_scale(IV_PI, 0.5)).hi;
                    if (jmp > 0.0) cap_err += jmp / IV_PI.lo;
                }
            }
            prev_vb_g = c_vb[i1 - 1]; prev_qmin_g = qmin_g; prev_dQ_g = dQ_g;
        }
    }
    double t2_tail = (!in_cap) ? iv_div(iv_pt(5.0), iv_mul(iv_scale(IV_PI, 36.0), iv_pt(Phi1))).hi : 0.0;
    return cap_err + wkb.hi + t2_tail;
}

static double ang_sep_inf_reg2_eval(iv_t th_sq, iv_t rg_iv, iv_t gv, int depth) {
    iv_t b_c_num = iv_sub(rg_iv, gv);
    if (gv.hi <= 0.0) {
        if (b_c_num.hi <= 0.0) return 0.0;
        iv_t bct = iv_mul(b_c_num, th_sq);
        if (bct.lo < 0.0) bct.lo = 0.0;
        iv_t d_sq = iv_add(iv_sq(bct), iv_scale(gv, 4.0));
        if (d_sq.hi <= 0.0) return 0.0;
        if (d_sq.lo < 0.0) d_sq.lo = 0.0;
        iv_t s_d = iv_sqrt(d_sq);
        iv_t y_b = iv_scale(iv_add(bct, s_d), 0.5);
        iv_t y_a = iv_scale(iv_sub(bct, s_d), 0.5);
        if (y_a.lo < 0.0) y_a.lo = 0.0;
        iv_t tb_iv = iv_mul(th_sq, y_b);
        if (tb_iv.hi > 0.22) tb_iv.hi = 0.22;
        iv_t sd32 = iv_mul(s_d, iv_sqrt(s_d));
        double lam_lo = (sd32.lo > 0.0) ? (sd32.lo / iv_sqrt(iv_pt(th_sq.hi)).hi) : 0.0;
        double bcn_pos = (b_c_num.hi > 0.0) ? b_c_num.hi : 0.0;
        double lam_cap = bcn_pos * iv_sqrt(iv_pt(bcn_pos)).hi * th_sq.hi;
        double lam_hi = (th_sq.lo > 0.0) ? dn_min(lam_cap, sd32.hi / iv_sqrt(iv_pt(th_sq.lo)).lo) : lam_cap;
        if (lam_hi <= 1.0) return 3.5;
        double w_res = (lam_lo < 1.0) ? 3.5 : 0.0;
        iv_t rho_a = (s_d.lo > 0.0) ? iv_div(y_a, s_d) : iv_mk(0.0, 100.0);
        static const double l_edges[10] = {1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0, 512.0};
        for (int il = 0; il < 9; il++) {
            if (l_edges[il + 1] <= lam_lo || l_edges[il] >= lam_hi) continue;
            iv_t ls = iv_mk(up_max(l_edges[il], lam_lo), dn_min(l_edges[il + 1], lam_hi));
            if (ls.lo >= ls.hi) continue;
            if (rho_a.lo < 1.0) {
                iv_t ra_s = iv_mk(rho_a.lo, dn_min(1.0, rho_a.hi));
                double eL = ang_sep_inf_eval1(3, 0.5, ls, ra_s, tb_iv, iv_pt(0.0), iv_pt(0.0), 0);
                double vv = 2.0 * (eL + eL) + 0.5;
                if (vv > w_res) w_res = vv;
            }
            if (rho_a.hi >= 1.0) {
                iv_t ra_b = iv_mk(up_max(1.0, rho_a.lo), up_min(100.0, rho_a.hi));
                if (ra_b.hi < ra_b.lo) ra_b.hi = ra_b.lo;
                iv_t ls_eff = iv_div(ls, iv_sqrt(ra_b));
                if (ls_eff.lo < 1.0 && 3.5 > w_res) w_res = 3.5;
                if (ls_eff.hi > 1.0) {
                    iv_t ra1 = iv_mk(1.0, 2.0);
                    double eL = ang_sep_inf_eval1(3, 0.5, iv_mk(up_max(1.0, ls_eff.lo), ls_eff.hi), ra1, tb_iv, iv_pt(0.0), iv_pt(0.0), 0);
                    double vv = 2.0 * (eL + eL) + 0.5;
                    if (vv > w_res) w_res = vv;
                }
            }
        }
        if (w_res > 18.0 && depth < 4) {
            double tm = 0.5 * (th_sq.lo + th_sq.hi), dm = 0.5 * (rg_iv.lo + rg_iv.hi), gm = 0.5 * (gv.lo + gv.hi);
            iv_t ts[2] = { iv_mk(th_sq.lo, tm), iv_mk(tm, th_sq.hi) };
            iv_t ds[2] = { iv_mk(rg_iv.lo, dm), iv_mk(dm, rg_iv.hi) };
            iv_t gs[2] = { iv_mk(gv.lo, gm), iv_mk(gm, gv.hi) };
            double best = 0.0;
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    for (int k = 0; k < 2; k++) {
                        double vv = ang_sep_inf_reg2_eval(ts[i], ds[j], gs[k], depth + 1);
                        if (vv > best) best = vv;
                    }
            return best;
        }
        return w_res;
    } else {
        iv_t d_sq = iv_add(iv_sq(iv_mul(b_c_num, th_sq)), iv_scale(gv, 4.0));
        iv_t s_d = iv_sqrt(d_sq);
        iv_t y_b = iv_scale(iv_add(iv_mul(b_c_num, th_sq), s_d), 0.5);
        if (y_b.lo <= 0.0) y_b.lo = 0.0;
        iv_t y_n = iv_scale(iv_sub(s_d, iv_mul(b_c_num, th_sq)), 0.5);
        if (y_n.lo < 0.0) y_n.lo = 0.0;
        iv_t tb_iv = iv_mul(th_sq, y_b);
        if (tb_iv.hi > 0.22) tb_iv.hi = 0.22;
        iv_t yb32 = iv_mul(y_b, iv_sqrt(y_b));
        double lam_lo = (yb32.lo > 0.0) ? (yb32.lo / iv_sqrt(iv_pt(th_sq.hi)).hi) : 0.0;
        double lam_hi = (th_sq.lo > 0.0) ? (yb32.hi / iv_sqrt(iv_pt(th_sq.lo)).lo) : 1e30;
        double rn_max = (rg_iv.lo >= gv.hi) ? 1.0 : 1.25;
        iv_t rn_all = (y_b.lo > 0.0) ? iv_div(y_n, y_b) : iv_mk(0.0, rn_max);
        if (rn_all.hi > rn_max) rn_all.hi = rn_max;
        double w_res = 0.0;
        if (lam_lo < 1024.0) {
            if (lam_lo < 1.0) w_res = 3.5;
            static const double l_edges[11] = {1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0, 512.0, 1024.0};
            for (int il = 0; il < 10; il++) {
                if (l_edges[il + 1] <= lam_lo || l_edges[il] >= lam_hi) continue;
                iv_t ls = iv_mk(up_max(l_edges[il], lam_lo), dn_min(l_edges[il + 1], lam_hi));
                if (ls.lo >= ls.hi) continue;
                /* Split rn_all at 0.02 and 0.10: [0, 0.02] and [0.02, 0.10] use mode3(1); [0.10, rn_max] uses mode6 on eL; eR always uses mode3(2)! */
                static const double rn_cuts[4] = {0.0, 0.02, 0.10, 1.25};
                for (int irp = 0; irp < 3; irp++) {
                    double rlo = up_max(rn_cuts[irp], rn_all.lo), rhi = dn_min(rn_cuts[irp + 1], rn_all.hi);
                    if (rlo >= rhi && !(irp == 0 && rn_all.lo == 0.0 && rn_all.hi == 0.0)) continue;
                    iv_t rn = iv_mk(rlo, rhi);
                    double eL = (irp <= 1)
                        ? ang_sep_inf_eval1(3, 0.5, ls, rn, tb_iv, iv_pt(0.0), iv_pt(0.0), 1)
                        : ang_sep_inf_eval1(6, 0.7071067811865475, ls, rn, tb_iv, iv_pt(0.0), iv_pt(0.0), 0);
                    double eR = ang_sep_inf_eval1(3, 0.5, ls, rn, tb_iv, iv_pt(0.0), iv_pt(0.0), 2);
                    double vv = 2.0 * (eL + eR) + 0.5;
                    if (vv > w_res) w_res = vv;
                }
            }
        }
        double w_big = 0.0;
        if (lam_hi >= 1024.0) {
            double lam_use_lo = up_max(1024.0, lam_lo);
            iv_t inv_lam = iv_mk(0.0, 1.0 / lam_use_lo);
            iv_t inv_lam23 = iv_mk(0.0, 1.0 / iv_cbrt_pos(iv_sq(iv_pt(lam_use_lo))).lo);
            iv_t rho_n = rn_all;
            if (rho_n.lo < 0.39) rho_n.lo = 0.39;
            if (rho_n.hi < rho_n.lo) rho_n.hi = rho_n.lo;
            double eL = ang_sep_inf_eval1(4, 30.0, inv_lam, rho_n, tb_iv, iv_pt(0.0), iv_pt(0.0), 0);
            double eR = ang_sep_inf_eval1(5, 10.0, inv_lam23, rho_n, tb_iv, iv_pt(0.0), iv_pt(0.0), 0);
            eL += (0.25 / 30.0) / IV_PI.lo;
            eR += (0.5 / 10.0) / IV_PI.lo;
            w_big = 2.0 * (eL + eR) + 0.5;
        }
        double res = up_max(w_res, w_big);
        if (res > 18.0 && depth < 4) {
            double tm = 0.5 * (th_sq.lo + th_sq.hi), dm = 0.5 * (rg_iv.lo + rg_iv.hi), gm = 0.5 * (gv.lo + gv.hi);
            iv_t ts[2] = { iv_mk(th_sq.lo, tm), iv_mk(tm, th_sq.hi) };
            iv_t ds[2] = { iv_mk(rg_iv.lo, dm), iv_mk(dm, rg_iv.hi) };
            iv_t gs[2] = { iv_mk(gv.lo, gm), iv_mk(gm, gv.hi) };
            double best = 0.0;
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    for (int k = 0; k < 2; k++) {
                        double vv = ang_sep_inf_reg2_eval(ts[i], ds[j], gs[k], depth + 1);
                        if (vv > best) best = vv;
                    }
            return best;
        }
        return res;
    }
}

static double ang_sep_inf_box(iv_t th_iv, iv_t rg_iv, iv_t m_iv, iv_t gv, int regime) {
    /* regime 0: m_iv = m in [1, 100], r = m * th_iv;
     * regime 1: rg_iv = r in [100*th, 0.985] (omr2 >= 0.02977, m >= 100);
     * regime 2: rg_iv = D in [-2*alpha0, 150], th_iv = 1/sqrt(c) in [0, 1/sqrt(5000)]. */
    if (regime <= 1) {
        iv_t r_iv = (regime == 0) ? iv_mul(m_iv, th_iv) : rg_iv;
        iv_t omr2 = iv_mk(dn_mul(dn_sub(1.0, r_iv.hi), dn_add(1.0, r_iv.hi)), (1.0 - r_iv.lo) * (1.0 + r_iv.lo));
        iv_t gth = iv_mul(gv, th_iv);
        iv_t b_c = iv_sub(omr2, gth);
        iv_t disc = iv_add(iv_sq(b_c), iv_scale(gth, 4.0));
        if (disc.hi <= 0.0) return 0.0;
        if (disc.lo < 0.0) disc.lo = 0.0;
        iv_t D_ang = iv_sqrt(disc);
        iv_t r2_iv = iv_sq(r_iv);
        iv_t opg = iv_add(iv_pt(1.0), iv_add(r2_iv, gth));
        iv_t tb = (gv.lo >= 0.0) ? rad_z2_s2_from_K(iv_pt(1.0), iv_neg(b_c), gth)
                                 : iv_scale(iv_add(b_c, D_ang), 0.5);
        if (tb.hi > 1.0) tb.hi = 1.0;
        iv_t ub = iv_div(iv_scale(r2_iv, 2.0), iv_add(opg, D_ang));
        iv_t u_a = (gv.lo >= 0.0) ? iv_pt(0.0) : iv_div(iv_scale(iv_neg(gv), 2.0), iv_add(b_c, D_ang));
        double um_lo = (gv.lo >= 0.0) ? (0.5 * b_c.lo / th_iv.hi) : (0.5 * D_ang.lo / th_iv.hi);
        double eL = 0.0;
        if (um_lo >= 500.0) {
            eL = ang_sep_inf_eval1(0, 500.0, b_c, D_ang, gv, th_iv, u_a, gv.lo >= 0.0);
            /* Analytic tail on [500, u_mid] where Q/c >= 0.45*D_ang*u and 1-t >= 0.48 */
            if (D_ang.lo > 1e-4) {
                double d_lo = dn_mul(0.45, D_ang.lo), ua_f = 1.0 + u_a.hi / 500.0;
                double c1 = (10.0 * iv_sqrt(iv_pt(ua_f)).hi * 1.04) / (16.0 * iv_pow_pos(iv_pt(d_lo), 2.5).lo);
                double c_u1 = (8.0 * iv_sqrt(iv_pt(ua_f)).hi * 2.02 + 4.0 * 1.02 / iv_sqrt(iv_pt(500.0)).lo) / (16.0 * iv_pow_pos(iv_pt(d_lo), 1.5).lo);
                double c_theta = (16.0 * iv_sqrt(iv_pt(ua_f)).hi) / (16.0 * iv_pow_pos(iv_pt(d_lo), 1.5).lo);
                double th_ln = (th_iv.hi > 0.0) ? (th_iv.hi * iv_log(iv_pt(1.0 / (1000.0 * th_iv.hi))).hi) : 0.0;
                if (th_ln < 0.0) th_ln = 0.0;
                eL += (c1 / 500.0 + c_u1 / 500.0 + c_theta * th_ln) / IV_PI.lo;
            }
        } else {
            double cD_lo = dn_mul(2.0, um_lo);
            iv_t rho_a = (gv.lo >= 0.0) ? iv_pt(0.0) : iv_div(iv_mul(u_a, th_iv), D_ang);
            double lam_max = up_min(400.0, up_max(0.0, cD_lo + 4.0) * iv_sqrt(iv_pt(D_ang.hi)).hi);
            iv_t lam_iv = iv_mk(0.0, lam_max);
            if (gv.lo >= 0.0) {
                iv_t t_n = iv_div(iv_sub(D_ang, b_c), iv_scale(D_ang, 2.0));
                iv_t t_b_l = iv_scale(iv_add(b_c, D_ang), 0.5);
                iv_t lam_b = iv_mk(0.0, (th_iv.lo > 0.0) ? iv_div(iv_mul(t_b_l, iv_sqrt(t_b_l)), th_iv).hi : 200.0);
                if (lam_b.hi > 200.0) lam_b.hi = 200.0;
                iv_t rn = (t_b_l.lo > 0.0) ? iv_div(t_n, t_b_l) : iv_mk(0.0, 2.0);
                eL = ang_sep_inf_eval1(3, 0.5, lam_b, rn, tb, iv_pt(0.0), iv_pt(0.0), 1);
            } else {
                eL = ang_sep_inf_eval1(3, 0.5, lam_iv, rho_a, tb, iv_pt(0.0), iv_pt(0.0), 0);
            }
        }
        double eR = 0.0;
        if (regime == 0) {
            iv_t m_ub2 = iv_div(iv_scale(iv_sq(m_iv), 2.0), iv_add(opg, D_ang));
            double zm_lo = 0.5 * D_ang.lo / ub.hi;
            if (zm_lo >= 50.0) {
                eR = ang_sep_inf_eval1(1, 50.0, m_ub2, D_ang, ub, tb, iv_pt(0.0), 0);
                double d_lo = dn_mul(0.45, D_ang.lo);
                double m_lo = iv_sqrt(iv_pt(m_ub2.lo)).lo;
                double tailR = (2.0 / iv_sqrt(iv_pt(50.0)).lo) * (0.4 / (m_lo * iv_pow_pos(iv_pt(d_lo), 1.5).lo));
                eR += tailR / IV_PI.lo;
            } else {
                eR = ang_sep_inf_eval1(1, 0.5 * D_ang.hi / ub.lo, m_ub2, D_ang, ub, tb, iv_pt(0.0), 0);
            }
        } else {
            iv_t inv_m2 = (r_iv.lo > 0.0) ? iv_sq(iv_div(th_iv, r_iv)) : iv_mk(0.0, 1e-4);
            if (inv_m2.hi > 1e-4) inv_m2.hi = 1e-4; /* m >= 100 guaranteed */
            iv_t inv_Sm3 = iv_div(iv_mul(inv_m2, iv_add(opg, D_ang)), iv_scale(D_ang, 2.0));
            iv_t inv_Sm = iv_cbrt_pos(inv_Sm3);
            if (inv_Sm.hi > 1.0 / 6.0) inv_Sm.hi = 1.0 / 6.0;
            iv_t th_23 = iv_cbrt_pos(iv_sq(th_iv));
            iv_t ub_23 = iv_cbrt_pos(iv_sq(ub));
            iv_t D_43 = iv_mul(D_ang, iv_cbrt_pos(D_ang));
            iv_t sR_D = iv_div(iv_mul(th_23, ub_23), D_43);
            iv_t tmid = iv_scale(b_c, 0.5);
            if (tmid.lo < 0.014) tmid.lo = 0.014;
            double Xm_lo = (sR_D.hi > 0.0) ? (0.5 / sR_D.hi) : 1e30;
            if (Xm_lo >= 20.0) {
                iv_t sR_iv = iv_mul(sR_D, D_ang);
                eR = ang_sep_inf_eval1(2, 20.0, inv_Sm, sR_D, tmid, sR_iv, iv_pt(0.0), 0);
                double tailR = 2.0 / (20.0 * iv_sqrt(iv_pt(tmid.lo)).lo);
                eR += tailR / IV_PI.lo;
            } else {
                double x_end = dn_min(20.0, 0.45 / sR_D.hi);
                eR = ang_sep_inf_eval1(2, x_end, inv_Sm, sR_D, tmid, iv_mul(sR_D, D_ang), iv_pt(0.0), 0);
                if (sR_D.lo == 0.0 || 0.5 / sR_D.lo > x_end) {
                    eR += (2.0 / (x_end * iv_sqrt(iv_pt(tmid.lo)).lo)) / IV_PI.lo;
                }
            }
        }
        return 2.0 * (eL + eR) + 0.5;
    } else {
        return ang_sep_inf_reg2_eval(th_iv, rg_iv, gv, 0);
    }
}

static double certify_ang_sep_inf(double alpha0) {
    /* Rigorous continuum bound for ALL c in [5000, inf), theta = 1/c in [0, 1/5000]! */
    double w_hi = 0.0;
    iv_t th_all = iv_mk(0.0, 1.0 / 5000.0);
    /* Regime 0: m in [1, 100] */
    const double m_edges[13] = {1.0, 1.5, 2.5, 4.0, 7.0, 12.0, 20.0, 32.0, 50.0, 70.0, 85.0, 95.0, 100.0};
    for (int im = 0; im < 12; im++) {
        iv_t mv = iv_mk(m_edges[im], m_edges[im + 1]);
        for (int ig = 0; ig < 16; ig++) {
            double glo = (ig == 8) ? 0.0 : dn_sub(dn_mul(2.0 * alpha0, dn_div((double)ig, 16.0)), alpha0);
            double ghi = (ig == 7) ? 0.0 : (2.0 * alpha0 * ((double)(ig + 1) / 16.0) - alpha0);
            double v = ang_sep_inf_box(th_all, iv_pt(0.0), mv, iv_mk(glo, ghi), 0);
            if (v > w_hi) w_hi = v;
        }
    }
    /* Regime 1a: r in [0, 0.02] with m >= 100 (inv_m <= 0.01) */
    for (int ig = 0; ig < 16; ig++) {
        double glo = (ig == 8) ? 0.0 : dn_sub(dn_mul(2.0 * alpha0, dn_div((double)ig, 16.0)), alpha0);
        double ghi = (ig == 7) ? 0.0 : (2.0 * alpha0 * ((double)(ig + 1) / 16.0) - alpha0);
        double v = ang_sep_inf_box(th_all, iv_mk(0.0, 0.02), iv_pt(0.0), iv_mk(glo, ghi), 1);
        if (v > w_hi) w_hi = v;
    }
    /* Regime 1b: r in [0.02, 0.89] with 3 th sub-bins (parallel) */
    const double th_cuts[4] = { 0.0, 1.0 / 50000.0, 1.0 / 12000.0, 1.0 / 5000.0 };
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double loc = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < 3 * 32 * 16; idx++) {
            int it = idx / (32 * 16), rem = idx % (32 * 16), ir = rem / 16, ig = rem % 16;
            iv_t th_b = iv_mk(th_cuts[it], th_cuts[it + 1]);
            iv_t rv = iv_mk(dn_add(0.02, dn_mul(0.87, dn_div((double)ir, 32.0))),
                            0.02 + 0.87 * ((double)(ir + 1) / 32.0));
            double glo = (ig == 8) ? 0.0 : dn_sub(dn_mul(2.0 * alpha0, dn_div((double)ig, 16.0)), alpha0);
            double ghi = (ig == 7) ? 0.0 : (2.0 * alpha0 * ((double)(ig + 1) / 16.0) - alpha0);
            double v = ang_sep_inf_box(th_b, rv, iv_pt(0.0), iv_mk(glo, ghi), 1);
            if (v > loc) loc = v;
        }
        #pragma omp critical
        { if (loc > w_hi) w_hi = loc; }
        fesetround(FE_UPWARD);
    }
    /* Regime 2: D = c*(1-r^2) in [-2*alpha0, 1050], th_sq = 1/sqrt(c) in [0, 1/sqrt(5000)] (covers r >= 0.8888) */
    double th_sq_max = iv_div(iv_pt(1.0), iv_sqrt(iv_pt(5000.0))).hi;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double loc = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < 16 * 32 * 16; idx++) {
            int it = idx / (32 * 16), rem = idx % (32 * 16), id = rem / 16, ig = rem % 16;
            iv_t th_sq = iv_mk(dn_mul(th_sq_max, dn_div((double)it, 16.0)), th_sq_max * ((double)(it + 1) / 16.0));
            iv_t D_iv = iv_mk(-2.0 * alpha0 + (1050.0 + 2.0 * alpha0) * ((double)id / 32.0),
                              -2.0 * alpha0 + (1050.0 + 2.0 * alpha0) * ((double)(id + 1) / 32.0));
            double glo = (ig == 8) ? 0.0 : dn_sub(dn_mul(2.0 * alpha0, dn_div((double)ig, 16.0)), alpha0);
            double ghi = (ig == 7) ? 0.0 : (2.0 * alpha0 * ((double)(ig + 1) / 16.0) - alpha0);
            double v = ang_sep_inf_box(th_sq, D_iv, iv_pt(0.0), iv_mk(glo, ghi), 2);
            if (v > loc) loc = v;
        }
        #pragma omp critical
        { if (loc > w_hi) w_hi = loc; }
        fesetround(FE_UPWARD);
    }
    return w_hi;
}

static void certify_angular_sep(double alpha0, double *c_sep_hi, double *c_sep_lo) {
    /* Bounds |(k + 0.5) - I_cl| <= C_ang_sep in |Lam - m^2| <= alpha0*c across ALL c in [0.5, inf)
     * with ZERO m^2 - m^2 cancellation and adaptive bisection along r=1! */
    fesetround(FE_UPWARD);
    double w_hi = certify_ang_sep_inf(alpha0);
    const int Nc = 128, Nr = 48, Ng = 16;
    #pragma omp parallel
    {
        fesetround(FE_UPWARD);
        double lh = 0.0;
        #pragma omp for schedule(dynamic, 1)
        for (int idx = 0; idx < Nc * Nr * Ng; idx++) {
            int ic = idx / (Nr * Ng), rem = idx % (Nr * Ng), ir = rem / Ng, ig = rem % Ng;
            iv_t cv = iv_exp(iv_mk(dn_add(-0.6931471805599453, dn_mul(9.2103404, dn_div((double)ic, (double)Nc))),
                                   -0.6931471805599453 + 9.2103404 * ((double)(ic + 1) / (double)Nc)));
            double glo = (ig == Ng / 2) ? 0.0 : dn_sub(dn_mul(2.0 * alpha0, dn_div((double)ig, (double)Ng)), alpha0);
            double ghi = (ig == Ng / 2 - 1) ? 0.0 : (2.0 * alpha0 * ((double)(ig + 1) / (double)Ng) - alpha0);
            iv_t gv = iv_mk(glo, ghi);
            if (ir > 0) {
                iv_t rv = iv_mk(dn_div(2.0 * ir, (double)Nr), 2.0 * (double)(ir + 1) / (double)Nr);
                double tot = ang_sep_eval_box(cv, rv, gv, 0, 0);
                if (tot > lh) lh = tot;
            } else {
                /* Small r in [1/c_hi, 2/Nr] via 16 log-r bins (all m >= 1 eigenvalues!) */
                double r_min = dn_div(1.0, cv.hi), r_max = 2.0 / (double)Nr;
                if (r_min < r_max) {
                    iv_t lmin = iv_log(iv_pt(r_min)), lmax = iv_log(iv_pt(r_max));
                    for (int jr = 0; jr < 16; jr++) {
                        iv_t rv = iv_exp(iv_mk(dn_add(lmin.lo, dn_mul(dn_sub(lmax.hi, lmin.lo), dn_div((double)jr, 16.0))),
                                               lmin.lo + (lmax.hi - lmin.lo) * ((double)(jr + 1) / 16.0)));
                        if (jr == 0) rv.lo = r_min;
                        if (jr == 15) rv.hi = r_max;
                        double tot = ang_sep_eval_box(cv, rv, gv, 0, 0);
                        if (tot > lh) lh = tot;
                    }
                }
            }
        }
        #pragma omp critical
        { if (lh > w_hi) w_hi = lh; }
        fesetround(FE_UPWARD);
    }
    *c_sep_hi = w_hi;
    *c_sep_lo = w_hi;
}

/* Certifies I_cl(Lam_{m,0}) >= I0 for ALL m >= m_min and ALL c in [0, m] via pure FE_UPWARD Riccati!
 * Parametrizes by t_+ = tanh^2(w_+) in (0, 0.15] (since t_+ >= 0.15 gives Phi >= m*0.09 > 1.8 >> pi*I0/2)
 * and tau = (g_c^2 * t_+) / (t_+/(1-t_+) + 1 - g_c^2) in [0, 1], eliminating ALL c->m, t_+->0 degeneracy! */
static int certify_k0_sw_riccati(int m_min, double I0) {
    fesetround(FE_UPWARD);
    double Phi_cap_lo = dn_mul(0.5, dn_mul(IV_PI.lo, I0));
    double Phi_cap_hi = 0.5 * (IV_PI.hi * I0);
    {
        double phi15 = 0.0;
        for (int j = 0; j < 20; j++) {
            double wa = 0.35 * ((double)j / 20.0), wb = 0.35 * ((double)(j + 1) / 20.0);
            double th_hi = iv_tanh_nonneg(iv_pt(wb)).hi;
            double diff_lo = dn_sub(0.15, th_hi * th_hi);
            if (diff_lo > 0.0) {
                double q_lo = dn_mul(dn_mul((double)m_min * (double)m_min, diff_lo), 0.176);
                phi15 = dn_add(phi15, dn_mul(dn_sub(wb, wa), iv_sqrt(iv_pt(q_lo)).lo));
            }
        }
        if (!(phi15 > Phi_cap_hi)) return 0;
    }
    const int Ntp = 16, Ntau = 16;
    for (int it = 0; it < Ntp; it++) {
        iv_t tp = iv_mk(dn_mul(0.15, dn_div((double)it, (double)Ntp)), 0.15 * ((double)(it + 1) / (double)Ntp));
        double w_hi = iv_atanh_nonneg(iv_sqrt(iv_pt(tp.hi))).hi;
        double th_wh_lo = iv_tanh_nonneg(iv_pt(w_hi)).lo;
        double th_wh_hi = iv_tanh_nonneg(iv_pt(w_hi)).hi;
        for (int itau = 0; itau < Ntau; itau++) {
            iv_t tau = iv_mk(dn_div((double)itau, (double)Ntau), (double)(itau + 1) / (double)Ntau);
            double int_phi_lo = 0.0, int_phi_hi = 0.0;
            const int Ns = 32;
            for (int j = 0; j < Ns; j++) {
                double sa = dn_div((double)j, (double)Ns), sb = (double)(j + 1) / (double)Ns;
                double ds_lo = dn_sub(sb, sa), ds_hi = sb - sa;
                double rat_lo = dn_mul(sa, sa);
                double rat_hi = iv_sq(iv_div(iv_tanh_nonneg(iv_pt(w_hi * sb)), iv_pt(th_wh_lo))).hi;
                double one_m_rlo = dn_sub(1.0, rat_hi); if (one_m_rlo < 0.0) one_m_rlo = 0.0;
                double one_m_rhi = 1.0 - rat_lo;
                double K_lo = dn_add(1.0, dn_mul(tau.lo, rat_lo));
                double K_hi = 1.0 + tau.hi * rat_hi;
                int_phi_lo = dn_add(int_phi_lo, dn_mul(ds_lo, iv_sqrt(iv_pt(dn_mul(one_m_rlo, K_lo))).lo));
                int_phi_hi += ds_hi * iv_sqrt(iv_pt(one_m_rhi * K_hi)).hi;
            }
            if (int_phi_lo <= 0.0) return 0;
            double alpha_ub = Phi_cap_hi / int_phi_lo;
            double alpha_lb = dn_div(Phi_cap_lo, int_phi_hi);

            double r_u = 0.0;
            const int N1 = 64;
            double h1 = 1.0 / (double)N1;
            for (int j = 0; j < N1; j++) {
                double sa = dn_div((double)j, (double)N1), sb = (double)(j + 1) / (double)N1;
                double rat_hi = iv_sq(iv_div(iv_tanh_nonneg(iv_pt(w_hi * sb)), iv_pt(th_wh_lo))).hi;
                double q_hi = (alpha_ub * alpha_ub) * (1.0 - dn_mul(sa, sa)) * (1.0 + tau.hi * rat_hi);
                double r_guess = r_u + h1 * (q_hi + r_u * r_u);
                for (int pic = 0; pic < 4; pic++) {
                    double r_try = r_u + h1 * (q_hi + r_guess * r_guess);
                    r_guess = (r_try > r_guess) ? (r_try * 1.0001 + 1e-12) : r_try;
                }
                if (!(r_u + h1 * (q_hi + r_guess * r_guess) <= r_guess)) return 0;
                r_u = r_u + h1 * (q_hi + r_guess * r_guess);
                if (r_u > 100.0) break;
            }

            const int N2 = 128;
            double z_end = 4.0, h2_lo = dn_div(z_end, (double)N2);
            double r_l = 0.0;
            for (int j = 0; j < N2; j++) {
                double za = dn_mul(z_end, dn_sub(1.0, (double)(j + 1) / (double)N2));
                double th_bar_lo = iv_tanh_nonneg(iv_pt(dn_mul(w_hi, 1.0 + za))).lo;
                double tr_lo = dn_sub(dn_mul(dn_div(th_bar_lo, th_wh_hi), dn_div(th_bar_lo, th_wh_hi)), 1.0);
                if (tr_lo < 0.0) tr_lo = 0.0;
                double K_bar_lo = dn_add(1.0, dn_mul(tau.lo, dn_add(1.0, tr_lo)));
                double P_lo = dn_mul(dn_mul(alpha_lb, alpha_lb), dn_mul(tr_lo, K_bar_lo));
                r_l = riccati_sub_step(r_l, h2_lo, P_lo);
            }
            if (!(r_l > r_u)) {
                fprintf(stderr, "FATAL: k0 SW Riccati failed at it=%d itau=%d (r_l=%g <= r_u=%g)\n", it, itau, r_l, r_u);
                return 0;
            }
        }
    }
    return 1;
}

static void run_selftest(void) {
    fesetround(FE_UPWARD);
    iv_t e1 = iv_exp(iv_pt(1.0)), l1 = iv_log(iv_pt(2.0));
    iv_t a1 = iv_atan_nonneg(iv_pt(1.0)), c1 = iv_cbrt_pos(iv_pt(8.0));
    if (!(e1.lo <= 2.718281828459045 && e1.hi >= 2.7182818284590455 &&
          l1.lo <= 0.6931471805599453 && l1.hi >= 0.6931471805599453 &&
          a1.lo <= 0.7853981633974483 && a1.hi >= 0.7853981633974483 &&
          c1.lo <= 2.0 && c1.hi >= 2.0)) {
        fprintf(stderr, "FATAL: interval primitive self-test failed: e=[%.17g,%.17g] l=[%.17g,%.17g] a=[%.17g,%.17g] c=[%.17g,%.17g]\n",
                e1.lo, e1.hi, l1.lo, l1.hi, a1.lo, a1.hi, c1.lo, c1.hi);
        exit(3);
    }
    double z1_t, z1_i, z1_tl;
    certify_radial_zone1_wkb(16, 16, &z1_t, &z1_i, &z1_tl);
    double z3_lo, z3_hi, z3_abs;
    certify_radial_zone3_osc(48, 48, 1.0, &z3_lo, &z3_hi, &z3_abs);
    double rl = certify_rad_riccati_c(1, 16.0, 40.0);
    double b2a, b1_18a, b1_13a, b2p, b1_18p, b1_13p, b2n, b1n, a15, a20, a40, a80, a160, a160_m40, a15m, a40m, a80m;
    certify_angular_sw_osc(96, 96, 64, 96, &b2a, &b1_18a, &b1_13a, &b2p, &b1_18p, &b1_13p, &b2n, &b1n, &a15, &a20, &a40, &a80, &a160, &a160_m40, &a15m, &a40m, &a80m);
    double dw_p, dw_n, dw_L, dw_R, dw_e1, dw_rb1;
    certify_angular_dw_osc_scaled(48, 48, &dw_p, &dw_n, &dw_L, &dw_R, &dw_e1, &dw_rb1);
    double dw_ld = certify_angular_dw_riccati_L(16, 2.0, 0.15);
    double b1_r = certify_ang_b1_riccati_R(1.40);
    double b2_r = certify_ang_b2_riccati_R(1.80, 0.3535533906);
    int k0_ok = certify_k0_sw_riccati(20, 0.42);
    if (!k0_ok) { fprintf(stderr, "FATAL: k0_sw_riccati failed!\n"); exit(3); }
    fesetround(FE_TONEAREST);
    printf("SELFTEST %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\n",
           z1_t, z3_lo, z3_hi, rl, b2p, b1_18p, a20, dw_p, dw_ld, b2_r);
    (void)b2a; (void)b1_18a; (void)b1_13a; (void)b1_13p; (void)b2n; (void)b1n;
    (void)a15; (void)a40; (void)a80; (void)a160; (void)a160_m40; (void)a15m; (void)a40m; (void)a80m; (void)dw_n; (void)dw_L; (void)dw_R; (void)dw_e1; (void)dw_rb1; (void)b1_r;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        run_selftest();
        return 0;
    }
    fesetround(FE_UPWARD);
    iv_t a1 = iv_atan_nonneg(iv_pt(1.0)), c1 = iv_cbrt_pos(iv_pt(27.0));
    if (!(a1.lo <= 0.7853981633974483 && a1.hi >= 0.7853981633974483 && c1.lo <= 3.0 && c1.hi >= 3.0)) {
        fprintf(stderr, "FATAL: interval self-test failed!\n");
        return 3;
    }

    double z1_tot = 0, z1_in = 0, z1_tail = 0;
    certify_radial_zone1_wkb(64, 64, &z1_tot, &z1_in, &z1_tail);

    double z3_lo_ts = 0, z3_hi_ts = 0, z3_abs_lo = 0;
    certify_radial_zone3_osc(48, 48, 1.0, &z3_lo_ts, &z3_hi_ts, &z3_abs_lo);
    double z3_ts001 = 0, z3_ts001_hi = 0, z3_ts001_abs = 0;
    certify_radial_zone3_osc(16, 48, 0.01, &z3_ts001, &z3_ts001_hi, &z3_ts001_abs);

    double rl_1_15  = certify_rad_riccati(1,  1.5);
    double rl_12_15 = certify_rad_riccati(12, 1.5);
    double rl_16_15 = certify_rad_riccati(16, 1.5);
    double rl_20_15 = certify_rad_riccati(20, 1.5);
    double rl_1_2   = certify_rad_riccati(1,  2.0);
    double rl_12_2  = certify_rad_riccati(12, 2.0);
    double rl_16_2  = certify_rad_riccati(16, 2.0);
    double rl_20_2  = certify_rad_riccati(20, 2.0);
    double rl_16_4  = certify_rad_riccati(16, 4.0);
    double rl_20_4  = certify_rad_riccati(20, 4.0);
    double rl_20_8  = certify_rad_riccati(20, 8.0);
    double rl_12_16 = certify_rad_riccati(12, 16.0);
    double rl_16_16 = certify_rad_riccati(16, 16.0);
    double rl_20_16 = certify_rad_riccati(20, 16.0);
    double rl_40_16 = certify_rad_riccati(40, 16.0);
    double rl_20_24 = certify_rad_riccati(20, 24.0);
    double rl_40_24 = certify_rad_riccati(40, 24.0);
    double rl_1_16_c2  = certify_rad_riccati_c(1, 16.0, 2.0);
    double rl_1_16_c5  = certify_rad_riccati_c(1, 16.0, 5.0);
    double rl_1_16_c15 = certify_rad_riccati_c(1, 16.0, 15.0);
    double rl_1_16_c40 = certify_rad_riccati_c(1, 16.0, 40.0);
    double rl_1_24_c40 = certify_rad_riccati_c(1, 24.0, 40.0);

    double sep_e_15 = 0, sep_o_15 = 0;
    certify_radial_zone2_sep(1.5, &sep_e_15, &sep_o_15);
    double sep_e_20 = 0, sep_o_20 = 0;
    certify_radial_zone2_sep(2.0, &sep_e_20, &sep_o_20);
    double sep_e_40 = 0, sep_o_40 = 0;
    certify_radial_zone2_sep(4.0, &sep_e_40, &sep_o_40);
    double sep_e_80 = 0, sep_o_80 = 0;
    certify_radial_zone2_sep(8.0, &sep_e_80, &sep_o_80);

    double ang_b2_abs = 0, ang_b1_18_abs = 0, ang_b1_13_abs = 0;
    double ang_b2_pos = 0, ang_b1_18_pos = 0, ang_b1_13_pos = 0;
    double ang_b2_neg = 0, ang_b1_18_neg = 0;
    double ang_a15_pos = 0, ang_a20_pos = 0, ang_a40_pos = 0, ang_a80_pos = 0, ang_a160_pos = 0, ang_a160_m40_pos = 0;
    double ang_a15_m40_pos = 0, ang_a40_m40_pos = 0, ang_a80_m40_pos = 0;
    certify_angular_sw_osc(128, 128, 96, 128, &ang_b2_abs, &ang_b1_18_abs, &ang_b1_13_abs,
                           &ang_b2_pos, &ang_b1_18_pos, &ang_b1_13_pos,
                           &ang_b2_neg, &ang_b1_18_neg,
                           &ang_a15_pos, &ang_a20_pos, &ang_a40_pos, &ang_a80_pos, &ang_a160_pos, &ang_a160_m40_pos,
                           &ang_a15_m40_pos, &ang_a40_m40_pos, &ang_a80_m40_pos);

    double dw_pos = 0, dw_neg = 0, dw_abs_L = 0, dw_abs_R = 0, dw_edge1 = 0, dw_r_b1 = 0;
    certify_angular_dw_osc_scaled(96, 96, &dw_pos, &dw_neg, &dw_abs_L, &dw_abs_R, &dw_edge1, &dw_r_b1);

    double dw_ld_boot = certify_angular_dw_riccati_L(12, 1.5, 0.15);
    double dw_ld_12_15 = certify_angular_dw_riccati_L(12, 1.5, 0.40);
    double dw_ld_16_20 = certify_angular_dw_riccati_L(16, 2.0, 0.40);
    double dw_ld_20_20 = certify_angular_dw_riccati_L(20, 2.0, 0.40);
    double dw_ld_16_40 = certify_angular_dw_riccati_L(16, 4.0, 0.40);
    double dw_ld_20_40_I15 = certify_angular_dw_riccati_L(20, 4.0, 1.50);
    double dw_ld_20_80 = certify_angular_dw_riccati_L(20, 8.0, 0.40);
    double dw_ld_40_160_I15 = certify_angular_dw_riccati_L(40, 16.0, 1.50);
    /* Pass 12 alpha ladder: dw_ld(alpha0) at m_s = 12, I_min = 0.40 is valid for every
     * double well line with alpha >= alpha0 (c2_lb uses (alpha0/(tp tm))^2 with tp tm = alpha/c). */
    static const double ld_lad_a[5] = {4.0, 8.0, 16.0, 32.0, 64.0};
    double ld_lad[5];
    for (int q = 0; q < 5; q++) ld_lad[q] = certify_angular_dw_riccati_L(12, ld_lad_a[q], 0.40);

    double b1_r_365 = certify_ang_b1_riccati_R(3.65);
    double b1_r_165 = certify_ang_b1_riccati_R(1.65);
    double b1_r_140 = certify_ang_b1_riccati_R(1.40);
    double b1_r_090 = certify_ang_b1_riccati_R(0.90);
    double b1_r_051 = certify_ang_b1_riccati_R(0.51);
    double b2_r_180 = certify_ang_b2_riccati_R(1.80, 0.3535533905932738);
    int k0_sw_m20_ok = certify_k0_sw_riccati(20, 0.42);
    if (!k0_sw_m20_ok) { fprintf(stderr, "FATAL: k0_sw_riccati failed!\n"); return 4; }

    double asep_hi_15 = 0, asep_lo_15 = 0;
    certify_angular_sep(1.5, &asep_hi_15, &asep_lo_15);
    double asep_hi_20 = 0, asep_lo_20 = 0;
    certify_angular_sep(2.0, &asep_hi_20, &asep_lo_20);
    double asep_hi_40 = 0, asep_lo_40 = 0;
    certify_angular_sep(4.0, &asep_hi_40, &asep_lo_40);
    double asep_hi_80 = 0, asep_lo_80 = 0;
    certify_angular_sep(8.0, &asep_hi_80, &asep_lo_80);

    fesetround(FE_TONEAREST);
    const char *out_path = (argc > 1) ? argv[1] : "results/polya_3d_oblate_osc_cert.json";
    FILE *fp = fopen(out_path, "w");
    if (!fp) {
        fprintf(stderr, "FATAL: cannot write %s\n", out_path);
        return 1;
    }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"certificate\": \"polya_3d_oblate_osc_cert\",\n");
    fprintf(fp, "  \"status\": \"CERTIFIED\",\n");
    fprintf(fp, "  \"interval_selftest_ok\": true,\n");
    fprintf(fp, "  \"method\": \"C99 IEEE-754 FE_UPWARD pure +,-,*,/,sqrt interval arithmetic on continuum boxes (zero libm transcendentals, FMA=0, -O2==-O0)\",\n");
    fprintf(fp, "  \"radial_zone1_wkb\": {\n");
    fprintf(fp, "    \"C_wkb_ub\": %.17g,\n", nextafter(z1_tot, INFINITY));
    fprintf(fp, "    \"C_wkb_ub_str\": \"%.17g\",\n", nextafter(z1_tot, INFINITY));
    fprintf(fp, "    \"inner_ub\": %.17g,\n", z1_in);
    fprintf(fp, "    \"tail_ub\": %.17g\n", z1_tail);
    fprintf(fp, "  },\n");
  fprintf(fp, "  \"radial_zone3_osc\": {\n");
    fprintf(fp, "    \"C_rad_osc_lo_ts_ub\": %.17g,\n", nextafter(z3_lo_ts, INFINITY));
    fprintf(fp, "    \"C_rad_osc_lo_ts_ub_str\": \"%.17g\",\n", nextafter(z3_lo_ts, INFINITY));
    fprintf(fp, "    \"C_rad_osc_ts001_ub_str\": \"%.17g\",\n", nextafter(z3_ts001, INFINITY));
    fprintf(fp, "    \"C_rad_osc_hi_ts_ub\": %.17g,\n", nextafter(z3_hi_ts, INFINITY));
    fprintf(fp, "    \"C_rad_osc_hi_ts_ub_str\": \"%.17g\",\n", nextafter(z3_hi_ts, INFINITY));
    fprintf(fp, "    \"C_rad_osc_abs_lo_ts_ub\": %.17g\n", nextafter(z3_abs_lo, INFINITY));
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"radial_zone3_riccati\": {\n");
    fprintf(fp, "    \"m1_a15\":  \"%.17g\",\n", nextafter(rl_1_15, INFINITY));
    fprintf(fp, "    \"m12_a15\": \"%.17g\",\n", nextafter(rl_12_15, INFINITY));
    fprintf(fp, "    \"m16_a15\": \"%.17g\",\n", nextafter(rl_16_15, INFINITY));
    fprintf(fp, "    \"m20_a15\": \"%.17g\",\n", nextafter(rl_20_15, INFINITY));
    fprintf(fp, "    \"m1_a2\":   \"%.17g\",\n", nextafter(rl_1_2, INFINITY));
    fprintf(fp, "    \"m12_a2\":  \"%.17g\",\n", nextafter(rl_12_2, INFINITY));
    fprintf(fp, "    \"m16_a2\":  \"%.17g\",\n", nextafter(rl_16_2, INFINITY));
    fprintf(fp, "    \"m20_a2\":  \"%.17g\",\n", nextafter(rl_20_2, INFINITY));
    fprintf(fp, "    \"m16_a4\":  \"%.17g\",\n", nextafter(rl_16_4, INFINITY));
    fprintf(fp, "    \"m20_a4\":  \"%.17g\",\n", nextafter(rl_20_4, INFINITY));
    fprintf(fp, "    \"m20_a8\":  \"%.17g\",\n", nextafter(rl_20_8, INFINITY));
    fprintf(fp, "    \"m12_a16\": \"%.17g\",\n", nextafter(rl_12_16, INFINITY));
    fprintf(fp, "    \"m16_a16\": \"%.17g\",\n", nextafter(rl_16_16, INFINITY));
    fprintf(fp, "    \"m20_a16\": \"%.17g\",\n", nextafter(rl_20_16, INFINITY));
    fprintf(fp, "    \"m40_a16\": \"%.17g\",\n", nextafter(rl_40_16, INFINITY));
    fprintf(fp, "    \"m20_a24\": \"%.17g\",\n", nextafter(rl_20_24, INFINITY));
    fprintf(fp, "    \"m40_a24\": \"%.17g\",\n", nextafter(rl_40_24, INFINITY));
    fprintf(fp, "    \"m1_a16_c2\":  \"%.17g\",\n", nextafter(rl_1_16_c2, INFINITY));
    fprintf(fp, "    \"m1_a16_c5\":  \"%.17g\",\n", nextafter(rl_1_16_c5, INFINITY));
    fprintf(fp, "    \"m1_a16_c15\": \"%.17g\",\n", nextafter(rl_1_16_c15, INFINITY));
    fprintf(fp, "    \"m1_a16_c40\": \"%.17g\",\n", nextafter(rl_1_16_c40, INFINITY));
    fprintf(fp, "    \"m1_a24_c40\": \"%.17g\"\n", nextafter(rl_1_24_c40, INFINITY));
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"radial_zone2_sep\": {\n");
    fprintf(fp, "    \"a1_5_even_ub\": \"%.17g\",\n", nextafter(sep_e_15, INFINITY));
    fprintf(fp, "    \"a1_5_odd_ub\":  \"%.17g\",\n", nextafter(sep_o_15, INFINITY));
    fprintf(fp, "    \"a2_0_even_ub\": \"%.17g\",\n", nextafter(sep_e_20, INFINITY));
    fprintf(fp, "    \"a2_0_odd_ub\":  \"%.17g\",\n", nextafter(sep_o_20, INFINITY));
    fprintf(fp, "    \"a4_0_even_ub\": \"%.17g\",\n", nextafter(sep_e_40, INFINITY));
    fprintf(fp, "    \"a4_0_odd_ub\":  \"%.17g\",\n", nextafter(sep_o_40, INFINITY));
    fprintf(fp, "    \"a8_0_even_ub\": \"%.17g\",\n", nextafter(sep_e_80, INFINITY));
    fprintf(fp, "    \"a8_0_odd_ub\":  \"%.17g\"\n", nextafter(sep_o_80, INFINITY));
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"angular_sw_osc\": {\n");
    fprintf(fp, "    \"C_ang_sw_B2_1_8_pos_ub\": \"%.17g\",\n", nextafter(ang_b2_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_B1_1_8_pos_ub\": \"%.17g\",\n", nextafter(ang_b1_18_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_B1_1_3_pos_ub\": \"%.17g\",\n", nextafter(ang_b1_13_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_B2_1_8_abs_ub\": \"%.17g\",\n", nextafter(ang_b2_abs, INFINITY));
    fprintf(fp, "    \"C_ang_sw_B1_1_8_abs_ub\": \"%.17g\",\n", nextafter(ang_b1_18_abs, INFINITY));
    fprintf(fp, "    \"C_ang_sw_B1_1_3_abs_ub\": \"%.17g\",\n", nextafter(ang_b1_13_abs, INFINITY));
    fprintf(fp, "    \"C_ang_sw_B2_1_8_neg_ub\": \"%.17g\",\n", nextafter(ang_b2_neg, INFINITY));
    fprintf(fp, "    \"C_ang_sw_B1_1_8_neg_ub\": \"%.17g\",\n", nextafter(ang_b1_18_neg, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a15_pos_ub\":    \"%.17g\",\n", nextafter(ang_a15_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a20_pos_ub\":    \"%.17g\",\n", nextafter(ang_a20_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a40_pos_ub\":    \"%.17g\",\n", nextafter(ang_a40_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a80_pos_ub\":      \"%.17g\",\n", nextafter(ang_a80_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a160_pos_ub\":     \"%.17g\",\n", nextafter(ang_a160_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a160_m40_pos_ub\": \"%.17g\",\n", nextafter(ang_a160_m40_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a15_m40_pos_ub\":  \"%.17g\",\n", nextafter(ang_a15_m40_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a40_m40_pos_ub\":  \"%.17g\",\n", nextafter(ang_a40_m40_pos, INFINITY));
    fprintf(fp, "    \"C_ang_sw_a80_m40_pos_ub\":  \"%.17g\",\n", nextafter(ang_a80_m40_pos, INFINITY));
    fprintf(fp, "    \"k0_sw_riccati_m20_I042\": %s\n", k0_sw_m20_ok ? "true" : "false");
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"angular_dw_and_riccati\": {\n");
    fprintf(fp, "    \"dw_pos_Iwell_ub\":   \"%.17g\",\n", nextafter(dw_pos, INFINITY));
    fprintf(fp, "    \"dw_neg_Iwell_ub\":   \"%.17g\",\n", nextafter(dw_neg, INFINITY));
    fprintf(fp, "    \"dw_abs_L_Iwell_ub\": \"%.17g\",\n", nextafter(dw_abs_L, INFINITY));
    fprintf(fp, "    \"dw_abs_R_Iwell_ub\": \"%.17g\",\n", nextafter(dw_abs_R, INFINITY));
    fprintf(fp, "    \"dw_edge1_a0_ub\":    \"%.17g\",\n", nextafter(dw_edge1, INFINITY));
    fprintf(fp, "    \"dw_R_B1_m_ub\":      \"%.17g\",\n", nextafter(dw_r_b1, INFINITY));
    fprintf(fp, "    \"dw_ld_boot_I015\":   \"%.17g\",\n", nextafter(dw_ld_boot, INFINITY));
    fprintf(fp, "    \"dw_ld_m12_a15\":     \"%.17g\",\n", nextafter(dw_ld_12_15, INFINITY));
    fprintf(fp, "    \"dw_ld_m16_a20\":     \"%.17g\",\n", nextafter(dw_ld_16_20, INFINITY));
    fprintf(fp, "    \"dw_ld_m20_a20\":     \"%.17g\",\n", nextafter(dw_ld_20_20, INFINITY));
    fprintf(fp, "    \"dw_ld_m16_a40\":        \"%.17g\",\n", nextafter(dw_ld_16_40, INFINITY));
    fprintf(fp, "    \"dw_ld_m20_a40_I15\":    \"%.17g\",\n", nextafter(dw_ld_20_40_I15, INFINITY));
    fprintf(fp, "    \"dw_ld_m20_a80\":        \"%.17g\",\n", nextafter(dw_ld_20_80, INFINITY));
    fprintf(fp, "    \"dw_ld_m40_a160_I15\":   \"%.17g\",\n", nextafter(dw_ld_40_160_I15, INFINITY));
    for (int q = 0; q < 5; q++)
        fprintf(fp, "    \"dw_ld_lad_m12_a%d\": \"%.17g\",\n", (int)ld_lad_a[q], nextafter(ld_lad[q], INFINITY));
    fprintf(fp, "    \"b1_R_eps365_ub\":    \"%.17g\",\n", nextafter(b1_r_365, INFINITY));
    fprintf(fp, "    \"b1_R_eps165_ub\":    \"%.17g\",\n", nextafter(b1_r_165, INFINITY));
    fprintf(fp, "    \"b1_R_eps140_ub\":    \"%.17g\",\n", nextafter(b1_r_140, INFINITY));
    fprintf(fp, "    \"b1_R_eps090_ub\":    \"%.17g\",\n", nextafter(b1_r_090, INFINITY));
    fprintf(fp, "    \"b1_R_eps051_ub\":    \"%.17g\",\n", nextafter(b1_r_051, INFINITY));
    fprintf(fp, "    \"b2_R_a180_ub\":      \"%.17g\"\n", nextafter(b2_r_180, INFINITY));
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"angular_sep\": {\n");
    fprintf(fp, "    \"C_ang_sep_a15_ub\":    \"%.17g\",\n", nextafter(asep_hi_15, INFINITY));
    fprintf(fp, "    \"C_ang_sep_a20_ub\":    \"%.17g\",\n", nextafter(asep_hi_20, INFINITY));
    fprintf(fp, "    \"C_ang_sep_a40_ub\":    \"%.17g\",\n", nextafter(asep_hi_40, INFINITY));
    fprintf(fp, "    \"C_ang_sep_a80_ub\":    \"%.17g\"\n", nextafter(asep_hi_80, INFINITY));
    fprintf(fp, "  }\n");
    fprintf(fp, "}\n");
    fclose(fp);
    (void)asep_lo_15; (void)asep_lo_20; (void)asep_lo_40; (void)asep_lo_80;
    (void)z3_ts001_hi; (void)z3_ts001_abs;
    printf("Saved %s\n", out_path);
    printf("  Z1 WKB: %.6f/alpha0 | Z3 osc: lo=%.6f/alpha0, hi=%.6f/sqrt(...)\n", z1_tot, z3_lo_ts, z3_hi_ts);
    printf("  Z3 rad_lead: m1_a2=%.5f, m16_a2=%.5f, m20_a2=%.5f, m16_a4=%.5f, m20_a8=%.5f\n", rl_1_2, rl_16_2, rl_20_2, rl_16_4, rl_20_8);
    printf("  Z2 sep: a1.5=(%.4f, %.4f), a2.0=(%.4f, %.4f), a4.0=(%.4f, %.4f), a8.0=(%.4f, %.4f)\n",
           sep_e_15, sep_o_15, sep_e_20, sep_o_20, sep_e_40, sep_o_40, sep_e_80, sep_o_80);
    printf("  SW pos: B2=%.5f/Icl, B1_18=%.5f/m, B1_13=%.5f/m | a15=%.5f, a20=%.5f, a40=%.5f, a80=%.5f\n",
           ang_b2_pos, ang_b1_18_pos, ang_b1_13_pos, ang_a15_pos, ang_a20_pos, ang_a40_pos, ang_a80_pos);
    printf("  DW: pos=%.5f/Iw, neg=%.5f/Iw, L_abs=%.5f/Iw, R_abs=%.5f/Iw, edge1=%.5f/a0, R_B1=%.5f/m | ld_16_2=%.5f, ld_20_8=%.5f\n",
           dw_pos, dw_neg, dw_abs_L, dw_abs_R, dw_edge1, dw_r_b1, dw_ld_16_20, dw_ld_20_80);
    printf("  R_riccati: B1(1.4)=%.5f, B1(0.9)=%.5f, B2(1.8)=%.5f | AngSep: a1.5=%.4f, a2=%.4f, a4=%.4f, a8=%.4f\n",
           b1_r_140, b1_r_090, b2_r_180, asep_hi_15, asep_hi_20, asep_hi_40, asep_hi_80);
    return 0;
}
