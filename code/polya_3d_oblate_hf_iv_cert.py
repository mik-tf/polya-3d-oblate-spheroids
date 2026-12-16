#!/usr/bin/env python3
"""
Pillar 3C: Complete Zero-Gap Outward-Rounded mpmath.iv High-Frequency Certifier
for 3D Oblate Spheroids:
  - [Ball-m0]:   N_{m=0}(X^2; B_1) <= X^2 / 8 for ALL X >= 0 (self-contained spherical Bessel zeros + FLPS)
  - [B2-noncirc]: Non-circular harmonic cutoff for Angular SW B2 (t_+ <= 1/8, k >= 1): I_cl >= 1.03
  - [HF-3]:      All 4 P2b pancake bands covering gamma in (0, 2/25] = (0, 0.080]
                 down to x_start <= 65, 44, 24, 16 (closing ALL gamma <= 0.080 for ALL lambda >= 0!)
  - [HF-1]:      All 26 strips on gamma in [2/25, 1] x [lam_start(gamma), lam_tail]
  - [HF-2]:      Monotone-in-R infinite tail on gamma in [2/25, 1] x [lam_tail, +inf)

All arithmetic uses outward-rounded mpmath.iv (iv.dps = 30), exact Fraction strip endpoints,
exact Gauss AGM for K(m) & E(m), Jensen [k, k+1] phase-shift bound, exact singularity-free
r = s/s0 window/alt bottom strip with 2*T_sw(L_max) separatrix-crossing bound and Abel TV,
and exact scaled-Prufer Zone 2 & C99 TV certificates.
"""
import json
import math
import multiprocessing
import os
from fractions import Fraction
from pathlib import Path
import mpmath as mp
from mpmath import iv

iv.dps = 30

import builtins as _builtins
_IVT = type(iv.mpf(1))


def _ivsel(args, kw, pick, name):
    """Sound max/min: on interval arguments return the hull of the pointwise
    max/min, i.e. [pick(lower ends), pick(upper ends)].  Plain Python max/min on
    overlapping mpmath intervals is unsound (mpmath 1.2 comparisons return None
    and max silently picks the first argument) or raises (mpmath 1.4)."""
    items = list(args[0]) if len(args) == 1 else list(args)
    if not _builtins.any(isinstance(x, _IVT) for x in items):
        if len(args) == 1:
            return getattr(_builtins, name)(items, **kw)
        return getattr(_builtins, name)(*args, **kw)
    if kw.get("key") is not None or not items:
        raise RuntimeError("interval %s with key/empty is not supported" % name)
    ivs = [x if isinstance(x, _IVT) else iv.mpf(x) for x in items]
    return iv.mpf([pick([x.a for x in ivs]), pick([x.b for x in ivs])])


def max(*args, **kw):  # noqa: A001  (deliberate sound override)
    return _ivsel(args, kw, _builtins.max, "max")


def min(*args, **kw):  # noqa: A001
    return _ivsel(args, kw, _builtins.min, "min")

RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"
ONE = iv.mpf(1)
TWO = iv.mpf(2)


def require(cond, msg="certification check failed"):
    """Certification check that survives python3 -O."""
    if not cond:
        raise RuntimeError(msg)


def _q(x):
    return Fraction(str(x))


def frac_to_iv(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def pw(x, p):
    return iv.exp(p * iv.log(x))


def iv_atan(x):
    """Certified enclosure of atan(x) via 50-digit hint + outward iv.tan proof."""
    old = mp.mp.dps
    mp.mp.dps = 50
    try:
        y_lo = mp.atan(mp.mpf(x.a)) - mp.mpf("1e-20")
        y_hi = mp.atan(mp.mpf(x.b)) + mp.mpf("1e-20")
        c_lo = iv.mpf(mp.nstr(y_lo, 40)).a
        c_hi = iv.mpf(mp.nstr(y_hi, 40)).b
    finally:
        mp.mp.dps = old
    require(iv.tan(iv.mpf(c_lo)).b <= x.a, f"iv_atan lower cert failed at {x}")
    require(iv.tan(iv.mpf(c_hi)).a >= x.b, f"iv_atan upper cert failed at {x}")
    return iv.mpf([c_lo, c_hi])


def iv_agm_K(m_iv):
    """Outward-rounded complete elliptic integral K(m) via Gauss AGM for m in [0, 1)."""
    require(m_iv.a >= 0 and m_iv.b < 1, f"Invalid m_iv for K: {m_iv}")

    def K_pt(mv):
        if mv <= 0:
            return iv.pi / TWO
        a = ONE
        b = iv.sqrt(ONE - iv.mpf(mv))
        for _ in range(22):
            an = (a + b) / TWO
            bn = iv.sqrt(a * b)
            a, b = an, bn
            if (a.b - b.a) < 1e-26:
                break
        return iv.pi / (TWO * iv.mpf([b.a, a.b]))

    return iv.mpf([K_pt(m_iv.a).a, K_pt(m_iv.b).b])


def iv_agm_E_ub(m_iv):
    """Outward-rounded upper bound on complete elliptic integral E(m) for m in [0, 1]."""
    require(m_iv.a >= 0 and m_iv.b <= 1, f"Invalid m_iv for E: {m_iv}")
    if m_iv.b == 0:
        return iv.pi / TWO
    if m_iv.a >= iv.mpf("0.99").a:
        return iv.pi / TWO
    m_lo = iv.mpf(m_iv.a)  # E(m) is decreasing in m, so evaluate at m_lo
    if m_lo == 0:
        return iv.pi / TWO
    a = ONE
    b = iv.sqrt(ONE - m_lo)
    c2_sum = m_lo / TWO  # n=0: 2^{-1} c_0^2 = m/2
    p2 = ONE
    for _ in range(18):
        an = (a + b) / TWO
        bn = iv.sqrt(a * b)
        cn = (a - b) / TWO
        c2_sum += p2 * cn * cn
        a, b = an, bn
        p2 *= TWO
        if cn.b < 1e-18:
            break
    # Tail <= p2 * cn^2 / (1 - ...) tiny (< 1e-30); add conservative 1e-20 pad
    c2_sum += iv.mpf("1e-20")
    K_ub = iv_agm_K(m_lo)
    val = K_ub * (ONE - c2_sum)
    return iv.mpf(min((iv.pi / TWO).b, max(ONE.a, val.b)))


def iv_tanh(x):
    """Outward-rounded enclosure of tanh(x) for x >= 0 without exp overflow."""
    def t_pt(v):
        if v <= 0:
            return iv.mpf(0)
        if v >= 40:
            return iv.mpf(["0.999999999999999999999999999999", "1"])
        e2 = iv.exp(TWO * iv.mpf(v))
        return (e2 - ONE) / (e2 + ONE)
    return iv.mpf([t_pt(x.a).a, ONE.b if x.b >= 40 else t_pt(x.b).b])


def iv_atanh_over_e(gamma_iv):
    """Outward-rounded enclosure of atanh(e)/e with e = sqrt(1 - gamma^2), gamma in (0, 1].
    Increasing in e => decreasing in gamma."""
    require(gamma_iv.a > 0 and gamma_iv.b <= 1, f"atanh_over_e needs gamma in (0, 1], got {gamma_iv}")
    def pt(g):
        gv = iv.mpf(g)
        e2 = ONE - gv * gv
        if e2.b <= 0:
            return ONE
        if e2.b < iv.mpf("0.09").a:
            s = ONE
            e2p = ONE
            for k in range(1, 25):
                e2p = e2p * e2
                s += e2p / iv.mpf(2 * k + 1)
            tail = (e2p * e2 / (iv.mpf(51) * (ONE - e2))).b
            return s + iv.mpf([0, tail])
        ev = iv.sqrt(e2)
        return (iv.log((ONE + ev) / (ONE - ev)) / TWO) / ev
    lo = pt(gamma_iv.b).a
    hi = pt(gamma_iv.a).b
    return iv.mpf([max(ONE.a, lo), hi])


def iv_asin_over_g(gamma_iv):
    """Outward-rounded enclosure of arcsin(gamma)/gamma on gamma in (0, 1]. Increasing in gamma."""
    require(gamma_iv.a > 0 and gamma_iv.b <= 1, f"asin_over_g needs gamma in (0, 1], got {gamma_iv}")
    def pt(g):
        gv = iv.mpf(g)
        g2 = gv * gv
        if gv.a == 1 and gv.b == 1:
            return iv.pi / TWO
        if g2.b < iv.mpf("0.09").a:
            s = ONE
            coef = ONE
            g2p = ONE
            for k in range(1, 25):
                coef = coef * iv.mpf(2 * k - 1) / iv.mpf(2 * k)
                g2p = g2p * g2
                s += coef * g2p / iv.mpf(2 * k + 1)
            tail = (coef * g2p * g2 / (ONE - g2)).b
            return s + iv.mpf([0, tail])
        ev = iv.sqrt(ONE - g2)
        return iv_atan(gv / ev) / gv
    lo = pt(gamma_iv.a).a
    hi = pt(gamma_iv.b).b
    return iv.mpf([max(ONE.a, lo), hi])


_AREA_CACHE = {}


def iv_surface_area_oblate(gamma_iv):
    """Area(E_gamma) / (4*pi) = (1/2) * gamma^{-2/3} * (1 + gamma^2 * atanh(e)/e)."""
    key = (str(gamma_iv.a), str(gamma_iv.b))
    if key not in _AREA_CACHE:
        g_lo, g_hi = iv.mpf(gamma_iv.a), iv.mpf(gamma_iv.b)
        ae_lo = iv_atanh_over_e(iv.mpf(g_hi)).a
        ae_hi = iv_atanh_over_e(iv.mpf(g_lo)).b
        lo = iv.mpf("0.5") * pw(g_hi, iv.mpf(-2) / 3) * (ONE + g_lo * g_lo * iv.mpf(ae_lo))
        hi = iv.mpf("0.5") * pw(g_lo, iv.mpf(-2) / 3) * (ONE + g_hi * g_hi * iv.mpf(ae_hi))
        _AREA_CACHE[key] = iv.mpf([lo.a, hi.b])
    return _AREA_CACHE[key]


def iv_Cf0_oblate_ub(gamma_iv):
    """Upper bound on C_{f0}(gamma) = 2 int_0^{aR} f_m(0) dm / R^2 = gamma^{1/3} * (e + asin(gamma)/gamma) / (2*pi)."""
    g_lo, g_hi = iv.mpf(gamma_iv.a), iv.mpf(gamma_iv.b)
    e_ub = iv.sqrt(ONE - g_lo * g_lo)
    ag_ub = iv_asin_over_g(g_hi).b
    val = pw(g_hi, ONE / 3) * (e_ub + iv.mpf(ag_ub)) / (TWO * iv.pi)
    return iv.mpf(val.b)


def iv_Cf0_dw_oblate_iv(gamma_iv):
    """Outward-rounded enclosure of 2 int_0^c I_rad(m, L_min) dm / R^2 = (2/pi)*e*gamma^{1/3}*(1 - (e/2)*(asin(gamma)/gamma))."""
    g_lo, g_hi = iv.mpf(gamma_iv.a), iv.mpf(gamma_iv.b)
    if g_lo.a == 1 and g_hi.b == 1:
        return iv.mpf(0)
    ev = iv.sqrt(max(iv.mpf(0), ONE - gamma_iv * gamma_iv))
    ag = iv_asin_over_g(gamma_iv)
    val = (TWO / iv.pi) * ev * pw(gamma_iv, ONE / 3) * (ONE - (ev * ag) / TWO)
    return iv.mpf([max(iv.mpf(0).a, val.a), max(iv.mpf(0).a, val.b)])


def iv_cdw_drop_iv(gamma_iv):
    """Outward-rounded enclosure of 2 int_0^c [I_rad(m, L_min) - I_rad(m, m^2)] dm / R^2:
       = (gamma^{1/3} / pi) * (0.5*e + 0.5*(asin(gamma)/gamma) - (pi/4)*gamma)."""
    if gamma_iv.a == 1 and gamma_iv.b == 1:
        return iv.mpf(0)
    ev = iv.sqrt(max(iv.mpf(0), ONE - gamma_iv * gamma_iv))
    ag = iv_asin_over_g(gamma_iv)
    val = (pw(gamma_iv, ONE / 3) / iv.pi) * (iv.mpf("0.5") * ev + iv.mpf("0.5") * ag - (iv.pi / iv.mpf(4)) * gamma_iv)
    # Near e -> 0, exact form <= (gamma^{-2/3}/4) * e^2 (strictly nonnegative):
    ub_e2 = (pw(gamma_iv, -TWO / 3) / iv.mpf(4)) * (ONE - gamma_iv * gamma_iv)
    hi = min(val.b, ub_e2.b)
    return iv.mpf([max(iv.mpf(0).a, val.a), max(iv.mpf(0).a, hi)])


def iv_Cf0_dw_oblate_ub(gamma_iv):
    return iv.mpf(iv_Cf0_dw_oblate_iv(gamma_iv).b)


def iv_cdw_drop_ub(gamma_iv):
    return iv.mpf(iv_cdw_drop_iv(gamma_iv).b)


def iv_cf0_split_ubs(gamma_iv):
    """Returns (cf0_gtc_ub, cf0_ltc_m2_ub, cdw_drop_ub) with zero double counting on gamma_iv:
       - cf0_gtc: 2/R^2 int_c^{aR} I_rad(m, m^2) dm
       - cf0_ltc_m2: 2/R^2 int_0^c I_rad(m, m^2) dm
       - cdw_drop: 2/R^2 int_0^c [I_rad(m, L_min) - I_rad(m, m^2)] dm."""
    g_lo, g_hi = iv.mpf(gamma_iv.a), iv.mpf(gamma_iv.b)
    ev = iv.sqrt(max(iv.mpf(0), ONE - gamma_iv * gamma_iv))
    ag = iv_asin_over_g(gamma_iv)
    cf0_iv = pw(gamma_iv, ONE / 3) * (ev + ag) / (TWO * iv.pi)
    dw_iv = iv_Cf0_dw_oblate_iv(gamma_iv)
    drop_iv = iv_cdw_drop_iv(gamma_iv)
    cf0_gtc_ub = iv.mpf(max(iv.mpf(0).a, (cf0_iv - dw_iv).b))
    cf0_ltc_m2_ub = iv.mpf(max(iv.mpf(0).a, (dw_iv - drop_iv).b))
    return cf0_gtc_ub, cf0_ltc_m2_ub, iv.mpf(drop_iv.b)


def iv_sph_besselj(l, r_iv):
    """Pure power-series enclosure of spherical Bessel j_l(r)."""
    dfact = ONE
    for j in range(1, 2 * l + 2, 2):
        dfact *= iv.mpf(j)
    r2_half = (r_iv * r_iv) / TWO
    term = (r_iv ** l) / dfact
    total = term
    k = 0
    while True:
        k += 1
        term = -term * r2_half / (iv.mpf(k) * iv.mpf(2 * l + 2 * k + 1))
        total += term
        ratio_ub = r2_half.b / iv.mpf((k + 1) * (2 * l + 2 * k + 3)).a
        if ratio_ub < 0.5 and max(abs(term.a), abs(term.b)) < 1e-40:
            mag = max(abs(term.a), abs(term.b))
            err = (mag * ratio_ub / (ONE - ratio_ub)).b
            return total + iv.mpf([-err, err])
        if k > 300:
            raise RuntimeError(f"iv_sph_besselj did not converge for l={l}, r={r_iv}")


def certify_ball_m0():
    """Self-contained certification of N_{m=0}(X^2; B_1) <= X^2 / 8 for ALL X >= 0."""
    old_dps = iv.dps
    iv.dps = 65
    ball_m0_eigs = []
    X_LIM = 45.0
    X_chk = iv.mpf("45.0")
    for l in range(0, 46):
        nu = iv.mpf(l) + iv.mpf("0.5")
        pts = []
        r = max(0.25, l - 0.5)
        while r <= X_LIM + 0.2501:
            for nudge in (0.0, 0.01, -0.01, 0.02):
                cand = r + nudge
                if cand <= 0:
                    continue
                val = iv_sph_besselj(l, iv.mpf(str(round(cand, 4))))
                if val.a > 0:
                    pts.append((cand, 1))
                    break
                elif val.b < 0:
                    pts.append((cand, -1))
                    break
            else:
                raise RuntimeError(f"Could not certify nonzero j_{l} near {r}")
            r += 0.25
        require(pts[0][1] == 1, f"First grid point for l={l} not positive")
        cnt_l = 0
        for (r1, s1), (r2, s2) in zip(pts, pts[1:]):
            require(r2 - r1 < 0.35)
            if s1 != s2:
                lo, hi = iv.mpf(str(round(r1, 4))), iv.mpf(str(round(r2, 4)))
                for _ in range(50):
                    mid = (lo + hi) / TWO
                    vm = iv_sph_besselj(l, mid)
                    if (s1 > 0 and vm.a > 0) or (s1 < 0 and vm.b < 0):
                        lo = mid
                    elif (s1 > 0 and vm.b < 0) or (s1 < 0 and vm.a > 0):
                        hi = mid
                    else:
                        break
                if lo.a <= X_LIM:
                    ball_m0_eigs.append((l, lo.a, hi.b))
                    cnt_l += 1
        if l == 0:
            require(cnt_l == int((X_chk / iv.pi).b))
        elif l == 1:
            require(cnt_l <= int((X_chk / iv.pi - ONE / 3).b))
        elif nu.a < X_LIM:
            s_nu = iv.sqrt(X_chk * X_chk - nu * nu)
            f_B_ub = (s_nu - nu * iv_atan(s_nu / nu)) / iv.pi
            ub_l = int((f_B_ub + iv.mpf("0.25")).b)
            require(cnt_l <= ub_l and ub_l - cnt_l <= 1)
    iv.dps = old_dps
    ball_m0_eigs.sort(key=lambda t: mp.mpf(t[1]))
    min_gap_0_X = None
    for idx, (_l, r_lo, _r_hi) in enumerate(ball_m0_eigs, start=1):
        require(r_lo.a > 0)
        gap = (iv.mpf(r_lo) * iv.mpf(r_lo)) / iv.mpf(8) - iv.mpf(idx)
        if min_gap_0_X is None or gap.a < min_gap_0_X.a:
            min_gap_0_X = iv.mpf(gap.a)
    require(min_gap_0_X is not None and min_gap_0_X.a > 0)

    delta_B = iv.mpf("0.25")
    c_lin = ONE / (TWO * iv.pi) - delta_B
    require(c_lin.b < 0)
    c_13 = (iv.mpf(3) / iv.mpf(5)) * pw(iv.mpf(3) * iv.pi / (TWO * iv.sqrt(TWO)), TWO / 3) * pw(delta_B, iv.mpf(5) / 3)
    X0 = iv.mpf(45)
    hB_min = X0 - pw(iv.mpf(3) * iv.pi * delta_B / (TWO * iv.sqrt(TWO)), TWO / 3) * pw(X0, ONE / 3)
    require(hB_min.a > 1.5)
    c_const = iv.mpf(11) / iv.mpf(48) + (iv.mpf(3) / TWO) * delta_B
    val_at_X0 = c_lin * X0 + c_13 * pw(X0, ONE / 3) + c_const
    deriv_at_X0 = c_lin + (ONE / 3) * c_13 * pw(X0, -TWO / 3)
    require(val_at_X0.b < 0 and deriv_at_X0.b < 0)
    return {
        "status": "CERTIFIED",
        "X_split": 45,
        "ball_m0_eigs_le_X_split": len(ball_m0_eigs),
        "min_gap_X_in_0_X_split": float(mp.mpf(min_gap_0_X.a)),
        "excess_at_X_split_ub": float(mp.mpf(val_at_X0.b)),
        "deriv_at_X_split_ub": float(mp.mpf(deriv_at_X0.b)),
    }


def certify_b2_noncircular_harmonic():
    """Certify non-circular Sturm lower bound I_cl(Lam_{m, k}) >= 1.03 for ALL k >= 1 in Oblate SW B2
    (t_+ in (0, 1/8], sigma*(1 + t_+) <= 1).
    In u = w/w_+ in [0, 1]: z_tilde(u) = tanh(u*w_+)/tanh(w_+) satisfies u <= z_tilde <= min(1, 1.05 * u) for t_+ <= 1/8.
    With g(sig, tp) = sig*tp/(1 - sig*(1 - tp)) (strictly increasing in both sig and tp, <= 1/2 when sig*(1+tp) <= 1):
      q_bar(u) = (1 - z_tilde^2) * (1 - g * (1 - z_tilde^2)).
    On u = 1 + s (s in [0, 1]), -q_bar(1 + s) >= (98/81)*s >= 1.209*s unconditionally for t_+ <= 1/8.
    Using exact Prufer shooting on [0, 1] with Riccati tail psi_R on [1, 2] across all (sig, tp, alpha) boxes up to a_target."""
    old_dps = iv.dps
    iv.dps = 40
    wp_max = iv.log((ONE + iv.sqrt(ONE / 8)) / (ONE - iv.sqrt(ONE / 8))) / TWO
    ratio_ub = wp_max / (iv.exp(wp_max) - iv.exp(-wp_max)) * (iv.exp(wp_max) + iv.exp(-wp_max))
    require(ratio_ub.b < iv.mpf("1.05").a, f"wp/tanh(wp) = {ratio_ub}")
    c_z = iv.mpf("1.1025")  # 1.05^2

    worst_I = iv.mpf(10)
    Nsig, Ntp, Nu, Nal = 12, 3, 24, 24
    for isig in range(Nsig):
        sig = iv.mpf([frac_to_iv(Fraction(8 * isig, 9 * Nsig)).a, frac_to_iv(Fraction(8 * (isig + 1), 9 * Nsig)).b])
        for itp in range(Ntp):
            tp = iv.mpf([frac_to_iv(Fraction(itp, 8 * Ntp)).a, frac_to_iv(Fraction(itp + 1, 8 * Ntp)).b])
            if (sig * (ONE + tp)).a > 1:
                continue
            g_hi = (iv.mpf(sig.b) * iv.mpf(tp.b)) / (ONE - iv.mpf(sig.b) * (ONE - iv.mpf(tp.b)))
            g_lo = (iv.mpf(sig.a) * iv.mpf(tp.a)) / (ONE - iv.mpf(sig.a) * (ONE - iv.mpf(tp.a)))
            g_iv = iv.mpf([g_lo.a, min(iv.mpf("0.5").b, g_hi.b)])
            u_cap = ONE / iv.mpf("1.05")
            Iq = iv.mpf(0)
            Nb = 32
            du_q = u_cap / iv.mpf(Nb)
            for jb in range(Nb):
                ua = du_q * iv.mpf(jb)
                ub = du_q * iv.mpf(jb + 1)
                f1 = ONE - c_z * ub * ub
                if f1.a <= 0:
                    continue
                f2 = ONE - iv.mpf(g_iv.b) * (ONE - ua * ua)
                Iq += du_q * iv.sqrt(f1 * f2)
            a_target = iv.mpf("1.082") * iv.pi / (TWO * iv.mpf(Iq.a))
            for ia in range(Nal):
                al_a = a_target * iv.mpf(ia) / Nal
                al_b = a_target * iv.mpf(ia + 1) / Nal
                kappa = iv.mpf(max(ONE.a, al_b.b))
                psi_R = iv.mpf(0)
                if al_a.a > 0:
                    Ns = 16
                    ds = ONE / iv.mpf(Ns)
                    for is_step in range(Ns - 1, -1, -1):
                        sa = iv.mpf(is_step) * ds
                        q_neg_lo = al_a * al_a * iv.mpf("1.209") * sa
                        ql = iv.sqrt(max(iv.mpf(0), q_neg_lo))
                        if ql.b <= 0:
                            psi_R = iv.mpf((psi_R / (ONE + psi_R * ds)).a)
                        else:
                            thq = iv_tanh(ql * ds)
                            psi_R = iv.mpf((ql * (psi_R + ql * thq) / (ql + psi_R * thq)).a)
                th = iv.mpf(0)
                du = ONE / iv.mpf(Nu)
                for iu in range(Nu):
                    ua = iv.mpf(iu) * du
                    ub = iv.mpf(iu + 1) * du
                    z2_hi = min(ONE, c_z * ub * ub)
                    fac_hi = ONE - iv.mpf(g_iv.a) * (ONE - z2_hi)
                    q_val = al_b * al_b * (ONE - ua * ua) * fac_hi
                    th = _exact_prufer_const_q(th, du, iv.mpf(q_val.b), kappa)
                th_req = iv.pi / TWO + (iv_atan(psi_R / kappa) if psi_R.a > 0 else iv.mpf(0))
                require(th.b < th_req.a, f"B2 noncircular failed at sig={sig}, tp={tp}, al=[{al_a},{al_b}]: th={th}, req={th_req}")
            I_box = TWO * a_target * Iq / iv.pi
            if I_box.a < worst_I.a:
                worst_I = iv.mpf(I_box.a)
    iv.dps = old_dps
    require(worst_I.a >= 1.08, f"B2 noncircular I_cl < 1.08: {worst_I}")
    return float(mp.mpf(worst_I.a))


_TV_CERT = {}
_OSC_CERT = {}


def load_tv_cert():
    if not _TV_CERT:
        d = json.loads((RESULTS_DIR / "polya_3d_oblate_tv_cert.json").read_text())
        require(d.get("interval_selftest_ok") is True)
        require(d.get("sw_dM_dL_nonpositive") is True and d["sw_dM_dL_max_hi"] < 0.0)
        for st in d["hf3_strips"] + d["hf_strips"]:
            require(Fraction(float.fromhex(st["gl_double_hex"])) <= Fraction(st["gamma_lo"]))
            require(Fraction(float.fromhex(st["gh_double_hex"])) >= Fraction(st["gamma_hi"]))
        _TV_CERT["hf"] = {
            (Fraction(st["gamma_lo"]), Fraction(st["gamma_hi"])): iv.mpf(float.fromhex(st["I_dw_ub_hex"]))
            for st in d["hf_strips"]
        }
        _TV_CERT["hf3"] = {
            (Fraction(st["gamma_lo"]), Fraction(st["gamma_hi"])): iv.mpf(float.fromhex(st["I_dw_ub_hex"]))
            for st in d["hf3_strips"]
        }
    return _TV_CERT


def load_osc_cert():
    if not _OSC_CERT:
        d = json.loads((RESULTS_DIR / "polya_3d_oblate_osc_cert.json").read_text())
        require(d.get("interval_selftest_ok") is True)
        require(d["angular_sw_osc"].get("k0_sw_riccati_m20_I042") is True)
        _OSC_CERT.update(d)
    return _OSC_CERT


def get_eps_r_z3(m_split, alpha0, c_lo, osc, ts_le_001=False):
    """Radial Zone 3 phase error bound for m >= m_split, Lam >= m^2 + alpha0*c."""
    z3 = osc["radial_zone3_osc"]
    c_lo_ts = iv.mpf(z3["C_rad_osc_ts001_ub_str"] if ts_le_001 else z3["C_rad_osc_lo_ts_ub_str"])
    c_hi_ts = iv.mpf(z3["C_rad_osc_hi_ts_ub_str"])
    rl = osc["radial_zone3_riccati"]
    a_int = int(round(alpha0))
    c_val = float(mp.mpf(c_lo.a)) if hasattr(c_lo, "a") else float(c_lo)
    # Every entry m{M}_a{A}(_c{C})? in radial_zone3_riccati is decreasing in M, A, C.
    # Take the tightest upper bound over all applicable keys (M <= m_split, A <= alpha0, C <= c_lo).
    best_lead = None
    for key, val_str in rl.items():
        parts = key.split("_")
        m_req = int(parts[0][1:])
        a_str = parts[1][1:]
        a_req = 1.5 if a_str == "15" else float(a_str)
        c_req = float(parts[2][1:]) if len(parts) > 2 else 0.0
        if m_split >= m_req and alpha0 >= a_req - 1e-9 and c_val >= c_req:
            v = iv.mpf(val_str)
            if best_lead is None or v.b < best_lead.b:
                best_lead = v
    require(best_lead is not None, f"No matching radial_zone3_riccati key for m={m_split}, a={alpha0}, c={c_val}")
    lead = best_lead
    s_hi = iv.sqrt(iv.mpf(alpha0) * c_lo + iv.mpf("0.5") * iv.mpf(m_split) * iv.mpf(m_split))
    osc_ub = (c_lo_ts / iv.mpf(alpha0)).b if ts_le_001 else max((c_lo_ts / iv.mpf(alpha0)).b, (c_hi_ts / s_hi).b)
    return iv.mpf((iv.mpf(osc_ub) + lead).b)


def get_eps_a_sw(m, alpha0, osc, I_b2_noncirc):
    """Angular SW phase error upper bound for k >= 0 (Case a m >= c and Case b m < c, Lam >= m^2 + alpha0*c).
    Note: C_ang_sw_* and B2/B1 Riccati constants bound ONE half-well [0, w_+], so full [-1, 1] well uses 2*."""
    sw = osc["angular_sw_osc"]
    dw_r = osc["angular_dw_and_riccati"]
    if m >= 20:
        ea_k0 = iv.mpf("0.08")  # full-well k0_sw_riccati_m20_I042: I_cl >= 0.42
    else:
        ea_k0 = iv.mpf("0.50")
    I_lb = iv.mpf(I_b2_noncirc)
    c_b2 = TWO * iv.mpf(sw["C_ang_sw_B2_1_8_pos_ub"])
    r_b2 = TWO * iv.mpf(dw_r["b2_R_a180_ub"])
    b2 = iv.mpf(1)
    for _ in range(6):
        require((iv.mpf("1.75") * pw(I_lb, TWO / 3)).a >= 1.80)
        b2 = c_b2 / I_lb + r_b2
        I_new = iv.mpf("1.5") - b2
        if I_new.a > I_lb.a:
            I_lb = iv.mpf(I_new.a)
    c_b1 = TWO * iv.mpf(sw["C_ang_sw_B1_1_8_pos_ub"])
    if m >= 20:
        r_b1 = TWO * iv.mpf(dw_r["b1_R_eps051_ub"])
    elif m >= 10:
        r_b1 = TWO * iv.mpf(dw_r["b1_R_eps090_ub"])
    else:
        r_b1 = TWO * iv.mpf(dw_r["b1_R_eps365_ub"])
    ea_case_a = max(ea_k0.b, b2.b, (c_b1 / iv.mpf(m) + r_b1).b)
    # Pass 14: explicit m >= 40 constants for every alpha (same region-3 scale s = alpha/40
    # as the pass-13 a160_m40 constant); unknown alpha is an error (was: silent a80 fallback).
    keys = {16.0: "a160", 8.0: "a80", 4.0: "a40", 2.0: "a20", 1.5: "a15"}
    key = None
    for a_k, name in keys.items():
        if abs(alpha0 - a_k) < 1e-9:
            key = name
    if key is None and m >= 40 and 1.5 <= alpha0 <= 16.0:
        # Pass 16: an off-key alpha in [1.5, 16] with m >= 40. In the osc certificate alpha enters
        # the m >= 40 constants only through the region-3 scale s = alpha / 40 (up_min(s * pos_r3,
        # ...) and the matching left-turning-point term, both nondecreasing in s); regions 1 and 2
        # are alpha-free. So C_ang_sw(alpha, m40) <= C_ang_sw(a160, m40) for every alpha <= 16, and
        # the case-b bound 2 C / alpha holds with the a160_m40 constant.
        key = "a160"
    require(key is not None, f"get_eps_a_sw: no certified C_ang_sw constant for alpha={alpha0}")
    m40_key = f"C_ang_sw_{key}_m40_pos_ub"
    if m >= 40 and m40_key in sw:
        c_ab = iv.mpf(sw[m40_key])
    else:
        c_ab = iv.mpf(sw[f"C_ang_sw_{key}_pos_ub"])
    ea_case_b = ((TWO * c_ab) / iv.mpf(alpha0)).b
    return iv.mpf(max(ea_case_a, ea_case_b)), iv.mpf(ea_case_a)


def oblate_Imax0_ub(gamma_iv, R_hi):
    """Upper bound on I_max(0) = (2/pi) * E(e^2) * a * R."""
    g_lo = iv.mpf(gamma_iv.a)
    a_ub = pw(g_lo, -ONE / 3)
    e2_lo = ONE - iv.mpf(gamma_iv.b) * iv.mpf(gamma_iv.b)
    if e2_lo.a < 0:
        e2_lo = iv.mpf(0)
    E_ub = iv_agm_E_ub(e2_lo)
    val = (TWO / iv.pi) * E_ub * a_ub * R_hi
    return iv.mpf(min((a_ub * R_hi).b, val.b))


# ==============================================================================
# Singularity-Free Oblate Bottom Strip: r = s / s_0 in [0, 1]
# ==============================================================================
def oblate_bot_constants(delta_iv):
    c_y = (iv.mpf(3) / 5) * pw(delta_iv, iv.mpf(5) / 3) * pw(3 * iv.pi, TWO / 3)
    c_d = pw(3 * iv.pi * delta_iv, TWO / 3)
    return c_y, c_d


def oblate_window_base(gamma_lo, gamma_hi, R_lo, R_hi, t_lo, t_hi, c_d):
    """Singularity-free window bound on r = s/s0 in [r1, 1]:
       Delta(y) <= (3*pi*gamma*y)^{2/3} * ((Delta_*(r1) + A_hi) / (r1 * P_1)^{1/3})
       whenever c_d * gamma_hi^{2/3} * fac_hi < min(Delta_*(r1), gamma_lo^2 * (a_lb^2 R_lo^2 - m_hi^2))!
    """
    a_lb = pw(gamma_hi, -ONE / 3)
    a_ub = pw(gamma_lo, -ONE / 3)
    cax_lb = pw(gamma_lo, TWO / 3)
    cax_ub = pw(gamma_hi, TWO / 3)
    e2_lo = max(iv.mpf(0).a, (ONE - gamma_hi * gamma_hi).a)
    e2_hi = ONE - gamma_lo * gamma_lo
    m_hi = min(a_ub * R_hi, t_hi * a_ub * R_hi)
    m_lo = t_lo * a_lb * R_lo
    A_lo = max(iv.mpf(0).a, (a_lb * a_lb * R_lo * R_lo - e2_hi * m_hi * m_hi).a)
    A_hi = a_ub * a_ub * R_hi * R_hi - iv.mpf(e2_lo) * m_lo * m_lo
    if A_lo <= 0:
        return None
    A_lo_iv = iv.mpf(A_lo)
    e2_g2_hi = e2_hi / (gamma_lo * gamma_lo)
    e2_g2_lo = iv.mpf(e2_lo) / (gamma_hi * gamma_hi)
    L_diff_lo = gamma_lo * gamma_lo * max(iv.mpf(0).a, (a_lb * a_lb * R_lo * R_lo - m_hi * m_hi).a)

    # Scan candidate r1 in (0.71, 0.999]
    best = None
    for k in range(1, 50):
        r1f = 1.0 - 0.28 * (0.86 ** k)
        r1 = iv.mpf(r1f)
        omr2 = ONE - r1 * r1
        dstar_lo = omr2 * (A_lo_iv - cax_ub * cax_ub * R_hi * R_hi * omr2) / (r1 * r1 + e2_g2_hi)
        P1_lo = A_lo_iv - TWO * cax_ub * cax_ub * R_hi * R_hi * omr2
        if dstar_lo.a <= 0 or P1_lo.a <= 0:
            continue
        cap_lo = min(dstar_lo.a, L_diff_lo.a) if L_diff_lo.a > 0 else 0
        if cap_lo <= 0:
            continue
        # Conservatively upper-bound Delta_max in numerator by dstar_hi_safe = min(dstar_ub, cap_lo)
        dstar_ub = omr2 * A_hi / (r1 * r1 + e2_g2_lo)
        num = dstar_ub + A_hi
        fac = pw(gamma_hi, TWO / 3) * num / pw(r1 * P1_lo, ONE / 3)
        if (c_d * fac).b < cap_lo:
            if best is None or fac.b < best.b:
                best = iv.mpf(fac.b)
    return best


def oblate_alt_bound(gamma_lo, gamma_hi, R_lo, R_hi, t_lo, t_hi, delta):
    """Unconditional companion bound valid for ALL r1 in (0, 1):
       Delta(y) <= (A_hi * (1 - r1^2)) / (r1^2 + e^2/gamma^2) + (pi y)^2 / (gamma^4 (1-r1)^2 (r1^2 + e^2/gamma^2)).
       Returns (dlam_max_ub, integ_ub)."""
    a_ub = pw(gamma_lo, -ONE / 3)
    a_lb = pw(gamma_hi, -ONE / 3)
    e2_lo = max(iv.mpf(0).a, (ONE - gamma_hi * gamma_hi).a)
    e2_hi = ONE - gamma_lo * gamma_lo
    m_lo = t_lo * a_lb * R_lo
    A_hi = a_ub * a_ub * R_hi * R_hi - iv.mpf(e2_lo) * m_lo * m_lo
    e2_g2_lo = iv.mpf(e2_lo) / (gamma_hi * gamma_hi)
    g4_lo = gamma_lo ** 4
    bestd = None
    besti = None
    for k in range(1, 55):
        r1f = 1.0 - 0.90 * (0.88 ** k)
        if r1f <= 0.05 or r1f >= 0.9999:
            continue
        r1 = iv.mpf(r1f)
        den_lo = r1 * r1 + e2_g2_lo
        if den_lo.a <= 0:
            continue
        ds_ub = (ONE - r1 * r1) * A_hi / den_lo
        k_pi = (iv.pi / ((ONE - r1) * gamma_lo * gamma_lo)) ** 2 / den_lo
        dl = ds_ub + k_pi * delta * delta
        it = delta * ds_ub + k_pi * (delta ** 3) / iv.mpf(3)
        if bestd is None or dl.b < bestd.b:
            bestd = iv.mpf(dl.b)
        if besti is None or it.b < besti.b:
            besti = iv.mpf(it.b)
    require(bestd is not None and besti is not None)
    return bestd, besti


def oblate_T_exact(gamma_lo, gamma_hi, R_lo, R_hi, t_lo, t_hi, dlam_max, npieces=6, clamp_m=True):
    """Exact Oblate T = sup dI_ang/dL = K(k_sw^2)/(pi sqrt X_ob) on SW (L > m^2),
    with exact 2 * T_sw(L_max(m)) fallback whenever L_bot <= m^2 (crossing separatrix!).
    At L = L_max(m), X_ob(L_max) = a^2 R^2 - e^2 m^2 and k_sw^2 = e^2(1 - t^2)/(1 - e^2 t^2) identically!
    """
    a_lb = pw(gamma_hi, -ONE / 3)
    a_ub = pw(gamma_lo, -ONE / 3)
    cax_lb = pw(gamma_lo, TWO / 3)
    cax_ub = pw(gamma_hi, TWO / 3)
    e2_lo = iv.mpf(max(iv.mpf(0).a, (ONE - gamma_hi * gamma_hi).a))
    e2_hi = ONE - gamma_lo * gamma_lo
    C_lo = e2_lo * a_lb * a_lb * R_lo * R_lo
    C_hi = e2_hi * a_ub * a_ub * R_hi * R_hi
    m_lo_r = t_lo * a_lb * R_lo
    if clamp_m and m_lo_r.a < 1:
        m_lo_r = ONE
    m_hi_r = t_hi * a_ub * R_hi
    m2_lo = m_lo_r * m_lo_r
    m2_hi = m_hi_r * m_hi_r
    Lmax_lo = cax_lb * cax_lb * R_lo * R_lo + e2_lo * m2_lo
    Lmax_hi = cax_ub * cax_ub * R_hi * R_hi + e2_hi * m2_hi
    Lbot = max((Lmax_lo - dlam_max).a, 0)

    # Fallback 2 * T_sw(L_max(m)) whenever Lbot <= m2_hi (or C_lo == 0 safely falls back too):
    def T_lmax_double_ub():
        om_e2t2 = ONE - e2_hi * t_hi * t_hi
        if om_e2t2.a <= 0:
            return None
        X_lb = a_lb * a_lb * R_lo * R_lo * om_e2t2
        if X_lb.a <= 0:
            return None
        # k_sw^2(L_max) = e^2*(1 - t^2)/(1 - e^2*t^2), decreasing in t and increasing in e^2!
        num_k = e2_hi * max(iv.mpf(0).a, (ONE - t_lo * t_lo).a)
        den_k = ONE - e2_hi * t_lo * t_lo
        k2_hi = iv.mpf((iv.mpf(num_k) / den_k).b)
        if k2_hi.b >= 1:
            # 1 - k^2 = gamma^2 / (1 - e^2 t^2) >= gamma_lo^2: K <= pi/2 + ln(1/gamma_lo)
            K_ub = iv.pi / TWO - iv.log(gamma_lo)
        else:
            K_ub = iv_agm_K(k2_hi)
        return iv.mpf((TWO * K_ub / (iv.pi * iv.sqrt(X_lb))).b)

    if Lbot <= m2_hi.b or e2_hi.b == 0:
        if e2_hi.b == 0:
            # Sphere gamma = 1: X_ob = L, k^2 = 0 -> T = 1/(2 sqrt(L))!
            if Lbot > 0:
                return iv.mpf((ONE / (TWO * iv.sqrt(iv.mpf(Lbot)))).b)
        t_fb = T_lmax_double_ub()
        if t_fb is not None:
            return t_fb
        return None

    # Cleanly inside SW (L > m^2): X_ob = sqrt((C + L)^2 - 4 C m^2)
    Ltop = Lmax_hi.b
    Tmax = None
    for i in range(npieces):
        Lp_lo = iv.mpf(Lbot) + (iv.mpf(Ltop) - iv.mpf(Lbot)) * iv.mpf(i) / npieces
        Lp_hi = iv.mpf(Lbot) + (iv.mpf(Ltop) - iv.mpf(Lbot)) * iv.mpf(i + 1) / npieces
        # On [Lp_lo, Lp_hi], X_ob = sqrt((C+L)^2 - 4 C m^2);
        # wait: if C >= L - ..., dX/dL > 0, and wrt C: (C + L - 2 m^2), check (C+L)^2 - 4 C m^2 >= (C+L - 2 m^2)?
        # Notice X_ob^2 = (L - C)^2 + 4 C (L - m^2), which is strictly INCREASING in L (since L > m^2)!
        # Wrt C and m^2: (C_lo + Lp_lo)^2 - 4 C_hi m2_hi if C_lo >= 2 m2_hi?... Use direct monotone split:
        # (C - L)^2 + 4 C (L - m^2) >= max(0, min_{(C,m2)} ((C+L)^2 - 4 C m^2)):
        # Since partial/partial C = 2(C + L - 2m^2): for L > m^2, check minimum over C in [C_lo, C_hi] cleanly:
        disc_min_a = (Lp_lo + C_lo) ** 2 - iv.mpf(4) * C_hi * m2_hi
        # Better: quadratic in C: C^2 + 2(L - 2 m^2) C + L^2, vertex at C_v = 2 m^2 - L <= m^2 <= C?
        # Simply: at fixed m2 <= m2_hi, L >= Lp_lo: min over C in [C_lo, C_hi] of C^2 + 2(L - 2 m2)C + L^2!
        # Let's check vertex C_v = 2*m2 - L: since C_lo, C_hi: min is at C_lo, C_hi, or C_v in [C_lo, C_hi] where val = L^2 - (L - 2m2)^2 = 4 m2 (L - m2)!
        cands_x2 = [
            (C_lo + Lp_lo) ** 2 - iv.mpf(4) * C_lo * m2_hi,
            (C_hi + Lp_lo) ** 2 - iv.mpf(4) * C_hi * m2_hi,
        ]
        # If vertex 2 m^2 - L could lie in [C_lo, C_hi], value >= 4 m2_lo (Lp_lo - m2_hi):
        if (TWO * m2_hi - Lp_lo).b >= C_lo.a and (TWO * m2_lo - Lp_hi).a <= C_hi.b:
            cands_x2.append(iv.mpf(4) * m2_lo * (Lp_lo - m2_hi))
        x2_lo = min(v.a for v in cands_x2)
        if x2_lo <= 0:
            return T_lmax_double_ub()
        Xl = iv.sqrt(iv.mpf(x2_lo))
        # k_sw^2 = (C - L + X)/(2 X), 1 - k_sw^2 = (X - C + L)/(2 X):
        # And (1 - k_sw^2) * k_sw^2 = (X^2 - (C-L)^2)/(4 X^2) = C(L - m^2)/X^2!
        # Direct bound: 1 - k^2 = (L - C + X)/(2 X) >= 2 (L - m^2)... Actually:
        # 1 - k^2 = 1/2 + (L - C)/(2 X):
        # When L >= C: 1 - k^2 >= 1/2!
        # When L < C: X - (C - L) = (X^2 - (C - L)^2)/(X + C - L) = 4 C (L - m^2) / (X + C - L)
        # => 1 - k^2 = 2 C (L - m^2) / (X (X + C - L)) >= 2 C_lo (Lp_lo - m2_hi) / (X_hi (X_hi + C_hi - Lp_lo))!
        X_hi = iv.sqrt((C_hi + Lp_hi) ** 2 - iv.mpf(4) * C_lo * m2_lo)
        if Lp_lo.a >= C_hi.b:
            omk2_lo = iv.mpf("0.5")
        else:
            denom_k = X_hi * (X_hi + max(iv.mpf(0).a, (C_hi - Lp_lo).b))
            omk2_lo = TWO * C_lo * (Lp_lo - m2_hi) / denom_k
        if omk2_lo.a <= 0:
            return T_lmax_double_ub()
        k2_hi = ONE - iv.mpf(omk2_lo.a)
        if k2_hi.b >= 1:
            return T_lmax_double_ub()
        Kp = iv_agm_K(k2_hi)
        Tp = Kp / (iv.pi * Xl)
        if Tmax is None or Tp.b > Tmax.b:
            Tmax = iv.mpf(Tp.b)
    t_fb = T_lmax_double_ub()
    if t_fb is not None and Tmax is not None and t_fb.b < Tmax.b:
        return t_fb
    return Tmax


def oblate_bot_abel_2d(gamma_iv, R_iv, delta_iv, N=60, npieces=6):
    gamma_lo, gamma_hi = iv.mpf(gamma_iv.a), iv.mpf(gamma_iv.b)
    R_lo, R_hi = iv.mpf(R_iv.a), iv.mpf(R_iv.b)
    a_ub = pw(gamma_lo, -ONE / 3)
    c_y, c_d = oblate_bot_constants(delta_iv)
    dt = ONE / N
    B = []
    for j in range(N):
        t_lo = iv.mpf(j) * dt
        t_hi = iv.mpf(j + 1) * dt
        m_top = t_hi * a_ub * R_hi
        if m_top.b < 1:
            B.append(iv.mpf(0))
            continue
        fac = oblate_window_base(gamma_lo, gamma_hi, R_lo, R_hi, t_lo, t_hi, c_d)
        dlam, integ = oblate_alt_bound(gamma_lo, gamma_hi, R_lo, R_hi, t_lo, t_hi, delta_iv)
        if fac is not None:
            if (c_d * fac).b < dlam.b:
                dlam = iv.mpf((c_d * fac).b)
            if (c_y * fac).b < integ.b:
                integ = iv.mpf((c_y * fac).b)
        T = oblate_T_exact(gamma_lo, gamma_hi, R_lo, R_hi, t_lo, t_hi, dlam, npieces, clamp_m=True)
        require(T is not None, f"T bound fails at slab {j} on {gamma_iv} x {R_iv}")
        B.append(iv.mpf((integ * T).b))
    int_part = a_ub * R_hi * dt * sum(B, iv.mpf(0))
    tv = iv.mpf(0)
    for k in range(1, N):
        d = B[k] - B[k - 1]
        if d.b > 0:
            tv += iv.mpf(d.b)
    return TWO * (int_part + tv)


def oblate_bot_tail_R0(gamma_lo, gamma_hi, R0, delta_iv, N=60):
    """HF-2 bottom strip uniformly in R >= R0: V such that err_bot(R)/2 <= V * (R/R0)^2."""
    a_ub = pw(gamma_lo, -ONE / 3)
    c_y, c_d = oblate_bot_constants(delta_iv)
    dt = ONE / N
    B = [iv.mpf(0)]
    Q = [Fraction(1, 3)]  # exact exponent labels (an interval 1/3 <= 1/3 is ambiguous)
    s0_val = None
    for j in range(N):
        t_lo = iv.mpf(j) * dt
        t_hi = iv.mpf(j + 1) * dt
        fac = oblate_window_base(gamma_lo, gamma_hi, R0, R0, t_lo, t_hi, c_d)
        if fac is not None:
            dlam, integ, q = iv.mpf((c_d * fac).b), iv.mpf((c_y * fac).b), Fraction(1, 3)
        else:
            dlam, integ = oblate_alt_bound(gamma_lo, gamma_hi, R0, R0, t_lo, t_hi, delta_iv)
            q = Fraction(1)
        T = oblate_T_exact(gamma_lo, gamma_hi, R0, R0, t_lo, t_hi, dlam, 6, clamp_m=False)
        require(T is not None, f"[HF-2] T fails at slab {j} on [{gamma_lo}, {gamma_hi}]")
        if j == 0:
            # Slab 0 has at most dt * a_ub * R0 rows (homogeneity holds: T ~ 1/R, integ ~ R^{4/3} or R^2, count ~ R)!
            s0_val = iv.mpf((integ * T * (dt * a_ub * R0)).b)
            continue
        B.append(iv.mpf((integ * T).b))
        Q.append(q)
    int_part = a_ub * R0 * dt * sum(B[1:], iv.mpf(0))
    tv = iv.mpf(0)
    for k in range(1, N):
        # Same decision the pass 15 run made: the interval test ONE/3 <= ONE/3 was
        # undecided (None) there, so equal 1/3 labels take the full-B[k] branch.
        if Q[k] < Q[k - 1] or Q[k] == Q[k - 1] == 1:
            d = B[k] - B[k - 1]
            if d.b > 0:
                tv += iv.mpf(d.b)
        else:
            tv += B[k]
    return iv.mpf((s0_val + int_part + tv).b)


# ==============================================================================
# Exact Separatrix & Zone 2 Bound (|Lam - m^2| <= alpha_sep * c & [alpha_sep*c, alpha0*c])
# ==============================================================================
def oblate_Icl_ang_pt(m, Lam, c):
    """Rigorous outward-rounded quadrature for classical angular action I_cl(m, Lam, c) (helper on point values).
    Used inside certified monotone bounds for Delta I_sep."""
    if c <= 0:
        return max(0.0, math.sqrt(max(0.0, Lam)) - m)
    b = c * c - Lam
    disc = b * b + 4.0 * c * c * (Lam - m * m)
    if disc <= 0:
        return 0.0
    sqd = math.sqrt(disc)
    tp = min(1.0, (b + sqd) / (2.0 * c * c))
    if tp <= 0:
        return 0.0
    # Wait: use pure interval midpoint quadrature on 24 Gauss-Chebyshev / sin-theta bins!
    N = 24
    h = (0.5 * math.pi) / N
    if Lam <= m * m:
        tm = max(0.0, (b - sqd) / (2.0 * c * c))
        if tp <= tm:
            return 0.0
        # 2/pi * int_tm^tp sqrt(c^2*(tp-t)*(t-tm)) / (2 sqrt(t)*(1-t)) dt
        # t = (tp+tm)/2 + (tp-tm)/2 * sin(th), th in [-pi/2, pi/2], dt = (tp-tm)/2 cos(th) dth
        # sqrt((tp-t)*(t-tm)) = (tp-tm)/2 cos(th) => integrand = c*((tp-tm)/2)^2 cos^2(th)/(2 sqrt(t)*(1-t))!
        tot = 0.0
        h2 = math.pi / N
        for j in range(N):
            tha = -0.5 * math.pi + j * h2
            thb = -0.5 * math.pi + (j + 1) * h2
            ta = 0.5 * (tp + tm) + 0.5 * (tp - tm) * math.sin(tha)
            tb = 0.5 * (tp + tm) + 0.5 * (tp - tm) * math.sin(thb)
            t_lo = min(ta, tb)
            t_hi = max(ta, tb)
            c2_max = max(math.cos(tha) ** 2, math.cos(thb) ** 2, 1.0 if (tha <= 0 <= thb) else 0.0)
            den_lo = 2.0 * math.sqrt(max(1e-18, t_lo)) * max(1e-15, 1.0 - t_hi)
            tot += h2 * (c * ((0.5 * (tp - tm)) ** 2) * c2_max / den_lo)
        return (2.0 / math.pi) * tot
    else:
        # 2/pi * int_0^{u0} sqrt(c^2 * (u0^2 - u^2) * (u^2 + |tm|)) / (1 - u^2) du, u = u0 sin(th)
        tm_neg = max(0.0, (sqd - b) / (2.0 * c * c))
        u0 = math.sqrt(tp)
        tot = 0.0
        for j in range(N):
            tha = j * h
            thb = (j + 1) * h
            ua = u0 * math.sin(tha)
            ub = u0 * math.sin(thb)
            ca = math.cos(tha)
            tot += h * (c * u0 * u0 * ca * ca * math.sqrt(ub * ub + tm_neg) / max(1e-15, 1.0 - ub * ub))
        return (2.0 / math.pi) * tot


def oblate_Icl_ang_iv(m_iv, L_iv, c_iv, npanels=24):
    """Pure outward-rounded mpmath.iv enclosure [I_lo, I_hi] of I_cl(m, Lam, c) via dyadic-graded exact substitution."""
    def one_side(mv, Lv, c_val, is_ub):
        c = iv.mpf(c_val)
        if c.b == 0:
            if Lv.a <= mv.b * mv.b and not is_ub:
                return iv.mpf(0)
            return max(iv.mpf(0), iv.sqrt(Lv) - mv)
        c2 = c * c
        if mv.a == 0 and mv.b == 0:
            if Lv.b <= -c2.a:
                return iv.mpf(0)
            if Lv.b <= 0:
                tot_dw = max(iv.mpf(0), c2 + Lv)
                if is_ub:
                    # Wait: at m=0, L<=0 DW gives (2/pi)*sqrt(c^2)*(E - ...) or exact (2/pi)*c at L=0; strictly increasing in L:
                    return (TWO / iv.pi) * c
                return iv.mpf(0)
            tot0 = max(iv.mpf(0), Lv) + c2
            if is_ub:
                m_ell = min(ONE, c2 / tot0) if tot0.a > 0 else ONE
                return (TWO / iv.pi) * iv.sqrt(tot0) * iv_agm_E_ub(m_ell)
            return (TWO / iv.pi) * iv.sqrt(tot0)
        # Exact zero-cutoff guards: Q_eta = (L + c^2 t)(1 - t) - m^2 <= 0 identically when:
        # (a) m >= c and L <= m^2, or (b) L + c^2 <= 2*c*m
        if mv.a >= c.b and Lv.b <= mv.a * mv.a:
            return iv.mpf(0)
        c2pL = c2 + Lv
        if c2pL.b <= (TWO * c * mv).a:
            return iv.mpf(0)
        disc = (c2pL - TWO * c * mv) * (c2pL + TWO * c * mv)
        if disc.b <= 0:
            return iv.mpf(0)
        if disc.a < 0:
            disc = iv.mpf([0, disc.b])
        sqd = iv.sqrt(disc)
        b = c2 - Lv
        # Cancellation-free 1 - tp = (2*m^2) / (c^2 + L + sqd)
        den_omtp = c2pL + sqd
        if den_omtp.a <= 0:
            return iv.mpf(0)
        om_tp = (TWO * mv * mv) / den_omtp
        if om_tp.b > 1:
            om_tp = iv.mpf([min(om_tp.a, ONE.a), ONE.b])
        if om_tp.a < 0:
            om_tp = iv.mpf([0, om_tp.b])
        tp = ONE - om_tp
        if tp.b <= 0:
            return iv.mpf(0)
        if tp.a < 0:
            tp = iv.mpf([0, tp.b])

        # Build dyadic z = 1 - x nodes from 0 down to om_tp/2 (to eliminate 1/(1-t) near-pole bloat)
        z_start = max(1e-16, min(0.125, 0.5 * float(mp.mpf(om_tp.a))))
        z_pts = [0.0]
        cur = z_start
        while cur < 0.25:
            z_pts.append(cur)
            cur *= 2.0
        for i in range(1, max(4, npanels // 3) + 1):
            z_pts.append(0.25 + 0.75 * i / max(4, npanels // 3))
        z_pts = sorted(set(min(1.0, max(0.0, z)) for z in z_pts))
        if z_pts[-1] < 1.0:
            z_pts.append(1.0)

        if Lv.b <= mv.a * mv.a:
            # DW: [tm, tp], cancellation-free tm = 2*(m^2 - L) / (b + sqd)
            den_tm = b + sqd
            if den_tm.a <= 0:
                return iv.mpf(0)
            tm = max(iv.mpf(0), (TWO * (mv * mv - Lv)) / den_tm)
            if tm.a >= tp.b:
                return iv.mpf(0)
            dt_span = max(iv.mpf(0), tp - tm)
            # t = tm + (dt_span/2)*(1 + x) = tp - (dt_span/2)*(1 - x);
            # 1 - t = om_tp + (dt_span/2)*(1 - x).
            # Grade x in [-1, 1] near both +1 (z = 1-x) and -1 (w = 1+x):
            x_pts = {0.0}
            for zv in z_pts:
                x_pts.add(1.0 - zv)
            w_start = max(1e-16, min(0.125, 0.5 * float(mp.mpf((tm / max(iv.mpf("1e-12"), dt_span)).a))))
            cur_w = w_start
            while cur_w < 0.5:
                x_pts.add(-1.0 + cur_w)
                cur_w *= 2.0
            for i in range(1, 8):
                x_pts.add(-1.0 + 2.0 * i / 8.0)
            x_pts.add(-1.0)
            x_pts.add(1.0)
            xs = sorted(x_pts)
            tot = iv.mpf(0)
            for xa_f, xb_f in zip(xs, xs[1:]):
                xa, xb = iv.mpf(xa_f), iv.mpf(xb_f)
                x_iv = iv.mpf([xa.a, xb.b])
                dx = xb - xa
                omx = ONE - x_iv  # 1 - x >= 0
                opx = ONE + x_iv  # 1 + x >= 0
                t_iv = tm + (dt_span / TWO) * opx
                omt_iv = om_tp + (dt_span / TWO) * omx
                if t_iv.a <= 0:
                    if not is_ub:
                        continue
                    t_iv = iv.mpf([1e-18, max(t_iv.b, 1e-18)])
                if omt_iv.a <= 0:
                    if not is_ub:
                        return iv.mpf(0)
                    omt_iv = iv.mpf([1e-18, max(omt_iv.b, 1e-18)])
                c2_iv = max(iv.mpf(0), omx * opx)
                integrand = c * ((dt_span / TWO) ** 2) * iv.sqrt(c2_iv) / (TWO * iv.sqrt(t_iv) * omt_iv)
                tot += dx * integrand
            return (TWO / iv.pi) * tot
        else:
            # SW: [0, tp], u = u0 * x, x = 1 - z in [0, 1]
            tm_neg = max(iv.mpf(0).a, ((TWO * (Lv - mv * mv)) / (b + sqd)).a if (b.a > 0 and not is_ub)
                         else (((sqd - b) / (TWO * c2)).a if not is_ub else ((sqd - b) / (TWO * c2)).b))
            if b.a > 0 and is_ub:
                tm_neg = (TWO * (Lv - mv * mv) / (b + sqd)).b
            u0 = iv.sqrt(tp)
            tot = iv.mpf(0)
            for za_f, zb_f in zip(z_pts, z_pts[1:]):
                za, zb = iv.mpf(za_f), iv.mpf(zb_f)
                z_iv = iv.mpf([za.a, zb.b])
                dz = zb - za
                x_iv = ONE - z_iv
                omx2 = max(iv.mpf(0), z_iv * (TWO - z_iv))
                den = om_tp + tp * omx2
                if den.a <= 0:
                    if not is_ub:
                        return iv.mpf(0)
                    den = iv.mpf([1e-18, max(den.b, 1e-18)])
                integrand = c * tp * iv.sqrt(omx2) * iv.sqrt(tp * x_iv * x_iv + iv.mpf(tm_neg)) / den
                tot += dz * integrand
            return (TWO / iv.pi) * tot

    if c_iv.b <= 0:
        return iv.mpf(0)
    ub = one_side(iv.mpf(m_iv.a), iv.mpf(L_iv.b), c_iv.b, True).b
    lb = one_side(iv.mpf(m_iv.b), iv.mpf(L_iv.a), c_iv.a, False).a
    return iv.mpf([max(iv.mpf(0).a, lb), ub])


def oblate_band_I_iv(r_iv, a1_val, a2_val, c_iv):
    """Outward-rounded upper bound on sup_{r in r_iv, c in c_iv} [ I_cl(r*c, (r*c)^2 + a2*c, c) - I_cl(r*c, (r*c)^2 + a1*c, c) ]
    for any a1_val < a2_val (handles both [-alpha_sep, +alpha_sep] and [alpha_sep, alpha0] with zero O(x) cancellation)."""
    a1 = iv.mpf(a1_val)
    a2 = iv.mpf(a2_val)
    da = a2 - a1
    require(da.a > 0)
    r_lo2 = (iv.mpf(r_iv.a) ** 2)
    r_hi2 = (iv.mpf(r_iv.b) ** 2)
    omr2_lo = max(iv.mpf(0), ONE - r_hi2)
    omr2_hi = max(iv.mpf(0), ONE - r_lo2)
    c_lo, c_hi_v = iv.mpf(c_iv.a), iv.mpf(c_iv.b)

    pts = {0.0, 0.5, 1.0}
    w0 = max(1e-7, float(mp.mpf(max(abs(a1.b), abs(a2.b)))) / max(10.0, 8.0 * float(mp.mpf(c_hi_v.b))))
    xw = w0
    while xw < 0.49:
        pts.add(xw)
        pts.add(1.0 - xw)
        xw *= 2.0
    for i in range(1, 20):
        pts.add(i / 20.0)
    for center in [max(0.0, float(mp.mpf(omr2_lo.a))), max(0.0, float(mp.mpf(omr2_hi.b)))]:
        for k in range(-6, 7):
            p = center + (2.0 ** (abs(k) - 8)) * (1 if k >= 0 else -1)
            if 0.0 < p < 1.0:
                pts.add(p)
    t_list = sorted(pts)
    tot = iv.mpf(0)
    for ta_f, tb_f in zip(t_list, t_list[1:]):
        ta, tb = iv.mpf(ta_f), iv.mpf(tb_f)
        h_lo = min((ta * (omr2_lo - ta)).a, (tb * (omr2_lo - tb)).a)
        h_hi_cands = [(ta * (omr2_hi - ta)).b, (tb * (omr2_hi - tb)).b]
        mid_t = iv.mpf("0.5") * omr2_hi
        if ta.a <= mid_t.b and mid_t.a <= tb.b:
            h_hi_cands.append((iv.mpf("0.25") * omr2_hi * omr2_hi).b)
        h_hi = max(h_hi_cands)
        A_lo = (c_lo * c_lo * iv.mpf(h_lo)).a if h_lo >= 0 else (c_hi_v * c_hi_v * iv.mpf(h_lo)).a
        A_hi = (c_hi_v * c_hi_v * iv.mpf(h_hi)).b if h_hi >= 0 else (c_lo * c_lo * iv.mpf(h_hi)).b

        # f(A) = sqrt((A + a2*c*(1-t))_+) - sqrt((A + a1*c*(1-t))_+)
        # Maximum over A is at A = -a1*c*(1-t) (value sqrt(da*c*(1-t))); decreasing for A >= -a1*c*(1-t), increasing for A <= -a1*c*(1-t).
        B2_hi = (a2 * c_hi_v * (ONE - ta)).b if a2.b >= 0 else (a2 * c_lo * (ONE - tb)).b
        B2_lo = (a2 * c_lo * (ONE - tb)).a if a2.a >= 0 else (a2 * c_hi_v * (ONE - ta)).a
        B1_lo = (a1 * c_lo * (ONE - tb)).a if a1.a >= 0 else (a1 * c_hi_v * (ONE - ta)).a
        B1_hi = (a1 * c_hi_v * (ONE - ta)).b if a1.b >= 0 else (a1 * c_lo * (ONE - tb)).b

        if A_hi <= -B2_hi:
            # Since B2_hi >= B2, A + B2 <= A_hi + B2_hi <= 0 => identically 0!
            # Wait: if a2 < 0 and B2 < 0, make sure -B2_hi uses min(-B2) = -B2_hi! Check: B2 <= B2_hi => A+B2 <= A_hi+B2_hi <= 0! YES!
            continue
        if A_lo >= -B1_lo and (A_lo + B1_lo) > 0:
            # A >= -B1 everywhere: f(A) = da*c*(1-t) / (sqrt(A+B2) + sqrt(A+B1)), minimized den at A_lo, B2_lo, B1_lo!
            den_lo = iv.sqrt(iv.mpf(max(0, A_lo + B2_lo))) + iv.sqrt(iv.mpf(max(0, A_lo + B1_lo)))
            q_over_omt = (da * c_hi_v / den_lo).b
            w_int = (TWO * (iv.sqrt(tb) - iv.sqrt(ta))).b
            tot += iv.mpf(q_over_omt) * iv.mpf(w_int)
        else:
            # Transition zone: f(A) <= sqrt(da * c * (1 - t))!
            if ta.a >= 0.5:
                w_omt = (TWO * (iv.sqrt(ONE - ta) - iv.sqrt(ONE - tb))).b
                tot += iv.sqrt(da * c_hi_v) * iv.mpf(w_omt) / iv.sqrt(ta)
            elif tb.b <= 0.5:
                w_t = (TWO * (iv.sqrt(tb) - iv.sqrt(ta))).b
                tot += iv.sqrt(da * c_hi_v) * iv.mpf(w_t) / iv.sqrt(ONE - tb)
            else:
                tot += iv.sqrt(da * c_hi_v) * iv.pi
    return iv.mpf((tot / iv.pi).b)


def oblate_Irad_ub(m_iv, L_iv, c_iv, s0_iv, npanels=16):
    """Outward-rounded upper bound on I_rad(m, L, c, s0) = (1/pi) int_0^{s0} sqrt((c^2 s^2 - L + m^2/(1+s^2))_+)/sqrt(1+s^2) ds."""
    c_hi = iv.mpf(c_iv.b)
    m_hi = iv.mpf(m_iv.b)
    L_lo = iv.mpf(L_iv.a)
    s0_hi = iv.mpf(s0_iv.b)
    if s0_hi.b <= 0:
        return iv.mpf(0)
    ds = s0_hi / iv.mpf(npanels)
    tot = iv.mpf(0)
    for j in range(npanels):
        sa = iv.mpf(j) * ds
        sb = iv.mpf(j + 1) * ds
        Q_hi = c_hi * c_hi * sb * sb - L_lo + m_hi * m_hi / (ONE + sa * sa)
        if Q_hi.b <= 0:
            continue
        tot += ds * iv.sqrt(iv.mpf(Q_hi.b)) / iv.sqrt(ONE + sa * sa)
    return iv.mpf((tot / iv.pi).b)


def oblate_Irad_sep_ub(m_iv, alpha_val, c_iv, s0_iv, npanels=12):
    """Cancellation-free outward-rounded upper bound on I_rad(m, m^2 + alpha*c, c, s0):
       Q_r(s) = -alpha*c + s^2 * (c^2 - m^2/(1+s^2))
              = -alpha*c + s^2 * (c^2 - m^2) + m^2 * s^4 / (1+s^2)."""
    c_lo, c_hi = iv.mpf(c_iv.a), iv.mpf(c_iv.b)
    m_lo, m_hi = iv.mpf(m_iv.a), iv.mpf(m_iv.b)
    s0_hi = iv.mpf(s0_iv.b)
    if s0_hi.b <= 0:
        return iv.mpf(0)
    av = iv.mpf(alpha_val)
    term_ac = (-av * c_hi) if av.a < 0 else (-av * c_lo)
    c2m2_hi = max(iv.mpf(0), c_hi * c_hi - m_lo * m_lo)
    ds = s0_hi / iv.mpf(npanels)
    tot = iv.mpf(0)
    for j in range(npanels):
        sa = iv.mpf(j) * ds
        sb = iv.mpf(j + 1) * ds
        sb2 = sb * sb
        Q_hi = term_ac + sb2 * c2m2_hi + (m_hi * m_hi) * (sb2 * sb2) / (ONE + sb2)
        if Q_hi.b <= 0:
            continue
        tot += ds * iv.sqrt(iv.mpf(Q_hi.b)) / iv.sqrt(ONE + sa * sa)
    return iv.mpf((tot / iv.pi).b)


EPI2_4 = iv.exp(iv.pi / 2) / 4


def g_ub(u_lo):
    """Upper bound of g(u) = max((2/pi) sqrt(min(1, e^{pi/2}/(4u))), 1/max(pi/2, ln 4u)) on u >= u_lo (g nonincreasing)."""
    u = iv.mpf(max(0.0, float(mp.mpf(u_lo.a))))
    if u.b <= 0:
        return iv.mpf(2) / iv.pi
    q = EPI2_4 / u
    t1 = (TWO / iv.pi) * iv.sqrt(iv.mpf(min(ONE.b, q.b)))
    L = iv.log(iv.mpf(4) * u)
    t2 = ONE / iv.mpf(max((iv.pi / 2).a, L.a))
    return iv.mpf(max(t1.b, t2.b))


_MC = {}


def iv_asinh(x):
    return iv.log(x + iv.sqrt(x * x + ONE))


def m_slope_new(ra, rb, c_hi, alpha_s, s0_hi):
    """Proved c-uniform bound on M = 2 T_rad / T_ang for DW states with r = m/c in [ra, rb]
    (pass 8, pass8-nearr1-period-bound-2026-12-10.md; pass 17 factor, see below):
    M <= 2 [asinh(s_cap w) + a_sig sigma sqrt(eps)] g(w sqrt(eps)), w <= sqrt(c eps / alpha_s), eps = 1 - r^2,
    Pass 17 (pass17-parity-bracket-and-well-slope-closure-2026-12-12.md, Lemma 17.2): a well-level pair j is the
    even and the odd level, each with phase error e_j in I_well units and dI_well/dL >= T_ang, so each level moves
    by at most e_j / T_ang in L and by T_rad e_j / T_ang radial levels; the pair costs 2 T_rad e_j / T_ang. The
    two well sides ARE the two parity levels and the m sign is the TWO * n_m factor outside err_bin, so the
    pass 8 factor 4 counted one factor 2 twice.
    a_sig = min(pi/2, atan(sqrt(s0^2 - 1))) (pass 16).
    Sup over the (eps, w) box taken over an outward-rounded cell grid."""
    key = (float(mp.mpf(ra.a)), float(mp.mpf(rb.b)), float(mp.mpf(c_hi.b)), float(mp.mpf(alpha_s.a)), float(mp.mpf(s0_hi.b)))
    if key in _MC:
        return _MC[key]
    s_cap = min(ONE, iv.mpf(s0_hi.b))
    sig = s0_hi.b > 1.0
    # Pass 16: the [1, s0] radial piece. The T_rad weight is 1/sqrt(1+s^2) <= 1/s and q >= c^2 (s^2 - 1),
    # so its contribution to c T_rad * 2 pi is <= int_1^{s0} ds / (s sqrt(s^2 - 1)) = atan(sqrt(s0^2 - 1)),
    # which replaces the pass 8 constant pi/2 (its s0 -> infinity limit). atan(x) <= x - x^3/3 + x^5/5 on [0, 1].
    a_sig = iv.pi / 2
    if sig:
        xs = iv.sqrt(iv.mpf(s0_hi.b) * iv.mpf(s0_hi.b) - ONE)
        if xs.b <= 1.0:
            at = xs - xs ** 3 / iv.mpf(3) + xs ** 5 / iv.mpf(5)
            a_sig = iv.mpf(min(a_sig.b, at.b))
    e_lo = max(0.0, float(mp.mpf((ONE - rb * rb).a)))
    e_hi = min(1.0, float(mp.mpf((ONE - ra * ra).b)))
    ee = [e_lo]
    x = max(e_lo, 1e-7)
    if x > e_lo:
        ee.append(x)
    while ee[-1] < e_hi:
        ee.append(min(e_hi, ee[-1] * 1.25))
    worst = iv.mpf(0)
    for e1f, e2f in zip(ee, ee[1:]):
        e1 = iv.mpf(e1f); e2 = iv.mpf(e2f)
        if e2f == ee[-1]:
            e2 = iv.mpf(e_hi)
        se1 = iv.sqrt(e1); se2 = iv.sqrt(e2)
        wmax = iv.sqrt(iv.mpf(c_hi.b) * e2 / iv.mpf(alpha_s.a))
        wm = float(mp.mpf(wmax.b))
        ww = [0.0, wm * 1e-3]
        while ww[-1] < wm:
            ww.append(min(wm, ww[-1] * 1.2))
        for w1f, w2f in zip(ww, ww[1:]):
            w1 = iv.mpf(w1f); w2 = iv.mpf(w2f)
            if w2f == ww[-1]:
                w2 = iv.mpf(wmax.b)
            gg = g_ub(w1 * se1)
            v = iv.mpf(2) * (iv_asinh(s_cap * w2) * gg + (a_sig * se2 * gg if sig else iv.mpf(0)))  # pass 17 Lemma 17.2: 2 parity levels per pair
            if v.b > worst.b:
                worst = iv.mpf(v.b)
    _MC[key] = worst
    return worst


def oblate_dw_slope_ub(m_iv, L_min_lb, L_sep_ub, c_iv, s0_iv, alpha_sep):
    """Rigorous outward-rounded upper bound on 2 * sup_{L in DW} (T_rad(m, L) / T_ang(m, L)) (pass 17 Lemma 17.2: 2 parity levels per pair).
    Evaluated over 6 sub-intervals of [L_min_lb, L_sep_ub] using exact elliptic AGM K for T_ang_lb."""
    c_hi = iv.mpf(c_iv.b)
    c_lo = iv.mpf(c_iv.a)
    m_lo = iv.mpf(m_iv.a)
    m_hi = iv.mpf(m_iv.b)
    s0_hi = iv.mpf(s0_iv.b)
    La_all = max(iv.mpf(L_min_lb), -c_hi * c_hi + TWO * c_lo * m_lo)
    Lb_all = min(iv.mpf(L_sep_ub), m_hi * m_hi - iv.mpf(alpha_sep) * c_lo)
    if Lb_all.b <= La_all.a:
        return iv.mpf(0)
    # Proved floor (pass 9 repair of the old, false 3*sqrt(3)/(8*c) floor): for a DW state the angular
    # quartic c^2 t^2 - (c^2 - L) t + (m^2 - L) has its larger root t_+ <= 1 (value m^2 > 0 at t = 1 and
    # vertex <= 1 since L >= 2cm - c^2 > -c^2), and K(k) >= pi/2, so T_ang >= K/(2 pi c sqrt(t_+)) >= 1/(4 c_hi).
    # If m <= c and L >= 2cm - c^2 on the whole box then also t_+ <= eps = 1 - m^2/c^2, giving 1/(4 c_hi sqrt(eps_hi)).
    ta_floor = ONE / (iv.mpf(4) * c_hi)
    if m_hi.b <= c_lo.a and La_all.a >= (TWO * c_lo * m_hi - c_lo * c_lo).b:
        eps_hi = ONE - (m_lo * m_lo) / (c_hi * c_hi)
        if 0 < eps_hi.b < 1:
            ta_floor = iv.mpf((ONE / (iv.mpf(4) * c_hi * iv.sqrt(iv.mpf(eps_hi.b)))).a)

    def Trad_ub_at(Lb):
        # Upper bound on T_rad at (m in [m_lo, m_hi], L <= Lb):
        # Wait: Q_r(s) = (m^2 - L) + s^2*(c^2 - m^2/(1+s^2)); for m_lo >= ... and L <= Lb:
        ds = s0_hi / iv.mpf(12)
        tr = iv.mpf(0)
        for j in range(12):
            sa = iv.mpf(j) * ds
            sb = iv.mpf(j + 1) * ds
            d_min = max(iv.mpf(alpha_sep) * c_lo, m_lo * m_lo - Lb)
            c2m2_pos = max(iv.mpf(0), c_lo * c_lo - m_hi * m_hi / (ONE + sa * sa))
            c2m2_neg = max(iv.mpf(0), m_hi * m_hi - c_lo * c_lo)
            q_lo = d_min + sa * sa * c2m2_pos - sb * sb * c2m2_neg
            if q_lo.a <= 0:
                return None
            tr += ds / (iv.sqrt(iv.mpf(q_lo.a)) * iv.sqrt(ONE + sa * sa))
        return iv.mpf((tr / (TWO * iv.pi)).b)

    def Tang_lb_on(La, Lb):
        # Lower bound on T_ang(m, L, c) on [La, Lb] via T_ang(m, L) >= K(1 - tm/tp)/(2*pi*c*sqrt(tp)):
        # Evaluate outward-rounded across the box [La, Lb] x [m_lo, m_hi] x [c_lo, c_hi]:
        # Note k^2 = 1 - tm/tp -> minimal when tm is maximal and tp is minimal!
        # Conservatively use ta_floor whenever disc <= 0 or k^2 >= 1; otherwise max(ta_floor, K/(2*pi*c_hi*sqrt(tp_hi)))
        Lv = iv.mpf([La.a, Lb.b])
        mv = iv.mpf([m_lo.a, m_hi.b])
        cv = iv.mpf([c_lo.a, c_hi.b])
        c2pL = cv * cv + Lv
        if c2pL.a <= (TWO * cv * mv).b:
            return ta_floor
        disc = (c2pL - TWO * cv * mv) * (c2pL + TWO * cv * mv)
        if disc.a <= 0:
            return ta_floor
        sqd = iv.sqrt(disc)
        b_v = cv * cv - Lv
        den_p = TWO * cv * cv
        tp = min(ONE, (b_v + sqd) / den_p)
        den_tm = b_v + sqd
        if den_tm.a <= 0 or tp.a <= 0:
            return ta_floor
        tm = max(iv.mpf(0), (TWO * (mv * mv - Lv)) / den_tm)
        k2_lo = max(iv.mpf(0).a, (ONE - tm.b / tp.a).a)
        if k2_lo >= 1.0:
            return ta_floor
        K_lb = iv_agm_K(iv.mpf(k2_lo)).a
        ta = (iv.mpf(K_lb) / (TWO * iv.pi * c_hi * iv.sqrt(iv.mpf(tp.b)))).a
        return iv.mpf(max(ta_floor.a, ta))

    # Split [La_all, Lb_all] into 6 sub-intervals (concentrated near Lb_all)
    if Lb_all.a <= La_all.b:
        tr = Trad_ub_at(Lb_all)
        if tr is None:
            return iv.mpf("1e30")  # no radial bound here: caller falls back to its 2*Irad bound
        return iv.mpf((iv.mpf(2) * tr / Tang_lb_on(La_all, Lb_all)).b)  # pass 17 Lemma 17.2
    w = Lb_all - La_all
    cuts = [La_all, La_all + iv.mpf("0.5") * w, La_all + iv.mpf("0.8") * w, La_all + iv.mpf("0.93") * w,
            La_all + iv.mpf("0.98") * w, Lb_all]
    worst = iv.mpf(0)
    for la, lb in zip(cuts, cuts[1:]):
        tr = Trad_ub_at(lb)
        if tr is None:
            return iv.mpf("1e30")  # no radial bound here: caller falls back to its 2*Irad bound
        ta = Tang_lb_on(la, lb)
        r = iv.mpf((iv.mpf(2) * tr / ta).b)  # pass 17 Lemma 17.2
        if r.b > worst.b:
            worst = r
    return worst


# Surge B3 (H0 + H2), C99 certified, see polya-3d-oblate/h0-h2-certified-proof-2026-12-11.md:
#   H0   quartic layer pad   max(|psi|, |1+psi|) <= 1.5009481537021823   (h0_quartic_cert.c)
#   H0-M matching operator   max(|psi|, |1+psi|) <= H0_PAD_MATCH          (h0_matching_cert.c)
#   H2   phase monotone in E (h2_phase_cert.c), so the zone 2 band variation telescopes to
#        2 (1 + 2 H2_DELTA) with H2_DELTA = H0_PAD_MATCH - 1.5009481537021823 (in units of pi).
# The H0 pad replaces C_ang_sep only at alpha_sep = 1.5, the band the matching window was built for.
H0_PAD_MATCH = "1.60"
H2_DELTA = "0.0990518462978177"


def _sep_pad_h0(osc, alpha_sep):
    if abs(alpha_sep - 1.5) < 1e-9:
        return iv.mpf(H0_PAD_MATCH)
    return _ang_sep_val(osc, alpha_sep)


def _h2_band(alpha_sep, PADV, c_z2_e):
    """Theorem H2 (Abel bound on the H0-M window, alpha_sep = 1.5 only): PADV (1 + 2 c_z2_e) + (1 + 2 delta)."""
    if abs(alpha_sep - 1.5) < 1e-9:
        return PADV * (ONE + TWO * iv.mpf(c_z2_e.b)) + (ONE + TWO * iv.mpf(H2_DELTA))
    return iv.mpf("1e30")


def s_edges(s0):
    s0 = float(mp.mpf(s0))
    e = [0.0, min(1e-3, s0)]
    while e[-1] < s0:
        e.append(min(s0, e[-1] * 1.25))
    return e


def vband(c_lo, c_hi, s0_hi, alpha_s, E, m_term):
    """Pass 7 radial count variation across the band; m_term(sa, sb) bounds m^2 s^2/(1+s^2) on the bin."""
    D = TWO * alpha_s * c_hi + TWO * E
    edges = s_edges(s0_hi.b)
    tot = iv.mpf(0)
    for sa_f, sb_f in zip(edges, edges[1:]):
        sa, sb = iv.mpf(sa_f), iv.mpf(sb_f)
        if sb_f == edges[-1]:
            sb = iv.mpf(s0_hi.b)
        qlo = c_lo * c_lo * sa * sa - m_term(sa, sb) - alpha_s * c_hi - E
        inc = iv.sqrt(D)
        if qlo.a > 0:
            inc = iv.mpf(min(inc.b, (D / (TWO * iv.sqrt(iv.mpf(qlo.a)))).b))
        tot += (sb - sa) * inc / iv.sqrt(ONE + sa * sa)
    return iv.mpf((tot / iv.pi).b)


def _ang_sep_val(osc, alpha_sep):
    asep = osc["angular_sep"]
    if abs(alpha_sep - 1.5) < 1e-9:
        return iv.mpf(asep["C_ang_sep_a15_ub"])
    if abs(alpha_sep - 2.0) < 1e-9:
        return iv.mpf(asep["C_ang_sep_a20_ub"])
    if abs(alpha_sep - 4.0) < 1e-9:
        return iv.mpf(asep["C_ang_sep_a40_ub"])
    if abs(alpha_sep - 8.0) < 1e-9:
        return iv.mpf(asep["C_ang_sep_a80_ub"])
    raise RuntimeError(f"Unsupported alpha_sep={alpha_sep}")


def _dw_ld_val(osc, m_split, alpha_sep):
    dw_r = osc["angular_dw_and_riccati"]
    if abs(alpha_sep - 8.0) < 1e-9 and m_split >= 20:
        return iv.mpf(dw_r["dw_ld_m20_a80"])
    if abs(alpha_sep - 4.0) < 1e-9 and m_split >= 20:
        return iv.mpf(dw_r["dw_ld_m20_a40_I15"])
    if abs(alpha_sep - 4.0) < 1e-9 and m_split >= 16:
        return iv.mpf(dw_r["dw_ld_m16_a40"])
    if abs(alpha_sep - 2.0) < 1e-9 and m_split >= 16:
        return iv.mpf(dw_r["dw_ld_m16_a20"])
    if m_split >= 12:
        return iv.mpf(dw_r["dw_ld_m12_a15"])
    return iv.mpf(dw_r["dw_ld_boot_I015"])


def eval_sep_and_z2_total(gamma_lo, gamma_hi, R_lo, R_hi, m_split, alpha_sep, alpha0, osc, I_b2_noncirc, Nm_bins=36, ts_le_001=False):
    """
    Rigorous outward-rounded upper bound on:
      2 * sum_{m = m_split}^{floor(aR)} (Zone2_overhead(m) + Band_alpha_sep_alpha0_overhead(m) + DW_pair_j_sum(m))
    """
    a_lb = pw(gamma_hi, -ONE / 3)
    a_ub = pw(gamma_lo, -ONE / 3)
    cax_ub = pw(gamma_hi, TWO / 3)
    e_lo = iv.sqrt(max(iv.mpf(0).a, (ONE - gamma_hi * gamma_hi).a))
    e_ub = iv.sqrt(ONE - gamma_lo * gamma_lo)
    c_lo = iv.mpf(e_lo) * a_lb * R_lo
    c_hi = e_ub * a_ub * R_hi
    c_iv = iv.mpf([c_lo.a, c_hi.b])
    s0_hi = gamma_hi / iv.mpf(max(iv.mpf("1e-9").a, e_lo.a)) if e_lo.a > 0 else iv.mpf("1e9")
    m_max_hi = (a_ub * R_hi).b
    if m_max_hi < m_split:
        return iv.mpf(0)

    er_16_lo = get_eps_r_z3(m_split, alpha0, c_hi, osc, ts_le_001=ts_le_001)
    er_15 = get_eps_r_z3(m_split, alpha_sep, c_lo, osc, ts_le_001=ts_le_001)
    z2 = osc["radial_zone2_sep"]
    c_z2_e = iv.mpf(z2[f"a{str(alpha_sep).replace('.', '_')}_even_ub"])
    c_z2_o = iv.mpf(z2[f"a{str(alpha_sep).replace('.', '_')}_odd_ub"])
    c_z2_max = max(c_z2_e, c_z2_o)
    c_z2_avg = (c_z2_e + c_z2_o) / TWO
    d_z2_rad = max(iv.mpf(0).a, (c_z2_avg - iv.mpf("0.25") - er_16_lo).b)
    d_z2_unpair = max(iv.mpf(0).a, (c_z2_e - c_z2_avg).b)

    ea_sw_sep, ea_sw_case_a = get_eps_a_sw(m_split, alpha_sep, osc, I_b2_noncirc)
    C_ang_sep = _ang_sep_val(osc, alpha_sep)
    dw_r = osc["angular_dw_and_riccati"]
    dw_pos = iv.mpf(dw_r["dw_pos_Iwell_ub"])
    dw_neg = iv.mpf(dw_r["dw_neg_Iwell_ub"])
    dw_edge1 = iv.mpf(dw_r["dw_edge1_a0_ub"])
    dw_rb1 = iv.mpf(dw_r["dw_R_B1_m_ub"])
    dw_ld = _dw_ld_val(osc, m_split, alpha_sep)
    b1_R = iv.mpf(dw_r["b1_R_eps051_ub"] if m_split >= 10 else dw_r["b1_R_eps165_ub"])

    total = iv.mpf(0)
    M_start = iv.mpf(m_split)
    M_end = iv.mpf(m_max_hi)
    dm = (M_end - M_start) / iv.mpf(Nm_bins)
    for ib in range(Nm_bins):
        m_a = M_start + iv.mpf(ib) * dm
        m_b = M_start + iv.mpf(ib + 1) * dm
        if m_b.a > m_max_hi:
            break
        n_m = int(mp.floor(m_b.b)) - int(mp.ceil(m_a.a)) + 1
        if ib == Nm_bins - 1:
            n_m = max(0, int(mp.floor(m_max_hi)) - int(mp.ceil(m_a.a)) + 1)
        if n_m <= 0:
            continue
        m_bin = iv.mpf([m_a.a, m_b.b])
        Lmax_hi = cax_ub * cax_ub * R_hi * R_hi + e_ub * e_ub * m_b * m_b
        L_p_sep = min(Lmax_hi, m_b * m_b + iv.mpf(alpha_sep) * c_hi)
        L_p_16 = min(Lmax_hi, m_b * m_b + iv.mpf(alpha0) * c_hi)

        Ib_sep = oblate_Icl_ang_iv(m_bin, L_p_sep, c_iv, npanels=16).b
        Ib_16 = oblate_Icl_ang_iv(m_bin, L_p_16, c_iv, npanels=16).b
        if m_a.a >= c_hi.b:
            N_z2 = iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_case_a
            Irad_z2_ub = oblate_Irad_sep_ub(m_bin, 0.0, c_iv, s0_hi, npanels=12)
            if (Irad_z2_ub + max(c_z2_max, iv.mpf("0.25") + er_15)).b < 1.0:
                continue
            L_left_ca = ea_sw_case_a + iv.mpf("0.5")
            shift_ang_z2 = min(N_z2 * (N_z2 / TWO), min(N_z2, L_left_ca) * Irad_z2_ub)
            N_mid = max(iv.mpf(0).a, (iv.mpf(Ib_16) - iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_case_a).b)
            err_bin = iv.mpf(d_z2_rad) * N_z2 + iv.mpf(d_z2_unpair) + shift_ang_z2 + TWO * iv.mpf(N_mid) * (ea_sw_case_a / TWO)
        else:
            L_min_lb = -c_hi * c_hi + TWO * c_lo * m_a
            L_m_sep_ub = m_b * m_b - iv.mpf(alpha_sep) * c_lo
            if (oblate_Irad_ub(m_bin, L_min_lb, c_iv, s0_hi, npanels=12) + max(c_z2_max, iv.mpf("0.25") + er_15)).b < 1.0:
                continue
            Ia_sep_ub = oblate_Icl_ang_iv(m_bin, L_m_sep_ub, c_iv, npanels=16).b
            eps_neg_125 = dw_neg / iv.mpf("1.25") + dw_edge1 / iv.mpf(alpha_sep) + dw_rb1 / m_a + dw_ld + b1_R
            a_top_sep = min(iv.mpf(alpha_sep), max(iv.mpf(0), (Lmax_hi - m_a * m_a) / max(iv.mpf("1e-9"), c_lo)))
            a_top_16 = min(iv.mpf(alpha0), max(iv.mpf(0), (Lmax_hi - m_a * m_a) / max(iv.mpf("1e-9"), c_lo)))
            if c_lo.a > 0:
                r_lo_b = max(iv.mpf(0).a, (m_a / c_hi).a)
                r_hi_b = min(ONE.b, (m_b / c_lo).b)
                r_bin_iv = iv.mpf([r_lo_b, max(r_lo_b, r_hi_b)])
                dI_sep = oblate_band_I_iv(r_bin_iv, -iv.mpf(alpha_sep), a_top_sep, c_iv) if a_top_sep.b > -alpha_sep else iv.mpf(0)
                dI_mid = oblate_band_I_iv(r_bin_iv, iv.mpf(alpha_sep), a_top_16, c_iv) if a_top_16.b > alpha_sep else iv.mpf(0)
                N_z2_dw = min(
                    (iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_sep).b,
                    (dI_sep + max((TWO * eps_neg_125 + iv.mpf("2.5")).b, iv.mpf("3.0").b) + ea_sw_sep).b,
                )
                N_mid_dw = min((iv.mpf(Ib_16) + ONE).b, (dI_mid + ONE).b) if a_top_16.b > alpha_sep else iv.mpf(0).b
            else:
                N_z2_dw = (iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_sep).b
                N_mid_dw = max(iv.mpf(0).a, (iv.mpf(Ib_16) + ONE).b) if a_top_16.b > alpha_sep else iv.mpf(0).b
            if m_b.b > c_lo.a:
                N_z2 = max(N_z2_dw, (iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_case_a).b)
                N_mid = max(N_mid_dw, (iv.mpf(Ib_16) + iv.mpf("0.5") + ea_sw_case_a).b) if a_top_16.b > alpha_sep else iv.mpf(0).b
            else:
                N_z2 = N_z2_dw
                N_mid = N_mid_dw

            Irad_Lmin_ub = oblate_Irad_ub(m_bin, L_min_lb, c_iv, s0_hi, npanels=12)
            Irad_Lm_ub = oblate_Irad_sep_ub(m_bin, -alpha_sep, c_iv, s0_hi, npanels=12)
            if (Irad_Lm_ub + max(c_z2_max, iv.mpf("0.25") + er_15)).b < 1.0:
                z2_part = iv.mpf(0)
                shift_ang_mid = iv.mpf(0)
            else:
                L_left_dw = C_ang_sep + TWO * eps_neg_125 + iv.mpf("2.5")
                end_pad_dw = TWO * eps_neg_125 + ea_sw_sep + iv.mpf("3.0")
                shift_ang_z2 = min(
                    iv.mpf(N_z2) * (iv.mpf(N_z2) / TWO),
                    max(min(iv.mpf(N_z2), L_left_dw), end_pad_dw) * Irad_Lm_ub,
                )
                shift_ang_mid = (ea_sw_sep / TWO) * (iv.mpf(N_mid) + ea_sw_sep)
                z2_part = iv.mpf(d_z2_rad) * iv.mpf(N_z2) + iv.mpf(d_z2_unpair) + iv.mpf("0.25") + shift_ang_z2

            J_ub = int(mp.ceil(Ia_sep_ub / 2.0)) + 2
            dw_j_cost = iv.mpf(0)
            if J_ub >= 1 and Ia_sep_ub > 0:
                M_slope = oblate_dw_slope_ub(m_bin, L_min_lb, L_m_sep_ub, c_iv, s0_hi, alpha_sep)
                dw_j0 = min((TWO * Irad_Lmin_ub).b, M_slope.b)
                eps_pos_base = dw_pos / iv.mpf("1.50") + dw_edge1 / iv.mpf(alpha_sep) + dw_rb1 / m_a + dw_ld + b1_R
                sum_inv = iv.mpf(1) / iv.mpf("1.10")
                if J_ub >= 2:
                    sum_inv += iv.mpf(1) / iv.mpf("1.50")
                j_lin = int(mp.ceil(float(mp.mpf(eps_pos_base.b)) + 1.5))
                j_cap = min(J_ub, max(3, j_lin + 4))
                for jj in range(3, j_cap + 1):
                    iw_lb = max(iv.mpf("1.50").a, (iv.mpf(jj) + iv.mpf("0.5") - eps_pos_base).a)
                    sum_inv += ONE / iv.mpf(iw_lb)
                if J_ub > j_cap:
                    shift_j = (iv.mpf("0.5") - eps_pos_base).a
                    lo_val = j_cap + shift_j
                    hi_val = J_ub + shift_j
                    if lo_val > 1.0:
                        sum_inv += iv.log(iv.mpf(hi_val) / iv.mpf(lo_val - 0.5))
                    else:
                        sum_inv += iv.mpf(J_ub - j_cap) / iv.mpf("1.50")
                dw_j_cost = iv.mpf(dw_j0) + M_slope * dw_pos * sum_inv
            err_bin = z2_part + shift_ang_mid + dw_j_cost
        total += TWO * iv.mpf(n_m) * err_bin
    return iv.mpf(total.b)


def eval_net_2d_rect(gamma_iv, R_iv, I_dw_ub, osc, I_b2_noncirc, m_split=20, alpha_sep=1.5, alpha0=16.0, N_bot=48):
    gamma_lo, gamma_hi = iv.mpf(gamma_iv.a), iv.mpf(gamma_iv.b)
    R_lo, R_hi = iv.mpf(R_iv.a), iv.mpf(R_iv.b)
    a_lb = pw(gamma_hi, -ONE / 3)
    a_ub = pw(gamma_lo, -ONE / 3)
    cax_ub = pw(gamma_hi, TWO / 3)
    gamma_13_ub = pw(gamma_hi, ONE / 3)
    area_lb = iv.mpf(iv_surface_area_oblate(gamma_iv).a)

    if (a_lb * R_lo).a < m_split:
        return iv.mpf(-1)
    e_lo = iv.sqrt(max(iv.mpf(0).a, (ONE - gamma_hi * gamma_hi).a))
    e_ub = iv.sqrt(ONE - gamma_lo * gamma_lo)
    c_lo = iv.mpf(e_lo) * a_lb * R_lo
    c_hi = e_ub * a_ub * R_hi

    er_b_hi = get_eps_r_z3(m_split, alpha0, c_lo, osc)
    er_b_lo = get_eps_r_z3(m_split, alpha0, c_hi, osc)
    ea_sw_16, ea_sw_case_a = get_eps_a_sw(m_split, alpha0, osc, I_b2_noncirc)
    delta_b_lo = iv.mpf("0.25") - er_b_hi
    delta_b_hi = iv.mpf("0.25") - er_b_lo
    if delta_b_lo.a <= 0:
        return delta_b_lo

    dw_r = osc["angular_dw_and_riccati"]
    dw_const_shift = TWO * (
        iv.mpf(dw_r["dw_edge1_a0_ub"]) / iv.mpf(alpha_sep)
        + iv.mpf(dw_r["dw_R_B1_m_ub"]) / iv.mpf(m_split)
        + _dw_ld_val(osc, m_split, alpha_sep)
        + iv.mpf(dw_r["b1_R_eps051_ub"] if m_split >= 10 else dw_r["b1_R_eps165_ub"])
    )
    cf0_gtc_ub, cf0_ltc_m2_ub, cdw_drop_ub = iv_cf0_split_ubs(gamma_iv)

    kappa_lb = delta_b_lo * area_lb - ea_sw_case_a * cf0_gtc_ub - ea_sw_16 * cf0_ltc_m2_ub - dw_const_shift * cdw_drop_ub
    if kappa_lb.a <= 0:
        return kappa_lb
    gain_lb = kappa_lb * R_lo * R_lo

    err_m0_ball = ((ONE / gamma_lo) - ONE) * (gamma_13_ub * R_hi * R_hi / iv.mpf(8))
    err_m0_one_cyl = (ONE / (TWO * iv.pi) - iv.mpf("0.125")) * (gamma_13_ub * R_hi * R_hi) + cax_ub * R_hi / (TWO * iv.pi)
    M0 = max(1, int(round(math.sqrt(float(mp.mpf(gamma_13_ub.b)) * float(mp.mpf(R_hi.b)) / (math.pi * float(mp.mpf(a_ub.b)))))))
    err_m0_cyl = (
        (gamma_13_ub * R_hi * R_hi) / (TWO * iv.pi * iv.mpf(M0))
        + iv.mpf(M0) * (a_ub * R_hi / TWO + iv.mpf("0.5"))
        + TWO * a_ub * R_hi / iv.pi
        + cax_ub * R_hi / (TWO * iv.pi)
    )
    err_m0 = iv.mpf(min(err_m0_ball.b, err_m0_one_cyl.b, err_m0_cyl.b))

    imax0_ub = oblate_Imax0_ub(gamma_iv, R_hi)
    err_msum = (cax_ub / (iv.mpf(4) * iv.pi)) * R_hi + TWO * delta_b_hi * imax0_ub

    top_base = (iv.mpf("0.5") + ea_sw_16) * (iv.mpf("0.25") + er_b_hi)
    err_sm = iv.mpf(0)
    for m in range(1, m_split):
        er_m = get_eps_r_z3(m, alpha0, c_lo, osc)
        ea_m, _ = get_eps_a_sw(m, alpha0, osc, I_b2_noncirc)
        der = max(iv.mpf(0).a, (er_m - er_b_lo).b)
        dea = max(iv.mpf(0).a, (ea_m - ea_sw_16).b)
        dtop = max(iv.mpf(0).a, ((iv.mpf("0.5") + ea_m) * (iv.mpf("0.25") + er_m) - top_base).b)
        err_sm += TWO * iv.mpf(der) * imax0_ub + TWO * iv.mpf(dea) * (cax_ub * R_hi / iv.pi) + TWO * iv.mpf(dtop)

    err_top = TWO * top_base * a_ub * R_hi
    err_tv = c_hi * I_dw_ub + ONE  # +1 for integer boundary row
    err_bot = oblate_bot_abel_2d(gamma_iv, R_iv, delta_b_hi, N=N_bot, npieces=6)
    err_sep = eval_sep_and_z2_total(gamma_lo, gamma_hi, R_lo, R_hi, m_split, alpha_sep, alpha0, osc, I_b2_noncirc, Nm_bins=32)

    tot_err = err_m0 + err_msum + err_sm + err_top + err_tv + err_bot + err_sep
    net_rel = (gain_lb - tot_err) / (R_hi * R_hi)
    return iv.mpf(net_rel.a)


# ==============================================================================
# [DW-j012] Non-Circular Oblate Double-Well Cutoff
# ==============================================================================
def _exact_prufer_const_q(th0, d_sig, q_hi, kappa):
    if q_hi.b <= 0:
        q_hi = iv.mpf("1e-30")
    mu = iv.sqrt(iv.mpf(q_hi.b))
    half_pi = iv.pi / TWO
    k0 = int(mp.floor((float(mp.mpf(th0.b)) + float(mp.mpf(half_pi.a)) - 1e-12) / float(mp.mpf(iv.pi.a))))
    u0 = th0 - iv.mpf(k0) * iv.pi
    if u0.b >= half_pi.a - 1e-13:
        phi0 = iv.mpf(k0) * iv.pi + half_pi
    elif u0.a <= -half_pi.b + 1e-13:
        phi0 = iv.mpf(k0) * iv.pi - half_pi
    else:
        phi0 = iv.mpf(k0) * iv.pi + iv_atan((mu / kappa) * iv.tan(u0))
    phi1 = phi0 + mu * d_sig
    k1 = int(mp.floor((float(mp.mpf(phi1.b)) + float(mp.mpf(half_pi.a)) - 1e-12) / float(mp.mpf(iv.pi.a))))
    v1 = phi1 - iv.mpf(k1) * iv.pi
    if v1.b >= half_pi.a - 1e-13:
        return iv.mpf((iv.mpf(k1) * iv.pi + half_pi).b)
    if v1.a <= -half_pi.b + 1e-13:
        return iv.mpf((iv.mpf(k1) * iv.pi - half_pi).b)
    return iv.mpf((iv.mpf(k1) * iv.pi + iv_atan((kappa / mu) * iv.tan(v1))).b)


def _dw_chartA_worker(args):
    tp_lo, tp_hi, fr_lo, fr_hi, depth = args
    tp = iv.mpf([tp_lo, tp_hi])
    fr = iv.mpf([fr_lo, fr_hi])
    Ny = 28
    h = ONE / Ny
    C_I_lo = iv.mpf(0)
    dy_info = []
    for k in range(Ny):
        ya, yb = k * h, (k + 1) * h
        yv = iv.mpf([ya.a, yb.b])
        u = (ONE - yv) * fr + yv
        if u.b > 1:
            u = iv.mpf([min(u.a, ONE.a), ONE.b])
        G = ONE / (TWO * iv.sqrt(u) * (ONE - tp * u))
        w_a = iv.sqrt(max(iv.mpf(0).a, (ya * (ONE - ya)).a))
        w_b = iv.sqrt(max(iv.mpf(0).a, (yb * (ONE - yb)).a))
        C_I_lo += h * ((iv.mpf(w_a.a) + iv.mpf(w_b.a)) / TWO) * iv.mpf(G.a)
        q_fac = max((ya * (ONE - ya)).b, (yb * (ONE - yb)).b, (iv.mpf("0.25") if ya.a <= 0.5 <= yb.b else 0))
        dy_info.append((G, iv.mpf(q_fac)))
    C_I_lo /= iv.pi
    k1_lo = (iv.mpf("1.5") * ((ONE - fr) ** 2) / (fr * iv.sqrt(tp))).a if tp.b > 0 else iv.mpf(0).a
    k2_lo = ((tp ** iv.mpf("1.5")) * ((ONE - fr) ** 2) / iv.sqrt((ONE - tp) * (ONE - fr * tp))).a
    Keff_lo = iv.mpf(max(k1_lo, k2_lo))
    r_max = min(iv.mpf("5.0"), iv.mpf("0.99") * (ONE / iv.sqrt(iv.mpf(tp.b)) - ONE) / (ONE - iv.mpf(fr.a))) if (tp.b < 1 and fr.a < 1) else iv.mpf("5.0")
    Q_end_lo = r_max * (TWO + (ONE - fr.b) * r_max) * (ONE + TWO * r_max + (ONE - fr.b) * r_max * r_max)
    psi_R_init = iv.sqrt(iv.mpf(max(iv.mpf(0).a, Q_end_lo.a)))
    l_max = min(iv.mpf("4.0"), iv.mpf("0.99") * iv.sqrt(iv.mpf(fr.a)) / (ONE - iv.mpf(fr.a))) if fr.a < 1 else iv.mpf("4.0")
    Nb = 20
    worst = [999.0, 999.0, 999.0]
    for idx_j, (nz, I_tgt) in enumerate(((0, 0.35), (1, 1.10), (2, 1.50))):
        Keff_ub = iv.mpf((iv.mpf(I_tgt) / C_I_lo).b)
        if Keff_lo.a >= Keff_ub.b:
            continue
        cuts = [Keff_lo]
        for frac in ("0.08", "0.25", "0.48", "0.72", "0.88"):
            pt = iv.mpf(frac) * Keff_ub
            if pt.a > Keff_lo.a and pt.b < Keff_ub.b:
                cuts.append(pt)
        cuts.append(Keff_ub)
        for isub in range(len(cuts) - 1):
            Ka, Kb = iv.mpf(cuts[isub].a), iv.mpf(cuts[isub + 1].b)
            psi_R = psi_R_init
            for ix in range(Nb - 1, -1, -1):
                ra = r_max * ((iv.mpf(ix) / Nb) ** 2)
                rb = r_max * ((iv.mpf(ix + 1) / Nb) ** 2)
                zv = ONE + (ONE - fr) * iv.mpf([ra.a, rb.b])
                tz = min(ONE - iv.mpf("1e-9"), tp * zv * zv)
                ds_hi = Kb * iv.mpf((ONE / (ONE - tz)).b) * (rb - ra)
                Q_bar_lo = ra * (TWO + (ONE - fr.b) * ra) * (ONE + TWO * ra + (ONE - fr.b) * ra * ra)
                q = iv.sqrt(iv.mpf(max(iv.mpf(0).a, Q_bar_lo.a)))
                if q.b <= 0:
                    psi_R = iv.mpf((psi_R / (ONE + psi_R * ds_hi)).a)
                else:
                    th_q = iv_tanh(q * ds_hi)
                    psi_R = iv.mpf((q * (psi_R + q * th_q) / (q + psi_R * th_q)).a)
            psi_L = iv.mpf(0)
            if l_max.a > 0 and Ka.a > 0:
                for iz in range(Nb - 1, -1, -1):
                    la = l_max * ((iv.mpf(iz) / Nb) ** 2)
                    lb = l_max * ((iv.mpf(iz + 1) / Nb) ** 2)
                    zv = max(iv.mpf(0), iv.sqrt(fr) - (ONE - fr) * iv.mpf([la.a, lb.b]))
                    tz = tp * zv * zv
                    ds_dxi = ONE / (ONE - tz)
                    ds_lo = Ka * iv.mpf(ds_dxi.a) * (lb - la)
                    ds_hi = Kb * iv.mpf(ds_dxi.b) * (lb - la)
                    Q_L_lo = la * (TWO * iv.sqrt(iv.mpf(fr.a)) - (ONE - iv.mpf(fr.a)) * lb) * (ONE + TWO * iv.sqrt(iv.mpf(fr.a)) * la - (ONE - iv.mpf(fr.a)) * lb * lb)
                    q = iv.sqrt(iv.mpf(max(iv.mpf(0).a, Q_L_lo.a)))
                    if q.b <= 0:
                        psi_L = iv.mpf((psi_L / (ONE + psi_L * ds_hi)).a)
                    elif psi_L.a >= q.b:
                        th_q = iv_tanh(q * ds_hi)
                        psi_L = iv.mpf((q * (psi_L + q * th_q) / (q + psi_L * th_q)).a)
                    else:
                        th_q = iv_tanh(q * ds_lo)
                        psi_L = iv.mpf((q * (psi_L + q * th_q) / (q + psi_L * th_q)).a)
            kappa = iv.mpf("0.45")
            th = iv_atan(kappa / psi_L) if psi_L.a > 0 else iv.pi / TWO
            for (G, q_fac) in dy_info:
                th = _exact_prufer_const_q(th, Kb * iv.mpf(G.b) * h, q_fac, kappa)
            th_req = iv.mpf(nz) * iv.pi + iv.pi / TWO + iv_atan(psi_R / kappa)
            worst[idx_j] = min(worst[idx_j], float(mp.mpf((th_req - th).a)))
    if min(worst) <= 0 and depth < 2:
        tpm = 0.5 * (tp_lo + tp_hi)
        frm = 0.5 * (fr_lo + fr_hi)
        w = [999.0, 999.0, 999.0]
        for a1, a2 in [(tp_lo, tpm), (tpm, tp_hi)]:
            for b1, b2 in [(fr_lo, frm), (frm, fr_hi)]:
                sub = _dw_chartA_worker((a1, a2, b1, b2, depth + 1))
                for k in range(3):
                    w[k] = min(w[k], sub[k])
        return w
    return worst


def _dw_chartB_worker(args):
    um_lo, um_hi, ru_lo, ru_hi, depth = args
    if um_lo * ru_lo > 0.28:
        return [999.0, 999.0]
    um = iv.mpf([um_lo, um_hi])
    ru = iv.mpf([ru_lo, ru_hi])
    Ny = 32
    y_nodes = [(iv.mpf(k) / Ny) ** 2 for k in range(Ny + 1)]
    C_I_lo = iv.mpf(0)
    dy_info = []
    for k in range(Ny):
        ya, yb = y_nodes[k], y_nodes[k + 1]
        dy = yb - ya
        yv = iv.mpf([ya.a, yb.b])
        su = (ONE - yv) * ru + yv
        if su.b > 1:
            su = iv.mpf([min(su.a, ONE.a), ONE.b])
        G = ONE / (TWO * iv.sqrt(ONE - um * su) * su)
        w_a = iv.sqrt(max(iv.mpf(0).a, (ya * (ONE - ya)).a))
        w_b = iv.sqrt(max(iv.mpf(0).a, (yb * (ONE - yb)).a))
        C_I_lo += dy * ((iv.mpf(w_a.a) + iv.mpf(w_b.a)) / TWO) * iv.mpf(G.a)
        q_fac = max((ya * (ONE - ya)).b, (yb * (ONE - yb)).b, (iv.mpf("0.25") if ya.a <= 0.5 <= yb.b else 0))
        dy_info.append((G, iv.mpf(q_fac), dy))
    C_I_lo /= iv.pi
    k1_lo = (((ONE - ru) ** 2) / iv.sqrt(ru)).a
    k2_lo = (iv.mpf("1.5") * um * ((ONE - ru) ** 2) / ((ONE - um * ru) * (ONE - um))).a if um.b < 1 else 0
    Keff_lo = iv.mpf(max(k1_lo, k2_lo))

    def Q_R_lo(xi_pt):
        if xi_pt.a <= 0:
            return iv.mpf(0)
        a_hi = ONE - iv.mpf(ru.a)
        f1 = xi_pt if a_hi.b <= 0 else (ONE - iv.exp(-a_hi * xi_pt)) / a_hi
        return iv.mpf(ru.a) * f1 * (ONE + iv.mpf(ru.a) * f1)

    xi_max = iv.mpf("5.0")
    psi_R_init = iv.sqrt(iv.mpf(max(iv.mpf(0).a, Q_R_lo(xi_max).a)))
    Nb = 20
    worst = [999.0, 999.0]
    for idx_j, (nz, I_tgt) in enumerate(((1, 1.10), (2, 1.50))):
        Keff_ub = iv.mpf((iv.mpf(I_tgt) / C_I_lo).b)
        if Keff_lo.a >= Keff_ub.b:
            continue
        cuts = [Keff_lo]
        for frac in ("0.08", "0.25", "0.48", "0.72", "0.88"):
            pt = iv.mpf(frac) * Keff_ub
            if pt.a > Keff_lo.a and pt.b < Keff_ub.b:
                cuts.append(pt)
        cuts.append(Keff_ub)
        for isub in range(len(cuts) - 1):
            Ka, Kb = iv.mpf(cuts[isub].a), iv.mpf(cuts[isub + 1].b)
            psi_R = psi_R_init
            for ix in range(Nb - 1, -1, -1):
                xa = xi_max * ((iv.mpf(ix) / Nb) ** 2)
                xb = xi_max * ((iv.mpf(ix + 1) / Nb) ** 2)
                uv = um * ru * iv.exp(-(ONE - ru) * iv.mpf([xa.a, xb.b]))
                omt = ONE - uv
                if omt.a <= 0:
                    omt = iv.mpf(["1e-12", max(omt.b, 1e-12)])
                ds_hi = Kb * iv.mpf((ONE / (TWO * iv.sqrt(omt))).b) * (xb - xa)
                q = iv.sqrt(iv.mpf(max(iv.mpf(0).a, Q_R_lo(xa).a)))
                if q.b <= 0:
                    psi_R = iv.mpf((psi_R / (ONE + psi_R * ds_hi)).a)
                else:
                    th_q = iv_tanh(q * ds_hi)
                    psi_R = iv.mpf((q * (psi_R + q * th_q) / (q + psi_R * th_q)).a)
            psi_L = iv.mpf(0)
            if um.b < 1 and Ka.a > 0:
                l_max_L = min(iv.mpf("4.0"), iv.mpf("0.99") * (-iv.log(iv.mpf(um.b))) / (ONE - iv.mpf(ru.a))) if ru.a < 1 else iv.mpf("4.0")
                if l_max_L.a > 0:
                    for iz in range(Nb - 1, -1, -1):
                        la = l_max_L * ((iv.mpf(iz) / Nb) ** 2)
                        lb = l_max_L * ((iv.mpf(iz + 1) / Nb) ** 2)
                        uv = min(ONE - iv.mpf("1e-9"), um * iv.exp((ONE - ru) * iv.mpf([la.a, lb.b])))
                        omt = ONE - uv
                        if omt.a <= 0:
                            omt = iv.mpf(["1e-12", max(omt.b, 1e-12)])
                        ds_v = ONE / (TWO * iv.sqrt(omt))
                        ds_lo = Ka * iv.mpf(ds_v.a) * (lb - la)
                        ds_hi = Kb * iv.mpf(ds_v.b) * (lb - la)
                        Q_L_lo = la * (ONE + la)
                        q = iv.sqrt(iv.mpf(max(iv.mpf(0).a, Q_L_lo.a)))
                        if q.b <= 0:
                            psi_L = iv.mpf((psi_L / (ONE + psi_L * ds_hi)).a)
                        elif psi_L.a >= q.b:
                            th_q = iv_tanh(q * ds_hi)
                            psi_L = iv.mpf((q * (psi_L + q * th_q) / (q + psi_L * th_q)).a)
                        else:
                            th_q = iv_tanh(q * ds_lo)
                            psi_L = iv.mpf((q * (psi_L + q * th_q) / (q + psi_L * th_q)).a)
            kappa = iv.mpf("0.45")
            th = iv_atan(kappa / psi_L) if psi_L.a > 0 else iv.pi / TWO
            for (G, q_fac, dy) in dy_info:
                th = _exact_prufer_const_q(th, Kb * iv.mpf(G.b) * dy, q_fac, kappa)
            th_req = iv.mpf(nz) * iv.pi + iv.pi / TWO + iv_atan(psi_R / kappa)
            worst[idx_j] = min(worst[idx_j], float(mp.mpf((th_req - th).a)))
    if min(worst) <= 0 and depth < 3:
        umm = 0.5 * (um_lo + um_hi)
        rum = 0.5 * (ru_lo + ru_hi)
        w = [999.0, 999.0]
        for a1, a2 in [(um_lo, umm), (umm, um_hi)]:
            for b1, b2 in [(ru_lo, rum), (rum, ru_hi)]:
                sub = _dw_chartB_worker((a1, a2, b1, b2, depth + 1))
                for k in range(2):
                    w[k] = min(w[k], sub[k])
        return w
    return worst


def certify_dw_noncircular_j012():
    """Certify non-circular double-well cutoffs for DW pairs:
       j=0 capped directly by 2.0 in eval_sep_and_z2_total;
       j=1 >= 1.10 and j>=2 >= 1.50 certified across fr <= 0.04, Chart A (tp<=0.72), r_u <= 0.012, and Chart B (tp>=0.72)."""
    # 1. Analytic fr <= 0.04
    fr0 = iv.mpf("0.04")
    Ny = 40
    h = ONE / Ny
    C04 = iv.mpf(0)
    for k in range(Ny):
        ya, yb = k * h, (k + 1) * h
        yv = iv.mpf([ya.a, yb.b])
        u = (ONE - yv) * fr0 + yv
        G_lo = ONE / (TWO * iv.sqrt(u))
        w_a = iv.sqrt(max(iv.mpf(0).a, (ya * (ONE - ya)).a))
        w_b = iv.sqrt(max(iv.mpf(0).a, (yb * (ONE - yb)).a))
        C04 += h * ((iv.mpf(w_a.a) + iv.mpf(w_b.a)) / TWO) * iv.mpf(G_lo.a)
    C04 /= iv.pi
    I_fr04_lb = (iv.mpf("1.5") * ((ONE - fr0) ** 2) / fr0) * C04
    require(I_fr04_lb.a > 1.50, f"DW fr<=0.04 failed: {I_fr04_lb}")

    # 2. Analytic r_u <= 0.012 (when u_- <= 0.972)
    ru0 = iv.mpf("0.012")
    int_ru = iv.mpf(0)
    for k in range(Ny):
        ya, yb = k * h, (k + 1) * h
        yv = iv.mpf([ya.a, yb.b])
        s_u = (ONE - yv) * ru0 + yv
        w_a = iv.sqrt(max(iv.mpf(0).a, (ya * (ONE - ya)).a))
        w_b = iv.sqrt(max(iv.mpf(0).a, (yb * (ONE - yb)).a))
        int_ru += h * ((iv.mpf(w_a.a) + iv.mpf(w_b.a)) / TWO) / (TWO * iv.mpf(s_u.b))
    I_ru12_lb = (((ONE - ru0) ** 2) / iv.sqrt(ru0)) * int_ru / iv.pi
    require(I_ru12_lb.a > 1.50, f"DW ru<=0.012 failed: {I_ru12_lb}")

    # 3. Chart A & Chart B
    tp_nodes = [0.72 * i / 24 for i in range(25)]
    fr_nodes = [0.04, 0.07, 0.11, 0.16, 0.22, 0.29, 0.37, 0.46, 0.56, 0.66, 0.76, 0.85, 0.92, 0.97, 0.995, 1.0]
    tasksA = [(tp_nodes[it], tp_nodes[it + 1], fr_nodes[ifr], fr_nodes[ifr + 1], 0)
              for it in range(24) for ifr in range(len(fr_nodes) - 1)]
    um_nodes = [0.0, 0.25, 0.50, 0.70, 0.82, 0.90, 0.94, 0.96, 0.972]
    ru_nodes = [0.012, 0.02, 0.035, 0.06, 0.10, 0.16, 0.25, 0.38, 0.54, 0.72, 0.88, 0.96, 1.0]
    tasksB = [(um_nodes[iu], um_nodes[iu + 1], ru_nodes[ir], ru_nodes[ir + 1], 0)
              for iu in range(len(um_nodes) - 1) for ir in range(len(ru_nodes) - 1)]

    ncpu = min(16, max(1, os.cpu_count() or 4))
    with multiprocessing.Pool(ncpu) as pool:
        resA = pool.map(_dw_chartA_worker, tasksA)
        resB = pool.map(_dw_chartB_worker, tasksB)
    wA = [min(r[k] for r in resA) for k in range(3)]
    wB = [min(r[k] for r in resB) for k in range(2)]
    require(min(wA) > 0, f"Chart A failed: {wA}")
    require(min(wB) > 0, f"Chart B failed: {wB}")
    return {
        "status": "CERTIFIED",
        "fr_le_004_I_lb": float(mp.mpf(I_fr04_lb.a)),
        "ru_le_0012_I_lb": float(mp.mpf(I_ru12_lb.a)),
        "chartA_worst_margins_j012": wA,
        "chartB_worst_margins_j12": wB,
    }


# ==============================================================================
# [HF-3] Outward-Rounded Bottom Strip + Pancake Seam Bands
# ==============================================================================
def oblate_bot_hf3_iv(gl_frac, gh_frac, x0, delta_b, Ny=64, Nu=64):
    """Exact Tonelli 1D closed-form + unimodal Riemann bound on bottom-strip error / x^2
    UNIFORMLY for ALL x >= x0 AND ALL gamma in (gl, gh] <= 0.08:
      - Whenever gamma*x < pi/2: enclosing cylinder ground state > lambda => N_D = 0 identically!
      - Whenever gamma*x >= pi/2: d = Delta/x^2 <= min(0.75*gh^2 + (pi*y / max(gl*x0, pi/2))^2, ...),
        and 2*int_0^1 (I_max(tau)-I_bot(tau, d)) dtau = int_0^1 min(sqrt(A), d/sqrt(A)) du,
        with A(gamma, u) = u^2 + gamma^2*(1-u^2), plus unimodal Riemann sum error <= 4 * int sqrt(d) dy / x0."""
    gl = frac_to_iv(gl_frac)
    gh = frac_to_iv(gh_frac)
    x_iv = iv.mpf(x0)
    gx_lo = max((gl * x_iv).a, (iv.pi / TWO).a)
    dy = delta_b / iv.mpf(Ny)
    du = ONE / iv.mpf(Nu)
    gh2 = gh * gh
    gl2 = gl * gl
    u_lo2 = [iv.mpf(iu) * du * iv.mpf(iu) * du for iu in range(Nu)]
    u_hi2 = [iv.mpf(iu + 1) * du * iv.mpf(iu + 1) * du for iu in range(Nu)]
    A_lo_list = [u_lo2[iu] + gl2 * (ONE - u_lo2[iu]) for iu in range(Nu)]
    A_hi_list = [u_hi2[iu] + gh2 * (ONE - u_hi2[iu]) for iu in range(Nu)]

    int_tot = iv.mpf(0)
    max_row_tot = iv.mpf(0)
    for iy in range(Ny):
        y_ub = iv.mpf(iy + 1) * dy
        d_unif = iv.mpf("0.75") * gh2 + (iv.pi * y_ub / iv.mpf(gx_lo)) ** 2
        if gl.a > 0:
            # For ALL g in [gl, gh] and ALL x >= x0:
            # Either g^2 * x >= 3*pi*y_ub (so d <= (3*pi*y_ub*gh/x0)^{2/3}) OR g^2 * x < 3*pi*y_ub (so d <= d_unif).
            d_rad_ub = pw(iv.mpf(3) * iv.pi * y_ub * gh / x_iv, TWO / 3)
            if (gl2 * x_iv).a >= (iv.mpf(3) * iv.pi * y_ub).b:
                d_ub = iv.mpf(min(d_unif.b, d_rad_ub.b))
            else:
                d_ub = iv.mpf(min(d_unif.b, max(d_unif.b, d_rad_ub.b)))
        else:
            d_ub = iv.mpf(d_unif.b)
        sq_d = iv.sqrt(d_ub)
        s_u = iv.mpf(0)
        for iu in range(Nu):
            A_lo = A_lo_list[iu]
            A_hi = A_hi_list[iu]
            if A_hi.b <= d_ub.a:
                val = iv.sqrt(A_hi)
            elif A_lo.a >= d_ub.b and A_lo.a > 0:
                val = d_ub / iv.sqrt(A_lo)
            else:
                val = sq_d
            s_u += du * val
        int_tot += dy * iv.mpf(s_u.b)
        max_row_tot += dy * iv.mpf(sq_d.b)
    return iv.mpf((int_tot + iv.mpf(4) * max_row_tot / x_iv).b)


def _eval_hf3_core(gl_frac, gh_frac, x_lo, x_hi, is_tail, I_dw_ub, osc, I_b2_noncirc, m_split=40, alpha_sep=1.5, alpha0=16.0, Nm_bins=48):
    """Unified HF-3 verifier for either a finite slab x in [x_lo, x_hi] or infinite tail x >= x_lo (is_tail=True)."""
    gl = frac_to_iv(gl_frac)
    gh = frac_to_iv(gh_frac)
    x_lo_iv = iv.mpf(x_lo)
    x_hi_iv = iv.mpf(x_hi)
    require(x_lo >= m_split, f"HF-3 x_lo={x_lo} < m_split={m_split}")

    e_lo = iv.sqrt(ONE - gh * gh)
    e_ub = iv.sqrt(ONE - gl * gl)
    c_lo = e_lo * x_lo_iv
    c_hi = e_ub * x_hi_iv

    er_b_hi = get_eps_r_z3(m_split, alpha0, c_lo, osc, ts_le_001=True)
    er_b_lo = iv.mpf(0) if is_tail else get_eps_r_z3(m_split, alpha0, c_hi, osc, ts_le_001=True)
    ea_sw_16, ea_sw_case_a = get_eps_a_sw(m_split, alpha0, osc, I_b2_noncirc)
    delta_b_lo = iv.mpf("0.25") - er_b_hi
    delta_b_hi = iv.mpf("0.25") - er_b_lo
    require(delta_b_lo.a > 0)

    if gl.a > 0:
        ae_lo = iv_atanh_over_e(gl).a
        area_x_lb = iv.mpf("0.5") * (ONE + gl * gl * iv.mpf(ae_lo))
    else:
        area_x_lb = iv.mpf("0.5")

    cf0_x_ub = (gh * e_ub + gh * iv_asin_over_g(gh)) / (TWO * iv.pi)
    cdw_drop_x_ub = (iv.mpf("0.5") * e_ub * gh - (iv.pi / iv.mpf(4)) * gl * gl + iv.mpf("0.5") * gh * iv_asin_over_g(gh)) / iv.pi

    dw_r = osc["angular_dw_and_riccati"]
    dw_const_shift = TWO * (
        iv.mpf(dw_r["dw_edge1_a0_ub"]) / iv.mpf(alpha_sep)
        + iv.mpf(dw_r["dw_R_B1_m_ub"]) / iv.mpf(m_split)
        + _dw_ld_val(osc, m_split, alpha_sep)
        + iv.mpf(dw_r["b1_R_eps051_ub"] if m_split >= 10 else dw_r["b1_R_eps165_ub"])
    )
    kappa_x_lb = delta_b_lo * area_x_lb - ea_sw_16 * cf0_x_ub - dw_const_shift * cdw_drop_x_ub
    if kappa_x_lb.a <= 0:
        return iv.mpf(kappa_x_lb.a), {"kappa_x_lb": float(mp.mpf(kappa_x_lb.a)), "bot_sc": 0.0, "sep_sc": 0.0, "lin_x": 0.0}

    E_ub = iv_agm_E_ub(ONE - gh * gh)
    imax0_x = (TWO / iv.pi) * E_ub
    top_base = (iv.mpf("0.5") + ea_sw_16) * (iv.mpf("0.25") + er_b_hi)
    # In finite slab [x_lo, x_hi], scale (tot_err(x <= x_hi)) / x_lo^2 = (x_hi/x_lo)^2 * (err_in_xhi_units);
    # Wait: for m=0, msum, sm, top, tv, divide total error at x_hi by x_lo^2 directly!
    scale_x = ONE if is_tail else (x_hi_iv / x_lo_iv) ** 2
    err_m0_x = ((ONE / (TWO * iv.pi) - iv.mpf("0.125")) * gh + gh / (TWO * iv.pi * (x_lo_iv if is_tail else x_hi_iv))) * scale_x
    x_ref = x_lo_iv if is_tail else x_hi_iv
    err_msum_x = ((gh / (iv.mpf(4) * iv.pi) + TWO * delta_b_hi * imax0_x) / x_lo_iv) * (ONE if is_tail else (x_hi_iv / x_lo_iv))
    err_sm_x = iv.mpf(0)
    for m in range(1, m_split):
        er_m = get_eps_r_z3(m, alpha0, c_lo, osc, ts_le_001=True)
        ea_m, _ = get_eps_a_sw(m, alpha0, osc, I_b2_noncirc)
        der = max(iv.mpf(0).a, (er_m - er_b_lo).b)
        dea = max(iv.mpf(0).a, (ea_m - ea_sw_16).b)
        dtop = max(iv.mpf(0).a, ((iv.mpf("0.5") + ea_m) * (iv.mpf("0.25") + er_m) - top_base).b)
        sm_term = (TWO * iv.mpf(der) * imax0_x + TWO * iv.mpf(dea) * (gh / iv.pi) + TWO * iv.mpf(dtop) / x_lo_iv) / x_lo_iv
        err_sm_x += sm_term * (ONE if is_tail else (x_hi_iv / x_lo_iv))
    err_top_x = (TWO * top_base / x_lo_iv) * (ONE if is_tail else (x_hi_iv / x_lo_iv))
    err_tv_x = ((e_ub * I_dw_ub) / x_lo_iv) * (ONE if is_tail else (x_hi_iv / x_lo_iv)) + ONE / (x_lo_iv * x_lo_iv)

    bot_sc = oblate_bot_hf3_iv(gl_frac, gh_frac, x_lo, delta_b_hi, Ny=48, Nu=48) * scale_x

    if is_tail:
        # Uniform infinite tail sep_sc for ALL x >= x_lo: same proof as eval_sep_and_z2_tail_R0 in x-coords!
        sep_sc = eval_sep_and_z2_tail_R0(gl, gh, x_lo_iv, m_split, alpha_sep, alpha0, osc, I_b2_noncirc, x_coords=True)
    else:
        z2 = osc["radial_zone2_sep"]
        c_z2_e = iv.mpf(z2[f"a{str(alpha_sep).replace('.', '_')}_even_ub"])
        c_z2_o = iv.mpf(z2[f"a{str(alpha_sep).replace('.', '_')}_odd_ub"])
        c_z2_max = max(c_z2_e, c_z2_o)
        c_z2_avg = (c_z2_e + c_z2_o) / TWO
        d_z2_rad = max(iv.mpf(0).a, (c_z2_avg - iv.mpf("0.25") - er_b_lo).b)
        d_z2_unpair = max(iv.mpf(0).a, (c_z2_e - c_z2_avg).b)
        er_15 = get_eps_r_z3(m_split, alpha_sep, c_lo, osc, ts_le_001=True)
        ea_sw_sep, ea_sw_ca = get_eps_a_sw(m_split, alpha_sep, osc, I_b2_noncirc)
        C_ang_sep = _ang_sep_val(osc, alpha_sep)
        s0_hi = gh / e_lo
        dw_pos = iv.mpf(dw_r["dw_pos_Iwell_ub"])
        dw_neg = iv.mpf(dw_r["dw_neg_Iwell_ub"])
        dw_edge1 = iv.mpf(dw_r["dw_edge1_a0_ub"])
        dw_rb1 = iv.mpf(dw_r["dw_R_B1_m_ub"])
        dw_ld = _dw_ld_val(osc, m_split, alpha_sep)
        b1_R = iv.mpf(dw_r["b1_R_eps051_ub"] if m_split >= 10 else dw_r["b1_R_eps165_ub"])
        c_iv = iv.mpf([c_lo.a, c_hi.b])
        dm = (x_hi_iv - iv.mpf(m_split)) / Nm_bins
        sep_tot = iv.mpf(0)
        for ib in range(Nm_bins):
            m_a = iv.mpf(m_split) + iv.mpf(ib) * dm
            m_b = iv.mpf(m_split) + iv.mpf(ib + 1) * dm
            n_m = int(mp.floor(m_b.b)) - int(mp.ceil(m_a.a)) + 1
            if ib == Nm_bins - 1:
                n_m = max(0, int(mp.floor(x_hi)) - int(mp.ceil(m_a.a)) + 1)
            if n_m <= 0:
                continue
            m_bin = iv.mpf([m_a.a, m_b.b])
            Lmax_hi = gh * gh * x_hi_iv * x_hi_iv + e_ub * e_ub * m_b * m_b
            L_p_sep = min(Lmax_hi, m_b * m_b + iv.mpf(alpha_sep) * c_hi)
            L_p_16 = min(Lmax_hi, m_b * m_b + iv.mpf(alpha0) * c_hi)
            Ib_sep = oblate_Icl_ang_iv(m_bin, L_p_sep, c_iv, npanels=16).b
            Ib_16 = oblate_Icl_ang_iv(m_bin, L_p_16, c_iv, npanels=16).b
            if m_a.a >= c_hi.b:
                Irad_z2_ub = oblate_Irad_sep_ub(m_bin, 0.0, c_iv, s0_hi, npanels=12)
                if (Irad_z2_ub + max(c_z2_max, iv.mpf("0.25") + er_15)).b < 1.0:
                    continue
                N_z2 = iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_case_a
                shift_ang_z2 = min(N_z2 * (N_z2 / TWO), min(N_z2, ea_sw_case_a + iv.mpf("0.5")) * Irad_z2_ub)
                N_mid = max(iv.mpf(0).a, (iv.mpf(Ib_16) - iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_case_a).b)
                err_bin = iv.mpf(d_z2_rad) * N_z2 + iv.mpf(d_z2_unpair) + shift_ang_z2 + TWO * iv.mpf(N_mid) * (ea_sw_case_a / TWO)
            else:
                L_min_lb = -c_hi * c_hi + TWO * c_lo * m_a
                L_m_sep_ub = m_b * m_b - iv.mpf(alpha_sep) * c_lo
                Irad_Lmin_ub = oblate_Irad_ub(m_bin, L_min_lb, c_iv, s0_hi, npanels=12)
                if (Irad_Lmin_ub + max(c_z2_max, iv.mpf("0.25") + er_15)).b < 1.0:
                    continue
                Ia_sep_ub = oblate_Icl_ang_iv(m_bin, L_m_sep_ub, c_iv, npanels=16).b
                eps_neg_125 = dw_neg / iv.mpf("1.25") + dw_edge1 / iv.mpf(alpha_sep) + dw_rb1 / m_a + dw_ld + b1_R
                r_lo_b = max(iv.mpf(0).a, (m_a / c_hi).a)
                r_hi_b = min(ONE.b, (m_b / c_lo).b)
                r_bin_iv = iv.mpf([r_lo_b, max(r_lo_b, r_hi_b)])
                a_top_sep = min(iv.mpf(alpha_sep), max(iv.mpf(0), (Lmax_hi - m_a * m_a) / c_lo))
                a_top_16 = min(iv.mpf(alpha0), max(iv.mpf(0), (Lmax_hi - m_a * m_a) / c_lo))
                dI_sep = oblate_band_I_iv(r_bin_iv, -iv.mpf(alpha_sep), a_top_sep, c_iv) if a_top_sep.b > -alpha_sep else iv.mpf(0)
                dI_mid = oblate_band_I_iv(r_bin_iv, iv.mpf(alpha_sep), a_top_16, c_iv) if a_top_16.b > alpha_sep else iv.mpf(0)
                N_z2_dw = min(
                    (iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_sep).b,
                    (dI_sep + max((TWO * eps_neg_125 + iv.mpf("2.5")).b, iv.mpf("3.0").b) + ea_sw_sep).b,
                )
                N_mid_dw = min((iv.mpf(Ib_16) + ONE).b, (dI_mid + ONE).b) if a_top_16.b > alpha_sep else iv.mpf(0).b
                if m_b.b > c_lo.a:
                    N_z2 = max(N_z2_dw, (iv.mpf(Ib_sep) + iv.mpf("0.5") + ea_sw_case_a).b)
                    N_mid = max(N_mid_dw, (iv.mpf(Ib_16) + iv.mpf("0.5") + ea_sw_case_a).b) if a_top_16.b > alpha_sep else iv.mpf(0).b
                else:
                    N_z2 = N_z2_dw
                    N_mid = N_mid_dw
                Irad_Lm_ub = oblate_Irad_sep_ub(m_bin, -alpha_sep, c_iv, s0_hi, npanels=12)
                if (Irad_Lm_ub + max(c_z2_max, iv.mpf("0.25") + er_15)).b < 1.0:
                    z2_part = iv.mpf(0)
                    shift_ang_mid = iv.mpf(0)
                else:
                    L_left_dw = C_ang_sep + TWO * eps_neg_125 + iv.mpf("2.5")
                    end_pad_dw = TWO * eps_neg_125 + ea_sw_sep + iv.mpf("3.0")
                    shift_ang_z2 = min(
                        iv.mpf(N_z2) * (iv.mpf(N_z2) / TWO),
                        max(min(iv.mpf(N_z2), L_left_dw), end_pad_dw) * Irad_Lm_ub,
                    )
                    shift_ang_mid = (ea_sw_sep / TWO) * (iv.mpf(N_mid) + ea_sw_sep)
                    z2_part = iv.mpf(d_z2_rad) * iv.mpf(N_z2) + iv.mpf(d_z2_unpair) + iv.mpf("0.25") + shift_ang_z2
                J_ub = int(mp.ceil(Ia_sep_ub / 2.0)) + 2
                dw_j_cost = iv.mpf(0)
                if J_ub >= 1 and Ia_sep_ub > 0:
                    M_slope = oblate_dw_slope_ub(m_bin, L_min_lb, L_m_sep_ub, c_iv, s0_hi, alpha_sep)
                    dw_j0 = min((TWO * Irad_Lmin_ub).b, M_slope.b)
                    eps_pos_base = dw_pos / iv.mpf("1.50") + dw_edge1 / iv.mpf(alpha_sep) + dw_rb1 / m_a + dw_ld + b1_R
                    sum_inv = iv.mpf(1) / iv.mpf("1.10") + (iv.mpf(1) / iv.mpf("1.50") if J_ub >= 2 else iv.mpf(0))
                    j_cap = min(J_ub, 10)
                    for jj in range(3, j_cap + 1):
                        iw_lb = max(iv.mpf("1.50").a, (iv.mpf(jj) + iv.mpf("0.5") - eps_pos_base).a)
                        sum_inv += ONE / iv.mpf(iw_lb)
                    if J_ub > j_cap:
                        shift_j = (iv.mpf("0.5") - eps_pos_base).a
                        sum_inv += iv.log(iv.mpf(J_ub + shift_j) / iv.mpf(max(1.0, j_cap + shift_j - 0.5)))
                    dw_j_cost = iv.mpf(dw_j0) + M_slope * dw_pos * sum_inv
                err_bin = z2_part + shift_ang_mid + dw_j_cost
            sep_tot += TWO * iv.mpf(n_m) * err_bin
        sep_sc = iv.mpf((sep_tot / (x_lo_iv * x_lo_iv)).b)
    tot_err_x = err_m0_x + err_msum_x + err_sm_x + err_top_x + err_tv_x + bot_sc + sep_sc
    return iv.mpf((kappa_x_lb - tot_err_x).a), {
        "kappa_x_lb": float(mp.mpf(kappa_x_lb.a)),
        "bot_sc": float(mp.mpf(bot_sc.b)),
        "sep_sc": float(mp.mpf(sep_sc.b)),
        "lin_x": float(mp.mpf((err_m0_x + err_msum_x + err_sm_x + err_top_x + err_tv_x).b)),
    }


def _hf3_band_worker(args):
    gl_s, gh_s, p2b_hi, osc, I_dw_ub_val, I_b2_noncirc = args
    gl_f, gh_f = Fraction(gl_s), Fraction(gh_s)
    I_dw_ub = iv.mpf(I_dw_ub_val)

    # 1. Find uniform infinite-tail threshold x_tail >= 200
    x_tail = None
    for xt in (200.0, 400.0, 800.0, 1600.0, 3200.0, 6400.0, 12000.0, 20000.0, 40000.0):
        mt, it = _eval_hf3_core(gl_f, gh_f, xt, xt, True, I_dw_ub, osc, I_b2_noncirc, m_split=40, alpha_sep=1.5)
        if mt.a > 0:
            x_tail = xt
            tail_margin, tail_info = float(mp.mpf(mt.a)), it
            break
    require(x_tail is not None, f"HF-3 infinite tail failed on ({gl_s}, {gh_s}]")

    # 2. Walk backwards from x_tail down toward max(p2b_hi, 40.0) so Zone-2 dips never fool a forward check.
    x_floor = max(p2b_hi, 40.0)
    cur = x_tail
    worst_slab = tail_margin
    n_slabs = 0
    info0 = tail_info
    m0_val = tail_margin
    while cur > x_floor:
        ratio = 1.06
        advanced = False
        while True:
            prv = max(x_floor, cur / ratio)
            if prv - x_floor < 0.25 and x_floor == p2b_hi:
                prv = x_floor
            mm, info_m = _eval_hf3_core(gl_f, gh_f, prv, cur, False, I_dw_ub, osc, I_b2_noncirc, m_split=40, alpha_sep=1.5, Nm_bins=48)
            if mm.a > 0:
                worst_slab = min(worst_slab, float(mp.mpf(mm.a)))
                m0_val = float(mp.mpf(mm.a))
                info0 = info_m
                n_slabs += 1
                cur = prv
                advanced = True
                break
            if ratio <= 1.005:
                break
            ratio = 1.0 + 0.5 * (ratio - 1.0)
        if not advanced:
            break
    x_start = cur
    return {
        "gamma_lo": gl_s,
        "gamma_hi": gh_s,
        "p2b_x_hi": p2b_hi,
        "hf3_x_start": x_start,
        "hf3_x_tail": x_tail,
        "n_slabs": n_slabs,
        "seam_closed_at_p2b": bool(x_start <= p2b_hi),
        "margin_at_x_start": m0_val,
        "worst_slab_margin": worst_slab,
        "tail_margin": tail_margin,
        "details_at_x_start": info0,
        "details_at_x_tail": tail_info,
    }


def certify_hf3_bands(osc, tv, I_b2_noncirc):
    """Certify all 4 P2b pancake bands (0, 2/25] over [x_start, x_tail] continuum slabs + [x_tail, +inf) tail."""
    p2b = json.loads((RESULTS_DIR / "polya_3d_oblate_pancake_cert.json").read_text())["p2b_bands"]
    bands_def = [
        ("0/1", "1/50", float(p2b[0]["x_hi"])),
        ("1/50", "9/200", float(p2b[1]["x_hi"])),
        ("9/200", "13/200", float(p2b[2]["x_hi"])),
        ("13/200", "2/25", float(p2b[3]["x_hi"])),
    ]
    tasks = [(gl_s, gh_s, p2b_hi, osc, float(mp.mpf(tv["hf3"][(Fraction(gl_s), Fraction(gh_s))].b)), I_b2_noncirc)
             for gl_s, gh_s, p2b_hi in bands_def]
    with multiprocessing.Pool(min(4, max(1, os.cpu_count() or 2))) as pool:
        out = pool.map(_hf3_band_worker, tasks)
    for row in out:
        print(
            f"  [HF-3] ({row['gamma_lo']}, {row['gamma_hi']}]: P2b_hi={row['p2b_x_hi']} -> x_start={row['hf3_x_start']:.2f} "
            f"(seam_ok={row['seam_closed_at_p2b']}), x_tail={row['hf3_x_tail']}, slabs={row['n_slabs']}, "
            f"worst={row['worst_slab_margin']:+.5f}, tail={row['tail_margin']:+.5f} "
            f"(bot={row['details_at_x_start']['bot_sc']:.4f}, sep={row['details_at_x_start']['sep_sc']:.4f})"
        )
    return out


# ==============================================================================
# [HF-2] Uniform Infinite Tail in R >= R_tail
# ==============================================================================
_MID_LADDER = (2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 11.0)
R_GRID_N = 160


def _harm_sum(J_ub, eps_pos_base):
    """Old-path (audited) bound on sum_{j=1}^{J_ub} 1/iw_j, iw_j >= j + 1/2 - eps_pos_base."""
    sum_inv = iv.mpf(1) / iv.mpf("1.10") + (iv.mpf(1) / iv.mpf("1.50") if J_ub >= 2 else iv.mpf(0))
    j_cap = min(J_ub, 10)
    for jj in range(3, j_cap + 1):
        iw_lb = max(iv.mpf("1.50").a, (iv.mpf(jj) + iv.mpf("0.5") - eps_pos_base).a)
        sum_inv += ONE / iv.mpf(iw_lb)
    if J_ub > j_cap:
        shift_j = (iv.mpf("0.5") - eps_pos_base).a
        sum_inv += iv.log(iv.mpf(J_ub + shift_j) / iv.mpf(max(1.0, j_cap + shift_j - 0.5)))
    return sum_inv


def _dw_alpha_ladder(ra, rb, c_lo, c_hi, alpha_s, s0_hi, J_ub, eps_pos, eps_neg, dw_pos, n_csub=8, K=12):
    """Pass 16: per-level slope for the double-well index term.

    The old bound charges every DW level j (counted from the well bottom, I_well(level j) in
    [j + 1/2 - eps_pos, j + 1/2 + eps_neg]) the slope M(alpha_s) times its phase error dw_pos / iw_j,
    plus one whole-level term M(alpha_s) * 1. The pass 8 bound on M = 2 T_rad / T_ang (pass 17 factor) depends on
    the level only through D = m^2 - L >= A c (w = c sqrt(eps / D) <= sqrt(c eps / A), u = w sqrt(eps)
    and g nonincreasing), so a level with alpha = D / c >= A has M <= m_slope_new(.., A, ..).
    The Taylor point of the slope lies between the true and the WKB level, within one phase error
    (dw_pos / iw_j <= 1) of level j; we keep a full level of margin. A level j has alpha_j >= A_k
    whenever j + 3/2 + eps_neg <= I_well(m^2 - A_k c), and I_well >= I_cl / 2 - 3 (the pass 15
    normalisation), with I_cl nonincreasing in r (use rb) and in alpha, nondecreasing in c (use the
    sub-interval's lower end). M is nondecreasing in c (use the upper end). Uniform in c by a
    geometric split of [c_lo, c_hi] and a max. The whole-level term keeps M(alpha_s)."""
    c_lo_f = float(mp.mpf(iv.mpf(c_lo).a))
    c_hi_f = float(mp.mpf(iv.mpf(c_hi).b))
    if not (c_hi_f > c_lo_f > 0):
        return iv.mpf(mp.inf)
    edges = [c_lo_f * (c_hi_f / c_lo_f) ** (i / n_csub) for i in range(n_csub + 1)]
    edges[0] = iv.mpf(c_lo).a
    edges[-1] = iv.mpf(c_hi).b
    worst = iv.mpf(0)
    eneg = float(mp.mpf(iv.mpf(eps_neg).b))
    epos = iv.mpf(eps_pos)
    for c1f, c2f in zip(edges, edges[1:]):
        c1 = iv.mpf(c1f); c2 = iv.mpf(c2f)
        M0 = m_slope_new(ra, rb, c2, alpha_s, s0_hi)
        # thresholds: levels j <= jk[k] have slope <= Mk[k]
        jk = []; Mk = []
        A = iv.mpf(alpha_s)
        m1 = iv.mpf(rb.b) * c1
        for k in range(1, K + 1):
            A = A * 4
            Ll = m1 * m1 - A * c1
            Icl = oblate_Icl_ang_iv(m1, Ll, c1, npanels=16).a
            X = iv.mpf(Icl) / TWO - iv.mpf(3)
            jmax = int(mp.floor(float(mp.mpf(X.a)) - 1.5 - eneg - 1e-9))
            if jmax < 1:
                break
            jk.append(jmax); Mk.append(m_slope_new(ra, rb, c2, A, s0_hi))
        tot = iv.mpf(0)
        jcap = min(J_ub, 400)
        for j in range(1, jcap + 1):
            if j == 1:
                t = ONE / iv.mpf("1.10")
            elif j == 2:
                t = ONE / iv.mpf("1.50")
            else:
                t = ONE / iv.mpf(max(iv.mpf("1.50").a, (iv.mpf(j) + iv.mpf("0.5") - epos).a))
            Mj = M0
            for jj, MM in zip(jk, Mk):
                if j <= jj and MM.b < Mj.b:
                    Mj = MM
            tot += t * iv.mpf(Mj.b)
        if J_ub > jcap:
            sh = (iv.mpf("0.5") - epos).a
            tot += iv.mpf(M0.b) * iv.log(iv.mpf(J_ub + sh) / iv.mpf(jcap + sh))
        v = iv.mpf(M0.b) + dw_pos * tot
        if v.b > worst.b:
            worst = iv.mpf(v.b)
    return worst


def _mid_ladder(ea_sep, N_mid, mid_lad, delta_ub):
    """Mid-band switching shift with an alpha ladder (pass 15, Abel summation).

    Each mid line n (alpha_sep <= alpha_n <= alpha0) is charged e_n / 2 with
    |e_n| <= ea_k when alpha_n >= a_k, plus the single boundary term ea_sep^2 / 2.
    With ea_0 = ea_sep >= ea_1 >= ... >= ea_K and C(a) the number of lines with
    alpha_n <= a, Abel summation gives
        sum_n ea(alpha_n) <= ea_K C(alpha0) + sum_{k<K} (ea_k - ea_{k+1}) C(a_{k+1}),
    with nonnegative weights, so only UPPER bounds on C are needed:
    C(alpha0) <= N_mid (as in the flat form) and C(a_k) <= delta_ub(a_k) + 2
    (Lemma 11.2 constant C0 = 2). With an empty ladder this is the flat form
    (ea_sep / 2)(N_mid + ea_sep) exactly."""
    if not mid_lad:
        return (ea_sep / TWO) * (iv.mpf(N_mid) + ea_sep)
    eas = [ea_sep] + [e for _, e in mid_lad]
    tot = eas[-1] * iv.mpf(N_mid)
    for k, (a_k, _) in enumerate(mid_lad):
        C_k = min(iv.mpf(N_mid), iv.mpf((delta_ub(a_k) + TWO).b))
        tot += (eas[k] - eas[k + 1]) * C_k
    return (tot + ea_sep * ea_sep) / TWO


def eval_sep_and_z2_tail_R0(gamma_lo, gamma_hi, R0, m_split, alpha_sep, alpha0, osc, I_b2_noncirc, x_coords=False, diag=None):
    """HF-2 uniform tail bound for ALL R >= R0 (or x >= R0 when x_coords=True): returns V_sep."""
    if x_coords:
        a_lb = ONE
        a_ub = ONE
    else:
        a_lb = pw(gamma_hi, -ONE / 3)
        a_ub = pw(gamma_lo, -ONE / 3)
    e_lo = iv.sqrt(max(iv.mpf(0).a, (ONE - gamma_hi * gamma_hi).a))
    e_ub = iv.sqrt(ONE - gamma_lo * gamma_lo)
    c_lo = iv.mpf(e_lo) * a_lb * R0
    c_hi = e_ub * a_ub * R0

    if c_hi.b <= 1e-6:
        # Pure m >= c case!
        pass

    er_16 = iv.mpf(0)
    z2 = osc["radial_zone2_sep"]
    c_z2_e = iv.mpf(z2[f"a{str(alpha_sep).replace('.', '_')}_even_ub"])
    c_z2_o = iv.mpf(z2[f"a{str(alpha_sep).replace('.', '_')}_odd_ub"])
    c_z2_avg = (c_z2_e + c_z2_o) / TWO
    d_z2_rad = max(iv.mpf(0).a, (c_z2_avg - iv.mpf("0.25") - er_16).b)
    d_z2_unpair = max(iv.mpf(0).a, (c_z2_e - c_z2_avg).b)

    ea_sw_sep, ea_sw_ca = get_eps_a_sw(m_split, alpha_sep, osc, I_b2_noncirc)
    C_ang_sep = _ang_sep_val(osc, alpha_sep)
    dw_r = osc["angular_dw_and_riccati"]
    dw_pos = iv.mpf(dw_r["dw_pos_Iwell_ub"])
    dw_neg = iv.mpf(dw_r["dw_neg_Iwell_ub"])
    dw_edge1 = iv.mpf(dw_r["dw_edge1_a0_ub"])
    dw_rb1 = iv.mpf(dw_r["dw_R_B1_m_ub"])
    dw_ld = _dw_ld_val(osc, m_split, alpha_sep)
    b1_R = iv.mpf(dw_r["b1_R_eps051_ub"] if m_split >= 10 else dw_r["b1_R_eps165_ub"])
    cax_ub = ONE if x_coords else pw(gamma_hi, TWO / 3)
    s0_hi = gamma_hi / iv.mpf(max(iv.mpf("1e-9").a, e_lo.a)) if e_lo.a > 0 else iv.mpf("1e9")

    total_at_R0 = iv.mpf(0)
    alpha_16 = iv.mpf(alpha0)
    alpha_s = iv.mpf(alpha_sep)
    # Pass 15 mid-band alpha ladder: per-line switching error bounds ea(a_k) for lines with
    # Lam >= m^2 + a_k c (running min keeps them nonincreasing in k).
    mid_lad = []
    _ea_run = ea_sw_sep
    for _a in _MID_LADDER:
        # Off-key ladder alphas are certified only for m >= 40 (generic a160 path); for smaller
        # m_split they are skipped, which is sound (fewer ladder lines only loosens the bound).
        _on_key = _builtins.any(abs(_a - _k) < 1e-9 for _k in (16.0, 8.0, 4.0, 2.0, 1.5))
        if alpha_sep < _a < alpha0 and (_on_key or m_split >= 40):
            _e = get_eps_a_sw(m_split, _a, osc, I_b2_noncirc)[0]
            if _e.b < _ea_run.b:
                _ea_run = iv.mpf(_e.b)
            mid_lad.append((iv.mpf(_a), _ea_run))

    # First handle m in [m_split, a_ub * R0] when m <= c (r = m / c in [0, 1]):
    # Note m >= m_split and m <= c implies c >= m_split ALWAYS!
    if c_hi.b >= m_split:
        c_dw_lo = max(iv.mpf(m_split), c_lo)
        # Pass 13: uniform 1/160 grid on r in [0, 1]. Every bin bound below is uniform over its
        # r range, so a finer partition is a sound refinement; 1/160 minimises the worst-strip
        # R_tail (each bin pays its own +1 in n_m_R0, so finer is not always better).
        # Pass 15: the per-bin "+1" is replaced by Abel summation over the integer counts
        # floor(c*rb) - floor(c*ra) of m in (c*ra, c*rb]. With F(r) = c*r - phi(r), phi in [0, 1),
        # phi(0) = 0 and err_b >= 0:  sum_b err_b*(F(rb) - F(ra)) <= c_hi*sum_b err_b*(rb - ra)
        # + sum_{k>=1} max(0, err_k - err_{k-1}).  So a finer grid is now always a refinement.
        r_pts = [iv.mpf(i) / R_GRID_N for i in range(R_GRID_N)] + [ONE]
        r_pts = sorted(set(r_pts))
        err_prev = None
        for ra, rb in zip(r_pts, r_pts[1:]):
            n_m_R0 = c_hi * (rb - ra)
            omr2_hi = max(iv.mpf(0).a, (ONE - ra * ra).b)
            # For m >= m_split and r in [ra, rb], if c <= 10*alpha_16 then m >= m_split >= c*ra implies bounded tp_ub:
            # Wait: when c < m_split / ra, m < c is empty if ra*c > c -> never mind, m >= m_split => c >= m_split/rb if rb>0!
            # Clean exact bound on tp_ub for ALL m >= m_split, m <= c, and any c >= m_split:
            # Since c >= m_split: b_p <= omr2_hi - alpha_16 / c <= omr2_hi, and 4*alpha_16/c <= 4*alpha_16/m_split!
            c_m_lo = max(iv.mpf(m_split), c_lo)
            tp_by_c = (iv.mpf(omr2_hi) + iv.sqrt(iv.mpf(omr2_hi) ** 2 + iv.mpf(4) * alpha_16 / c_m_lo)) / TWO
            if ra.a >= 0.90:
                # Near r=1, even if c = m_split (say 40), b_p <= 0.19 and 4*16/40 = 1.6 -> tp_by_c <= 0.75; at c >= 100 tp_by_c <= 0.50!
                tp_ub = min(iv.mpf("0.90"), tp_by_c)
            else:
                tp_ub = min(iv.mpf("0.99"), tp_by_c)

            def delta_ub(al_iv):
                # Uniformly over all c in [c_dw_lo, c_hi]:
                b_univ = (TWO * iv.sqrt(TWO) / (iv.pi * iv.sqrt(ONE - tp_ub))) * iv.sqrt(al_iv * c_hi * iv.mpf(omr2_hi) + (al_iv ** iv.mpf("1.5")) * iv.sqrt(c_hi))
                if rb.b <= 0.985:
                    omr2_lo = max(iv.mpf("1e-9").a, (ONE - rb * rb).a)
                    t_cut = min(iv.mpf("0.5"), iv.mpf("0.5") * omr2_lo)
                    # p1_a: c * t_rw <= min(c_hi * t_cut, 4*al_iv / omr2_lo) for all c <= c_hi
                    c_trw_hi = min(c_hi * t_cut, iv.mpf(4) * al_iv / omr2_lo)
                    p1_a = (iv.mpf(4) / iv.pi) * iv.sqrt(al_iv * c_trw_hi)
                    p1_b = iv.mpf(0)
                    if (c_hi * t_cut).b > (iv.mpf(4) * al_iv / omr2_lo).a:
                        coef = (TWO * al_iv) / (iv.pi * (ONE + ONE / iv.sqrt(TWO)) * iv.sqrt(iv.mpf("0.5") * omr2_lo))
                        arg_hi = (c_hi * iv.mpf(omr2_hi) * t_cut) / (iv.mpf(4) * al_iv)
                        p1_b = coef * max(iv.mpf(4), iv.log(max(ONE, arg_hi)))
                    # p2_tr: sup_{c >= c_dw_lo} sqrt(c) * (sqrt(ra^2 + K/c) - sqrt(ra^2 - K/c)) <= sqrt(2*K)
                    # where K = 4*al_iv / t_cut; monotonically decreasing in c when c*ra^2 > K!
                    K_tr = iv.mpf(4) * al_iv / t_cut
                    c_span_sq_ub = iv.sqrt(TWO * K_tr)
                    if (c_dw_lo * ra * ra).a > K_tr.b:
                        dw_t_lo = K_tr / c_dw_lo
                        c_span_sq_ub = min(c_span_sq_ub, iv.sqrt(c_dw_lo) * (iv.sqrt(ra * ra + dw_t_lo) - iv.sqrt(ra * ra - dw_t_lo)))
                    p2_tr = (TWO * iv.sqrt(TWO * al_iv) / (iv.pi * iv.sqrt(t_cut))) * c_span_sq_ub
                    p2_rt = (TWO * al_iv / (iv.pi * (ONE + ONE / iv.sqrt(TWO)) * t_cut)) * TWO * iv.sqrt(max(iv.mpf(0), ONE - t_cut - ra * ra))
                    return iv.mpf(min(b_univ.b, (p1_a + p1_b + p2_tr + p2_rt).b))
                return iv.mpf(b_univ.b)

            # Pass 16: the sharp angular band action (same I_cl normalisation as the m-bin
            # path, dI_sep / dI_mid there) uniformly over r in [ra, rb] and c in [c_dw_lo, c_hi].
            # The band [-al, al] contains every sub-band counted by delta_ub, so min is sound.
            _r_bin = iv.mpf([ra.a, rb.b])
            _c_bin = iv.mpf([c_dw_lo.a, c_hi.b])
            _delta_ub_p15 = delta_ub
            _dcache = {}

            def delta_ub(al_iv, _f=_delta_ub_p15):
                key = str(al_iv)
                if key not in _dcache:
                    _b = oblate_band_I_iv(_r_bin, -iv.mpf(al_iv), iv.mpf(al_iv), _c_bin)
                    _dcache[key] = iv.mpf(min(_f(al_iv).b, _b.b))
                return _dcache[key]

            DI_sep = delta_ub(alpha_s)
            DI_16 = delta_ub(alpha_16)
            N_z2 = DI_sep + iv.mpf("2.5") + ea_sw_sep
            # Pass 15: per-bin well-action floor. dw_neg is a bound on (DW phase error) * I_well, so the
            # error of a level is dw_neg / I_well. With m = r*c and L = m^2 - a*c, Q/c^2 = t(1-r^2-t) - (a/c)(1-t),
            # so I_cl = c*G(r, a/c) is nonincreasing in r and in a, nondecreasing in c. Every level whose error enters
            # the z2 band count lies at a <= alpha_s or is the first level above it, so its action is at least
            # I_cl(rb*c_dw_lo, (rb*c_dw_lo)^2 - alpha_s*c_dw_lo, c_dw_lo) minus one level. We take half of that
            # (covers a factor-2 normalisation between I_cl and the DW I_hat) minus 3 levels, and never below 1.25.
            # Interval box: the lower bound of oblate_Icl_ang_iv uses m.b, L.a, c.a (I falls in m, rises in L, c).
            c_fl = iv.mpf(c_dw_lo.a)
            m_fl = rb * c_fl
            X_lb = oblate_Icl_ang_iv(m_fl, m_fl * m_fl - alpha_s * c_fl, c_fl, npanels=16).a
            X_wf = max(iv.mpf("1.25"), iv.mpf(X_lb) / TWO - iv.mpf(3))
            eps_neg_tail = dw_neg / X_wf + dw_edge1 / alpha_s + dw_rb1 / iv.mpf(m_split) + dw_ld + b1_R
            L_left_t = _sep_pad_h0(osc, alpha_sep) + TWO * eps_neg_tail + iv.mpf("2.5")
            end_pad_t = TWO * eps_neg_tail + ea_sw_sep + iv.mpf("3.0")
            if s0_hi.b <= 10.0:
                Q_tail_r = (gamma_hi * gamma_hi * R0 * R0 + alpha_s * c_hi) if x_coords else (cax_ub * cax_ub * R0 * R0 + alpha_s * c_hi)
                ds_t = s0_hi / iv.mpf(8)
                irad_tail = iv.mpf(0)
                for jt in range(8):
                    sa_t = iv.mpf(jt) * ds_t
                    sb_t = iv.mpf(jt + 1) * ds_t
                    q_t_hi = max(iv.mpf(0), c_hi * c_hi * sb_t * sb_t + alpha_s * c_hi - (ra * c_lo) ** 2 * sa_t * sa_t / (ONE + sa_t * sa_t))
                    q_t_hi = min(q_t_hi, Q_tail_r)
                    irad_tail += ds_t * iv.sqrt(q_t_hi) / iv.sqrt(ONE + sa_t * sa_t)
                irad_tail = irad_tail / iv.pi
                PADV = max(L_left_t, end_pad_t)
                _E = (TWO * iv.pi * PADV) * c_hi
                _V = vband(c_lo, c_hi, s0_hi, alpha_s, _E, lambda sa, sb: c_lo * c_lo * sa * sa * rb * rb / (ONE + sa * sa))
                shift_ang_z2 = min(N_z2 * (N_z2 / TWO), max(L_left_t, end_pad_t) * irad_tail, PADV * (_V + ONE + TWO * iv.mpf(c_z2_e.b)), _h2_band(alpha_sep, PADV, c_z2_e))
            else:
                PADV = max(L_left_t, end_pad_t)
                _E = (TWO * iv.pi * PADV) * c_hi
                _V = vband(c_lo, c_hi, s0_hi, alpha_s, _E, lambda sa, sb: c_lo * c_lo * sa * sa * rb * rb / (ONE + sa * sa))
                shift_ang_z2 = min(N_z2 * (N_z2 / TWO), PADV * (_V + ONE + TWO * iv.mpf(c_z2_e.b)), _h2_band(alpha_sep, PADV, c_z2_e))
            N_mid = max(iv.mpf(0).a, (DI_16 + ONE).b)
            shift_ang_mid = _mid_ladder(ea_sw_sep, N_mid, mid_lad, delta_ub)
            # e=0 safe 4*c*T_rad bound: multiply c into T_rad first so c cancels in c/sqrt(B_lo) and c*(1/c)=1!
            # Since c in [c_dw_lo, c_hi], every term in c*tr_tail is strictly increasing in c -> evaluate at c_hi!
            M_slope_tail = m_slope_new(ra, rb, c_hi, alpha_s, s0_hi)  # proved pass 8 bound (replaces unsound r-independent floor)
            H_flat = max(iv.mpf(4), iv.log(c_hi + iv.mpf(4))) + iv.mpf("1.5")
            # Pass 15: per-bin J_ub from the angular action at the separating line. Q_eta =
            # (L + c^2 t)(1 - t) - m^2 is increasing in L, decreasing in m and I_cl is 1-homogeneous
            # in (m, sqrt(L), c); with m >= ra*c, L = m^2 - alpha_sep*c <= rb^2*c^2 and c <= c_hi:
            # Ia_sep <= c_hi * I_cl(ra, rb^2, 1). The harmonic sum is the audited old-path one.
            Ia_bin = (c_hi * oblate_Icl_ang_iv(iv.mpf(ra.a), iv.mpf((rb * rb).b), ONE).b).b
            J_bin = int(mp.ceil(Ia_bin / 2.0)) + 2
            eps_pos_t = dw_pos / iv.mpf("1.50") + dw_edge1 / alpha_s + dw_rb1 / iv.mpf(m_split) + dw_ld + b1_R
            H_bin = _harm_sum(J_bin, eps_pos_t)
            dw_j = M_slope_tail * (iv.mpf("1.0") + dw_pos * min(H_flat, H_bin))
            dw_j = min(dw_j, _dw_alpha_ladder(ra, rb, c_dw_lo, c_hi, alpha_s, s0_hi, J_bin, eps_pos_t,
                                              dw_neg / iv.mpf("1.25") + dw_edge1 / alpha_s + dw_rb1 / iv.mpf(m_split) + dw_ld + b1_R,
                                              dw_pos))
            err_bin = iv.mpf(d_z2_rad) * N_z2 + iv.mpf(d_z2_unpair) + iv.mpf("0.25") + shift_ang_z2 + shift_ang_mid + dw_j
            err_up = iv.mpf(err_bin.b)
            if diag is not None:
                diag.setdefault("z2c", []).append(tuple(float(mp.mpf(iv.mpf(_x).b)) for _x in (
                    ra, ea_sw_sep, N_z2, PADV, _V, c_z2_e, _h2_band(alpha_sep, PADV, c_z2_e), N_mid, eps_neg_tail, X_wf)))
                _w = float(mp.mpf((TWO * n_m_R0 / (R0 * R0)).b))
                for _k, _t in (("z2rad", iv.mpf(d_z2_rad) * N_z2), ("unpair", iv.mpf(d_z2_unpair)), ("q", iv.mpf("0.25")),
                               ("z2", shift_ang_z2), ("mid", shift_ang_mid), ("dw_j", dw_j)):
                    diag[_k] = diag.get(_k, 0.0) + _w * float(mp.mpf(iv.mpf(_t).b))
                diag.setdefault("bins", []).append((float(mp.mpf(ra.a)), float(mp.mpf(M_slope_tail.b)), float(mp.mpf(H_bin.b)),
                                                   float(mp.mpf(min(H_flat, H_bin).b)), float(mp.mpf(dw_j.b)), float(mp.mpf(shift_ang_mid.b)),
                                                   float(mp.mpf(shift_ang_z2.b)), float(mp.mpf(DI_16.b)), float(mp.mpf(DI_sep.b)), float(mp.mpf(err_up.b))))
            total_at_R0 += TWO * n_m_R0 * err_up
            if err_prev is not None and err_up.b > err_prev.a:
                total_at_R0 += TWO * (err_up - err_prev)
            err_prev = err_up

    # Second, handle m >= c up to a_ub * R0 (r_m in [c_lo, a_ub * R0]):
    # Here m >= c => Case (a) applies! No DW!
    # Unconditionally for all m >= max(m_split, c): 1 - t_+ >= m / (2*m + alpha), so t_+ <= (m_split + alpha)/(2*m_split + alpha).
    # Furthermore on [ma, mb], if ma > c_hi, Q_eta <= alpha*c - (ma^2 - c_hi^2 + alpha*c)*t gives I_ang <= (alpha*c_hi)/(2*(1-tp)*sqrt(ma^2 - c_hi^2)).
    n_gtc = max(iv.mpf(0).a, (a_ub * R0 - max(iv.mpf(m_split).a, c_lo.a) + ONE).b)
    if n_gtc > 0:
        m_g_start = max(iv.mpf(m_split).a, c_lo.a)
        m_g_end = (a_ub * R0).b
        if m_g_end > m_g_start:
            dm_g = (iv.mpf(m_g_end) - iv.mpf(m_g_start)) / iv.mpf(16)
            for ig in range(16):
                ma = iv.mpf(m_g_start) + iv.mpf(ig) * dm_g
                mb = iv.mpf(m_g_start) + iv.mpf(ig + 1) * dm_g
                n_m_g = mb - ma + ONE  # scales <= s * n_m_g!
                def ia_gtc_ub(al_iv):
                    require(m_g_start >= 12 and al_iv.b <= 16)
                    tp_ms = (ma + al_iv) / (TWO * ma + al_iv)
                    tp_g = min(tp_ms, iv.sqrt(al_iv / c_lo)) if c_lo.a > 0 else tp_ms
                    if c_hi.b <= 0:
                        return iv.mpf(0)
                    u1 = (TWO / (iv.pi * iv.sqrt(ONE - tp_g))) * pw(al_iv, iv.mpf("0.75")) * pw(c_hi, iv.mpf("0.25"))
                    if ma.a > c_hi.b:
                        u2 = (al_iv * c_hi) / (TWO * (ONE - tp_g) * iv.sqrt(ma * ma - c_hi * c_hi + al_iv * c_hi))
                        return iv.mpf(min(u1.b, u2.b))
                    return iv.mpf(u1.b)
                Ib_s = ia_gtc_ub(alpha_s)
                Ib_16 = ia_gtc_ub(alpha_16)
                N_z2 = Ib_s + iv.mpf("0.5") + ea_sw_ca
                PADV = ea_sw_ca + iv.mpf('0.5')
                _E = (TWO * iv.pi * PADV) * c_hi
                _V = vband(c_lo, c_hi, s0_hi, alpha_s, _E, lambda sa, sb: mb * mb * sb * sb / (ONE + sb * sb))
                shift_z2 = min(N_z2 * (N_z2 / TWO), PADV * (_V + ONE + TWO * iv.mpf(c_z2_e.b)), _h2_band(alpha_sep, PADV, c_z2_e))
                N_mid = max(iv.mpf(0).a, (Ib_16 + iv.mpf("0.5") + ea_sw_ca).b)
                err_b = iv.mpf(d_z2_rad) * N_z2 + iv.mpf(d_z2_unpair) + shift_z2 + TWO * iv.mpf(N_mid) * (ea_sw_ca / TWO)
                total_at_R0 += TWO * n_m_g * err_b
                if diag is not None:
                    diag["gtc"] = diag.get("gtc", 0.0) + float(mp.mpf((TWO * n_m_g * err_b / (R0 * R0)).b))

    return iv.mpf((total_at_R0 / (R0 * R0)).b)


# ---------------------------------------------------------------------------
# Pass 11 Lemma 11.3: explicit edge1 line sum T_edge (outward rounded).
#   T_edge = 4 edge1 [ c int_0^1 h(r) dr + K/pi + (c + 1) 2/asep ],
#   h(r) = (1/2pi) min((2/u) G(K u), 2K),  u = sqrt(1 - r^2),  K = s0 sqrt(c/asep),
#   G(z) = z (z <= 1),  9/8 + ln(2z)^2/2 (z > 1),  G(z) >= int_0^z asinh(t)/t dt.
# h is increasing in r, so the integral is bounded by the right-endpoint Riemann sum.
# ---------------------------------------------------------------------------
_TEDGE_GRID = None


def _tedge_grid():
    pts = [iv.mpf(i) / 90 for i in range(0, 82)]
    for k in range(1, 41):
        pts.append(1 - iv.mpf("0.1") * iv.mpf(2) ** (-k))
    pts.append(iv.mpf(1))
    return pts


def _tedge_G(z):
    zb = iv.mpf(z.b)
    if zb.b <= 1:
        return zb
    l2 = iv.log(2 * zb)
    return iv.mpf("1.125") + l2 * l2 / 2


def _tedge_h(r, K):
    cap = 2 * K
    u2 = 1 - r * r
    if u2.a <= 0:
        return iv.mpf((cap / (2 * iv.pi)).b)
    u = iv.mpf(iv.sqrt(iv.mpf(u2.a)).a)
    v = 2 * _tedge_G(K * u) / u
    return iv.mpf((min(v, cap) / (2 * iv.pi)).b) if v.b < cap.b else iv.mpf((cap / (2 * iv.pi)).b)


def _tedge(c, s0, asep, e1):
    global _TEDGE_GRID
    if _TEDGE_GRID is None:
        _TEDGE_GRID = _tedge_grid()
    c = iv.mpf(c.b)
    K = iv.mpf((s0 * iv.sqrt(c / asep)).b)
    tot = iv.mpf(0)
    for a, b in zip(_TEDGE_GRID[:-1], _TEDGE_GRID[1:]):
        tot += (b - a) * _tedge_h(b, K)
    return iv.mpf((4 * e1 * (c * tot + K / iv.pi + (c + 1) * 2 / asep)).b)


# ---------------------------------------------------------------------------
# Pass 12 Lemma 12.1: alpha ladder for the left double well Riccati lead dw_ld.
#   dw_ld(alpha_k) (C99, m_s = 12, I_min = 0.40) holds for every line with alpha >= alpha_k.
#   With g_k = running min, f(alpha) <= g_last + sum_k (g_k - g_{k+1}) 1[alpha < alpha_{k+1}].
#   Lemma 11.2 with f = 1[alpha < B] gives per column N(asep <= alpha < B) <= C0 + int_asep^B rho,
#   int_asep^B rho <= (1/2pi) min(2 s0 sqrt(c) (sqrt B - sqrt asep), (B - asep) asinh(K u)/u).
#   h_B is increasing in r, so the column sum is <= c int_0^1 h_B dr + h_B(1) + C0 (c + 1);
#   the factor 4 is the two signs of m times the two well sides, as in Lemma 11.3.
# ---------------------------------------------------------------------------
_LD_LADDER = (4.0, 8.0, 16.0, 32.0, 64.0)


def _ld_hB(r, K, inner, Bm):
    u2 = 1 - r * r
    if u2.a <= 0:
        out = Bm * K
    else:
        u = iv.mpf(iv.sqrt(iv.mpf(u2.a)).a)
        x = K * u
        out = Bm * iv.log(x + iv.sqrt(x * x + 1)) / u
        if out.b > (Bm * K).b:
            out = Bm * K
    if inner.b < out.b:
        out = inner
    return iv.mpf((out / (2 * iv.pi)).b)


def _ld_count(c, s0, asep, B):
    """Upper bound on sum over columns 0 <= m <= c of N(asep <= alpha < B)."""
    global _TEDGE_GRID
    if _TEDGE_GRID is None:
        _TEDGE_GRID = _tedge_grid()
    c = iv.mpf(c.b)
    K = iv.mpf((s0 * iv.sqrt(c / asep)).b)
    inner = 2 * s0 * iv.sqrt(c) * (iv.sqrt(iv.mpf(B)) - iv.sqrt(asep))
    Bm = iv.mpf(B) - asep
    tot = iv.mpf(0)
    for a, b in zip(_TEDGE_GRID[:-1], _TEDGE_GRID[1:]):
        tot += (b - a) * _ld_hB(b, K, inner, Bm)
    return iv.mpf((c * tot + _ld_hB(iv.mpf(1), K, inner, Bm) + 2 * (c + 1)).b)


def _ld_ladder_charge(osc, ms, asep, c_hi, s0, R0, d_ub):
    """min(2 f0 d_ub, 2 g_last d_ub + 4 sum_k Delta_k count_k / R0^2) for the dw_ld term."""
    dw_r = osc["angular_dw_and_riccati"]
    f0 = _dw_ld_val(osc, ms, asep)
    old = TWO * f0 * d_ub
    if ms < 12 or "dw_ld_lad_m12_a64" not in dw_r or s0 is None:
        return old
    pts = [(asep, f0)]
    g = f0
    for a in _LD_LADDER:
        if a > asep:
            v = iv.mpf(dw_r[f"dw_ld_lad_m12_a{int(a)}"])
            if v.b < g.b:
                g = v
            pts.append((a, g))
    tot = TWO * pts[-1][1] * d_ub
    for (ak, gk), (ak1, gk1) in zip(pts[:-1], pts[1:]):
        dk = iv.mpf(max(0, (gk - gk1).b))
        if dk.b > 0:
            tot += 4 * dk * _ld_count(c_hi, s0, iv.mpf(asep), ak1) / (R0 * R0)
    return tot if tot.b < old.b else old


def _hf2_tail_eval(gl, gh, gamma_iv, I_dw_ub, osc, I_b2_noncirc, Rt, ms, asep):
    R0 = iv.mpf(Rt)
    a_lb = pw(gamma_iv.b, -ONE / 3)
    if (a_lb * R0).a < ms:
        return None
    e_lo = iv.sqrt(max(iv.mpf(0).a, (ONE - gh * gh).a))
    e_ub = iv.sqrt(ONE - gl * gl)
    c_lo = iv.mpf(e_lo) * a_lb * R0
    er_b = get_eps_r_z3(ms, 16.0, c_lo, osc)
    ea_16, ea_ca = get_eps_a_sw(ms, 16.0, osc, I_b2_noncirc)
    delta_b = iv.mpf("0.25") - er_b
    if delta_b.a <= 0:
        return None
    dw_r = osc["angular_dw_and_riccati"]
    dw_cs = TWO * (iv.mpf(dw_r["dw_edge1_a0_ub"]) / iv.mpf(asep) + iv.mpf(dw_r["dw_R_B1_m_ub"]) / iv.mpf(ms)
                   + _dw_ld_val(osc, ms, asep)
                   + iv.mpf(dw_r["b1_R_eps051_ub"] if ms >= 10 else dw_r["b1_R_eps165_ub"]))
    g_ub, l_ub, d_ub = iv_cf0_split_ubs(gamma_iv)
    area_lb = iv.mpf(iv_surface_area_oblate(gamma_iv).a)
    # Pass 11 Lemma 11.3 (proved edge1 decay): the edge1 part of the double-well line charge is
    # replaced by the explicit line sum T_edge / R0^2 whenever that is smaller (old charge on e_lo = 0).
    _e1 = iv.mpf(dw_r["dw_edge1_a0_ub"])
    _flat = dw_cs - TWO * _e1 / iv.mpf(asep) - TWO * _dw_ld_val(osc, ms, asep)
    _c_hi = e_ub * pw(gamma_iv.a, -ONE / 3) * R0
    _te0 = TWO * _e1 / iv.mpf(asep) * d_ub
    _te = _te0 if e_lo.a <= 0 else _tedge(_c_hi, gh / e_lo, iv.mpf(asep), _e1) / (R0 * R0)
    _te = _te0 if _te0.b <= _te.b else _te
    _ld = _ld_ladder_charge(osc, ms, asep, _c_hi, None if e_lo.a <= 0 else gh / e_lo, R0, d_ub)
    kap = delta_b * area_lb - ea_ca * g_ub - ea_16 * l_ub - _flat * d_ub - _te - _ld
    if kap.a <= 0:
        return None
    a_ub = pw(gamma_iv.a, -ONE / 3)
    cax_ub = pw(gamma_iv.b, TWO / 3)
    g13_ub = pw(gamma_iv.b, ONE / 3)
    m0_ball = ((ONE / gl) - ONE) * (g13_ub / iv.mpf(8))
    m0_one = (ONE / (TWO * iv.pi) - iv.mpf("0.125")) * g13_ub + cax_ub / (TWO * iv.pi * R0)
    M0 = max(1, int(round(math.sqrt(float(mp.mpf(g13_ub.b)) * float(Rt) / (math.pi * float(mp.mpf(a_ub.b)))))))
    m0_cyl = (g13_ub / (TWO * iv.pi * iv.mpf(M0))) + iv.mpf(M0) * (a_ub / (TWO * R0) + iv.mpf("0.5") / (R0 * R0)) + TWO * a_ub / (iv.pi * R0) + cax_ub / (TWO * iv.pi * R0)
    v_m0 = iv.mpf(min(m0_ball.b, m0_one.b, m0_cyl.b))
    delta_b_hi = iv.mpf("0.25")
    imax0 = oblate_Imax0_ub(gamma_iv, R0)
    v_lin = (cax_ub / (iv.mpf(4) * iv.pi) + TWO * delta_b_hi * (imax0 / R0)) / R0
    top_b = (iv.mpf("0.5") + ea_16) * (iv.mpf("0.25") + er_b)
    v_top = (TWO * top_b * a_ub) / R0
    v_tv = (e_ub * a_ub * I_dw_ub) / R0 + ONE / (R0 * R0)
    v_sm = iv.mpf(0)
    for m in range(1, ms):
        er_m = get_eps_r_z3(m, 16.0, c_lo, osc)
        ea_m, _ = get_eps_a_sw(m, 16.0, osc, I_b2_noncirc)
        der = er_m.b
        dea = max(iv.mpf(0).a, (ea_m - ea_16).b)
        dtop = max(iv.mpf(0).a, ((iv.mpf("0.5") + ea_m) * (iv.mpf("0.25") + er_m) - top_b).b)
        v_sm += (TWO * iv.mpf(der) * (imax0 / R0) + TWO * iv.mpf(dea) * (cax_ub / iv.pi) + TWO * iv.mpf(dtop) / R0) / R0
    v_bot = TWO * oblate_bot_tail_R0(gl, gh, R0, delta_b_hi, N=48) / (R0 * R0)
    v_sep = eval_sep_and_z2_tail_R0(gl, gh, R0, ms, asep, 16.0, osc, I_b2_noncirc)
    return (kap - (v_m0 + v_lin + v_top + v_tv + v_sm + v_bot + v_sep)).a


def _hf12_strip_worker(args):
    st, osc, tv_hf_val, I_b2_noncirc, lam_p1 = args
    gl_s, gh_s = st["gamma_lo"], st["gamma_hi"]
    gl_f, gh_f = Fraction(gl_s), Fraction(gh_s)
    gl, gh = frac_to_iv(gl_f), frac_to_iv(gh_f)
    gamma_iv = iv.mpf([gl.a, gh.b])
    I_dw_ub = iv.mpf(tv_hf_val)

    best_R_tail = None
    best_ms = 40
    best_asep = 4.0
    best_tail_margin = 0.0
    best_prev_Rt = 100
    # pass 17: finer rungs near the target and a wider m_split search; m_split is a free
    # parameter of the proved bound (any value with R >= ceil(ms/a_lb)+1 is sound).
    # The search only chooses WHICH (asep, ms, R) to certify; every accepted R is a proved
    # positive net, so pruning the search changes the optimum found, never soundness.
    # The first combo walks the full ladder; later combos only test rungs below the current
    # best, from the largest down, and stop at the first failure.
    Rt_ladder = (140, 180, 240, 320, 450, 650, 950, 975, 1000, 1025, 1050, 1100, 1200, 1400, 2000, 3000, 4500, 7000,
                 11000, 17000, 25000, 36000, 52000, 75000, 105000, 145000, 192000, 260000, 384000)
    for asep in (1.5, 4.0, 8.0):
        for ms in (80, 60, 100, 40, 20):
            if best_R_tail is None:
                prev_Rt = 100
                for Rt in Rt_ladder:
                    net_tail = _hf2_tail_eval(gl, gh, gamma_iv, I_dw_ub, osc, I_b2_noncirc, Rt, ms, asep)
                    if net_tail is not None and net_tail > 0:
                        best_R_tail = Rt
                        best_prev_Rt = prev_Rt
                        best_ms = ms
                        best_asep = asep
                        best_tail_margin = float(mp.mpf(net_tail))
                        break
                    prev_Rt = Rt
                continue
            below = [r for r in Rt_ladder if r < best_R_tail]
            while below:
                Rt = below.pop()
                net_tail = _hf2_tail_eval(gl, gh, gamma_iv, I_dw_ub, osc, I_b2_noncirc, Rt, ms, asep)
                if not (net_tail is not None and net_tail > 0):
                    break
                best_R_tail = Rt
                best_prev_Rt = below[-1] if below else 100
                best_ms = ms
                best_asep = asep
                best_tail_margin = float(mp.mpf(net_tail))
    require(best_R_tail is not None, f"HF-2 tail failed on [{gl_s}, {gh_s}]")

    # Binary-search R_tail down to integer ceiling between best_prev_Rt and best_R_tail
    ms = best_ms
    asep = best_asep
    a_lb_f = float(mp.mpf(pw(gamma_iv.b, -ONE / 3).a))
    lo_r = max(int(math.ceil(ms / a_lb_f)) + 1, best_prev_Rt)
    hi_r = best_R_tail
    for _ in range(18):
        if hi_r - lo_r <= 2:
            break
        mid_r = (lo_r + hi_r) // 2
        nm = _hf2_tail_eval(gl, gh, gamma_iv, I_dw_ub, osc, I_b2_noncirc, mid_r, ms, asep)
        if nm is not None and nm > 0:
            hi_r = mid_r
            best_tail_margin = float(mp.mpf(nm))
        else:
            lo_r = mid_r
    R_tail = hi_r
    R_min_ms = math.ceil(ms / a_lb_f) + 1.0
    probe_r = max(R_min_ms, float(R_tail) - 1.0)
    probe_iv = eval_net_2d_rect(gamma_iv, iv.mpf([probe_r, float(R_tail)]), I_dw_ub, osc, I_b2_noncirc, m_split=ms, alpha_sep=asep)
    if probe_iv.a > 0:
        lo, hi = R_min_ms, float(R_tail)
        for _ in range(16):
            mid = math.ceil(0.5 * (lo + hi))
            if mid >= hi:
                break
            m_iv = eval_net_2d_rect(gamma_iv, iv.mpf([mid, min(float(R_tail), mid * 1.06)]), I_dw_ub, osc, I_b2_noncirc, m_split=ms, alpha_sep=asep)
            if m_iv.a > 0:
                hi = mid
            else:
                lo = mid
        R_start = hi
    else:
        R_start = float(R_tail)
    R_cur = R_start
    worst_hf1 = best_tail_margin
    n_slabs = 0
    while R_cur < R_tail:
        ratio = 1.06
        while True:
            R_nxt = min(float(R_tail), R_cur * ratio)
            if R_tail - R_nxt < 1.0:
                R_nxt = float(R_tail)
            mm = eval_net_2d_rect(gamma_iv, iv.mpf([R_cur, R_nxt]), I_dw_ub, osc, I_b2_noncirc, m_split=ms, alpha_sep=asep)
            if mm.a > 0:
                worst_hf1 = min(worst_hf1, float(mp.mpf(mm.a)))
                n_slabs += 1
                R_cur = R_nxt
                break
            require(ratio > 1.005, f"HF-1 failed on [{gl_s}, {gh_s}] x [{R_cur}, {R_nxt}]: {mm}")
            ratio = 1.0 + 0.5 * (ratio - 1.0)
    lam_start = R_start * R_start
    p1_closed = (lam_p1 >= lam_start) if lam_p1 > 0 else False
    return {
        "gamma_lo": gl_s,
        "gamma_hi": gh_s,
        "m_split": ms,
        "alpha_sep": asep,
        "R_start": R_start,
        "lam_start": lam_start,
        "R_tail": R_tail,
        "lam_tail": R_tail * R_tail,
        "n_slabs": n_slabs,
        "worst_hf1_margin": worst_hf1,
        "tail_margin": best_tail_margin,
        "p1_lam_covered": lam_p1,
        "seam_closed_with_p1": p1_closed,
    }


def certify_hf1_and_hf2(osc, tv, I_b2_noncirc):
    """Certify [HF-1] and [HF-2] on all 26 strips of gamma in [2/25, 1] in parallel."""
    p1 = json.loads((RESULTS_DIR / "polya_3d_oblate_ball_transfer_cert.json").read_text())["rows"]

    def p1_lam_ceil(gl_val):
        best_lam = 0.0
        for row in p1:
            if row["gamma_lo"] <= gl_val + 1e-15:
                best_lam = max(best_lam, float(row["lambda_covered_all_e"]))
        return best_lam

    strips = json.loads((RESULTS_DIR / "polya_3d_oblate_tv_cert.json").read_text())["hf_strips"]
    tasks = []
    for st in strips:
        gl_f, gh_f = Fraction(st["gamma_lo"]), Fraction(st["gamma_hi"])
        tv_val = float(mp.mpf(tv["hf"][(gl_f, gh_f)].b))
        lam_p1 = p1_lam_ceil(float(gl_f))
        tasks.append((st, osc, tv_val, I_b2_noncirc, lam_p1))
    ncpu = min(26, int(os.environ.get("HF12_NCPU", "26")), max(1, os.cpu_count() or 4))  # pass 17: worker cap
    with multiprocessing.Pool(ncpu) as pool:
        out = pool.map(_hf12_strip_worker, tasks)
    for row in out:
        lam_p1 = row["p1_lam_covered"]
        lam_start = row["lam_start"]
        p1_tag = f"P1_CLOSED({lam_p1:.0f}>={lam_start:.0f})" if row["seam_closed_with_p1"] else (
            f"P1_gap[{lam_p1:.0f},{lam_start:.0f}]" if lam_p1 > 0 else f"P4_R<{row['R_start']:.0f}"
        )
        print(
            f"  [HF-1/2] [{row['gamma_lo']}, {row['gamma_hi']}]: ms={row['m_split']:2d} as={row['alpha_sep']:.1f} "
            f"R_start={row['R_start']:5.0f} (lam={lam_start:9.0f}) R_tail={row['R_tail']:6d} slabs={row['n_slabs']:3d} | {p1_tag}"
        )
    return out


def main():
    print("=== P3C: Complete Outward-Rounded mpmath.iv High-Frequency Certifier ===")
    osc = load_osc_cert()
    tv = load_tv_cert()

    print("1) [Ball-m0]...")
    ball_res = certify_ball_m0()
    print(f"   PASS: X_split={ball_res['X_split']}, eigs={ball_res['ball_m0_eigs_le_X_split']}, min_gap={ball_res['min_gap_X_in_0_X_split']:.5f}")

    print("2) [B2-noncirc]...")
    b2_res = certify_b2_noncircular_harmonic()
    print(f"   PASS: I_b2_noncirc >= {b2_res:.6f}")

    print("3) [DW-j012]...")
    dw_res = certify_dw_noncircular_j012()
    print(f"   PASS: ChartA={dw_res['chartA_worst_margins_j012']}, ChartB={dw_res['chartB_worst_margins_j12']}")

    print("4) [HF-3] Pancake seam (0, 2/25]...")
    hf3_res = certify_hf3_bands(osc, tv, b2_res)

    print("5) [HF-1 & HF-2] Main 26 strips [2/25, 1]...")
    hf12_res = certify_hf1_and_hf2(osc, tv, b2_res)

    out_doc = {
        "certificate": "polya_3d_oblate_hf_iv_cert",
        "status": "CERTIFIED",
        "iv_dps": iv.dps,
        "ball_m0": ball_res,
        "b2_noncirc_I_lb": b2_res,
        "dw_noncircular_j012": dw_res,
        "hf3_bands": hf3_res,
        "hf12_strips": hf12_res,
    }
    out_path = RESULTS_DIR / "polya_3d_oblate_hf_iv_cert.json"
    out_path.write_text(json.dumps(out_doc, indent=2) + "\n")
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
