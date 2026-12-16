#!/usr/bin/env python3
"""Polya 3D oblate: complete seam and coverage verifier.

Reads all pillar certificate JSONs (P1, P2, P3A osc, P3B tv, P3C hf_iv),
re-checks their internal invariants and exact Fraction strip continuity,
writes results/polya_3d_oblate_seam_coverage.json, and prints the exact
covered regions and remaining compact gap for Pass 3 (P4 + P5 Lean 4 kernel).

Also checks every P4 A100 FP64 certificate (sha256 against the manifest
sha256_a100_certs.json, content hash,
exact gamma and lambda coverage of each remaining compact gap, margin > 0),
and that strip 25 is closed exactly by P1. --full re-runs the exact
rectangle and coverage recheck of every P4 certificate
(polya_3d_oblate_compact_verify.verify_cert).

Usage: python3 -I polya_3d_oblate_seam_verify.py [--full] [results_dir]
"""
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path


def _p1_floor_for_strip(gl_f, p1_rows):
    """Certified P1 lambda floor uniform on gamma in [gl_f, gh_f] (from rows with gamma_lo <= gl_f)."""
    best = 0.0
    for r in p1_rows:
        if Fraction(r["gamma_lo"]) <= gl_f:
            best = max(best, float(r["lambda_covered_all_e"]))
    return best


PI_LO = Fraction(314159265358979323, 10 ** 17)
P4_SCALE = 10 ** 9


def _sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for blk in iter(lambda: fh.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def _p1_floor_exact(gl, p1_rows):
    """Exact P1 lambda floor uniform on a strip starting at gl (rows are Fraction-parsed)."""
    best = Fraction(0)
    for r in p1_rows:
        if Fraction(r["gamma_lo"]) <= gl:
            best = max(best, Fraction(r["lambda_covered_all_e"]))
    return best


def _below_covered(k2, gh, p1_lam, x_p2a):
    """True if every lambda < k2 on gamma <= gh is covered by P0, P1 or P2a (exact)."""
    return k2 <= PI_LO ** 2 or k2 <= p1_lam or k2 ** 3 * gh ** 4 <= x_p2a ** 3


def _check_p4(rdir, compact_gaps, hf12_strips, p1_rows, x_p2a, problems, full):
    """Close every remaining compact gap with a pass 18 A100 FP64 certificate (exact rational checks)."""
    vc = None
    if full:
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from polya_3d_oblate_compact_verify import verify_cert as vc
    res = {"certs": [], "n_certs_ok": 0, "all_gaps_closed": False, "s25_closed_by_p1": False,
           "full_recheck": bool(full), "tightest_margin": None, "tightest_margin_dec": None}
    pi_n, tight, n_ok = 0, None, 0
    man_path = rdir / "sha256_a100_certs.json"
    manifest = json.loads(man_path.read_text())["sha256"] if man_path.exists() else {}
    if not manifest:
        problems.append("P4 sha256 manifest sha256_a100_certs.json missing or empty")
    for gp in compact_gaps:
        gl, gh = Fraction(gp["gamma_lo"]), Fraction(gp["gamma_hi"])
        if gp["region"] == "pancake_p2b_hf3":
            pi_n += 1
            fn = "a100_cert_pancake_%d.json" % pi_n
        else:
            idx = [j for j, s in enumerate(hf12_strips)
                   if Fraction(s["gamma_lo"]) == gl and Fraction(s["gamma_hi"]) == gh]
            if len(idx) != 1:
                problems.append(f"P4 strip lookup failed for [{gl}, {gh}]")
                continue
            fn = "a100_cert_strip_%d.json" % (idx[0] + 1)
        path = rdir / fn
        if not (path.exists() and fn in manifest):
            problems.append(f"P4 cert missing (file or manifest entry): {fn}")
            continue
        h = _sha256_file(path)
        if manifest[fn] != h:
            problems.append(f"P4 sha256 manifest mismatch: {fn}")
            continue
        cert = json.loads(path.read_text())
        body = {k: v for k, v in cert.items() if k not in ("content_sha256", "verifier_ok", "verifier_msg")}
        csha = hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        bad = []
        if csha != cert.get("content_sha256"):
            bad.append("content_sha256 mismatch")
        if cert.get("verifier_ok") is not True:
            bad.append("verifier_ok not true")
        if Fraction(cert["gamma_lo"]) != gl or Fraction(cert["gamma_hi"]) != gh:
            bad.append("gamma box differs from gap")
        if cert.get("source_gap") != gp:
            bad.append("source_gap differs from current seam gap")
        klo, khi, sc = cert["klo_e9"], cert["khi_e9"], cert["k_scale"]
        if sc != P4_SCALE:
            bad.append("k_scale")
        k2lo, k2hi = Fraction(klo, sc) ** 2, Fraction(khi, sc) ** 2
        if gp["region"] == "pancake_p2b_hf3":
            # x = gamma^(4/3) lambda; need lambda range covering x in (x_lo, x_hi] for all gamma in band
            xlo, xhi = Fraction(gp["x_lo"]), Fraction(gp["x_hi"])
            if not (k2lo ** 3 * gh ** 4 <= xlo ** 3):
                bad.append("K low end does not reach x_lo")
            if not (k2hi ** 3 * gl ** 4 >= xhi ** 3):
                bad.append("K high end does not reach x_hi")
        else:
            if not _below_covered(k2lo, gh, _p1_floor_exact(gl, p1_rows), x_p2a):
                bad.append("K low end above the P0/P1/P2a floor")
            if not (k2hi >= Fraction(hf12_strips[idx[0]]["lam_start"])):
                bad.append("K high end below the P3 lam_start")
        mg = Fraction(cert["tightest_eval_margin"])
        if mg <= 0:
            bad.append("HARD STOP: margin <= 0")
        if vc is not None:
            ok, msg, mn = vc(body | {"content_sha256": cert["content_sha256"]})
            if not ok or mn is None or mn <= 0:
                bad.append("full recheck failed: %s" % msg)
            else:
                print(f"  {fn}: full exact recheck {msg}, min rect margin {float(mn):.6e}")
        if bad:
            problems.extend(f"P4 {fn}: {b}" for b in bad)
        else:
            n_ok += 1
            if tight is None or mg < tight[0]:
                tight = (mg, cert["region"])
        res["certs"].append({"file": fn, "region": cert["region"], "gamma_lo": str(gl), "gamma_hi": str(gh),
                             "sha256": h, "tightest_eval_margin_dec": cert["tightest_eval_margin_dec"],
                             "R_tail": cert["R_tail"], "ok": not bad})
    used = {c["file"] for c in res["certs"]}
    if manifest and set(manifest) != used:
        problems.append("P4 manifest entries differ from the certificates used: %s" % sorted(set(manifest) ^ used))
    # Strips with no P4 cert must be closed exactly by P1/P0/P2a below lam_start (S25 by design).
    gap_keys = {(Fraction(g["gamma_lo"]), Fraction(g["gamma_hi"])) for g in compact_gaps}
    s25 = None
    for j, st in enumerate(hf12_strips):
        gl, gh = Fraction(st["gamma_lo"]), Fraction(st["gamma_hi"])
        if (gl, gh) in gap_keys or gl < Fraction(2, 25):
            continue
        if not _below_covered(Fraction(st["lam_start"]), gh, _p1_floor_exact(gl, p1_rows), x_p2a):
            problems.append(f"P4 strip {j + 1} [{gl}, {gh}] has no cert and is not closed exactly by P1")
        elif j + 1 == 25:
            s25 = True
    res["s25_closed_by_p1"] = bool(s25)
    res["n_certs_ok"] = n_ok
    res["all_gaps_closed"] = n_ok == len(compact_gaps)
    if tight:
        res["tightest_margin"] = str(tight[0])
        res["tightest_margin_dec"] = "%.6e" % float(tight[0])
        res["tightest_region"] = tight[1]
    return res


FULL = False


def main():
    global FULL
    args = [a for a in sys.argv[1:] if a != "--full"]
    FULL = "--full" in sys.argv[1:]
    rdir = Path(args[0]) if args else Path(__file__).resolve().parent.parent / "results"
    with open(rdir / "polya_3d_oblate_ball_transfer_cert.json") as fh:
        p1 = json.load(fh, parse_float=Fraction)
    with open(rdir / "polya_3d_oblate_pancake_cert.json") as fh:
        p2 = json.load(fh, parse_float=Fraction)
    with open(rdir / "polya_3d_oblate_osc_cert.json") as fh:
        p3a = json.load(fh)
    with open(rdir / "polya_3d_oblate_tv_cert.json") as fh:
        p3b = json.load(fh)
    with open(rdir / "polya_3d_oblate_hf_iv_cert.json") as fh:
        p3c = json.load(fh)

    problems = []

    # 1. Check P1 (ball transfer)
    if p1.get("interval_selftest_ok") is not True:
        problems.append("P1 interval self-test failed")
    rows = p1["rows"]
    prev_mu = None
    covered_p1 = []
    for r in rows:
        e = Fraction(r["e_max"])
        g = Fraction(r["gamma_lo"])
        if not (g > 0 and g * g <= 1 - e * e):
            problems.append(f"P1 gamma_lo not a lower bound at e_max={r['e_max']}")
        mu = Fraction(r["mu_certified"])
        lam = Fraction(r["lambda_covered_all_e"])
        if not (lam ** 3 <= mu ** 3 * g * g):
            problems.append(f"P1 lambda coverage overstated at e_max={r['e_max']}")
        if prev_mu is not None and mu > prev_mu:
            problems.append(f"P1 mu_certified not monotone in e_max at {r['e_max']}")
        prev_mu = mu
        covered_p1.append((float(e), float(lam)))

    # 2. Check P2 (pancake cylinder + Prufer annular slicing)
    if p2.get("interval_selftest_ok") is not True:
        problems.append("P2 interval self-test failed")
    p2a = p2["p2a_cylinder"]
    if not (Fraction(p2a["gamma_min"]) == 0 and Fraction(p2a["gamma_max"]) == 1):
        problems.append("P2a gamma range must be [0, 1]")
    x_p2a = Fraction(p2a["x_max_certified"])
    if p2a["min_rel_margin"] <= 0:
        problems.append("P2a min_rel_margin not positive")
    p2b_bands = p2["p2b_bands"]
    prev_g = Fraction(0)
    p2b_summary = []
    for b in p2b_bands:
        gl = Fraction(b["gamma_lo"])
        gh = Fraction(b["gamma_hi"])
        xl = Fraction(b["x_lo"])
        xh = Fraction(b["x_hi"])
        if gl != prev_g:
            problems.append(f"P2b band {b['name']} gamma_lo={gl} != prev_gamma_hi={prev_g}")
        if xl > x_p2a:
            problems.append(f"P2b band {b['name']} x_lo={xl} > P2a x_max={x_p2a}")
        if xh <= xl or b["min_rel_margin"] <= 0:
            problems.append(f"P2b band {b['name']} invalid x_hi or nonpositive margin")
        prev_g = gh
        p2b_summary.append({
            "name": b["name"],
            "gamma_lo_frac": str(gl),
            "gamma_hi_frac": str(gh),
            "gamma_lo": float(gl),
            "gamma_hi": float(gh),
            "e_min": math.sqrt(float(1 - gh * gh)),
            "e_max": math.sqrt(float(1 - gl * gl)),
            "x_max": float(xh),
        })
    if prev_g != Fraction(2, 25):
        problems.append(f"P2b does not reach 2/25: {prev_g}")

    # 3. Check P3A (oscillatory & Riccati C99 cert)
    if p3a.get("status") != "CERTIFIED" or p3a.get("interval_selftest_ok") is not True:
        problems.append("P3A osc cert failed")
    if p3a.get("angular_sw_osc", {}).get("k0_sw_riccati_m20_I042") is not True:
        problems.append("P3A k0_sw_riccati_m20_I042 missing")

    # 4. Check P3B (Total Variation C99 cert)
    if p3b.get("status") != "CERTIFIED" or p3b.get("interval_selftest_ok") is not True:
        problems.append("P3B tv cert failed")
    if p3b.get("sw_dM_dL_nonpositive") is not True or p3b.get("sw_dM_dL_max_hi", 0.0) >= 0.0:
        problems.append("P3B sw_dM_dL_nonpositive failed")
    prev_tv = Fraction(2, 25)
    for st in p3b.get("hf_strips", []):
        gl = Fraction(st["gamma_lo"])
        gh = Fraction(st["gamma_hi"])
        if gl != prev_tv:
            problems.append(f"P3B strip discontinuity at {gl} != {prev_tv}")
        if Fraction(float.fromhex(st["gl_double_hex"])) > gl or Fraction(float.fromhex(st["gh_double_hex"])) < gh:
            problems.append(f"P3B hex interval does not enclose [{gl}, {gh}]")
        prev_tv = gh
    if prev_tv != Fraction(1, 1):
        problems.append(f"P3B hf_strips do not reach 1/1: {prev_tv}")

    # 5. Check P3C (mpmath.iv high-frequency cert)
    if p3c.get("status") != "CERTIFIED":
        problems.append("P3C status not CERTIFIED")
    bm0 = p3c.get("ball_m0", {})
    if bm0.get("status") != "CERTIFIED" or bm0.get("min_gap_X_in_0_X_split", 0) <= 0:
        problems.append("P3C Ball-m0 invalid")
    if bm0.get("excess_at_X_split_ub", 1) >= 0 or bm0.get("deriv_at_X_split_ub", 1) >= 0:
        problems.append("P3C Ball-m0 asymptotic tail invalid")
    if p3c.get("b2_noncirc_I_lb", 0) < 1.08:
        problems.append("P3C B2-noncirc bound < 1.08")
    dw012 = p3c.get("dw_noncircular_j012", {})
    if dw012.get("status") != "CERTIFIED":
        problems.append("P3C DW-j012 not CERTIFIED")
    if min(dw012.get("chartA_worst_margins_j012", [-1])) <= 0 or min(dw012.get("chartB_worst_margins_j12", [-1])) <= 0:
        problems.append("P3C DW-j012 negative margin")

    hf3_bands = p3c.get("hf3_bands", [])
    if len(hf3_bands) != len(p2b_bands):
        problems.append("P3C hf3_bands length mismatch with P2b")
    prev_hf3 = Fraction(0)
    compact_gaps = []
    for idx, (hb, pb) in enumerate(zip(hf3_bands, p2b_bands)):
        gl = Fraction(hb["gamma_lo"])
        gh = Fraction(hb["gamma_hi"])
        if gl != prev_hf3 or gl != Fraction(pb["gamma_lo"]) or gh != Fraction(pb["gamma_hi"]):
            problems.append(f"HF-3 band {idx} mismatch with P2b")
        if hb["worst_slab_margin"] <= 0 or hb["tail_margin"] <= 0:
            problems.append(f"HF-3 band {idx} nonpositive margin")
        prev_hf3 = gh
        if hb["hf3_x_start"] > float(pb["x_hi"]):
            if hb["seam_closed_at_p2b"]:
                problems.append(f"HF-3 band {idx} seam_closed_at_p2b inconsistent")
            # x = gamma^{4/3} * lambda => lambda = x * gamma^{-4/3}
            lam_lo = float(pb["x_hi"]) * (float(gh) ** (-4.0 / 3.0))
            lam_hi = hb["hf3_x_start"] * (float(gl) ** (-4.0 / 3.0))
            compact_gaps.append({
                "region": "pancake_p2b_hf3",
                "gamma_lo": hb["gamma_lo"],
                "gamma_hi": hb["gamma_hi"],
                "x_lo": float(pb["x_hi"]),
                "x_hi": hb["hf3_x_start"],
                "lam_floor_at_gh": lam_lo,
                "lam_ceil_at_gl": lam_hi,
            })
        elif not hb["seam_closed_at_p2b"]:
            problems.append(f"HF-3 band {idx} should be seam_closed_at_p2b")

    hf12_strips = p3c.get("hf12_strips", [])
    prev_hf12 = Fraction(2, 25)
    p1_closed_gamma_lo = Fraction(1, 1)
    for st in hf12_strips:
        gl = Fraction(st["gamma_lo"])
        gh = Fraction(st["gamma_hi"])
        if gl != prev_hf12:
            problems.append(f"HF-1/2 strip discontinuity at {gl} != {prev_hf12}")
        if st["tail_margin"] <= 0 or st["worst_hf1_margin"] <= 0:
            problems.append(f"HF-1/2 nonpositive margin on [{gl}, {gh}]")
        prev_hf12 = gh
        p1_lam = _p1_floor_for_strip(gl, rows)
        p2a_lam_lo = float(x_p2a) * (float(gh) ** (-4.0 / 3.0))
        lam_floor = max(math.pi ** 2, p1_lam, p2a_lam_lo)
        lam_ceil = float(st["lam_start"])
        if lam_floor >= lam_ceil:
            if not st["seam_closed_with_p1"] and p1_lam > 0:
                problems.append(f"HF-1/2 P1 seam flag inconsistent on [{gl}, {gh}]")
            p1_closed_gamma_lo = min(p1_closed_gamma_lo, gl)
        else:
            compact_gaps.append({
                "region": "main_p0p1p2a_hf12",
                "gamma_lo": st["gamma_lo"],
                "gamma_hi": st["gamma_hi"],
                "lam_floor": lam_floor,
                "lam_ceil": lam_ceil,
                "R_ceil": float(st["R_start"]),
            })
    if prev_hf12 != Fraction(1, 1):
        problems.append(f"HF-1/2 does not reach 1/1: {prev_hf12}")

    # Find exact closed pancake interval (0, closed_g_pancake]
    closed_pancake_hi = Fraction(0)
    for hb in hf3_bands:
        if hb["seam_closed_at_p2b"]:
            closed_pancake_hi = Fraction(hb["gamma_hi"])
        else:
            break

    pi2 = math.pi ** 2
    print("Coverage map (certified):")
    print(f"  P0 (Faber-Krahn):      all gamma in (0, 1], lambda < {pi2:.6f}")
    print(f"  P1 (Ball transfer):    e <= {max(e for e, _ in covered_p1):.4f} (gamma >= {float(Fraction(rows[-1]['gamma_lo'])):.6f}), lambda up to {max(l for _, l in covered_p1):.3f}")
    print(f"  P2a (Cylinder floor):  all gamma in (0, 1], lambda <= {float(x_p2a):.2f} * gamma^(-4/3)")
    print(f"  P2b+HF3 (Pancake):     gamma in (0, {closed_pancake_hi}] (e >= {math.sqrt(1 - float(closed_pancake_hi)**2):.6f}) CLOSED for ALL lambda >= 0")
    print(f"  P1+P3 (Sphere-adj):    gamma in [{p1_closed_gamma_lo}, 1] (e <= {math.sqrt(1 - float(p1_closed_gamma_lo)**2):.6f}) CLOSED for ALL lambda >= 0")
    print(f"  P3 (HF tail):          all gamma in (0, 1], lambda >= lambda_start(gamma) CLOSED to +inf")
    print(f"Remaining compact P4 box: gamma in ({closed_pancake_hi}, {p1_closed_gamma_lo}) ({len(compact_gaps)} strip/band subboxes):")
    for g in compact_gaps:
        if g["region"] == "pancake_p2b_hf3":
            print(f"  ({g['gamma_lo']}, {g['gamma_hi']}]: x in ({g['x_lo']:.1f}, {g['x_hi']:.2f}] (lam <= {g['lam_ceil_at_gl']:.2e})")
        else:
            print(f"  [{g['gamma_lo']}, {g['gamma_hi']}]: lam in ({g['lam_floor']:.1f}, {g['lam_ceil']:.0f}] (R_ceil={g['R_ceil']:.0f})")

    out = {
        "verifier": "polya_3d_oblate_seam_verify",
        "ok": not problems,
        "problems": problems,
        "p0_floor": pi2,
        "p1_rows_checked": len(rows),
        "p2a_x_max": float(x_p2a),
        "p2b_bands_checked": len(p2b_bands),
        "p3b_hf_strips_checked": len(p3b.get("hf_strips", [])),
        "p3c_hf3_bands_checked": len(hf3_bands),
        "p3c_hf12_strips_checked": len(hf12_strips),
        "closed_all_lambda_gamma_intervals": [
            {"range": f"(0, {closed_pancake_hi}]", "gamma_lo": "0", "gamma_hi": str(closed_pancake_hi)},
            {"range": f"[{p1_closed_gamma_lo}, 1]", "gamma_lo": str(p1_closed_gamma_lo), "gamma_hi": "1"},
        ],
        "remaining_compact_gamma_domain": f"({closed_pancake_hi}, {p1_closed_gamma_lo})",
        "remaining_compact_gaps": compact_gaps,
        "complete_proof": len(compact_gaps) == 0 and not problems,
    }
    p4 = _check_p4(rdir, compact_gaps, hf12_strips, rows, x_p2a, problems, FULL)
    out["p4"] = p4
    out["complete_proof"] = bool(not problems and p4["all_gaps_closed"] and p4["s25_closed_by_p1"])
    out["ok"] = not problems
    out["problems"] = problems
    print(f"P4 (A100 FP64 certs): {p4['n_certs_ok']}/{len(compact_gaps)} gaps closed, "
          f"S25 closed by P1: {p4['s25_closed_by_p1']}, tightest margin {p4['tightest_margin_dec']}")
    print(f"COMPLETE PROOF (P0+P1+P2+P3+P4): {out['complete_proof']}")
    cov_path = rdir / "polya_3d_oblate_seam_coverage.json"
    cov_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"Saved {cov_path} (ok={out['ok']}, remaining_compact_gaps={len(compact_gaps)})")
    return 0 if not problems else 1


if __name__ == "__main__":
    sys.exit(main())
