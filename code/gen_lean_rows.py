#!/usr/bin/env python3
"""Print Lean `RegionCert` rows for verified A100 compact certificates.

Usage:
    python3 code/gen_lean_rows.py results/a100_cert_strip_15.json [...]

Each file must have its SHA-256 recorded in `sha256_a100_certs.json` in the
same directory, and should first pass
`code/verify_compact_cert.c`. The printed rows form `certifiedRegions` in
`lean/Polya3DOblate/StripTable.lean`.
"""
import hashlib
import json
import os
import sys
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction

getcontext().prec = 60


def seam_klo(lam_floor):
    return int((Decimal(repr(lam_floor)).sqrt() * Decimal(10**9)).to_integral_value(rounding=ROUND_FLOOR))


def tail_e9(r_tail):
    return int((Decimal(repr(r_tail)) * Decimal(10**9)).to_integral_value(rounding=ROUND_CEILING))


def row(path):
    raw = open(path, "rb").read()
    d = json.loads(raw)
    fsha = hashlib.sha256(raw).hexdigest()
    table = os.path.join(os.path.dirname(path) or ".", "sha256_a100_certs.json")
    rec = json.load(open(table))["sha256"].get(os.path.basename(path))
    if rec != fsha:
        sys.exit(f"{path}: SHA-256 {fsha} differs from recorded {rec}")
    if d.get("certificate") != "polya_3d_oblate_p4_a100" or not d.get("verifier_ok"):
        sys.exit(f"{path}: not a passing polya_3d_oblate_p4_a100 certificate")
    gl, gh = Fraction(d["gamma_lo"]), Fraction(d["gamma_hi"])
    m = Fraction(d["tightest_eval_margin"])
    return (
        f'  {{ name := "{d["region"]}", gLoNum := {gl.numerator}, gLoDen := {gl.denominator}, '
        f"gHiNum := {gh.numerator}, gHiDen := {gh.denominator},\n"
        f"    marginNum := {m.numerator},\n"
        f"    marginDen := {m.denominator},\n"
        f'    contentSha := "{d["content_sha256"]}",\n'
        f'    fileSha := "{fsha}",\n'
        f"    rects := {len(d['rects'])}, cells := {len(d['cells'])}, kloE9 := {d['klo_e9']}, "
        f"khiE9 := {d['khi_e9']}, seamKloE9 := {seam_klo(d['lam_floor'])}, tailE9 := {tail_e9(d['R_tail'])} }}"
    )


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    print(",\n".join(row(p) for p in sys.argv[1:]))
