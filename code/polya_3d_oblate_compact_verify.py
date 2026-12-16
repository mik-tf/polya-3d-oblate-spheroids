"""Polya 3D oblate: exact rational recheck of one P4 A100 FP64 certificate.

Pure functions copied verbatim from the pass 18 certificate driver
(content_sha, verify_cert, coverage, merge_iv, gaps_of and the constants
they use), so the seam verifier can run its --full recheck without the
GPU orchestration code. No floating point decides any inequality here:
every check is done in exact rationals (fractions.Fraction).
"""
import bisect
import hashlib
import json
from fractions import Fraction


class HardStop(Exception):
    pass


PI_UP = Fraction(314159265358979324, 10 ** 17)
C_LO = Fraction(2, 9) / PI_UP
SCALE = 10 ** 9
S3 = SCALE ** 3


def merge_iv(ivs):
    ivs = sorted(ivs)
    out = []
    for a, b in ivs:
        if out and a <= out[-1][1]:
            if b > out[-1][1]:
                out[-1][1] = b
        else:
            out.append([a, b])
    return out


def gaps_of(union, klo, khi):
    gaps, cur = [], klo
    for a, b in union:
        if b < cur:
            continue
        if a > cur:
            gaps.append((cur, min(a, khi)))
        cur = max(cur, b)
        if cur >= khi:
            break
    if cur < khi:
        gaps.append((cur, khi))
    return [g for g in gaps if g[0] < g[1]]


def coverage(points, rects, klo, khi):
    """points: sorted breakpoints (any ordered type) partitioning the root into elementary intervals;
    rects: (lo_point, hi_point, K0, K1). Returns per-elementary-interval gap lists (segment tree)."""
    n = len(points) - 1
    tree = {}

    def ins(node, l, r, a, b, iv):
        if a <= l and r <= b:
            tree.setdefault(node, []).append(iv)
            return
        m = (l + r) // 2
        if a < m:
            ins(2 * node, l, m, a, b, iv)
        if b > m:
            ins(2 * node + 1, m, r, a, b, iv)

    for lo, hi, K0, K1 in rects:
        if K0 > K1:
            continue
        a, b = bisect.bisect_left(points, lo), bisect.bisect_left(points, hi)
        if points[a] != lo or points[b] != hi or a >= b:
            raise HardStop("rect endpoints are not breakpoints")
        ins(1, 0, n, a, b, (K0, K1))
    res = [None] * n
    stack = [(1, 0, n, [])]
    while stack:
        node, l, r, union = stack.pop()
        own = tree.get(node)
        if own:
            union = merge_iv([list(u) for u in union] + [list(v) for v in own])
        if r - l == 1:
            res[l] = gaps_of(union, klo, khi)
            continue
        m = (l + r) // 2
        stack.append((2 * node, l, m, union))
        stack.append((2 * node + 1, m, r, union))
    return res


# ----------------------------------------------------------------------------- remote scripts


def content_sha(cert):
    c = dict(cert)
    c.pop("content_sha256", None)
    return hashlib.sha256(json.dumps(c, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def verify_cert(cert):
    """Independent exact recheck of a certificate from its own data. Returns (ok, msg, min_margin)."""
    if content_sha(cert) != cert.get("content_sha256"):
        return False, "content sha mismatch", None
    ga0, gb0 = Fraction(cert["gamma_lo"]), Fraction(cert["gamma_hi"])
    lf, lc = Fraction(cert["lam_floor"]), Fraction(cert["lam_ceil"])
    klo, khi = cert["klo_e9"], cert["khi_e9"]
    if not (Fraction(klo) ** 2 <= lf * SCALE ** 2 and Fraction(khi) ** 2 >= lc * SCALE ** 2):
        return False, "k range does not cover lambda range", None
    cells = []
    for ga_s, gb_s, G_s in cert["cells"]:
        ga, gb, G = Fraction(ga_s), Fraction(gb_s), float(G_s)
        if not (ga0 <= ga < gb <= gb0 and ga <= Fraction(G) <= gb and 0 < G < 1):
            return False, "bad cell %s" % ((ga_s, gb_s, G_s),), None
        cells.append((ga, gb, G))
    mn = None
    rects = []
    for ci, R1_s, N, K0, K1 in cert["rects"]:
        ga, gb, G = cells[ci]
        R1 = float(R1_s)
        Gf, R3 = Fraction(G), Fraction(R1) ** 3
        if not (K1 ** 3 * Gf <= R3 * ga * S3 and K1 ** 3 * gb * gb <= R3 * Gf * Gf * S3):
            return False, "K1 condition fails", None
        if not (N * S3 < C_LO * K0 ** 3):
            return False, "K0 condition fails", None
        mg = 1 - Fraction(N) / (C_LO * R3)
        if mg <= 0:
            return False, "margin <= 0", None
        if mn is None or mg < mn:
            mn = mg
        if K0 <= K1:
            rects.append((ga, gb, K0, K1))
    pts = sorted(set([ga0, gb0] + [c[0] for c in cells] + [c[1] for c in cells]))
    if pts[0] != ga0 or pts[-1] != gb0:
        return False, "cells leave the region", None
    gl = coverage(pts, rects, klo, khi)
    bad = [j for j, g in enumerate(gl) if g]
    if bad:
        return False, "%d elementary gamma intervals not covered" % len(bad), None
    return True, "ok: %d cells, %d rects, %d elementary intervals" % (len(cells), len(rects), len(gl)), mn

