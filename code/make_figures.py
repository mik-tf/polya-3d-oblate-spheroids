#!/usr/bin/env python3
"""Regenerate all figures of Pólya's Conjecture for 3D Oblate Spheroids (v2.0)
and its companion introduction directly from the certified result files in results/.

    figures/fig1_region_map.pdf          zero-gap cover of the (gamma, k) plane
    figures/fig2_margins.pdf             22-band tail profile and 875-strip bridge margins
    figures/fig3_exact_spectrum_check.pdf 36-point exact-eigenvalue cross-check
    intro/figures/fig1_shapes.pdf        equal-volume oblate spheroids (schematic)
    intro/figures/fig2_pillars.pdf       simplified pillar map for the introduction

Usage:
    python3 code/make_figures.py
"""
import json
import math
import re
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Ellipse, Patch, Rectangle  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Latin Modern Roman", "CMU Serif", "DejaVu Serif"],
    "mathtext.fontset": "cm",
    "font.size": 8,
    "axes.labelsize": 8,
    "legend.fontsize": 6.8,
    "xtick.labelsize": 7,
    "ytick.labelsize": 7,
})

GRAY = "#bdbdbd"
TEAL = "#2b8cbe"
GREEN = "#41ab5d"
BLUE = "#2171b5"
BLUE_FILL = "#9ecae1"
ORANGE = "#fd8d3c"
NAVY = "#08306b"


def load_tail_22():
    pat = re.compile(r"g=\[([0-9.]+),([0-9.]+)\] R0=([0-9.]+).*min_margin=([0-9.eE+-]+)")
    out = []
    for l in (RESULTS / "tail_22_O2.txt").read_text().splitlines():
        m = pat.search(l)
        if m:
            out.append((float(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4))))
    return out


def load_bridge_875():
    pat = re.compile(
        r"cover g=\[([0-9.]+),([0-9.]+)\] k=\[([0-9.]+),([0-9.]+)\] NU=(\d+) steps=(\d+) k_reached=([0-9.]+) min_dk=([0-9.]+) min_slack/k2=([0-9.eE+-]+)"
    )
    out = []
    for l in (RESULTS / "bridge_875_O2.txt").read_text().splitlines():
        m = pat.search(l)
        if m:
            out.append(tuple(float(m.group(i)) for i in (1, 2, 3, 4, 8, 9)))
    return out


def load_probe_36():
    pat = re.compile(
        r"g=([0-9.]+) k=([0-9.]+) rows=\d+ N=(\d+) B_cert=(\d+) W=([0-9.]+) \(W-N\)/k2=([0-9.eE+-]+) \(W-B\)/k2=([0-9.eE+-]+)"
    )
    out = []
    for l in (RESULTS / "probe36_O2.txt").read_text().splitlines():
        m = pat.search(l)
        if m:
            out.append({
                "g": float(m.group(1)), "k": float(m.group(2)),
                "N": int(m.group(3)), "B": int(m.group(4)), "W": float(m.group(5)),
                "wn": float(m.group(6)), "wb": float(m.group(7)),
            })
    return out


def draw_region_map(ax, tail, p1_rows, zoom=False, simple=False):
    k_top = 1000.0 if not zoom else 600.0
    if not zoom:
        # Thin pancake (0, 0.02]: floor x <= 65, HF-3 above
        k_thin = math.sqrt(65.0) * (0.02 ** (-2.0 / 3.0))
        ax.add_patch(Rectangle((0.0, 0.0), 0.02, k_thin, facecolor=GRAY, edgecolor="none", alpha=0.85))
        ax.add_patch(Rectangle((0.0, k_thin), 0.02, k_top - k_thin, facecolor=BLUE_FILL, edgecolor="none", alpha=0.85))
        # P2b pancake slicing + B0 bridge on [0.02, 0.08]
        p2b = [(0.02, 0.045, 52.0, 165.0), (0.045, 0.065, 30.0, 205.0), (0.065, 0.08, 21.0, 240.0)]
        for ga, gb, kfl, r0 in p2b:
            ax.add_patch(Rectangle((ga, 0.0), gb - ga, kfl, facecolor=GRAY, edgecolor="none", alpha=0.85))
            ax.add_patch(Rectangle((ga, kfl), gb - ga, r0 - kfl, facecolor=GREEN, edgecolor="none", alpha=0.75))
            ax.add_patch(Rectangle((ga, r0), gb - ga, k_top - r0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.85))
        # Low-k interior [0.08, 0.92] x (0, 20]
        ax.add_patch(Rectangle((0.08, 0.0), 0.84, 20.0, facecolor=TEAL, edgecolor="none", alpha=0.75))
        # Interior Carlson bridge [0.08, 0.92] x [20, R_tail]
        for ga, gb, r0, _ in tail:
            if ga >= 0.08 and gb <= 0.92:
                ax.add_patch(Rectangle((ga, 20.0), gb - ga, r0 - 20.0, facecolor=GREEN, edgecolor="none", alpha=0.75))
                ax.add_patch(Rectangle((ga, r0), gb - ga, k_top - r0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.85))
        # [0.90, 0.92] split cleanly
        ax.add_patch(Rectangle((0.90, 20.0), 0.02, 480.0, facecolor=GREEN, edgecolor="none", alpha=0.75))
        ax.add_patch(Rectangle((0.90, 500.0), 0.02, k_top - 500.0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.85))
        # Near-ball bridge + ball transfer on [0.92, 0.99]
        nb_br = [(0.92, 0.94, 31.4, 500.0), (0.94, 0.95, 39.9, 500.0), (0.95, 0.955, 39.9, 480.0),
                 (0.955, 0.97, 61.8, 480.0), (0.97, 0.98, 91.8, 480.0), (0.98, 0.99, 146.2, 450.0)]
        for ga, gb, kfl, r0 in nb_br:
            ax.add_patch(Rectangle((ga, 0.0), gb - ga, kfl, facecolor=ORANGE, edgecolor="none", alpha=0.85))
            ax.add_patch(Rectangle((ga, kfl), gb - ga, r0 - kfl, facecolor=GREEN, edgecolor="none", alpha=0.75))
            ax.add_patch(Rectangle((ga, r0), gb - ga, k_top - r0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.85))
        # Pure ball transfer + near-ball tail [0.99, 1.0]
        ax.add_patch(Rectangle((0.99, 0.0), 0.005, 268.3, facecolor=ORANGE, edgecolor="none", alpha=0.9))
        ax.add_patch(Rectangle((0.99, 180.0), 0.005, k_top - 180.0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.7))
        ax.add_patch(Rectangle((0.995, 0.0), 0.005, 282.4, facecolor=ORANGE, edgecolor="none", alpha=0.9))
        ax.add_patch(Rectangle((0.995, 230.0), 0.005, k_top - 230.0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.7))
        # Step outlines
        xs = [t[0] for t in tail] + [tail[-1][1]]
        ys = [t[2] for t in tail] + [tail[-1][2]]
        ax.step(xs, ys, where="post", color=NAVY, lw=1.0)
        ax.axhline(200.0, xmin=0.08, xmax=0.92, color="#238b45", lw=0.6, ls=":")
        ax.axhline(450.0, xmin=0.15, xmax=0.92, color="#238b45", lw=0.6, ls=":")
        if not simple:
            ax.axvline(0.92, color="#cb181d", lw=0.8, ls="--")
        ax.set_xlim(0.0, 1.0)
        ax.set_ylim(0.0, k_top)
        ax.set_xlabel(r"aspect ratio $\gamma = c/a$ (pancake $\to$ ball)")
        ax.set_ylabel(r"frequency $k = \sqrt{\lambda}$")
        handles = [
            Patch(facecolor=GRAY, label="pancake floor & slicing"),
            Patch(facecolor=TEAL, label=r"low-$k$ strips ($k \leq 20$)"),
            Patch(facecolor=GREEN, label="Carlson bridge (875 strips)"),
            Patch(facecolor=BLUE_FILL, edgecolor=NAVY, label=r"all-$k$ lifted-Prüfer & boundary tails"),
            Patch(facecolor=ORANGE, label="ball transfer"),
        ]
        ax.legend(handles=handles, loc="upper right", frameon=True, framealpha=0.92, fontsize=6.2 if not simple else 6.0)
        if not simple:
            ax.set_title("(a) Global cover on $(0, 1] \\times (0, \\infty)$", fontsize=8)
    else:
        # Zoom on [0.92, 1.00]
        nb_br = [(0.92, 0.94, 31.4, 500.0), (0.94, 0.95, 39.9, 500.0), (0.95, 0.955, 39.9, 480.0),
                 (0.955, 0.97, 61.8, 480.0), (0.97, 0.98, 91.8, 480.0), (0.98, 0.99, 146.2, 450.0)]
        for ga, gb, kfl, r0 in nb_br:
            ax.add_patch(Rectangle((ga, 0.0), gb - ga, kfl, facecolor=ORANGE, edgecolor="k", lw=0.25, alpha=0.85))
            ax.add_patch(Rectangle((ga, kfl), gb - ga, r0 - kfl, facecolor=GREEN, edgecolor="none", alpha=0.75))
            ax.add_patch(Rectangle((ga, r0), gb - ga, k_top - r0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.85))
        # [0.99, 0.995] and [0.995, 1.0]: ball transfer strictly overlaps tail
        ax.add_patch(Rectangle((0.99, 0.0), 0.005, 268.3, facecolor=ORANGE, edgecolor="k", lw=0.35, alpha=0.9))
        ax.add_patch(Rectangle((0.99, 180.0), 0.005, k_top - 180.0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.55))
        ax.add_patch(Rectangle((0.995, 0.0), 0.005, 282.4, facecolor=ORANGE, edgecolor="k", lw=0.35, alpha=0.9))
        ax.add_patch(Rectangle((0.995, 230.0), 0.005, k_top - 230.0, facecolor=BLUE_FILL, edgecolor="none", alpha=0.55))
        ax.step([0.92, 0.95, 0.98, 0.99, 0.995, 1.0], [500, 480, 450, 180, 230, 230],
                where="post", color=NAVY, lw=1.1)
        ax.set_xlim(0.92, 1.0)
        ax.set_ylim(0.0, k_top)
        ax.set_xlabel(r"aspect ratio $\gamma$ (near-ball zoom)")
        ax.set_ylabel(r"$k = \sqrt{\lambda}$")
        ax.set_title(r"(b) Near-ball region $0.92 \leq \gamma \leq 1$", fontsize=8)


def fig_region_map(path, tail, p1_rows, simple=False):
    if simple:
        fig, ax = plt.subplots(figsize=(5.4, 3.1))
        draw_region_map(ax, tail, p1_rows, zoom=False, simple=True)
        fig.tight_layout()
        fig.savefig(path)
        plt.close(fig)
        return
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 3.0), gridspec_kw={"width_ratios": [1.55, 1.0]})
    draw_region_map(a1, tail, p1_rows, zoom=False, simple=False)
    draw_region_map(a2, tail, p1_rows, zoom=True, simple=False)
    fig.tight_layout()
    fig.savefig(path)
    plt.close(fig)


def fig_margins(path, tail, bridge):
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.75))
    # Panel (a): Tail radius R_tail vs gamma + ball transfer steps
    xs = [t[0] for t in tail] + [tail[-1][1]]
    ys = [t[2] for t in tail] + [tail[-1][2]]
    a1.step(xs, ys, where="post", color=NAVY, lw=1.3, label=r"lifted-Prüfer $R_{\mathrm{tail}}$ (22 bands)")
    a1.step([0.99, 0.995, 1.0], [180, 230, 230], where="post", color=NAVY, lw=1.2, ls="--", label="near-ball tail")
    bx = [0.9165, 0.9368, 0.9539, 0.9682, 0.9798, 0.9887, 0.9950, 1.0]
    by = [31.4, 39.9, 61.8, 91.8, 146.2, 268.3, 282.4, 282.4]
    a1.step(bx, by, where="post", color=ORANGE, lw=1.2, label=r"ball transfer $k_{\mathrm{cov}}$")
    a1.set_xlim(0.0, 1.0)
    a1.set_ylim(0.0, 820.0)
    a1.set_xlabel(r"aspect ratio $\gamma$")
    a1.set_ylabel(r"threshold $k = \sqrt{\lambda}$")
    a1.legend(loc="upper right", frameon=True, framealpha=0.9, fontsize=6.2)
    a1.set_title("(a) All-$k$ tail threshold & ball transfer", fontsize=8)

    # Panel (b): Bridge min_slack/k^2 across all 875 strips
    gm = [0.5 * (r[0] + r[1]) for r in bridge]
    sl = [r[5] for r in bridge]
    cols = []
    for r in bridge:
        if r[1] <= 0.0801:
            cols.append(TEAL)
        elif r[0] >= 0.9199:
            cols.append(ORANGE)
        elif r[3] <= 200.1:
            cols.append("#74c476")
        elif r[3] <= 450.1:
            cols.append("#238b45")
        else:
            cols.append("#005a32")
    a2.scatter(gm, sl, c=cols, s=5, alpha=0.8, linewidths=0)
    a2.axhline(min(sl), color="#cb181d", lw=0.8, ls="--", label=f"floor $+{min(sl):.5f}$")
    a2.set_yscale("log")
    a2.set_xlim(0.0, 1.0)
    a2.set_ylim(4e-3, 1.0)
    a2.set_xlabel(r"strip midpoint $\gamma$")
    a2.set_ylabel(r"$\min (W_3 - B_{\mathrm{cert}}) / k^2$")
    a2.legend(loc="upper right", frameon=True, framealpha=0.9, fontsize=6.5)
    a2.set_title("(b) Normalized slack across 875 bridge strips", fontsize=8)

    fig.tight_layout()
    fig.savefig(path)
    plt.close(fig)


def fig_exact_check(path, probe):
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.6, 2.7))
    # Panel (a): at k = 80, exact (W-N)/k^2 vs certified (W-B)/k^2
    p80 = [r for r in probe if abs(r["k"] - 80.0) < 0.1]
    gs = [r["g"] for r in p80]
    wns = [r["wn"] for r in p80]
    wbs = [r["wb"] for r in p80]
    idx = list(range(len(gs)))
    w = 0.36
    a1.bar([i - w / 2 for i in idx], wns, width=w, color=BLUE, label=r"exact $(W_3 - N)/k^2$")
    a1.bar([i + w / 2 for i in idx], wbs, width=w, color=TEAL, label=r"certified $(W_3 - B_{\mathrm{cert}})/k^2$")
    a1.set_xticks(idx)
    a1.set_xticklabels([f"{g:.2f}" for g in gs])
    a1.set_xlabel(r"aspect ratio $\gamma$ (at $k = 80$)")
    a1.set_ylabel(r"normalized margin $/ k^2$")
    a1.legend(loc="upper right", frameon=True, framealpha=0.9, fontsize=6.3)
    a1.set_title("(a) Exact vs certified margin at $k = 80$", fontsize=8)

    # Panel (b): certified (W-B)/k^2 vs k for all 6 aspect ratios
    by_g = {}
    for r in probe:
        by_g.setdefault(r["g"], []).append((r["k"], r["wb"]))
    for g in sorted(by_g):
        pts = sorted(by_g[g])
        a2.plot([p[0] for p in pts], [p[1] for p in pts], "o-", ms=3, lw=1.0, label=rf"$\gamma={g:.2f}$")
    a2.axhline(0.0, color="k", lw=0.6, ls=":")
    a2.set_xlabel(r"frequency $k = \sqrt{\lambda}$")
    a2.set_ylabel(r"certified $(W_3 - B_{\mathrm{cert}}) / k^2$")
    a2.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.9, fontsize=5.8)
    a2.set_title("(b) Certified margin across 36 probe points", fontsize=8)

    fig.tight_layout()
    fig.savefig(path)
    plt.close(fig)


def fig_shapes(path):
    fig, ax = plt.subplots(figsize=(6.0, 1.9))
    x = 0.0
    for g in (1.0, 0.6, 0.3, 0.12):
        a, c = g ** (-1 / 3), g ** (2 / 3)
        x += a + 0.25
        ax.add_patch(Ellipse((x, 0), 2 * a, 2 * c, facecolor="#c6dbef", edgecolor="k", lw=0.6))
        ax.text(x, -1.35, rf"$\gamma={g:g}$", ha="center", va="top")
        x += a + 0.25
    ax.set_xlim(0, x)
    ax.set_ylim(-1.7, 1.2)
    ax.set_aspect("equal")
    ax.axis("off")
    fig.tight_layout()
    fig.savefig(path)
    plt.close(fig)


def main():
    (ROOT / "figures").mkdir(exist_ok=True)
    (ROOT / "intro" / "figures").mkdir(parents=True, exist_ok=True)
    tail = load_tail_22()
    bridge = load_bridge_875()
    probe = load_probe_36()
    p1_rows = json.loads((RESULTS / "polya_3d_oblate_ball_transfer_cert.json").read_text())["rows"]
    fig_region_map(ROOT / "figures" / "fig1_region_map.pdf", tail, p1_rows, simple=False)
    fig_margins(ROOT / "figures" / "fig2_margins.pdf", tail, bridge)
    fig_exact_check(ROOT / "figures" / "fig3_exact_spectrum_check.pdf", probe)
    fig_shapes(ROOT / "intro" / "figures" / "fig1_shapes.pdf")
    fig_region_map(ROOT / "intro" / "figures" / "fig2_pillars.pdf", tail, p1_rows, simple=True)
    print("Generated all 5 figures cleanly.")


if __name__ == "__main__":
    main()
