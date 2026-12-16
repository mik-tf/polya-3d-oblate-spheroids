#!/usr/bin/env python3
"""Regenerate the figures of the article and of its companion introduction.

Data figures are drawn from the certificate files in results/ and from the
tail table (Table 3 of the article). All 28 compact regions are certified.

    figures/fig1_region_map.pdf    pillars on the (gamma, lambda) plane
    figures/fig2_margins.pdf       margins of the certified regions, tail starts
    intro/figures/fig1_shapes.pdf  equal-volume oblate spheroids (schematic)
    intro/figures/fig2_pillars.pdf the pillar map, simplified

Usage:
    python3 code/make_figures.py
"""
import json
from fractions import Fraction as F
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
    "legend.fontsize": 7,
    "xtick.labelsize": 7,
    "ytick.labelsize": 7,
    "hatch.linewidth": 0.6,
})

GRAY, BLUE, GREEN, ORANGE = "#bdbdbd", "#9ecae1", "#74c476", "#fd8d3c"

# Table 3: the 26 tail strips (gamma_lo, gamma_hi, R_tail).
TAIL = [
    ("2/25", "1/10", 510), ("1/10", "3/25", 543), ("3/25", "3/20", 634),
    ("3/20", "1/5", 793), ("1/5", "1/4", 848), ("1/4", "3/10", 893),
    ("3/10", "7/20", 935), ("7/20", "2/5", 968), ("2/5", "9/20", 993),
    ("9/20", "1/2", 1009), ("1/2", "11/20", 1018), ("11/20", "3/5", 1021),
    ("3/5", "13/20", 1016), ("13/20", "7/10", 1006), ("7/10", "3/4", 1009),
    ("3/4", "4/5", 991), ("4/5", "17/20", 996), ("17/20", "9/10", 948),
    ("9/10", "22913/25000", 631), ("22913/25000", "23/25", 528),
    ("23/25", "47/50", 600), ("47/50", "24/25", 543), ("24/25", "49/50", 488),
    ("49/50", "99/100", 206), ("99/100", "199/200", 180), ("199/200", "1", 230),
]
BALL_STRIP = 24          # index of [99/100, 199/200], closed by the ball transfer
BALL_LAMBDA = 39704      # Table 1, e <= 0.15
X_FLOOR = 12.15          # cylinder floor in x = gamma^(4/3) lambda
X_THIN = 65              # thin pancake: slicing floor up to x = 65, HF-3 above
LAM_TOP = 1e7


def certs():
    out = []
    names = ([f"pancake_{i}" for i in (1, 2, 3)]
             + [f"strip_{i}" for i in list(range(1, 25)) + [26]])
    for n in names:
        d = json.loads((RESULTS / f"a100_cert_{n}.json").read_text())
        out.append(dict(
            region=d["region"], glo=float(F(d["gamma_lo"])), ghi=float(F(d["gamma_hi"])),
            floor=float(d["lam_floor"]), tail=float(d["R_tail"]),
            margin=float(F(d["tightest_eval_margin"])),
        ))
    return out


def region_map(ax, simple=False, inset=False):
    ymin = 5.0
    cs = certs()
    # thin pancake band gamma <= 1/50: floor up to x = 65, HF-3 above
    g0, g1 = 0.003, 1 / 50
    ax.add_patch(Rectangle((g0, ymin), g1 - g0, X_THIN * g1 ** (-4 / 3) - ymin, color=GRAY, lw=0))
    ax.add_patch(Rectangle((g0, X_THIN * g1 ** (-4 / 3)), g1 - g0, LAM_TOP, color=BLUE, lw=0))
    for c in cs:
        w = c["ghi"] - c["glo"]
        ax.add_patch(Rectangle((c["glo"], ymin), w, c["floor"] - ymin, color=GRAY, lw=0))
        ax.add_patch(Rectangle((c["glo"], c["floor"]), w, c["tail"] ** 2 - c["floor"],
                               facecolor=GREEN, edgecolor="white",
                               lw=0.2 if w / c["glo"] > 0.06 else 0))
        ax.add_patch(Rectangle((c["glo"], c["tail"] ** 2), w, LAM_TOP, color=BLUE, lw=0))
    lo, hi, r = TAIL[BALL_STRIP]
    glo, ghi = float(F(lo)), float(F(hi))
    ax.add_patch(Rectangle((glo, ymin), ghi - glo, BALL_LAMBDA - ymin, color=ORANGE, lw=0))
    ax.add_patch(Rectangle((glo, r ** 2), ghi - glo, LAM_TOP, color=BLUE, lw=0))
    ax.axhline(3.14159265 ** 2, color="k", lw=0.5, ls=":")
    if inset:
        ax.set_xlim(0.96, 1.0)
        ax.set_ylim(ymin, LAM_TOP)
        ax.set_yscale("log")
        ax.set_xticks([0.96, 0.98, 1.0])
        ax.tick_params(labelsize=6)
        ax.set_title(r"zoom: $0.96 \leq \gamma \leq 1$", fontsize=6)
        return
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(g0, 1.0)
    ax.set_ylim(ymin, LAM_TOP)
    ax.set_xlabel(r"axis ratio $\gamma$ (pancake $\to$ ball)")
    ax.set_ylabel(r"energy $\lambda$")
    handles = [
        Patch(color=GRAY, label="floor (Faber-Krahn, cylinder, slicing)"),
        Patch(color=BLUE, label=r"high-frequency tail"),
        Patch(color=GREEN, label="certified compact regions (28)"),
    ]
    if not simple:
        handles.append(Patch(color=ORANGE, label="ball transfer strip (zoom)"))
    ax.legend(handles=handles, loc="upper left", frameon=True, framealpha=0.9,
              fontsize=6 if simple else 7)


def fig_region_map(path, simple=False):
    fig, ax = plt.subplots(figsize=(6.0, 3.4) if not simple else (5.0, 3.0))
    region_map(ax, simple)
    if not simple:
        ins = ax.inset_axes([0.09, 0.09, 0.2, 0.32])
        region_map(ins, inset=True)
    fig.tight_layout()
    fig.savefig(path)
    plt.close(fig)


def fig_margins(path):
    cs = certs()
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 2.6))
    a1.bar(range(len(cs)), [c["margin"] for c in cs], color=GREEN, edgecolor="k", lw=0.3)
    a1.set_yscale("log")
    a1.set_xticks(range(len(cs)))
    a1.set_xticklabels([c["region"] for c in cs], rotation=90, fontsize=6)
    a1.set_ylabel("smallest rational margin")
    for i, (lo, hi, r) in enumerate(TAIL):
        g = (float(F(lo)) + float(F(hi))) / 2
        if i == BALL_STRIP:
            a2.plot(g, r, "s", color=ORANGE, ms=4)
        else:
            a2.plot(g, r, "o", color=GREEN, mec="k", mew=0.3, ms=4)
    a2.set_xlabel(r"$\gamma$ (strip midpoint)")
    a2.set_ylabel(r"$R_{\rm tail}$")
    a2.set_ylim(0, 1100)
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
    fig_region_map(ROOT / "figures" / "fig1_region_map.pdf")
    fig_margins(ROOT / "figures" / "fig2_margins.pdf")
    fig_shapes(ROOT / "intro" / "figures" / "fig1_shapes.pdf")
    fig_region_map(ROOT / "intro" / "figures" / "fig2_pillars.pdf", simple=True)


if __name__ == "__main__":
    main()
