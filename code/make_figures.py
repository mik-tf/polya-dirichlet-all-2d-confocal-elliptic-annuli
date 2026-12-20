#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for both the research manuscript
(figures/) and its plain-language companion introduction (intro/figures/).

Reads certified leaf tables and exact Mathieu cross-check results directly from
results/. All overlapping fills use alpha <= 0.28 with crisp borders drawn on top.
"""
import math
import re
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.collections import PatchCollection
from matplotlib.colors import Normalize
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results"
FIGS = ROOT / "figures"
INTRO_FIGS = ROOT / "intro" / "figures"
FIGS.mkdir(parents=True, exist_ok=True)
INTRO_FIGS.mkdir(parents=True, exist_ok=True)

# Clean serif typography matching Latin Modern / Computer Modern
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10.0,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 8.3,
    "axes.linewidth": 0.85,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# Exact 25-band stairstep envelope matching core_closure_cert.c and Lean SeamCover.lean
KREM_BANDS = [
    (0.15350, 0.1875, 7.1875),
    (0.1875,  0.25,   7.125),
    (0.25,    0.375,  6.25),
    (0.375,   0.50,   5.875),
    (0.50,    0.625,  5.50),
    (0.625,   0.75,   5.375),
    (0.75,    0.875,  5.125),
    (0.875,   1.00,   5.00),
    (1.00,    1.25,   4.625),
    (1.25,    1.50,   4.375),
    (1.50,    1.75,   4.00),
    (1.75,    2.00,   3.75),
    (2.00,    2.25,   3.4375),
    (2.25,    2.50,   3.1875),
    (2.50,    2.75,   2.9375),
    (2.75,    3.00,   2.6875),
    (3.00,    3.25,   2.4375),
    (3.25,    3.50,   2.1875),
    (3.50,    3.75,   1.875),
    (3.75,    4.00,   1.625),
    (4.00,    4.25,   1.375),
    (4.25,    4.50,   1.125),
    (4.50,    4.75,   0.875),
    (4.75,    5.00,   0.625),
    (5.00,    5.25,   0.3125),
]

H_THIN = 0.15350
H_OUT = 5.25
MU2_SPLIT = 2.00


def _stairstep_polygon(xmin=0.0):
    """Return polygon vertices for the 25-band K_rem stairstep."""
    pts = [(xmin, H_THIN)]
    for hlo, hhi, m1 in KREM_BANDS:
        pts.append((m1, hlo))
        pts.append((m1, hhi))
    pts.append((xmin, H_OUT))
    return pts


def _stairstep_right_edge():
    xs, ys = [], []
    for hlo, hhi, m1 in KREM_BANDS:
        xs.extend([m1, m1])
        ys.extend([hlo, hhi])
    return xs, ys


def _parse_ktail_leaves(path: Path):
    """Parse KTAIL lines from global_ktail.txt or core_ktail.txt."""
    pat = re.compile(
        r"KTAIL\s+\w+\s+mu1=\[([0-9.]+),([0-9.]+)\]\s+h=\[([0-9.]+),([0-9.]+)\]"
        r"\s+mu2=\[([0-9.]+),([0-9.]+)\]\s+mode=(\w+)\s+K_tail=([0-9.]+)\s+kap_hi=([0-9.]+)"
    )
    rows = []
    for ln in path.read_text(encoding="utf-8", errors="replace").splitlines():
        m = pat.search(ln)
        if m:
            rows.append({
                "m1lo": float(m.group(1)), "m1hi": float(m.group(2)),
                "hlo": float(m.group(3)), "hhi": float(m.group(4)),
                "m2lo": float(m.group(5)), "m2hi": float(m.group(6)),
                "mode": m.group(7),
                "ktail": float(m.group(8)), "kap_hi": float(m.group(9)),
            })
    return rows


def _parse_exact_crosscheck(path: Path):
    pat = re.compile(
        r"GEOM\s+(\S+)\s+mu1=([0-9.]+)\s+h=([0-9.]+)\s+mu2=([0-9.]+)\s+eps=([0-9.]+)"
        r"\s+max_N=\s*(\d+)\s+min_slack=\s*([+-]?[0-9.]+)"
    )
    rows = []
    for ln in path.read_text(encoding="utf-8", errors="replace").splitlines():
        m = pat.search(ln)
        if m:
            rows.append({
                "name": m.group(1),
                "mu1": float(m.group(2)),
                "h": float(m.group(3)),
                "mu2": float(m.group(4)),
                "eps": float(m.group(5)),
                "max_N": int(m.group(6)),
                "min_slack": float(m.group(7)),
            })
    return rows


def _find_data_file(res_name: str) -> Path:
    p = RES / res_name
    if p.is_file():
        return p
    raise FileNotFoundError(f"Missing required result file {p}")


def make_fig1_phase_atlas():
    """Main Figure 1: Full 2D (mu_1, h) phase-diagram atlas of the five certified regimes."""
    fig, ax = plt.subplots(figsize=(7.2, 4.6))
    xmax, ymax = 8.4, 6.2

    # 1. Regime 1: Global Thin Strip (0 < h <= 0.15350, all mu_1 >= 0)
    ax.add_patch(patches.Rectangle(
        (0.0, 0.0), xmax, H_THIN,
        facecolor="#d95f02", alpha=0.26, edgecolor="none", zorder=1
    ))

    # 2. Regime 2: Thick Half-Plane (h >= 5.25, all mu_1 >= 0)
    ax.add_patch(patches.Rectangle(
        (0.0, H_OUT), xmax, ymax - H_OUT,
        facecolor="#1b9e77", alpha=0.22, edgecolor="none", zorder=1
    ))

    # 3. Regime 3: Large-mu_1 Right Complement (mu_1 >= M_out(h), h in [0.15350, 5.25))
    rxs, rys = _stairstep_right_edge()
    right_poly = list(zip(rxs, rys)) + [(xmax, H_OUT), (xmax, H_THIN)]
    ax.add_patch(patches.Polygon(
        right_poly, closed=True,
        facecolor="#7570b3", alpha=0.20, edgecolor="none", zorder=1
    ))

    # 4. Regime 4: Compact Outer Region K_rem cap {mu_1 + h >= 2.00}
    outer_pts = [(0.0, MU2_SPLIT), (MU2_SPLIT - H_THIN, H_THIN)]
    for hlo, hhi, m1 in KREM_BANDS:
        outer_pts.append((m1, hlo))
        outer_pts.append((m1, hhi))
    outer_pts.append((0.0, H_OUT))
    ax.add_patch(patches.Polygon(
        outer_pts, closed=True,
        facecolor="#386cb0", alpha=0.22, edgecolor="none", zorder=2
    ))

    # 5. Regime 5: Compact Core Triangle K_core = {mu_1 >= 0, h >= 0.15350, mu_1 + h < 2.00}
    core_pts = [(0.0, H_THIN), (MU2_SPLIT - H_THIN, H_THIN), (0.0, MU2_SPLIT)]
    ax.add_patch(patches.Polygon(
        core_pts, closed=True,
        facecolor="#e7298a", alpha=0.26, edgecolor="none", zorder=2
    ))

    # Draw crisp region borders ON TOP (MT-392)
    ax.plot([0.0, xmax], [H_THIN, H_THIN], color="#b34d00", lw=1.35, zorder=4)
    ax.plot([0.0, xmax], [H_OUT, H_OUT], color="#117356", lw=1.35, zorder=4)
    ax.plot(rxs, rys, color="#4a4280", lw=1.45, zorder=5)
    ax.plot([0.0, MU2_SPLIT - H_THIN], [MU2_SPLIT, H_THIN],
            color="#a60f5b", lw=1.55, ls="--", zorder=5)

    # Precursor 1D slice mu_1 = 0.5, h in (0, 1.0] for reference
    ax.plot([0.5, 0.5], [0.0, 1.0], color="#111111", lw=2.0, zorder=6)
    ax.plot([0.5], [1.0], marker="o", ms=4.2, color="#111111", zorder=7)

    # Focal slit axis mu_1 = 0 emphasis
    ax.plot([0.0, 0.0], [0.0, ymax], color="#222222", lw=1.8, zorder=6)

    # Clear, non-colliding region labels
    ax.text(4.2, 5.72,
            r"Regime 2: Thick half-plane ($h \geq 5.25$, all $\mu_1 \geq 0$)",
            ha="center", va="center", fontsize=8.8, color="#0d543f", fontweight="bold")

    ax.text(6.65, 3.65,
            "Regime 3:\nLarge-$\\mu_1$ complement\n$\\mu_1 \\geq M_{\\mathrm{out}}(h)$\n($\\mu_1 \\to \\infty$)",
            ha="center", va="center", fontsize=8.5, color="#37306b", fontweight="bold")

    ax.text(1.85, 2.38,
            "Regime 4:\nCompact outer\n$K_{\\mathrm{rem}} \\cap \\{\\mu_1+h \\geq 2\\}$\n(1,674 leaves)",
            ha="center", va="center", fontsize=8.0, color="#1c3f6e", fontweight="bold")

    ax.annotate(
        "Regime 5: Core triangle $K_{\\mathrm{core}}$\n($\\mu_1 + h < 2$; 721 leaves)",
        xy=(0.78, 0.50), xytext=(2.12, 0.62),
        fontsize=8.0, color="#870a4a", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#870a4a", lw=1.05, shrinkA=2, shrinkB=2),
        ha="left", va="center", zorder=8,
    )

    ax.annotate(
        "Regime 1: Global thin strip\n($0 < h \\leq 0.15350$, all $\\mu_1 \\geq 0$)",
        xy=(7.45, 0.08), xytext=(6.55, 1.48),
        fontsize=8.0, color="#994000", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#994000", lw=1.05, shrinkA=2, shrinkB=2),
        ha="center", va="center", zorder=8,
    )

    ax.annotate(
        "Precursor slice\n($\\mu_1=0.5, h\\leq 1$)",
        xy=(0.52, 0.98), xytext=(1.22, 1.38),
        fontsize=7.6, color="#111111",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.9, shrinkA=2, shrinkB=3),
        ha="left", va="center", zorder=8,
    )

    ax.annotate(
        "Seam $\\mu_1 + h = 2$",
        xy=(0.82, 1.18), xytext=(0.16, 3.25),
        fontsize=7.8, color="#870a4a",
        arrowprops=dict(arrowstyle="->", color="#870a4a", lw=0.9, shrinkA=2, shrinkB=2),
        ha="left", va="center", zorder=8,
    )

    ax.annotate(
        "Focal slit ($\\mu_1 = 0$)",
        xy=(0.0, 4.68), xytext=(1.55, 4.78),
        fontsize=7.9, color="#222222",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.9, shrinkA=2, shrinkB=2),
        ha="left", va="center", zorder=8,
    )

    ax.set_xlim(-0.18, xmax)
    ax.set_ylim(0.0, ymax)
    ax.set_xlabel(r"Inner confocal coordinate $\mu_1$ (semi-axis ratio $b_1/a_1 = \tanh \mu_1$)")
    ax.set_ylabel(r"Radial thickness $h = \mu_2 - \mu_1$")
    ax.set_title(r"Gap-free five-regime closure of the full $(\mu_1, h)$ half-plane", pad=8)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(True, ls=":", lw=0.45, color="#888888", alpha=0.45, zorder=0)

    fig.tight_layout()
    out = FIGS / "fig1_2d_phase_atlas.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out)


def make_fig2_ktail_and_core_profile():
    """Main Figure 2: Global K_tail <= 340 map across K_rem and core kappa_hi(eps) envelope."""
    gkt_path = _find_data_file("global_ktail.txt")
    ckt_path = _find_data_file("core_ktail.txt")
    gleaves = _parse_ktail_leaves(gkt_path)
    cleaves = _parse_ktail_leaves(ckt_path)
    assert len(gleaves) == 1996, f"Expected 1996 global leaves, got {len(gleaves)}"
    assert len(cleaves) == 721, f"Expected 721 core leaves, got {len(cleaves)}"

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.65), gridspec_kw={"width_ratios": [1.18, 1.0]})

    # Panel A: 1,996 certified leaves colored by K_tail
    rects = []
    vals = []
    for r in gleaves:
        rects.append(patches.Rectangle((r["m1lo"], r["hlo"]), r["m1hi"] - r["m1lo"], r["hhi"] - r["hlo"]))
        vals.append(r["ktail"])
    pc = PatchCollection(rects, cmap="viridis", norm=Normalize(vmin=0, vmax=340),
                         edgecolor="none", alpha=0.88, zorder=2)
    pc.set_array(np.array(vals))
    ax1.add_collection(pc)

    # Borders on top
    rxs, rys = _stairstep_right_edge()
    ax1.plot(rxs, rys, color="#111111", lw=1.1, zorder=4)
    ax1.plot([0.0, MU2_SPLIT - H_THIN], [MU2_SPLIT, H_THIN], color="#e7298a", lw=1.35, ls="--", zorder=5)
    ax1.axhline(H_THIN, color="#b34d00", lw=1.0, zorder=4)

    cbar = fig.colorbar(pc, ax=ax1, pad=0.025, fraction=0.048)
    cbar.set_label(r"Certified $K_{\mathrm{tail}}(\mu_1, h)$", fontsize=8.8)
    cbar.set_ticks([0, 80, 160, 240, 340])

    ax1.annotate(
        r"$\mu_1 + h = 2$",
        xy=(1.15, 0.85), xytext=(2.85, 2.35),
        fontsize=8.0, color="#870a4a", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#a60f5b", lw=0.7, alpha=0.95),
        arrowprops=dict(arrowstyle="->", color="#e7298a", lw=1.1, shrinkA=2, shrinkB=2),
        zorder=6,
    )
    ax1.text(3.75, 4.55,
             "1,996 leaves\nmedian = 24\nmax = 340",
             fontsize=8.0, color="#111111",
             bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#666666", alpha=0.90),
             ha="left", va="top", zorder=6)

    ax1.set_xlim(0.0, 7.35)
    ax1.set_ylim(0.0, 5.40)
    ax1.set_xlabel(r"Inner coordinate $\mu_1$")
    ax1.set_ylabel(r"Thickness $h = \mu_2 - \mu_1$")
    ax1.set_title(r"(a) Certified $K_{\mathrm{tail}} \leq 340$ on $K_{\mathrm{rem}}$", pad=6)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.grid(True, ls=":", lw=0.45, color="#888888", alpha=0.45, zorder=0)

    # Panel B: Core K_core wavenumber cap vs certified leaf kap_hi(eps)
    # Build exact bin-wise max of kap_hi over eps = sech^2(mu_2)
    cap_bands = [
        (0.07060, 0.10000, 590.0),
        (0.10000, 0.11500, 630.0),
        (0.11500, 0.14500, 660.0),
        (0.14500, 0.16500, 590.0),
        (0.16500, 0.22000, 525.0),
        (0.22000, 0.32000, 500.0),
        (0.32000, 0.62000, 475.0),
        (0.62000, 0.92000, 445.0),
        (0.92000, 0.96000, 385.0),
        (0.96000, 0.97682, 300.0),
    ]
    cap_x, cap_y = [], []
    leaf_x, leaf_y = [], []
    for ea, eb, cap in cap_bands:
        cap_x.extend([ea, eb])
        cap_y.extend([cap, cap])
        # Max certified kap_le2 overlapping [ea, eb]
        mval = 0.0
        for r in cleaves:
            m2h = min(r["m2hi"], 2.0)
            elo = 1.0 / (math.cosh(m2h) ** 2)
            ehi = 1.0 / (math.cosh(r["m2lo"]) ** 2)
            if ehi >= ea and elo <= eb:
                kap_eff = r["ktail"] * math.cosh(m2h)
                if kap_eff > mval:
                    mval = kap_eff
        leaf_x.extend([ea, eb])
        leaf_y.extend([mval, mval])

    ax2.fill_between(cap_x, 0.0, cap_y, color="#386cb0", alpha=0.16, zorder=1, label=r"Closed 1D $(\varepsilon,\kappa)$ slice cap")
    ax2.plot(cap_x, cap_y, color="#1c3f6e", lw=1.45, zorder=4)
    ax2.fill_between(leaf_x, 0.0, leaf_y, color="#e7298a", alpha=0.22, zorder=2, label=r"Max leaf $\kappa_{\mathrm{hi}}$ (721 leaves)")
    ax2.plot(leaf_x, leaf_y, color="#a60f5b", lw=1.35, ls="--", zorder=5)

    sech2_2 = 1.0 / (math.cosh(2.0) ** 2)
    sech2_tip = 1.0 / (math.cosh(H_THIN) ** 2)
    ax2.axvline(sech2_2, color="#4a4280", lw=1.0, ls=":", zorder=3)
    ax2.axvline(sech2_tip, color="#b34d00", lw=1.0, ls=":", zorder=3)

    ax2.annotate(
        r"Peak $655.94 < 660$",
        xy=(0.130, 656.0), xytext=(0.24, 595.0),
        fontsize=8.0, color="#870a4a", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#870a4a", lw=0.95, shrinkA=2, shrinkB=2),
        va="center", zorder=6,
    )
    ax2.annotate(
        r"Seam $\mu_2 = 2$",
        xy=(sech2_2, 165.0), xytext=(0.21, 145.0),
        fontsize=7.8, color="#37306b",
        arrowprops=dict(arrowstyle="->", color="#37306b", lw=0.9, shrinkA=2, shrinkB=2),
        va="center", zorder=6,
    )
    ax2.annotate(
        r"Tip $\mu_2 = 0.1535$",
        xy=(sech2_tip, 195.0), xytext=(0.56, 200.0),
        fontsize=7.8, color="#994000",
        arrowprops=dict(arrowstyle="->", color="#994000", lw=0.9, shrinkA=2, shrinkB=2),
        va="center", zorder=6,
    )

    ax2.set_xlim(0.02, 1.02)
    ax2.set_ylim(0.0, 795.0)
    ax2.set_xlabel(r"Normalized eccentricity $\varepsilon = \operatorname{sech}^2(\mu_2)$")
    ax2.set_ylabel(r"Rescaled wavenumber $\kappa = k\cosh\mu_2$")
    ax2.set_title(r"(b) Core closure cap vs. leaf $\kappa_{\mathrm{hi}}(\varepsilon)$", pad=6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#bbbbbb", fontsize=7.6)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.grid(True, ls=":", lw=0.45, color="#888888", alpha=0.45, zorder=0)

    fig.tight_layout(w_pad=1.6)
    out = FIGS / "fig2_ktail_and_core_profile.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out)


def make_fig3_exact_crosscheck():
    """Main Figure 3: Independent exact Mathieu RK4/Sturm cross-check across 16 K_core geometries."""
    xc_path = _find_data_file("exact_mathieu_crosscheck.txt")
    rows = _parse_exact_crosscheck(xc_path)
    assert len(rows) == 16, f"Expected 16 geometries, got {len(rows)}"

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 3.85), gridspec_kw={"width_ratios": [1.0, 1.25]})

    # Panel A: Positions inside K_core colored by min_slack
    tri = [(0.0, H_THIN), (MU2_SPLIT - H_THIN, H_THIN), (0.0, MU2_SPLIT)]
    ax1.add_patch(patches.Polygon(tri, closed=True, facecolor="#e7298a", alpha=0.14, edgecolor="none", zorder=1))
    ax1.plot([0.0, MU2_SPLIT - H_THIN, 0.0, 0.0], [H_THIN, H_THIN, MU2_SPLIT, H_THIN],
             color="#870a4a", lw=1.25, zorder=2)

    m1s = np.array([r["mu1"] for r in rows])
    hs = np.array([r["h"] for r in rows])
    slacks = np.array([r["min_slack"] for r in rows])

    sc = ax1.scatter(m1s, hs, c=slacks, cmap="plasma", s=46, edgecolors="#111111", linewidths=0.7,
                     vmin=0.0, vmax=2.3, zorder=5)

    # Selective non-colliding callouts
    by_name = {r["name"]: r for r in rows}
    ax1.annotate(
        f"Tip slit $(0, 0.1535)$\nslack $+{by_name['tip_slit_01535']['min_slack']:.3f}$",
        xy=(0.0, 0.1535), xytext=(0.45, 0.34),
        fontsize=7.6, color="#111111",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.85, shrinkA=2, shrinkB=3),
        ha="left", va="center", zorder=7,
    )
    ax1.annotate(
        r"Peak-$\kappa$ corner",
        xy=(1.535, 0.155), xytext=(1.32, 0.72),
        fontsize=7.6, color="#111111",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.85, shrinkA=2, shrinkB=3),
        ha="left", va="center", zorder=7,
    )
    ax1.annotate(
        f"Slit $h = 1.99$\nslack $+{by_name['slit_h199']['min_slack']:.3f}$",
        xy=(0.0, 1.99), xytext=(0.48, 1.88),
        fontsize=7.6, color="#111111",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.85, shrinkA=2, shrinkB=3),
        ha="left", va="center", zorder=7,
    )
    ax1.annotate(
        r"Seam $(1.00, 0.99)$",
        xy=(1.00, 0.99), xytext=(1.15, 1.32),
        fontsize=7.6, color="#111111",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.85, shrinkA=2, shrinkB=3),
        ha="left", va="center", zorder=7,
    )

    ax1.set_xlim(-0.10, 2.02)
    ax1.set_ylim(0.0, 2.15)
    ax1.set_xlabel(r"Inner coordinate $\mu_1$")
    ax1.set_ylabel(r"Thickness $h = \mu_2 - \mu_1$")
    ax1.set_title(r"(a) 16 test geometries in $K_{\mathrm{core}}$", pad=6)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.grid(True, ls=":", lw=0.45, color="#888888", alpha=0.45, zorder=0)

    # Panel B: Horizontal bar chart of min_slack (W - N_D) across all 16 geometries
    sorted_rows = sorted(rows, key=lambda r: r["min_slack"])
    labels = [f"({r['mu1']:.2f}, {r['h']:.4f})" if r['h'] < 0.16 else f"({r['mu1']:.2f}, {r['h']:.2f})"
              for r in sorted_rows]
    # Disambiguate tip and near-tip nicely
    pretty_map = {
        "tip_slit_01535": "Slit (0.00, 0.1535)",
        "near_tip_001_016": "Near-tip (0.01, 0.16)",
        "thin_mu05_h01535": "Thin (0.50, 0.1535)",
        "core_corner_02_02": "Core (0.20, 0.20)",
        "thin_mu10_h01535": "Thin (1.00, 0.1535)",
        "slit_h025": "Slit (0.00, 0.25)",
        "worst_kap_corner": r"Peak-$\kappa$ (1.535, 0.155)",
        "seam_thin_mu184": "Seam (1.84, 0.155)",
        "slit_h050": "Slit (0.00, 0.50)",
        "core_mid_05_05": "Core (0.50, 0.50)",
        "core_mid_12_05": "Core (1.20, 0.50)",
        "core_mid_08_08": "Core (0.80, 0.80)",
        "slit_h100": "Slit (0.00, 1.00)",
        "seam_mid_mu10_h099": "Seam (1.00, 0.99)",
        "slit_h150": "Slit (0.00, 1.50)",
        "slit_h199": "Slit (0.00, 1.99)",
    }
    ylabels = [pretty_map.get(r["name"], r["name"]) for r in sorted_rows]
    svals = [r["min_slack"] for r in sorted_rows]
    y_pos = np.arange(len(sorted_rows))
    colors = plt.cm.plasma(np.clip(np.array(svals) / 2.3, 0.0, 1.0))

    bars = ax2.barh(y_pos, svals, height=0.72, color=colors, edgecolor="#222222", linewidth=0.55, alpha=0.88, zorder=3)
    ax2.axvline(0.0, color="#111111", lw=1.0, zorder=4)
    for y, v in zip(y_pos, svals):
        ax2.text(v + 0.04, y, f"+{v:.3f}", va="center", ha="left", fontsize=7.2, color="#111111")

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(ylabels, fontsize=7.5)
    ax2.set_xlim(0.0, 2.58)
    ax2.set_xlabel(r"Minimum exact Weyl slack $\min_{\kappa}(W - N_D)$")
    ax2.set_title(r"(b) Exact Mathieu slack (112/112 checks, 0 violations)", pad=6)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.grid(True, axis="x", ls=":", lw=0.45, color="#888888", alpha=0.45, zorder=0)

    fig.tight_layout(w_pad=1.5)
    out = FIGS / "fig3_exact_mathieu_crosscheck.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out)


def make_intro_fig1_geometries():
    """Intro Figure 1: Three physical confocal elliptic annuli from focal slit to near-circle."""
    fig, axes = plt.subplots(1, 3, figsize=(7.5, 2.65))
    theta = np.linspace(0.0, 2.0 * np.pi, 400)
    configs = [
        (0.0, 0.50, r"(a) Focal slit ($\mu_1 = 0, \mu_2 = 0.5$)", "#e7298a"),
        (0.50, 1.00, r"(b) Elliptic ring ($\mu_1 = 0.5, \mu_2 = 1.0$)", "#386cb0"),
        (2.00, 2.50, r"(c) Near-circular ($\mu_1 = 2.0, \mu_2 = 2.5$)", "#1b9e77"),
    ]
    for ax, (m1, m2, title, col) in zip(axes, configs):
        a2, b2 = math.cosh(m2), math.sinh(m2)
        a1, b1 = math.cosh(m1), math.sinh(m1)
        scale = 1.0 / a2  # normalize outer major semi-axis to 1
        x2, y2 = scale * a2 * np.cos(theta), scale * b2 * np.sin(theta)
        ax.fill(x2, y2, color=col, alpha=0.22, zorder=1)
        ax.plot(x2, y2, color=col, lw=1.5, zorder=3)

        if m1 > 0.0:
            x1, y1 = scale * a1 * np.cos(theta), scale * b1 * np.sin(theta)
            ax.fill(x1, y1, color="white", alpha=1.0, zorder=2)
            ax.plot(x1, y1, color="#222222", lw=1.3, zorder=4)
        else:
            ax.plot([-scale, scale], [0.0, 0.0], color="#222222", lw=2.3, zorder=4)

        # Shared foci +/- 1 (scaled)
        ax.plot([-scale, scale], [0.0, 0.0], "o", color="#111111", ms=3.5, zorder=5)
        ax.set_aspect("equal")
        ax.set_xlim(-1.18, 1.18)
        ax.set_ylim(-1.18, 1.18)
        ax.set_xticks([])
        ax.set_yticks([])
        ax.set_title(title, fontsize=8.8, pad=5)
        for sp in ax.spines.values():
            sp.set_visible(False)

    axes[0].annotate(
        "clamped slit",
        xy=(0.0, -0.02), xytext=(0.0, -0.78),
        fontsize=7.6, color="#222222", ha="center", va="top",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.85, shrinkA=2, shrinkB=3),
        zorder=6,
    )
    axes[1].annotate(
        "shared foci",
        xy=(1.0 / math.cosh(1.0), -0.03), xytext=(0.40, -0.95),
        fontsize=7.6, color="#222222", ha="center", va="top",
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.85, shrinkA=2, shrinkB=3),
        zorder=6,
    )
    axes[2].annotate(
        "nearly round",
        xy=(0.72, 0.68), xytext=(0.0, -1.04),
        fontsize=7.6, color="#0d543f", ha="center", va="top",
        zorder=6,
    )

    fig.tight_layout(w_pad=0.8)
    out = INTRO_FIGS / "fig_intro_confocal_geometries.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out)


def make_intro_fig2_five_piece_map():
    """Intro Figure 2: Clean, accessible map of how the five pieces cover all shapes."""
    fig, ax = plt.subplots(figsize=(6.8, 4.1))
    xmax, ymax = 8.2, 6.1

    # Translucent fills
    ax.add_patch(patches.Rectangle((0.0, 0.0), xmax, H_THIN, fc="#d95f02", alpha=0.25, ec="none", zorder=1))
    ax.add_patch(patches.Rectangle((0.0, H_OUT), xmax, ymax - H_OUT, fc="#1b9e77", alpha=0.22, ec="none", zorder=1))

    rxs, rys = _stairstep_right_edge()
    ax.add_patch(patches.Polygon(list(zip(rxs, rys)) + [(xmax, H_OUT), (xmax, H_THIN)],
                                 closed=True, fc="#7570b3", alpha=0.20, ec="none", zorder=1))

    outer_pts = [(0.0, MU2_SPLIT), (MU2_SPLIT - H_THIN, H_THIN)]
    for hlo, hhi, m1 in KREM_BANDS:
        outer_pts.extend([(m1, hlo), (m1, hhi)])
    outer_pts.append((0.0, H_OUT))
    ax.add_patch(patches.Polygon(outer_pts, closed=True, fc="#386cb0", alpha=0.22, ec="none", zorder=2))

    ax.add_patch(patches.Polygon([(0.0, H_THIN), (MU2_SPLIT - H_THIN, H_THIN), (0.0, MU2_SPLIT)],
                                 closed=True, fc="#e7298a", alpha=0.26, ec="none", zorder=2))

    # Crisp borders on top
    ax.plot([0.0, xmax], [H_THIN, H_THIN], color="#b34d00", lw=1.3, zorder=4)
    ax.plot([0.0, xmax], [H_OUT, H_OUT], color="#117356", lw=1.3, zorder=4)
    ax.plot(rxs, rys, color="#4a4280", lw=1.4, zorder=5)
    ax.plot([0.0, MU2_SPLIT - H_THIN], [MU2_SPLIT, H_THIN], color="#a60f5b", lw=1.5, ls="--", zorder=5)
    ax.plot([0.0, 0.0], [0.0, ymax], color="#222222", lw=1.7, zorder=6)

    ax.text(4.1, 5.66, "2. Very thick rings (disk-like)", ha="center", va="center",
            fontsize=9.0, color="#0d543f", fontweight="bold")
    ax.text(6.55, 3.45, "3. Nearly circular\nrings (far right)", ha="center", va="center",
            fontsize=8.8, color="#37306b", fontweight="bold")
    ax.text(1.42, 2.48, "4. Outer compact\nzone (close to\nround rings)", ha="center", va="center",
            fontsize=8.4, color="#1c3f6e", fontweight="bold")

    ax.annotate(
        "5. Core triangle\n(strongly elliptic rings & slits)",
        xy=(0.72, 0.52), xytext=(2.05, 0.62),
        fontsize=8.3, color="#870a4a", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#870a4a", lw=1.1, shrinkA=2, shrinkB=2),
        ha="left", va="center", zorder=8,
    )
    ax.annotate(
        "1. Paper-thin rings\n(all eccentricities)",
        xy=(7.35, 0.08), xytext=(6.45, 1.45),
        fontsize=8.3, color="#994000", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#994000", lw=1.05, shrinkA=2, shrinkB=2),
        ha="center", va="center", zorder=8,
    )

    ax.set_xlim(-0.15, xmax)
    ax.set_ylim(0.0, ymax)
    ax.set_xlabel(r"How round the inner hole is ($\mu_1 = 0$: slit; large $\mu_1$: round)")
    ax.set_ylabel(r"Ring thickness ($h = \mu_2 - \mu_1$)")
    ax.set_title("Five certified pieces cover every confocal elliptic ring with zero gaps", pad=8)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(True, ls=":", lw=0.45, color="#888888", alpha=0.45, zorder=0)

    fig.tight_layout()
    out = INTRO_FIGS / "fig_intro_five_piece_map.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Wrote", out)


def main():
    make_fig1_phase_atlas()
    make_fig2_ktail_and_core_profile()
    make_fig3_exact_crosscheck()
    make_intro_fig1_geometries()
    make_intro_fig2_five_piece_map()


if __name__ == "__main__":
    main()
