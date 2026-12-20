---
title: "Every Confocal Elliptic Ring Obeys Pólya's Bound: An Introduction to the Full Two-Parameter Proof"
description: "A plain-language companion introduction to Dirichlet Pólya's Conjecture for All Two-Dimensional Confocal Elliptic Annuli."
author: "Michaël Perreault"
date: "2026-12-20"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Every confocal elliptic ring obeys Pólya's bound"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper *Dirichlet Pólya's Conjecture for All Two-Dimensional Confocal Elliptic Annuli* explains how a seventy-year-old spectral inequality is proved across the entire two-parameter family of flat elliptic rings sharing two foci, including both the cracked focal-slit ellipse at one extreme and concentric circular rings at the other. Because every ring has a hole in the middle, these domains are doubly connected and lie outside the recent theorem of Tang and Wang for simply connected planar shapes [TW26]. We show how all possible ring eccentricities and thicknesses split with zero gaps into five regimes, how a sharp all-frequency Mathieu remainder compresses the high-frequency tail everywhere, and how an exact operator monotonicity trick closes the hardest strongly elliptic triangle on ordinary CPU hardware with self-contained zero-`libm` C99 interval certificates and a standalone Lean 4 formalization.

**Keywords.** Pólya's conjecture; Dirichlet eigenvalues; Weyl law; confocal elliptic annuli; Mathieu functions; interval arithmetic; Lean 4.

*Version 1.0.1, 2026-12-20. DOI: [doi:10.5281/zenodo.25455896](https://doi.org/10.5281/zenodo.25455896). This text is licensed under CC BY 4.0.*

# From circular washers to every confocal elliptic ring {#sec.intro}

Clamp a flat drumhead around its edge and listen to its resonant tones. Each tone corresponds to a Dirichlet eigenvalue $\lambda_j$ of the Laplacian, and for any cutoff frequency $k$ we can count how many tones lie at or below $k^2$, a number written $N_D(k; \Omega)$. More than a century ago, Hermann Weyl proved [Wey12] that for very high pitches the count grows in proportion to the drum's area $|\Omega|$:
$$N_D(k; \Omega) \approx W(k; \Omega) := \frac{|\Omega|}{4\pi}\,k^2.$$
In 1954, George Pólya conjectured [Pol54] that for a clamped (Dirichlet) drum, the actual tone count never outruns Weyl's area formula at any pitch $k \ge 0$: $N_D(k; \Omega) \le W(k; \Omega)$. Pólya proved this for shapes that tile the plane [Pol61]. After decades of partial progress, Filonov, Levitin, Polterovich, and Sher proved the conjecture for round disks [FLPS23] and for concentric circular washers (annuli) [FLPS26a], and Tang and Wang recently proved it for every simply connected planar drum (any flat shape with no hole inside) [TW26].

Once a drum has a hole, however, it is doubly connected and lies outside [TW26]. The most natural non-circular family with a hole is the family of **confocal elliptic annuli**: take two ellipses that share the exact same pair of focal points $(\pm 1, 0)$ and cut away the interior of the inner ellipse. Up to scaling, every such ring is fixed by two non-negative numbers: $\mu_1 \ge 0$, which controls how round the inner hole is, and $h = \mu_2 - \mu_1 > 0$, which controls the thickness of the ring. Figure 1 shows how the geometry evolves as $\mu_1$ increases from zero to large values.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig_intro_confocal_geometries.pdf}
\caption{Three confocal elliptic annuli normalized to outer major semi-axis $1$, illustrating the continuous geometric transition across $\mu_1 \ge 0$. (a) At $\mu_1 = 0$, the inner ellipse collapses into a clamped line-segment crack between the two foci. (b) At intermediate $\mu_1 = 0.5$, the ring is a visibly eccentric elliptic washer sharing two foci. (c) At $\mu_1 = 2.0$, both ellipses are already nearly circular, merging continuously into concentric circular annuli as $\mu_1 \to \infty$.}
\label{fig:intro-geom}
\end{figure}

<!-- audio-description
Three side-by-side diagrams of confocal elliptic annuli normalized to outer major semi-axis 1. Panel (a) shows mu_1 = 0, an ellipse with a clamped horizontal line-segment focal slit connecting (-1, 0) and (1, 0) inside it. Panel (b) shows mu_1 = 0.5, a visibly eccentric shaded elliptic ring between two confocal ellipses. Panel (c) shows mu_1 = 2.0, a nearly circular shaded washer between two almost circular confocal ellipses.
-->

In an earlier study [Per26c], we proved Pólya's bound along a single vertical line ($\mu_1 = 0.5$, $h \le 1$) and on a small patch beside it. That left almost the entire unbounded two-dimensional $(\mu_1, h)$ plane open, including the cracked focal-slit boundary $\mu_1 = 0$ and the arbitrarily thin, arbitrarily thick, and nearly circular limits. The accompanying research paper closes the entire two-parameter plane $(\mu_1, h) \in [0, \infty) \times (0, \infty)$ for all frequencies $k \ge 0$.

# Five pieces with zero gaps {#sec.five-pieces}

Why is a single proof formula not enough across all $(\mu_1, h)$? Because a paper-thin cracked ribbon behaves very differently from a thick nearly circular disk. Instead of forcing one approximation to work everywhere, the proof divides the entire half-plane $(\mu_1, h) \in [0, \infty) \times (0, \infty)$ into five explicitly certified pieces that meet with zero gaps (Figure 2):

1. **Paper-thin rings ($0 < h \le 0.15350$, all $\mu_1 \ge 0$).** Using normalized coordinates $\varepsilon_1 = e^{-2\mu_1} \in [0, 1]$, the infinitely long horizontal strip from the focal slit ($\varepsilon_1 = 1$) to the circular limit ($\varepsilon_1 = 0$) becomes compact. A unified thin-ring radial phase bound meets a frozen-potential small-frequency bound across 331 intervals covering all eccentricities at once.
2. **Very thick rings ($h \ge 5.25$, all $\mu_1 \ge 0$).** When the outer ellipse is far beyond the inner hole, the ring sits inside a slightly larger circular disk with exponentially small area difference. Refined Kusmin-Landau exponential-sum bounds show that the circular-annulus surplus absorbs this area difference for every pitch $k \ge 0$.
3. **Nearly circular rings ($\mu_1 \ge M_{\mathrm{out}}(h)$ across $0.15350 \le h < 5.25$).** Moving far to the right in $\mu_1$ makes both boundaries exponentially close to concentric circles. Per-strip Vaaler estimates and an exact law-of-sines crossing bound certify this outer closure down to $h = 0.03125$, overlapping the thin-strip boundary $h = 0.15350$ cleanly and sealing every unbounded direction of the plane, leaving only a bounded 25-step staircase region $K_{\mathrm{rem}}$ of area $15.19$.
4. **The outer compact zone ($K_{\mathrm{rem}}$ with $\mu_1 + h \ge 2$).** Rescaling every ring so its outer major semi-axis equals $1$ puts all shapes into two normalized parameters: eccentricity $\varepsilon = \mathrm{sech}^2(\mu_2)$ and inner radius $\rho = \sinh\mu_1 / \cosh\mu_2$. Shrinking $\varepsilon$ and $\rho$ enlarges the drum monotonically, so a single one-dimensional sweep in $\varepsilon$ closes all $1{,}674$ outer compact tiles without two-dimensional box splitting.
5. **The strongly elliptic core triangle ($K_{\mathrm{core}}$: $\mu_1 \ge 0$, $h \ge 0.15350$, $\mu_1 + h < 2$).** This final triangle holds the sharpest focal slits and most eccentric rings. Two new ideas close it cleanly on ordinary CPU hardware.

Figure 2 illustrates how these five regimes fit together across the entire $(\mu_1, h)$ half-plane.

\begin{figure}[H]
\centering
\includegraphics[width=0.95\linewidth]{figures/fig_intro_five_piece_map.pdf}
\caption{How five certified pieces cover every confocal elliptic ring with zero gaps in the $(\mu_1, h)$ half-plane. Paper-thin rings (piece 1, orange), very thick rings (piece 2, green), and nearly circular rings (piece 3, lavender) seal every unbounded direction, leaving a bounded staircase that splits along the dashed diagonal $\mu_1 + h = 2$ into the outer compact zone (piece 4, blue) and the strongly elliptic core triangle (piece 5, magenta).}
\label{fig:intro-map}
\end{figure}

<!-- audio-description
A simplified schematic map of the (mu_1, h) half-plane showing the five certified regimes with plain-language labels: piece 1 paper-thin rings in orange along the bottom, piece 2 very thick rings in green along the top, piece 3 nearly circular rings in lavender to the right of the descending staircase, piece 4 the outer compact zone in blue, and piece 5 the strongly elliptic core triangle in magenta separated by the dashed diagonal mu_1 + h = 2.
-->

Every boundary between adjacent pieces in Figure 2 is stitched in outward-rounded interval arithmetic (zero uncovered area), and its exact rational positions, contiguity, and seam overlaps are machine-checked in Lean 4.

# Compressing the tail and caching Mathieu eigenvalues {#sec.ideas}

Inside the bounded staircase $K_{\mathrm{rem}}$, any finite-frequency check needs an upper cutoff $K_{\mathrm{tail}}$ above which an analytic formula already guarantees Pólya's bound. Earlier angular Mathieu error estimates were restricted to high frequencies ($k \ge 120$) and carried looser constants near the separatrix, yielding much larger asymptotic thresholds near the focal slit. By combining four-parity Prüfer angle bounds at high frequency with interval Sturm counts and Gauss arithmetic-geometric-mean elliptic integrals down to $k = 0.15$, we prove a single all-frequency angular remainder $E_{\mathrm{ang}} \le 1.32$ (sharpening to $1.04084$ on rotating modes) valid for every $k > 0$. This collapses the tail threshold to $K_{\mathrm{tail}} \le 340$ everywhere on $K_{\mathrm{rem}}$ (median $24$), and keeps the rescaled core frequency $\kappa = k\cosh\mu_2$ below $656$ throughout $K_{\mathrm{core}}$.

To sweep $K_{\mathrm{core}}$ all the way to its sharpest tip $(\mu_1, h) = (0, 0.15350)$, we pair an exact inner-radius ceiling $\rho \le \sqrt{1 - \varepsilon}\cosh(0.15350) - \sinh(0.15350)$ (which drops smoothly to zero right at the focal-slit tip) with a clean operator-monotonicity observation: shifting the periodic Mathieu operator by $2q I$ turns its potential into $4q\cos^2\eta \ge 0$, which increases pointwise with $q$. By the Courant-Fischer min-max theorem, every shifted eigenvalue $s_m(q) = a_m(q) + 2q$ is nondecreasing in $q$. A rigorous lower bound computed once on a deterministic dyadic grid point $q_g \le q$ therefore remains 100% valid at $q$, giving an $87.3\%$ cache hit rate across $3{,}672$ slices and closing all $154.2$ million core cells on ordinary CPU hardware.

# Independent checks and formal verification {#sec.checks}

A computer-assisted proof is only as trustworthy as its arithmetic and its seams. All thirteen formal numerical certificates in this work are standalone C99 programs with zero linkage to the standard math library (`libm`): every square root, exponential, cosine, and elliptic integral is built from directed-rounding rational and series enclosures using only IEEE-754 addition, subtraction, multiplication, and division. Every binary is compiled without fused multiply-add instructions (`FMA = 0`) at both `-O0` (unoptimized) and `-O2` (optimized), and every single output transcript is verified byte-for-byte identical between `-O0` and `-O2`.

Two independent checks reinforce the proof. First, a separate exact Mathieu solver using tridiagonal Sturm bisection and fourth-order Runge-Kutta Prüfer integration evaluates exact Dirichlet spectra across $16$ of the hardest focal-slit, thin-bridge, corner, and seam geometries at $7$ frequencies each (`112/112` checks, up to $7{,}697$ eigenvalues per drum), finding zero violations and a minimum positive Weyl slack of $+0.343$ at the extreme focal-slit tip. Second, a standalone zero-Mathlib Lean 4 (`v4.36.0`) package formally machine-checks the algebraic area-excess inequality, the tip-vanishing envelope, Courant-Fischer monotonicity, the exact rational contiguity and seam overlaps of all 25 bands covering the half-plane, and the conditional master assembly, with zero `sorry`, standard axioms only, and independent verification by `leanchecker`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Nikolai Filonov, Michael Levitin, Iosif Polterovich and David Sher, whose proofs for Euclidean balls [FLPS23] and circular annuli [FLPS26a] led us to the radial-phase framework on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

The full proofs, bibliography, zero-`libm` C99 interval certificates, independent exact Mathieu cross-check, and standalone Lean 4 formalization are in the accompanying research paper, *Dirichlet Pólya's Conjecture for All Two-Dimensional Confocal Elliptic Annuli*.

# References {#sec.refs .unnumbered}

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26a] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Dirichlet eigenvalues of annuli", J. London Math. Soc. 113 (2026), e70425; arXiv:2505.21737. https://doi.org/10.1112/jlms.70425

[Per26c] M. Perreault, "Dirichlet Pólya's Conjecture for Continuous Families of Confocal Elliptic Annuli", Version 2.0, Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25392296

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[Wey12] H. Weyl, "Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller Differentialgleichungen", Math. Ann. 71 (1912), 441-479.
