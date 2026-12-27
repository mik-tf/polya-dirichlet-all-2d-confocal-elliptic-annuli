---
title: "Dirichlet Pólya's Conjecture for All Two-Dimensional Confocal Elliptic Annuli"
description: "Unconditional all-frequency proof of Dirichlet Pólya's conjecture across the entire two-parameter family of all two-dimensional confocal elliptic annuli (including degenerate focal-slit and circular-annulus limits), backed by zero-libm hardware-directed-rounding C99 interval certificates (-O0 == -O2, 0 FMA) and a standalone zero-Mathlib Lean 4 formalization."
author: "Michaël Perreault"
date: "2026-12-27"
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
header_title: "Dirichlet Pólya for all confocal elliptic annuli"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We prove Pólya's conjecture for the Dirichlet Laplacian across the entire two-parameter family of all two-dimensional confocal elliptic annuli $\Omega(\mu_1, \mu_2) := \{(\cosh\mu\cos\eta, \sinh\mu\sin\eta) : \mu_1 < \mu < \mu_2,\ \eta \in [0, 2\pi)\}$, covering every $\mu_1 \in [0, \infty)$ (including the degenerate focal-slit domain $\mu_1 = 0$ and the circular-annulus limit $\mu_1 \to \infty$), every radial thickness $h = \mu_2 - \mu_1 \in (0, \infty)$, and every wavenumber $k \ge 0$:
$$N_D\bigl(k; \Omega(\mu_1, \mu_1 + h)\bigr) \le \frac{\mathrm{Area}(\Omega(\mu_1, \mu_1 + h))}{4\pi}\,k^2 = \frac{\sinh(2(\mu_1 + h)) - \sinh(2\mu_1)}{8}\,k^2.$$
Doubly connected confocal annuli lie outside the simply connected planar theorem of Tang and Wang [TW26], while concentric circular annuli [FLPS26a] occupy only the limit $\mu_1 \to \infty$. Extending our precursor study [Per26c] to the full unbounded half-plane $[0, \infty) \times (0, \infty)$, we partition parameter space with zero gaps into five certified regimes: a uniform thin strip ($0 < h \le 0.15350$), a thick half-plane ($h \ge 5.25$), a large-$\mu_1$ complement ($\mu_1 \ge M_{\mathrm{out}}(h)$), an outer compact zone ($\mu_2 \ge 2.00$), and a strongly elliptic core triangle ($K_{\mathrm{core}} = \{\mu_1 \ge 0,\ h \ge 0.15350,\ \mu_1 + h < 2.00\}$). A global all-frequency angular Mathieu bound ($E_{\mathrm{ang}} \le 1.32$, $E_{\mathrm{rot}} \le 1.04084$) compresses the tail threshold to $K_{\mathrm{tail}} \le 340$ everywhere on the compact remainder, and Courant-Fischer monotonicity of the shifted Mathieu spectrum $s_m(q) = a_m(q) + 2q$ paired with an exact tip-vanishing inner-radius envelope closes $K_{\mathrm{core}}$ in one-dimensional $(\varepsilon, \kappa)$ slices. All thirteen formal numerical certificates are standalone zero-`libm` C99 programs (`FMA = 0`, `-O0 == -O2` byte-identical), corroborated by an independent exact Mathieu cross-check (`112/112`, `0` violations) and a standalone zero-Mathlib Lean 4 (`v4.36.0`) formalization (`0 sorry`, `leanchecker` exit `0`).

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; Weyl law; confocal elliptic annuli; Mathieu functions; Prüfer angle; Courant-Fischer monotonicity; interval arithmetic; Lean 4.

*Version 1.1, 2026-12-27. DOI: [doi:10.5281/zenodo.25455896](https://doi.org/10.5281/zenodo.25455896). This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction and Main Results {#sec.intro}

Let $\Omega \subset \mathbb{R}^2$ be a bounded open planar domain with area $|\Omega|$, and let $0 < \lambda_1(\Omega) \le \lambda_2(\Omega) \le \cdots \to +\infty$ denote the eigenvalues of the Dirichlet Laplacian $-\Delta_\Omega^D$ on $L^2(\Omega)$, counted with multiplicity. For any wavenumber $k \ge 0$, define the eigenvalue counting function and leading two-dimensional Weyl area term by
$$N_D(k; \Omega) := \#\bigl\{j \ge 1 : \lambda_j(\Omega) \le k^2\bigr\}, \qquad W(k; \Omega) := \frac{|\Omega|}{4\pi}\,k^2.$$
Weyl's law [Wey12] asserts that $N_D(k; \Omega) / W(k; \Omega) \to 1$ as $k \to \infty$, and Pólya conjectured in 1954 [Pol54] that $N_D(k; \Omega) \le W(k; \Omega)$ holds for every bounded domain $\Omega \subset \mathbb{R}^2$ and every $k \ge 0$. Pólya proved the conjecture for plane-tiling domains [Pol61], and subsequent milestones established it for product domains [Lap97], Euclidean disks and balls [FLPS23], concentric circular annuli [FLPS26a], radially symmetric spherical shells and Aharonov-Bohm annuli [Li26], and recently all simply connected planar domains [TW26]. Flux-averaged bounds on multiply connected planar domains have also been investigated in unrefereed preprints [WP26], while pointwise all-$k$ verification for general non-circular doubly connected domains has remained open.

In elliptic coordinates $(x, y) = (c\cosh\mu\cos\eta, c\sinh\mu\sin\eta)$ with focal half-distance $c > 0$, scale invariance of the dimensionless inequality $N_D(k; c\Omega) = N_D(ck; \Omega) \le W(ck; \Omega) = W(k; c\Omega)$ lets us normalize $c = 1$ without loss of generality. Every two-dimensional confocal elliptic annulus is then determined up to rigid motion and dilation by two real parameters, an inner confocal coordinate $\mu_1 \in [0, \infty)$ and a radial thickness $h = \mu_2 - \mu_1 \in (0, \infty)$, via
$$\Omega(\mu_1, \mu_2) := \bigl\{(\cosh\mu\cos\eta, \sinh\mu\sin\eta) : \mu_1 < \mu < \mu_2,\ \eta \in [0, 2\pi)\bigr\}, \qquad \mu_2 = \mu_1 + h.$$
The boundary of $\Omega(\mu_1, \mu_2)$ consists of two confocal ellipses sharing foci $(\pm 1, 0)$, with outer semi-axes $(\cosh\mu_2, \sinh\mu_2)$ and inner semi-axes $(\cosh\mu_1, \sinh\mu_1)$. Two extremal boundaries of this two-parameter family are included in our scope:

- At $\mu_1 = 0$, the inner ellipse collapses to the closed focal line segment $[-1, 1] \times \{0\}$, producing the **focal-slit elliptic domain** $\Omega(0, h) = E(h) \setminus ([-1, 1] \times \{0\})$, where $E(h)$ is the open ellipse of semi-axes $(\cosh h, \sinh h)$. Despite being topologically equivalent to a punctured disk with a clamped crack, $\Omega(0, h)$ is not simply connected and lies outside the simply connected theorem of [TW26].
- As $\mu_1 \to \infty$ at fixed $h > 0$, both semi-axis ratios $\tanh\mu_1$ and $\tanh(\mu_1 + h)$ approach $1$, and rescaling by $e^{-\mu_2}$ recovers the concentric circular annulus of inner-to-outer radius ratio $\rho = e^{-h} \in (0, 1)$ treated in [FLPS26a].

Using the Jacobian $J(\mu, \eta) = \sinh^2\mu + \sin^2\eta = \frac{1}{2}(\cosh 2\mu - \cos 2\eta)$, the area of $\Omega(\mu_1, \mu_2)$ is
$$|\Omega(\mu_1, \mu_2)| = \int_{\mu_1}^{\mu_2} \int_0^{2\pi} \frac{\cosh 2\mu - \cos 2\eta}{2}\,d\eta\,d\mu = \frac{\pi}{2}\bigl(\sinh(2\mu_2) - \sinh(2\mu_1)\bigr),$$
so the Weyl leading term takes the closed form
$$W\bigl(k; \Omega(\mu_1, \mu_2)\bigr) = \frac{\sinh(2\mu_2) - \sinh(2\mu_1)}{8}\,k^2.$$

Our precursor work [Per26c] proved Dirichlet Pólya's conjecture on the one-dimensional slice $\mu_1 = 0.5$, $h \in (0, 1]$ and on a small open two-dimensional neighborhood around $(\mu_1, h) = (0.5, 1.0)$. The present paper resolves the entire two-parameter half-plane $[0, \infty) \times (0, \infty)$ unconditionally for all frequencies $k \ge 0$.

```{=latex}
\begin{theorem}[Full-2D Dirichlet Pólya for All Confocal Elliptic Annuli]\label{thm:main}
```

*For every inner confocal coordinate $\mu_1 \in [0, \infty)$ (including the degenerate focal-slit domain $\mu_1 = 0$), every radial thickness $h = \mu_2 - \mu_1 \in (0, \infty)$, and every wavenumber $k \ge 0$, the Dirichlet Laplacian eigenvalue counting function of the confocal elliptic annulus $\Omega(\mu_1, \mu_1 + h)$ satisfies*
$$N_D\bigl(k; \Omega(\mu_1, \mu_1 + h)\bigr) \le \frac{\mathrm{Area}(\Omega(\mu_1, \mu_1 + h))}{4\pi}\,k^2 = \frac{\sinh(2(\mu_1 + h)) - \sinh(2\mu_1)}{8}\,k^2.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

By scale invariance, Theorem 1 holds for every two-dimensional confocal elliptic annulus of any focal half-distance $c > 0$. Because the focal-slit boundary $\mu_1 = 0$ is included and the circular-annulus limit $\mu_1 \to \infty$ is recovered continuously from Regime 3, Theorem 1 establishes Dirichlet Pólya's inequality across the complete two-parameter moduli space of confocal elliptic annuli without exception.

## Five-Regime Partition of Parameter Space {#sec.overview}

The central obstacle in passing from a single slice to the entire half-plane $(\mu_1, h) \in [0, \infty) \times (0, \infty)$ is the coexistence of four qualitatively different asymptotic degenerations: the thin-ring limit $h \to 0^+$ across all eccentricities $\mu_1 \ge 0$, the thick disk-like limit $h \to \infty$, the circular-annulus limit $\mu_1 \to \infty$ at arbitrary fixed $h > 0$, and the strongly eccentric focal-slit corner $(\mu_1, h) \to (0, 0^+)$ where the Mathieu separatrix and radial inner turning point coalesce. We resolve all four degenerations and the entire bounded interior by partitioning $[0, \infty) \times (0, \infty)$ into five explicitly certified, overlapping or exactly touching regimes, summarized in Table 1 and displayed in Figure 1.

| Regime | Domain in $(\mu_1, h)$ | Primary Analytic Mechanism | Certified Scale |
|------------------|------------------------|----------------------------------|--------------------------|
| 1. Thin strip | $0 < h \le h_{\mathrm{thin}}$, $\mu_1 \ge 0$ | Row-dependent Prüfer, concave sawtooth, $D_1(x)$ floor | 4,361 offset boxes; 331 $\mu_1$-boxes |
| 2. Thick half-plane | $h \ge 5.25$, $\mu_1 \ge 0$ | Circular inclusion, nonuniform Kusmin-Landau ($\delta_r = 1.4253$) | $H_{\mathrm{out}} = 5.25$, $\kappa_{\mathrm{tail}} \le 18{,}654$ |
| 3. Large-$\mu_1$ | $h \in [h_{\mathrm{thin}}, 5.25)$, $\mu_1 \ge M_{\mathrm{out}}(h)$ | Per-strip Vaaler, exact $u_0$ crossing ($\delta_r^D = 1.2695$) | 8,216 count blocks; 48 stairstep rows |
| 4. Compact outer | $K_{\mathrm{rem}}$, $\mu_1 + h \ge 2.00$ | 1D $(\varepsilon, \kappa)$ confocal-to-circular, $K_{\mathrm{tail}} \le 340$ | 1,674 leaves; 168.5M cells; ratio $\le 0.8131$ |
| 5. Core triangle | $K_{\mathrm{core}}$: $h \ge h_{\mathrm{thin}}$, $\mu_1 + h < 2$ | Exact $\rho_{\max}(\varepsilon)$ envelope, Courant-Fischer `Q_GRID` | 721 leaves; 3,672 slices; 154.2M cells |

: Summary of the five certified regimes partitioning the entire confocal elliptic annulus half-plane $(\mu_1, h) \in [0, \infty) \times (0, \infty)$, with $h_{\mathrm{thin}} \approx 0.15350$.

Figure 1 visualizes the geometry of this five-regime partition across the $(\mu_1, h)$ half-plane. Every seam in Figure 1 is stitched in outward-rounded zero-`libm` interval arithmetic (`UNCOVERED_AREA = 0.000000`), and the exact rational positions, contiguity, monotonicity, and strict overlaps of every seam are machine-checked in Lean 4; the five analytic and interval regime inequalities enter the Lean assembly as explicit hypotheses discharged by Sections 2 through 6 and the C99 certificates.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig1_2d_phase_atlas.pdf}
\caption{Gap-free five-regime partition of the two-parameter confocal annulus half-plane $(\mu_1, h) \in [0, \infty) \times (0, \infty)$. Regime 1 (orange) closes the uniform thin strip $0 < h \le 0.15350$ for all $\mu_1 \ge 0$; Regime 2 (green) closes the thick half-plane $h \ge 5.25$ for all $\mu_1 \ge 0$; Regime 3 (lavender) closes the large-$\mu_1$ complement $\mu_1 \ge M_{\mathrm{out}}(h)$ across the 25-band stairstep boundary; Regime 4 (blue) closes the outer compact region $K_{\mathrm{rem}} \cap \{\mu_1 + h \ge 2\}$; and Regime 5 (magenta) closes the final compact core triangle $K_{\mathrm{core}} = \{\mu_1 \ge 0,\ h \ge 0.15350,\ \mu_1 + h < 2\}$. The vertical black segment at $\mu_1 = 0.5, h \le 1$ indicates the precursor slice of [Per26c].}
\label{fig:atlas}
\end{figure}

<!-- audio-description
A two-dimensional phase-diagram plot with horizontal axis mu_1 from 0 to 8.2 and vertical axis h from 0 to 6.0. Five colored regions partition the entire positive quadrant without gaps: a thin orange horizontal band along the bottom for h <= 0.15350 (Regime 1), a green horizontal band along the top for h >= 5.25 (Regime 2), a lavender region on the right beyond a 25-step descending staircase boundary M_out(h) (Regime 3), a blue outer compact region to the right of the dashed diagonal line mu_1 + h = 2 (Regime 4), and a magenta right triangle K_core in the lower-left corner bounded by mu_1 >= 0, h >= 0.15350, and mu_1 + h < 2 (Regime 5). A short vertical black line segment at mu_1 = 0.5 up to h = 1 marks the earlier single-slice result.
-->

**Scope and Verification Architecture.** To maintain complete transparency between written analysis, interval computation, and formal proof checking, the verification is organized into three layers:

1. **Analytic derivations (Sections 2 through 6):** Separation of variables, Prüfer angle ODE reductions, WKB/Langer/Weber/Airy error bounds, elliptic-to-circular inclusion inequalities, exact inner-radius envelopes, and Courant-Fischer monotonicity of shifted Mathieu eigenvalues are proved explicitly in this manuscript.
2. **Zero-`libm` C99 interval certificates (`code/`):** All thirteen formal numerical certificates are written in standalone C99 with zero linkage to `libm` (`NEEDED: libc.so.6` only), compiled at both `-O0` and `-O2` with `-ffp-contract=off -frounding-math -fno-fast-math -mno-fma`, verified by disassembly to contain `0` fused multiply-add (FMA) instructions, and confirmed byte-identical between `-O0` and `-O2`. Every elementary transcendental is computed via outward-rounded rational or Taylor/AGM enclosures built solely from IEEE-754 `+`, `-`, `*`, `/`. An independent fourteenth program (`exact_mathieu_crosscheck.c`) verifies exact Mathieu Dirichlet counts via Sturm bisection and fourth-order Runge-Kutta Prüfer integration across 16 extreme $K_{\mathrm{core}}$ geometries (`112/112` checks, `0` violations).
3. **Standalone Lean 4 formalization (`lean/PolyaConfocalFull2D/`):** A zero-Mathlib Lean 4 (`v4.36.0`) package formally machine-checks the algebraic bounds (area excess $\mathrm{Ex}(\rho, \varepsilon) \le \varepsilon$, exact tip-vanishing envelope, Courant-Fischer quadratic-form monotonicity, circular-comparison criterion, column-split cancellation), the exact rational 25-band stairstep contiguity and seam overlaps (`decide`, zero `native_decide`), the zero-gap partition of $[0, \infty) \times (0, \infty)$, and the conditional master assembly theorem in `MasterAssembly.lean`, audited with `0 sorry`, standard axioms only, and `leanchecker` exit `0`. The PDE/ODE reductions and interval-arithmetic evaluations enter the Lean master theorem explicitly as typed regime hypotheses rather than being re-proved inside Lean.

Together, these three layers separate the analytic reductions, hardware-independent interval verification, and kernel-checked seam assembly cleanly across Sections 2 through 7.

# Separation of Variables, Mathieu Spectrum, and Radial Phase Bounds {#sec.setup}

## Mathieu Separation and Phase-Space Area Identity {#sec.mathieu}

Writing $\psi(\mu, \eta) = R(\mu)\,y(\eta)$ in confocal elliptic coordinates $(x, y) = (\cosh\mu\cos\eta, \sinh\mu\sin\eta)$, the Helmholtz equation $-\Delta \psi = k^2 \psi$ on $\Omega(\mu_1, \mu_2)$ separates cleanly with $q := k^2 / 4 \ge 0$ and separation constant $a \in \mathbb{R}$ [McL47, DLMF28]:
$$-y''(\eta) + (2q\cos 2\eta - a)\,y(\eta) = 0, \qquad y(\eta + 2\pi) = y(\eta),$$
$$-R''(\mu) + (a - 2q\cosh 2\mu)\,R(\mu) = 0, \qquad R(\mu_1) = R(\mu_2) = 0.$$
At the degenerate focal-slit boundary $\mu_1 = 0$, the Dirichlet condition on the closed segment $[-1, 1] \times \{0\}$ enforces $\psi(0, \eta) = 0$ for all $\eta \in [0, 2\pi)$, which is identically $R(0) = 0$ for every angular eigenfunction $y_m$ (regardless of parity). This is the exact reason why the separated radial Dirichlet boundary value problem $R(\mu_1) = R(\mu_2) = 0$ remains valid without modification all the way down to $\mu_1 = 0$.

For fixed $q = k^2 / 4 > 0$, let $a_0(q) < a_1(q) \le a_2(q) < \cdots \to +\infty$ be the eigenvalues of the $2\pi$-periodic angular Mathieu operator $H(q) := -d^2/d\eta^2 + 2q\cos 2\eta$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$, counted with multiplicity. By reflection symmetry across $\eta = 0$ and $\eta = \pi/2$, the spectrum of $H(q)$ splits disjointly into four Sturm-Liouville parity classes on $[0, \pi/2]$: $\mathrm{ce}_{\mathrm{even}}$ (Neumann-Neumann), $\mathrm{ce}_{\mathrm{odd}}$ (Neumann-Dirichlet), $\mathrm{se}_{\mathrm{odd}}$ (Dirichlet-Neumann), and $\mathrm{se}_{\mathrm{even}}$ (Dirichlet-Dirichlet), each represented by an explicit infinite symmetric tridiagonal Jacobi matrix whose finite truncations give rigorous eigenvalue enclosures via Sturm sign counts and Schur-complement tail bounds [DLMF28, Per26c]. Let
$$M(b, q) := \#\{m \ge 0 : a_m(q) \le b\}$$
denote the angular eigenvalue counting function. For each fixed $a \in \mathbb{R}$, let $N_{\mathrm{rad}}(a, q; \mu_1, \mu_2)$ count the eigenvalues of $-R'' + (a - 2q\cosh 2\mu)R = 0$ on $(\mu_1, \mu_2)$ with Dirichlet boundary conditions that are $\le 0$; equivalently, by Sturm oscillation theory, $N_{\mathrm{rad}}(a, q; \mu_1, \mu_2)$ equals the number of strict zeros in $(\mu_1, \mu_2)$ of the unique radial solution satisfying $R(\mu_1) = 0$, $R'(\mu_1) = 1$, plus $1$ if $R(\mu_2) = 0$. Pulling back the Dirichlet quadratic form to $H^1_0((\mu_1, \mu_2) \times \mathbb{R}/2\pi\mathbb{Z})$ (including both faces of the slit at $\mu_1 = 0$) gives $Q_k[u] = \int_{\mu_1}^{\mu_2}\int_0^{2\pi} \bigl(|\partial_\mu u|^2 + |\partial_\eta u|^2 - \frac{k^2}{2}(\cosh 2\mu - \cos 2\eta)|u|^2\bigr)\,d\eta\,d\mu$, whose nonpositive-subspace inertia equals $N_D(k; \Omega(\mu_1, \mu_2))$. Expanding $u(\mu, \eta) = \sum_{m=0}^\infty R_m(\mu) y_m(\eta; q)$ in the complete $L^2(\mathbb{R}/2\pi\mathbb{Z})$-orthonormal Mathieu basis diagonalizes $Q_k[u] = \sum_{m=0}^\infty \int_{\mu_1}^{\mu_2} \bigl(|R_m'|^2 + (a_m(q) - 2q\cosh 2\mu)|R_m|^2\bigr)\,d\mu$ orthogonally (with no Jacobian weight mixing), so the inertias add directly:
$$N_D\bigl(k; \Omega(\mu_1, \mu_2)\bigr) = \sum_{m=0}^{\infty} N_{\mathrm{rad}}\bigl(a_m(q), q; \mu_1, \mu_2\bigr).$$

Introducing the dimensionless spectral parameter $\alpha := a / q \in [-2, \infty)$ (with $q = k^2/4 > 0$), the semiclassical angular and radial phase integrals are
$$A_a(\alpha) := \frac{2}{\pi} \int_0^{\pi/2} \sqrt{(\alpha - 2\cos 2\eta)_+}\,d\eta, \qquad P(\alpha; \mu_1, \mu_2) := \frac{1}{2\pi} \int_{\mu_1}^{\mu_2} \sqrt{(2\cosh 2\mu - \alpha)_+}\,d\mu,$$
where $x_+ := \max(x, 0)$, so that the semiclassical angular count is $F(b, q) := k A_a(b/q)$ and the radial WKB phase is $\Phi(a, q)/\pi = k P(a/q; \mu_1, \mu_2)$. By Fubini's theorem and the identity $\int_{-\infty}^{\infty} \mathbf{1}_{\{2\cos 2\eta \le \alpha \le 2\cosh 2\mu\}} \frac{d\alpha}{2\sqrt{(\alpha - 2\cos 2\eta)(2\cosh 2\mu - \alpha)}} = \frac{\pi}{2}$ (valid whenever $\cosh 2\mu > \cos 2\eta$), the exact Weyl term equals the phase-space integral
$$
\begin{aligned}
W\bigl(k; \Omega(\mu_1, \mu_2)\bigr)
&= k^2 \int_{-2}^{2\cosh 2\mu_2} A_a'(\alpha)\,P(\alpha; \mu_1, \mu_2)\,d\alpha \\
&= k^2 \int_{-2}^{2\cosh 2\mu_2} A_a(\alpha)\,\bigl(-P'(\alpha; \mu_1, \mu_2)\bigr)\,d\alpha.
\end{aligned}
$$
Every upper bound on $N_D(k)$ in Sections 3 through 6 exploits this exact identity: bounding $N_{\mathrm{rad}}(a_m, q) \le \lfloor k P(\alpha_m) + \tau \rfloor$ reduces Pólya's conjecture to comparing a discrete lattice-like sum of floors against its exact phase-space integral $W(k)$, where the Dirichlet boundary deficit supplies negative $O(k)$ drift while oscillatory floor remainders are controlled via Euler-Maclaurin summation, Vaaler trigonometric polynomials [Vaa85], and nonuniform Kusmin-Landau estimates.

## Universal Radial Phase Constants {#sec.radial}

Let $p(\mu) := 2q\cosh 2\mu - a = k^2(\cosh^2\mu - L)$ where $L := (\alpha + 2)/4 = (a + 2q)/k^2$. On the classically allowed interval $\{\mu \in [\mu_1, \mu_2] : p(\mu) > 0\}$, the Liouville-Green transformation $u(\Phi) := p(\mu)^{1/4} R(\mu)$ with $\Phi(\mu) := \int_{\mu_{\mathrm{start}}}^{\mu} \sqrt{p(s)}\,ds = k G(\mu)$ maps $R'' + p(\mu)R = 0$ to
$$u''(\Phi) + \left(1 + \frac{\gamma(\mu)}{\Phi^2}\right) u(\Phi) = 0, \qquad \gamma(\mu) := \Phi(\mu)^2 \frac{V_{\mathrm{LG}}(\mu)}{k^2} = G(\mu)^2 V_{\mathrm{LG}}(\mu),$$
where, setting $S := \sinh\mu$, the dimensionless Liouville-Green error density is
$$V_{\mathrm{LG}}(\mu) := \frac{5}{4}\frac{S^2(1+S^2)}{(\cosh^2\mu - L)^3} - \frac{2S^2 + 1}{2(\cosh^2\mu - L)^2}.$$
Following the uniform turning-point and Liouville-Green framework [Lan37, Olv74] together with the Bessel-phase comparison strategy of [FLPS23, FLPS26a], comparing the Prüfer phase against the exact Bessel phase $\theta_{\mathrm{Bes}}(\Phi) = \arg(J_0(\Phi) + i Y_0(\Phi))$ yields uniform all-$k$, all-geometry radial phase upper bounds.

```{=latex}
\begin{lemma}[Universal Radial Phase Offsets]\label{lem:radial}
```

*For every $\mu_1 \ge 0$, every $h = \mu_2 - \mu_1 > 0$, every $k > 0$, and every $a \in \mathbb{R}$, the radial Dirichlet zero count $N_{\mathrm{rad}}(a, q; \mu_1, \mu_2)$ satisfies:*

1. *(Turning-point class, valid uniformly down to $\mu_1 = 0$):*
   $$N_{\mathrm{rad}}(a, q; \mu_1, \mu_2) \le \left\lfloor \frac{\Phi(\mu_2)}{\pi} + C_{\mathrm{tp}} \right\rfloor \le \frac{\Phi(\mu_2)}{\pi} + 0.4253, \qquad \delta_r := 1 + C_{\mathrm{tp}} \le 1.4253.$$
2. *(Double-Dirichlet class, valid for all Dirichlet starts $R(\mu_1) = 0$ at any $\mu_1 \ge 0$):*
   $$N_{\mathrm{rad}}(a, q; \mu_1, \mu_2) \le \left\lfloor \frac{\Phi(\mu_2)}{\pi} + C_D^* \right\rfloor, \qquad C_D^* \le 0.266656 < 0.2667, \qquad \delta_r^D \le 1.2695.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-1
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

The Liouville coefficient satisfies $\gamma(\mu) \le 1/4$ throughout the allowed region (verified analytically for $L \ge 1$ via monotonicity of $h = S C G / (2 P^{3/2}) \ge 1/6$ and by interval cell tiling for $2/3 \le L < 1$ in `radial_turning_constants_cert.c`). Comparing $u'' + (1 + \gamma/\Phi^2)u = 0$ with Bessel's equation $v'' + (1 + 1/(4\Phi^2))v = 0$ shows that the phase shift between any two consecutive zeros exceeds $\pi$ minus the Bessel phase lag, so $N_{\mathrm{rad}} - \Phi(\mu_2)/\pi \le \frac{3}{4} - \theta_{\mathrm{Bes}}(\Phi_1)/\pi$, where $\Phi_1$ is the phase at the first zero of $R$. For general turning-point starts, $\Phi_1 \ge \Phi_* = \frac{2}{3} x_*^{3/2}$ where $x_*$ is the first positive zero of $R'' + x R = 0$, $R(0) = 1$, $R'(0) = 0$, giving $C_{\mathrm{tp}} = \frac{3}{4} - \theta_{\mathrm{Bes}}(\Phi_*)/\pi \le 0.4253$ (`radial_turning_constants_cert.c`, `-O0 == -O2`). For Dirichlet starts $R(\mu_1) = 0$ with a turning point $\mu_t > \mu_1 \ge 0$, Sturm/Riccati comparison in the forbidden zone $[\mu_1, \mu_t]$ shows that the logarithmic derivative $R'(\mu_t)/R(\mu_t)$ is strictly increasing in $\mu_1 \in [0, \mu_t)$ (as $\mu_1 \to \mu_t^-$, $R'/R \to +\infty$, pushing the first zero in $(\mu_t, \infty)$ strictly farther right), so the smallest first-zero phase $\Phi_1$ occurs at the limiting start $\mu_1 = 0$, where $R'/R$ exceeds the recessive Airy value whose first zero lies at $\Phi_{\mathrm{Ai}} = \frac{2}{3}|a_1|^{3/2} \approx 2.38345$. For allowed starts ($p(\mu_1) \ge 0$), Bessel comparison gives the sharper offset $1/4 < C_D^*$. Near the slit $\mu_1 \to 0$, curvature of $\sinh^2\mu$ shifts the first zero by at most $\varepsilon_1 = 0.03$: `radial_first_zero_cert.c` certifies $\Phi_1 \ge 2.353775 > \Phi_{\mathrm{Ai}} - 0.03$ unconditionally across all $k > 0$ and all turning points $\mu_t \ge 0$ (`8/8` shards, `COVER OK`, `-O0 == -O2`), and the outward-rounded zero-`libm` interval certifier `radial_dirichlet_constants_cert.c` certifies $a_1 \in [2.338107410459760, 2.338107410459777]$, $\Phi_{\mathrm{Ai}} \in [2.383446612531, 2.383446612532]$, and $C_D^* = \frac{3}{4} - \theta_{\mathrm{Bes}}(\Phi_{\mathrm{Ai}} - 0.03)/\pi \le 0.266655828 < 0.2667$ (and $1 + C_D^* \le 1.2695$, `-O0 == -O2 == UBSan` byte-identical, `AUDIT PASS (0)`), with its RK4 sweep `D3` serving solely as diagnostic corroboration.

```{=latex}
\end{proof}
```

# Regime 1: Global Thin-Strip Closure ($0 < h \le 0.15350$, All $\mu_1 \ge 0$) {#sec.thin}

To close all sufficiently thin confocal elliptic annuli simultaneously across every inner coordinate $\mu_1 \in [0, \infty)$ (from the focal slit $\mu_1 = 0$ to the circular limit $\mu_1 \to \infty$), we pass to normalized variables that compactify $\mu_1 \in [0, \infty)$ onto the unit interval:
$$\varepsilon_1 := e^{-2\mu_1} \in [0, 1], \qquad k_n := k e^{\mu_1} \ge 0.$$
In these coordinates, $\cosh(2\mu_1) = \frac{1}{2}(\varepsilon_1^{-1} + \varepsilon_1)$, the Weyl area scales smoothly as $W = \frac{k_n^2}{16}((e^{2h} - 1) + \varepsilon_1^2(1 - e^{-2h}))$, and the focal slit corresponds to $\varepsilon_1 = 1$ while the circular limit corresponds to $\varepsilon_1 = 0$.

## Unified All-$\mu_1$ Thin-Ring Radial Offset {#sec.thin-offset}

```{=latex}
\begin{lemma}[Unified All-$\mu_1$ Thin-Ring Radial Offset]\label{lem:thin-offset}
```

*For every $\mu_1 \in [0, \infty)$, every $0 < h \le H_U := 0.18$, every $k > 0$, and every $a \in \mathbb{R}$, the radial Dirichlet counting function satisfies*
$$N_{\mathrm{rad}}(a, q; \mu_1, \mu_1 + h) \le \frac{\Phi(\mu_1 + h)}{\pi} + \tau_{\mathrm{thin}}, \qquad \tau_{\mathrm{thin}} := 0.40.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-2
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

If $a > k^2\cosh^2\mu_2$ or $N_{\mathrm{rad}} = 0$, the claim is trivial. For rows well inside the allowed region where $p(\mu_1) \ge 4(k^2\sinh 2\mu_2)^{2/3}$, modified Prüfer angle integration by parts uses only the elementary inequality $2h\coth(2\mu_2) \le 2h\coth(2h) \le 1 + \frac{4}{3} H_U^2$ (valid for all $\mu_1 \ge 0$ since $\mu_2 \ge h$), certifying an offset $\tau_A \le 0.022808 < 0.40$. For remaining band rows with $N_{\mathrm{rad}} \ge 1$, Sturm comparison forces $p(\mu_2) > (\pi/h)^2 \ge (\pi/H_U)^2$, whence $Y := k^2\sinh(2\mu_2) > 427.0$. Splitting at $\mu_1 = H_U$ covers $[0, \infty)$ with zero gap: on $\mu_1 \le H_U$, we have $2\mu_2 \le 4H_U = 0.72$, so $k \ge 23.3$ and Weber scaling ($s = \sqrt{k}\mu_1 \le 3$) overlaps Airy scaling ($s \ge 3$); on $\mu_1 > H_U$, $\sinh(2\mu_2)/\sinh(2\mu_1) \le 2\cosh(2H_U)$ keeps Airy curvature parameters uniformly bounded all the way to $\mu_1 \to \infty$. The zero-`libm` certifier `thin_radial_offset_cert.c` verifies all four chart families (`AD`, `AS`, `WD`, `WS`; `4,361` adaptive boxes, `failboxes = 0`, `nfail = 0`, `-O0 == -O2`).

```{=latex}
\end{proof}
```

## Bridging Small and Large Frequencies Across $\mu_1 \in [0, \infty)$ {#sec.thin-bridge}

For each compact sub-interval $\mu_1 \in [\mu_{1,a}, \mu_{1,b}]$ (and the unbounded tail $[4.0, \infty)$ mapped to $\varepsilon_1 \in [0, e^{-8}]$), we close all $k_n > 0$ by bridging two complementary bounds:

1. **Large-frequency bound ($k_n \ge k_0(h)$):** Rather than applying the uniform offset $\tau_{\mathrm{thin}} = 0.40$ to every angular mode, we use the row-dependent Prüfer bound $\tau(\alpha) = \min(\tau_O(\alpha), \tau_{\mathrm{thin}})$ (where $\tau_O(\alpha) = O((\cosh 2\mu_1 - \alpha)^{-3/2})$ decays rapidly across bouncing modes), integrate the exact concave sawtooth remainder, and apply piecewise angular remainders $(E_0, E_1, E_2) = (3.292826966, 2.286207596, 1.154973783)$ (strictly dominated by Lemma 5's global $E_{\mathrm{ang}} \le 1.32$ and $E_{\mathrm{rot}} \le 1.04084$ on rotating rows). Solving the resulting quadratic inequality in $\sqrt{k_n}$ gives an explicit certified threshold $k_0(h)$ above which $N_D \le W$.
2. **Small-frequency bound ($0 < k_n \le K_W(h)$):** Freezing the radial potential at its outer maximum $\cosh 2\mu \le \cosh 2\mu_2$ bounds each radial row count by the exact Dirichlet sine-mode count $\lfloor \frac{h}{\pi}\sqrt{p(\mu_2)} \rfloor$. Writing $D_1(x)$ for the one-dimensional lattice-defect function of [FLPS23, Per26c], `thin_strip_cert.c` self-verifies four sharp linear lower bounds $D_1(x) \ge c x - b_c$ across $16{,}660$ outward-rounded interval cells on $[0, X_c]$ coupled with the analytic tail $(1/2 - c)^2 X_c \ge 2/27$ on $[X_c, \infty)$ (`nfail = 0`), producing an explicit $K_W(h)$ below which $N_D \le W$. On the initial cell $(0, h_{\min}]$, monotonicity of $h^2 K_W(h)$ (decreasing) and $h k_0(h)$ (increasing) proves $k_0(h) \le K_W(h)$ uniformly down to $h \to 0^+$.

Whenever the two frequency regimes overlap ($k_0(h) \le K_W(h)$) on a box in $\mu_1$, Pólya's inequality holds across every $k \ge 0$ on that box. Carrying out this check over a finite partition of $[0, \infty)$ yields the global thin-strip closure stated next.

```{=latex}
\begin{theorem}[Global Thin-Strip Closure]\label{thm:thin}
```

*Let $h_{\mathrm{thin}} := 5530420342410969 / 2^{55} \approx 0.15350$ (the exact IEEE-754 binary64 value of `0.15350` = $307 \times 5 \times 10^{-4}$). For every $\mu_1 \in [0, \infty)$, every $h \in (0, h_{\mathrm{thin}}]$, and every $k \ge 0$,*
$$N_D\bigl(k; \Omega(\mu_1, \mu_1 + h)\bigr) \le W\bigl(k; \Omega(\mu_1, \mu_1 + h)\bigr).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-2
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

Running `thin_strip_cert.c` across all $331$ contiguous $\mu_1$-boxes partitioning $[0, \infty)$ with thickness step $\Delta h = 5 \times 10^{-4}$, $\tau_{\mathrm{thin}} = 0.40$ (logged as `TAU_U = 0.400`), and $H_U = 0.18$ verifies $k_0(h) \le K_W(h)$ on every step up to $h = 307 \cdot \Delta h = h_{\mathrm{thin}}$ with `nfail = 0`, `-O0 == -O2` byte-identical (Table 2). The binding minimum occurs on $\mu_1 \in [0.470, 0.655]$; near the focal slit $\mu_1 \in [0, 0.015]$, the certified strip reaches the full cap $H_U = 0.18$. Note that the certifier's display helper rounds `0.15350` down by one unit in the ninth decimal place to `0.153499999` for conservative printout, while the actual certified binary64 step endpoint $307 \times 5 \times 10^{-4}$ equals the exact binary64 literal `0.15350` ($5530420342410969 / 2^{55}$) used as the lower floor of Regimes 4 and 5, leaving zero gap at the seam.

```{=latex}
\end{proof}
```

| $\mu_1$ Interval | Boxes | Certified $\min \delta_0$ | Binding Box | Bridge Check ($k_{n,0} \le k_{n,W}$) | Fail |
|--------------|------:|-----------------:|-------------------|------------------------|-----:|
| $[0.00, 0.25]$ | 50 | $0.158999999$ | $[0.2450, 0.2500]$ | $130.723 \le 131.411$ | 0 |
| $[0.25, 0.50]$ | 50 | $0.153499999$ | $[0.4700, 0.4750]$ | $121.121 \le 122.526$ | 0 |
| $[0.50, 0.75]$ | 50 | $0.153499999$ | $[0.5000, 0.5050]$ | $120.586 \le 121.413$ | 0 |
| $[0.75, 1.00]$ | 50 | $0.154499999$ | $[0.7500, 0.7550]$ | $115.097 \le 115.730$ | 0 |
| $[1.00, 1.50]$ | 50 | $0.156999999$ | $[1.0000, 1.0100]$ | $111.115 \le 111.269$ | 0 |
| $[1.50, 2.50]$ | 50 | $0.160999999$ | $[1.5000, 1.5200]$ | $105.779 \le 106.395$ | 0 |
| $[2.50, 4.00]$ | 30 | $0.163999999$ | $[2.5000, 2.5500]$ | $102.658 \le 103.243$ | 0 |
| $[4.00, \infty)$ | 1 | $0.164499999$ | $[4.0000, \infty)$ | $102.155 \le 102.752$ | 0 |

: Certified thin-strip closure across all 331 $\mu_1$-boxes spanning $[0, \infty)$ (`thin_strip_cert.c`, `-O0 == -O2`). Every box satisfies $h \ge h_{\mathrm{thin}} = 5530420342410969 / 2^{55}$ with zero failures.

With Theorem 2 in place, the thin-ring limit $h \to 0^+$ is unconditionally closed across the entire half-line $\mu_1 \in [0, \infty)$.

# Regimes 2 and 3: Unbounded Thick Half-Plane and Large-$\mu_1$ Complement {#sec.unbounded}

Whenever $\mu_2 = \mu_1 + h$ is large, the outer ellipse of $\Omega(\mu_1, \mu_2)$ is exponentially close to a circle of radius $\cosh\mu_2$, and the inner ellipse is enclosed inside a concentric disk of radius $\sinh\mu_1$. Rescaling $\Omega(\mu_1, \mu_2)$ by $1/\cosh\mu_2$ yields the normalized confocal elliptic annulus $\tilde{\Omega}(\rho, \varepsilon)$ with outer semi-axes $(1, \sqrt{1 - \varepsilon})$, inner semi-axes $(\sqrt{\rho^2 + \varepsilon}, \rho)$, and rescaled parameters
$$\kappa := k\cosh\mu_2, \qquad \varepsilon := \mathrm{sech}^2(\mu_2) \in (0, 1), \qquad \rho := \frac{\sinh\mu_1}{\cosh\mu_2} \in [0, e^{-h}).$$
Because every point $(x, y) \in \tilde{\Omega}(\rho, \varepsilon)$ satisfies $\rho^2 < x^2 + y^2 < 1$, we have the strict domain inclusion $\tilde{\Omega}(\rho, \varepsilon) \subset A(\rho, 1)$, where $A(\rho, 1) := \{z \in \mathbb{R}^2 : \rho < |z| < 1\}$ is the concentric circular annulus. By Dirichlet domain monotonicity, $N_D(\kappa; \tilde{\Omega}(\rho, \varepsilon)) \le N_D(\kappa; A(\rho, 1))$. Writing $x := e^{-2\mu_1} \in (0, 1]$ and $y := e^{-2h} \in (0, 1)$, an exact hyperbolic identity gives the **absolute** normalized area excess of $A(\rho, 1)$ over $\tilde{\Omega}(\rho, \varepsilon)$:
$$\mathrm{Ex}(\rho, \varepsilon) := \frac{|A(\rho, 1)| - |\tilde{\Omega}(\rho, \varepsilon)|}{\pi} = \frac{4 x y \bigl(1 - \frac{1}{2} x (1 - y)\bigr)}{(1 + x y)^2} \le \bar{\delta}(x, y) := 4 x y \left(1 - \frac{1}{2} x (1 - y)\right),$$
so that $W(\kappa; \tilde{\Omega}(\rho, \varepsilon)) = W(\kappa; A(\rho, 1)) - \frac{\mathrm{Ex}(\rho, \varepsilon)}{4}\kappa^2 \ge \frac{1 - \rho^2 - \bar{\delta}(x, y)}{4}\kappa^2$ (note that the relative defect $1 - |\tilde{\Omega}|/|A| = \mathrm{Ex}(\rho, \varepsilon)/(1 - \rho^2)$ carries the denominator $1 - \rho^2 = (1 - y + 4xy - x^2 y(1 - y))/(1 + xy)^2$ and is never bounded by $\bar{\delta}$). Crucially, $\bar{\delta}(x, y)$ is nondecreasing in both variables on $[0, 1]^2$:
$$\frac{\partial \bar{\delta}}{\partial x} = 4y\bigl(1 - x(1 - y)\bigr) \ge 0, \qquad \frac{\partial \bar{\delta}}{\partial y} = 4x - 2x^2(1 - 2y) = 2x(2 - x) + 4x^2 y \ge 0.$$
Hence $\bar{\delta}(e^{-2\mu_1}, e^{-2h})$, $\varepsilon = \mathrm{sech}^2(\mu_1 + h)$, and $Y_b = \cosh^2\mu_1 / \cosh^2(\mu_1 + h)$ are all nonincreasing in both $\mu_1$ and $h$, while the radial range $[0, e^{-h}]$ shrinks as $h$ increases. Because Weyl's law forces $N_D(\kappa; A(\rho, 1))/W(\kappa; A(\rho, 1)) \to 1$ as $\kappa \to \infty$, circular comparison with an $O(\kappa^2)$ area penalty can only hold on a finite frequency range $[0, \kappa_{\mathrm{tail}}]$; at each corner $(M, H_j)$, our two outer certifiers therefore combine two complementary mechanisms across the full frequency line $\kappa \ge 0$:

1. **Finite-frequency circular inclusion ($\kappa \in [0, \kappa_{\mathrm{tail}}]$):** For $\kappa < 2.25$, $N_D = 0$ by inscribed-disk comparison ($j_{0,1} > 2.40$). On $\kappa \in [2.25, \kappa_{\mathrm{tail}}]$, we certify the additive circular-annulus excess bound
   $$N_D\bigl(\kappa; A(\rho, 1)\bigr) \le \frac{1 - \rho^2 - \bar{\delta}(e^{-2M}, e^{-2H_j})}{4}\,\kappa^2 \qquad \forall \kappa \in [2.25, \kappa_{\mathrm{tail}}],\ \forall \rho \in [0, e^{-H_j}],$$
   via outward-rounded absolute-excess count strips (`kcell_strip` verifying $D_{\mathrm{abs}} = (W_{\mathrm{circ}} - N_{\mathrm{circ}})/(\kappa_a^2/4) \ge \bar{\delta}$ on $[2.25, K_v]$) joined to the Vaaler circular-annulus strip bound (`vcell_strip` on $[K_v, \kappa_{\mathrm{tail}}]$).
2. **Direct confocal high-frequency tail ($\kappa \ge \kappa_{\mathrm{tail}}$):** For every $\kappa \ge \kappa_{\mathrm{tail}}$, `tail_row` and `tail_at` drop circular inclusion completely and bound $N_D(\kappa; \tilde{\Omega}(\rho, \varepsilon))$ directly against the **exact confocal Weyl term** $W(\kappa; \tilde{\Omega}(\rho, \varepsilon))$ using the confocal radial phase $\beta_{\mathrm{ann}}(t)$, the positive confocal perimeter drift $\frac{1}{2}\sqrt{1 - \varepsilon}\,\kappa$, the universal radial offset $\delta_r$ (Lemma 1), the Euler-Maclaurin and nonuniform Kusmin-Landau crossing bounds of Lemma 3, and the bouncing-mode fractional-part saving and monotone high-frequency extension of Lemma 4. Because $\varepsilon \le \mathrm{sech}^2(M + H_j)$ and $Y_b \le \cosh^2 M / \cosh^2(M + H_j)$ on the entire quadrant $\{(\mu_1, h') : \mu_1 \ge M,\ h' \ge H_j\}$, both regimes together certify that quadrant for all $k \ge 0$.

In particular, a single certified corner at $(M = 0, H_j = 5.25)$ closes all of Regime 2 ($\mu_1 \ge 0, h \ge 5.25$), and the certified low-$h$ corners at $H_j = 0.125$ ($M_{\mathrm{out}} = 7.1875$) and $H_j = 0.1875$ ($M_{\mathrm{out}} = 7.125$) conservatively imply the staircase caps on $[0.15350, 0.1875)$ and $[0.1875, 0.25)$.

## Three Analytic Upgrades for the Unbounded Exterior {#sec.unbounded-lemmas}

Closing the thick half-plane down to $H_{\mathrm{out}} = 5.25$ and extending the large-$\mu_1$ threshold $M_{\mathrm{out}}(h)$ all the way down below $h_{\mathrm{thin}} = 0.15350$ (in fact to $h = 0.03125$) relies on three elementary analytic improvements over naive circular-annulus bounds:

```{=latex}
\begin{lemma}[Outer-Regime Analytic Bounds]\label{lem:outer-upgrades}
```

*The following three elementary bounds hold across the outer circular-comparison regime:*

1. *(Thin-annulus radial phase bound):* For every bouncing mode $t \in [T_{\mathrm{lo}}, G_{\mathrm{tg}}]$ with $\varepsilon < t < y_1^2$ in a cell $y_1^2 \in [Y_a, Y_{\mathrm{top}}]$, the rescaled radial phase integral
   $$\beta_{\mathrm{ann}}(t) = \frac{1}{\pi}\int_{y_1}^1 \sqrt{\frac{y^2 - t}{y^2 - \varepsilon}}\,dy$$
   has integrand strictly inside $(0, 1)$ and hence satisfies
   $$0 \le \beta_{\mathrm{ann}}(G_{\mathrm{tg}}) \le \beta_{\mathrm{ann}}(T_{\mathrm{lo}}) \le \frac{1 - y_1}{\pi} \le \frac{1 - \sqrt{Y_a}}{\pi}.$$
2. *(Exact inner-sawtooth crossing bound):* Let $\phi_\rho(u) := \arcsin(u) - \arcsin(\rho u)$ for $u \in [0, 1)$ and $\rho \in [r_a, r_b]$. For every harmonic $n \ge 1$ and integer crossing $j \ge 1$ of $n g'(m) = \frac{n}{\pi}\phi_\rho(u)$ with $a_j := \pi(j - \frac{1}{2})/n$: if $\cos a_j \le r_a$ then crossing $j$ is empty; if $\cos a_j > r_a$ then $u \ge u_0$ where
   $$u_0 = \frac{\sin a_j}{\sqrt{(1 - r_a)^2 + 2 r_a (1 - \cos a_j)}} \in (0, 1),$$
   yielding the exact positive curvature lower bound $g''(m) \ge \frac{1}{\pi \kappa_b}\bigl((r_b\sqrt{1 - u_0^2})^{-1} - (1 - r_b^2 u_0^2)^{-1/2}\bigr)$.
3. *(Precomputed nonuniform Kusmin-Landau):* Covering the radial-phase integration domain $[T_4, 1 - d]$ by an adaptive outward-rounded cell table $C[0 \dots n_c - 1]$ (with geometric step ratio $1.25$ and local bisection wherever $g''$ varies rapidly, paired with the `10,155`-cell Vaaler lookup table `VTABLE` across $\kappa \in [256, 501{,}381]$ printed in `outer_halfplane_fronts.txt` and `outer_low_h_fronts.txt`) and precomputing per-crossing curvature floors $m_{n, j} := \min\{C[i].m : C[i] \text{ overlaps } [-(j + \frac{1}{2})/n, -(j - \frac{1}{2})/n]\}$ across harmonics $1 \le n \le H_{\mathrm{VNKL}} = 48$ cuts the asymptotic threshold $\kappa_{\mathrm{tail}}$ into $[7{,}368, 18{,}654]$ on $h \in [0.25, 5.25]$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-3
label: PROVED
-->

```{=latex}
\begin{proof}
```

Part 1 is immediate from $0 < y^2 - t < y^2 - \varepsilon$ on $[y_1, 1]$. For Part 2, $\phi_\rho(u)$ is strictly increasing in $u$ from $0$ to $\arccos\rho$ and strictly decreasing in $\rho$. Thus $\phi_\rho(u) \ge a_j$ implies $\phi_{r_a}(u) \ge a_j$; if $a_j \ge \arccos r_a$ (i.e., $\cos a_j \le r_a$), no solution exists. Otherwise, setting $\alpha = \arcsin u_0$ and $\beta = \arcsin(r_a u_0)$ with $\alpha - \beta = a_j$ gives $\sin(\alpha - \beta) = u_0\sqrt{1 - r_a^2 u_0^2} - r_a u_0\sqrt{1 - u_0^2} = \sin a_j$; applying the law of sines to the triangle with sides $1, r_a$ and opposite angle $a_j$ yields the stated closed form for $u_0$ without cancellation. Because $G(u, \rho) := (\rho\sqrt{1 - u^2})^{-1} - (1 - \rho^2 u^2)^{-1/2}$ is strictly increasing in $u$ and decreasing in $\rho$, evaluating at $(u_0, r_b)$ gives a valid lower bound on $\pi\kappa g''(m)$. Part 3 follows directly by summing the classical Kusmin-Landau exponential-sum estimate over each crossing window $[-(j + \frac{1}{2})/n, -(j - \frac{1}{2})/n]$ (for harmonic index $1 \le n \le 48$ and integer crossing $0 \le j \le (n + 1)/2$) using the rigorously enclosed curvature floor $\lambda_j = m_{n, j}/\kappa$ from $C[\cdot]$, and taking the minimum against the global Vaaler bound plus the conservative Euler-Maclaurin $P_1 f'$ pad $\frac{1}{2} \ge \frac{1}{2}(g'_{\max} - g'_{\min})$.

```{=latex}
\end{proof}
```

When $y_1^2$ is close to $1$ (such as the top cells at $H_j = 0.125, 0.1875$), the inner-mode cutoff satisfies $\sqrt{T_4} > 0.83$, so simply restoring the outer perimeter drift across $t_m < T_4$ would charge more than $(2\kappa\sqrt{T_4} + 1)/2 > 0.83\kappa$, exceeding the global outer-perimeter allowance $\frac{1}{2}\sqrt{1 - \varepsilon_H}\,\kappa \le \frac{1}{2}\kappa$. The next lemma (invoked as `Lemma 21.1` in `outer_low_h_cert.c:215-247` and `outer_halfplane_cert.c:261-293`) recovers the aggregate floor saving from summing integer bouncing-mode counts over $[T_L, G_{\mathrm{tg}}]$ with explicit endpoint, rounding, and multiplicity accounting, and proves that `Fpos`$(\kappa_0)$ at the certified threshold $\kappa_0$ implies $N_D(\kappa; \tilde{\Omega}) < W(\kappa; \tilde{\Omega})$ for every higher frequency $\kappa \ge \kappa_0$.

```{=latex}
\begin{lemma}[Bouncing-Mode Fractional-Part Saving and High-Frequency Tail Extension]\label{lem:bouncing-saving}
```

*Fix a quadrant corner $(M, H_j)$ with $M > 0$ and $H' := M + H_j \ge 5.25$, set $\varepsilon_H := \mathrm{sech}^2(H')$, and consider any $(\mu_1, h')$ with $\mu_1 \ge M$, $h' \ge H_j$ (so $\varepsilon = \mathrm{sech}^2(\mu_1 + h') \le \varepsilon_H$, $\coth\mu_1 \le \coth M$, and $y_1^2 = \cosh^2\mu_1 / \cosh^2(\mu_1 + h') \le Y_b := \cosh^2 M / \cosh^2 H'$). Let $y_1^2 \in [Y_a, Y_{\mathrm{top}}]$ with $0 < Y_a < Y_{\mathrm{top}} < 1$, $\eta \in (0, 1)$, $G_{\mathrm{tg}} := (1 - \eta) Y_a > \varepsilon_H$, and $w := Y_a - G_{\mathrm{tg}} = \eta Y_a > 0$. For any $\kappa > 0$, write $t_m := (a_m(q) + 2q)/\kappa^2$ ($q = \varepsilon\kappa^2/4$, counted with multiplicity), $M(t) := \#\{m \ge 0 : t_m \le t\}$, $\sigma(t) := \frac{2}{\pi}\int_0^{\pi/2}\sqrt{(t - \varepsilon\cos^2\eta)_+}\,d\eta$, and $\varepsilon_a(\kappa, t) := \varepsilon_H / (2\pi\kappa(t - \varepsilon_H)^{3/2})$ for $t > \varepsilon_H$. Then:*

1. *(Two-sided rotating angular remainder and bouncing-mode radial bound):* For every real $t \in (\varepsilon_H, 1]$ (including eigenvalues of multiplicity $1$ or $2$),
   $$M(t) = \left\lfloor \kappa\sigma(t) + \frac{2 e_N(t)}{\pi} \right\rfloor + \left\lfloor \kappa\sigma(t) + \frac{2 e_D(t)}{\pi} \right\rfloor + 1, \qquad \bigl|M(t) - 2\kappa\sigma(t)\bigr| \le 1 + 2\varepsilon_a(\kappa, t),$$
   with $\frac{2}{\pi}|e_N(t)|, \frac{2}{\pi}|e_D(t)| \le \varepsilon_a(\kappa, t)$. Moreover, for every bouncing mode $t \le G_{\mathrm{tg}} < y_1^2$,
   $$N_{\mathrm{rad}}(t) \le \bigl\lfloor \kappa\beta_{\mathrm{ann}}(t) + e_g \bigr\rfloor = \kappa\beta_{\mathrm{ann}}(t) + e_g - \bigl\{\kappa\beta_{\mathrm{ann}}(t) + e_g\bigr\},$$
   where $e_g := A_g / \kappa$ and $A_g := \frac{\coth M}{4\pi}\bigl(w^{-1/2} + \frac{5}{3} G_{\mathrm{tg}}\,w^{-3/2}\bigr)$.
2. *(Level-range bound):* For any $T_L \in (\varepsilon_H, G_{\mathrm{tg}})$, the radial phase range $D := \beta_{\mathrm{ann}}(T_L) - \beta_{\mathrm{ann}}(G_{\mathrm{tg}})$ satisfies
   $$0 < D \le D_{\min} := \min\!\left(\frac{\sqrt{Y_{\mathrm{top}}}}{\pi}\,J\bigl(\sqrt{1 - \eta}\bigr),\; \frac{1 - \sqrt{Y_a}}{\pi}\right), \qquad J(a) := \sum_{n=1}^{\infty} \frac{a^{2n}}{2n(2n - 1)}.$$
3. *(Aggregate bouncing-mode fractional-part saving):* For any $T_L \in (\varepsilon_H, G_{\mathrm{tg}})$ and any constant radial offset $e_g^* \ge 0$, set $L_\beta := (Y_{\mathrm{top}}^{-1/2} - 1)/(2\pi) > 0$, $d := (\kappa L_\beta)^{-1}$, $A_2 := G_{\mathrm{tg}} - d - \varepsilon_H$, $B_2 := T_L + d$, and $\varepsilon_a := \varepsilon_a(\kappa, T_L)$. Whenever $A_2 > 0$ and $B_2 > 0$,
   $$\sum_{t_m \in [T_L, G_{\mathrm{tg}}]} \bigl\{\kappa\beta_{\mathrm{ann}}(t_m) + e_g^*\bigr\} \ge \Bigl[\kappa\bigl(\sqrt{A_2} - \sqrt{B_2}\bigr) - (2 + 4\varepsilon_a)\,\kappa\,D_{\min}\Bigr]_+.$$
4. *(Monotone extension to all higher frequencies):* On every $y_1^2$-cell partitioning $(0, Y_b]$ in `outer_low_h_cert.c` and `outer_halfplane_cert.c`, if `Fpos`$(\kappa_0)$ succeeds at a certified threshold $\kappa_0 > 0$ (i.e., `valid`$(\kappa_0)$ holds and $E_{\mathrm{bound}}(\kappa_0) < \frac{1}{2}\sqrt{1 - \varepsilon_H}\,\kappa_0$), then $N_D(\kappa; \tilde{\Omega}(\rho, \varepsilon)) < W(\kappa; \tilde{\Omega}(\rho, \varepsilon))$ holds for every $\kappa \ge \kappa_0$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-4
label: PROVED
-->

```{=latex}
\begin{proof}
```

**Part 1.** For the angular equation $-y'' + (2q\cos 2\eta - a)y = 0$ on $[0, \pi/2]$ at level $t > \varepsilon$, we have $Q(\eta) = \kappa^2(t - \varepsilon\cos^2\eta) > 0$, $Q'(\eta) = \kappa^2\varepsilon\sin 2\eta$, and $Q'(0) = Q'(\pi/2) = 0$. Passing to $u(\Phi) = Q(\eta)^{1/4} y(\eta)$ with $d\Phi = \sqrt{Q(\eta)}\,d\eta$, the vanishing of $Q'$ at both endpoints implies that the modified Prüfer angle $\tilde{\theta}$ agrees with the standard Prüfer angle $\theta$ at $\eta = 0$ and $\eta = \pi/2$, while obeying $\tilde{\theta}'(\Phi) = 1 - \delta_{\mathrm{LG}}(\eta)\sin^2\tilde{\theta}(\Phi)$ where
$$\delta_{\mathrm{LG}}(\eta)\sqrt{Q(\eta)} = \frac{Q''}{4 Q^{3/2}} - \frac{5(Q')^2}{16 Q^{5/2}} = w'(\eta) + w(\eta)^2\sqrt{Q(\eta)}, \qquad w(\eta) := \frac{Q'(\eta)}{4 Q(\eta)^{3/2}}.$$
Since $w(0) = w(\pi/2) = 0$ and $w \ge 0$ is unimodal on $[0, \pi/2]$, the identity $\int_0^{\pi/2} w'(\eta)\sin^2\tilde{\theta}\,d\eta = \int_0^{\pi/2} w'(\eta)(\sin^2\tilde{\theta} - \frac{1}{2})\,d\eta$ bounds its magnitude by $\frac{1}{2}\int_0^{\pi/2}|w'(\eta)|\,d\eta = w_{\max}$. Put $r := \varepsilon / t \in (0, 1)$ and $s := \sqrt{1 - r} \in (0, 1)$ (the case $\varepsilon = 0$ is trivial). By AM-GM, $1 - r\cos^2\eta = (1 - r)\cos^2\eta + \sin^2\eta \ge s\sin 2\eta$, and also $1 - r\cos^2\eta \ge s^2$, whence $(1 - r\cos^2\eta)^{3/2} \ge s^2\sin 2\eta$ and
$$w_{\max} = \max_{\eta \in [0, \pi/2]} \frac{\varepsilon\sin 2\eta}{4\kappa t^{3/2}(1 - r\cos^2\eta)^{3/2}} \le \frac{\varepsilon}{4\kappa(t - \varepsilon)^{3/2}}\cdot s.$$
For the nonnegative quadratic term, $\frac{d}{d\eta}(1 - r\cos^2\eta)^{-3/2} = -\frac{3}{2} r\sin(2\eta)(1 - r\cos^2\eta)^{-5/2}$ and integration by parts (with vanishing boundary terms at $0$ and $\pi/2$) followed by folding $\eta \mapsto \frac{\pi}{2} - \eta$ on $[\pi/4, \pi/2]$ give
$$
\begin{aligned}
\int_0^{\pi/2} w(\eta)^2\sqrt{Q(\eta)}\,d\eta
&= \frac{\varepsilon\,s^3}{12\kappa(t - \varepsilon)^{3/2}} \int_0^{\pi/4}\cos 2\eta\left[\frac{1}{(1 - r\cos^2\eta)^{3/2}} - \frac{1}{(1 - r\sin^2\eta)^{3/2}}\right] d\eta \\
&\le \frac{\varepsilon\,s^3}{12\kappa(t - \varepsilon)^{3/2}}\left(\frac{1}{s^3} - 1\right)\int_0^{\pi/4}\cos 2\eta\,d\eta = \frac{\varepsilon}{4\kappa(t - \varepsilon)^{3/2}}\cdot\frac{1 - s^3}{6}.
\end{aligned}
$$
Because $s + \frac{1 - s^3}{6} = 1 - \frac{1}{6}(1 - s)(5 - s - s^2) < 1$ on $(0, 1)$, both $e_N(t) = \theta_N(\pi/2) - \frac{\pi}{2} - \frac{\pi}{2}\kappa\sigma(t)$ and $e_D(t) = \theta_D(\pi/2) - \frac{\pi}{2}\kappa\sigma(t)$ satisfy $|e(t)| \le \frac{\varepsilon}{4\kappa(t - \varepsilon)^{3/2}} \le \frac{\varepsilon_H}{4\kappa(t - \varepsilon_H)^{3/2}} = \frac{\pi}{2}\varepsilon_a(\kappa, t)$. Across the four Sturm-Liouville parity classes on $[0, \pi/2]$, $\theta_N(\pi/2) > \pi/2$ and $\theta_D(\pi/2) > 0$ are strictly increasing and continuous in $t$, so Hermite's identity $\lfloor x \rfloor + \lfloor x + \frac{1}{2} \rfloor = \lfloor 2x \rfloor$ gives the exact right-continuous count
$$M(t) = \left\lfloor \kappa\sigma(t) + \frac{2 e_N(t)}{\pi} \right\rfloor + \left\lfloor \kappa\sigma(t) + \frac{2 e_D(t)}{\pi} \right\rfloor + 1$$
at every real $t > \varepsilon_H$ (including eigenvalues of multiplicity $1$ or $2$), and $z - 1 < \lfloor z \rfloor \le z$ yields $|M(t) - 2\kappa\sigma(t)| \le 1 + 2\varepsilon_a(\kappa, t)$.

For the bouncing-mode radial bound at $t \le G_{\mathrm{tg}} < y_1^2$, the potential $p(\mu) = \kappa^2(y^2 - t)$ is strictly positive on $[\mu_1, \mu_2]$, so $u(\Phi) = p(\mu)^{1/4} R(\mu)$ has the exact same zeros as $R$ on $[\mu_1, \mu_2]$ and $N_{\mathrm{rad}}(t) = \lfloor \tilde{\theta}(\Phi(\mu_2))/\pi \rfloor$ with $\tilde{\theta}(0) = 0$ and $\tilde{\theta}'(\Phi) = 1 + (V_{\mathrm{LG}}(\mu)/k^2)\sin^2\tilde{\theta}(\Phi)$. Substituting $y = \cosh\mu/\cosh\mu_2 \in [y_1, 1]$ and keeping only the positive numerator terms,
$$\frac{V_{\mathrm{LG}}(\mu)}{k^2}\sqrt{p(\mu)}\,d\mu = \frac{y^2(y^2 - t) + 5 t y^2 - 3\varepsilon y^2 - 2\varepsilon t}{4\kappa\sqrt{y^2 - \varepsilon}\,(y^2 - t)^{5/2}}\,dy \le \frac{\coth M}{4\kappa}\left[\frac{y}{(y^2 - t)^{3/2}} + \frac{5 t y}{(y^2 - t)^{5/2}}\right]dy,$$
since $y / \sqrt{y^2 - \varepsilon} = \coth\mu \le \coth M$. Integrating over $[y_1, \infty)$ and using $y_1^2 - t \ge Y_a - G_{\mathrm{tg}} = w$ gives $(\tilde{\theta}(\Phi(\mu_2)) - \Phi(\mu_2))/\pi \le A_g / \kappa = e_g$, hence $N_{\mathrm{rad}}(t) \le \lfloor \kappa\beta_{\mathrm{ann}}(t) + e_g \rfloor$.

**Part 2.** The upper bound $D \le (1 - \sqrt{Y_a})/\pi$ is immediate from Lemma 3(1). For the series bound, since $\varepsilon < T_L < G_{\mathrm{tg}} < y^2$ on $[y_1, 1]$, we have $(G_{\mathrm{tg}} - \varepsilon)/(y^2 - \varepsilon) < G_{\mathrm{tg}}/y^2$ and hence
$$\frac{\sqrt{y^2 - T_L} - \sqrt{y^2 - G_{\mathrm{tg}}}}{\sqrt{y^2 - \varepsilon}} \le 1 - \sqrt{1 - \frac{G_{\mathrm{tg}} - \varepsilon}{y^2 - \varepsilon}} < 1 - \sqrt{1 - \frac{G_{\mathrm{tg}}}{y^2}}.$$
Extending the integral to $[y_1, \infty)$ and setting $u := \sqrt{G_{\mathrm{tg}}}/y \in (0, a_1]$ with $a_1 := \sqrt{G_{\mathrm{tg}}}/y_1 \le \sqrt{1 - \eta}$, the binomial expansion $1 - \sqrt{1 - u^2} = \sum_{n=1}^\infty c_n u^{2n}$ satisfies $c_n = \frac{1}{2n}\prod_{j=1}^{n-1}\frac{2j-1}{2j} \le \frac{1}{2n}$, yielding
$$\pi D \le \int_{y_1}^\infty \left(1 - \sqrt{1 - \frac{G_{\mathrm{tg}}}{y^2}}\right)dy = y_1 \sum_{n=1}^\infty \frac{c_n}{2n - 1}\,a_1^{2n} \le \sqrt{Y_{\mathrm{top}}}\,J\bigl(\sqrt{1 - \eta}\bigr),$$
and the outward-rounded tail in `outer_low_h_cert.c:722` and `outer_halfplane_cert.c:761` bounds $\sum_{n > 20000} \frac{a^{2n}}{2n(2n-1)} \le \frac{a^{40002}}{40002 \cdot 40001 (1 - a^2)}$.

**Part 3.** If $\kappa(\sqrt{A_2} - \sqrt{B_2}) - (2 + 4\varepsilon_a)\kappa D_{\min} \le 0$, the claim is trivial since every fractional part is nonnegative. Assume therefore that the right-hand side is strictly positive; since $(2 + 4\varepsilon_a)\kappa D_{\min} > 0$, this forces $\sqrt{A_2} > \sqrt{B_2}$, so $G_{\mathrm{tg}} - d > A_2 > B_2 = T_L + d$ and hence $G_{\mathrm{tg}} - T_L > 2d$. Set $u(t) := \kappa\beta_{\mathrm{ann}}(t) + e_g^*$ on $[T_L, G_{\mathrm{tg}}]$. Differentiating under the integral sign gives
$$-u'(t) = \frac{\kappa}{2\pi}\int_{y_1}^1 \frac{dy}{\sqrt{(y^2 - t)(y^2 - \varepsilon)}} \ge \frac{\kappa}{2\pi}\int_{y_1}^1 \frac{dy}{y^2} = \frac{\kappa}{2\pi}\left(\frac{1}{y_1} - 1\right) \ge \kappa L_\beta > 0,$$
so $u$ is $C^1$ and strictly decreasing with $u(T_L) - u(G_{\mathrm{tg}}) \ge \kappa L_\beta(G_{\mathrm{tg}} - T_L) > 2$. Put $n_{\min} := \lceil u(G_{\mathrm{tg}}) \rceil$ and $n_{\max} := \lfloor u(T_L) \rfloor - 1$. The count of full integer level intervals satisfies
$$1 \le K := n_{\max} - n_{\min} + 1 = \lfloor u(T_L) \rfloor - \lceil u(G_{\mathrm{tg}}) \rceil \le u(T_L) - u(G_{\mathrm{tg}}) = \kappa D \le \kappa D_{\min},$$
with zero $+1$ endpoint overshoot (using $\lfloor A \rfloor - \lceil B \rceil \le A - B$). For each $n \in \{n_{\min}, \dots, n_{\max} + 1\}$, let $t_n^* \in [T_L, G_{\mathrm{tg}}]$ be the unique root of $u(t_n^*) = n$. The half-open intervals $I_n := (t_{n+1}^*, t_n^*]$ ($n = n_{\min}, \dots, n_{\max}$) are pairwise disjoint subsets of $(T_L, G_{\mathrm{tg}}] \subset [T_L, G_{\mathrm{tg}}]$, and on every $I_n$ the exact identity $\{u(t)\} = u(t) - n =: g_n(t)$ holds at every point including the right endpoint $t_n^*$ (where both equal $0$), while $t_{n+1}^*$ is excluded from $I_n$ and assigned to $I_{n+1}$; hence no eigenvalue landing on a level boundary is double-counted or misassigned regardless of multiplicity.

Because $M(t)$ is right-continuous and jumps by the exact multiplicity of each $t_m$, exact Lebesgue-Stieltjes summation by parts on $(t_{n+1}^*, t_n^*]$ with $g_n(t_n^*) = 0$, $g_n(t_{n+1}^*) = 1$, and $\Delta M(t) := M(t) - 2\kappa\sigma(t)$ gives
$$\sum_{t_m \in I_n} \{u(t_m)\} = \int_{(t_{n+1}^*, t_n^*]} g_n(t)\,dM(t) = 2\kappa\int_{t_{n+1}^*}^{t_n^*} g_n(t)\sigma'(t)\,dt - \Delta M(t_{n+1}^*) + \int_{t_{n+1}^*}^{t_n^*} \Delta M(t)\,(-g_n'(t))\,dt.$$
Changing variable to $x = \sigma(t) \in [x_{n+1}, x_n]$ ($x_j := \sigma(t_j^*)$) and setting $f_n(x) := g_n(\sigma^{-1}(x))$, we have $\beta_{\mathrm{ann}}'(t) < 0$, $\beta_{\mathrm{ann}}''(t) = -\frac{1}{4\pi}\int_{y_1}^1 (y^2 - t)^{-3/2}(y^2 - \varepsilon)^{-1/2}\,dy < 0$, $\sigma'(t) > 0$, and $\sigma''(t) = -\frac{1}{2\pi}\int_0^{\pi/2}(t - \varepsilon\cos^2\eta)^{-3/2}\,d\eta < 0$, so both terms in
$$f_n''(x) = \frac{\kappa}{(\sigma'(t))^3}\bigl(\beta_{\mathrm{ann}}''(t)\sigma'(t) - \beta_{\mathrm{ann}}'(t)\sigma''(t)\bigr) < 0$$
are strictly negative. By concavity of $f_n$ with $f_n(x_{n+1}) = 1$ and $f_n(x_n) = 0$, the graph lies above its chord and $2\kappa\int_{x_{n+1}}^{x_n} f_n(x)\,dx \ge \kappa(x_n - x_{n+1})$. By Part 1, $|\Delta M(t)| \le 1 + 2\varepsilon_a(\kappa, t) \le 1 + 2\varepsilon_a$ throughout $[T_L, G_{\mathrm{tg}}]$ (including $t_{n+1}^*$), and $\int_{t_{n+1}^*}^{t_n^*} (-g_n'(t))\,dt = 1$, so the error on each $I_n$ has magnitude at most $2(1 + 2\varepsilon_a) = 2 + 4\varepsilon_a$. Dropping the nonnegative contributions of the two partial boundary intervals $[T_L, t_{n_{\max}+1}^*]$ and $(t_{n_{\min}}^*, G_{\mathrm{tg}}]$ and summing over $n = n_{\min}, \dots, n_{\max}$ telescopes the main term:
$$\sum_{t_m \in [T_L, G_{\mathrm{tg}}]} \{u(t_m)\} \ge \kappa\bigl(\sigma(t_{n_{\min}}^*) - \sigma(t_{n_{\max}+1}^*)\bigr) - (2 + 4\varepsilon_a) K.$$
Finally, $-u'(t) \ge \kappa L_\beta$ implies $G_{\mathrm{tg}} - t_{n_{\min}}^* \le (n_{\min} - u(G_{\mathrm{tg}}))/(\kappa L_\beta) < d$ and $t_{n_{\max}+1}^* - T_L \le (u(T_L) - (n_{\max} + 1))/(\kappa L_\beta) < d$, so $t_{n_{\min}}^* > G_{\mathrm{tg}} - d$ and $t_{n_{\max}+1}^* < T_L + d$. Since $\sigma$ is strictly increasing and $\sqrt{t - \varepsilon_H} \le \sqrt{t - \varepsilon} \le \sigma(t) \le \sqrt{t}$ on $[\varepsilon_H, 1]$, we obtain $\sigma(t_{n_{\min}}^*) - \sigma(t_{n_{\max}+1}^*) \ge \sqrt{A_2} - \sqrt{B_2}$. Combining with $K \le \kappa D_{\min}$ proves Part 3, matching `gm - ls` in `outer_low_h_cert.c:225-242` and `outer_halfplane_cert.c:271-288` identically.

Before proving Part 4, we record how Parts 1 and 3 enter `bn` in `Ebound`$(\kappa)$: the outer region $[T_4, 1)$ supplies the drift $-\frac{1}{4}(M(1) - M(T_4)) = -\frac{1}{4}M(1) + \frac{1}{4}M(T_4)$, where $\frac{1}{4}M(T_4) \le \frac{1}{2}M(T_4)$ conservatively accounts for the $+0.5$ per inner mode in `G_BI` and `bn`. Because `valid`$(\kappa)$ enforces $T_6 - 3/\kappa^2 \ge \max(Y_{\mathrm{top}}, 50\varepsilon_H)$ and $H' \ge 5.25$ gives $\varepsilon_H < 1.11 \times 10^{-4}$ while $Y_{\mathrm{top}} > 2 \times 10^{-3}$ in every bouncing-mode cell, we have $\frac{\pi}{2}\kappa^2 (T_4 - \varepsilon)^{3/2}/\sqrt{T_4} > 20 > 1$ and $\frac{\pi}{2}\kappa^2 (G_{\mathrm{tg}} - \varepsilon)^{3/2}/\sqrt{G_{\mathrm{tg}}} > 140 > 1$. Hence the convexity gaps $2\kappa(\sqrt{T_4} - \sigma(T_4)) \ge \kappa\varepsilon/(2\sqrt{T_4})$ and $2\kappa(\sigma(G_{\mathrm{tg}}) - \sqrt{G_{\mathrm{tg}} - \varepsilon_H}) \ge \kappa\varepsilon/(2\sqrt{G_{\mathrm{tg}}})$ dominate $2\varepsilon_a(\kappa, T_4)$ and $2\varepsilon_a(\kappa, G_{\mathrm{tg}})$ respectively, yielding $M(T_4) \le 2\kappa\sqrt{T_4} + 1$ and $M(T_4) - M(G_{\mathrm{tg}}) \le 2(\kappa(\sqrt{T_4} - \sqrt{G_{\mathrm{tg}} - \varepsilon_H}) + 1) = n_g$. Splitting inner modes at $G_{\mathrm{tg}}$, applying Part 1 on $[0, G_{\mathrm{tg}}]$ and Lemma 1 on $(G_{\mathrm{tg}}, T_4)$, and subtracting Part 3's saving on $[T_L, G_{\mathrm{tg}}]$ gives `bn` term-for-term.

**Part 4.** Suppose `Fpos`$(\kappa_0)$ succeeds on a $y_1^2$-cell at $\kappa_0 > 0$. First, `valid`$(\kappa)$ persists for every $\kappa \ge \kappa_0$, because $T_6 - 3/\kappa^2$ and $\kappa(\sqrt{T_4} - \sqrt{T_6})$ increase strictly with $\kappa$ while $\varepsilon_a(\kappa, T_6)$ decreases strictly. Second, freeze all valid auxiliary parameters at their certified $\kappa_0$-values: on each outer piece $PC[i]$, freeze the Vaaler harmonic cutoff $H_i^* := H_i(\kappa_0)$ (admissibility $H_i^* m_i / \kappa \le \pi/4$ relaxes as $\kappa$ grows); in `outer_halfplane_cert.c`, if `vaal_all` is selected, freeze its harmonic cutoff $h^* := h(\kappa_0)$ and crossing splitting radii $\{\theta_j^* := \theta_j(\kappa_0)\} \subset (0, 1/2]$; in `inn`, if `l22` is selected, freeze the split level $T_1^* := T_1(\kappa_0) \in (\varepsilon_H, (\sqrt{T_4} - \frac{1}{2\kappa_0})^2)$ (which remains admissible since $\sqrt{T_4} - \frac{1}{2\kappa}$ increases with $\kappa$); and if bouncing-mode splitting `bn < G_BI` is selected, freeze the valid constant radial error $e_g^* := A_g/\kappa_0 < \delta_r$ (valid for all $\kappa \ge \kappa_0$ since $A_g/\kappa \le e_g^*$, and $e_g^*$ cancels identically from $u'$ and $u(T_L^*) - u(G_{\mathrm{tg}})$ in Part 3) together with the lower cutoff $T_L^* := T_L(\kappa_0) \in (\varepsilon_H, G_{\mathrm{tg}})$ whenever `ga.lo > 0` is subtracted.

Let $\widetilde{E}(\kappa)$ be the resulting valid error bound at $\kappa \ge \kappa_0$, so $\widetilde{E}(\kappa_0) = E_{\mathrm{bound}}(\kappa_0) < \frac{1}{2}\sqrt{1 - \varepsilon_H}\,\kappa_0$. Dividing by $\kappa$, every constituent term of $\widetilde{E}(\kappa)/\kappa$ is nonincreasing on $[\kappa_0, \infty)$:
- for each piecewise Vaaler term $V(\kappa, H_i^*)/\kappa$, $\frac{D_i}{2(H_i^*+1)} + \frac{1}{2(H_i^*+1)\kappa}$ plus $O(\kappa^{-1/2})$ and $O(\kappa^{-1})$ terms are strictly decreasing;
- for `vaal_all`$(\kappa; h^*, \{\theta_j^*\})/\kappa$, the leading term $\frac{D_{\mathrm{tot}}}{2(h^*+1)} + \frac{1}{2(h^*+1)\kappa}$, near-crossing terms $\frac{b_j - a_j}{h m_j} + \frac{1}{\kappa}$, and far terms $\frac{1}{\kappa}(\frac{2}{\pi d_j} + 1)$ are all nonincreasing;
- for `eshift`$(\kappa, a_i)$, `e6` decreases while `tau` and `tl` are nondecreasing, so `er_t` and `ea_t` decrease and $2(D_i + 1/\kappa)\,\texttt{eshift}(\kappa, a_i)$, the sliver terms, and $4/\kappa$ all decrease strictly;
- `inn`$(\kappa)/\kappa$ is either constant ($5\,\texttt{bdiff}$) or strictly decreasing ($c\,\mathrm{bd}(T_1^*) + 2\varepsilon_a(\kappa, T_1^*)\mathrm{bd}((\sqrt{T_4} + \frac{1}{2\kappa})^2) + \frac{2 - r}{8 r \kappa}$);
- with $e_g^*$ frozen, $(2\sqrt{T_4} + 1/\kappa)(\delta_r + \frac{1}{2})$, $(2\sqrt{T_4} + 1/\kappa)(e_g^* + \frac{1}{2})$, and $2(\sqrt{T_4} - \sqrt{G_{\mathrm{tg}} - \varepsilon_H} + 1/\kappa)_+(\delta_r - e_g^*)$ are all strictly decreasing;
- for the subtracted saving $-\texttt{ga}(\kappa; T_L^*)/\kappa$, as $\kappa$ grows $d(\kappa) = (\kappa L_\beta)^{-1}$ decreases, so $A_2(\kappa) = G_{\mathrm{tg}} - d(\kappa) - \varepsilon_H$ increases, $B_2(\kappa) = T_L^* + d(\kappa)$ decreases, $\sqrt{A_2(\kappa)} - \sqrt{B_2(\kappa)}$ strictly increases, and $(2 + 4\varepsilon_a(\kappa, T_L^*)) D_{\min}$ strictly decreases, whence $\texttt{ga}(\kappa; T_L^*)/\kappa$ strictly increases (staying positive for all $\kappa \ge \kappa_0$) and $-\texttt{ga}(\kappa; T_L^*)/\kappa$ strictly decreases.

Hence $\widetilde{E}(\kappa)/\kappa \le \widetilde{E}(\kappa_0)/\kappa_0 < \frac{1}{2}\sqrt{1 - \varepsilon_H}$ for every $\kappa \ge \kappa_0$, proving $N_D(\kappa; \tilde{\Omega}) < W(\kappa; \tilde{\Omega})$ on the cell for all $\kappa \ge \kappa_0$. Since the geometric cells in `tail_row` (rounded downward at each $Y_a = \lfloor Y_{\mathrm{top}}/1.05 \rfloor_{\downarrow}$ down to the final `G_BMODE = 0` cell $Y_{\mathrm{top}} \le 2 \times 10^{-3}$) cover $(0, Y_b]$ with zero gaps and $\kappa_{\mathrm{tail}} = \max_c \kappa_0^{(c)}$, the inequality holds for all $y_1^2 \in (0, Y_b]$ and all $\kappa \ge \kappa_{\mathrm{tail}}$.

```{=latex}
\end{proof}
```

Combining the analytic bounds of Lemmas 3 and 4 with the quadrant monotonicity of $\bar{\delta}(x, y)$ closes both unbounded outer regimes simultaneously.

```{=latex}
\begin{theorem}[Unbounded Thick Half-Plane and Large-$\mu_1$ Complement Closure]\label{thm:unbounded}
```

*Define the piecewise-constant 25-band stairstep envelope $M_{\mathrm{out}}(h)$ on $h \in [h_{\mathrm{thin}}, 5.25)$ by Table 3. Then $N_D(k; \Omega(\mu_1, \mu_1 + h)) \le W(k; \Omega(\mu_1, \mu_1 + h))$ holds unconditionally for all $k \ge 0$ throughout:*

1. *(Regime 2, Thick half-plane): every $\mu_1 \in [0, \infty)$ and every $h \ge H_{\mathrm{out}} := 5.25$;*
2. *(Regime 3, Large-$\mu_1$ complement): every $h \in [h_{\mathrm{thin}}, 5.25)$ and every $\mu_1 \ge M_{\mathrm{out}}(h)$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-3
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

On $h \in [0.25, 5.25]$ (`outer_halfplane_cert.c`), five touching count strips ($P_0, \dots, P_4$, totaling $2{,}328$ blocks in `results/outer_halfplane_blocks.txt`, `g_bad = 0`) stitch cleanly to the Lemma 3 and Lemma 4 Vaaler/Kusmin-Landau/bouncing-mode confocal tail: at $M = 0$ (using Lemma 1's turning-point constant $\delta_r = 1.4253$, valid unconditionally down to $\mu_1 = 0$), the row $H_j = 5.25$ certifies with $\kappa_{\mathrm{tail}} = 18{,}653.9$ and $\text{vaaler\_from} = 976.726$, closing all $\mu_1 \ge 0, h \ge 5.25$ by the quadrant monotonicity of $\bar{\delta}(x, y)$ above; for $M \ge 1/16$ (using Lemma 1's double-Dirichlet constant $\delta_r^D = 1.2695$), all $40$ uniform $1/8$-step rows on $[0.25, 5.25)$ certify with zero failures across all $1{,}411$ bouncing-mode cells. On $h \in [0.03125, 0.25]$ (`outer_low_h_cert.c`), the certifier is completely self-contained with zero external dependencies: it directly certifies the same five touching base sub-strips $P_0, \dots, P_4$ ($2{,}328$ blocks on $[0, e^{-0.5}]$) together with seven per-strip count partitions ($S_0, \dots, S_6$, totaling $5{,}888$ blocks on $[e^{-0.5}, e^{-0.0625}]$), for $8{,}216$ self-contained outer count blocks (`results/outer_low_h_blocks.txt`, `g_bad = 0`), certifying $8$ low-$h$ staircase rows across all $977$ bouncing-mode cells and yielding $M_{\mathrm{out}}(h) \le 7.1875$ on $[0.15350, 0.1875)$ (from $H_j = 0.125$, $\kappa_{\mathrm{tail}} = 155{,}509$, where Lemma 4's saving reduces the top-cell radial budget from $0.9903\kappa$ to $0.2455\kappa < 0.5\kappa$) and $M_{\mathrm{out}}(h) \le 7.125$ on $[0.1875, 0.25)$ (from $H_j = 0.1875$, $\kappa_{\mathrm{tail}} = 150{,}844$, reducing the top-cell radial budget from $0.9304\kappa$ to $0.2679\kappa < 0.5\kappa$) by quadrant monotonicity (and $M_{\mathrm{out}}(0.25) \le 6.375$, tightened to $6.25$ by `outer_halfplane_cert.c`). Every hypothesis of Lemma 4 holds across all $985$ cells of `outer_low_h_fronts.txt` and all $1{,}452$ cells of `outer_halfplane_fronts.txt`, and Lemma 4(4) extends `Fpos` from each cell's certified threshold to all $\kappa \ge \kappa_{\mathrm{tail}}$. In `results/outer_r3_parity.log`, byte-identical `-O0 == -O2 == UBSan` parity is verified across all three join transcripts (`results/outer_halfplane_hout.txt`, `results/outer_halfplane_fronts.txt`, `results/outer_low_h_fronts.txt`) plus the boundary (`b = 0..3`) and top count-block samples of every strip $P_0, \dots, P_4$ (including `outer_halfplane_cert.c` mode `C` == `outer_low_h_cert.c` mode `B`) and $S_0, \dots, S_6$, with all four `-O0`/`-O2` binaries audited at `FMA = 0`, `hwsqrt = 0`, `x87 = 0`, `libm = 0`. Combining Theorems 2 and 3 reduces the entire unbounded half-plane $[0, \infty) \times (0, \infty)$ with zero gaps to the compact 25-band stairstep
$$K_{\mathrm{rem}} := \bigl\{(\mu_1, h) : h_{\mathrm{thin}} \le h < 5.25,\ 0 \le \mu_1 < M_{\mathrm{out}}(h)\bigr\}, \qquad \mathrm{Area}(K_{\mathrm{rem}}) = 15.1897.$$
Every band endpoint and monotonicity property of Table 3 is checked by exact rational `decide` in `lean/PolyaConfocalFull2D/SeamCover.lean` (`kremBands_contiguous`, `kremBands_monotone`, `krem_area_bounds`).

```{=latex}
\end{proof}
```

| $h$ Band | $M_{\mathrm{out}}(h)$ Cap | Area | $h$ Band | $M_{\mathrm{out}}(h)$ Cap | Area |
|------------------|----------:|--------:|------------------|----------:|--------:|
| $[0.15350, 0.1875)$ | $7.1875$ | $0.2444$ | $[2.25, 2.50)$ | $3.1875$ | $0.7969$ |
| $[0.1875, 0.25)$ | $7.1250$ | $0.4453$ | $[2.50, 2.75)$ | $2.9375$ | $0.7344$ |
| $[0.25, 0.375)$ | $6.2500$ | $0.7813$ | $[2.75, 3.00)$ | $2.6875$ | $0.6719$ |
| $[0.375, 0.50)$ | $5.8750$ | $0.7344$ | $[3.00, 3.25)$ | $2.4375$ | $0.6094$ |
| $[0.50, 0.625)$ | $5.5000$ | $0.6875$ | $[3.25, 3.50)$ | $2.1875$ | $0.5469$ |
| $[0.625, 0.75)$ | $5.3750$ | $0.6719$ | $[3.50, 3.75)$ | $1.8750$ | $0.4688$ |
| $[0.75, 0.875)$ | $5.1250$ | $0.6406$ | $[3.75, 4.00)$ | $1.6250$ | $0.4063$ |
| $[0.875, 1.00)$ | $5.0000$ | $0.6250$ | $[4.00, 4.25)$ | $1.3750$ | $0.3438$ |
| $[1.00, 1.25)$ | $4.6250$ | $1.1563$ | $[4.25, 4.50)$ | $1.1250$ | $0.2813$ |
| $[1.25, 1.50)$ | $4.3750$ | $1.0938$ | $[4.50, 4.75)$ | $0.8750$ | $0.2188$ |
| $[1.50, 1.75)$ | $4.0000$ | $1.0000$ | $[4.75, 5.00)$ | $0.6250$ | $0.1563$ |
| $[1.75, 2.00)$ | $3.7500$ | $0.9375$ | $[5.00, 5.25)$ | $0.3125$ | $0.0781$ |
| $[2.00, 2.25)$ | $3.4375$ | $0.8594$ | **Total $K_{\mathrm{rem}}$ (25 bands)** | **$\max 7.1875$** | **$15.1897$** |

: Exact 25-band compact stairstep remainder $K_{\mathrm{rem}}$ left after closing the global thin strip ($h \le 0.15350$), the thick half-plane ($h \ge 5.25$), and the large-$\mu_1$ complement ($\mu_1 \ge M_{\mathrm{out}}(h)$).

Having sealed every unbounded direction of $[0, \infty) \times (0, \infty)$, the entire remaining problem lies inside the bounded compact stairstep $K_{\mathrm{rem}}$ of area $15.1897$.

# Global All-Frequency Angular Mathieu Bound and $K_{\mathrm{tail}} \le 340$ {#sec.ktail}

To close the compact remainder $K_{\mathrm{rem}}$ completely on CPU without resorting to expensive two-dimensional box-by-box finite-frequency sweeps, we first compress the asymptotic tail threshold $K_{\mathrm{tail}}(\mu_1, h)$ above which Pólya's inequality holds analytically across all of $K_{\mathrm{rem}}$. The decisive analytic ingredient is an unconditional all-frequency angular Mathieu counting remainder that eliminates high-frequency floors (`k >= 120`) and replaces piecewise Olver bounds (`E_0 = 3.293`) with a sharp uniform bound.

```{=latex}
\begin{lemma}[Global All-Frequency Angular Mathieu Remainder]\label{lem:ang-allk}
```

*For every wavenumber $k > 0$ ($q = k^2/4 > 0$) and every spectral level $b \in \mathbb{R}$ ($\alpha = b/q$), the $2\pi$-periodic angular Mathieu eigenvalue counting function $M(b, q)$ satisfies:*

1. *$M(b, q) \le k A_a(\alpha) + E_{\mathrm{ang}}$ with $E_{\mathrm{ang}} := 1.32$ unconditionally for all $k > 0$ and all $b \in \mathbb{R}$;*
2. *$M(b, q) \le k A_a(\alpha) + E_{\mathrm{rot}}$ with $E_{\mathrm{rot}} := 1.04084$ for all $k > 0$ and all rotating levels $b \ge 2q + 6k$;*
3. *$M(b, q) = 0 \le k A_a(\alpha)$ for all $k > 0$ and all sub-well levels $b < -2q + \sqrt{k^2 + 1} - 1$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-5
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

On $[0, \pi/2]$, the exact four-parity decomposition of the $2\pi$-periodic Mathieu spectrum yields
$$M(b, q) = \left\lfloor \frac{2\theta_N(\pi/2)}{\pi} \right\rfloor + \left\lfloor \frac{2\theta_D(\pi/2)}{\pi} \right\rfloor \le k A_a(\alpha) + \frac{2}{\pi}\bigl(e_N(\pi/2) + e_D(\pi/2)\bigr),$$
where $\theta_N(0) = \pi/2$ and $\theta_D(0) = 0$ are the Neumann and Dirichlet angular Prüfer angles and $e = \theta - \Phi$.

- **Sub-well region ($b < -2q + \sqrt{k^2 + 1} - 1$):** Set $x = \pi/2 - \eta \in [0, \pi/2]$, so that $2q\cos 2\eta + 2q = 4q\sin^2 x = k^2\sin^2 x$. Choose $\beta := \frac{1}{2}(\sqrt{k^2 + 1} - 1) > 0$ (so $4\beta^2 + 4\beta = k^2$) and define the strictly positive function $\phi(x) := \exp(-\beta\sin^2 x)$ on $[0, \pi/2]$. Then $\phi'(x) = -\beta\sin(2x)\,\phi(x)$ vanishes identically at both endpoints $x = 0$ and $x = \pi/2$, and
  $$-\frac{\phi''(x)}{\phi(x)} + k^2\sin^2 x = 2\beta + (k^2 - 4\beta - 4\beta^2)\sin^2 x + 4\beta^2\sin^4 x = (\sqrt{k^2 + 1} - 1) + 4\beta^2\sin^4 x \ge \sqrt{k^2 + 1} - 1.$$
  Integrating by parts for any $u \in H^1(0, \pi/2)$ (with zero boundary terms since $\phi'(0) = \phi'(\pi/2) = 0$) gives the Picone-Barta identity
  $$\int_0^{\pi/2}\bigl(|u'|^2 + k^2\sin^2 x\,|u|^2\bigr)\,dx = \int_0^{\pi/2}\left|u' - \frac{\phi'}{\phi}u\right|^2 dx + \int_0^{\pi/2}\left(-\frac{\phi''}{\phi} + k^2\sin^2 x\right)|u|^2\,dx \ge (\sqrt{k^2 + 1} - 1)\int_0^{\pi/2}|u|^2\,dx.$$
  Hence $a_0(q) + 2q \ge \sqrt{k^2 + 1} - 1$ for every $k > 0$, proving $M(b, q) = 0$ for all $b < -2q + \sqrt{k^2 + 1} - 1$. In particular, for $k \ge 120$ we have $(\sqrt{k^2 + 1} - 1)/k \ge 0.9917 > 0.63$, discharging Chart 0 ($C_{\mathrm{well}} = (b + 2q)/k \le 0.63$) of `angular_highk_cert.c`.
- **Rotating tail ($b \ge 2q + 6k$):** Here $Q(\eta) = b - 2q\cos 2\eta > 0$ everywhere on $[0, \pi/2]$, the Prüfer weight $\rho(\eta) = \sin(2\eta)/(k(\alpha - 2\cos 2\eta)^{3/2}/2)$ is unimodal with $\rho(0) = \rho(\pi/2) = 0$ and $\rho_{\max} \le (3\sqrt{3} C_W)^{-1}$ where $C_W := \sigma(\alpha - 2)/2 = (b - 2q)/k \ge 6$ (matching `angular_highk_cert.c` and `angular_allk_cert.c`). Integration by parts yields $e_N(\pi/2) \le \pi/2 + \rho_{\max}$ and $e_D(\pi/2) \le \rho_{\max}$, hence $M - F \le 1 + \frac{4}{3\sqrt{3}\pi \cdot 6} < 1.040839 < 1.04084$ for all $k > 0$.
- **High-frequency transition ($k \ge 120$):** `angular_highk_cert.c` integrates both $\theta_N$ and $\theta_D$ simultaneously across three overlapping charts (Chart 2 Weber separatrix $C_W \in [-16, 6]$, Chart 3 well bottom $C_{\mathrm{well}} \in [0.63, 16]$, Chart 4 Airy bulk), certifying $E_{\mathrm{ang}} \le 1.319808 < 1.32$ across $369$ adaptive boxes (`nfail = 0`, `-O0 == -O2`).
- **Low-frequency transition ($0 < k \le 120$):** On $k \in (0, 0.15]$, the elementary spectral shift bound gives $M - F \le 1 + 2k \le 1.30 < 1.32$. On the compact transition strip $k \in [0.15, 120]$, $b + 2q \in [\sqrt{k^2 + 1} - 1, k^2 + 6k]$, `angular_allk_cert.c` encloses $F(b, q)$ via zero-`libm` Gauss arithmetic-geometric-mean complete elliptic integrals $K(m), E(m)$ and upper-bounds $M(b, q)$ via outward-rounded interval tridiagonal Sturm counting with Schur-complement tail pads, certifying $E_{\mathrm{ang}} \le 1.319988 < 1.32$ across `96,767` leaves and `194,507` Sturm evaluations (`g_bad = 0`, `fail = 0`, `-O0 == -O2 == UBSan`).

```{=latex}
\end{proof}
```

Combining Lemma 1's unconditional Dirichlet radial offset $\tau_D := 0.2667$ (exceeding $C_D^* \le 0.266656$ and distinct from Lemma 2's thin-strip offset $\tau_{\mathrm{thin}} = 0.40$; logged locally under `TAU_U` in `global_ktail_cert.c` and `core_ktail_cert.c`) with Lemma 5 yields three analytic frequency tiers $(K_{\min}, A_{\mathrm{br}}) \in \{(120, 2.20), (20, 3.20), (4, 8.00)\}$, sharpened by two exact analytic identities:

1. **Zero-box-spread perimeter-offset identity:** Using $A_a(\cosh 2\mu_2) = I(\mu_2)/\pi$, whenever the interval monotonicity condition
   $$(1 - 2\tau_D)\sinh\mu_2^- \ge \frac{E_{\mathrm{rot}}}{\pi}\cosh\mu_2^- + (E_{\mathrm{ang}} - E_{\mathrm{rot}})\frac{A_{\mathrm{br}} + 2}{4\pi\cosh\mu_2^-}$$
   holds, the lower perimeter drift coefficient $c_{\mathrm{avg}}$ is evaluated at the single corner $(\mu_1^-, \mu_2^-)$ with zero $\mu_2$ box-spread loss.
2. **Signed concavity and column-split cancellation:** On $[2, \cosh 2\mu_1]$ the radial action satisfies $g''(x) < 0$ identically (zero positive total variation), the Euler-Maclaurin jump factor sharpens from $1/2$ to $1/8$, and whenever row-sum drift weakens near the slit or thick interior, splitting angular modes at $M_{\mathrm{cut}} = 2j_0 - 1$ cancels the leading $\pm k A_a(\alpha_*) \cdot k P(\alpha_*)$ boundary terms identically (verified algebraically in Lean as `column_split_boundary_cancel`).

Incorporating both identities into an outward-rounded adaptive quadtree search over the $829$ seed tiles of $K_{\mathrm{rem}}$ compresses the asymptotic tail threshold uniformly across the entire compact remainder, giving Theorem 4.

```{=latex}
\begin{theorem}[Global Asymptotic Tail Bound $K_{\mathrm{tail}} \le 340$ on $K_{\mathrm{rem}}$]\label{thm:ktail}
```

*Across every point $(\mu_1, h) \in K_{\mathrm{rem}}$ (including the focal-slit boundary $\mu_1 = 0$), the zero-`libm` certifier `global_ktail_cert.c` certifies an explicit piecewise-constant threshold $K_{\mathrm{tail}}(\mu_1, h) \le 340$ across $1{,}996$ gap-free leaf boxes (`fail = 0`, median $24$, $h \ge 1.0$ max $200$, focal slit $\mu_1 = 0$ max $330$) such that $N_D(k; \Omega(\mu_1, \mu_1 + h)) \le W(k; \Omega(\mu_1, \mu_1 + h))$ holds unconditionally for all $k \ge K_{\mathrm{tail}}(\mu_1, h)$. Refining the $148$ core seeds with $\mu_1 + h < 2.00$ (`core_ktail_cert.c`) yields $721$ certified leaves (`fail = 0`) whose rescaled wavenumber ceiling $\kappa_{\mathrm{hi}} := K_{\mathrm{tail}}\cosh\mu_2$ satisfies $\kappa_{\mathrm{hi}} \le 655.94$ throughout $K_{\mathrm{core}}$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-4
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

Combining the unconditional Dirichlet radial remainder $\tau_D = 0.2667$ of Lemma 1 with the all-frequency angular remainder $E_{\mathrm{ang}} \le 1.32$ and rotating-row bound $E_{\mathrm{rot}} \le 1.04084$ of Lemma 5, together with the zero-box-spread perimeter-offset identity and signed-concavity column-split cancellation above, yields an explicit outward-rounded sufficient condition for $N_D(k; \Omega(\mu_1, \mu_1 + h)) \le W(k; \Omega(\mu_1, \mu_1 + h))$ on any box $[\mu_1^-, \mu_1^+] \times [h^-, h^+]$ and frequency tier $k \ge K_{\mathrm{tail}}$. Executing the zero-`libm` quadtree certifier `global_ktail_cert.c` across all $829$ seed tiles of $K_{\mathrm{rem}}$ terminates with $1{,}996$ certified leaves (`fail = 0`, global maximum $K_{\mathrm{tail}} \le 340$, focal-slit maximum $330$, median $24$, `-O0 == -O2`). Independently, refining the $148$ core seeds with $\mu_1 + h < 2.00$ via `core_ktail_cert.c` optimizes directly for the rescaled wavenumber ceiling $\kappa_{\mathrm{hi}} = K_{\mathrm{tail}}\cosh(\min(\mu_2, 2))$: this permits slightly larger unscaled $K_{\mathrm{tail}}$ (up to $392$ on small-$\mu_2$ leaves where $\cosh\mu_2$ is near $1$, separate from the global $K_{\mathrm{tail}} \le 340$ certificate) while guaranteeing $\kappa_{\mathrm{hi}} \le 655.94 < 660$ across all $721$ refined core leaves (`fail = 0`, `-O0 == -O2`).

```{=latex}
\end{proof}
```

Figure 2 displays the certified global $K_{\mathrm{tail}}$ distribution across all $1{,}996$ leaves of $K_{\mathrm{rem}}$ alongside the refined core wavenumber envelope $\kappa_{\mathrm{hi}}(\varepsilon)$ versus the closed 1D slice caps.

\begin{figure}[H]
\centering
\includegraphics[width=0.78\linewidth]{figures/fig2_ktail_and_core_profile.pdf}
\caption{Certified asymptotic tail compression across $K_{\mathrm{rem}}$ and $K_{\mathrm{core}}$. (a) Certified $K_{\mathrm{tail}}(\mu_1, h) \le 340$ across all 1,996 leaves covering $K_{\mathrm{rem}}$ (\texttt{global\_ktail\_cert.c}; median 24, focal-slit maximum 330, global maximum 340); the dashed magenta line marks the seam $\mu_1 + h = 2$. (b) Refined core leaf ceiling $\kappa_{\mathrm{hi}}(\varepsilon)$ across 721 leaves (\texttt{core\_ktail\_cert.c}, dashed magenta, peaking at $655.94$) strictly enclosed below the certified 1D $(\varepsilon, \kappa)$ closure slice cap (\texttt{core\_closure\_cert.c}, solid blue, peaking at $660$) across the entire core eccentricity range from the seam $\mu_2 = 2$ ($\varepsilon \approx 0.07065$) to the tip $\mu_2 = 0.15350$ ($\varepsilon \approx 0.97680$).}
\label{fig:ktail}
\end{figure}

<!-- audio-description
A two-panel figure. Panel (a) shows a color-coded tiling of the bounded staircase K_rem in the (mu_1, h) plane displaying the certified asymptotic tail threshold K_tail <= 340 across 1,996 leaves, with cooler shades (median 24) in the interior and warmer shades peaking at 330 along the focal slit mu_1 = 0 and 340 near the lower corner, separated by a dashed magenta diagonal at mu_1 + h = 2. Panel (b) plots rescaled wavenumber kappa from 0 to 720 against eccentricity epsilon = sech^2(mu_2) from 0.07 to 0.98: a dashed magenta curve showing the certified leaf ceiling kappa_hi (peaking at 655.94) sits strictly underneath a solid blue piecewise-constant curve showing the closed 1D slice caps (peaking at 660) across all ten epsilon bands.
-->

Every one of the ten $\varepsilon$-bands spanning $K_{\mathrm{core}}$ has its certified leaf ceiling $\kappa_{\mathrm{hi}}$ strictly below the corresponding closed slice cap with comfortable margin. Table 4 records the exact per-band maxima across all ten $\varepsilon$-bands of $K_{\mathrm{core}}$ (reproduced from `results/core_ktail.txt` by `verify_seam_and_algebra.py`): "Mid." counts leaves by $\varepsilon$-midpoint (summing to all $721$ leaves without double counting), while "Int." counts every leaf intersecting the band (defining each band's $\max \kappa_{\mathrm{hi}}$; full-precision stitch maximum $655.94$).

| $\varepsilon = \mathrm{sech}^2(\mu_2)$ Band | Mid. | Int. | Max $\kappa_{\mathrm{hi}}$ | Cap | Margin |
|-------------------------|-----:|-----:|------------:|----:|-------:|
| $[0.07060, 0.10000]$ | 147 | 169 | $584.5$ | $590$ | $+5.5$ |
| $[0.10000, 0.11500]$ | 52 | 110 | $625.9$ | $630$ | $+4.1$ |
| $[0.11500, 0.14500]$ | 77 | 120 | $655.9$ | $660$ | $+4.1$ |
| $[0.14500, 0.16500]$ | 42 | 70 | $583.4$ | $590$ | $+6.6$ |
| $[0.16500, 0.22000]$ | 76 | 109 | $518.2$ | $525$ | $+6.8$ |
| $[0.22000, 0.32000]$ | 89 | 128 | $493.1$ | $500$ | $+6.9$ |
| $[0.32000, 0.62000]$ | 181 | 205 | $468.1$ | $475$ | $+6.9$ |
| $[0.62000, 0.92000]$ | 54 | 67 | $440.3$ | $445$ | $+4.7$ |
| $[0.92000, 0.96000]$ | 3 | 6 | $377.0$ | $385$ | $+8.0$ |
| $[0.96000, 0.97682]$ (tip) | 0 | 2 | $290.9$ | $300$ | $+9.1$ |

: Certified core leaf wavenumber ceilings $\kappa_{\mathrm{hi}} = K_{\mathrm{tail}}\cosh(\min(\mu_2, 2))$ across all ten $\varepsilon$-bands of $K_{\mathrm{core}}$ (`results/core_ktail.txt`, 721 leaves) compared against the Section 6 slice caps.

Because $\kappa_{\mathrm{hi}}$ stays below $660$ everywhere inside $K_{\mathrm{core}}$ and below $3{,}300$ across the entire outer compact zone $\mu_2 \ge 2.00$, the remaining finite-frequency verification collapses to a fast one-dimensional sweep in $(\varepsilon, \kappa)$.

# Regimes 4 and 5: One-Dimensional Closure of $K_{\mathrm{rem}}$ and Global Seam Stitching {#sec.compact}

## Normalized Confocal Inclusion and Exact Area Excess {#sec.conf-inclusion}

The breakthrough that eliminates two-dimensional $(\mu_1, h)$ box-tiling over $K_{\mathrm{rem}}$ is that the rescaled confocal annulus $\tilde{\Omega}(\rho, \varepsilon)$ depends on geometry solely through the two normalized parameters $(\rho, \varepsilon)$ and is strictly nested under decreasing $(\rho, \varepsilon)$.

```{=latex}
\begin{lemma}[Normalized Confocal Inclusion Monotonicity and Area Excess]\label{lem:conf-inc}
```

*Let $0 \le \varepsilon_a \le \varepsilon_b < 1$, $0 \le \rho_a \le \rho_b \le \sqrt{1 - \varepsilon_b}$, and $0 \le \kappa_a \le \kappa_b$. Then for every $(\kappa, \rho, \varepsilon) \in [\kappa_a, \kappa_b] \times [\rho_a, \rho_b] \times [\varepsilon_a, \varepsilon_b]$:*

1. *(Exact area excess):* The normalized area excess of the circumscribed circular annulus $A(\rho, 1)$ over $\tilde{\Omega}(\rho, \varepsilon)$ is
   $$\mathrm{Ex}(\rho, \varepsilon) := \frac{|A(\rho, 1)| - |\tilde{\Omega}(\rho, \varepsilon)|}{\pi} = \bigl(1 - \sqrt{1 - \varepsilon}\bigr) + \rho\bigl(\sqrt{\rho^2 + \varepsilon} - \rho\bigr),$$
   which satisfies $0 \le \mathrm{Ex}(\rho, \varepsilon) \le \varepsilon$ whenever $0 \le \rho \le \sqrt{1 - \varepsilon}$.
2. *(Domain inclusion monotonicity):* $\tilde{\Omega}(\rho, \varepsilon) \subseteq \tilde{\Omega}(\rho_a, \varepsilon_a)$, and hence
   $$N_D\bigl(\kappa; \tilde{\Omega}(\rho, \varepsilon)\bigr) \le N_D\bigl(\kappa_b; \tilde{\Omega}(\rho_a, \varepsilon_a)\bigr).$$
3. *(Single-point radial phase decomposition):* For $\kappa_b > 0$, writing $y_1 := \sqrt{\rho_a^2 + \varepsilon_a}$ and $q := \varepsilon_a \kappa_b^2 / 4$, the radial phase integral $\beta_{\mathrm{ann}}(L; y_1, \varepsilon_a) = \beta_{\mathrm{disk}}(L; \varepsilon_a) - \beta_{\mathrm{inner}}(L; y_1, \varepsilon_a)$ vanishes for $L \ge 1$ and is strictly decreasing in $L = (a_m(q) + 2q)/\kappa_b^2$ on $[0, 1)$. Moreover, $g(y) := \sqrt{(y^2 - L)/(y^2 - \varepsilon_a)}$ is identically $1$ at $L = \varepsilon_a$ and strictly concave on $[\sqrt{L}, 1]$ for $L \in (\varepsilon_a, 1)$, while $h(\mu) := \sqrt{\varepsilon_a\cosh^2\mu - L}$ is strictly convex on $[0, \infty)$ for $L < \varepsilon_a$, so midpoint and trapezoidal rules give rigorous outward enclosures while $\beta_{\mathrm{inner}}$ accumulates incrementally as $\rho_a^2$ marches upward from $0$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-6
label: PROVED
certificate: results/verify_seam_and_algebra.txt
-->

```{=latex}
\begin{proof}
```

For Part 1, set $s_1 = \sqrt{1 - \varepsilon}$ and $s_2 = \sqrt{\rho^2 + \varepsilon}$. Since $\rho^2 \le 1 - \varepsilon$, we have $(s_1 s_2)^2 - \rho^2 = (1 - \varepsilon)(\rho^2 + \varepsilon) - \rho^2 = \varepsilon(1 - \varepsilon - \rho^2) \ge 0$, so $\rho \le s_1 s_2$. Multiplying $\varepsilon - \mathrm{Ex}(\rho, \varepsilon)$ by the positive factor $(1 + s_1)(s_2 + \rho)$ yields the exact identity $(1 + s_1)(s_2 + \rho)(\varepsilon - \mathrm{Ex}(\rho, \varepsilon)) = \varepsilon(s_1 s_2 - \rho) \ge 0$, proving $\mathrm{Ex}(\rho, \varepsilon) \le \varepsilon$ (machine-checked in Lean as `areaExcess_le_eps`). For Part 2, the outer semi-axes $(1, \sqrt{1 - \varepsilon})$ increase as $\varepsilon$ decreases while the inner semi-axes $(\sqrt{\rho^2 + \varepsilon}, \rho)$ decrease as both $\rho$ and $\varepsilon$ decrease, giving $\tilde{\Omega}(\rho, \varepsilon) \subseteq \tilde{\Omega}(\rho_a, \varepsilon_a)$ and Dirichlet eigenvalue monotonicity. For Part 3, differentiating under the integral sign confirms $\partial_L \beta_{\mathrm{ann}} < 0$, $g''(y) < 0$ for $L \ge \varepsilon_a$, and $h''(\mu) > 0$ for $L < \varepsilon_a$. Because $\beta_{\mathrm{ann}}$ is decreasing in $L$, only certified lower bounds $s_{\mathrm{lo}}[m] \le a_m(q) + 2q$ at the single point $q = \varepsilon_a \kappa_b^2 / 4$ are required to upper-bound $N_D(\kappa_b; \tilde{\Omega}(\rho_a, \varepsilon_a))$ with zero parameter spread in $q$ or $\varepsilon$.

```{=latex}
\end{proof}
```

## Regime 4: Outer Compact Closure ($\mu_2 \ge 2.00$) {#sec.outer-compact}

Combining Lemma 6 with the global tail bound of Theorem 4 closes the entire outer half of $K_{\mathrm{rem}}$ (where $\mu_2 = \mu_1 + h \ge 2.00$, equivalently $\varepsilon = \mathrm{sech}^2(\mu_2) \le \mathrm{sech}^2(2.00) \approx 0.070651$) through a one-dimensional sweep in $(\varepsilon, \kappa)$ joined seamlessly to circular-annulus perturbation for small $\varepsilon$.

```{=latex}
\begin{theorem}[Outer Compact Region Closure, $\mu_2 \ge 2.00$]\label{thm:outer-compact}
```

*For every $(\mu_1, h) \in K_{\mathrm{rem}}$ with $\mu_2 = \mu_1 + h \ge 2.00$ (equivalently $\varepsilon = \mathrm{sech}^2(\mu_2) \le \mathrm{sech}^2(2.00) \approx 0.070651$) and every $k \ge 0$, $N_D(k; \Omega(\mu_1, \mu_1 + h)) \le W(k; \Omega(\mu_1, \mu_1 + h))$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-5
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

Four zero-`libm` stages close all $\kappa \in [0, \kappa_{\mathrm{hi}}]$ across $\varepsilon \in [0, 0.07080]$ (strictly exceeding $\mathrm{sech}^2(2.00)$):

1. **Low-$\kappa$ disk floor ($\kappa \in [0, 2.40]$):** Zero-`libm` Taylor enclosures verify $J_0(2.40) > 0$ and $J_1 > 0$ on $(0, 2.40]$, so $\lambda_1(\tilde{\Omega}) \ge \lambda_1(\mathbb{D}) = j_{0,1}^2 > 2.40^2$ and $N_D = 0 \le W$ identically.
2. **Circular-annulus perturbation ($\kappa \in [240, 3300]$, $\varepsilon \le 0.00100$):** Mode `--circ` certifies the exact circular margin $M_{\mathrm{circ}}(\kappa_a, \kappa_b) = \min_{\rho^2 \le e^{-2 h_{\mathrm{thin}}}} (W_{\mathrm{circ}}(\kappa_a, \rho) - N_{\mathrm{circ}}(\kappa_b, \rho)) / \kappa_b$ across six $\kappa$-bands ($58{,}559{,}689$ cells, `bad = 0`, `g_bad = 0`), with $4 M_{\mathrm{circ}} \in [0.4359, 1.2376]$. By Lemma 6(1) and the circular-comparison criterion (machine-checked in Lean as `circular_comparison_polya`), $\kappa \mathrm{Ex}(\rho, \varepsilon) \le 4 M_{\mathrm{circ}}$ holds with maximum ratio $0.813093 < 1$.
3. **1D confocal mode-sum sweep ($\varepsilon \in [0, 0.07080]$):** Mode `--conf` directly certifies $N_D(\kappa_b; \tilde{\Omega}(\rho_a, \varepsilon_a)) \le W(\kappa_a; \tilde{\Omega}(\rho_b, \varepsilon_b))$ across $294$ contiguous 1D $\varepsilon$-slices covering $[0, 0.00100] \times [2.4, 240]$ and $[0.00100, 0.07080]$ up to the full Theorem 4 envelope ($133{,}472$ $(\kappa, \varepsilon)$ cells, $109{,}936{,}874$ $(\kappa, \varepsilon, \rho^2)$ cells, `fail = 0`, `g_bad = 0`).
4. **Seam stitch (`--stitch`):** Confirms all $1{,}622$ leaves of Theorem 4 with $\mu_{2,\mathrm{lo}} \ge 2.00$ plus the $\mu_2 \ge 2.00$ sub-region of all $52$ straddling leaves (`1,674/1,674` closed, `fail = 0`, `g_bad = 0`, `max_circ_ratio = 0.813093`).

```{=latex}
\end{proof}
```

With Regime 4 closed across every leaf satisfying $\mu_2 \ge 2.00$, the only remaining portion of the entire half-plane is the compact core triangle $K_{\mathrm{core}}$.

## Regime 5: Core Compact Triangle $K_{\mathrm{core}}$ and Global Seam Stitching {#sec.core}

Extending the one-dimensional $(\varepsilon, \kappa)$ sweep all the way to the focal-slit triangle tip $(\mu_1, h) = (0, h_{\mathrm{thin}})$ ($\varepsilon = \mathrm{sech}^2(0.15350) \approx 0.976803$) requires two exact theorems: an exact tip-vanishing envelope for $\rho$, and Courant-Fischer monotonicity of the shifted Mathieu spectrum so that certified Sturm lower bounds can be cached on a deterministic dyadic $q$-grid without losing rigor.

```{=latex}
\begin{lemma}[Core Envelope and Shifted Mathieu Monotonicity]\label{lem:core-tools}
```

*The following two exact bounds hold across the compact core triangle $K_{\mathrm{core}}$:*

1. *(Exact inner-radius envelope):* For every $(\mu_1, h)$ with $\mu_1 \ge 0$, $h \ge h_{\mathrm{thin}}$, and $\mu_2 = \mu_1 + h$ ($\varepsilon = \mathrm{sech}^2(\mu_2)$),
   $$\rho = \frac{\sinh\mu_1}{\cosh\mu_2} \le \frac{\sinh(\mu_2 - h_{\mathrm{thin}})}{\cosh\mu_2} = \sqrt{1 - \varepsilon}\,\cosh h_{\mathrm{thin}} - \sinh h_{\mathrm{thin}}.$$
   This upper bound is exact (attained at $h = h_{\mathrm{thin}}$), strictly decreasing in $\varepsilon$, and vanishes identically at the triangle tip $\varepsilon = \mathrm{sech}^2(h_{\mathrm{thin}})$.
2. *(Courant-Fischer monotonicity of shifted Mathieu eigenvalues):* Adding $2q I$ to the $2\pi$-periodic angular Mathieu operator $H(q) = -d^2/d\eta^2 + 2q\cos 2\eta$ yields
   $$H(q) + 2q I = -\frac{d^2}{d\eta^2} + 4q\cos^2\eta.$$
   For any $0 \le q_g \le q$, the operator difference $(H(q) + 2q I) - (H(q_g) + 2q_g I) = 4(q - q_g)\cos^2\eta \ge 0$ is positive semidefinite on $L^2(\mathbb{R}/2\pi\mathbb{Z})$. By the Courant-Fischer min-max theorem, every sorted shifted eigenvalue $s_m(q) := a_m(q) + 2q$ is nondecreasing in $q \ge 0$:
   $$s_m(q) \ge s_m(q_g) \ge s_{\mathrm{lo}}[m](q_g) \qquad \forall m \ge 0,\ \forall\, 0 \le q_g \le q.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-7
label: PROVED
certificate: results/verify_seam_and_algebra.txt
-->

```{=latex}
\begin{proof}
```

Part 1 follows from $\sinh\mu_1 = \sinh(\mu_2 - h) \le \sinh(\mu_2 - h_{\mathrm{thin}}) = \sinh\mu_2\cosh h_{\mathrm{thin}} - \cosh\mu_2\sinh h_{\mathrm{thin}}$, dividing by $\cosh\mu_2 > 0$, and substituting $\tanh\mu_2 = \sqrt{1 - \varepsilon}$; at $\mu_2 = h_{\mathrm{thin}}$, $\tanh(h_{\mathrm{thin}})\cosh(h_{\mathrm{thin}}) - \sinh(h_{\mathrm{thin}}) = 0$. Part 2 follows from the identity $2q\cos 2\eta + 2q = 4q\cos^2\eta \ge 0$ and standard min-max comparison of self-adjoint operators with common form domain $H^1(\mathbb{R}/2\pi\mathbb{Z})$. Both algebraic steps are machine-checked in Lean (`exact_inner_radius_envelope`, `exact_inner_radius_tip_vanishes`, `shifted_mathieu_form_mono`, `shifted_mathieu_eig_lower_bound`).

```{=latex}
\end{proof}
```

Lemma 7(2) enables a deterministic, order-independent IEEE-754 dyadic cache `Q_GRID` with $Q_{\mathrm{sub}} = 1024$ subdivisions per octave on $q \in [1, 131072]$ (relative spacing $\le 0.098\%$): for any cell's $q = \varepsilon_a \kappa_b^2 / 4$, looking up the nearest grid point $q_g \le q$ supplies certified lower bounds $s_{\mathrm{lo}}[m](q_g) \le s_m(q)$ with an $87.3\%$ cache hit rate across all $3{,}672$ core slices (`406,219` hits vs. `59,204` builds), preserving 100% mathematical rigor while accelerating certification by roughly $45\times$. In addition, sign-exact positive-$c^2$ interval division in `sturm_parity` is audited against four-way interval division (`624/624` self-test checks, `0` mismatches, `-O0 == -O2`), and $20$-panel Hermite-Hadamard quadrature sharpens $\beta_{\mathrm{disk}}$ across large $\varepsilon$.

```{=latex}
\begin{theorem}[Core Compact-Triangle Closure and Global Full-2D Seam Verification]\label{thm:core}
```

*For every $(\mu_1, h) \in K_{\mathrm{core}} = \{(\mu_1, h) : \mu_1 \ge 0,\ h \ge h_{\mathrm{thin}},\ \mu_1 + h < 2.00\}$ and every $k \ge 0$, $N_D(k; \Omega(\mu_1, \mu_1 + h)) \le W(k; \Omega(\mu_1, \mu_1 + h))$. Combining Theorems 2, 3, 4, 5, and 6 via the zero-`libm` global seam stitcher completes the proof of Theorem 1 with `UNCOVERED_AREA = 0.000000` across the entire half-plane $[0, \infty) \times (0, \infty)$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-6
label: PROVED
certificate: results/crosscheck_manifest.txt
-->

```{=latex}
\begin{proof}
```

Table 5 summarizes the eight contiguous weight-balanced shards of `--core`, covering all $3{,}672$ slices across $\varepsilon \in [0.07060, 0.97682]$ (`453,055` $(\kappa, \varepsilon)$ cells, `154,179,874` $(\kappa, \varepsilon, \rho^2)$ cells, `g_bad = 0`, `fail = 0`, all 8 shards `-O0 == -O2` byte-identical). Running `--stitch-all` verifies the global seams and exact quadtree cover:

- At $\mu_2 = 2.00$: $\mathrm{sech}^2(2.00) \in [0.07065082, 0.07065082] \subset [0.070600, 0.070800]$ (`OK`).
- At the core tip $h_{\mathrm{thin}} = 0.15350$: $\mathrm{sech}^2(0.15350) \in [0.97680299, 0.97680299] < 0.976820$ (`OK`).
- Across $h \in [0.15350, 5.25000]$: `krem_seeds = 829/829` and `full_closed_seeds = 829/829`.
- Global stitch summary: `core_tiles = 3672`, `core_leaves = 721/721`, `max_core_kap = 655.94`, `UNCOVERED_AREA = 0.000000`, `NFAIL = 0`, `G_BAD = 0`, `COMPLETE_2D_CLOSURE = TRUE CERTIFIED`.

This completes the proof of Theorem 1 across all $(\mu_1, h) \in [0, \infty) \times (0, \infty)$ and all $k \ge 0$.

```{=latex}
\end{proof}
```

| Shard | Slices | $(\kappa, \varepsilon)$ Cells | $(\kappa, \varepsilon, \rho^2)$ Cells | `Q_GRID` Builds | `Q_GRID` Hits | `g_bad` | Fail |
|-------|-------:|---------------:|--------------------:|----------------:|--------------:|--------:|-----:|
| `0/8` | 239 | 25,261 | 15,237,319 | 5,854 | 19,615 | 0 | 0 |
| `1/8` | 223 | 21,935 | 14,220,365 | 5,284 | 16,870 | 0 | 0 |
| `2/8` | 227 | 21,691 | 14,067,104 | 5,187 | 16,672 | 0 | 0 |
| `3/8` | 321 | 32,862 | 16,563,267 | 6,413 | 26,771 | 0 | 0 |
| `4/8` | 396 | 42,972 | 18,394,935 | 7,213 | 36,150 | 0 | 0 |
| `5/8` | 439 | 54,272 | 19,924,090 | 7,812 | 46,814 | 0 | 0 |
| `6/8` | 545 | 71,940 | 22,003,115 | 8,864 | 63,414 | 0 | 0 |
| `7/8` | 1,282 | 182,122 | 33,769,679 | 12,577 | 179,913 | 0 | 0 |
| **Total** | **3,672** | **453,055** | **154,179,874** | **59,204** | **406,219** | **0** | **0** |

: Eight-shard verification summary for the compact core triangle $K_{\mathrm{core}}$ (`core_closure_cert.c --core`, `-O0 == -O2` byte-identical across all shards).

All 3,672 core slices and 721 core leaves close with zero interval overflows and zero failures.

```{=latex}
\begin{proof}[Proof of Theorem \ref{thm:main}]
```

Let $(\mu_1, h) \in [0, \infty) \times (0, \infty)$ and $k \ge 0$. By the exact rational seam cover verified in `SeamCover.lean` and `code/verify_seam_and_algebra.py`, the point $(\mu_1, h)$ lies in at least one of the five certified regimes:

1. If $0 < h \le h_{\mathrm{thin}} = 5530420342410969 / 2^{55}$, Theorem 2 yields $N_D \le W$ for all $k \ge 0$.
2. If $h \ge 5.25$, or if $h_{\mathrm{thin}} \le h < 5.25$ and $\mu_1 \ge M_{\mathrm{out}}(h)$, Theorem 3 yields $N_D \le W$ for all $k \ge 0$.
3. Otherwise $(\mu_1, h) \in K_{\mathrm{rem}}$. For $k \ge K_{\mathrm{tail}}(\mu_1, h)$, Theorem 4 yields $N_D \le W$. For $0 \le k < K_{\mathrm{tail}}(\mu_1, h)$, if $\mu_1 + h \ge 2.00$ then Theorem 5 yields $N_D \le W$, while if $\mu_1 + h < 2.00$ then $(\mu_1, h) \in K_{\mathrm{core}}$ and Theorem 6 yields $N_D \le W$.

The global zero-`libm` stitcher (`core_closure_cert.c --stitch-all`) confirms exact seam overlap at $\mu_2 = 2.00$, exact tip enclosure at $h_{\mathrm{thin}} = 0.15350$, and `UNCOVERED_AREA = 0.000000`, completing the proof of Theorem 1 for every $(\mu_1, h) \in [0, \infty) \times (0, \infty)$ and every $k \ge 0$.

```{=latex}
\end{proof}
```

# Independent Cross-Check, Zero-`libm` Audit, and Lean 4 Formalization {#sec.verification}

## Independent Exact Mathieu Spectrum Cross-Check {#sec.crosscheck}

As an independent empirical check completely separate from the interval proof chain, `exact_mathieu_crosscheck.c` computes exact angular Mathieu eigenvalues $a_m(q)$ across all four parity classes via tridiagonal Sturm bisection (tolerance $10^{-13}$) and exact radial Dirichlet zero counts $Z_{\mathrm{rad}}$ via fourth-order Runge-Kutta integration of the exact radial Prüfer angle ODE (phase step $\le 0.02\ \text{rad}$) across $16$ extremal, focal-slit, thin-bridge, corner, and seam geometries inside $K_{\mathrm{core}}$ at $7$ wavenumbers $\kappa \in \{3, 6, 12, 25, 50, 100, 180\}$ (up to $7{,}697$ exact eigenvalues per geometry). All `112/112` checks pass with `0` violations and strictly positive Weyl slack $W(k) - N_D(k) \ge +0.342688$ (attained at the extreme focal-slit tip $\mu_1 = 0, h = 0.15350$, $\varepsilon = 0.97680$). Figure 3 plots the spatial locations of all 16 benchmark geometries inside $K_{\mathrm{core}}$ together with the horizontal bar lengths of their exact minimum Weyl slacks.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig3_exact_mathieu_crosscheck.pdf}
\caption{Independent exact Mathieu spectrum cross-check across 16 extremal geometries inside $K_{\mathrm{core}}$ (\texttt{exact\_mathieu\_crosscheck.c}, 112/112 checks, 0 violations). (a) Locations of the 16 test geometries in $(\mu_1, h)$ inside the core triangle (shaded magenta), including the focal-slit tip $(0, 0.1535)$, peak-$\kappa$ corner $(1.535, 0.155)$, and seam points near $\mu_1 + h = 2$. (b) Horizontal bars whose lengths give the minimum exact Weyl slack $\min_{\kappa}(W - N_D)$ across $\kappa \in \{3, 6, 12, 25, 50, 100, 180\}$ for each geometry, strictly positive everywhere with global minimum $+0.343$ at the focal-slit tip.}
\label{fig:crosscheck}
\end{figure}

<!-- audio-description
A two-panel figure. Panel (a) shows the magenta core triangle K_core in the (mu_1, h) plane marked with 16 numbered blue dots placed along the focal-slit axis mu_1 = 0, the thin-strip bottom edge h = 0.15350, the diagonal seam mu_1 + h = 2, and the interior peak-kappa corner. Panel (b) is a horizontal bar chart giving the minimum exact Weyl slack W minus N_D across 7 test frequencies for each of the 16 geometries; all 16 bars extend to the right of zero, ranging from the global minimum +0.343 at the focal-slit tip (0, 0.1535) up to +2.167 near the seam.
-->

Every tested geometry maintains a substantial positive Weyl deficit well away from zero, corroborating the formal interval proof across the hardest corners of parameter space.

## Zero-`libm`, Zero-FMA, and `-O0 == -O2` Verification Ledger {#sec.audit}

Every formal certifier in `code/` is compiled on x86\_64 Linux (`gcc 13.3.0`) at both `-O0` and `-O2` with the strict non-contracting flags `-std=c99 -Wall -ffp-contract=off -frounding-math -fno-fast-math -mno-fma` and zero `-lm` linkage. For every binary, automated inspection via `readelf -d`, `ldd`, and `objdump -d` confirms `NEEDED: [libc.so.6]` only (`libm = 0`) and `0` FMA instructions (`v?fn?m(add|sub)`), and `cmp -s` confirms byte-identical `-O0 == -O2` outputs across every certificate and every shard. Table 6 records the complete audit matrix; full 64-hex SHA-256 digests of all 14 sources and all certified transcripts are archived in `results/manifest_sha256.json` and mirrored in `lean/PolyaConfocalFull2D/Manifest.lean`.

| Certifier (`code/*.c`) | Formal Role | libm / FMA | O0=O2 | Check |
|----------------------------------------|-------------------------|---------------|-------------|---------|
| `radial_turning_constants_cert` | Turning-point $C_{\mathrm{tp}} \le 0.4253$ | 0 / 0 | Yes | Pass |
| `radial_dirichlet_constants_cert` | Dirichlet $C_D^* \le 0.2667$ | 0 / 0 | Yes | Pass |
| `radial_first_zero_cert` | First-zero $\Phi_1 \ge \Phi_{\mathrm{Ai}} - 0.03$ | 0 / 0 | Yes | Pass |
| `thin_radial_offset_cert` | Thin offset $\tau_{\mathrm{thin}} \le 0.40$ ($h \le 0.18$) | 0 / 0 | Yes | Pass |
| `thin_strip_cert` | Thin strip $h \le 0.15350$ (331 boxes) | 0 / 0 | Yes | Pass |
| `outer_low_h_cert` | Large-$\mu_1$ $M_{\mathrm{out}}$ on $[0.03125, 0.25]$ | 0 / 0 | Yes | Pass |
| `outer_halfplane_cert` | $H_{\mathrm{out}} = 5.25$, $M_{\mathrm{out}}$ on $[0.25, 5.25)$ | 0 / 0 | Yes | Pass |
| `angular_highk_cert` | Angular $E_{\mathrm{ang}} \le 1.32$ ($k \ge 120$) | 0 / 0 | Yes | Pass |
| `angular_allk_cert` | All-$k$ angular $E_{\mathrm{ang}} \le 1.32$ | 0 / 0 | Yes | Pass |
| `global_ktail_cert` | Global $K_{\mathrm{tail}} \le 340$ (1,996 leaves) | 0 / 0 | Yes | Pass |
| `outer_mu2_closure_cert` | Outer $\mu_2 \ge 2.00$ (168.5M cells) | 0 / 0 | Yes | Pass |
| `core_ktail_cert` | Core $K_{\mathrm{tail}}$ (721 leaves) | 0 / 0 | Yes | Pass |
| `core_closure_cert` | Core (154.2M cells) + global stitch | 0 / 0 | Yes | Pass |
| `exact_mathieu_crosscheck` | Independent RK4/Sturm (112/112) | RK4 / 0 | Yes | Pass |

: Complete binary rigor and reproducibility ledger for the self-contained C99 artifact suite (`code/build_and_verify.sh`, `code/crosscheck_manifest.py`, `results/manifest_sha256.json`). Every entry lists its `.c` file under `code/`, `libm` linkage count (`RK4` indicates standard `libm` used only in the independent cross-check), disassembled FMA instruction count, and whether `-O0` and `-O2` outputs are byte-identical (`O0=O2`).

The quick verification mode (`bash code/build_and_verify.sh --quick`) compiles all 14 sources at both `-O0` and `-O2`, audits `libm = 0` and `FMA = 0`, re-runs the fast certifiers, self-test, global seam stitcher, and exact Mathieu cross-check, and verifies every archived transcript against `results/manifest_sha256.json`; full mode (`--full`) reproduces all sharded sweeps from scratch.

## Standalone Zero-Mathlib Lean 4 Formalization {#sec.lean}

The standalone zero-Mathlib Lean 4 (`v4.36.0`) [dMU21] package `lean/PolyaConfocalFull2D/` formalizes the algebraic core, exact rational seam arithmetic, and conditional master assembly across five modules (`ExactRat.lean`, `AlgebraicBounds.lean`, `SeamCover.lean`, `Manifest.lean`, `MasterAssembly.lean`):

- **Algebraic bounds (`AlgebraicBounds.lean`):** Machine-checks the exact elliptic-to-circular area excess inequality $0 \le \mathrm{Ex}(\rho, \varepsilon) \le \varepsilon$ (`areaExcess_nonneg`, `areaExcess_le_eps`), the exact inner-radius envelope and its vanishing at the triangle tip (`exact_inner_radius_envelope`, `exact_inner_radius_tip_vanishes`), Courant-Fischer quadratic-form monotonicity of the shifted Mathieu operator (`shifted_mathieu_form_mono`, `shifted_mathieu_eig_lower_bound`), the circular-comparison closure criterion (`circular_comparison_polya`), and column-split boundary cancellation (`column_split_boundary_cancel`).
- **Exact rational seam cover (`SeamCover.lean`):** Verifies by pure kernel `decide` (zero `native_decide`) the substantive exact rational seam arithmetic: the exact binary64 thin-strip seam `hThinF64 = 5530420342410969 / 2^55`, contiguity and monotonicity of all 25 stairstep bands of $K_{\mathrm{rem}}$ (`kremBands_contiguous`, `kremBands_monotone`), containment of $K_{\mathrm{core}}$ inside $K_{\mathrm{rem}}$ (`core_triangle_inside_krem`), and strict $\varepsilon$-seam overlaps at $\mu_2 = 2$ and $\mu_2 = h_{\mathrm{thin}}$ (`seam_mu2_overlap_strict`, `seam_tip_strict`). A companion case-split tautology (`full_2d_plane_partition_complete`) holds for arbitrary ordered thresholds and wires these seams into the master theorem.
- **Conditional master assembly (`MasterAssembly.lean`):** Combines the five explicitly typed regime hypotheses together with a concrete non-vacuity witness (`witness_satisfies_master`) over exact rationals.

The main theorem `polya_dirichlet_all_2d_confocal_elliptic_annuli_master` in `MasterAssembly.lean` builds cleanly with `lake build` (zero warnings, zero errors); `lake env lean AxiomsCheck.lean` audits all 29 exported theorems (archived in `lean/axioms_check.txt`), confirming `0 sorry`, `0 native_decide`, and standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only; and `lake env leanchecker PolyaConfocalFull2D` exits with status `0` (`lean/leanchecker.txt`). As documented in `MasterAssembly.lean`, the PDE/ODE separation reductions, WKB/Prüfer bounds, and floating-point interval evaluations are proved in Sections 2 through 6 and certified by the zero-`libm` C99 suite rather than re-proved inside Lean.

# Concluding remarks {#sec.concluding}

We have established Dirichlet Pólya's conjecture $N_D(k; \Omega) \le \frac{|\Omega|}{4\pi} k^2$ for every two-dimensional confocal elliptic annulus $\Omega(\mu_1, \mu_1 + h)$ with $\mu_1 \in [0, \infty)$ and $h \in (0, \infty)$ and for every wavenumber $k \ge 0$, including both the degenerate focal-slit limit $\mu_1 = 0$ and the concentric circular-annulus limit $\mu_1 \to \infty$. Three methodological elements made complete closure over the unbounded two-parameter half-plane tractable on commodity CPU hardware: an all-frequency angular Mathieu remainder ($E_{\mathrm{ang}} \le 1.32$, $E_{\mathrm{rot}} \le 1.04084$) that compresses $K_{\mathrm{tail}} \le 340$ everywhere on the bounded remainder $K_{\mathrm{rem}}$, a one-dimensional confocal-to-circular inclusion reduction in $(\varepsilon, \kappa)$ that avoids two-dimensional box splitting, and Courant-Fischer monotonicity of the shifted Mathieu spectrum $s_m(q) = a_m(q) + 2q$ paired with an exact tip-vanishing inner-radius envelope. Every numerical step of the proof is backed by self-contained, zero-`libm`, zero-FMA C99 interval certificates whose `-O0` and `-O2` transcripts agree byte-for-byte, and the algebraic bounds, exact rational seam cover, and conditional master assembly are verified by the standalone Lean 4 kernel checker.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-dirichlet-all-2d-confocal-elliptic-annuli (DOI: 10.5281/zenodo.25455896). The repository contains:

- `code/`: all thirteen zero-`libm` C99 interval certifiers, the independent exact Mathieu RK4/Sturm cross-check `exact_mathieu_crosscheck.c`, the exact rational seam and Table 4 certificate `verify_seam_and_algebra.py`, the build and audit driver `build_and_verify.sh`, the manifest checker `crosscheck_manifest.py`, and the figure generator `make_figures.py`;
- `results/`: archived `-O0 == -O2` byte-identical certificate transcripts, self-contained outer count-block inputs (`outer_halfplane_blocks.txt`, `outer_low_h_strip_blocks.txt`, `outer_low_h_blocks.txt`), binary audit and Round-3 parity logs (`FMA = 0`, `libm = 0`), and the complete SHA-256 ledger `manifest_sha256.json`;
- `lean/`: the standalone zero-Mathlib Lean 4 (`v4.36.0`) package `PolyaConfocalFull2D`, `AxiomsCheck.lean`, `axioms_check.txt`, and `leanchecker.txt`;
- `figures/` and `intro/`: the vector PDF figures and the plain-language companion introduction.

All verification scripts and certificate outputs are self-contained and require only a C99 compiler on x86\_64, Python 3, and Lean 4 `v4.36.0`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Nikolai Filonov, Michael Levitin, Iosif Polterovich and David Sher, whose proofs for Euclidean balls [FLPS23] and circular annuli [FLPS26a] are the starting point of this work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, figures, literature search and drafting.

# References {#sec.references .unnumbered}

[DLMF28] NIST Digital Library of Mathematical Functions, Chapter 28, "Mathieu Functions and Hill's Equation". https://dlmf.nist.gov/28

[dMU21] L. de Moura, S. Ullrich, "The Lean 4 theorem prover and programming language", in: Automated Deduction, CADE 28, Lecture Notes in Computer Science 12699, Springer, 2021, 625-635. https://doi.org/10.1007/978-3-030-79876-5_37

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26a] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Dirichlet eigenvalues of annuli", J. London Math. Soc. 113 (2026), e70425; arXiv:2505.21737. https://doi.org/10.1112/jlms.70425

[Lan37] R. E. Langer, "On the connection formulas and the solutions of the wave equation", Phys. Rev. 51 (1937), 669-676.

[Lap97] A. Laptev, "Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces", J. Funct. Anal. 151 (1997), 531-545.

[Li26] Y. Li, "Pólya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli", arXiv:2610.27707 (2026). https://arxiv.org/abs/2610.27707

[McL47] N. W. McLachlan, "Theory and Application of Mathieu Functions", Oxford University Press, Oxford, 1947.

[Olv74] F. W. J. Olver, "Asymptotics and Special Functions", Academic Press, New York, 1974.

[Per26c] M. Perreault, "Dirichlet Pólya's Conjecture for Continuous Families of Confocal Elliptic Annuli", Version 2.0, Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25392296

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Wey12] H. Weyl, "Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller Differentialgleichungen", Math. Ann. 71 (1912), 441-479.

[WP26] P. Wu, Q. Peng, "A Boundary Index Bound and Flux-Averaged Pólya Inequality for Multiply-Connected Planar Domains", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25326291

\newpage

# Version history {#sec.history .unnumbered}

**Version 1.1 (27 December 2026).** Repaired Theorem 3 and Lemma 5(3) together with the companion zero-`libm` certifiers: (i) replaced the impossible all-frequency circular-comparison wording in Section 4 with the exact absolute normalized excess $\mathrm{Ex}(\rho, \varepsilon) \le \bar{\delta}(x, y)$, finite-window additive circular comparison on $[2.25, \kappa_{\mathrm{tail}}]$, and direct confocal EBK/Vaaler/Kusmin-Landau tail on $[\kappa_{\mathrm{tail}}, \infty)$, supplied the missing bouncing-mode fractional-part summation and monotone high-frequency extension proof in Lemma 4 (matching `Lemma 21.1` in `outer_low_h_cert.c:215-247` and `outer_halfplane_cert.c:261-293`), updated `kcell_strip` in `outer_halfplane_cert.c` and `outer_low_h_cert.c` to enforce the absolute normalized excess $D_{\mathrm{abs}} = (T_0 - C)/(\kappa_a^2/4)$ directly, removed all external `S_base` dependence from `outer_low_h_cert.c` via direct mode-`B` certification of $P_0 \dots P_4$, and completed the self-contained outer certification (`2,328` base $P_0 \dots P_4$ blocks + `5,888` low-$h$ $S_0 \dots S_6$ blocks = `8,216` self-contained count blocks, with `-O0 == -O2 == UBSan` byte-identical parity verified across all three join transcripts `outer_halfplane_hout.txt`, `outer_halfplane_fronts.txt`, `outer_low_h_fronts.txt` plus the boundary and top count-block samples of $P_0 \dots P_4$ and $S_0 \dots S_6$ including `outer_halfplane_cert.c` mode `C` == `outer_low_h_cert.c` mode `B`, and `FMA = 0`, `hwsqrt = 0`, `x87 = 0`, `libm = 0`, `g_bad = 0`); (ii) replaced the false sub-well bound in Lemma 5(3) with the exact all-$k$ Picone-Barta floor $a_0(q) + 2q \ge \sqrt{k^2 + 1} - 1$, reconciled $C_W = (b - 2q)/k$, and re-certified `angular_allk_cert.c` (`96,767` leaves, `worst = 1.319988 < 1.32`, `-O0 == -O2 == UBSan`); (iii) upgraded `radial_dirichlet_constants_cert.c` to full outward-rounded zero-`libm` interval arithmetic certifying $C_D^* \le 0.266655828 < 0.2667$ (`-O0 == -O2 == UBSan`, `AUDIT PASS (0)`), made `radial_first_zero_cert.c` return nonzero on failures, and hardened `build_and_verify.sh` to reject any failure marker; (iv) corrected the quadratic-form inertia separation argument, the factor of $1/2$ and upper limit $2\cosh 2\mu_2$ in $P(\alpha)$, the $1/k^2$ factor in $\gamma(\mu)$, and Lemma 6's boundary cases.

**Version 1.0.1 (20 December 2026).** Stamped the Zenodo concept DOI and updated metadata.
