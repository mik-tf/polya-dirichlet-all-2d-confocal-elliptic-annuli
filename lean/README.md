# PolyaConfocalFull2D (Standalone Zero-Mathlib Lean 4 Formalization)

Toolchain: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib).

## Modules

- `PolyaConfocalFull2D/ExactRat.lean`: standalone `OrderedField` abstraction and constructive exact rationals `RatQ` with kernel-decidable order.
- `PolyaConfocalFull2D/AlgebraicBounds.lean`: elliptic-to-circular area excess $0 \le \operatorname{Ex}(\rho, \varepsilon) \le \varepsilon$, exact tip-vanishing inner-radius envelope, Courant-Fischer quadratic-form monotonicity of shifted Mathieu eigenvalues $s_m(q) = a_m(q) + 2q$, circular-comparison closure criterion, and column-split boundary cancellation.
- `PolyaConfocalFull2D/SeamCover.lean`: exact rational verification (`decide`, zero `native_decide`) of the 25-band compact stairstep $K_{\mathrm{rem}}$, seam overlaps at $\mu_2 = 2$ and $h_{\mathrm{thin}} = 5530420342410969 / 2^{55}$, and gap-free partition of $[0, \infty) \times (0, \infty)$ into the five certified regimes.
- `PolyaConfocalFull2D/Manifest.lean`: 64-hex SHA-256 digest table of all 14 C99 certifier sources.
- `PolyaConfocalFull2D/MasterAssembly.lean`: conditional master theorem `polya_dirichlet_all_2d_confocal_elliptic_annuli_master` and concrete non-vacuity witness.
- `AxiomsCheck.lean`: prints the exact axiom list of all 29 exported theorems (`0 sorry`, `0 native_decide`, standard Lean kernel axioms only).

## Scope Disclosure

Lean formally machine-checks the algebraic inequalities, exact rational seam-cover contiguity and overlaps, the zero-gap five-regime partition of $[0, \infty) \times (0, \infty)$, and the conditional master assembly. The analytic PDE/ODE separation reductions, WKB/Prüfer bounds, and directed-rounding interval evaluations over the five regimes are proved in `paper.md` and certified by the zero-`libm` C99 suite in `code/`; they enter `polya_dirichlet_all_2d_confocal_elliptic_annuli_master` explicitly as typed hypotheses in `ConfocalRegimeCertificates`.

## Verification

```bash
lake build
lake env lean AxiomsCheck.lean
ulimit -s unlimited && lake env leanchecker PolyaConfocalFull2D
```
