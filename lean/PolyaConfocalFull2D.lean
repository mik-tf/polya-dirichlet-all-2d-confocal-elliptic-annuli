import PolyaConfocalFull2D.ExactRat
import PolyaConfocalFull2D.AlgebraicBounds
import PolyaConfocalFull2D.SeamCover
import PolyaConfocalFull2D.Manifest
import PolyaConfocalFull2D.MasterAssembly

/-!
# PolyaConfocalFull2D

Standalone zero-Mathlib Lean 4 (`v4.36.0`) formalization for the full
two-parameter Dirichlet Pólya theorem on all 2D confocal elliptic annuli
`Omega(mu_1, mu_1 + h)` with `mu_1 >= 0` and `h > 0`.

Modules:
- `PolyaConfocalFull2D.ExactRat`: ordered-field abstraction and constructive
  exact rationals `RatQ` with kernel-decidable order (`decide`, zero `native_decide`).
- `PolyaConfocalFull2D.AlgebraicBounds`: elliptic-to-circular area excess
  `0 <= Ex(rho, eps) <= eps`, exact inner-radius envelope vanishing at the tip,
  Courant-Fischer monotonicity of shifted Mathieu eigenvalues `s_m(q) = a_m(q) + 2q`,
  normalized confocal inclusion monotonicity, and sawtooth / column-split algebra.
- `PolyaConfocalFull2D.SeamCover`: exact rational 25-band stairstep envelope `M_out(h)`,
  exact seam-overlap checks at `mu_2 = 2` and `h = h_thin`, and gap-free partition
  of `[0, inf) x (0, inf)` into the five certified regimes.
- `PolyaConfocalFull2D.Manifest`: SHA-256 digest table of the zero-`libm` C99
  certifier suite and certified transcripts.
- `PolyaConfocalFull2D.MasterAssembly`: honestly scoped conditional master theorem
  `polya_dirichlet_all_2d_confocal_elliptic_annuli_master` and concrete consistency witness.
-/
