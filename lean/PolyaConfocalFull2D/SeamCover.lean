import PolyaConfocalFull2D.ExactRat

/-!
# PolyaConfocalFull2D.SeamCover

Exact rational seam-cover and zero-gap partition of the entire two-parameter
half-plane `(mu_1, h) in [0, infinity) x (0, infinity)` across the five
certified regimes of the Dirichlet Pólya theorem for all 2D confocal elliptic annuli:

1. Global thin strip:       `0 < h <= hThin` (all `mu_1 >= 0`)
2. Thick half-plane:        `h >= HOut = 21/4` (all `mu_1 >= 0`)
3. Large-`mu_1` complement: `hThin < h < 21/4` and `mu_1 >= M_out(h)`
4. Compact outer region:    `hThin < h < 21/4`, `0 <= mu_1 < M_out(h)`, and `mu_1 + h >= 2`
5. Compact core triangle:   `hThin < h < 21/4`, `0 <= mu_1`, and `mu_1 + h < 2`

Every finite rational check uses kernel `decide` (zero `native_decide`, zero `sorry`).
-/

namespace PolyaConfocalFull2D

/-! ### Exact Rational Seam Constants -/

/-- Exact IEEE-754 binary64 dyadic value of the thin-strip ceiling `0.15350`:
`0x1.3a5e353f7ced9p-3 = 5530420342410969 / 2^55`, which is bit-for-bit identical
between the thin-strip certifier (`307 * 5e-4`) and the compact-box certifiers (`0.15350`). -/
def hThinF64 : RatQ := RatQ.mkQ 5530420342410969 36028797018963968 (by decide)

/-- Nominal decimal thin-strip threshold `307 / 2000 = 0.15350`. -/
def hThinNom : RatQ := RatQ.mkQ 307 2000 (by decide)

/-- Thick half-plane threshold `H_out = 21 / 4 = 5.25`. -/
def hOutQ : RatQ := RatQ.mkQ 21 4 (by decide)

/-- Outer-vs-core splitting line `mu_2 = mu_1 + h = 2`. -/
def mu2SplitQ : RatQ := RatQ.mkQ 2 1 (by decide)

/-- Outer `eps = sech^2(mu_2)` closure upper overlap `0.07080 = 708 / 10000`. -/
def epsOuterMaxQ : RatQ := RatQ.mkQ 708 10000 (by decide)

/-- Core `eps = sech^2(mu_2)` closure lower overlap `0.07060 = 706 / 10000`. -/
def epsCoreMinQ : RatQ := RatQ.mkQ 706 10000 (by decide)

/-- Core `eps = sech^2(mu_2)` closure upper cap `0.97682 = 97682 / 100000`. -/
def epsCoreMaxQ : RatQ := RatQ.mkQ 97682 100000 (by decide)

/-- Rigorous certified rational enclosure for `sech^2(2.00)` from `core_closure_cert --stitch-all`:
`[0.07065081, 0.07065083]` (computed outward interval `[0.07065082, 0.07065082]`). -/
def sech2At2LoQ : RatQ := RatQ.mkQ 7065081 100000000 (by decide)
def sech2At2HiQ : RatQ := RatQ.mkQ 7065083 100000000 (by decide)

/-- Rigorous certified rational enclosure for `sech^2(0.15350)` at the triangle tip:
`[0.97680298, 0.97680300]`. -/
def sech2AtTipLoQ : RatQ := RatQ.mkQ 97680298 100000000 (by decide)
def sech2AtTipHiQ : RatQ := RatQ.mkQ 97680300 100000000 (by decide)

/-- Kernel-checked seam ordering facts (zero `native_decide`). -/
theorem hThin_f64_pos : RatQ.qLt (RatQ.ofNat 0) hThinF64 := by decide
theorem hThin_f64_lt_hOut : RatQ.qLt hThinF64 hOutQ := by decide
theorem hThin_f64_lt_mu2Split : RatQ.qLt hThinF64 mu2SplitQ := by decide
theorem hThin_f64_close_to_nom :
    RatQ.qLt (RatQ.qSub hThinNom hThinF64) (RatQ.mkQ 1 100000000000000000 (by decide)) := by
  decide

/-- The `eps` overlap `[0.07060, 0.07080]` strictly contains the certified `sech^2(2.00)` enclosure. -/
theorem seam_mu2_overlap_strict :
    RatQ.qLt epsCoreMinQ sech2At2LoQ ∧
    RatQ.qLe sech2At2LoQ sech2At2HiQ ∧
    RatQ.qLt sech2At2HiQ epsOuterMaxQ := by
  decide

/-- The core upper cap `0.97682` strictly exceeds `sech^2(h_thin)` at the triangle tip. -/
theorem seam_tip_strict :
    RatQ.qLt sech2AtTipHiQ epsCoreMaxQ := by
  decide

/-! ### Exact 25-Band Stairstep Table for `K_rem` (`h in [hThin, 21/4)`) -/

/-- One horizontal `h`-band `[hLo, hHi)` of the certified compact remainder `K_rem`,
together with its certified outer threshold upper bound `m1Max >= M_out(h)`. -/
structure KremBand where
  hLo   : RatQ
  hHi   : RatQ
  m1Max : RatQ
  deriving Repr

/-- Helper to construct a 16th-unit rational `n / 16`. -/
private def q16 (n : Int) : RatQ := RatQ.mkQ n 16 (by decide)

/-- Exact 25-band stairstep envelope `K_rem` matching `KREM_BANDS_EXACT` in `core_closure_cert.c`. -/
def kremBands : List KremBand := [
  ⟨hThinF64, q16 3,  q16 115⟩,  -- [0.15350, 0.1875), M_out <= 7.1875
  ⟨q16 3,    q16 4,  q16 114⟩,  -- [0.1875,  0.25),   M_out <= 7.125
  ⟨q16 4,    q16 6,  q16 100⟩,  -- [0.25,    0.375),  M_out <= 6.25
  ⟨q16 6,    q16 8,  q16 94⟩,   -- [0.375,   0.50),   M_out <= 5.875
  ⟨q16 8,    q16 10, q16 88⟩,   -- [0.50,    0.625),  M_out <= 5.50
  ⟨q16 10,   q16 12, q16 86⟩,   -- [0.625,   0.75),   M_out <= 5.375
  ⟨q16 12,   q16 14, q16 82⟩,   -- [0.75,    0.875),  M_out <= 5.125
  ⟨q16 14,   q16 16, q16 80⟩,   -- [0.875,   1.00),   M_out <= 5.00
  ⟨q16 16,   q16 20, q16 74⟩,   -- [1.00,    1.25),   M_out <= 4.625
  ⟨q16 20,   q16 24, q16 70⟩,   -- [1.25,    1.50),   M_out <= 4.375
  ⟨q16 24,   q16 28, q16 64⟩,   -- [1.50,    1.75),   M_out <= 4.00
  ⟨q16 28,   q16 32, q16 60⟩,   -- [1.75,    2.00),   M_out <= 3.75
  ⟨q16 32,   q16 36, q16 55⟩,   -- [2.00,    2.25),   M_out <= 3.4375
  ⟨q16 36,   q16 40, q16 51⟩,   -- [2.25,    2.50),   M_out <= 3.1875
  ⟨q16 40,   q16 44, q16 47⟩,   -- [2.50,    2.75),   M_out <= 2.9375
  ⟨q16 44,   q16 48, q16 43⟩,   -- [2.75,    3.00),   M_out <= 2.6875
  ⟨q16 48,   q16 52, q16 39⟩,   -- [3.00,    3.25),   M_out <= 2.4375
  ⟨q16 52,   q16 56, q16 35⟩,   -- [3.25,    3.50),   M_out <= 2.1875
  ⟨q16 56,   q16 60, q16 30⟩,   -- [3.50,    3.75),   M_out <= 1.875
  ⟨q16 60,   q16 64, q16 26⟩,   -- [3.75,    4.00),   M_out <= 1.625
  ⟨q16 64,   q16 68, q16 22⟩,   -- [4.00,    4.25),   M_out <= 1.375
  ⟨q16 68,   q16 72, q16 18⟩,   -- [4.25,    4.50),   M_out <= 1.125
  ⟨q16 72,   q16 76, q16 14⟩,   -- [4.50,    4.75),   M_out <= 0.875
  ⟨q16 76,   q16 80, q16 10⟩,   -- [4.75,    5.00),   M_out <= 0.625
  ⟨q16 80,   q16 84, q16 5⟩     -- [5.00,    5.25),   M_out <= 0.3125
]

/-- Check that a list of bands is strictly ordered, contiguous with zero gaps,
has positive `m1Max`, and spans `[lo, hi]` exactly. -/
def checkBandsContiguous (lo hi : RatQ) : List KremBand → Bool
  | [] => false
  | [b] =>
      RatQ.beq b.hLo lo &&
      RatQ.blt b.hLo b.hHi &&
      RatQ.beq b.hHi hi &&
      RatQ.blt (RatQ.ofNat 0) b.m1Max
  | b₁ :: b₂ :: rest =>
      RatQ.beq b₁.hLo lo &&
      RatQ.blt b₁.hLo b₁.hHi &&
      RatQ.beq b₁.hHi b₂.hLo &&
      RatQ.blt (RatQ.ofNat 0) b₁.m1Max &&
      checkBandsContiguous b₂.hLo hi (b₂ :: rest)

/-- Check that `m1Max` is monotonically nonincreasing as `h` increases. -/
def checkM1MaxMonotone : List KremBand → Bool
  | [] => true
  | [_] => true
  | b₁ :: b₂ :: rest =>
      RatQ.ble b₂.m1Max b₁.m1Max && checkM1MaxMonotone (b₂ :: rest)

/-- Exact rational sum of areas `sum_i (hHi_i - hLo_i) * m1Max_i` over the 25 bands. -/
def totalKremArea : List KremBand → RatQ
  | [] => RatQ.ofNat 0
  | b :: rest =>
      RatQ.qAdd (RatQ.qMul (RatQ.qSub b.hHi b.hLo) b.m1Max) (totalKremArea rest)

theorem kremBands_length : kremBands.length = 25 := by decide

/-- Theorem S1: The 25 `K_rem` bands form a strictly contiguous, zero-gap cover
of `[hThinF64, 21/4]` with positive thresholds throughout. -/
theorem kremBands_contiguous :
    checkBandsContiguous hThinF64 hOutQ kremBands = true := by decide

/-- Theorem S2: The certified outer stairstep `m1Max(h)` is monotone nonincreasing in `h`. -/
theorem kremBands_monotone :
    checkM1MaxMonotone kremBands = true := by decide

/-- Theorem S3: Every band in `kremBands` with `hLo >= 2` satisfies `mu_1 + h >= 2`
automatically, and every band with `hLo < 2` has `m1Max + hLo > 2` (so the entire
compact core triangle `{h >= hThin, mu_1 >= 0, mu_1 + h < 2}` lies strictly inside
the 25-band stairstep `K_rem`). -/
def checkCoreInsideKrem : List KremBand → Bool
  | [] => true
  | b :: rest =>
      (RatQ.ble mu2SplitQ b.hLo || RatQ.ble mu2SplitQ (RatQ.qAdd b.m1Max b.hLo)) &&
      checkCoreInsideKrem rest

theorem core_triangle_inside_krem :
    checkCoreInsideKrem kremBands = true := by decide

/-- Theorem S4: The exact 25-band stairstep area lies in `[15.18, 15.20]`
(specifically `15.1897...` square parameter units). -/
theorem krem_area_bounds :
    RatQ.qLe (RatQ.mkQ 1518 100 (by decide)) (totalKremArea kremBands) ∧
    RatQ.qLe (totalKremArea kremBands) (RatQ.mkQ 1520 100 (by decide)) := by
  decide

/-! ### Complete Zero-Gap Partition of the Entire 2D Half-Plane `[0, inf) x (0, inf)` -/

/-- The five certified regimes partitioning `(mu_1, h) in [0, inf) x (0, inf)`. -/
inductive Regime where
  | thinStrip      : Regime  -- 0 < h <= h_thin, all mu_1 >= 0
  | thickHalfPlane : Regime  -- h >= H_out = 5.25, all mu_1 >= 0
  | largeMu1Right  : Regime  -- h_thin < h < 5.25, mu_1 >= M_out(h)
  | compactOuter   : Regime  -- h_thin < h < 5.25, 0 <= mu_1 < M_out(h), mu_1 + h >= 2
  | compactCore    : Regime  -- h_thin < h < 5.25, 0 <= mu_1 < M_out(h), mu_1 + h < 2
  deriving Repr, DecidableEq

/-- Membership predicate for each of the five regimes in an ordered field `R`,
parameterized by the seam constants `h_thin`, `h_out`, `mu2_split`, and outer
threshold function `M_out : R -> R`. -/
def InRegime {R : Type} [OrderedField R]
    (h_thin h_out mu2_split : R) (M_out : R → R) (r : Regime) (mu1 h : R) : Prop :=
  match r with
  | .thinStrip      => (0 : R) < h ∧ h ≤ h_thin ∧ (0 : R) ≤ mu1
  | .thickHalfPlane => h_out ≤ h ∧ (0 : R) ≤ mu1
  | .largeMu1Right  => h_thin < h ∧ h < h_out ∧ M_out h ≤ mu1
  | .compactOuter   => h_thin < h ∧ h < h_out ∧ (0 : R) ≤ mu1 ∧ mu1 < M_out h ∧ mu2_split ≤ mu1 + h
  | .compactCore    => h_thin < h ∧ h < h_out ∧ (0 : R) ≤ mu1 ∧ mu1 < M_out h ∧ mu1 + h < mu2_split

/-- Theorem S5 (Full-2D Zero-Gap Partition Theorem):
For EVERY pair `(mu1, h)` in an ordered field `R` with `mu1 >= 0` and `h > 0`,
there exists a certified regime `r : Regime` containing `(mu1, h)` (hence
`UNCOVERED_AREA = 0` across the entire unbounded quarter-plane `[0, inf) x (0, inf)`). -/
theorem full_2d_plane_partition_complete {R : Type} [OrderedField R]
    (h_thin h_out mu2_split : R) (M_out : R → R)
    (mu1 h : R) (hmu1 : (0 : R) ≤ mu1) (hh : (0 : R) < h) :
    ∃ r : Regime, InRegime h_thin h_out mu2_split M_out r mu1 h := by
  rcases le_or_lt h h_thin with hle_thin | hgt_thin
  · exact ⟨.thinStrip, hh, hle_thin, hmu1⟩
  · rcases le_or_lt h_out h with hge_out | hlt_out
    · exact ⟨.thickHalfPlane, hge_out, hmu1⟩
    · rcases le_or_lt (M_out h) mu1 with hge_M | hlt_M
      · exact ⟨.largeMu1Right, hgt_thin, hlt_out, hge_M⟩
      · rcases le_or_lt mu2_split (mu1 + h) with hge_2 | hlt_2
        · exact ⟨.compactOuter, hgt_thin, hlt_out, hmu1, hlt_M, hge_2⟩
        · exact ⟨.compactCore, hgt_thin, hlt_out, hmu1, hlt_M, hlt_2⟩

end PolyaConfocalFull2D
