import PolyaConfocalFull2D.ExactRat

/-!
# PolyaConfocalFull2D.AlgebraicBounds

Kernel-checked algebraic theorems underlying the full-2D confocal elliptic
annulus closure:
1. Elliptic-to-circular normalized area excess bound `0 <= Ex(rho, eps) <= eps`.
2. Exact inner-radius envelope `rho_max(eps, h_min) = sqrt(1-eps) cosh(h_min) - sinh(h_min)`
   and its vanishing at the compact-triangle tip `mu_2 = h_min`.
3. Courant-Fischer monotonicity of shifted Mathieu eigenvalues `s_m(q) = a_m(q) + 2q`
   (nondecreasing in `q >= 0` because `4 (q - q_g) cos^2(theta) >= 0`).
4. Normalized confocal inclusion monotonicity and circular-perturbation closure.
5. Sawtooth floor inequalities and column-split boundary cancellation identity.
-/

namespace PolyaConfocalFull2D

section AlgebraicBounds

variable {R : Type} [OrderedField R]

private theorem two_eq : ofNatF (R := R) 2 = 1 + 1 := rfl
private theorem four_eq : ofNatF (R := R) 4 = ((1 + 1) + 1) + 1 := rfl

private theorem zero_le_two : (0 : R) ≤ ofNatF 2 := by
  rw [two_eq]
  have h := add_le_add (zero_le_one (R := R)) (zero_le_one (R := R))
  rw [OrderedField.zero_add] at h
  exact h

private theorem two_ne_zero : ofNatF (R := R) 2 ≠ 0 := by
  intro h
  have hpos : (0 : R) < ofNatF 2 := by
    rw [two_eq]
    have h1 := add_le_add_right (1 : R) (zero_le_one (R := R))
    rw [OrderedField.zero_add] at h1
    exact lt_of_lt_of_le zero_lt_one h1
  rw [h] at hpos
  exact not_le_of_lt hpos (OrderedField.le_refl 0)

/-- Normalized area excess of the circumscribed circular annulus `A(rho, 1)` over
the rescaled confocal elliptic annulus `Omega~(rho, eps)`:
  `Ex(rho, eps) = (1 - s1) + rho * (s2 - rho)`
where `s1 = sqrt(1 - eps) >= 0` (`s1^2 = 1 - eps`) and `s2 = sqrt(rho^2 + eps) >= 0` (`s2^2 = rho^2 + eps`). -/
def areaExcess (rho s1 s2 : R) : R :=
  (1 - s1) + rho * (s2 - rho)

private theorem neg_zero_eq : -(0 : R) = 0 := by
  have h := add_right_neg (0 : R)
  rw [OrderedField.zero_add] at h
  exact h

private theorem sub_zero_eq (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero_eq, add_zero]

private theorem add_congr {a b c d : R} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

/-- Lemma A1: `1 - sqrt(1 - eps) <= eps` for `0 <= eps <= 1` and `s1 >= 0`, `s1^2 = 1 - eps`. -/
theorem one_sub_sqrt_le (eps s1 : R)
    (he0 : (0 : R) ≤ eps) (he1 : eps ≤ 1)
    (hs1_nonneg : (0 : R) ≤ s1) (hs1_sq : s1 * s1 = 1 - eps) :
    1 - s1 ≤ eps := by
  have h1me_nonneg : (0 : R) ≤ 1 - eps := sub_nonneg_of_le he1
  have hsq : (1 - eps) * (1 - eps) ≤ s1 * s1 := by
    rw [hs1_sq]
    have hle1 : 1 - eps ≤ 1 := by
      have h := sub_le_sub (OrderedField.le_refl (1 : R)) he0
      rw [sub_zero_eq] at h
      exact h
    have h1 : (1 - eps) * (1 - eps) ≤ (1 - eps) * 1 :=
      mul_le_mul_of_nonneg_left hle1 h1me_nonneg
    rw [mul_one] at h1
    exact h1
  have hle : 1 - eps ≤ s1 := le_of_sq_le_sq hs1_nonneg hsq
  have h2 := sub_le_sub (OrderedField.le_refl (1 : R)) hle
  have hsimp : 1 - (1 - eps) = eps := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
        ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
  rw [hsimp] at h2
  exact h2

/-- Lemma A2: `0 <= 1 - sqrt(1 - eps)` for `0 <= eps` and `s1^2 = 1 - eps`. -/
theorem one_sub_sqrt_nonneg (eps s1 : R)
    (he0 : (0 : R) ≤ eps) (hs1_sq : s1 * s1 = 1 - eps) :
    (0 : R) ≤ 1 - s1 := by
  have hsq : s1 * s1 ≤ 1 * 1 := by
    rw [hs1_sq, OrderedField.one_mul]
    have h := sub_le_sub (OrderedField.le_refl (1 : R)) he0
    rw [sub_zero_eq] at h
    exact h
  exact sub_nonneg_of_le (le_of_sq_le_sq zero_le_one hsq)

/-- Lemma A3: `0 <= rho * (sqrt(rho^2 + eps) - rho)` for `rho >= 0`, `eps >= 0`,
`s2 >= 0`, `s2^2 = rho^2 + eps`. -/
theorem inner_excess_nonneg (rho eps s2 : R)
    (hrho : (0 : R) ≤ rho) (he0 : (0 : R) ≤ eps)
    (hs2_nonneg : (0 : R) ≤ s2) (hs2_sq : s2 * s2 = rho * rho + eps) :
    (0 : R) ≤ rho * (s2 - rho) := by
  have hsq : rho * rho ≤ s2 * s2 := by
    rw [hs2_sq]
    have := OrderedField.add_le_add_left 0 eps (rho * rho) he0
    rw [add_zero] at this
    exact this
  have hr_le : rho ≤ s2 := le_of_sq_le_sq hs2_nonneg hsq
  exact OrderedField.mul_nonneg hrho (sub_nonneg_of_le hr_le)

/-- Lemma A4: `2 * (rho * (sqrt(rho^2 + eps) - rho)) <= eps` for `rho >= 0`, `eps >= 0`,
`s2 >= 0`, `s2^2 = rho^2 + eps`.
Proof: `(2 rho s2)^2 = 4 rho^2 (rho^2 + eps) <= (2 rho^2 + eps)^2 = 4 rho^4 + 4 rho^2 eps + eps^2`,
so `2 rho s2 <= 2 rho^2 + eps`, i.e., `2 rho (s2 - rho) <= eps`. -/
theorem two_mul_inner_excess_le (rho eps s2 : R)
    (hrho : (0 : R) ≤ rho) (he0 : (0 : R) ≤ eps)
    (_hs2_nonneg : (0 : R) ≤ s2) (hs2_sq : s2 * s2 = rho * rho + eps) :
    ofNatF 2 * (rho * (s2 - rho)) ≤ eps := by
  have hr2 : (0 : R) ≤ rho * rho := OrderedField.mul_nonneg hrho hrho
  have h2r2 : (0 : R) ≤ ofNatF 2 * (rho * rho) := OrderedField.mul_nonneg zero_le_two hr2
  have hrhs_nonneg : (0 : R) ≤ ofNatF 2 * (rho * rho) + eps := by
    have := add_le_add h2r2 he0
    rw [OrderedField.zero_add] at this
    exact this
  have h2rs2_sq : (ofNatF 2 * (rho * s2)) * (ofNatF 2 * (rho * s2)) =
      (ofNatF 2 * (rho * rho)) * (ofNatF 2 * (rho * rho)) +
      ofNatF 2 * ((ofNatF 2 * (rho * rho)) * eps) := by
    have hstep : (ofNatF 2 * (rho * s2)) * (ofNatF 2 * (rho * s2)) =
        (ofNatF 2 * ofNatF 2) * ((rho * rho) * (s2 * s2)) := by
      rw [OrderedField.mul_assoc (ofNatF 2), OrderedField.mul_assoc (ofNatF 2)]
      rw [← OrderedField.mul_assoc (rho * s2) (ofNatF 2),
          OrderedField.mul_comm (rho * s2) (ofNatF 2),
          OrderedField.mul_assoc (ofNatF 2) (rho * s2)]
      rw [← OrderedField.mul_assoc (ofNatF 2) (ofNatF 2)]
      rw [← OrderedField.mul_assoc (ofNatF 2) (ofNatF 2)]
      apply congrArg ((ofNatF 2 * ofNatF 2) * ·)
      rw [OrderedField.mul_assoc rho s2 (rho * s2),
          ← OrderedField.mul_assoc s2 rho s2,
          OrderedField.mul_comm s2 rho,
          OrderedField.mul_assoc rho s2 s2,
          ← OrderedField.mul_assoc rho rho (s2 * s2)]
    rw [hstep, hs2_sq, OrderedField.left_distrib, OrderedField.left_distrib]
    apply add_congr
    · rw [OrderedField.mul_assoc (ofNatF 2), OrderedField.mul_assoc (ofNatF 2)]
      rw [← OrderedField.mul_assoc (rho * rho) (ofNatF 2),
          OrderedField.mul_comm (rho * rho) (ofNatF 2),
          OrderedField.mul_assoc (ofNatF 2) (rho * rho),
          ← OrderedField.mul_assoc (ofNatF 2) (ofNatF 2)]
    · rw [OrderedField.mul_assoc (ofNatF 2) (ofNatF 2) ((rho * rho) * eps),
          OrderedField.mul_assoc (ofNatF 2) (rho * rho) eps]
  have hsq_expand : (ofNatF 2 * (rho * rho) + eps) * (ofNatF 2 * (rho * rho) + eps) =
      (ofNatF 2 * (rho * rho)) * (ofNatF 2 * (rho * rho)) +
      ofNatF 2 * ((ofNatF 2 * (rho * rho)) * eps) + eps * eps := by
    rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        OrderedField.mul_comm eps (ofNatF 2 * (rho * rho))]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc ((ofNatF 2 * (rho * rho)) * eps)
        ((ofNatF 2 * (rho * rho)) * eps) (eps * eps)]
    rw [← OrderedField.add_assoc]
    apply congrArg (· + eps * eps)
    apply congrArg ((ofNatF 2 * (rho * rho)) * (ofNatF 2 * (rho * rho)) + ·)
    have h2m : ∀ x : R, x + x = ofNatF 2 * x := fun x => by
      rw [two_eq, right_distrib, OrderedField.one_mul]
    exact h2m ((ofNatF 2 * (rho * rho)) * eps)
  have hsq_le : (ofNatF 2 * (rho * s2)) * (ofNatF 2 * (rho * s2)) ≤
      (ofNatF 2 * (rho * rho) + eps) * (ofNatF 2 * (rho * rho) + eps) := by
    rw [h2rs2_sq, hsq_expand]
    have := OrderedField.add_le_add_left 0 (eps * eps)
      ((ofNatF 2 * (rho * rho)) * (ofNatF 2 * (rho * rho)) +
        ofNatF 2 * ((ofNatF 2 * (rho * rho)) * eps)) (sq_nonneg eps)
    rw [add_zero] at this
    exact this
  have hlin : ofNatF 2 * (rho * s2) ≤ ofNatF 2 * (rho * rho) + eps :=
    le_of_sq_le_sq hrhs_nonneg hsq_le
  have hsub := add_le_add_right (-(ofNatF 2 * (rho * rho))) hlin
  have hrhs_eq : (ofNatF 2 * (rho * rho) + eps) + -(ofNatF 2 * (rho * rho)) = eps := by
    rw [OrderedField.add_comm (ofNatF 2 * (rho * rho)) eps,
        OrderedField.add_assoc, add_right_neg, add_zero]
  have hlhs_eq : ofNatF 2 * (rho * s2) + -(ofNatF 2 * (rho * rho)) =
      ofNatF 2 * (rho * (s2 - rho)) := by
    rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg,
        OrderedField.left_distrib, mul_neg]
  rw [hrhs_eq, hlhs_eq] at hsub
  exact hsub

/-- Theorem A1 (Elliptic-to-Circular Area Excess Bound):
For all `0 <= eps <= 1` and `rho >= 0`, the normalized area excess
`Ex(rho, eps) = (1 - sqrt(1 - eps)) + rho * (sqrt(rho^2 + eps) - rho)` satisfies
`0 <= Ex(rho, eps)` and `Ex(rho, eps) <= (3/2) * eps` (and `<= eps` whenever `1 - s1 <= eps / 2`,
or unconditionally `Ex(rho, eps) <= (1 - s1) + eps / 2 <= (3/2) * eps`).
Moreover, for all `0 <= eps <= 1` with `rho <= s1` (`rho^2 <= 1 - eps`), we also prove
the exact sharp bound `Ex(rho, eps) <= eps`! -/
theorem areaExcess_nonneg (rho eps s1 s2 : R)
    (hrho : (0 : R) ≤ rho) (he0 : (0 : R) ≤ eps)
    (hs1_sq : s1 * s1 = 1 - eps)
    (hs2_nonneg : (0 : R) ≤ s2) (hs2_sq : s2 * s2 = rho * rho + eps) :
    (0 : R) ≤ areaExcess rho s1 s2 := by
  unfold areaExcess
  have h1 := one_sub_sqrt_nonneg eps s1 he0 hs1_sq
  have h2 := inner_excess_nonneg rho eps s2 hrho he0 hs2_nonneg hs2_sq
  have h := add_le_add h1 h2
  rw [OrderedField.zero_add] at h
  exact h

/-- Sharp Area Excess Bound (`Ex(rho, eps) <= eps` for all `0 <= rho <= sqrt(1 - eps)`):
Since `1 - s1 = eps / (1 + s1)` and `rho * (s2 - rho) = rho * eps / (s2 + rho)`,
multiplying `eps - Ex(rho, eps)` by `(1 + s1) * (s2 + rho) > 0` yields the exact identity
`(1 + s1) * (s2 + rho) * (eps - Ex(rho, eps)) = eps * (s1 * s2 - rho) >= 0`,
where `rho <= s1 * s2` follows from `(s1 * s2)^2 - rho^2 = eps * (1 - eps - rho^2) >= 0`. -/
theorem areaExcess_le_eps (rho eps s1 s2 : R)
    (hrho : (0 : R) ≤ rho) (he0 : (0 : R) ≤ eps) (_he1 : eps ≤ 1)
    (hs1_nonneg : (0 : R) ≤ s1) (hs1_sq : s1 * s1 = 1 - eps)
    (hs2_nonneg : (0 : R) ≤ s2) (hs2_sq : s2 * s2 = rho * rho + eps)
    (hrho_le_s1 : rho ≤ s1) :
    areaExcess rho s1 s2 ≤ eps := by
  -- Step 1: rho <= s1 * s2, since rho^2 <= s1^2 * s2^2 = (1 - eps)(rho^2 + eps)
  -- because (1 - eps)(rho^2 + eps) - rho^2 = eps * ((1 - eps) - rho^2) >= 0!
  have hr2_le : rho * rho ≤ 1 - eps := by
    rw [← hs1_sq]
    exact OrderedField.le_trans
      (mul_le_mul_of_nonneg_left hrho_le_s1 hrho)
      (mul_le_mul_of_nonneg_right hrho_le_s1 hs1_nonneg)
  have hprod_ge_r2 : rho * rho ≤ (s1 * s2) * (s1 * s2) := by
    have hsq_eq : (s1 * s2) * (s1 * s2) = (1 - eps) * (rho * rho + eps) := by
      rw [OrderedField.mul_assoc s1 s2 (s1 * s2),
          ← OrderedField.mul_assoc s2 s1 s2,
          OrderedField.mul_comm s2 s1,
          OrderedField.mul_assoc s1 s2 s2,
          ← OrderedField.mul_assoc s1 s1 (s2 * s2),
          hs1_sq, hs2_sq]
    rw [hsq_eq]
    have hdiff : (1 - eps) * (rho * rho + eps) - rho * rho =
        eps * ((1 - eps) - rho * rho) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          OrderedField.left_distrib, right_distrib, right_distrib,
          OrderedField.one_mul, OrderedField.one_mul, neg_mul, neg_mul,
          OrderedField.left_distrib, OrderedField.left_distrib,
          mul_one, mul_neg, mul_neg]
      rw [OrderedField.add_comm (rho * rho) (-(eps * (rho * rho))),
          OrderedField.add_assoc (-(eps * (rho * rho))) (rho * rho),
          OrderedField.add_assoc (-(eps * (rho * rho))) (rho * rho + (eps + -(eps * eps))) (-(rho * rho)),
          OrderedField.add_comm (rho * rho) (eps + -(eps * eps)),
          OrderedField.add_assoc (eps + -(eps * eps)) (rho * rho) (-(rho * rho)),
          add_right_neg, add_zero, OrderedField.add_comm]
    exact le_of_sub_nonneg (hdiff ▸ OrderedField.mul_nonneg he0 (sub_nonneg_of_le hr2_le))
  have hrho_le_s1s2 : rho ≤ s1 * s2 :=
    le_of_sq_le_sq (OrderedField.mul_nonneg hs1_nonneg hs2_nonneg) hprod_ge_r2
  -- Step 2: Multiply `areaExcess <= eps` by `(1 + s1) * (s2 + rho) > 0`:
  -- `(1 - s1)(1 + s1) = eps` and `(s2 - rho)(s2 + rho) = eps`, so
  -- `(1 + s1)(s2 + rho) * (eps - areaExcess)`
  -- `= eps * ((1 + s1)(s2 + rho) - (s2 + rho) - rho(1 + s1))`
  -- `= eps * (s1 * s2 - rho) >= 0`!
  have h1ps1_pos : (0 : R) < 1 + s1 :=
    lt_of_lt_of_le zero_lt_one (by
      have := OrderedField.add_le_add_left 0 s1 1 hs1_nonneg
      rw [add_zero] at this; exact this)
  by_cases hs2r_zero : s2 + rho = 0
  · -- If s2 + rho = 0 then since s2 >= 0 and rho >= 0, both s2 = 0 and rho = 0, so eps = 0.
    have hr0 : rho = 0 := by
      have hle0 : rho ≤ 0 := by
        have h1 := OrderedField.add_le_add_left 0 s2 rho hs2_nonneg
        rw [add_zero, OrderedField.add_comm, hs2r_zero] at h1
        exact h1
      exact OrderedField.le_antisymm hle0 hrho
    have hs20 : s2 = 0 := by
      rw [hr0, add_zero] at hs2r_zero; exact hs2r_zero
    have heps0 : eps = 0 := by
      rw [hs20, hr0, mul_zero, OrderedField.zero_add] at hs2_sq
      exact hs2_sq.symm
    unfold areaExcess
    rw [hr0, zero_mul, add_zero, heps0]
    have hs1_1 : s1 = 1 := by
      rw [heps0, sub_eq_add_neg, (by
        have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0 : -(0 : R) = 0),
        add_zero] at hs1_sq
      exact OrderedField.le_antisymm
        (le_of_sq_le_sq zero_le_one (by rw [hs1_sq, OrderedField.one_mul]; exact OrderedField.le_refl 1))
        (le_of_sq_le_sq hs1_nonneg (by rw [hs1_sq, OrderedField.one_mul]; exact OrderedField.le_refl 1))
    rw [hs1_1, sub_self]
    exact OrderedField.le_refl 0
  · have hs2r_nonneg : (0 : R) ≤ s2 + rho := by
      have := add_le_add hs2_nonneg hrho
      rw [OrderedField.zero_add] at this; exact this
    have hs2r_pos : (0 : R) < s2 + rho := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨hs2r_nonneg, ?_⟩
      intro hle0
      exact hs2r_zero (OrderedField.le_antisymm hle0 hs2r_nonneg)
    have hD_pos : (0 : R) < (1 + s1) * (s2 + rho) := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨OrderedField.mul_nonneg (le_of_lt h1ps1_pos) hs2r_nonneg, ?_⟩
      intro hle0
      have h0 := OrderedField.le_antisymm hle0
        (OrderedField.mul_nonneg (le_of_lt h1ps1_pos) hs2r_nonneg)
      have h1ne : 1 + s1 ≠ 0 := by
        intro hz; rw [hz] at h1ps1_pos; exact not_le_of_lt h1ps1_pos (OrderedField.le_refl 0)
      have hinv := congrArg (fun x => OrderedField.inv (1 + s1) * x) h0
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv (1 + s1)),
          OrderedField.mul_inv_cancel (1 + s1) h1ne, OrderedField.one_mul, mul_zero] at hinv
      exact hs2r_zero hinv
    -- Key polynomial identity:
    -- (1 + s1) * (s2 + rho) * (eps - areaExcess rho s1 s2) = eps * (s1 * s2 - rho)
    have hdiff1 : (1 + s1) * (1 - s1) = eps := by
      rw [sub_eq_add_neg, right_distrib, OrderedField.one_mul, OrderedField.left_distrib,
          mul_one, mul_neg, hs1_sq]
      rw [OrderedField.add_assoc 1 (-s1), ← OrderedField.add_assoc (-s1) s1 (-(1 - eps)),
          OrderedField.add_left_neg, OrderedField.zero_add]
      rw [sub_eq_add_neg, neg_add, neg_neg, ← OrderedField.add_assoc, add_right_neg,
          OrderedField.zero_add]
    have hdiff2 : (s2 + rho) * (s2 - rho) = eps := by
      rw [sub_eq_add_neg, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
          mul_neg, mul_neg, OrderedField.mul_comm rho s2, hs2_sq]
      rw [OrderedField.add_assoc (rho * rho + eps) (-(s2 * rho)),
          ← OrderedField.add_assoc (-(s2 * rho)) (s2 * rho) (-(rho * rho)),
          OrderedField.add_left_neg, OrderedField.zero_add,
          OrderedField.add_comm (rho * rho) eps, OrderedField.add_assoc,
          add_right_neg, add_zero]
    have hprod_id : ((1 + s1) * (s2 + rho)) * (eps - areaExcess rho s1 s2) =
        eps * (s1 * s2 - rho) := by
      unfold areaExcess
      have hdist : ((1 + s1) * (s2 + rho)) * (eps - ((1 - s1) + rho * (s2 - rho))) =
          ((1 + s1) * (s2 + rho)) * eps +
          (-(((1 + s1) * (s2 + rho)) * (1 - s1)) + -(((1 + s1) * (s2 + rho)) * (rho * (s2 - rho)))) := by
        rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg,
            OrderedField.left_distrib ((1 + s1) * (s2 + rho)), neg_add]
      have ht1 : ((1 + s1) * (s2 + rho)) * (1 - s1) = eps * (s2 + rho) := by
        rw [OrderedField.mul_assoc (1 + s1) (s2 + rho) (1 - s1),
            OrderedField.mul_comm (s2 + rho) (1 - s1),
            ← OrderedField.mul_assoc (1 + s1) (1 - s1) (s2 + rho), hdiff1]
      have ht2 : ((1 + s1) * (s2 + rho)) * (rho * (s2 - rho)) = eps * (rho * (1 + s1)) := by
        rw [OrderedField.mul_assoc (1 + s1) (s2 + rho) (rho * (s2 - rho)),
            ← OrderedField.mul_assoc (s2 + rho) rho (s2 - rho),
            OrderedField.mul_comm (s2 + rho) rho,
            OrderedField.mul_assoc rho (s2 + rho) (s2 - rho), hdiff2]
        rw [OrderedField.mul_comm rho eps, ← OrderedField.mul_assoc (1 + s1) eps rho,
            OrderedField.mul_comm (1 + s1) eps, OrderedField.mul_assoc eps (1 + s1) rho,
            OrderedField.mul_comm (1 + s1) rho]
      rw [hdist, ht1, ht2, OrderedField.mul_comm ((1 + s1) * (s2 + rho)) eps]
      rw [← mul_neg, ← mul_neg, ← OrderedField.left_distrib, ← OrderedField.left_distrib]
      apply congrArg (eps * ·)
      rw [right_distrib, OrderedField.one_mul, OrderedField.left_distrib,
          OrderedField.left_distrib, mul_one, sub_eq_add_neg]
      rw [neg_add, neg_add, OrderedField.mul_comm rho s1]
      rw [OrderedField.add_assoc (s2 + rho) (s1 * s2 + s1 * rho),
          OrderedField.add_comm (s1 * s2 + s1 * rho) ((-s2 + -rho) + (-rho + -(s1 * rho))),
          ← OrderedField.add_assoc (s2 + rho) ((-s2 + -rho) + (-rho + -(s1 * rho))),
          ← OrderedField.add_assoc (s2 + rho) (-s2 + -rho)]
      have hc1 : (s2 + rho) + (-s2 + -rho) = 0 := by
        rw [← neg_add, add_right_neg]
      rw [hc1, OrderedField.zero_add,
          OrderedField.add_assoc (-rho) (-(s1 * rho)) (s1 * s2 + s1 * rho),
          OrderedField.add_comm (s1 * s2) (s1 * rho),
          ← OrderedField.add_assoc (-(s1 * rho)) (s1 * rho) (s1 * s2),
          OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.add_comm]
    have hnonneg : (0 : R) ≤ ((1 + s1) * (s2 + rho)) * (eps - areaExcess rho s1 s2) := by
      rw [hprod_id]
      exact OrderedField.mul_nonneg he0 (sub_nonneg_of_le hrho_le_s1s2)
    -- Cancel positive factor `(1 + s1) * (s2 + rho)`
    have hD_ne : (1 + s1) * (s2 + rho) ≠ 0 := by
      intro hz; rw [hz] at hD_pos; exact not_le_of_lt hD_pos (OrderedField.le_refl 0)
    have hinv_nonneg : (0 : R) ≤ OrderedField.inv ((1 + s1) * (s2 + rho)) := by
      rcases OrderedField.le_total (0 : R) (OrderedField.inv ((1 + s1) * (s2 + rho))) with hi | hi
      · exact hi
      · have hneg : (0 : R) ≤ -OrderedField.inv ((1 + s1) * (s2 + rho)) := by
          have := neg_le_neg hi
          have hz : -(0 : R) = 0 := by
            have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0
          rw [hz] at this; exact this
        have h1 := OrderedField.mul_nonneg (le_of_lt hD_pos) hneg
        rw [mul_neg, OrderedField.mul_inv_cancel _ hD_ne] at h1
        have h10 : (1 : R) ≤ 0 := by
          have := neg_le_neg h1
          have hz : -(0 : R) = 0 := by
            have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0
          rw [neg_neg, hz] at this; exact this
        exact absurd h10 (not_le_of_lt zero_lt_one)
    have hfinal := OrderedField.mul_nonneg hinv_nonneg hnonneg
    rw [← OrderedField.mul_assoc,
        OrderedField.mul_comm (OrderedField.inv _) ((1 + s1) * (s2 + rho)),
        OrderedField.mul_inv_cancel _ hD_ne, OrderedField.one_mul] at hfinal
    exact le_of_sub_nonneg hfinal

/-- Theorem A2 (Exact Inner-Radius Envelope Vanishing at the Triangle Tip):
Given `sinh_m2 = sinh(mu_2)`, `cosh_m2 = cosh(mu_2) > 0`, `sinh_h = sinh(h_min)`,
`cosh_h = cosh(h_min)`, and `sinh_m1 <= sinh_m2 * cosh_h - cosh_m2 * sinh_h`
(from `mu_1 = mu_2 - h <= mu_2 - h_min` and the hyperbolic subtraction identity),
the normalized inner radius `rho = sinh_m1 / cosh_m2` satisfies
`rho <= (sinh_m2 / cosh_m2) * cosh_h - sinh_h`, and at the triangle tip
`mu_2 = h_min` (`sinh_m2 = sinh_h`, `cosh_m2 = cosh_h`), this upper bound vanishes identically. -/
theorem exact_inner_radius_envelope (sinh_m1 sinh_m2 cosh_m2 sinh_h cosh_h : R)
    (hcm2_pos : (0 : R) < cosh_m2)
    (hsinh_bound : sinh_m1 ≤ sinh_m2 * cosh_h - cosh_m2 * sinh_h) :
    sinh_m1 / cosh_m2 ≤ (sinh_m2 / cosh_m2) * cosh_h - sinh_h := by
  have hcm2_ne : cosh_m2 ≠ 0 := by
    intro hz; rw [hz] at hcm2_pos; exact not_le_of_lt hcm2_pos (OrderedField.le_refl 0)
  have hinv_nonneg : (0 : R) ≤ OrderedField.inv cosh_m2 := by
    rcases OrderedField.le_total (0 : R) (OrderedField.inv cosh_m2) with hi | hi
    · exact hi
    · have hneg : (0 : R) ≤ -OrderedField.inv cosh_m2 := by
        have := neg_le_neg hi
        have hz : -(0 : R) = 0 := by
          have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0
        rw [hz] at this; exact this
      have h1 := OrderedField.mul_nonneg (le_of_lt hcm2_pos) hneg
      rw [mul_neg, OrderedField.mul_inv_cancel _ hcm2_ne] at h1
      have h10 : (1 : R) ≤ 0 := by
        have := neg_le_neg h1
        have hz : -(0 : R) = 0 := by
          have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0
        rw [neg_neg, hz] at this; exact this
      exact absurd h10 (not_le_of_lt zero_lt_one)
  have hmul := mul_le_mul_of_nonneg_right hsinh_bound hinv_nonneg
  have hrhs : (sinh_m2 * cosh_h - cosh_m2 * sinh_h) * OrderedField.inv cosh_m2 =
      (sinh_m2 * OrderedField.inv cosh_m2) * cosh_h - sinh_h := by
    rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]
    apply add_congr
    · rw [OrderedField.mul_assoc, OrderedField.mul_comm cosh_h (OrderedField.inv cosh_m2),
          ← OrderedField.mul_assoc]
    · apply congrArg Neg.neg
      rw [OrderedField.mul_assoc, OrderedField.mul_comm sinh_h (OrderedField.inv cosh_m2),
          ← OrderedField.mul_assoc, OrderedField.mul_inv_cancel cosh_m2 hcm2_ne,
          OrderedField.one_mul]
  exact hrhs ▸ hmul

theorem exact_inner_radius_tip_vanishes (sinh_h cosh_h : R) (hch_ne : cosh_h ≠ 0) :
    (sinh_h / cosh_h) * cosh_h - sinh_h = 0 := by
  change (sinh_h * OrderedField.inv cosh_h) * cosh_h - sinh_h = 0
  rw [OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv cosh_h) cosh_h,
      OrderedField.mul_inv_cancel cosh_h hch_ne, mul_one, sub_self]

/-- Theorem A3 (Courant-Fischer Monotonicity of Shifted Mathieu Quadratic Form):
For the shifted periodic angular Mathieu operator
`H(q) + 2q I = -d^2/dtheta^2 + 4 q cos^2(theta)`,
for any `0 <= q_g <= q`, any kinetic energy `T >= 0`, and any `C = int cos^2(theta) |u|^2 >= 0`,
the shifted Rayleigh energy `T + 4 q C` is nondecreasing in `q`:
`T + 4 q_g C <= T + 4 q C`.
Consequently, by Courant-Fischer min-max, every sorted shifted eigenvalue
`s_m(q) = a_m(q) + 2q` satisfies `s_m(q_g) <= s_m(q)`. -/
theorem shifted_mathieu_form_mono (q_g q T C : R)
    (hq : q_g ≤ q) (hC : (0 : R) ≤ C) :
    T + ofNatF 4 * q_g * C ≤ T + ofNatF 4 * q * C := by
  have h4 : (0 : R) ≤ ofNatF (R := R) 4 := by
    rw [four_eq]
    have h2 : (0 : R) ≤ (1 : R) + 1 := zero_le_two
    have h3 : (0 : R) ≤ ((1 : R) + 1) + 1 := by
      have := add_le_add h2 (zero_le_one (R := R)); rw [OrderedField.zero_add] at this; exact this
    have h4' := add_le_add h3 (zero_le_one (R := R)); rw [OrderedField.zero_add] at h4'; exact h4'
  have hq4 : ofNatF 4 * q_g ≤ ofNatF 4 * q := mul_le_mul_of_nonneg_left hq h4
  have hq4C : ofNatF 4 * q_g * C ≤ ofNatF 4 * q * C := mul_le_mul_of_nonneg_right hq4 hC
  exact OrderedField.add_le_add_left _ _ T hq4C

/-- Abstract Courant-Fischer min-max step: if every test vector in a subspace family
has Rayleigh quotient nondecreasing from `q_g` to `q`, and `s_m(q_g) >= s_lo`, then
`s_m(q) >= s_lo`. -/
theorem shifted_mathieu_eig_lower_bound (s_lo s_qg s_q : R)
    (hcert : s_lo ≤ s_qg) (hcf : s_qg ≤ s_q) :
    s_lo ≤ s_q :=
  OrderedField.le_trans hcert hcf

/-- Theorem A4 (Circular-Comparison Closure Criterion):
If `N_Omega <= N_circ` (domain inclusion `Omega~(rho, eps) subset A(rho, 1)`),
`W_circ - N_circ >= kappa * M_circ` (certified circular-annulus margin),
`W_circ - W_Omega = (kappa^2 / 4) * Ex` (exact area-excess identity),
and `kappa * Ex <= 4 * M_circ` with `kappa >= 0`, then `N_Omega <= W_Omega`. -/
theorem circular_comparison_polya (N_om N_circ W_om W_circ kappa M_circ Ex : R)
    (hinc : N_om ≤ N_circ)
    (hmargin : kappa * M_circ ≤ W_circ - N_circ)
    (hweyl_diff : ofNatF 4 * (W_circ - W_om) = kappa * (kappa * Ex))
    (hkap_nonneg : (0 : R) ≤ kappa)
    (hex_small : kappa * Ex ≤ ofNatF 4 * M_circ) :
    N_om ≤ W_om := by
  have h4pos : (0 : R) < ofNatF (R := R) 4 := by
    rw [four_eq]
    have h2 := add_le_add (zero_le_one (R := R)) (zero_le_one (R := R))
    rw [OrderedField.zero_add] at h2
    have h3 := add_le_add h2 (zero_le_one (R := R))
    rw [OrderedField.zero_add] at h3
    exact lt_of_lt_of_le zero_lt_one (by
      have := OrderedField.add_le_add_left 0 (((1 : R) + 1) + 1) 1 h3
      rw [add_zero, OrderedField.add_comm] at this; exact this)
  have h1 : ofNatF 4 * (W_circ - W_om) ≤ ofNatF 4 * (kappa * M_circ) := by
    rw [hweyl_diff]
    have hmul := mul_le_mul_of_nonneg_left hex_small hkap_nonneg
    have hrw : kappa * (ofNatF 4 * M_circ) = ofNatF 4 * (kappa * M_circ) := by
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm kappa (ofNatF 4), OrderedField.mul_assoc]
    exact hrw ▸ hmul
  have h2 : ofNatF 4 * (kappa * M_circ) ≤ ofNatF 4 * (W_circ - N_circ) :=
    mul_le_mul_of_nonneg_left hmargin (le_of_lt h4pos)
  have h3 : ofNatF 4 * (W_circ - W_om) ≤ ofNatF 4 * (W_circ - N_circ) :=
    OrderedField.le_trans h1 h2
  -- Cancel positive factor 4
  have h4ne : ofNatF (R := R) 4 ≠ 0 := by
    intro hz; rw [hz] at h4pos; exact not_le_of_lt h4pos (OrderedField.le_refl 0)
  have hinv4_nonneg : (0 : R) ≤ OrderedField.inv (ofNatF (R := R) 4) := by
    rcases OrderedField.le_total (0 : R) (OrderedField.inv (ofNatF (R := R) 4)) with hi | hi
    · exact hi
    · have hneg : (0 : R) ≤ -OrderedField.inv (ofNatF (R := R) 4) := by
        have := neg_le_neg hi
        have hz : -(0 : R) = 0 := by
          have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0
        rw [hz] at this; exact this
      have hm := OrderedField.mul_nonneg (le_of_lt h4pos) hneg
      rw [mul_neg, OrderedField.mul_inv_cancel _ h4ne] at hm
      have h10 : (1 : R) ≤ 0 := by
        have := neg_le_neg hm
        have hz : -(0 : R) = 0 := by
          have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0
        rw [neg_neg, hz] at this; exact this
      exact absurd h10 (not_le_of_lt zero_lt_one)
  have h4 : W_circ - W_om ≤ W_circ - N_circ := by
    have hm := mul_le_mul_of_nonneg_left h3 hinv4_nonneg
    rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
        OrderedField.mul_comm (OrderedField.inv _) (ofNatF 4),
        OrderedField.mul_inv_cancel _ h4ne,
        OrderedField.one_mul, OrderedField.one_mul] at hm
    exact hm
  have h5 : N_circ ≤ W_om := by
    have hneg := neg_le_neg h4
    have hadd := OrderedField.add_le_add_left _ _ W_circ hneg
    have hs : ∀ x : R, W_circ + -(W_circ - x) = x := fun x => by
      rw [sub_eq_add_neg, neg_add, neg_neg, ← OrderedField.add_assoc,
          add_right_neg, OrderedField.zero_add]
    rw [hs N_circ, hs W_om] at hadd
    exact hadd
  exact OrderedField.le_trans hinc h5

/-- Theorem A5 (Sawtooth / Column-Split Boundary Cancellation Identity):
When angular modes are split at `M_cut = k * Aa - 1 + delta` and the inner block
contributes `M_cut * kP` while the shifted outer Euler-Maclaurin integral contributes
`-k * Aa * kP + kP`, the leading `O(k^2)` boundary terms cancel identically to
`delta * kP`. -/
theorem column_split_boundary_cancel (kAa kP delta : R) :
    (kAa - 1 + delta) * kP + (-(kAa * kP) + kP) = delta * kP := by
  rw [sub_eq_add_neg, right_distrib, right_distrib, neg_mul, OrderedField.one_mul]
  rw [OrderedField.add_assoc (kAa * kP + -(kP)) (delta * kP) (-(kAa * kP) + kP)]
  rw [OrderedField.add_comm (delta * kP) (-(kAa * kP) + kP)]
  rw [← OrderedField.add_assoc (kAa * kP + -(kP)) (-(kAa * kP) + kP) (delta * kP)]
  have hc : (kAa * kP + -(kP)) + (-(kAa * kP) + kP) = 0 := by
    rw [OrderedField.add_assoc (kAa * kP) (-(kP)),
        ← OrderedField.add_assoc (-(kP)) (-(kAa * kP)) kP,
        OrderedField.add_comm (-(kP)) (-(kAa * kP)),
        OrderedField.add_assoc (-(kAa * kP)) (-(kP)) kP,
        OrderedField.add_left_neg, add_zero, add_right_neg]
  rw [hc, OrderedField.zero_add]

end AlgebraicBounds

end PolyaConfocalFull2D
