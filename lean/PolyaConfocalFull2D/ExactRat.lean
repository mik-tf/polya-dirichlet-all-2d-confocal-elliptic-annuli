/-!
# PolyaConfocalFull2D.ExactRat

Standalone ordered-field abstraction (zero Mathlib dependencies) together with
a concrete constructive exact-rational model `RatQ` supporting kernel-decidable
inequalities (`decide`, zero `native_decide`).
-/

namespace PolyaConfocalFull2D

class OrderedField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LE R, LT R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : R) ≠ 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ (b ≤ a)
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b

section FieldLemmas

variable {R : Type} [OrderedField R]

instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Div R := ⟨fun a b => a * OrderedField.inv b⟩

def ofNatF : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 1 => ofNatF n + 1

def ofIntF : Int → R
  | Int.ofNat n => ofNatF n
  | Int.negSucc n => -(ofNatF (n + 1))

theorem add_zero (a : R) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← OrderedField.add_assoc, OrderedField.add_comm a b, OrderedField.add_assoc]

theorem add_right_comm (a b c : R) : (a + b) + c = (a + c) + b := by
  rw [OrderedField.add_assoc, OrderedField.add_comm b c, ← OrderedField.add_assoc]

theorem mul_one (a : R) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by rw [← OrderedField.left_distrib, add_zero]
  have h2 := congrArg (fun x => x + (-(a * 0))) h
  rw [OrderedField.add_assoc, add_right_neg, add_zero] at h2
  exact h2

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_right_neg, zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h
  rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [OrderedField.mul_comm, neg_mul, OrderedField.mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : (-a) + (-(-a)) = 0 := add_right_neg (-a)
  have h2 := congrArg (fun x => a + x) h
  rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add, add_zero] at h2
  exact h2

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (-a), OrderedField.add_comm b (-a),
        OrderedField.add_assoc (-a) b (-b), add_right_neg, add_zero, add_right_neg]
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add, add_zero] at h2
  exact h2.symm

theorem sub_self (a : R) : a - a = 0 := add_right_neg a

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

theorem add_le_add_right {a b : R} (c : R) (h : a ≤ b) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right c h1) (OrderedField.add_le_add_left c d b h2)

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : (0 : R) ≤ b - a := by
  have h1 := add_le_add_right (-a) h
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : (0 : R) ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right a h
  rw [OrderedField.zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (-a) h
  rw [add_right_neg] at h1
  have h2 := OrderedField.add_le_add_left 0 (b + (-a)) (-b) h1
  rw [add_zero, ← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add] at h2
  exact h2

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  have hd : (0 : R) ≤ b - a := sub_nonneg_of_le h
  have hm : (0 : R) ≤ c * (b - a) := OrderedField.mul_nonneg hc hd
  rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg] at hm
  exact le_of_sub_nonneg hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases OrderedField.le_total (0 : R) a with ha | ha
  · exact OrderedField.mul_nonneg ha ha
  · have hna : (0 : R) ≤ -a := by
      have h1 := neg_le_neg ha
      have hz : -(0 : R) = 0 := by
        have h0 := add_right_neg (0 : R); rw [OrderedField.zero_add] at h0; exact h0
      rw [hz] at h1; exact h1
    have hsq := OrderedField.mul_nonneg hna hna
    rw [neg_mul, mul_neg, neg_neg] at hsq
    exact hsq

theorem zero_le_one : (0 : R) ≤ 1 := by
  have h := sq_nonneg (1 : R)
  rw [OrderedField.one_mul] at h
  exact h

theorem zero_lt_one : (0 : R) < 1 := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨zero_le_one, ?_⟩
  intro h10
  exact OrderedField.zero_ne_one (OrderedField.le_antisymm zero_le_one h10)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).2

theorem lt_of_not_le {a b : R} (h : ¬ (b ≤ a)) : a < b := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨?_, h⟩
  rcases OrderedField.le_total a b with hab | hba
  · exact hab
  · exact absurd hba h

theorem le_or_lt (a b : R) : a ≤ b ∨ b < a := by
  rcases OrderedField.le_total a b with hab | hba
  · exact Or.inl hab
  · by_cases h : a ≤ b
    · exact Or.inl h
    · exact Or.inr (lt_of_not_le h)

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h2 ⊢
  refine ⟨OrderedField.le_trans h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (OrderedField.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h1 ⊢
  refine ⟨OrderedField.le_trans h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (OrderedField.le_trans h2 hca)

theorem le_of_sq_le_sq {a b : R} (hb : (0 : R) ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b < a := lt_of_not_le hab
    have hbl : b ≤ a := le_of_lt hba
    have ha0 : (0 : R) ≤ a := OrderedField.le_trans hb hbl
    have hdiff_pos : (0 : R) < a - b := by
      rw [OrderedField.lt_iff_le_not_le]
      refine ⟨sub_nonneg_of_le hbl, ?_⟩
      intro hle0
      have := le_of_sub_nonneg (by
        have h1 := add_le_add_right b hle0
        rw [sub_add_cancel, OrderedField.zero_add] at h1
        exact sub_nonneg_of_le h1)
      exact hab this
    have hsum_pos : (0 : R) < a + b := by
      have hba_pos : (0 : R) < a := lt_of_le_of_lt hb hba
      have hadd := add_le_add_right b (le_of_lt hba_pos)
      rw [OrderedField.zero_add] at hadd
      exact lt_of_lt_of_le hba_pos (by
        have := OrderedField.add_le_add_left 0 b a hb
        rw [add_zero] at this; exact this)
    have hprod_nonneg : (0 : R) ≤ (a - b) * (a + b) :=
      OrderedField.mul_nonneg (le_of_lt hdiff_pos) (le_of_lt hsum_pos)
    have hident : (a - b) * (a + b) = a * a - b * b := by
      rw [sub_eq_add_neg, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
          neg_mul, neg_mul, sub_eq_add_neg,
          OrderedField.mul_comm b a]
      rw [OrderedField.add_assoc (a * a) (a * b) (-(a * b) + -(b * b)),
          ← OrderedField.add_assoc (a * b) (-(a * b)) (-(b * b)),
          add_right_neg, OrderedField.zero_add]
    have hbb_le_aa : b * b ≤ a * a := by
      rw [hident] at hprod_nonneg
      exact le_of_sub_nonneg hprod_nonneg
    have heq_sq : a * a = b * b := OrderedField.le_antisymm hsq hbb_le_aa
    have hprod_zero : (a - b) * (a + b) = 0 := by
      rw [hident, heq_sq, sub_self]
    have hsum_ne : a + b ≠ 0 := by
      intro hz
      rw [hz] at hsum_pos
      exact (not_le_of_lt hsum_pos) (OrderedField.le_refl 0)
    have hdiff_zero : a - b = 0 := by
      have h1 := congrArg (fun x => x * OrderedField.inv (a + b)) hprod_zero
      rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel (a + b) hsum_ne,
          mul_one, zero_mul] at h1
      exact h1
    have hab_eq : a = b := by
      have h1 := congrArg (fun x => x + b) hdiff_zero
      rw [sub_add_cancel, OrderedField.zero_add] at h1
      exact h1
    rw [hab_eq] at hab
    exact absurd (OrderedField.le_refl b) hab

end FieldLemmas

/-! ### Constructive Exact Rationals `RatQ` with Decidable Order -/

/-- Exact rational pair `(num, den)` with `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : den > 0
  deriving Repr

namespace RatQ

def mkQ (n : Int) (d : Nat) (hd : d > 0 := by decide) : RatQ :=
  ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : RatQ := ⟨Int.ofNat n, 1, by decide⟩

def beq (a b : RatQ) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

def ble (a b : RatQ) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def blt (a b : RatQ) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def qEq (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def qLe (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def qLt (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

instance : DecidableRel qEq := fun _ _ => inferInstanceAs (Decidable (_ = _))
instance : DecidableRel qLe := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
instance : DecidableRel qLt := fun _ _ => inferInstanceAs (Decidable (_ < _))

def qAdd (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def qSub (a b : RatQ) : RatQ := qAdd a (qNeg b)

def qMul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

theorem qLe_refl (a : RatQ) : qLe a a := Int.le_refl _

theorem qLe_trans {a b c : RatQ} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at hab hbc ⊢
  have hbpos : (0 : Int) < Int.ofNat b.den := Int.ofNat_lt.mpr b.den_pos
  have hcpos : (0 : Int) < Int.ofNat c.den := Int.ofNat_lt.mpr c.den_pos
  have hapos : (0 : Int) < Int.ofNat a.den := Int.ofNat_lt.mpr a.den_pos
  have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den ≤
            b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hcpos)
  have h2 : b.num * Int.ofNat c.den * Int.ofNat a.den ≤
            c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hapos)
  have h12 : a.num * Int.ofNat c.den * Int.ofNat b.den ≤
             c.num * Int.ofNat a.den * Int.ofNat b.den := by
    have eq1 : a.num * Int.ofNat c.den * Int.ofNat b.den =
               a.num * Int.ofNat b.den * Int.ofNat c.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
    have eq2 : b.num * Int.ofNat a.den * Int.ofNat c.den =
               b.num * Int.ofNat c.den * Int.ofNat a.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
    have eq3 : c.num * Int.ofNat b.den * Int.ofNat a.den =
               c.num * Int.ofNat a.den * Int.ofNat b.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
    rw [eq1]
    exact Int.le_trans h1 (eq2 ▸ Int.le_trans h2 (eq3 ▸ Int.le_refl _))
  exact Int.le_of_mul_le_mul_right h12 hbpos

theorem qLe_total (a b : RatQ) : qLe a b ∨ qLe b a := Int.le_total _ _

/-- Embed an exact rational into any `OrderedField R` (assuming positive integers are nonzero). -/
def toField {R : Type} [OrderedField R] (q : RatQ) : R :=
  ofIntF q.num / ofNatF q.den

end RatQ

end PolyaConfocalFull2D
