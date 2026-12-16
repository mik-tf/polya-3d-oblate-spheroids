/-
  Polya3DOblate/OrderedField.lean
  Standalone zero-Mathlib ordered field abstraction + concrete exact rational model (ExactRat)
  providing a constructive consistency witness for all algebraic and assembly theorems.
-/

namespace Polya3DOblate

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

section OrderedFieldLemmas

variable {R : Type} [OrderedField R]

instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Div R := ⟨fun a b => a * OrderedField.inv b⟩

def ofNatF : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 1 => ofNatF n + 1

theorem add_zero (a : R) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← OrderedField.add_assoc, OrderedField.add_comm a b, OrderedField.add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm a b, OrderedField.mul_assoc]

theorem mul_one (a : R) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by
    rw [← OrderedField.left_distrib, add_zero]
  have h2 := congrArg (fun x => x + (-(a * 0))) h
  rw [OrderedField.add_assoc, add_right_neg, add_zero] at h2
  exact h2

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_right_neg, zero_mul]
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

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h2 ⊢
  refine ⟨OrderedField.le_trans h1 h2.1, fun hca => h2.2 (OrderedField.le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h1 ⊢
  refine ⟨OrderedField.le_trans h1.1 h2, fun hca => h1.2 (OrderedField.le_trans h2 hca)⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right h1 c) (OrderedField.add_le_add_left c d b h2)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨OrderedField.add_le_add_left a b c h.1, fun hle => h.2 ?_⟩
  have h2 := OrderedField.add_le_add_left (c + b) (c + a) (-c) hle
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, OrderedField.add_left_neg,
      OrderedField.zero_add, OrderedField.zero_add] at h2
  exact h2

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact add_lt_add_left h c

theorem add_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h1 : (0 : R) + 0 < a + 0 := add_lt_add_right ha 0
  rw [add_zero, add_zero] at h1
  have h2 : a + 0 < a + b := add_lt_add_left hb a
  rw [add_zero] at h2
  exact lt_trans h1 h2

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : (0 : R) < a) (hb : (0 : R) ≤ b) : (0 : R) < a + b := by
  have h2 : a + 0 ≤ a + b := OrderedField.add_le_add_left 0 b a hb
  rw [add_zero] at h2
  exact lt_of_lt_of_le ha h2

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  rw [OrderedField.add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem add_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : (0 : R) ≤ b - a := by
  have h2 := add_le_add_right h (-a)
  rw [add_right_neg] at h2
  exact h2

theorem sub_pos_of_lt {a b : R} (h : a < b) : (0 : R) < b - a := by
  have h2 := add_lt_add_right h (-a)
  rw [add_right_neg] at h2
  exact h2

theorem le_of_sub_nonneg {a b : R} (h : (0 : R) ≤ b - a) : a ≤ b := by
  have h2 := add_le_add_right h a
  rw [OrderedField.zero_add, sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : (0 : R) ≤ -a := by
  have h2 := add_le_add_right h (-a)
  rw [add_right_neg, OrderedField.zero_add] at h2
  exact h2

theorem neg_lt_zero_of_pos {a : R} (h : (0 : R) < a) : -a < 0 := by
  have h2 := add_lt_add_right h (-a)
  rw [OrderedField.zero_add, add_right_neg] at h2
  exact h2

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases OrderedField.le_total 0 a with ha | ha
  · exact OrderedField.mul_nonneg ha ha
  · have hna : (0 : R) ≤ -a := neg_nonneg_of_nonpos ha
    have h := OrderedField.mul_nonneg hna hna
    rw [neg_mul_neg] at h
    exact h

theorem zero_lt_one : (0 : R) < 1 := by
  have h : (0 : R) ≤ 1 := by
    have hsq := sq_nonneg (1 : R)
    rw [mul_one] at hsq
    exact hsq
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨h, fun h10 => OrderedField.zero_ne_one (OrderedField.le_antisymm h h10)⟩

theorem ne_zero_of_pos {a : R} (ha : (0 : R) < a) : a ≠ 0 := by
  intro heq
  rw [heq] at ha
  exact (not_le_of_lt ha) (OrderedField.le_refl 0)

theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  have hle : (0 : R) ≤ a * b := OrderedField.mul_nonneg (le_of_lt ha) (le_of_lt hb)
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨hle, fun hba => ?_⟩
  have heq : a * b = 0 := OrderedField.le_antisymm hba hle
  have hinv := congrArg (fun x => OrderedField.inv a * x) heq
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv a) a,
      OrderedField.mul_inv_cancel a (ne_zero_of_pos ha), OrderedField.one_mul, mul_zero] at hinv
  exact ne_zero_of_pos hb hinv

theorem inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < OrderedField.inv a := by
  rcases OrderedField.le_total (OrderedField.inv a) 0 with hle | hge
  · have hna : (0 : R) ≤ -(OrderedField.inv a) := neg_nonneg_of_nonpos hle
    have hm := OrderedField.mul_nonneg (le_of_lt ha) hna
    rw [mul_neg, OrderedField.mul_inv_cancel a (ne_zero_of_pos ha)] at hm
    have h1 := add_le_add_right hm 1
    rw [OrderedField.zero_add, OrderedField.add_left_neg] at h1
    exact absurd h1 (not_le_of_lt zero_lt_one)
  · rw [OrderedField.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h0 : OrderedField.inv a = 0 := OrderedField.le_antisymm hle hge
    have h1 := OrderedField.mul_inv_cancel a (ne_zero_of_pos ha)
    rw [h0, mul_zero] at h1
    exact OrderedField.zero_ne_one h1

theorem div_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b :=
  OrderedField.mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b :=
  mul_pos ha (inv_pos hb)

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  have hsub := sub_nonneg_of_le h
  have hm := OrderedField.mul_nonneg hc hsub
  rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg] at hm
  exact le_of_sub_nonneg hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem ofNatF_zero : ofNatF (R := R) 0 = 0 := rfl
theorem ofNatF_one : ofNatF (R := R) 1 = 1 := rfl

theorem ofNatF_succ (n : Nat) : ofNatF (R := R) (n + 1) = ofNatF n + 1 := by
  cases n with
  | zero => change (1 : R) = 0 + 1; rw [OrderedField.zero_add]
  | succ k => rfl

theorem ofNatF_add (m n : Nat) : ofNatF (R := R) (m + n) = ofNatF m + ofNatF n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatF_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, ofNatF_succ, ih, ofNatF_succ, OrderedField.add_assoc]

theorem ofNatF_mul (m n : Nat) : ofNatF (R := R) (m * n) = ofNatF m * ofNatF n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatF_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatF_add, ih, ofNatF_succ, OrderedField.left_distrib, mul_one]

theorem ofNatF_nonneg (n : Nat) : (0 : R) ≤ ofNatF n := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    rw [ofNatF_succ]
    exact add_nonneg ih (le_of_lt zero_lt_one)

theorem ofNatF_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNatF n := by
  cases n with
  | zero => cases hn
  | succ k =>
    rw [ofNatF_succ]
    exact add_pos_of_nonneg_of_pos (ofNatF_nonneg k) zero_lt_one

end OrderedFieldLemmas

/-! ### Concrete consistency model: exact rational pairs with positive denominator -/

structure ExactRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace ExactRat

def eqv (a b : ExactRat) : Prop := a.num * b.den = b.num * a.den

theorem eqv_refl (a : ExactRat) : eqv a a := rfl
theorem eqv_symm {a b : ExactRat} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : ExactRat} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at h1 h2 ⊢
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have h : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
      _ = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h

instance instSetoid : Setoid ExactRat where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def Q := Quotient instSetoid

def mkQ (n d : Int) (hd : 0 < d) : Q := Quotient.mk instSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : Q := mkQ n 1 (by decide)

def addRaw (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : ExactRat) : ExactRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : ExactRat) : ExactRat :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, Int.neg_pos_of_neg h2⟩
  else ⟨0, 1, by decide⟩

def leRaw (a b : ExactRat) : Prop := a.num * b.den ≤ b.num * a.den

theorem add_wd (a₁ b₁ a₂ b₂ : ExactRat) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold eqv at ha hb ⊢
  unfold addRaw
  dsimp
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
    _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
        rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
        rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]

theorem neg_wd (a b : ExactRat) (h : eqv a b) : eqv (negRaw a) (negRaw b) := by
  unfold eqv at h ⊢; unfold negRaw; dsimp
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mul_wd (a₁ b₁ a₂ b₂ : ExactRat) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold eqv at ha hb ⊢; unfold mulRaw; dsimp
  calc a₁.num * b₁.num * (a₂.den * b₂.den)
    _ = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by simp [Int.mul_comm, Int.mul_left_comm]

theorem inv_wd (a b : ExactRat) (h : eqv a b) : eqv (invRaw a) (invRaw b) := by
  unfold eqv at h ⊢; unfold invRaw
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hp : 0 < b.num * a.den := by rw [← h]; exact Int.mul_pos ha1 b.den_pos
      rcases Int.lt_trichotomy b.num 0 with hlt | heq | hgt
      · exfalso; have hneg := Int.mul_neg_of_neg_of_pos hlt a.den_pos; exact Int.lt_irrefl 0 (Int.lt_trans hp hneg)
      · rw [heq, Int.zero_mul] at hp; exact absurd hp (Int.lt_irrefl 0)
      · exact hgt
    simp [ha1, hb1]; rw [Int.mul_comm a.den, Int.mul_comm b.den, h]
  · by_cases ha2 : a.num < 0
    · have hb2 : b.num < 0 := by
        have hn : b.num * a.den < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha2 b.den_pos
        rcases Int.lt_trichotomy b.num 0 with hlt | heq | hgt
        · exact hlt
        · rw [heq, Int.zero_mul] at hn; exact absurd hn (Int.lt_irrefl 0)
        · exfalso; have hp := Int.mul_pos hgt a.den_pos; exact Int.lt_irrefl 0 (Int.lt_trans hp hn)
      have hb1 : ¬ (0 < b.num) := by omega
      simp [ha1, ha2, hb1, hb2]
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den, Int.mul_comm b.den, h]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with hbn | had
        · exact hbn
        · exfalso; have hp := a.den_pos; omega
      simp [ha0, hb0]

theorem le_wd (a₁ b₁ a₂ b₂ : ExactRat) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    leRaw a₁ b₁ = leRaw a₂ b₂ := by
  apply propext
  unfold eqv at ha hb
  unfold leRaw
  constructor
  · intro h
    have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₂.den_pos b₂.den_pos))
    have lhs : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
      calc a₁.num * b₁.den * (a₂.den * b₂.den)
        _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have rhs : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
      calc b₁.num * a₁.den * (a₂.den * b₂.den)
        _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    rw [lhs, rhs] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos a₁.den_pos b₁.den_pos)
  · intro h
    have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₁.den_pos b₁.den_pos))
    have lhs : a₂.num * b₂.den * (a₁.den * b₁.den) = a₁.num * b₁.den * (a₂.den * b₂.den) := by
      calc a₂.num * b₂.den * (a₁.den * b₁.den)
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
        _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by rw [← ha]
        _ = a₁.num * b₁.den * (a₂.den * b₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have rhs : b₂.num * a₂.den * (a₁.den * b₁.den) = b₁.num * a₁.den * (a₂.den * b₂.den) := by
      calc b₂.num * a₂.den * (a₁.den * b₁.den)
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
        _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by rw [← hb]
        _ = b₁.num * a₁.den * (a₂.den * b₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    rw [lhs, rhs] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos a₂.den_pos b₂.den_pos)

def qAdd : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk instSetoid (addRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (add_wd _ _ _ _ ha hb))
def qNeg : Q → Q := Quotient.lift (fun a => Quotient.mk instSetoid (negRaw a)) (fun _ _ h => Quotient.sound (neg_wd _ _ h))
def qMul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk instSetoid (mulRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (mul_wd _ _ _ _ ha hb))
def qInv : Q → Q := Quotient.lift (fun a => Quotient.mk instSetoid (invRaw a)) (fun _ _ h => Quotient.sound (inv_wd _ _ h))
def qLe : Q → Q → Prop := Quotient.lift₂ leRaw le_wd
def qLt (x y : Q) : Prop := qLe x y ∧ ¬ qLe y x

instance instOrderedFieldQ : OrderedField Q where
  zero := ofInt 0
  one := ofInt 1
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (addRaw (addRaw a b) c) (addRaw a (addRaw b c))
    unfold eqv addRaw; dsimp
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
              a.num * (b.den * c.den) * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
              b.num * c.den * a.den * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have e3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
              c.num * b.den * a.den * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3, Int.add_assoc, ← Int.add_mul]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change eqv (addRaw a b) (addRaw b a)
    unfold eqv addRaw; dsimp
    rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (addRaw ⟨0, 1, _⟩ a) a
    unfold eqv addRaw; dsimp
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (addRaw (negRaw a) a) ⟨0, 1, _⟩
    unfold eqv addRaw negRaw; dsimp
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (mulRaw (mulRaw a b) c) (mulRaw a (mulRaw b c))
    unfold eqv mulRaw; dsimp
    rw [Int.mul_assoc a.num, Int.mul_assoc a.den]
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change eqv (mulRaw a b) (mulRaw b a)
    unfold eqv mulRaw; dsimp
    rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (mulRaw ⟨1, 1, _⟩ a) a
    unfold eqv mulRaw; dsimp
    rw [Int.one_mul, Int.one_mul]
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (mulRaw a (addRaw b c)) (addRaw (mulRaw a b) (mulRaw a c))
    unfold eqv addRaw mulRaw; dsimp
    rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
  mul_inv_cancel := fun x hx => Quotient.inductionOn x (fun a ha => by
    apply Quotient.sound
    change eqv (mulRaw a (invRaw a)) ⟨1, 1, _⟩
    unfold eqv mulRaw invRaw; dsimp
    have hne : a.num ≠ 0 := by
      intro h0; apply ha; apply Quotient.sound; change eqv a ⟨0, 1, _⟩; unfold eqv; dsimp; rw [h0]; simp
    by_cases h1 : 0 < a.num
    · simp [h1, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp [h1, h2, Int.mul_neg, Int.mul_comm]) hx
  zero_ne_one := by
    intro h
    have he : eqv ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    unfold eqv at he; dsimp at he; omega
  le_refl := fun x => Quotient.inductionOn x fun a => Int.le_refl _
  le_trans := fun {x y z} hxy hyz => Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change leRaw a b at h1; change leRaw b c at h2; change leRaw a c
    unfold leRaw at h1 h2 ⊢
    have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
    have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
    have mid : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
    have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
      rw [Int.mul_right_comm a.num c.den b.den, Int.mul_right_comm c.num a.den b.den]
      exact Int.le_trans h1' (mid ▸ h2')
    exact Int.le_of_mul_le_mul_right h3 b.den_pos) hxy hyz
  le_antisymm := fun {x y} hxy hyx => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Quotient.sound; change eqv a b; unfold eqv
    change leRaw a b at h1; change leRaw b a at h2; unfold leRaw at h1 h2
    exact Int.le_antisymm h1 h2) hxy hyx
  le_total := fun x y => Quotient.inductionOn₂ x y fun a b => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun x y z h => Quotient.inductionOn₃ x y z (fun a b c h1 => by
    change leRaw a b at h1; change leRaw (addRaw c a) (addRaw c b)
    unfold leRaw at h1 ⊢; unfold addRaw; dsimp
    have h1' : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
    have e1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
              c.num * a.den * c.den * b.den + a.num * b.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
              c.num * a.den * c.den * b.den + b.num * a.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact Int.add_le_add_left h1' _) h
  mul_nonneg := fun {x y} hx hy => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    change leRaw ⟨0, 1, _⟩ a at h1; change leRaw ⟨0, 1, _⟩ b at h2; change leRaw ⟨0, 1, _⟩ (mulRaw a b)
    unfold leRaw at h1 h2 ⊢; unfold mulRaw; dsimp at h1 h2 ⊢
    rw [Int.zero_mul, Int.mul_one] at h1 h2 ⊢
    exact Int.mul_nonneg h1 h2) hx hy

end ExactRat

end Polya3DOblate
