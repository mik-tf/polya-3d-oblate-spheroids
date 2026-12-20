/-
  Polya3DOblate/WeylCounting.lean
  Zero-Mathlib algebra of the 3D Weyl/Polya counting bound N <= C k^3:
  cube monotonicity, dominating-spheroid step, adaptive backward k-march
  induction, inclusion scaling cell lemma, Faber-Krahn floor, and chain cover.
-/
import Polya3DOblate.OrderedField

namespace Polya3DOblate

section Weyl

variable {R : Type} [OrderedField R]

/-- The Weyl cube k^3, with k = sqrt(lambda). -/
def cube (k : R) : R := k * k * k

theorem cube_nonneg {k : R} (hk : (0 : R) ≤ k) : (0 : R) ≤ cube k :=
  OrderedField.mul_nonneg (OrderedField.mul_nonneg hk hk) hk

/-- Monotonicity of k -> k^3 on k >= 0. -/
theorem cube_mono {a b : R} (ha : (0 : R) ≤ a) (h : a ≤ b) : cube a ≤ cube b := by
  have hb : (0 : R) ≤ b := OrderedField.le_trans ha h
  have h1 : a * a ≤ a * b := mul_le_mul_of_nonneg_left h ha
  have h2 : a * b ≤ b * b := mul_le_mul_of_nonneg_right h hb
  have h3 : a * a ≤ b * b := OrderedField.le_trans h1 h2
  have haa : (0 : R) ≤ a * a := OrderedField.mul_nonneg ha ha
  have h4 : a * a * a ≤ a * a * b := mul_le_mul_of_nonneg_left h haa
  have h5 : a * a * b ≤ b * b * b := mul_le_mul_of_nonneg_right h3 hb
  exact OrderedField.le_trans h4 h5

/-- The Polya bound C k^3 is monotone in k for C >= 0. -/
theorem weyl_mono {C a b : R} (hC : (0 : R) ≤ C) (ha : (0 : R) ≤ a) (h : a ≤ b) :
    C * cube a ≤ C * cube b :=
  mul_le_mul_of_nonneg_left (cube_mono ha h) hC

/--
  Rectangle closing lemma: if the counting function is bounded by a certified
  upper count Nub on the rectangle and Nub <= C K0^3 at its lower k edge,
  then N <= C k^3 for every k >= K0 in the rectangle.
-/
theorem rect_closes {N Nub C K0 k : R} (hN : N ≤ Nub) (hub : Nub ≤ C * cube K0)
    (hC : (0 : R) ≤ C) (hK0 : (0 : R) ≤ K0) (hk : K0 ≤ k) : N ≤ C * cube k :=
  OrderedField.le_trans hN (OrderedField.le_trans hub (weyl_mono hC hK0 hk))

/--
  Dominating-spheroid backward step: if N(g, k) <= N*(k1) <= B <= C * k0^3
  for all k in [k0, k1], then N(g, k) <= C * k^3 throughout [k0, k1].
-/
theorem dominating_spheroid_step (N : R → R → R) {g k0 k1 k B C : R}
    (h_dom : N g k ≤ B) (h_weyl : B ≤ C * cube k0)
    (hC : (0 : R) ≤ C) (hk0 : (0 : R) ≤ k0) (hge : k0 ≤ k) (_hle : k ≤ k1) :
    N g k ≤ C * cube k :=
  rect_closes h_dom h_weyl hC hk0 hge

/--
  Adaptive backward k-march induction: if steps cover [ks(i+1), ks(i)] for all i <= n,
  then the union covers [ks(n+1), ks(0)].
-/
theorem backward_march_chain (P : R → Prop) (ks : Nat → R) :
    ∀ n : Nat,
      (∀ i, i ≤ n → ∀ k, ks (i + 1) ≤ k → k ≤ ks i → P k) →
      ∀ k, ks (n + 1) ≤ k → k ≤ ks 0 → P k := by
  intro n
  induction n with
  | zero =>
    intro hstep k hlo hhi
    exact hstep 0 (Nat.le_refl 0) k hlo hhi
  | succ m ih =>
    intro hstep k hlo hhi
    rcases OrderedField.le_total k (ks (m + 1)) with hle | hge
    · exact hstep (m + 1) (Nat.le_refl _) k hlo hle
    · exact ih (fun i hi => hstep i (Nat.le_succ_of_le hi)) k hge hhi

/--
  Inclusion scaling cell lemma (used by low-k strips).
-/
theorem cell_lemma (N : R → R → R) {g G s k K0 R1 Nub C : R}
    (h_incl : N g k ≤ N G (s * k)) (h_mono : N G (s * k) ≤ N G R1)
    (h_count : N G R1 ≤ Nub) (h_margin : Nub < C * cube K0)
    (hC : (0 : R) ≤ C) (hK0 : (0 : R) ≤ K0) (hk : K0 ≤ k) :
    N g k ≤ C * cube k :=
  rect_closes (OrderedField.le_trans h_incl (OrderedField.le_trans h_mono h_count))
    (le_of_lt h_margin) hC hK0 hk

/-- Faber-Krahn floor: below the first eigenvalue the count is zero. -/
theorem faber_krahn_zero {N C k : R} (hN : N = 0) (hC : (0 : R) ≤ C) (hk : (0 : R) ≤ k) :
    N ≤ C * cube k := by
  rw [hN]; exact OrderedField.mul_nonneg hC (cube_nonneg hk)

/--
  Finite chain cover: a point g with b 0 <= g <= b (n+1) lies in some
  consecutive interval [b i, b (i+1)] with i <= n.
-/
theorem chain_cover (b : Nat → R) (g : R) :
    ∀ n : Nat, b 0 ≤ g → g ≤ b (n + 1) → ∃ i, i ≤ n ∧ b i ≤ g ∧ g ≤ b (i + 1) := by
  intro n
  induction n with
  | zero => intro h0 h1; exact ⟨0, Nat.le_refl 0, h0, h1⟩
  | succ n ih =>
    intro h0 h1
    rcases OrderedField.le_total g (b (n + 1)) with hle | hge
    · rcases ih h0 hle with ⟨i, hi, hlo, hhi⟩
      exact ⟨i, Nat.le_succ_of_le hi, hlo, hhi⟩
    · exact ⟨n + 1, Nat.le_refl _, hge, h1⟩

end Weyl

end Polya3DOblate
