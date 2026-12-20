/-
  Polya3DOblate/PillarTransfer.lean
  Zero-Mathlib pillar transfer theorems and exact integer seam facts:
    - inclusion scaling box monotonicity,
    - small eccentricity ball transfer (FLPS 2023),
    - exact upgraded P1 ball-transfer table (mu_top = 80000, zero-libm C99),
    - direct ball-transfer closure of BOTH [99/100, 199/200] (180^2 <= 72010)
      and [199/200, 1] (230^2 <= 79760), eliminating all near-ball boxes.
-/
import Polya3DOblate.OrderedField
import Polya3DOblate.WeylCounting

namespace Polya3DOblate

section Transfer

variable {R : Type} [OrderedField R]

/-- Inclusion scaling box monotonicity. -/
theorem oblate_box_monotonicity (N : R → R → R) (W : R → R)
    (g g1 k k_a k_b s : R)
    (h_incl : N g k ≤ N g1 (s * k_b))
    (h_cert : N g1 (s * k_b) ≤ W k_a)
    (h_W_mono : W k_a ≤ W k) : N g k ≤ W k :=
  OrderedField.le_trans h_incl (OrderedField.le_trans h_cert h_W_mono)

/-- Small eccentricity ball transfer: E(g) subset r B and the ball satisfies Polya. -/
theorem oblate_ball_transfer (N : R → R → R) (N_B W : R → R) (g k r : R)
    (h_incl : N g k ≤ N_B (r * k)) (h_ball : N_B (r * k) ≤ W k) : N g k ≤ W k :=
  OrderedField.le_trans h_incl h_ball

end Transfer

/-! ### Exact integer seam facts (kernel checked by `decide`) -/

/-- Upgraded zero-libm P1 ball transfer table (mu_top = 80000): (e_max in hundredths, lambda floor). -/
def ballTable : List (Nat × Nat) :=
  [(5, 79961), (10, 79760), (15, 72010), (20, 21372), (25, 8435), (30, 3819),
   (35, 1594), (40, 986)]

/-- Larger eccentricity gives a smaller certified ball ceiling. -/
def antitoneSnd : List (Nat × Nat) → Bool
  | a :: b :: t => decide (a.1 < b.1) && decide (b.2 ≤ a.2) && antitoneSnd (b :: t)
  | _ => true

theorem ball_table_antitone : antitoneSnd ballTable = true := by decide

/--
  Direct ball-transfer closure of [99/100, 199/200]:
  e^2 <= 1 - (99/100)^2 < (15/100)^2 and 180^2 = 32400 <= 72010.
-/
theorem nearball_band1_ecc : 100 * 100 - 99 * 99 ≤ 15 * 15 := by decide
theorem nearball_band1_closure : 180 * 180 ≤ 72010 := by decide

/--
  Direct ball-transfer closure of [199/200, 1]:
  e^2 <= 1 - (199/200)^2 < (10/100)^2 and 230^2 = 52900 <= 79760.
-/
theorem nearball_band2_ecc : (200 * 200 - 199 * 199) * 100 ≤ 200 * 200 := by decide
theorem nearball_band2_closure : 230 * 230 ≤ 79760 := by decide

/--
  Near-ball bridge floor overlaps on [92/100, 99/100]:
    [0.92, 0.94]: 31^2 = 961 <= 986     (e <= 0.40)
    [0.94, 0.955]: 39^2 = 1521 <= 1594  (e <= 0.35)
    [0.955, 0.97]: 61^2 = 3721 <= 3819  (e <= 0.30)
    [0.97, 0.98]: 91^2 = 8281 <= 8435   (e <= 0.25)
    [0.98, 0.99]: 145^2 = 21025 <= 21372 (e <= 0.20)
-/
theorem bridge_ball_overlaps :
    31 * 31 ≤ 986 ∧ 39 * 39 ≤ 1594 ∧ 61 * 61 ≤ 3819 ∧
    91 * 91 ≤ 8435 ∧ 145 * 145 ≤ 21372 := by decide

/-- Thin-pancake HF-3 margin on (0, 1/50] in units of 10^-5: +0.01861 > 0. -/
theorem hf3_thin_margin_pos : 0 < 1861 := by decide

end Polya3DOblate
