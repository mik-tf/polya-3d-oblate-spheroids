/-
  Polya3DOblate/PillarTransfer.lean
  Zero-Mathlib pillar transfers for the oblate family:
    - inclusion scaling box monotonicity (P2/P3 and every A100 box),
    - small eccentricity ball transfer (P1, Filonov-Levitin-Polterovich-Sher),
    - exact integer facts used at the seams: the P1 ball table, the ball
      transfer closure of the strip 99/100 ≤ gamma ≤ 199/200, the uniform
      high frequency tail bound R_tail ≤ 1021 and the four HF-3 seam margins.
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

/-- Small eccentricity ball transfer: E(g) ⊂ r B and the ball satisfies Polya. -/
theorem oblate_ball_transfer (N : R → R → R) (N_B W : R → R) (g k r : R)
    (h_incl : N g k ≤ N_B (r * k)) (h_ball : N_B (r * k) ≤ W k) : N g k ≤ W k :=
  OrderedField.le_trans h_incl h_ball

end Transfer

/-! ### Exact integer seam facts (kernel checked by `decide`) -/

/-- P1 ball transfer table: (e_max in hundredths, lambda ceiling). -/
def ballTable : List (Nat × Nat) :=
  [(5, 39973), (10, 39872), (15, 39704), (20, 21372), (25, 8435), (30, 3819),
   (35, 1594), (40, 986)]

/-- Larger eccentricity gives a smaller certified ball ceiling. -/
def antitoneSnd : List (Nat × Nat) → Bool
  | a :: b :: t => decide (a.1 < b.1) && decide (b.2 ≤ a.2) && antitoneSnd (b :: t)
  | _ => true

theorem ball_table_antitone : antitoneSnd ballTable = true := by decide

/--
  The strip 99/100 ≤ gamma ≤ 199/200 has eccentricity at most 0.15 and tail
  radius R = 180, so its whole compact box k ≤ 180 lies under the P1 row
  (0.15, 39704): 180^2 = 32400 ≤ 39704.
-/
theorem s25_ball_closure : 180 * 180 ≤ 39704 := by decide

/-- Eccentricity bound for the strip: 1 - (99/100)^2 ≤ (15/100)^2. -/
theorem s25_ecc_bound : 100 * 100 - 99 * 99 ≤ 15 * 15 := by decide

/-- Tail radii of the 26 compact strips (Pass 17), in order S1..S26. -/
def tailRadii : List Nat :=
  [510, 543, 634, 793, 848, 893, 935, 968, 993, 1009, 1018, 1021, 1016, 1006,
   1009, 991, 996, 948, 631, 528, 600, 543, 488, 206, 180, 230]

theorem tail_radii_count : tailRadii.length = 26 := by decide

/-- Uniform tail bound: every strip tail radius is at most 1021. -/
theorem tail_radii_le_1021 : tailRadii.all (fun r => decide (r ≤ 1021)) = true := by decide

/-- The bound 1021 is attained (strip S12), so it is sharp for this table. -/
theorem tail_radii_max_attained : tailRadii.contains 1021 = true := by decide

/-- HF-3 seam margins in units of 10^-5: +0.01862, +0.00005, +0.00979, +0.02180. -/
def hf3MarginsE5 : List Nat := [1862, 5, 979, 2180]

theorem hf3_margins_pos : hf3MarginsE5.all (fun m => decide (0 < m)) = true := by decide

end Polya3DOblate
