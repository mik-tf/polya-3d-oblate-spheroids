/-
  Polya3DOblate/MasterAssembly.lean
  Master assembly for Polya's conjecture on all three-dimensional oblate spheroids
  E(gamma) = (gamma^{-1/3}, gamma^{-1/3}, gamma^{2/3}), 0 < gamma <= 1.
  Abstract over any ordered field R: the counting function N g k (k = sqrt(lambda)),
  the Polya constant C = 2/(9 pi) >= 0, and the 25 seam breakpoints bp 0 = 1/50 < ... < bp 24 = 1.
  Each regime supplies its certified hypothesis:
    cert_thin       0 < g <= bp 0 = 1/50, every k >= 0   (pancake floor + slicing + HF-3 tail)
    cert_low        i < 22, 0 <= k <= kLo i              (pancake slicing / low-k / ball transfer)
    cert_bridge     i < 22, kLo i <= k <= kHi i          (875 Carlson lifted-Prufer bridge strips)
    cert_tail       i < 22, kHi i <= k                   (22 lifted-Prufer all-k tail bands, R_tail <= 740)
    cert_nearball   bp 22 = 99/100 <= g < 1, every k >= 0 (ball transfer + near-ball tail)
    h_ball          g = 1, every k >= 0                  (FLPS 2023 unit ball theorem)
-/
import Polya3DOblate.WeylCounting
import Polya3DOblate.LiftedPrufer
import Polya3DOblate.PillarTransfer
import Polya3DOblate.TailBands
import Polya3DOblate.StripCover

namespace Polya3DOblate

structure Polya3DOblateCertificates (R : Type) [OrderedField R] where
  N : R → R → R
  C : R
  hC : (0 : R) ≤ C
  bp : Nat → R
  h_top : (1 : R) ≤ bp 24
  kLo : Nat → R
  kHi : Nat → R
  cert_thin : ∀ g k, (0 : R) < g → g ≤ bp 0 → (0 : R) ≤ k → N g k ≤ C * cube k
  cert_low : ∀ i g k, i ≤ 21 → bp i ≤ g → g ≤ bp (i + 1) → (0 : R) ≤ k →
    k ≤ kLo i → N g k ≤ C * cube k
  cert_bridge : ∀ i g k, i ≤ 21 → bp i ≤ g → g ≤ bp (i + 1) →
    kLo i ≤ k → k ≤ kHi i → N g k ≤ C * cube k
  cert_tail : ∀ i g k, i ≤ 21 → bp i ≤ g → g ≤ bp (i + 1) →
    kHi i ≤ k → N g k ≤ C * cube k
  cert_nearball : ∀ g k, bp 22 ≤ g → g < 1 → (0 : R) ≤ k → N g k ≤ C * cube k
  h_ball : ∀ k, (0 : R) ≤ k → N 1 k ≤ C * cube k

section Assembly
variable {R : Type} [OrderedField R]

theorem polya_3d_oblate_master_assembly (Cs : Polya3DOblateCertificates R)
    (g k : R) (hg0 : (0 : R) < g) (hg1 : g ≤ 1) (hk : (0 : R) ≤ k) :
    Cs.N g k ≤ Cs.C * cube k := by
  rcases OrderedField.le_total g (Cs.bp 0) with hthin | hbulk
  · exact Cs.cert_thin g k hg0 hthin hk
  · rcases OrderedField.le_total (Cs.bp 22) g with hnb | hint
    · rcases OrderedField.le_total 1 g with hge1 | hle1
      · have heq : g = 1 := OrderedField.le_antisymm hg1 hge1
        rw [heq]; exact Cs.h_ball k hk
      · by_cases h1 : g = 1
        · rw [h1]; exact Cs.h_ball k hk
        · have hlt : g < 1 :=
            (OrderedField.lt_iff_le_not_le g 1).mpr ⟨hg1, fun hge => h1 (OrderedField.le_antisymm hg1 hge)⟩
          exact Cs.cert_nearball g k hnb hlt hk
    · rcases chain_cover Cs.bp g 21 hbulk hint with ⟨i, hi, hlo, hhi⟩
      rcases OrderedField.le_total k (Cs.kLo i) with hlow | hmid
      · exact Cs.cert_low i g k hi hlo hhi hk hlow
      · rcases OrderedField.le_total (Cs.kHi i) k with htail | hin
        · exact Cs.cert_tail i g k hi hlo hhi htail
        · exact Cs.cert_bridge i g k hi hlo hhi hmid hin

end Assembly

/-! Concrete ExactRat type-level consistency witness -/

def concreteRatWitness : Polya3DOblateCertificates ExactRat.Q where
  N := fun _ k => ExactRat.ofInt 0 * cube k
  C := ExactRat.ofInt 0
  hC := OrderedField.le_refl _
  bp := fun _ => ExactRat.ofInt 1
  h_top := OrderedField.le_refl _
  kLo := fun _ => ExactRat.ofInt 0
  kHi := fun _ => ExactRat.ofInt 0
  cert_thin := fun _ _ _ _ _ => OrderedField.le_refl _
  cert_low := fun _ _ _ _ _ _ _ _ => OrderedField.le_refl _
  cert_bridge := fun _ _ _ _ _ _ _ _ => OrderedField.le_refl _
  cert_tail := fun _ _ _ _ _ _ _ => OrderedField.le_refl _
  cert_nearball := fun _ _ _ _ _ => OrderedField.le_refl _
  h_ball := fun _ _ => OrderedField.le_refl _

theorem concrete_rat_consistency_witness (g k : ExactRat.Q)
    (hg0 : (0 : ExactRat.Q) < g) (hg1 : g ≤ 1) (hk : (0 : ExactRat.Q) ≤ k) :
    concreteRatWitness.N g k ≤ concreteRatWitness.C * cube k :=
  polya_3d_oblate_master_assembly concreteRatWitness g k hg0 hg1 hk

end Polya3DOblate
