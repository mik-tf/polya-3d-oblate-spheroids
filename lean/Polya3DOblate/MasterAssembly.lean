/-
  Polya3DOblate/MasterAssembly.lean
  Master assembly for Polya's conjecture on all oblate spheroids
  E(gamma) = (gamma^{-1/3}, gamma^{-1/3}, gamma^{2/3}), 0 < gamma ≤ 1.
  Abstract over any ordered field R: the counting function N gamma k
  (k = sqrt(lambda)), the Polya constant C = 2/(9 pi) ≥ 0, and the seam
  breakpoints bp 0 = 1/50 < ... < bp 29 = 1 (SeamCover.lean, index shifted by one).
  Each region supplies its certificate as a hypothesis:
    cert_thin       gamma ≤ 1/50, every k            (pancake, osc, tv, HF-3)
    cert_low        k ≤ kLo i on strip i            (Faber-Krahn, ball, cylinder floor)
    cert_tail       kHi i ≤ k on strip i            (HF-1/HF-2 tail, R_tail ≤ 1021)
    cert_a100       i ≤ 28, i ≠ 27: P1, P2, P3, S1..S24, S26
                    (the 28 A100 certificates; their table is kernel checked
                    in StripTable.lean, Strips15to26.lean and SeamCover.lean)
    cert_s25        i = 27: S25, every k            (ball transfer)
  The theorem shows these hypotheses close every (gamma, k) with no gap.
-/
import Polya3DOblate.WeylCounting
import Polya3DOblate.PillarTransfer
import Polya3DOblate.SeamCover

namespace Polya3DOblate

structure Polya3DOblateCertificates (R : Type) [OrderedField R] where
  N : R → R → R
  C : R
  hC : (0 : R) ≤ C
  bp : Nat → R
  h_top : (1 : R) ≤ bp 29
  kLo : Nat → R
  kHi : Nat → R
  cert_thin : ∀ g k, (0 : R) < g → g ≤ bp 0 → (0 : R) ≤ k → N g k ≤ C * cube k
  cert_low : ∀ i g k, i ≤ 28 → bp i ≤ g → g ≤ bp (i + 1) → (0 : R) ≤ k →
    k ≤ kLo i → N g k ≤ C * cube k
  cert_tail : ∀ i g k, i ≤ 28 → bp i ≤ g → g ≤ bp (i + 1) → kHi i ≤ k → N g k ≤ C * cube k
  cert_a100 : ∀ i g k, i ≤ 28 → i ≠ 27 → bp i ≤ g → g ≤ bp (i + 1) →
    kLo i ≤ k → k ≤ kHi i → N g k ≤ C * cube k
  cert_s25 : ∀ g k, bp 27 ≤ g → g ≤ bp 28 → (0 : R) ≤ k → N g k ≤ C * cube k

section Assembly
variable {R : Type} [OrderedField R]

theorem polya_3d_oblate_master_assembly (Cs : Polya3DOblateCertificates R)
    (g k : R) (hg0 : (0 : R) < g) (hg1 : g ≤ 1) (hk : (0 : R) ≤ k) :
    Cs.N g k ≤ Cs.C * cube k := by
  rcases OrderedField.le_total g (Cs.bp 0) with hthin | hbulk
  · exact Cs.cert_thin g k hg0 hthin hk
  · have htop : g ≤ Cs.bp (28 + 1) := OrderedField.le_trans hg1 Cs.h_top
    rcases chain_cover Cs.bp g 28 hbulk htop with ⟨i, hi, hlo, hhi⟩
    by_cases h27 : i = 27
    · subst h27; exact Cs.cert_s25 g k hlo hhi hk
    · rcases OrderedField.le_total k (Cs.kLo i) with hlow | hmid
      · exact Cs.cert_low i g k hi hlo hhi hk hlow
      · rcases OrderedField.le_total (Cs.kHi i) k with htail | hin
        · exact Cs.cert_tail i g k hi hlo hhi htail
        · exact Cs.cert_a100 i g k hi h27 hlo hhi hmid hin

end Assembly

/-! Concrete ExactRat type-level consistency witness
  (shows only that the hypotheses are jointly satisfiable at the type level; nothing more) -/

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
  cert_tail := fun _ _ _ _ _ _ _ => OrderedField.le_refl _
  cert_a100 := fun _ _ _ _ _ _ _ _ _ => OrderedField.le_refl _
  cert_s25 := fun _ _ _ _ _ => OrderedField.le_refl _

theorem concrete_rat_consistency_witness (g k : ExactRat.Q)
    (hg0 : (0 : ExactRat.Q) < g) (hg1 : g ≤ 1) (hk : (0 : ExactRat.Q) ≤ k) :
    concreteRatWitness.N g k ≤ concreteRatWitness.C * cube k :=
  polya_3d_oblate_master_assembly concreteRatWitness g k hg0 hg1 hk

end Polya3DOblate
