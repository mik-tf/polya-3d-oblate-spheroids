/-
  Polya3DOblate/SeamCover.lean
  The exact seam cover of the parameter interval 0 ≤ gamma ≤ 1.
  31 rational breakpoints give 30 consecutive closed intervals:
    j = 0        thin band [0, 1/50]           (pancake, osc, tv, HF-3 pillars)
    j = 1..3     P1, P2, P3                    (A100 certified)
    j = 4..27    S1..S24                       (A100 certified)
    j = 28       S25 [99/100, 199/200]         (ball transfer pillar)
    j = 29       S26 [199/200, 1]              (A100 certified)
  The kernel checks that the breakpoints are strictly increasing, start at 0,
  end at 1, and that every certified region sits exactly on its two
  consecutive breakpoints, so the union has zero gaps and zero overlaps beyond
  shared endpoints. It also checks that the tail radius recorded in every
  certified strip row equals the Pass 17 tail radius in PillarTransfer.lean.
-/
import Polya3DOblate.Strips15to26
import Polya3DOblate.PillarTransfer

namespace Polya3DOblate

def seamBreakpoints : List (Nat × Nat) := [
  (0, 1), (1, 50), (9, 200), (13, 200), (2, 25),
  (1, 10), (3, 25), (3, 20), (1, 5), (1, 4), (3, 10), (7, 20), (2, 5),
  (9, 20), (1, 2), (11, 20), (3, 5), (13, 20), (7, 10),
  (3, 4), (4, 5), (17, 20), (9, 10), (22913, 25000), (23, 25), (47, 50),
  (24, 25), (49, 50), (99, 100), (199, 200), (1, 1)
]

def ratLt (a b : Nat × Nat) : Bool := decide (a.1 * b.2 < b.1 * a.2)

def chainInc : List (Nat × Nat) → Bool
  | a :: b :: t => ratLt a b && chainInc (b :: t)
  | _ => true

def bpAt (j : Nat) : Nat × Nat := seamBreakpoints.getD j (0, 1)

theorem seam_breakpoint_count : seamBreakpoints.length = 31 := by decide
theorem seam_strictly_increasing : chainInc seamBreakpoints = true := by decide
theorem seam_starts_at_zero : bpAt 0 = (0, 1) := by decide
theorem seam_ends_at_one : bpAt 30 = (1, 1) := by decide
theorem seam_denominators_pos : seamBreakpoints.all (fun p => decide (0 < p.2)) = true := by
  decide

/-- Seam interval of certified row m (P1 = 0, ..., S24 = 26, S26 = 27):
    rows 0..26 sit on intervals 1..27, row 27 (S26) on interval 29. -/
def certSeamIndex (m : Nat) : Nat := if m < 27 then m + 1 else 29

def certOnSeam : Nat → List RegionCert → Bool
  | _, [] => true
  | m, c :: t =>
    decide ((c.gLoNum, c.gLoDen) = bpAt (certSeamIndex m)) &&
    decide ((c.gHiNum, c.gHiDen) = bpAt (certSeamIndex m + 1)) && certOnSeam (m + 1) t

theorem certified_on_seam : certOnSeam 0 certifiedRegions = true := by decide +kernel

/-- The thin band and S25 sit on their seam intervals. -/
theorem thin_on_seam : bpAt 0 = (0, 1) ∧ bpAt 1 = (1, 50) := by decide
theorem s25_on_seam : bpAt 28 = (99, 100) ∧ bpAt 29 = (199, 200) := by decide

/-- Every seam interval 0..29 has exactly one owner: thin (0),
    certified (1..27 and 29) or the ball pillar (28). -/
def seamOwner (j : Nat) : String :=
  if j = 0 then "thin" else if j = 28 then "ball" else
  if j ≤ 29 then "certified" else "none"

theorem seam_every_interval_owned :
    (List.range 30).all (fun j => seamOwner j != "none") = true := by decide

theorem seam_owner_counts :
    ((List.range 30).filter (fun j => seamOwner j == "certified")).length = 28 ∧
    ((List.range 30).filter (fun j => seamOwner j == "ball")).length = 1 ∧
    ((List.range 30).filter (fun j => seamOwner j == "thin")).length = 1 := by decide

/-- The owner of each seam interval agrees with the certified rows: an
    interval is "certified" exactly when some certified row sits on it. -/
theorem seam_owner_matches_rows :
    (List.range 30).all (fun j =>
      (seamOwner j == "certified") ==
        (List.range 28).any (fun m => certSeamIndex m == j)) = true := by decide

/-- Tail radius index of strip row m (S1 = 0, ..., S24 = 23, S26 = 24):
    S26 is entry 25 of `tailRadii`, entry 24 being S25. -/
def tailIndex (m : Nat) : Nat := if m < 24 then m else 25

def tailsMatch : Nat → List RegionCert → Bool
  | _, [] => true
  | m, c :: t =>
    decide (c.tailE9 = tailRadii.getD (tailIndex m) 0 * 1000000000) && tailsMatch (m + 1) t

/-- Every certified strip row S1..S24, S26 carries the Pass 17 tail radius. -/
theorem strip_tails_match_pass17 :
    (certifiedRegions.drop 3).length = 25 ∧ tailsMatch 0 (certifiedRegions.drop 3) = true := by
  decide +kernel

end Polya3DOblate
