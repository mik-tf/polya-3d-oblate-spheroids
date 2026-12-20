/-
  Polya3DOblate/TailBands.lean
  Exact rational tables for the 22 zero-libm lifted-Prufer interior tail bands
  covering [1/50, 99/100] (R_tail <= 740, byte-identical -O0 == -O2) and the
  2 near-ball asymptotic tail bands covering [99/100, 1] (R_tail = 180, 230).
-/
import Polya3DOblate.OrderedField

namespace Polya3DOblate

/-- One certified tail band [gLo/10000, gHi/10000] valid for all k >= rTail,
    with certified min margin >= marginE6 * 10^-6. -/
structure TailBand where
  gLo      : Nat   -- scaled by 10000
  gHi      : Nat   -- scaled by 10000
  rTail    : Nat   -- integer R_tail
  marginE6 : Nat   -- floor(min_margin * 10^6)
  deriving Repr, DecidableEq

/-- The 22 contiguous zero-libm lifted-Prufer tail bands covering [0.0200, 0.9900]. -/
def liftedTailBands : List TailBand := [
  { gLo :=  200, gHi :=  450, rTail := 165, marginE6 := 124679 },
  { gLo :=  450, gHi :=  650, rTail := 205, marginE6 :=  98111 },
  { gLo :=  650, gHi :=  800, rTail := 240, marginE6 :=  78723 },
  { gLo :=  800, gHi := 1000, rTail := 280, marginE6 :=  54703 },
  { gLo := 1000, gHi := 1250, rTail := 360, marginE6 :=  35533 },
  { gLo := 1250, gHi := 1500, rTail := 430, marginE6 :=  40988 },
  { gLo := 1500, gHi := 2000, rTail := 540, marginE6 :=  26540 },
  { gLo := 2000, gHi := 2500, rTail := 615, marginE6 :=  23545 },
  { gLo := 2500, gHi := 3000, rTail := 670, marginE6 :=  23109 },
  { gLo := 3000, gHi := 3500, rTail := 705, marginE6 :=  22894 },
  { gLo := 3500, gHi := 4000, rTail := 725, marginE6 :=  25481 },
  { gLo := 4000, gHi := 4500, rTail := 740, marginE6 :=  21875 },
  { gLo := 4500, gHi := 5000, rTail := 740, marginE6 :=  15630 },
  { gLo := 5000, gHi := 5500, rTail := 735, marginE6 :=  15088 },
  { gLo := 5500, gHi := 6000, rTail := 720, marginE6 :=  13689 },
  { gLo := 6000, gHi := 6500, rTail := 695, marginE6 :=  12153 },
  { gLo := 6500, gHi := 7200, rTail := 665, marginE6 :=   9176 },
  { gLo := 7200, gHi := 8000, rTail := 610, marginE6 :=  17497 },
  { gLo := 8000, gHi := 9000, rTail := 540, marginE6 :=   6882 },
  { gLo := 9000, gHi := 9500, rTail := 500, marginE6 :=  12632 },
  { gLo := 9500, gHi := 9800, rTail := 480, marginE6 :=   2283 },
  { gLo := 9800, gHi := 9900, rTail := 450, marginE6 :=  20429 }
]

/-- The 2 contiguous near-ball asymptotic tail bands covering [0.9900, 1.0000]. -/
def nearBallTailBands : List TailBand := [
  { gLo := 9900, gHi :=  9950, rTail := 180, marginE6 := 1000 },
  { gLo := 9950, gHi := 10000, rTail := 230, marginE6 := 1000 }
]

def allTailBands : List TailBand := liftedTailBands ++ nearBallTailBands

def bandsContiguous : List TailBand → Bool
  | a :: b :: rest => decide (a.gLo < a.gHi) && decide (a.gHi = b.gLo) && bandsContiguous (b :: rest)
  | [a] => decide (a.gLo < a.gHi)
  | [] => true

theorem lifted_tail_count : liftedTailBands.length = 22 := by decide
theorem nearball_tail_count : nearBallTailBands.length = 2 := by decide
theorem all_tail_count : allTailBands.length = 24 := by decide

theorem all_tail_contiguous : bandsContiguous allTailBands = true := by decide

theorem all_tail_span :
    (allTailBands.head?.map (·.gLo) = some 200) ∧
    (allTailBands.getLast?.map (·.gHi) = some 10000) := by decide

theorem lifted_tail_peak_le_740 :
    liftedTailBands.all (fun b => decide (b.rTail ≤ 740)) = true := by decide

theorem lifted_tail_peak_attained :
    liftedTailBands.any (fun b => decide (b.rTail = 740)) = true := by decide

theorem all_tail_margins_pos :
    allTailBands.all (fun b => decide (0 < b.marginE6)) = true := by decide

end Polya3DOblate
