/-
  Polya3DOblate/Strips15to26.lean

  The eleven strips S15..S24 and S26 were the last A100 runs. (S25 is closed
  by the ball transfer pillar, see `s25_ball_closure` in PillarTransfer.lean.)

  `seamPins15to26` holds the data that was fixed by the seam analysis BEFORE
  those runs: the gamma interval, the seam floor sqrt(lam_floor) in units of
  10^-9 and the Pass 17 tail radius R. No margin and no hash is in it.

  `strips_15_26_drop_in_ok` checks, by kernel evaluation, that the last eleven
  rows of `certifiedRegions` (StripTable.lean) agree with these pins: same
  name and gamma interval, certified k window from at or below the seam floor
  up to at least R, the same seam floor, and `RegionCert.ok`.
-/
import Polya3DOblate.StripTable

namespace Polya3DOblate

structure SeamPin where
  name : String
  gLoNum : Nat
  gLoDen : Nat
  gHiNum : Nat
  gHiDen : Nat
  seamKloE9 : Nat
  rTail : Nat

def seamPins15to26 : List SeamPin := [
  { name := "S15", gLoNum := 7,     gLoDen := 10,    gHiNum := 3,     gHiDen := 4,     seamKloE9 := 4222606676,   rTail := 1009 },
  { name := "S16", gLoNum := 3,     gLoDen := 4,     gHiNum := 4,     gHiDen := 5,     seamKloE9 := 4044779156,   rTail := 991 },
  { name := "S17", gLoNum := 4,     gLoDen := 5,     gHiNum := 17,    gHiDen := 20,    seamKloE9 := 3884563172,   rTail := 996 },
  { name := "S18", gLoNum := 17,    gLoDen := 20,    gHiNum := 9,     gHiDen := 10,    seamKloE9 := 3739324307,   rTail := 948 },
  { name := "S19", gLoNum := 9,     gLoDen := 10,    gHiNum := 22913, gHiDen := 25000, seamKloE9 := 3694254758,   rTail := 631 },
  { name := "S20", gLoNum := 22913, gLoDen := 25000, gHiNum := 23,    gHiDen := 25,    seamKloE9 := 31407546863,  rTail := 528 },
  { name := "S21", gLoNum := 23,    gLoDen := 25,    gHiNum := 47,    gHiDen := 50,    seamKloE9 := 31407546863,  rTail := 600 },
  { name := "S22", gLoNum := 47,    gLoDen := 50,    gHiNum := 24,    gHiDen := 25,    seamKloE9 := 39925668435,  rTail := 543 },
  { name := "S23", gLoNum := 24,    gLoDen := 25,    gHiNum := 49,    gHiDen := 50,    seamKloE9 := 61804312147,  rTail := 488 },
  { name := "S24", gLoNum := 49,    gLoDen := 50,    gHiNum := 99,    gHiDen := 100,   seamKloE9 := 146192605832, rTail := 206 },
  { name := "S26", gLoNum := 199,   gLoDen := 200,   gHiNum := 1,     gHiDen := 1,     seamKloE9 := 199682162448, rTail := 230 }
]

theorem seam_pins_count : seamPins15to26.length = 11 := by decide

/-- The seam floor lies below the tail radius on every pinned strip, so each
    window [seam floor, R] is non-empty and finite. -/
theorem seam_pin_windows_nonempty :
    seamPins15to26.all (fun p => decide (p.seamKloE9 ≤ p.rTail * 1000000000)) = true := by
  decide

def dropsInto (c : RegionCert) (p : SeamPin) : Bool :=
  c.name == p.name &&
  decide (c.gLoNum = p.gLoNum) && decide (c.gLoDen = p.gLoDen) &&
  decide (c.gHiNum = p.gHiNum) && decide (c.gHiDen = p.gHiDen) &&
  decide (c.kloE9 ≤ p.seamKloE9) && decide (p.rTail * 1000000000 ≤ c.khiE9) &&
  decide (c.seamKloE9 = p.seamKloE9) && c.ok

/-- The last eleven certified rows: S15..S24 and S26. -/
def lastElevenCerts : List RegionCert := certifiedRegions.drop 17

def dropInOk : Bool :=
  decide (lastElevenCerts.length = 11) &&
  (lastElevenCerts.zip seamPins15to26).all (fun cp => dropsInto cp.1 cp.2)

/-- The eleven final certificates meet the contract fixed before their runs. -/
theorem strips_15_26_drop_in_ok : dropInOk = true := by decide +kernel

end Polya3DOblate
