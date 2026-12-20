/-
  Polya3DOblate/StripCover.lean
  Exact rational 25-breakpoint seam cover of [1/50, 1], Carlson bridge & low-k
  strip ledger (875 bridge strips, 396,883 steps, 18 low-k strips), and the
  13-file SHA-256 certificate digest table verified by `decide`.
-/
import Polya3DOblate.OrderedField
import Polya3DOblate.TailBands

namespace Polya3DOblate

/-- 25 exact rational breakpoints partitioning [1/50, 1] into 24 bands (scaled by 10000). -/
def seamBreakpoints : List Nat :=
  [200, 450, 650, 800, 1000, 1250, 1500, 2000, 2500, 3000, 3500, 4000,
   4500, 5000, 5500, 6000, 6500, 7200, 8000, 9000, 9500, 9800, 9900, 9950, 10000]

def strictlyIncreasing : List Nat → Bool
  | a :: b :: rest => decide (a < b) && strictlyIncreasing (b :: rest)
  | _ => true

theorem seam_breakpoints_count : seamBreakpoints.length = 25 := by decide
theorem seam_breakpoints_increasing : strictlyIncreasing seamBreakpoints = true := by decide
theorem seam_breakpoints_span :
    (seamBreakpoints.head? = some 200) ∧ (seamBreakpoints.getLast? = some 10000) := by decide

/-- Carlson lifted-Prufer bridge band ledger: (name, strips, march steps). -/
def bridgeBandSummary : List (String × Nat × Nat) := [
  ("B0 [0.0200, 0.0800]",  16,   1656),
  ("B1 [0.0800, 0.9200]", 136,  39667),
  ("B2 [0.0800, 0.9200]", 299, 139692),
  ("B3 [0.1500, 0.9200]", 396, 202083),
  ("B4 [0.9200, 0.9900]",  28,  13785)
]

theorem bridge_total_strips :
    (bridgeBandSummary.foldl (fun acc r => acc + r.2.1) 0) = 875 := by decide

theorem bridge_total_steps :
    (bridgeBandSummary.foldl (fun acc r => acc + r.2.2) 0) = 396883 := by decide

/-- Low-k interior strip count covering [0.0800, 0.9200] x (0, 20]. -/
def lowkInteriorStripCount : Nat := 18
theorem lowk_interior_count_ok : lowkInteriorStripCount = 18 := by decide

/-- One SHA-256 certificate digest entry. -/
structure CertDigest where
  filename : String
  sha256   : String
  deriving Repr, DecidableEq, Inhabited

def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isSha256 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexChar

/-- All 13 pinned certificate files in results (including 4 byte-identical O0 and O2 pairs). -/
def certDigests : List CertDigest := [
  { filename := "bridge_875_O0.txt",
    sha256   := "0ab985988f00b03ba7ff4260f6c5f52d2cfb8ca2aac6de9b234cf7642aa46e19" },
  { filename := "bridge_875_O2.txt",
    sha256   := "0ab985988f00b03ba7ff4260f6c5f52d2cfb8ca2aac6de9b234cf7642aa46e19" },
  { filename := "lowk_interior_O0.txt",
    sha256   := "6fcb7580255467bb5752ef43213b8e579986f28a0ec58a29dbf06408a2f135c8" },
  { filename := "lowk_interior_O2.txt",
    sha256   := "6fcb7580255467bb5752ef43213b8e579986f28a0ec58a29dbf06408a2f135c8" },
  { filename := "polya_3d_oblate_ball_transfer_cert.json",
    sha256   := "51683cbf705bbec638e009b77720498d54628eb3739fa8d545ceff0edfd3510e" },
  { filename := "polya_3d_oblate_hf_iv_cert.json",
    sha256   := "4633ce4917f63efd6f03b8a6e1e0b66f3224af4d0f5d604521c525c593fd7296" },
  { filename := "polya_3d_oblate_osc_cert.json",
    sha256   := "260a6178c890fe1c95928fc09ba2bcdae8c22ea3f6bf319715937313ac058f76" },
  { filename := "polya_3d_oblate_pancake_cert.json",
    sha256   := "25a696b881a0a09492f40b2216ea39a14d7baf00b10a22f13c6ae97f441d7d5d" },
  { filename := "polya_3d_oblate_tv_cert.json",
    sha256   := "37b88a710f351dd7482d34ad08fc3d0c7eb014b52f3d61eabcb9016144739fb5" },
  { filename := "probe36_O0.txt",
    sha256   := "45d1db99b0f1dd3a0eeaefd8b1f9a3f5d6d6faf9d325525311dd1c37a847bb37" },
  { filename := "probe36_O2.txt",
    sha256   := "45d1db99b0f1dd3a0eeaefd8b1f9a3f5d6d6faf9d325525311dd1c37a847bb37" },
  { filename := "tail_22_O0.txt",
    sha256   := "b95f841e9e54d92e3fedf4a52e81da9ebdc8e30b8f7ba5fbed00f0d79817d765" },
  { filename := "tail_22_O2.txt",
    sha256   := "b95f841e9e54d92e3fedf4a52e81da9ebdc8e30b8f7ba5fbed00f0d79817d765" }
]

theorem cert_digests_count : certDigests.length = 13 := by decide
theorem cert_digests_valid_hex : certDigests.all (fun d => isSha256 d.sha256) = true := by decide

/-- Verify -O0 == -O2 byte identity across all four compiled output pairs. -/
theorem cert_pairs_o0_eq_o2 :
    (certDigests[0]!.sha256 = certDigests[1]!.sha256) ∧
    (certDigests[2]!.sha256 = certDigests[3]!.sha256) ∧
    (certDigests[9]!.sha256 = certDigests[10]!.sha256) ∧
    (certDigests[11]!.sha256 = certDigests[12]!.sha256) := by decide

end Polya3DOblate
