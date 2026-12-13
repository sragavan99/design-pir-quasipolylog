import DesignPIR.Lib.TwoServers.PrepSetup
import DesignPIR.Lib.TwoServers.CanonicalRegions
import DesignPIR.Lib.TwoServers.SharedCode
import DesignPIR.Lib.TwoServers.TerminalFactor
import DesignPIR.Lib.TreeServers.RegionTabulate

/-! # Memory and width bounds for the two-server preprocessing region -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Tables TreeServers Filter

/-- The packed input array follows one region's worth of decoder scratch. -/
def prepRegionArrayBase (W n jStar : ℕ) : ℕ := prepScratchBase W n jStar + prepRegionBits n jStar

/-- The factor tables occupy the second buffer. -/
def prepRegionFactorBase (W n jStar : ℕ) : ℕ := prepScratchBase W n jStar + 2 * prepRegionBits n jStar

/-- Partial summation writes its packed result here before copying it into the padded output. -/
def prepRegionTemporary (W n jStar : ℕ) : ℕ := prepScratchBase W n jStar + 3 * prepRegionBits n jStar

/-- The two work buffers for partial summation start here. -/
def prepRegionTabulateScratch (W n jStar : ℕ) : ℕ :=
  prepScratchBase W n jStar + 4 * prepRegionBits n jStar

/-- The first address beyond all the region buffers. -/
def prepRegionWorkspaceEnd (W n jStar : ℕ) : ℕ := prepScratchBase W n jStar + 6 * prepRegionBits n jStar

/-- The fixed width multiplier fits the table constant as well as every region buffer. -/
def prepRegionWidth (jStar : ℕ) : ℕ :=
  max (terminalTableSize jStar + 2) (max 3 (storageStride jStar + 1) + 9)

/-- The size and width facts shared by the preparation, tabulation, and output copy. -/
structure RegionWorkspace (W n jStar : ℕ) : Prop where
  width_ge : 2 ≤ W
  rootWidth_le : lagrangeWidth (firstTreeStage n) ≤ W
  terminalTable_le : terminalTableSize jStar ≤ W
  blocks_ge : 4 ≤ truncationBlocks (firstTreeStage n) jStar
  padded_fits : Fits W (payloadLength false n jStar)
  workspace_fits : Fits W (prepRegionWorkspaceEnd W n jStar)

theorem prepRegionBits_eq_pow (n jStar : ℕ) :
    prepRegionBits n jStar = 2 ^ (summaryLength jStar 2 * truncationBlocks (firstTreeStage n) jStar) := by
  rw [prepRegionBits, Nat.mul_comm]

theorem prepPayloadLength_eq_padded (n jStar : ℕ) :
    payloadLength false n jStar = TwoBuild.paddedLength (firstTreeStage n) jStar := by
  rw [TwoBuild.paddedLength, padded_length_eq]
  rfl

private theorem terminalWidth_succ_le_summary (jStar : ℕ) :
    lagrangeWidth jStar + 1 ≤ summaryLength jStar 2 := by
  have hcap : 1 ≤ lagrangeQueryCap jStar := by unfold lagrangeQueryCap; omega
  have hp : lagrangeWidth jStar + 1 ≤ (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < lagrangeWidth jStar + 1) hcap
  have hd : 0 < stageFieldDegree jStar := by unfold stageFieldDegree; omega
  exact hp.trans ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

/-- All terminal letters fit in a summary-word region's alphabet. -/
theorem prepRegion_alphabet_le_summary (jStar : ℕ) :
    2 ^ lagrangeWidth jStar ≤ 2 ^ summaryLength jStar 2 :=
  Nat.pow_le_pow_right two_pos ((Nat.le_succ _).trans (terminalWidth_succ_le_summary jStar))

private theorem le_two_pow_sub_two {d : ℕ} (hd : 4 ≤ d) : d ≤ 2 ^ (d - 2) := by
  obtain ⟨k, hk⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
  rw [hk, show k + 4 - 2 = k + 2 by omega, pow_add]
  have ht := Nat.lt_two_pow_self (n := k)
  norm_num
  omega

/-- Both the entire input array in bits and the complete collection of packed factors
fit in their own B-word buffers. -/
theorem prepRegion_arrayBits_le (n jStar : ℕ) :
    (2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar ≤ prepRegionBits n jStar := by
  rw [prepRegionBits_eq_pow, pow_mul]
  exact Nat.pow_le_pow_left (prepRegion_alphabet_le_summary jStar) _

theorem prepRegion_factorBits_le {n jStar : ℕ}
    (hd : 4 ≤ truncationBlocks (firstTreeStage n) jStar) :
    truncationBlocks (firstTreeStage n) jStar * (2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar) ≤
      prepRegionBits n jStar := by
  let d := truncationBlocks (firstTreeStage n) jStar
  let S := 2 ^ summaryLength jStar 2
  let q := 2 ^ lagrangeWidth jStar
  have hS : 2 ≤ S := by
    have hμ := terminalWidth_succ_le_summary jStar
    simpa only [pow_one] using Nat.pow_le_pow_right two_pos
      (show 1 ≤ summaryLength jStar 2 by omega)
  have hdS := (le_two_pow_sub_two hd).trans (Nat.pow_le_pow_left hS (d - 2))
  change d * (S * q) ≤ _
  calc
    _ ≤ S ^ (d - 2) * (S * S) :=
      Nat.mul_le_mul hdS (Nat.mul_le_mul_left S (prepRegion_alphabet_le_summary jStar))
    _ = S ^ d := by rw [← pow_two, ← pow_add, Nat.sub_add_cancel (show 2 ≤ d by omega)]
    _ = _ := by rw [prepRegionBits_eq_pow, pow_mul]

theorem prepRegion_factorWords_le {W n jStar : ℕ}
    (hd : 4 ≤ truncationBlocks (firstTreeStage n) jStar) :
    truncationBlocks (firstTreeStage n) jStar *
      tableWords W (2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar) ≤ prepRegionBits n jStar := by
  let len := 2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar
  have hpos : 0 < len := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hw : tableWords W len ≤ len := by
    have hdiv := Nat.div_le_self (len - 1) W
    unfold tableWords
    omega
  exact (Nat.mul_le_mul_left _ hw).trans (prepRegion_factorBits_le hd)

/-- The retained position rows, answer masks and multiplier words fit below the first
array buffer when they are placed consecutively at the bottom of region scratch. -/
theorem prepRegion_geometryWords_le {n jStar : ℕ}
    (hd : 4 ≤ truncationBlocks (firstTreeStage n) jStar) :
    truncationBlocks (firstTreeStage n) jStar * (lagrangeWidth jStar + 2) ≤ prepRegionBits n jStar := by
  have hw := terminalWidth_succ_le_summary jStar
  have hpow := Nat.lt_two_pow_self (n := summaryLength jStar 2)
  have hwS : lagrangeWidth jStar + 2 ≤ 2 ^ summaryLength jStar 2 := by omega
  exact (Nat.mul_le_mul_left _ (hwS.trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))).trans (prepRegion_factorBits_le hd)

/-- Bounds for the arrays retained from path decoding before the region is tabulated. -/
structure DecodedRegionWorkspace (W n jStar geometry weights : ℕ) : Prop where
  geometry_start : prepScratchBase W n jStar ≤ geometry
  geometry_end : geometry + truncationBlocks (firstTreeStage n) jStar +
    truncationBlocks (firstTreeStage n) jStar * lagrangeWidth jStar ≤ prepRegionArrayBase W n jStar
  weights_start : prepScratchBase W n jStar ≤ weights
  weights_end : weights + truncationBlocks (firstTreeStage n) jStar ≤ prepRegionArrayBase W n jStar

theorem RegionWorkspace.array_base_le_end {W n jStar : ℕ} :
    prepRegionArrayBase W n jStar ≤ prepRegionWorkspaceEnd W n jStar := by
  unfold prepRegionArrayBase prepRegionWorkspaceEnd
  omega

theorem RegionWorkspace.geometry_fits {W n jStar geometry weights : ℕ}
    (h : RegionWorkspace W n jStar) (hData : DecodedRegionWorkspace W n jStar geometry weights) :
    Fits W (geometry + truncationBlocks (firstTreeStage n) jStar +
      truncationBlocks (firstTreeStage n) jStar * lagrangeWidth jStar) :=
  h.workspace_fits.of_le (hData.geometry_end.trans RegionWorkspace.array_base_le_end)

theorem RegionWorkspace.weights_fits {W n jStar geometry weights : ℕ}
    (h : RegionWorkspace W n jStar) (hData : DecodedRegionWorkspace W n jStar geometry weights) :
    Fits W (weights + truncationBlocks (firstTreeStage n) jStar) :=
  h.workspace_fits.of_le (hData.weights_end.trans RegionWorkspace.array_base_le_end)

/-- Eventually all operands and scratch addresses fit at every admitted hardware width. -/
theorem eventually_prepRegionWorkspace (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N, ∀ {W : ℕ}, logWidth (prepRegionWidth jStar) n ≤ W →
      jStar < firstTreeStage n ∧ Fits W (TwoClient.clientSizesWordBound n) ∧
      Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)) ∧
      RegionWorkspace W n jStar := by
  let k₀ := max 3 (storageStride jStar + 1) + 6
  obtain ⟨N, hN, hPrep⟩ := eventually_prep_setup_fits jStar hjStar
  obtain ⟨M, hStage⟩ := eventually_atTop.mp
    (DepirT.tendsto_firstTreeStage.eventually_ge_atTop (jStar + 2))
  refine ⟨max N M, hN.trans (le_max_left _ _), ?_⟩
  intro n hn W hW
  let W₀ := logWidth k₀ n
  let D := payloadLength false n jStar
  let B := prepRegionBits n jStar
  have hkn : k₀ + 3 ≤ prepRegionWidth jStar := le_max_right _ _
  have hwidth₀ : W₀ + 3 ≤ W := by
    have h₁ := (logWidth_mono hkn (le_rfl : n ≤ n)).trans hW
    have heq : logWidth (k₀ + 3) n = W₀ + 3 * (Nat.log 2 n + 1) := Nat.add_mul ..
    rw [heq] at h₁
    omega
  have hWmono : W₀ ≤ W := (Nat.le_add_right _ _).trans hwidth₀
  have hTableWidth : terminalTableSize jStar + 2 ≤ W := by
    apply le_trans _ hW
    exact (show terminalTableSize jStar + 2 ≤ prepRegionWidth jStar from le_max_left _ _).trans
      (by unfold logWidth; exact Nat.le_mul_of_pos_right _ (by omega))
  have h3 : logWidth 3 n ≤ W := (logWidth_mono (show 3 ≤ k₀ by omega) le_rfl).trans hWmono
  have hn2 : 2 ≤ n := hN.trans (le_of_max_le_left hn)
  obtain ⟨_, hsize, hscan, hD, _, hJ⟩ := hPrep n (le_of_max_le_left hn) (W := W₀) le_rfl
  have hnfit : Fits W₀ n := hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hwide : Fits (W₀ + 3) (4 + n + 7 * D) := by
    change Fits W₀ D at hD
    unfold Fits at hnfit hD ⊢
    rw [pow_add]
    norm_num
    omega
  have hWpos : 0 < W := by omega
  have hDb := RamKit.packed_word_count_le hWpos n
  have hOut := RamKit.packed_word_count_le hWpos D
  have hBits : B ≤ D := prepRegionBits_le_payload n jStar
  have hSpace : prepRegionWorkspaceEnd W n jStar ≤ 4 + n + 7 * D := by
    change 3 + RamKit.packedWordCount W n + 1 + RamKit.packedWordCount W D + 6 * B ≤ _
    omega
  have hJ₂ := hStage n (le_of_max_le_right hn)
  have hd : 4 ≤ truncationBlocks (firstTreeStage n) jStar :=
    Nat.pow_le_pow_right two_pos (by show 2 ≤ firstTreeStage n - jStar; omega)
  exact ⟨hJ, hsize.mono hWmono, hscan.mono hWmono, by omega,
    (shared_root_width_fits hn2 h3).1, by omega, hd, hD.mono hWmono, (hwide.of_le hSpace).mono hwidth₀⟩

/-- The location of the three packed buffers and the two contraction buffers in the tabulator. -/
structure RegionTabulateRegisters (W n jStar : ℕ) (x : Data 32) : Prop where
  degree_eq : x.regs TabulateReg.degree = truncationBlocks (firstTreeStage n) jStar
  alphabet_eq : x.regs TabulateReg.alphabet = 2 ^ lagrangeWidth jStar
  summary_eq : x.regs TabulateReg.summaryWidth = summaryLength jStar 2
  array_eq : x.regs TabulateReg.arrayBase = prepRegionArrayBase W n jStar
  factor_eq : x.regs TabulateReg.factorBase = prepRegionFactorBase W n jStar
  output_eq : x.regs TabulateReg.outputBase = prepRegionTemporary W n jStar
  scratch_eq : x.regs TabulateReg.scratchBase = prepRegionTabulateScratch W n jStar

/-- The allocated first region of scratch cannot overlap any later tabulation buffer. -/
theorem DecodedRegionWorkspace.geometry_disjoint {W n jStar geometry weights base length : ℕ}
    (h : DecodedRegionWorkspace W n jStar geometry weights) (hbase : prepRegionArrayBase W n jStar ≤ base) :
    DisjointWords geometry (truncationBlocks (firstTreeStage n) jStar +
      truncationBlocks (firstTreeStage n) jStar * lagrangeWidth jStar) base length := by
  left
  rw [← Nat.add_assoc]
  exact h.geometry_end.trans hbase

theorem DecodedRegionWorkspace.weights_disjoint {W n jStar geometry weights base length : ℕ}
    (h : DecodedRegionWorkspace W n jStar geometry weights) (hbase : prepRegionArrayBase W n jStar ≤ base) :
    DisjointWords weights (truncationBlocks (firstTreeStage n) jStar) base length :=
  Or.inl (h.weights_end.trans hbase)

theorem RegionWorkspace.prep_scratch_fits {W n jStar : ℕ} (h : RegionWorkspace W n jStar) :
    Fits W (prepScratchBase W n jStar) :=
  h.workspace_fits.of_le (Nat.le_add_right _ _)

/-- The supplied packed array and factors satisfy the tabulator's full memory contract. -/
theorem RegionWorkspace.tabulateCall {W n jStar : ℕ} {x : Data 32}
    {tables : Bits ((2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar) ×
      (Fin (truncationBlocks (firstTreeStage n) jStar) →
        Bits (2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar))}
    (h : RegionWorkspace W n jStar) (hr : RegionTabulateRegisters W n jStar x)
    (hArray : PackedTableAt W x (prepRegionArrayBase W n jStar) tables.1)
    (hFactors : ∀ i, PackedTableAt W x (prepRegionFactorBase W n jStar + i.val *
      tableWords W (2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar)) (tables.2 i)) :
    TabulateCall W (truncationBlocks (firstTreeStage n) jStar) (2 ^ lagrangeWidth jStar)
      (summaryLength jStar 2) (prepRegionArrayBase W n jStar) (prepRegionFactorBase W n jStar)
      (prepRegionTemporary W n jStar) (prepRegionTabulateScratch W n jStar) tables x := by
  let H := prepScratchBase W n jStar
  let B := prepRegionBits n jStar
  let d := truncationBlocks (firstTreeStage n) jStar
  let q := 2 ^ lagrangeWidth jStar
  let μ := summaryLength jStar 2
  let fbits := 2 ^ μ * q
  let fwords := tableWords W fbits
  have hd : 1 ≤ d := (show 1 ≤ 4 by decide).trans h.blocks_ge
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have hfbits : 0 < fbits := Nat.mul_pos (Nat.two_pow_pos _) hq
  have h1W : 1 ≤ W := (show 1 ≤ 2 by decide).trans h.width_ge
  have hB : B = 2 ^ (μ * d) := prepRegionBits_eq_pow n jStar
  have hFit : Fits W (H + 6 * B) := h.workspace_fits
  have hfb : d * fbits ≤ B := prepRegion_factorBits_le h.blocks_ge
  have hfw : d * fwords ≤ B := prepRegion_factorWords_le h.blocks_ge
  have ha : q ^ d ≤ B := prepRegion_arrayBits_le n jStar
  have hpa : (pack W tables.1).length ≤ B := (length_pack_le_self h1W tables.1).trans ha
  have hpo : (pack W (tabulateResult tables)).length ≤ B := by
    rw [hB]
    exact length_pack_le_self h1W _
  have hdfit : Fits W d := hFit.of_le ((Nat.le_mul_of_pos_right d hfbits).trans (hfb.trans (by omega)))
  have hffit : Fits W fbits := hFit.of_le ((Nat.le_mul_of_pos_left fbits hd).trans (hfb.trans (by omega)))
  have hafit : Fits W (H + B + q ^ d) := hFit.of_le (by omega)
  have hphifit : Fits W (H + 2 * B + d * fwords) := hFit.of_le (by omega)
  have hofit : Fits W (H + 3 * B + 2 ^ (μ * d)) := hFit.of_le (by rw [← hB]; omega)
  have hsfit : Fits W (H + 4 * B + 2 * 2 ^ (μ * d)) := hFit.of_le (by rw [← hB]; omega)
  have hasa : H + B + (pack W tables.1).length ≤ H + 4 * B := by omega
  have hpsa : H + 2 * B + d * fwords ≤ H + 4 * B := by omega
  have hosa : H + 3 * B + (pack W (tabulateResult tables)).length ≤ H + 4 * B := by omega
  exact ⟨h.width_ge, hq, prepRegion_alphabet_le_summary jStar, hd, hdfit, hffit, hafit,
    hphifit, hofit, hsfit, Or.inr hasa, Or.inr hpsa, Or.inr hosa, hArray, hFactors,
    hr.degree_eq, hr.alphabet_eq, hr.summary_eq, hr.array_eq, hr.factor_eq, hr.output_eq, hr.scratch_eq⟩

/-- The entire logical region lies within the padded output, and its copy is disjoint
from both the temporary result and the two contraction buffers. -/
theorem RegionWorkspace.regionTabulateDestination {W n jStar i : ℕ} {mem : ℕ → ℕ}
    {dst : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar)} (h : RegionWorkspace W n jStar)
    (hi : i < scannedPairs (firstTreeStage n) jStar)
    (hDst : Block.HoldsList (prepOutputBase W n) (pack W dst) mem) :
    RegionTabulateDestination W (prepRegionTemporary W n jStar) (prepRegionTabulateScratch W n jStar)
      (2 ^ (summaryLength jStar 2 * truncationBlocks (firstTreeStage n) jStar))
      (prepOutputBase W n) (i * prepRegionBits n jStar) dst mem := by
  let H := prepScratchBase W n jStar
  let B := prepRegionBits n jStar
  have hpow : B = 2 ^ (summaryLength jStar 2 * truncationBlocks (firstTreeStage n) jStar) :=
    prepRegionBits_eq_pow n jStar
  have hRegion : i * B + B ≤ TwoBuild.paddedLength (firstTreeStage n) jStar := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi)).trans
      (scannedPairs_mul_regionBits_le (firstTreeStage n) jStar)
  have hIndex : Fits W (i * B + B) := h.padded_fits.of_le (by rwa [prepPayloadLength_eq_padded])
  have hW : 0 < W := Nat.zero_lt_of_lt h.width_ge
  have hOutputEnd : prepOutputBase W n + (pack W dst).length = H := by
    rw [RamKit.length_pack hW, ← prepPayloadLength_eq_padded]
    rfl
  refine ⟨hDst, ?_, ?_, ?_, Or.inr ?_, Or.inr ?_⟩
  · rwa [← hpow]
  · rwa [← hpow]
  · rw [hOutputEnd]
    exact h.prep_scratch_fits
  · rw [hOutputEnd]
    exact Nat.le_add_right _ _
  · rw [hOutputEnd]
    exact Nat.le_add_right _ _

end DesignPIR.Lib.TwoServers
