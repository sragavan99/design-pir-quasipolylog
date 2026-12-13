import DesignPIR.Lib.TwoServers.PreparedRegion
import DesignPIR.Lib.TwoServers.PrepRegionFactors
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Prepare the tabulator's argument registers after filling the two tables -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Tables

/-- Load all tabulation parameters from the retained preprocessing metadata.
The four buffers begin at successive B-word offsets past the scratch base. -/
def prepTableLayoutCode (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (.op (.copy 32 14)) <|
  .seq (.op (.const 33 (2 ^ lagrangeWidth jStar))) <|
  .seq (.op (.const 34 (summaryLength jStar 2))) <|
  .seq (.op (Op.bin .add 35 20 21)) <|
  .seq (.op (Op.bin .add 36 35 21)) <|
  .seq (.op (Op.bin .add 37 36 21)) <|
  .seq (.op (Op.bin .add 38 37 21)) (.op (Op.bin .mul 24 0 21))

/-- The argument setup leaves memory untouched and computes exactly the logical output
offset of the current candidate pair. -/
theorem prepTableLayoutCode_exec {W n jStar i : ℕ} {x : Data 64}
    (hi : i < scannedPairs (firstTreeStage n) jStar)
    (hindex : x.regs 0 = i) (hs : PrepRegisters W n jStar x) (hw : RegionWorkspace W n jStar) :
    ∃ y, Exec W (prepTableLayoutCode jStar) x y 8 ∧
      RegionTabulateRegisters W n jStar (y.comap prepTabulateBank) ∧
      y.regs 24 = i * prepRegionBits n jStar ∧ y.mem = x.mem ∧
      ∀ r : Fin 64, r.val < 32 → r ≠ 24 → y.regs r = x.regs r := by
  let H := prepScratchBase W n jStar
  let B := prepRegionBits n jStar
  let d := truncationBlocks (firstTreeStage n) jStar
  let q := 2 ^ lagrangeWidth jStar
  let μ := summaryLength jStar 2
  have hFit : Fits W (H + 6 * B) := hw.workspace_fits
  have hd : 0 < d := Nat.two_pow_pos _
  have hB : 2 ^ μ * q ≤ B := (Nat.le_mul_of_pos_left _ hd).trans
    (prepRegion_factorBits_le hw.blocks_ge)
  have hq : Fits W q := hFit.of_le <| (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos μ)).trans (hB.trans (by omega))
  have hμ : Fits W μ := hFit.of_le <| (Nat.lt_two_pow_self (n := μ)).le.trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (lagrangeWidth jStar))).trans (hB.trans (by omega)))
  have h1 : Fits W (H + B) := hFit.of_le (by omega)
  have h2 : Fits W (H + B + B) := hFit.of_le (by omega)
  have h3 : Fits W (H + B + B + B) := hFit.of_le (by omega)
  have h4 : Fits W (H + B + B + B + B) := hFit.of_le (by omega)
  have hOffset : Fits W (i * B) := hw.padded_fits.of_le (by
    rw [prepPayloadLength_eq_padded]
    exact (Nat.mul_le_mul_right B hi.le).trans (scannedPairs_mul_regionBits_le _ _))
  unfold prepTableLayoutCode
  wram_exec [hs.blocks_eq, hs.scratch_eq, hs.regionBits_eq, hindex, hq, hμ, h1, h2, h3, h4, hOffset]
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · change H + B + B = H + 2 * B
    omega
  · change H + B + B + B = H + 3 * B
    omega
  · change H + B + B + B + B = H + 4 * B
    omega
  · intro r hr h24
    have hn (j : Fin 64) (hj : 32 ≤ j.val) : r ≠ j := by rintro rfl; omega
    simp [h24, hn 32 (by decide), hn 33 (by decide), hn 34 (by decide), hn 35 (by decide),
      hn 36 (by decide), hn 37 (by decide), hn 38 (by decide)]

/-- The generated factors and the true array produce the canonical output region. -/
theorem factorTables_eq_canonicalRegion {n jStar : ℕ}
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (db : Bits n) (p : TabulationPair F2 T.labels)
    (ζ : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar)
    (hζ : ∀ ν x, T.data.functional p.1 ν x = stageProjection jStar (ζ ν * x))
    (i : Fin (regionBits (firstTreeStage n) jStar)) :
    tabulateResult ((regionTablesHigh (TwoBuild.summaries T) p
      (DepirTwo.extendDatabase (TwoBuild.record n) db) TwoBuild.bitCode).1,
      terminalFactorTables jStar ζ (T.labels.path p.1).terminalAnswerSet)
      (Fin.cast (congrArg (2 ^ ·) (Nat.mul_comm _ _)) i) = canonicalRegion T db p i := by
  let h := (TwoBuild.summaryTupleCode (truncationBlocks (firstTreeStage n) jStar)
    (summaryLength jStar 2)).symm i
  have hi : highSummaryIndex h = Fin.cast (congrArg (2 ^ ·) (Nat.mul_comm _ _)) i := by
    apply Fin.ext
    change (TwoBuild.summaryTupleCode _ _ h).val = i.val
    exact congrArg Fin.val ((TwoBuild.summaryTupleCode _ _).apply_symm_apply i)
  rw [← hi]
  exact terminalFactorTables_tabulate T p (DepirTwo.extendDatabase (TwoBuild.record n) db) ζ hζ h

end DesignPIR.Lib.TwoServers
