import DesignPIR.Lib.TwoServers.TerminalTables
import DesignPIR.Lib.TwoServers.RegionWorkspace
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Fill the canonical factor buffer for one decoded pair -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Tables

private def prepFactorBank : Fin 28 → Fin 64 :=
  fun i => ⟨32 + i.val, by have := i.isLt; omega⟩

private theorem prepFactorBank_inj : Function.Injective prepFactorBank := by decide

private def prepFactorSetup (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (.op (.copy 32 14)) <|
  .seq (.op (.const 33 (2 ^ lagrangeWidth jStar))) <|
  .seq (.op (.const 34 (summaryLength jStar 2))) <|
  .seq (.op (Op.bin .add 35 20 21)) <|
  .seq (.op (Op.bin .add 35 35 21)) <|
  .seq (.op (.copy 52 14)) <|
  .seq (.op (.copy 53 23)) (.op (.copy 54 25))

/-- Build the reversed factor tables using the retained masks and stage-field multipliers. -/
noncomputable def prepRegionFactorsCode (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (prepFactorSetup jStar) ((terminalTablesCode jStar).rename prepFactorBank)

def prepRegionFactorsSteps (n jStar : ℕ) : ℕ :=
  let d := truncationBlocks (firstTreeStage n) jStar
  let L := 2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar
  8 + d * L * 59

/-- The terminal masks and multipliers retained from the decoded pair. -/
structure PrepTerminalData (jStar d : ℕ) (ζ : Fin d → StageField jStar)
    (masks : Fin d → Finset (Fin (lagrangeWidth jStar))) (x : Data 64) : Prop where
  masksAt : ∀ ν, x.mem (x.regs 23 + ν.val) = (TwoBuild.bitCode (setMask (masks ν))).val
  weightsAt : ∀ ν, x.mem (x.regs 25 + ν.val) = RamKit.stageWord jStar (ζ ν)

private theorem prepFactorSetup_exec {W n jStar : ℕ} {x : Data 64}
    (hs : PrepRegisters W n jStar x) (hw : RegionWorkspace W n jStar) :
    ∃ y, Exec W (prepFactorSetup jStar) x y 8 ∧
      y.regs 32 = truncationBlocks (firstTreeStage n) jStar ∧
      y.regs 33 = 2 ^ lagrangeWidth jStar ∧ y.regs 34 = summaryLength jStar 2 ∧
      y.regs 35 = prepRegionFactorBase W n jStar ∧
      y.regs 52 = truncationBlocks (firstTreeStage n) jStar ∧
      y.regs 53 = x.regs 23 ∧ y.regs 54 = x.regs 25 ∧ y.mem = x.mem ∧
      ∀ r : Fin 64, r.val < 32 → y.regs r = x.regs r := by
  let d := truncationBlocks (firstTreeStage n) jStar
  let q := 2 ^ lagrangeWidth jStar
  let μ := summaryLength jStar 2
  let H := prepScratchBase W n jStar
  let B := prepRegionBits n jStar
  have hfit := hw.workspace_fits
  change Fits W (H + 6 * B) at hfit
  have hL : d * (2 ^ μ * q) ≤ B := prepRegion_factorBits_le hw.blocks_ge
  have hd : 0 < d := Nat.two_pow_pos _
  have hL' : 2 ^ μ * q ≤ B := (Nat.le_mul_of_pos_left _ hd).trans hL
  have hq : Fits W q := hfit.of_le <| (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos μ)).trans (hL'.trans (by omega))
  have hμ : Fits W μ := hfit.of_le <| (Nat.lt_two_pow_self (n := μ)).le.trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (lagrangeWidth jStar))).trans (hL'.trans (by omega)))
  have h1 : Fits W (H + B) := hfit.of_le (by omega)
  have h2 : Fits W (H + B + B) := hfit.of_le (by omega)
  unfold prepFactorSetup
  wram_exec [hq, hμ, h1, h2, hs.blocks_eq, hs.scratch_eq, hs.regionBits_eq]
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [prepRegionFactorBase, two_mul, ← Nat.add_assoc]
  · intro r hr
    have hn (i : Fin 64) (hi : 32 ≤ i.val) : r ≠ i := by rintro rfl; omega
    simp [hn 32 (by decide), hn 33 (by decide), hn 34 (by decide), hn 35 (by decide),
      hn 52 (by decide), hn 53 (by decide), hn 54 (by decide)]

set_option maxHeartbeats 700000 in
/-- After the verified factor loops, the complete buffer holds the terminal values and
addresses below the buffer retain the original input, decoded geometry, and packed array. -/
theorem prepRegionFactorsCode_execWithin {W n jStar : ℕ} {x : Data 64}
    (hw : RegionWorkspace W n jStar) (hs : PrepRegisters W n jStar x)
    (hb : DecodedRegionWorkspace W n jStar (x.regs 23) (x.regs 25))
    {ζ : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar}
    {masks : Fin (truncationBlocks (firstTreeStage n) jStar) → Finset (Fin (lagrangeWidth jStar))}
    (hData : PrepTerminalData jStar (truncationBlocks (firstTreeStage n) jStar) ζ masks x) :
    ∃ y, ExecWithin W (prepRegionFactorsCode jStar) x y (prepRegionFactorsSteps n jStar) ∧
      (∀ ν, PackedTableAt W y (prepRegionFactorBase W n jStar + ν.val *
        tableWords W (2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar))
        (terminalFactorTables jStar ζ masks ν)) ∧
      (∀ r : Fin 64, r.val < 32 → y.regs r = x.regs r) ∧
      ∀ a < prepRegionFactorBase W n jStar, y.mem a = x.mem a := by
  let d := truncationBlocks (firstTreeStage n) jStar
  let L := 2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar
  let phi := prepRegionFactorBase W n jStar
  let H := prepScratchBase W n jStar
  let B := prepRegionBits n jStar
  let g := x.regs 23
  let wt := x.regs 25
  have hW : 0 < W := by have := hw.width_ge; omega
  have hd : 0 < d := Nat.two_pow_pos _
  have hL : d * L ≤ B := prepRegion_factorBits_le hw.blocks_ge
  have hL' : L ≤ B := (Nat.le_mul_of_pos_left _ hd).trans hL
  have hWords : d * tableWords W L ≤ B := prepRegion_factorWords_le hw.blocks_ge
  have hFit := hw.workspace_fits
  change Fits W (H + 6 * B) at hFit
  have hgf : Fits W (g + d) := (hw.geometry_fits hb).of_le (Nat.le_add_right _ _)
  have hwf : Fits W (wt + d) := hw.weights_fits hb
  have hsep : prepRegionArrayBase W n jStar ≤ phi := by
    change H + B ≤ H + 2 * B
    omega
  have hgSep : g + d ≤ phi := ((Nat.le_add_right _ _).trans hb.geometry_end).trans hsep
  have hwSep : wt + d ≤ phi := hb.weights_end.trans hsep
  have hPhi : Fits W (phi + d * tableWords W L) := hFit.of_le (by
    change H + 2 * B + d * tableWords W L ≤ H + 6 * B
    omega)
  obtain ⟨s, he, hdreg, hqreg, hμreg, hpreg, hdo, hg, hwt, hm, hr⟩ := prepFactorSetup_exec hs hw
  let sb := s.comap prepFactorBank
  have hI : TerminalTableData jStar d g wt ζ masks (sb.comap (regionFactorOracleBank 12)) :=
    ⟨hdo, hg, hwt, fun ν => (congrFun hm _).trans (hData.masksAt ν),
      fun ν => (congrFun hm _).trans (hData.weightsAt ν)⟩
  have hOracle := terminalTableOracle_spec ζ masks hW hw.terminalTable_le hgf hwf hgSep hwSep
    (hFit.of_le (hL'.trans (by omega))) hPhi
  obtain ⟨y, hy, ⟨hyout, hym⟩, hyreg⟩ := ExecWithin.rename_post prepFactorBank_inj (Q := fun t =>
      (∀ ν, PackedTableAt W t (phi + ν.val * tableWords W L) (terminalFactorTables jStar ζ masks ν)) ∧
      ∀ a < phi, t.mem a = s.mem a) (by
    obtain ⟨t, steps, hrun, hcost, hresult, _, hframe⟩ :=
      region_factors_exec hOracle hd (x := sb) hdreg hqreg hμreg hpreg hI
    refine ⟨t, hrun.within.mono hcost, hresult, ?_⟩
    intro a ha
    exact hframe a (Or.inr (Nat.zero_le _)) (Or.inl ha))
  refine ⟨y, he.within.seq hy, hyout, ?_, ?_⟩
  · intro r hlt
    apply (hyreg r ?_).trans (hr r hlt)
    intro j hj
    have hv := congrArg Fin.val hj
    change 32 + j.val = r.val at hv
    omega
  · intro a ha
    exact (hym a ha).trans (congrFun hm a)

end DesignPIR.Lib.TwoServers
