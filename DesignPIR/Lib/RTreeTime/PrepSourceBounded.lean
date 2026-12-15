import DesignPIR.Lib.RTreeTime.PrepRegionBounded
import DesignPIR.Lib.TreeServers.PrepRegionSource

/-! Address bounds for preparing the sources of a fixed-component tree region. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM Tables RamKit TwoServers TreeBuild TreeServers

open private prep_leaf_call_of_frame from DesignPIR.Lib.TreeServers.PrepRegionSource
open private prepRegionSetupCore prepRegionRegisterSources prepRegionRegisterDestinations
  from DesignPIR.Lib.TreeServers.PrepRegionTabulate
open private isRegOnly_rename from DesignPIR.Lib.TwoServers.ServerSetup

/-- The valid component has all tabulation registers in place and a checked
inverse initialization on its actual packed input array. The factor memo
is in the prefix below that array. -/
structure PrepRegionBoundedGeometryReady {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (initialBank : Fin 48 → Fin r) (W L d q μ outEnd dstBase dstOffset evalCost depth time : ℕ)
    (buf : PrepRegionBuffers) (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs)
    (invariant : Data oracleRegs → Prop) (x : Data r) : Prop where
  registers : PrepRegionSetupResult banks d q μ dstBase dstOffset buf x x
  bounds : PrepRegionBufferBounds W d q μ outEnd buf tables.1
  outputBeforeArray : outEnd ≤ buf.arrayBase
  factorSpec : RegionFactorSpec W d q μ buf.factorBase buf.evaluatorScratch
    buf.evaluatorWords evalCost tables.2 oracle slots invariant
  factorInvariant : ∀ y : Data r,
    (∀ i, y.regs (banks.emit i) = x.regs (banks.emit i)) →
    (∀ a < buf.arrayBase, y.mem a = x.mem a) →
    invariant ((y.comap banks.emit).comap (regionFactorOracleBank oracleRegs))
  initializeArray : ∃ y, ExecBounded W L (inverseInitialArrayCode depth) (x.comap initialBank) y time ∧
    PackedTableAt W y buf.arrayBase tables.1 ∧ ∀ a < buf.arrayBase, y.mem a = x.mem a
  addresses : PrepRegionAddresses W L d q μ buf
  oracleBounded : ∀ (z : Data oracleRegs) (ν : Fin d) (h : Fin (2 ^ μ)) (σ : Fin q), invariant z →
    ∃ z', ExecBounded W L oracle (setFactorArgs slots z ν h σ) z' evalCost

set_option maxHeartbeats 650000 in
/-- A geometry callback that supplies the inverse call and factor memo
is enough for the final source preparation of a selected region. -/
theorem prep_region_initialize_code_execBounded {r oracleRegs W L n J header C d q μ evalCost depth time : ℕ}
    {banks : PrepRegionBanks r oracleRegs} {valid : Fin r} {initialBank : Fin 48 → Fin r}
    {oracle : Code Basis.standard oracleRegs} {slots : RegionFactorOracleRegs oracleRegs}
    {table : Bits (C * 2 ^ (μ * d))} {origin x : Data r} {slot : Fin C}
    (hBanks : PrepRegionInitialBank banks valid initialBank)
    (leafCall : PrepLeafRegionCall banks.leaf W n J header C (2 ^ (μ * d)) table origin slot x)
    (hUnused : x.regs valid ≠ 1 → prepLeafRegion table slot = fun _ => 0)
    (hUsed : x.regs valid = 1 → ∃ buf tables invariant,
      PrepRegionBoundedGeometryReady banks initialBank W L d q μ
        (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
        (header + 1) (slot.val * 2 ^ (μ * d)) evalCost depth time buf tables oracle slots invariant x ∧
        tabulateResult tables = prepLeafRegion table slot) :
    ∃ y, ExecBounded W L (prepRegionInitializeCode valid (banks.leaf 30) initialBank depth) x y (time + 3) ∧
      PrepRegionBoundedSourceReady banks valid oracle slots W L n J header C d q μ evalCost table origin slot y := by
  have hCond : (Cond.eq valid (banks.leaf 30)).Holds x ↔ x.regs valid = 1 := by
    rw [Cond.holds_eq, leafCall.state.regs.one]
  by_cases h : x.regs valid = 1
  · obtain ⟨buf, tables, invariant, hReady, hValue⟩ := hUsed h
    obtain ⟨y, hy, ⟨hyArray, hyMem⟩, hyFrame⟩ :=
      TreeMain.execBounded_rename_post hBanks.injective hReady.initializeArray
    have hyLeaf (i : Fin 32) : y.regs (banks.leaf i) = x.regs (banks.leaf i) :=
      hyFrame _ (fun j => hBanks.leafSeparate j i)
    have hyEmit (i : Fin (oracleRegs + 16)) : y.regs (banks.emit i) = x.regs (banks.emit i) :=
      hyFrame _ (fun j => hBanks.emitSeparate j i)
    have hyTab (i : Fin 32) : y.regs (banks.tabulate i) = x.regs (banks.tabulate i) :=
      hyFrame _ (fun j => hBanks.tabulateSeparate j i)
    have hyCopy (i : Fin 13) : y.regs (banks.copy i) = x.regs (banks.copy i) :=
      hyFrame _ (fun j => hBanks.copySeparate j i)
    have hyCall := prep_leaf_call_of_frame leafCall hyLeaf
      (fun a ha => hyMem a (ha.trans_le hReady.outputBeforeArray))
    refine ⟨y, (hy.branch_pos (hCond.mpr h)).mono (by omega), hyCall, ?_, ?_⟩
    · intro hf
      exact (hf ((hyFrame _ hBanks.validSeparate).trans h)).elim
    · intro _
      refine ⟨buf, tables, invariant, ?_, hValue, hReady.addresses, hReady.oracleBounded⟩
      exact ⟨hReady.bounds, hyArray, hReady.factorSpec, hReady.factorInvariant y hyEmit hyMem,
        (hyEmit _).trans hReady.registers.emitDegree, (hyEmit _).trans hReady.registers.emitAlphabet,
        (hyEmit _).trans hReady.registers.emitSummary, (hyEmit _).trans hReady.registers.emitBase,
        (hyTab _).trans hReady.registers.tabulateDegree, (hyTab _).trans hReady.registers.tabulateAlphabet,
        (hyTab _).trans hReady.registers.tabulateSummary, (hyTab _).trans hReady.registers.tabulateArray,
        (hyTab _).trans hReady.registers.tabulateFactor, (hyTab _).trans hReady.registers.tabulateOutput,
        (hyTab _).trans hReady.registers.tabulateScratch, (hyCopy _).trans hReady.registers.copyBase,
        (hyCopy _).trans hReady.registers.copyOffset⟩
  · have hId : x.set valid (x.regs valid) = x := Data.ext (Function.update_eq_self _ _) rfl
    have he : ExecBounded W L (.op (.copy valid valid) : Code Basis.standard r) x x 1 := by
      simpa only [hId] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (d := valid) (s := valid) (x := x))
    exact ⟨x, (he.branch_neg (h ∘ hCond.mp)).mono (by omega), leafCall, hUnused,
      fun ht => (h ht).elim⟩

/-- Output of the component provider before array initialization. -/
def PrepRegionBoundedGeometryPost {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (valid : Fin r) (initialBank : Fin 48 → Fin r)
    (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs)
    (W L n J header C d q μ evalCost depth time : ℕ) (table : Bits (C * 2 ^ (μ * d)))
    (origin : Data r) (slot : Fin C) (z : Data r) : Prop :=
  PrepLeafRegionCall banks.leaf W n J header C (2 ^ (μ * d)) table origin slot z ∧
    (z.regs valid ≠ 1 → prepLeafRegion table slot = fun _ => 0) ∧
    (z.regs valid = 1 → ∃ buf tables invariant,
      PrepRegionBoundedGeometryReady banks initialBank W L d q μ
        (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
        (header + 1) (slot.val * 2 ^ (μ * d)) evalCost depth time buf tables oracle slots invariant z ∧
      tabulateResult tables = prepLeafRegion table slot)

private theorem prepRegionSetupCode_regOnly {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (jStar level : ℕ) : IsRegOnlyCode (prepRegionSetupCode banks jStar level) := by
  unfold prepRegionSetupCode
  exact ⟨isRegOnly_rename _ (by simp [prepRegionSetupCore, IsRegOnlyCode, IsRegOnlyOp, Op.bin]),
    copyBank_isRegOnlyCode _ _ _⟩

set_option maxHeartbeats 700000 in
/-- The numeric setup and packed inverse initializer compose with the
validated component provider on the same leaf and region. -/
theorem prep_region_source_code_execBounded
    {r oracleRegs W L n J jStar level header C reserve evalCost geometryTime initialTime : ℕ}
    {banks : PrepRegionBanks r oracleRegs} {valid : Fin r} {initialBank : Fin 48 → Fin r}
    {geometry : Code Basis.standard r} {oracle : Code Basis.standard oracleRegs}
    {slots : RegionFactorOracleRegs oracleRegs}
    {table : Bits (C * prepLeafRegionLength J jStar level)} {origin x : Data r} {slot : Fin C}
    (hBank : PrepRegionInitialBank banks valid initialBank)
    (hSetupBank : Function.Injective (prepRegionSetupBank banks))
    (hStage : (level + 1) * jStar ≤ J) (hJFit : Fits W J)
    (leafCall : PrepLeafRegionCall banks.leaf W n J header C (prepLeafRegionLength J jStar level)
      table origin slot x)
    (hFit : Fits W ((header + 1 + packedWordCount W (C * prepLeafRegionLength J jStar level)) +
      reserve * prepLeafRegionLength J jStar level +
        (prepTerminalAlphabet jStar level + 4) * prepLeafRegionLength J jStar level))
    (hGeometry :
      let d := truncationBlocks (J - level * jStar) jStar
      let q := prepTerminalAlphabet jStar level
      let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
      let R := prepLeafRegionLength J jStar level
      let H := header + 1 + packedWordCount W (C * R)
      let buf := prepRegionBuffers H (reserve * R) d q μ
      ∀ a, PrepLeafRegionCall banks.leaf W n J header C R table origin slot a →
        PrepRegionSetupResult banks d q μ (header + 1) (slot.val * R) buf x a →
        ∃ z, ExecBounded W L geometry a z geometryTime ∧
          PrepRegionBoundedGeometryPost banks valid initialBank oracle slots W L n J header C d q μ
            evalCost (level + 1) initialTime table origin slot z) :
    let d := truncationBlocks (J - level * jStar) jStar
    let q := prepTerminalAlphabet jStar level
    let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
    ∃ y, ExecBounded W L (prepRegionSourceCode banks valid initialBank geometry reserve jStar level)
        x y (geometryTime + initialTime + 23) ∧
      PrepRegionBoundedSourceReady banks valid oracle slots W L n J header C d q μ evalCost table origin slot y := by
  dsimp only at hGeometry ⊢
  let R := prepLeafRegionLength J jStar level
  let H := header + 1 + packedWordCount W (C * R)
  let d := truncationBlocks (J - level * jStar) jStar
  let q := prepTerminalAlphabet jStar level
  let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
  have hReserveFit : Fits W (reserve * R) := hFit.of_le
    ((Nat.le_add_left (reserve * R) H).trans (Nat.le_add_right _ _))
  obtain ⟨a, ha, haWork, haLeaf, haMem⟩ := prep_region_reserve_code_execWithin banks
    leafCall.state.regs.regionLength (Nat.one_le_two_pow : 1 ≤ R) hReserveFit
  obtain ⟨b, hb, hbReady⟩ := prep_region_setup_code_execWithin banks hSetupBank
    ((haLeaf 0).trans leafCall.state.regs.stage) hStage hJFit
    ((haLeaf 24).trans leafCall.state.regs.scratchBase) haWork
    ((haLeaf 28).trans leafCall.state.regs.regionLength) hFit
  have hbLeaf (i) := (hbReady.leafRegisters i).trans (haLeaf i)
  have hbMem := hbReady.memory.trans haMem
  have hbCall := prep_leaf_call_of_frame leafCall hbLeaf (fun a _ => congrFun hbMem a)
  have hbSetup : PrepRegionSetupResult banks d q μ (header + 1) (slot.val * R)
      (prepRegionBuffers H (reserve * R) d q μ) x b := by
    exact ⟨hbReady.tabulateDegree, hbReady.tabulateAlphabet, hbReady.tabulateSummary,
      hbReady.tabulateArray, hbReady.tabulateFactor, hbReady.tabulateOutput, hbReady.tabulateScratch,
      hbReady.emitDegree, hbReady.emitAlphabet, hbReady.emitSummary, hbReady.emitBase,
      hbReady.copyBase.trans ((haLeaf 25).trans leafCall.state.regs.outputBase),
      hbReady.copyOffset.trans ((haLeaf 29).trans leafCall.offset), hbLeaf, hbMem⟩
  obtain ⟨z, hz, hzCall, hzUnused, hzUsed⟩ := hGeometry b hbCall hbSetup
  obtain ⟨y, hy, hyReady⟩ := prep_region_initialize_code_execBounded hBank hzCall hzUnused hzUsed
  have haBound : ExecBounded W L (prepRegionReserveCode banks reserve) x a 2 :=
    ExecBounded.of_execWithin_regOnly
      (by simp [prepRegionReserveCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) ha
  have hbBound : ExecBounded W L (prepRegionSetupCode banks jStar level) a b 18 :=
    ExecBounded.of_execWithin_regOnly (prepRegionSetupCode_regOnly banks jStar level) hb
  exact ⟨y, (haBound.seq (hbBound.seq (hz.seq hy))).mono (by omega), hyReady⟩

end DesignPIR.Lib.RTreeTime
