import DesignPIR.Lib.TreeMain.PrepRegionBounds
import DesignPIR.Lib.Summaries.PathDecodeBounds
import DesignPIR.Lib.TwoServers.PrepTerminalBounds
import DesignPIR.Lib.TwoServers.PrepDecoderBounds
import DesignPIR.Lib.TreeServers.PrepRegionTabulate
import DesignPIR.Lib.TreeMain.CanonicalLeaf
import DesignPIR.Lib.TreeServers.ComponentPaths
import DesignPIR.Lib.TwoServers.PackedPairInput
import DesignPIR.Lib.TwoServers.TerminalWeightArray
import DesignPIR.Lib.SummariesAlt.TerminalFunctional
import DesignPIR.Lib.SummariesAlt.ModulusTable
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Prepare the sources of a leaf's fixed-component region. The component
provider supplies validated geometry and scalar rows. The checked inverse
initializer turns those rows into the packed array. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Tables RamKit TwoServers TreeBuild

/-- Make the remaining region work area a fixed multiple of the logical region length. -/
def prepRegionReserveCode {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs) (reserve : ℕ) :
    Code Basis.standard r :=
  .seq (.op (.const (banks.copy 0) reserve))
    (.op (.bin .mul (banks.copy 3) (banks.copy 0) (banks.leaf 28)))

/-- Set the initial workspace reservation while keeping the leaf state available. -/
theorem prep_region_reserve_code_execWithin {r oracleRegs W reserve R : ℕ}
    (banks : PrepRegionBanks r oracleRegs) {x : Data r}
    (hR : x.regs (banks.leaf 28) = R) (hRpos : 1 ≤ R) (hFits : Fits W (reserve * R)) :
    ∃ y, ExecWithin W (prepRegionReserveCode banks reserve) x y 2 ∧
      y.regs (banks.copy 3) = reserve * R ∧
      (∀ i, y.regs (banks.leaf i) = x.regs (banks.leaf i)) ∧ y.mem = x.mem := by
  let a := x.set (banks.copy 0) reserve
  let y := a.set (banks.copy 3) (reserve * R)
  have hC : Fits W reserve := hFits.of_le (Nat.le_mul_of_pos_right _ hRpos)
  have ha : ExecWithin W (.op (.const (banks.copy 0) reserve) : Code Basis.standard r) x a 1 :=
    ExecWithin.const hC
  have hleft : a.regs (banks.copy 0) = reserve := by simp [a, Data.set]
  have hLeaf (i : Fin 32) : a.regs (banks.leaf i) = x.regs (banks.leaf i) := by
    simp [a, Data.set, (banks.copyLeaf 0 i).symm]
  have hValue : BinOp.mul.eval (a.regs (banks.copy 0)) (a.regs (banks.leaf 28)) = reserve * R := by
    simp [BinOp.eval, hleft, hLeaf 28, hR]
  have hy : ExecWithin W (.op (.bin .mul (banks.copy 3) (banks.copy 0) (banks.leaf 28)) :
      Code Basis.standard r) a y 1 := by
    simpa only [hValue, y] using
      (Exec.bin (w := W) (f := .mul) (d := banks.copy 3) (i := banks.copy 0) (j := banks.leaf 28)
        (x := a) (by rw [hValue]; exact hFits)).within
  refine ⟨y, ha.seq hy, by simp [y, Data.set], ?_, rfl⟩
  intro i
  simp [y, Data.set, (banks.copyLeaf 3 i).symm, hLeaf]

/-- Run the inverse array initializer only for an occupied component. -/
def prepRegionInitializeCode {r : ℕ} (valid one : Fin r) (initialBank : Fin 48 → Fin r) (depth : ℕ) :
    Code Basis.standard r :=
  .branch (.eq valid one) ((inverseInitialArrayCode depth).rename initialBank) (.op (.copy valid valid))

/-- The array initializer and the factor emitter use separate register banks.
The validity word belongs to the component callback. -/
structure PrepRegionInitialBank {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (valid : Fin r) (initialBank : Fin 48 → Fin r) : Prop where
  injective : Function.Injective initialBank
  leafSeparate : ∀ i j, initialBank i ≠ banks.leaf j
  emitSeparate : ∀ i j, initialBank i ≠ banks.emit j
  tabulateSeparate : ∀ i j, initialBank i ≠ banks.tabulate j
  copySeparate : ∀ i j, initialBank i ≠ banks.copy j
  validSeparate : ∀ i, initialBank i ≠ valid

/-- The valid component has all tabulation registers in place and a checked
inverse initialization on its actual packed input array. The factor memo
is in the prefix below that array. -/
structure PrepRegionGeometryReady {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (initialBank : Fin 48 → Fin r) (W d q μ outEnd dstBase dstOffset evalCost depth time : ℕ)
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
  initializeArray : ∃ y, ExecWithin W (inverseInitialArrayCode depth) (x.comap initialBank) y time ∧
    PackedTableAt W y buf.arrayBase tables.1 ∧ ∀ a < buf.arrayBase, y.mem a = x.mem a

private theorem prep_leaf_call_of_frame {r W n J header C R : ℕ} {banks : Fin 32 → Fin r}
    {table : Bits (C * R)} {origin x y : Data r} {slot : Fin C}
    (entry : PrepLeafRegionCall banks W n J header C R table origin slot x)
    (hRegs : ∀ i, y.regs (banks i) = x.regs (banks i))
    (hMem : ∀ a < header + 1 + (pack W (prepLeafPrefix table slot.val)).length, y.mem a = x.mem a) :
    PrepLeafRegionCall banks W n J header C R table origin slot y := by
  obtain ⟨h0, h4, h6, h16, h18, h20, h24, h25, h26, h27, h28, h30⟩ := entry.state.regs
  refine ⟨⟨⟨(hRegs 0).trans h0, (hRegs 4).trans h4, (hRegs 6).trans h6, (hRegs 16).trans h16,
    (hRegs 18).trans h18, (hRegs 20).trans h20, (hRegs 24).trans h24, (hRegs 25).trans h25,
    (hRegs 26).trans h26, (hRegs 27).trans h27, (hRegs 28).trans h28, (hRegs 30).trans h30⟩,
    entry.state.packed.frame (fun a _ ha => hMem a ha), ?_⟩, (hRegs 29).trans entry.offset⟩
  intro a ha
  exact (hMem a (by omega)).trans (entry.state.inputFrame a ha)

set_option maxHeartbeats 650000 in
/-- A geometry callback that supplies the inverse call and factor memo
is enough for the final source preparation of a selected region. -/
theorem prep_region_initialize_code_execWithin {r oracleRegs W n J header C d q μ evalCost depth time : ℕ}
    {banks : PrepRegionBanks r oracleRegs} {valid : Fin r} {initialBank : Fin 48 → Fin r}
    {oracle : Code Basis.standard oracleRegs} {slots : RegionFactorOracleRegs oracleRegs}
    {table : Bits (C * 2 ^ (μ * d))} {origin x : Data r} {slot : Fin C}
    (hBanks : PrepRegionInitialBank banks valid initialBank)
    (leafCall : PrepLeafRegionCall banks.leaf W n J header C (2 ^ (μ * d)) table origin slot x)
    (hUnused : x.regs valid ≠ 1 → prepLeafRegion table slot = fun _ => 0)
    (hUsed : x.regs valid = 1 → ∃ buf tables invariant,
      PrepRegionGeometryReady banks initialBank W d q μ
        (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
        (header + 1) (slot.val * 2 ^ (μ * d)) evalCost depth time buf tables oracle slots invariant x ∧
        tabulateResult tables = prepLeafRegion table slot) :
    ∃ y, ExecWithin W (prepRegionInitializeCode valid (banks.leaf 30) initialBank depth) x y (time + 3) ∧
      PrepRegionSourceReady banks valid oracle slots W n J header C d q μ evalCost table origin slot y := by
  have hCond : (Cond.eq valid (banks.leaf 30)).Holds x ↔ x.regs valid = 1 := by
    rw [Cond.holds_eq, leafCall.state.regs.one]
  by_cases h : x.regs valid = 1
  · obtain ⟨buf, tables, invariant, hReady, hValue⟩ := hUsed h
    obtain ⟨y, hy, ⟨hyArray, hyMem⟩, hyFrame⟩ :=
      ExecWithin.rename_post hBanks.injective hReady.initializeArray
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
      refine ⟨buf, tables, invariant, ?_, hValue⟩
      exact ⟨hReady.bounds, hyArray, hReady.factorSpec, hReady.factorInvariant y hyEmit hyMem,
        (hyEmit _).trans hReady.registers.emitDegree, (hyEmit _).trans hReady.registers.emitAlphabet,
        (hyEmit _).trans hReady.registers.emitSummary, (hyEmit _).trans hReady.registers.emitBase,
        (hyTab _).trans hReady.registers.tabulateDegree, (hyTab _).trans hReady.registers.tabulateAlphabet,
        (hyTab _).trans hReady.registers.tabulateSummary, (hyTab _).trans hReady.registers.tabulateArray,
        (hyTab _).trans hReady.registers.tabulateFactor, (hyTab _).trans hReady.registers.tabulateOutput,
        (hyTab _).trans hReady.registers.tabulateScratch, (hyCopy _).trans hReady.registers.copyBase,
        (hyCopy _).trans hReady.registers.copyOffset⟩
  · have hId : x.set valid (x.regs valid) = x := Data.ext (Function.update_eq_self _ _) rfl
    have he : ExecWithin W (.op (.copy valid valid) : Code Basis.standard r) x x 1 := by
      simpa only [hId] using (ExecWithin.copy (B := Basis.standard) (w := W) (d := valid) (s := valid) (x := x))
    exact ⟨x, (he.branch_neg (h ∘ hCond.mp)).mono (by omega), leafCall, hUnused,
      fun ht => (h ht).elim⟩

/-- The preprocessing source body with the component provider between the
numeric region setup and the guarded inverse initialization. -/
def prepRegionSourceCode {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (valid : Fin r) (initialBank : Fin 48 → Fin r) (geometry : Code Basis.standard r)
    (reserve jStar level : ℕ) : Code Basis.standard r :=
  .seq (prepRegionReserveCode banks reserve) <|
  .seq (prepRegionSetupCode banks jStar level) <|
  .seq geometry (prepRegionInitializeCode valid (banks.leaf 30) initialBank (level + 1))

/-- Output of the component provider before array initialization. -/
def PrepRegionGeometryPost {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (valid : Fin r) (initialBank : Fin 48 → Fin r)
    (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs)
    (W n J header C d q μ evalCost depth time : ℕ) (table : Bits (C * 2 ^ (μ * d)))
    (origin : Data r) (slot : Fin C) (z : Data r) : Prop :=
  PrepLeafRegionCall banks.leaf W n J header C (2 ^ (μ * d)) table origin slot z ∧
    (z.regs valid ≠ 1 → prepLeafRegion table slot = fun _ => 0) ∧
    (z.regs valid = 1 → ∃ buf tables invariant,
      PrepRegionGeometryReady banks initialBank W d q μ
        (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
        (header + 1) (slot.val * 2 ^ (μ * d)) evalCost depth time buf tables oracle slots invariant z ∧
      tabulateResult tables = prepLeafRegion table slot)

set_option maxHeartbeats 700000 in
/-- The numeric setup and packed inverse initializer compose with the
validated component provider on the same leaf and region. -/
theorem prep_region_source_code_execWithin
    {r oracleRegs W n J jStar level header C reserve evalCost geometryTime initialTime : ℕ}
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
        ∃ z, ExecWithin W geometry a z geometryTime ∧
          PrepRegionGeometryPost banks valid initialBank oracle slots W n J header C d q μ
            evalCost (level + 1) initialTime table origin slot z) :
    let d := truncationBlocks (J - level * jStar) jStar
    let q := prepTerminalAlphabet jStar level
    let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
    ∃ y, ExecWithin W (prepRegionSourceCode banks valid initialBank geometry reserve jStar level)
        x y (geometryTime + initialTime + 23) ∧
      PrepRegionSourceReady banks valid oracle slots W n J header C d q μ evalCost table origin slot y := by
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
  obtain ⟨y, hy, hyReady⟩ := prep_region_initialize_code_execWithin hBank hzCall hzUnused hzUsed
  exact ⟨y, (ha.seq (hb.seq (hz.seq hy))).mono (by omega), hyReady⟩

/-- The remaining uniform provider prepares path geometry, validity, and
terminal scalar data. Array initialization and the packed table commit are
already fixed by the checked source and tabulation code. -/
def PrepRegionGeometryFor {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (scratch oracleRegs k n₀ reserve KGeometry KInitial evalCost : ℕ)
    (banks : PrepRegionBanks (32 + scratch) oracleRegs),
    banks.leaf = Fin.castAdd scratch ∧ Function.Injective (prepRegionSetupBank banks) ∧
    ∃ (valid : Fin (32 + scratch)) (initialBank : Fin 48 → Fin (32 + scratch))
      (geometry : Fin (t + 1) → Code Basis.standard (32 + scratch))
      (oracle : Fin (t + 1) → Code Basis.standard oracleRegs)
      (slots : RegionFactorOracleRegs oracleRegs),
    PrepRegionInitialBank banks valid initialBank ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (db : Bits n) (W : ℕ), logWidth k n ≤ W → 0 < W →
      let ℓ := serverLeafLevel t b
      let J := firstTreeStage n
      let C := 2 ^ componentBits J jStar (ℓ + 1)
      let d := truncationBlocks (J - ℓ * jStar) jStar
      let q := prepTerminalAlphabet jStar ℓ
      let μ := summaryLength jStar (2 ^ alphabetBits jStar ℓ)
      let R := prepLeafRegionLength J jStar ℓ
      let header := 3 + packedWordCount W n
      let H := header + 1 + packedWordCount W (C * R)
      let table := prepLeafTable cfg hn ht hJ b db
      let buf := prepRegionBuffers H (reserve * R) d q μ
      let origin : Data (32 + scratch) := .init (n :: b.val :: pack W db)
      Fits W J ∧ Fits W (C * R) ∧ Fits W (H + reserve * R + (q + 4) * R) ∧
        ∀ (slot : Fin C) (x a : Data (32 + scratch)),
          PrepLeafRegionCall banks.leaf W n J header C R table origin slot a →
          PrepRegionSetupResult banks d q μ (header + 1) (slot.val * R) buf x a →
          ∃ z, ExecWithin W (geometry b) a z (KGeometry * (d * R)) ∧
            PrepRegionGeometryPost banks valid initialBank (oracle b) slots W n J header C d q μ
              evalCost (ℓ + 1) (KInitial * (d * R)) table origin slot z

set_option maxHeartbeats 650000 in
/-- The numeric workspace initialization and the guarded inverse close the
uniform source computation given the component geometry provider. -/
theorem prep_region_sources_of_geometry {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t)
    (hGeometry : PrepRegionGeometryFor cfg ht) : PrepRegionSourcesFor cfg ht := by
  obtain ⟨scratch, oracleRegs, k, n₀, reserve, KGeometry, KInitial, evalCost, banks, hLeaf, hSetup,
    valid, initialBank, geometry, oracle, slots, hInitial, hGeometry⟩ := hGeometry
  refine ⟨scratch, oracleRegs, k, n₀, KGeometry + KInitial + 23, evalCost, banks, hLeaf, valid,
    fun b => prepRegionSourceCode banks valid initialBank (geometry b) reserve jStar (serverLeafLevel t b),
    oracle, slots, ?_⟩
  intro n hn₀ hn hJ b db W hWidth hW
  dsimp only
  intro slot x hCall
  let ℓ := serverLeafLevel t b
  let J := firstTreeStage n
  let C := 2 ^ componentBits J jStar (ℓ + 1)
  let d := truncationBlocks (J - ℓ * jStar) jStar
  let q := prepTerminalAlphabet jStar ℓ
  let R := prepLeafRegionLength J jStar ℓ
  let header := 3 + packedWordCount W n
  let H := header + 1 + packedWordCount W (C * R)
  obtain ⟨hJFit, hIndex, hFit, hLocal⟩ := hGeometry n hn₀ hn hJ b db W hWidth hW
  have hStage : (ℓ + 1) * jStar ≤ J := by
    have hDepth := server_leaf_depth cfg hn ht hJ b
    have hℓ := (leaf_depth_le_height (tree t) (leaves t b)).trans (tree_height_le t)
    rw [hDepth] at hℓ
    exact (Nat.mul_le_mul_right _ hℓ).trans hJ.le
  have hFitOutput : Fits W (header + 1 + (pack W (prepLeafPrefix (prepLeafTable cfg hn ht hJ b db) slot.val)).length) := by
    rw [length_pack hW]
    exact hFit.of_le ((Nat.le_add_right H _).trans (Nat.le_add_right _ _))
  have hDR : 1 ≤ d * R := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨y, hy, hPost⟩ := prep_region_source_code_execWithin hInitial hSetup hStage hJFit
    hCall hFit (hLocal slot x)
  refine ⟨hIndex, hFitOutput, y, hy.mono ?_, hPost⟩
  change KGeometry * (d * R) + KInitial * (d * R) + 23 ≤ (KGeometry + KInitial + 23) * (d * R)
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 23 hDR) _

private def initialSetupSources {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (descriptor : Fin r) : Fin 7 → Fin r :=
  ![descriptor, banks.tabulate TabulateReg.factorBase, banks.tabulate TabulateReg.outputBase,
    banks.leaf 18, banks.leaf 16, banks.leaf 30, banks.tabulate TabulateReg.arrayBase]

private def initialSetupDestinations {r : ℕ} (bank : Fin 48 → Fin r) : Fin 7 → Fin r :=
  ![bank 32, bank 33, bank 34, bank 35, bank 36, bank 37, bank 40]

private def initialSetupSizeCode {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (init : Fin 48 → Fin r) (wordBits : ℕ) : Code Basis.standard r :=
  .seq (.op (.const (init 38) wordBits)) <|
  .seq (.op (.bin .mul (init 38) (init 38) (banks.tabulate TabulateReg.degree)))
    (.op (.bin .shiftLeft (init 42) (init 37) (init 38)))

/-- Set up the packed inverse initializer after component decoding. The pair
and parent buffers reuse the space later used for the factors and temporary
tabulation, and both lie after the initial array. -/
def prepRegionInitialSetupCode {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (init : Fin 48 → Fin r) (descriptor : Fin r) (wordBits : ℕ) : Code Basis.standard r :=
  .seq (copyBank (initialSetupSources banks descriptor) (initialSetupDestinations init) (banks.leaf 30))
    (initialSetupSizeCode banks init wordBits)

/-- Input registers of the guarded inverse array initializer. -/
structure PrepRegionInitialSetupResult {r : ℕ} (init : Fin 48 → Fin r)
    (descriptor pairs parent dbBase n arrayBase N : ℕ) (x y : Data r) : Prop where
  descriptorBase : y.regs (init 32) = descriptor
  pairScratch : y.regs (init 33) = pairs
  parentScratch : y.regs (init 34) = parent
  databaseBase : y.regs (init 35) = dbBase
  databaseLength : y.regs (init 36) = n
  one : y.regs (init 37) = 1
  array : y.regs (init 40) = arrayBase
  size : y.regs (init 42) = N
  registerFrame : ∀ i, (∀ j, init j ≠ i) → y.regs i = x.regs i
  memory : y.mem = x.mem

private theorem initial_setup_size_exec {r oracleRegs W d wordBits : ℕ}
    (banks : PrepRegionBanks r oracleRegs) {init : Fin 48 → Fin r} {valid : Fin r}
    (hBanks : PrepRegionInitialBank banks valid init) {x : Data r}
    (hd : 1 ≤ d) (hOne : x.regs (init 37) = 1) (hDegree : x.regs (banks.tabulate TabulateReg.degree) = d)
    (hFit : Fits W (2 ^ (wordBits * d))) :
    ∃ y, Exec W (initialSetupSizeCode banks init wordBits) x y 3 ∧
      y.regs (init 42) = 2 ^ (wordBits * d) ∧ y.mem = x.mem ∧
      ∀ i, i ≠ init 38 → i ≠ init 42 → y.regs i = x.regs i := by
  have hExp : Fits W (wordBits * d) := hFit.of_le Nat.lt_two_pow_self.le
  have hBits : Fits W wordBits := hExp.of_le (Nat.le_mul_of_pos_right _ hd)
  have hResult : Fits W (1 <<< (wordBits * d)) := by rw [Nat.shiftLeft_eq, one_mul]; exact hFit
  have hTa : banks.tabulate TabulateReg.degree ≠ init 38 :=
    (hBanks.tabulateSeparate 38 TabulateReg.degree).symm
  have hOneNe : init 37 ≠ init 38 := fun he => (by decide : (37 : Fin 48) ≠ 38) (hBanks.injective he)
  unfold initialSetupSizeCode
  wram_exec (disch := assumption) [hBanks.injective, hTa, hOneNe, hOne, hDegree]
  refine ⟨?_, rfl, ?_⟩
  · wram_simp [hOneNe, hOne, Nat.shiftLeft_eq, one_mul]
  · intro i h38 h42
    wram_simp [h38, h42]

set_option maxHeartbeats 550000 in
/-- Fit the inverse lookup argument bank and its packed output size in eleven steps. -/
theorem prep_region_initial_setup_code_execWithin
    {r oracleRegs W d wordBits : ℕ} {banks : PrepRegionBanks r oracleRegs}
    {init : Fin 48 → Fin r} {valid descriptor : Fin r} {x : Data r}
    (hBanks : PrepRegionInitialBank banks valid init) (hDescriptor : ∀ j, descriptor ≠ init j)
    (hd : 1 ≤ d) (hOne : x.regs (banks.leaf 30) = 1)
    (hDegree : x.regs (banks.tabulate TabulateReg.degree) = d)
    (hFit : Fits W (2 ^ (wordBits * d))) :
    ∃ y, ExecWithin W (prepRegionInitialSetupCode banks init descriptor wordBits) x y 11 ∧
      PrepRegionInitialSetupResult init (x.regs descriptor)
        (x.regs (banks.tabulate TabulateReg.factorBase)) (x.regs (banks.tabulate TabulateReg.outputBase))
        (x.regs (banks.leaf 18)) (x.regs (banks.leaf 16))
        (x.regs (banks.tabulate TabulateReg.arrayBase)) (2 ^ (wordBits * d)) x y := by
  have hInit := hBanks.injective
  have hDests : Function.Injective (initialSetupDestinations init) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [initialSetupDestinations, hInit.eq_iff] at h ⊢
  have hTabSeparate (i j) : banks.tabulate j ≠ init i := (hBanks.tabulateSeparate i j).symm
  have hLeafSeparate (i j) : banks.leaf j ≠ init i := (hBanks.leafSeparate i j).symm
  have hSeparate : ∀ i j, initialSetupSources banks descriptor i ≠ initialSetupDestinations init j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [initialSetupSources, initialSetupDestinations, hDescriptor, hTabSeparate, hLeafSeparate]
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_exec (B := Basis.standard)
    (initialSetupSources banks descriptor) (initialSetupDestinations init) (banks.leaf 30)
      hDests hSeparate W x
  have haOne : a.regs (init 37) = 1 := (haCopy 5).trans hOne
  have haDegree : a.regs (banks.tabulate TabulateReg.degree) = d := by
    rw [haFrame]
    · exact hDegree
    · intro i
      fin_cases i <;> simp [initialSetupDestinations, hBanks.tabulateSeparate]
  obtain ⟨y, hy, hySize, hyMem, hyFrame⟩ := initial_setup_size_exec banks hBanks hd haOne haDegree hFit
  refine ⟨y, ha.seq hy.within, ?_⟩
  have keep (i : Fin 48) (h38 : i ≠ 38) (h42 : i ≠ 42) :
      y.regs (init i) = a.regs (init i) := hyFrame _ (fun h => h38 (hInit h)) (fun h => h42 (hInit h))
  refine ⟨(keep 32 (by decide) (by decide)).trans (haCopy 0),
    (keep 33 (by decide) (by decide)).trans (haCopy 1),
    (keep 34 (by decide) (by decide)).trans (haCopy 2),
    (keep 35 (by decide) (by decide)).trans (haCopy 3),
    (keep 36 (by decide) (by decide)).trans (haCopy 4),
    (keep 37 (by decide) (by decide)).trans haOne,
    (keep 40 (by decide) (by decide)).trans (haCopy 6), hySize, ?_, hyMem.trans haMem⟩
  intro i hi
  rw [hyFrame _ (hi 38).symm (hi 42).symm, haFrame]
  intro j
  fin_cases j <;> exact hi _

/-- A width multiplier for the table buffers and the fixed-size reservation for
component decoding. Additional geometry arithmetic can use a larger multiplier. -/
def prepRegionSourceWidth (jStar level reserve : ℕ) : ℕ :=
  max 2 (storageWidth jStar level) + (reserve + prepTerminalAlphabet jStar level + 6)

/-- Fit the complete packed output and the region workspace at every admitted width. -/
theorem prep_region_source_addresses_fit {W n jStar level reserve : ℕ} (hn : 2 ≤ n)
    (hW : logWidth (prepRegionSourceWidth jStar level reserve) n ≤ W) :
    let J := firstTreeStage n
    let C := 2 ^ componentBits J jStar (level + 1)
    let R := prepLeafRegionLength J jStar level
    let H := 3 + packedWordCount W n + 1 + packedWordCount W (C * R)
    Fits W J ∧ Fits W (C * R) ∧
      Fits W (H + reserve * R + (prepTerminalAlphabet jStar level + 4) * R) := by
  dsimp only
  let J := firstTreeStage n
  let C := 2 ^ componentBits J jStar (level + 1)
  let R := prepLeafRegionLength J jStar level
  let D := C * R
  let H := 3 + packedWordCount W n + 1 + packedWordCount W D
  let k := max 2 (storageWidth jStar level)
  let q := prepTerminalAlphabet jStar level
  let c := reserve + q + 6
  let V := logWidth k n
  have hBaseW : logWidth k n ≤ W := (logWidth_mono (Nat.le_add_right k c) le_rfl).trans hW
  have hk : 2 ≤ k := le_max_left ..
  have hV : V + c ≤ W := by
    apply le_trans _ hW
    change k * (Nat.log 2 n + 1) + c ≤ (k + c) * (Nat.log 2 n + 1)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  have hVpos : 0 < V := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hWpos : 0 < W := hVpos.trans_le ((Nat.le_add_right _ _).trans hV)
  have hD : D = 2 ^ storageBits J jStar level := prep_leaf_regions_mul ..
  have hDfit : Fits V D := by
    rw [hD]
    exact stored_length_fits hn (logWidth_mono (le_max_right ..) le_rfl)
  have hJle : J ≤ n := by
    rw [show J = firstTreeStage n from rfl, TwoClient.first_tree_stage_eq_log_clog hn]
    exact (Nat.log_le_self ..).trans (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  have hJfit : Fits W J := fits_of_le_of_log_width (by omega : 1 ≤ k) hBaseW hJle
  refine ⟨hJfit, hDfit.mono hBaseW, ?_⟩
  have hNfit : Fits V (n + 4) := by
    apply fits_of_lt_succ_pow (logWidth_mono hk le_rfl)
    nlinarith
  have hR : R ≤ D := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hCoeff : reserve + q + 5 + 1 = c := rfl
  have hPackedN := packed_word_count_le hWpos n
  have hPackedD := packed_word_count_le hWpos D
  have hSize : H + reserve * R + (q + 4) * R ≤ n + 4 + (reserve + q + 5) * D := by
    have hBound := Nat.mul_le_mul_left (reserve + q + 4) hR
    dsimp [H]
    simp only [Nat.add_mul] at hBound ⊢
    omega
  have hPart : n + 4 + (reserve + q + 5) * D < c * 2 ^ V := by
    calc
      _ < 2 ^ V + (reserve + q + 5) * 2 ^ V :=
        Nat.add_lt_add hNfit (Nat.mul_lt_mul_of_pos_left hDfit (by omega))
      _ = _ := by rw [← hCoeff]; ring
  change Fits W (H + reserve * R + (q + 4) * R)
  refine (show Fits (V + c) _ from ?_).mono hV
  unfold Fits
  rw [pow_add, mul_comm (2 ^ V)]
  exact (hSize.trans_lt hPart).trans_le (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

/-- The terminal factor oracle for a fixed encoded alphabet is independent of the database size. -/
noncomputable def canonicalPrepTerminalOracle (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) {jStar : ℕ} (hStar : 1 ≤ jStar) (letterBits : ℕ) :
    Code Basis.standard 18 :=
  let letter := Equiv.refl (Fin (2 ^ letterBits))
  prepTerminalFactorOracle ((configuration tower trunc hStar).summaryLayout letter)
    (childLetterCoord letter)

theorem canonical_prep_terminal_oracle_eq {Alphabet : Type} [Fintype Alphabet]
    {jStar letterBits : ℕ} (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (letter : Alphabet ≃ Fin (2 ^ letterBits)) :
    canonicalPrepTerminalOracle tower trunc hStar letterBits =
      prepTerminalFactorOracle ((configuration tower trunc hStar).summaryLayout letter) (childLetterCoord letter) := by
  unfold canonicalPrepTerminalOracle prepTerminalFactorOracle
  dsimp only
  rw [terminalFactorCode_relabel tower trunc hStar (Equiv.refl (Fin (2 ^ letterBits))) letter]

/-- Retained terminal masks and scalar rows give the exact factor emitter
invariant across packed inverse initialization. -/
theorem prep_region_geometry_ready_of_terminal_rows
    {r W d jStar wordBits outEnd dstBase dstOffset depth time masksBase scalarsBase : ℕ}
    {Alphabet : Type} [Fintype Alphabet] {banks : PrepRegionBanks r 18}
    {initialBank : Fin 48 → Fin r} {buf : PrepRegionBuffers} {x : Data r}
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (A : Bits ((2 ^ wordBits) ^ d)) (masks : Fin d → Finset (Fin (lagrangeWidth jStar)))
    (ζ : Fin d → StageField jStar)
    (hReady : PrepRegionSetupResult banks d (2 ^ wordBits) (summaryLength jStar (Fintype.card Alphabet))
      dstBase dstOffset buf x x)
    (hBounds : PrepRegionBufferBounds W d (2 ^ wordBits)
      (summaryLength jStar (Fintype.card Alphabet)) outEnd buf A)
    (hOut : outEnd ≤ buf.arrayBase)
    (hMasks : masksBase + d ≤ buf.arrayBase) (hScalars : scalarsBase + d ≤ buf.arrayBase)
    (hMasksFactor : masksBase + d ≤ buf.factorBase) (hScalarsFactor : scalarsBase + d ≤ buf.factorBase)
    (hSeparate : DisjointWords buf.evaluatorScratch buf.evaluatorWords buf.factorBase
      (d * tableWords W (2 ^ summaryLength jStar (Fintype.card Alphabet) * 2 ^ wordBits)))
    (hWidth : stageFieldDegree jStar < W)
    (hKey : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits))
    (hMemo : PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ
      ((x.comap banks.emit).comap (regionFactorOracleBank 18)))
    (hArray : ∃ y, ExecWithin W (inverseInitialArrayCode depth) (x.comap initialBank) y time ∧
      PackedTableAt W y buf.arrayBase A ∧ ∀ a < buf.arrayBase, y.mem a = x.mem a) :
    PrepRegionGeometryReady banks initialBank W d (2 ^ wordBits)
      (summaryLength jStar (Fintype.card Alphabet)) outEnd dstBase dstOffset
      (terminalFactorTime jStar (Fintype.card Alphabet) wordBits + 5) depth time buf
      (A, prepTerminalFactors layout wordCode masks ζ)
      (prepTerminalFactorOracle layout wordCode) prepTerminalFactorSlots
      (PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ) x := by
  have hm := hBounds.arrayEndFits.of_le (hMasks.trans (Nat.le_add_right ..))
  have hs := hBounds.arrayEndFits.of_le (hScalars.trans (Nat.le_add_right ..))
  have hSpec := prep_terminal_factor_spec layout wordCode masks ζ hWidth hKey hm hs
    hMasksFactor hScalarsFactor hBounds.factorBitsFit hBounds.factorEndFits
  refine ⟨hReady, hBounds, hOut, ?_, ?_, hArray⟩
  · refine ⟨hSpec.width_pos, hSpec.alphabet_pos, hSpec.degree_fits, hSpec.table_bits_fit,
      hSpec.output_end_fits, hSeparate, ?_, hSpec.output_store⟩
    intro z ν h σ hz
    obtain ⟨y, steps, hy, ht, hVal, hInvariant, hFrame⟩ := hSpec.oracle_exec z ν h σ hz
    exact ⟨y, steps, hy, ht, hVal, hInvariant, fun a _ => hFrame a (Or.inr (Nat.zero_le a))⟩
  · intro y hRegs hMem
    refine ⟨(hRegs _).trans hMemo.masksReg, (hRegs _).trans hMemo.scalarsReg, ?_, ?_⟩
    · intro ν
      exact (hMem _ ((Nat.add_lt_add_left ν.isLt _).trans_le hMasks)).trans (hMemo.masksMem ν)
    · intro ν
      exact (hMem _ ((Nat.add_lt_add_left ν.isLt _).trans_le hScalars)).trans (hMemo.scalarsMem ν)

open Classical in
/-- The actual fiber array and unconditional terminal factors tabulate to
the occupied region of the canonical scheme. -/
theorem prep_leaf_region_eq_terminal_factors {n t jStar j : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (h : jStar < j)
    (hServer : serverAt (scheme cfg n t hn ht hJ) b = u.leaf cfg h) (db : Bits n)
    (slot : Fin (2 ^ componentBits (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (hSlot : Fin.cast (component_count_eq_two_pow ..).symm slot = (u.leafLayout cfg h).componentCoord (κ, p))
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (hζ : ∀ ν v, (cfg.stage j h).data.functional p.1 ν v = stageProjection jStar (ζ ν * v))
    (i : Fin (prepLeafRegionLength (firstTreeStage n) jStar (serverLeafLevel t b))) :
    let hR := (prep_leaf_region_length_eq u).trans (congrArg (2 ^ ·) (Nat.mul_comm _ _))
    let letter := childLetterCoord u.letterCoord
    let array := (regionTables (u.summaries cfg h) p
      (padArray u.arity_le u.diamond (u.task.arrays db κ)) letter leafSummaryCode).1
    let factors := prepTerminalFactors (cfg.summaryLayout u.letterCoord) letter
      ((cfg.stage j h).labels.path p.1).terminalAnswerSet ζ
    tabulateResult (array, factors) (Fin.cast hR i) =
      prepLeafRegion (prepLeafTable cfg hn ht hJ b db) slot i := by
  dsimp only
  rw [prep_leaf_table_region_used cfg hn ht hJ b u h hServer db slot κ p hSlot i]
  let : Nonempty u.Alphabet := ⟨u.diamond⟩
  exact prep_terminal_factors_tabulate (cfg.stage j h).data (cfg.summaryLayout u.letterCoord)
    (childLetterCoord u.letterCoord) p (padArray u.arity_le u.diamond (u.task.arrays db κ)) ζ hζ _


open Cslib.WordRAM DesignPIR.WordRAM Tables RamKit TreeBuild TreeMain

open Classical in
/-- An initialized inverse bank with canonical descriptor and terminal position rows
produces the packed region array within the per-region preprocessing budget. -/
theorem prep_canonical_inverse_exec
    {n jStar level j r W arrayBase : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n (firstTreeStage n) jStar level j} (hu : CanonicalTaskAncestry cfg u)
    (hj : jStar < j) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (db : Bits n) {x : Data 48}
    (hn : 2 ≤ n) (hW : 0 < W) (hLevel : level < r)
    (hStage : r * jStar ≤ firstTreeStage n) (hWidth : logWidth (2 ^ (r + 1)) n ≤ W)
    (hOne : x.regs 37 = 1) (hBase : x.regs 40 = arrayBase)
    (hLen : x.regs 36 = n) (hFitN : Fits W n)
    (hDB : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hDBEnd : x.regs 35 + (pack W db).length ≤ arrayBase)
    (hSize : x.regs 42 = prepTerminalAlphabet jStar level ^ truncationBlocks j jStar)
    (hArrayEnd : Fits W (arrayBase + prepLeafRegionLength (firstTreeStage n) jStar level))
    (hPair : arrayBase + prepLeafRegionLength (firstTreeStage n) jStar level ≤ x.regs 33)
    (hParent : x.regs 33 + 4 * lagrangeWidth (firstTreeStage n) ≤ x.regs 34)
    (hRecordsEnd : Fits W (x.regs 34 + lagrangeWidth (firstTreeStage n)))
    (hRows : ∀ (i : Fin (level + 1)) {j'}
      (v : TaskAt n (firstTreeStage n) jStar i.val j') (h : jStar < j')
      (pair : TabulationPair v.Alphabet (cfg.stage j' h).labels),
      CanonicalTaskAncestry cfg v →
      componentPairDigit (firstTreeStage n) jStar (level + 1) ((u.child cfg hj).componentCoord (κ, p)).val i =
        (cfg.pairCoord h v.letterCoord pair).val →
      x.regs 32 + 6 * i.val + 5 < arrayBase ∧
      (geometry i.val).1 + truncationBlocks j' jStar * lagrangeWidth jStar ≤ arrayBase ∧
      Block.HoldsList (x.regs 32 + 6 * i.val)
        (inverseTaskDescriptor v cfg h pair (geometry i.val).1).words x.mem ∧
      (∀ a < truncationBlocks j' jStar * lagrangeWidth jStar,
        x.mem ((geometry i.val).1 + a) = (geometry i.val).2 a) ∧
      ∀ (ν : Fin (truncationBlocks j' jStar)) (k : Fin (lagrangeWidth jStar)),
        (geometry i.val).2 (ν.val * lagrangeWidth jStar + k.val) =
          (((cfg.stage j' h).labels.path pair.1).terminalEmbedding ν k).val) :
    let d := truncationBlocks j jStar
    let R := prepLeafRegionLength (firstTreeStage n) jStar level
    let K := (level + 1) * (80 * 2 ^ (r * jStar + 1) + 58) + 49
    let tables := regionTables (u.summaries cfg hj) p (padArray u.arity_le u.diamond (u.task.arrays db κ))
      (childLetterCoord u.letterCoord) leafSummaryCode
    ∃ y, ExecWithin W (inverseInitialArrayCode (level + 1)) x y (K * (d * R)) ∧
      PackedTableAt W y arrayBase tables.1 ∧ ∀ a < arrayBase, y.mem a = x.mem a := by
  dsimp only
  let J := firstTreeStage n
  let d := truncationBlocks j jStar
  let R := prepLeafRegionLength J jStar level
  let N := prepTerminalAlphabet jStar level ^ d
  let K := 80 * 2 ^ (r * jStar + 1) + 56
  let T := K * 2 ^ (J - r * jStar)
  have hReady : InversePathReady W T arrayBase geometry (x.comap inverseInitialBank)
      (u.child cfg hj).path (κ, p) := by
    apply (CanonicalTaskAncestry.child hj hu).inverse_path_ready (κ, p) geometry
    intro i j' v h pair hv hDigit
    obtain ⟨hDesc, hGeo, hRow, hMem, hEmbed⟩ := hRows i v h pair hv hDigit
    have hStage' : j' ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
    have hRecord : lagrangeWidth j' ≤ lagrangeWidth (firstTreeStage n) := by
      unfold lagrangeWidth
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hStage' 1)) 1
    have hCount := inverse_terminal_count_le_width h.le
    have hPair' : x.regs 33 + 2 * (truncationBlocks j' jStar * lagrangeWidth jStar + lagrangeWidth j') ≤
        x.regs 34 := by omega
    obtain ⟨hCall, hChild⟩ := inverse_task_descriptor_before_scratch (x := x.comap inverseInitialBank) v cfg h pair (geometry i.val).2 hn
      (i.isLt.trans_le hLevel) hStage hWidth hOne (by omega : arrayBase ≤ x.regs 33)
      hDesc hGeo hPair' (hRecordsEnd.of_le (Nat.add_le_add_left hRecord _)) hRow hMem
    exact ⟨hCall, hChild, hEmbed⟩
  have hN : N ≤ R := by
    unfold N prepTerminalAlphabet R prepLeafRegionLength
    rw [← pow_mul, ← u.stage_eq]
    exact Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_right d (inverse_terminal_alphabet_bits_le_summary jStar (alphabetBits jStar level)))
  have hArray : packedWordCount W N ≤ prepLeafRegionLength (firstTreeStage n) jStar level :=
    (packed_word_count_le hW N).trans hN
  have hSize' : x.regs 42 = (2 ^ (depirLevelBounds J jStar (level + 1)).alphabetLog) ^ d := by
    rw [hSize, prepTerminalAlphabet, alphabet_bits_eq]
    change (2 ^ (lagrangeWidth jStar ^ level * lagrangeWidth jStar)) ^ d =
      (2 ^ (lagrangeWidth jStar ^ (level + 1))) ^ d
    rw [pow_succ]
  have hFitSize : Fits W (x.regs 42) := by
    rw [hSize]
    exact hArrayEnd.of_le (hN.trans (Nat.le_add_left R arrayBase))
  have hFitEnd : Fits W (arrayBase + packedWordCount W (x.regs 42)) := by
    rw [hSize]
    exact hArrayEnd.of_le (Nat.add_le_add_left hArray _)
  have hScratch : arrayBase + packedWordCount W (x.regs 42) ≤ x.regs 33 ∧
      arrayBase + packedWordCount W (x.regs 42) ≤ x.regs 34 := by
    rw [hSize]
    exact ⟨(Nat.add_le_add_left hArray _).trans hPair,
      (Nat.add_le_add_left hArray _).trans (by omega)⟩
  obtain ⟨y, hy, hyArray, _, hyFrame⟩ := inverse_initial_array_code_exec_task_region u cfg hj hu.inverse κ p
    geometry db hW hOne hBase hLen hFitN hReady hDB hDBEnd hSize' hFitSize hFitEnd hScratch
  refine ⟨y, hy.mono ?_, hyArray, hyFrame.2⟩
  have hD : 2 ^ (J - r * jStar) ≤ d := by
    unfold d truncationBlocks
    have he : (level + 1) * jStar = level * jStar + jStar := by rw [Nat.add_mul, Nat.one_mul]
    rw [u.stage_eq, Nat.sub_sub, ← he]
    exact Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left (Nat.mul_le_mul_right jStar hLevel) J)
  rw [hSize]
  exact inverse_initial_time_le (W := W) (depth := level + 1) hW hN (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) (Nat.mul_le_mul_left K hD)

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries TreeBuild TwoServers


/-- Supply the packed path decoder from a six-word component row. The selected
row and candidate, stack, geometry, ancestry and header addresses are in
registers 104 through 109. The preorder starts immediately after the candidate. -/
def prepComponentRowSetupCode (jStar : ℕ) : Code Basis.standard 128 :=
  .seq (.op (.load 111 104)) <|
  .seq (.op (.const 115 1)) <|
  .seq (.op (.bin .add 116 104 115)) <|
  .seq (.op (.load 112 116)) <|
  .seq (.op (.const 116 4)) <|
  .seq (.op (.bin .add 116 104 116)) <|
  .seq (.op (.load 117 116)) <|
  .seq (.op (.bin .add 116 116 115)) <|
  .seq (.op (.load 113 116)) <|
  .seq (.op (.copy 86 106)) <|
  .seq (.op (.const 87 jStar)) <|
  .seq (.op (.bin .sub 88 111 87)) <|
  .seq (.op (.copy 89 105)) <|
  .seq (.op (.const 90 0)) <|
  .seq (.op (.bin .add 91 105 115)) <|
  .seq (.op (.copy 96 107)) <|
  .seq (.op (.copy 97 108)) <|
  .seq (.op (.copy 99 109)) <|
  .seq (.op (.bin .add 114 111 115)) <|
  .seq (.op (.bin .shiftLeft 114 115 114)) <|
  .seq (.op (.bin .sub 114 114 115))
    (.op (.store 105 117))

/-- The row setup supplies both the path parser and the subsequent shared-word check. -/
structure PrepComponentRowSetup (jStar j letterBits path shared : ℕ) (x y : Data 128) : Prop where
  stack : y.regs 86 = x.regs 106
  cutoff : y.regs 87 = jStar
  depth : y.regs 88 = j - jStar
  packed : y.regs 89 = x.regs 105
  cursor : y.regs 90 = 0
  preorder : y.regs 91 = x.regs 105 + 1
  geometry : y.regs 96 = x.regs 107
  ancestry : y.regs 97 = x.regs 108
  header : y.regs 99 = x.regs 109
  letter : y.regs 112 = letterBits
  sharedWord : y.regs 113 = shared
  recordWidth : y.regs 114 = lagrangeWidth j
  one : y.regs 115 = 1
  pathWord : y.regs 117 = path

private theorem prep_row_op_execBoundedExact {W L : ℕ} {op : Op Basis.standard 128} {x y : Data 128}
    (hBound : op.BoundedAccess L x) (h : Exec W (.op op) x y 1) :
    ExecBoundedExact W L (.op op) x y 1 := by
  cases h with
  | op hEval => exact .op hBound hEval

set_option maxHeartbeats 1600000 in
/-- Copy the upper path digit to its packed slot and calculate its logical dimensions. -/
theorem prep_component_row_setup_execBoundedExact {W L jStar j letterBits path shared : ℕ} {x : Data 128}
    (hStage : x.mem (x.regs 104) = j)
    (hLetter : x.mem (x.regs 104 + 1) = letterBits)
    (hPath : x.mem (x.regs 104 + 4) = path)
    (hShared : x.mem (x.regs 104 + 5) = shared)
    (hj : jStar ≤ j) (hWidth : lagrangeWidth j < W)
    (hBuffers : Fits W (x.regs 104 + 5)) (hPre : Fits W (x.regs 105 + 1))
    (hRowBelow : x.regs 104 + 5 < L) (hCandidateBelow : x.regs 105 < L) :
    ∃ y, ExecBoundedExact W L (prepComponentRowSetupCode jStar) x y 22 ∧
      PrepComponentRowSetup jStar j letterBits path shared x y ∧
      y.mem = Function.update x.mem (x.regs 105) path := by
  have hW : 0 < W := Nat.zero_lt_of_lt hWidth
  have hOne := fits_one hW.ne'
  have hWidthFit : Fits W (lagrangeWidth j) := hWidth.trans Nat.lt_two_pow_self
  have hPowFit : Fits W (2 ^ (j + 1)) := by
    apply Nat.pow_lt_pow_right one_lt_two
    have hp : j + 1 ≤ lagrangeWidth j := by
      unfold lagrangeWidth
      have h := Nat.lt_two_pow_self (n := j + 1)
      omega
    exact hp.trans_lt hWidth
  have hStageFit : Fits W (j + 1) := hPowFit.of_le Nat.lt_two_pow_self.le
  have hJF := hStageFit.of_le (Nat.le_add_right j 1)
  have hCut := hJF.of_le hj
  have hDepth := hJF.of_le (Nat.sub_le j jStar)
  have hFour : Fits W 4 := hBuffers.of_le (by omega)
  have hAddr1 : Fits W (x.regs 104 + 1) := hBuffers.of_le (by omega)
  have hAddr4 : Fits W (x.regs 104 + 4) := hBuffers.of_le (by omega)
  have hAddr5 : Fits W (x.regs 104 + 4 + 1) := hBuffers
  have hWidth' : Fits W (2 ^ (j + 1) - 1) := hWidthFit
  have hEq : x.regs 104 + 4 + 1 = x.regs 104 + 5 := by omega
  unfold prepComponentRowSetupCode
  refine ⟨?_, ?run, ?post⟩
  case run =>
    refine (ExecBoundedExact.seq (y := ?mid1) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid2) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid3) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid4) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid5) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid6) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid7) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid8) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid9) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid10) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid11) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid12) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid13) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid14) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid15) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid16) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid17) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid18) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid19) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid20) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid21) (prep_row_op_execBoundedExact ?_ ?_)
      (prep_row_op_execBoundedExact ?_ ?_))))))))))))))))))))))
    all_goals try exact True.intro
    all_goals try
      wram_exec (disch := assumption) [hStage, hLetter, hPath, hShared, Nat.shiftLeft_eq, Nat.one_mul, hEq]
      rfl
    all_goals
      simp only [Op.BoundedAccess]
      try wram_simp [hEq]
      omega
  case post =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

set_option maxHeartbeats 800000 in
/-- Copy the upper path digit to its packed slot and calculate its logical dimensions. -/
theorem prep_component_row_setup_exec {W jStar j letterBits path shared : ℕ} {x : Data 128}
    (hStage : x.mem (x.regs 104) = j)
    (hLetter : x.mem (x.regs 104 + 1) = letterBits)
    (hPath : x.mem (x.regs 104 + 4) = path)
    (hShared : x.mem (x.regs 104 + 5) = shared)
    (hj : jStar ≤ j) (hWidth : lagrangeWidth j < W)
    (hBuffers : Fits W (x.regs 104 + 5)) (hPre : Fits W (x.regs 105 + 1)) :
    ∃ y, Exec W (prepComponentRowSetupCode jStar) x y 22 ∧
      PrepComponentRowSetup jStar j letterBits path shared x y ∧
      y.mem = Function.update x.mem (x.regs 105) path := by
  let L := max (x.regs 104 + 6) (x.regs 105 + 1)
  have hRow : x.regs 104 + 5 < L := (Nat.lt_succ_self _).trans_le (le_max_left ..)
  have hCandidate : x.regs 105 < L := (Nat.lt_succ_self _).trans_le (le_max_right ..)
  obtain ⟨y, hy, hSetup, hMem⟩ := prep_component_row_setup_execBoundedExact hStage hLetter hPath hShared hj
    hWidth hBuffers hPre hRow hCandidate
  exact ⟨y, hy.toExec, hSetup, hMem⟩

open Cslib.WordRAM TreeBuild Summaries

/-- Every component digit lies in its own padded pair range, independently of
whether the full slot belongs to the canonical component layout. -/
theorem component_pair_digit_lt (J jStar count slot : ℕ) (i : Fin count) :
    componentPairDigit J jStar count slot i < componentPairRadix J jStar i.val := by
  induction count generalizing slot with
  | zero => exact i.elim0
  | succ count ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [componentPairDigit_last]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · rw [componentPairDigit_castSucc]
      exact ih _ _

/-- The padded pair radix at any earlier level fits the full component index. -/
theorem component_pair_radix_le (J jStar count : ℕ) (i : Fin count) :
    componentPairRadix J jStar i.val ≤ 2 ^ componentBits J jStar count := by
  induction count with
  | zero => exact i.elim0
  | succ count ih =>
    rw [component_pow_succ]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    · exact (ih k).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

/-- The frozen, unpadded path width fits at every ancestor of a fitted slot. -/
theorem prep_component_path_width {J jStar count stage W : ℕ} (i : Fin count)
    (hStage : stage = J - i.val * jStar) (hCutoff : 1 ≤ jStar)
    (hFit : Fits W (2 ^ componentBits J jStar count)) : pathCodeLength stage jStar < W := by
  have hr := (component_pair_radix_le J jStar count i).trans_lt hFit
  have he : pathCodeLength stage jStar ≤ pairBits jStar i.val * truncationBlocks stage jStar := by
    have hT : 440 ≤ truncationConstant jStar := by
      unfold truncationConstant
      nlinarith
    have hSmall : truncationConstant jStar / 5 + 6 ≤ truncationConstant jStar := by omega
    exact (pathCodeLength_le stage jStar).trans
      (Nat.mul_le_mul_right _ (hSmall.trans (Nat.le_add_right _ _)))
  refine (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp ?_
  apply (Nat.pow_le_pow_right two_pos he).trans_lt
  rwa [hStage]

open Cslib.WordRAM

private abbrev prepPaddingBank : Fin 10 → Fin 128 := Fin.natAdd 118

private def prepPaddingArgs : Code Basis.standard 128 :=
  .seq (.op (.copy 118 6)) <|
  .seq (.op (.copy 119 114)) <|
  .seq (.op (.copy 120 113))
    (.op (.copy 121 112))

private def prepCheckShared : Code Basis.standard 128 :=
  .seq prepPaddingArgs <|
  .seq (componentSharedPaddingCode.rename prepPaddingBank) (.op (.copy 94 122))

private def prepCheckPathPadding : Code Basis.standard 128 :=
  .seq (.seq (.op (.const 118 0)) (.op (.bin .shiftRight 116 117 90))) <|
  .branch (.eq 116 118) prepCheckShared (.op (.const 94 0))

/-- After a successful path decode, check the unused high bits of both padded
fields. Preserve the decoder's zero flag on a rejected path. -/
def prepComponentValidityCode : Code Basis.standard 128 :=
  .branch (.eq 94 115) prepCheckPathPadding (.op (.const 94 0))

private theorem prepCheckShared_exec {W L : ℕ} {x : Data 128} (hW : 0 < W)
    (hMask : Fits W (x.regs 6)) (hWidth : Fits W (x.regs 114))
    (hShared : Fits W (x.regs 113)) (hShift : Fits W (x.regs 112 * x.regs 114)) :
    ∃ y, ExecWithin W prepCheckShared x y (6 * x.regs 114 + 16) ∧ y.mem = x.mem ∧
      (y.regs 94 = 1 ↔ x.regs 113 < 2 ^ (x.regs 112 * sharedRank (x.regs 6) (x.regs 114))) := by
  obtain ⟨a, ha, ha0, ha1, ha2, ha3, haMem⟩ :
      ∃ a, Exec W prepPaddingArgs x a 4 ∧ a.regs 118 = x.regs 6 ∧ a.regs 119 = x.regs 114 ∧
        a.regs 120 = x.regs 113 ∧ a.regs 121 = x.regs 112 ∧ a.mem = x.mem := by
    unfold prepPaddingArgs
    wram_exec []
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h0 : (a.comap prepPaddingBank).regs 0 = x.regs 6 := ha0
  have h1 : (a.comap prepPaddingBank).regs 1 = x.regs 114 := ha1
  have h2 : (a.comap prepPaddingBank).regs 2 = x.regs 113 := ha2
  have h3 : (a.comap prepPaddingBank).regs 3 = x.regs 112 := ha3
  have hCall := component_shared_padding_code_execBounded (L := L) hW (h0.symm ▸ hMask)
    (h1.symm ▸ hWidth) (h2.symm ▸ hShared)
    (by rw [h3, h1]; exact hShift)
  rw [h0, h1, h2, h3] at hCall
  obtain ⟨t, ht, htValid, htMem⟩ : ∃ t,
      ExecWithin W componentSharedPaddingCode (a.comap prepPaddingBank) t (6 * x.regs 114 + 11) ∧
        (t.regs 4 = 1 ↔ x.regs 113 < 2 ^ (x.regs 112 * sharedRank (x.regs 6) (x.regs 114))) ∧ t.mem = a.mem := by
    obtain ⟨t, ht, _, hVal, _, _, hm⟩ := hCall
    exact ⟨t, ht.toExecWithin, hVal, hm⟩
  obtain ⟨b, hb, ⟨hbValid, hbMem⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 10 118)
    (Q := fun u => (u.regs 4 = 1 ↔ x.regs 113 < 2 ^ (x.regs 112 * sharedRank (x.regs 6) (x.regs 114))) ∧
      u.mem = a.mem) (x := a) ⟨t, ht, htValid, htMem⟩
  let y := b.set 94 (b.regs 122)
  have hy : ExecWithin W (.op (.copy 94 122) : Code Basis.standard 128) b y 1 := ExecWithin.copy
  exact ⟨y, (ha.within.seq (hb.seq hy)).mono (by omega), hbMem.trans haMem,
    (show y.regs 94 = b.regs 122 from Data.set_regs_self ..) ▸ hbValid⟩

set_option maxHeartbeats 650000 in
/-- Exact validity of the full pair after bounded path validation. -/
theorem prep_component_validity_execWithin {W : ℕ} {x : Data 128} (hW : 0 < W)
    (hOne : x.regs 115 = 1) (hPath : Fits W (x.regs 117))
    (hMask : x.regs 94 = 1 → x.regs 117 < 2 ^ x.regs 90 → Fits W (x.regs 6)) (hWidth : Fits W (x.regs 114))
    (hShared : Fits W (x.regs 113)) (hShift : Fits W (x.regs 112 * x.regs 114)) :
    ∃ y, ExecWithin W prepComponentValidityCode x y (6 * x.regs 114 + 24) ∧ y.mem = x.mem ∧
      (y.regs 94 = 1 ↔ x.regs 94 = 1 ∧ x.regs 117 < 2 ^ x.regs 90 ∧
        x.regs 113 < 2 ^ (x.regs 112 * sharedRank (x.regs 6) (x.regs 114))) := by
  have hZero : Fits W 0 := fits_zero W
  have hCond : (Cond.eq (94 : Fin 128) 115).Holds x ↔ x.regs 94 = 1 := by rw [Cond.holds_eq, hOne]
  by_cases hp : x.regs 94 = 1
  · let shifted := x.regs 117 >>> x.regs 90
    let z := (x.set 118 0).set 116 shifted
    have hShifted : Fits W shifted := hPath.of_le (by dsimp only [shifted]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..)
    have hz : ExecWithin W
        (.seq (.op (.const 118 0)) (.op (.bin .shiftRight 116 117 90)) : Code Basis.standard 128) x z 2 := by
      have hinit : ExecWithin W (.op (.const 118 0) : Code Basis.standard 128) x (x.set 118 0) 1 :=
        ExecWithin.const hZero
      refine hinit.seq (T₂ := 1) ?_
      simpa only [z, shifted, Data.set_regs_of_ne (by decide : (117 : Fin 128) ≠ 118),
        Data.set_regs_of_ne (by decide : (90 : Fin 128) ≠ 118), BinOp.eval] using
        (ExecWithin.bin (f := .shiftRight) (d := 116) (i := 117) (j := 90)
          (x := x.set 118 0) (by
            simpa [Data.set, BinOp.eval, shifted] using hShifted))
    have hEq : (Cond.eq (116 : Fin 128) 118).Holds z ↔ x.regs 117 < 2 ^ x.regs 90 := by
      rw [Cond.holds_eq]
      change ((x.set 118 0).set 116 shifted).regs 116 = ((x.set 118 0).set 116 shifted).regs 118 ↔ _
      simp only [Data.set_regs_self, Data.set_regs_of_ne (by decide : (118 : Fin 128) ≠ 116),
        shifted, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    have hkeep (i : Fin 128) (h116 : i ≠ 116) (h118 : i ≠ 118) : z.regs i = x.regs i := by
      simp [z, Data.set, h116, h118]
    by_cases hWord : x.regs 117 < 2 ^ x.regs 90
    · obtain ⟨y, hy, hyMem, hyValid⟩ := prepCheckShared_exec (L := 0) hW
        ((hkeep 6 (by decide) (by decide)).symm ▸ hMask hp hWord)
        ((hkeep 114 (by decide) (by decide)).symm ▸ hWidth)
        ((hkeep 113 (by decide) (by decide)).symm ▸ hShared)
        (by rw [hkeep 112 (by decide) (by decide), hkeep 114 (by decide) (by decide)]; exact hShift)
      rw [hkeep 114 (by decide) (by decide), hkeep 113 (by decide) (by decide),
        hkeep 112 (by decide) (by decide), hkeep 6 (by decide) (by decide)] at hyValid
      rw [hkeep 114 (by decide) (by decide)] at hy
      have hPathCheck : ExecWithin W prepCheckPathPadding x y (6 * x.regs 114 + 20) :=
        (hz.seq (hy.branch_pos (neg := .op (.const 94 0)) (hEq.mpr hWord))).mono (by omega)
      exact ⟨y, (hPathCheck.branch_pos (hCond.mpr hp)).mono (by omega), hyMem,
        by simpa only [hp, hWord, true_and] using hyValid⟩
    · let y := z.set 94 0
      have hy : ExecWithin W (.op (.const (94 : Fin 128) 0) : Code Basis.standard 128) z y 1 :=
        ExecWithin.const hZero
      have hPathCheck : ExecWithin W prepCheckPathPadding x y 5 :=
        hz.seq (hy.branch_neg (pos := prepCheckShared) (hWord ∘ hEq.mp))
      refine ⟨y, (hPathCheck.branch_pos (hCond.mpr hp)).mono (by omega), rfl, ?_⟩
      simp only [y, Data.set_regs_self, Nat.zero_ne_one, hWord, false_and, and_false]
  · let y := x.set 94 0
    have hy : ExecWithin W (.op (.const (94 : Fin 128) 0) : Code Basis.standard 128) x y 1 :=
      ExecWithin.const hZero
    refine ⟨y, (hy.branch_neg (hp ∘ hCond.mp)).mono (by omega), rfl, ?_⟩
    simp only [y, Data.set_regs_self, Nat.zero_ne_one, hp, false_and]

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RamKit Summaries TwoServers

private abbrev prepDriverPathBank : Fin 104 → Fin 128 := Fin.castAdd 24

/-- Prepare and validate one padded pair, retaining all geometry for an occupied digit. -/
def prepComponentDriverCode (jStar : ℕ) : Code Basis.standard 128 :=
  .seq (prepComponentRowSetupCode jStar) <|
  .seq (readComponentGeometryCode.rename prepDriverPathBank) prepComponentValidityCode

/-- The fixed row validation preserves addresses outside the candidate, decoder
workspace, stack, geometry, ancestry and header buffers. -/
structure PrepComponentDriverResult (J jStar level digit : ℕ) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (x y : Data 128) : Prop where
  valid : y.regs 94 = 1 ↔ ComponentDigitAccepted J jStar level digit trunc hStar
  headerAccepted : y.regs 94 = 1 → y.mem (x.regs 109) = 1
  occupied : ∀ {n j : ℕ} (u : TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels),
    ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val = digit →
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    Block.HoldsList (x.regs 105 + 1) path.workspaceWords y.mem ∧
      Block.HoldsList (x.regs 107) (path.geometryWords jStar) y.mem ∧
      Block.HoldsList (x.regs 109) (componentGeometryHeader jStar (j - jStar) (x.regs 107) path.sharedMask).words y.mem
  outside : ∀ a, a ≠ x.regs 105 →
    let depth := J - level * jStar - jStar
    (a < x.regs 105 + 1 ∨ x.regs 105 + 1 + nodeWorkspaceWords jStar depth ≤ a) →
    (a < x.regs 106 ∨ x.regs 106 + 3 * pathDecodeTaskCount depth ≤ a) →
    (a < x.regs 107 ∨ x.regs 107 + emitPathGeometryWords jStar depth ≤ a) →
    (a < x.regs 108 ∨ x.regs 108 + 2 * depth ≤ a) →
    (a < x.regs 109 ∨ x.regs 109 + 5 ≤ a) → y.mem a = x.mem a

private theorem path_digit_fits_of_accepted {J jStar level digit : ℕ} (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (h : ComponentDigitAccepted J jStar level digit trunc hStar) :
    digit / componentSharedRadix J jStar level < 2 ^ pathCodeLength (J - level * jStar) jStar := by
  obtain ⟨hj, η, hCode, _⟩ := h
  rw [hCode, ← length_pathCode]
  unfold TwoBuild.listCode
  rw [← List.length_map (f := Bool.toNat)]
  apply Nat.ofDigits_lt_base_pow_length (by decide)
  intro i hi
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
  cases b <;> decide

set_option maxHeartbeats 1000000 in
/-- The packed path, header, and both padding checks implement the canonical digit predicate. -/
private theorem prep_component_driver_execution {W L J jStar level digit : ℕ} {x : Data 128}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hj : jStar < J - level * jStar)
    (hWidth : lagrangeWidth (J - level * jStar) < W)
    (hPathWidth : pathCodeLength (J - level * jStar) jStar ≤ W)
    (hRow : ∀ i : Fin 6, x.mem (x.regs 104 + i.val) = componentRow J jStar level digit i)
    (hRowFit : Fits W (x.regs 104 + 5)) (hPre : Fits W (x.regs 105 + 1))
    (hDigit : Fits W digit)
    (hShift : Fits W (alphabetBits jStar level * lagrangeWidth (J - level * jStar)))
    (hSpace : ∀ a, PrepComponentRowSetup jStar (J - level * jStar) (alphabetBits jStar level)
      (digit / componentSharedRadix J jStar level) (digit % componentSharedRadix J jStar level) x a →
      a.mem (x.regs 105) = digit / componentSharedRadix J jStar level →
      ReadComponentGeometrySpace W L jStar (J - level * jStar - jStar) (a.comap prepDriverPathBank)) :
    ∃ y, ExecWithin W (prepComponentDriverCode jStar) x y
        (22 + readComponentGeometryTime jStar (J - level * jStar - jStar) +
          (6 * lagrangeWidth (J - level * jStar) + 24)) ∧
      PrepComponentDriverResult J jStar level digit trunc hStar x y ∧
      (x.regs 104 + 5 < L → x.regs 105 < L →
        ExecBounded W L (prepComponentDriverCode jStar) x y
          (22 + readComponentGeometryTime jStar (J - level * jStar - jStar) +
            (6 * lagrangeWidth (J - level * jStar) + 24))) := by
  let j := J - level * jStar
  let s := componentSharedRadix J jStar level
  let pathWord := digit / s
  let shared := digit % s
  have hW : 0 < W := Nat.zero_lt_of_lt hWidth
  have hPath : Fits W pathWord := hDigit.of_le (Nat.div_le_self ..)
  have hShared : Fits W shared := hDigit.of_le (Nat.mod_le ..)
  have hRow0 : x.mem (x.regs 104) = j := hRow 0
  obtain ⟨a, ha, haSetup, haMem⟩ := prep_component_row_setup_exec hRow0
    (hRow 1) (hRow 4) (hRow 5) hj.le hWidth hRowFit hPre
  have haPacked : a.mem (x.regs 105) = pathWord := by rw [haMem, Function.update_self]; rfl
  obtain ⟨b, hb, hbResult, hbRegs⟩ := TreeMain.execBounded_rename_post (Fin.castAdd_injective 104 24)
    (read_component_geometry_code_execBounded (hSpace a haSetup haPacked))
  have hb117 : b.regs 117 = pathWord := (hbRegs 117 (by decide)).trans haSetup.pathWord
  have hbOne : b.regs 115 = 1 := (hbRegs 115 (by decide)).trans haSetup.one
  have hbLetter : b.regs 112 = alphabetBits jStar level := (hbRegs 112 (by decide)).trans haSetup.letter
  have hbShared : b.regs 113 = shared := (hbRegs 113 (by decide)).trans haSetup.sharedWord
  have hbWidth : b.regs 114 = lagrangeWidth j := (hbRegs 114 (by decide)).trans haSetup.recordWidth
  have hbPathWord : (a.comap prepDriverPathBank).mem ((a.comap prepDriverPathBank).regs 89) = pathWord := by
    change a.mem (a.regs 89) = pathWord
    rwa [haSetup.packed]
  have bParsed (h : b.regs 94 = 1) : ∃ path,
      decodePath (fun o w => readField W (a.regs 89) o w a.mem) jStar (j - jStar) 0 none = some path := by
    have hv := hbResult.valid
    change b.regs 94 = (decodePath (fun o w => readField W (a.regs 89) o w a.mem)
      jStar (j - jStar) (a.regs 90) none).isSome.toNat at hv
    rw [haSetup.cursor, h] at hv
    cases hp : decodePath (fun o w => readField W (a.regs 89) o w a.mem) jStar (j - jStar) 0 none with
    | none => rw [hp] at hv; contradiction
    | some path => exact ⟨path, rfl⟩
  have decoded (path : DecodedPath)
      (hp : decodePath (fun o w => readField W (a.regs 89) o w a.mem) jStar (j - jStar) 0 none = some path) :=
    hbResult.decoded path (by
      change decodePath (fun o w => readField W (a.regs 89) o w a.mem) jStar (j - jStar) (a.regs 90) none = some path
      rw [haSetup.cursor]
      exact hp)
  have hbCursor (h : b.regs 94 = 1) : b.regs 90 = pathCodeLength j jStar := by
    obtain ⟨path, hp⟩ := bParsed h
    have he := (decoded path hp).2.2.1
    change b.regs 90 = a.regs 90 + traceCodeLength jStar (j - jStar) at he
    simpa only [haSetup.cursor, zero_add, pathCodeLength] using he
  have hbFittedMask (h : b.regs 94 = 1) (hLow : b.regs 117 < 2 ^ b.regs 90) : Fits W (b.regs 6) := by
    obtain ⟨path, hp⟩ := bParsed h
    rw [hb117, hbCursor h] at hLow
    let stage := certifiedStage trunc hStar hj
    let code := binaryDigits (pathCodeLength j jStar) pathWord
    have hPacked : Block.HoldsList (a.regs 89) (pack W (bitsOfList code)) a.mem :=
      holds_packedPathWord hj hPathWidth hLow hbPathWord
    obtain ⟨η, _, hTrace⟩ := (decodePath_packed_candidate stage.trace stage.trace_valid stage.trace_nodes hj
      hW [] code [] (length_binaryDigits ..) (by rw [List.nil_append, List.append_nil]; exact hPacked) path).mp hp
    have hbMask := (decoded path hp).2.1
    change b.regs 6 = path.sharedMask at hbMask
    rw [hbMask, hTrace, (decodedPathOfLabel_geometry stage.trace stage.trace_valid η).2.1]
    exact (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hWidth.le)
  obtain ⟨y, hy, hyMem, hyValid⟩ := prep_component_validity_execWithin hW hbOne
    (hb117.symm ▸ hPath) hbFittedMask (hbWidth.symm ▸ hWidth.trans Nat.lt_two_pow_self)
    (hbShared.symm ▸ hShared) (by rw [hbLetter, hbWidth]; exact hShift)
  rw [hbWidth] at hy
  refine ⟨y, (ha.within.seq (hb.toExecWithin.seq hy)).mono (by dsimp only [j]; omega), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hyValid, hb117, hbShared, hbLetter, hbWidth]
    constructor
    · rintro ⟨hValid, hLow, hPad⟩
      rw [hbCursor hValid] at hLow
      exact (hbResult.digit_accepted_iff trunc hStar hj hPathWidth haSetup.cursor hbPathWord hLow).mp
        ⟨hValid, hPad⟩
    · intro hValid
      have hLow := path_digit_fits_of_accepted trunc hStar hValid
      obtain ⟨hFlag, hPad⟩ :=
        (hbResult.digit_accepted_iff trunc hStar hj hPathWidth haSetup.cursor hbPathWord hLow).mpr hValid
      exact ⟨hFlag, hbCursor hFlag ▸ hLow, hPad⟩
  · intro h
    have hv := (hyValid.mp h).1
    rw [hyMem, ← haSetup.header]
    exact hbResult.headerFlag.trans hv
  · intro n j' u tower hj' p hp
    have he := u.stage_eq
    subst j'
    dsimp only
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    have hDecode := decode_component_path_word u tower trunc hStar hj p hPathWidth
      (show a.mem (a.regs 89) = componentRow J jStar level
        (((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val) 4 from hp.symm ▸ hbPathWord)
    obtain ⟨_, _, _, _, hPreorder, hGeo, hHeader⟩ := decoded path hDecode
    change Block.HoldsList (a.regs 91) path.workspaceWords b.mem at hPreorder
    change Block.HoldsList (a.regs 96) (path.geometryWords jStar) b.mem at hGeo
    change Block.HoldsList (a.regs 99) (componentGeometryHeader jStar (j - jStar) (a.regs 96) path.sharedMask).words
      b.mem at hHeader
    rw [hyMem, ← haSetup.preorder, ← haSetup.geometry, ← haSetup.header]
    exact ⟨hPreorder, hGeo, hHeader⟩
  · intro addr hAddr
    dsimp only
    intro hWork hStack hGeo hAnc hHeader
    rw [hyMem]
    refine (hbResult.outside addr ?_ ?_ ?_ ?_ ?_).trans ?_
    · exact haSetup.preorder.symm ▸ hWork
    · exact haSetup.stack.symm ▸ hStack
    · exact haSetup.geometry.symm ▸ hGeo
    · exact haSetup.ancestry.symm ▸ hAnc
    · exact haSetup.header.symm ▸ hHeader
    · change a.mem addr = x.mem addr
      rw [haMem, Function.update_of_ne hAddr]
  · intro hRowBelow hCandidateBelow
    obtain ⟨a', ha', _, _⟩ := prep_component_row_setup_execBoundedExact hRow0
      (hRow 1) (hRow 4) (hRow 5) hj.le hWidth hRowFit hPre hRowBelow hCandidateBelow
    have hSame := (ha.unique ha'.toExec).1
    subst a'
    have hy' : ExecBounded W L prepComponentValidityCode b y (6 * lagrangeWidth j + 24) :=
      ExecBounded.of_execWithin_regOnly (by decide) hy
    exact (ha'.within.seq (hb.seq hy')).mono (by dsimp only [j]; omega)

set_option maxHeartbeats 1000000 in
/-- The packed path, header, and both padding checks implement the canonical digit predicate. -/
theorem prep_component_driver_code_execWithin {W L J jStar level digit : ℕ} {x : Data 128}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hj : jStar < J - level * jStar)
    (hWidth : lagrangeWidth (J - level * jStar) < W)
    (hPathWidth : pathCodeLength (J - level * jStar) jStar ≤ W)
    (hRow : ∀ i : Fin 6, x.mem (x.regs 104 + i.val) = componentRow J jStar level digit i)
    (hRowFit : Fits W (x.regs 104 + 5)) (hPre : Fits W (x.regs 105 + 1))
    (hDigit : Fits W digit)
    (hShift : Fits W (alphabetBits jStar level * lagrangeWidth (J - level * jStar)))
    (hSpace : ∀ a, PrepComponentRowSetup jStar (J - level * jStar) (alphabetBits jStar level)
      (digit / componentSharedRadix J jStar level) (digit % componentSharedRadix J jStar level) x a →
      a.mem (x.regs 105) = digit / componentSharedRadix J jStar level →
      ReadComponentGeometrySpace W L jStar (J - level * jStar - jStar) (a.comap prepDriverPathBank)) :
    ∃ y, ExecWithin W (prepComponentDriverCode jStar) x y
        (22 + readComponentGeometryTime jStar (J - level * jStar - jStar) +
          (6 * lagrangeWidth (J - level * jStar) + 24)) ∧
      PrepComponentDriverResult J jStar level digit trunc hStar x y := by
  obtain ⟨y, hy, result, _⟩ := prep_component_driver_execution trunc hStar hj hWidth hPathWidth
    hRow hRowFit hPre hDigit hShift hSpace
  exact ⟨y, hy, result⟩

set_option maxHeartbeats 1000000 in
/-- The packed path, header, and both padding checks implement the canonical digit predicate. -/
theorem prep_component_driver_code_execBounded {W L J jStar level digit : ℕ} {x : Data 128}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hj : jStar < J - level * jStar)
    (hWidth : lagrangeWidth (J - level * jStar) < W)
    (hPathWidth : pathCodeLength (J - level * jStar) jStar ≤ W)
    (hRow : ∀ i : Fin 6, x.mem (x.regs 104 + i.val) = componentRow J jStar level digit i)
    (hRowFit : Fits W (x.regs 104 + 5)) (hPre : Fits W (x.regs 105 + 1))
    (hDigit : Fits W digit)
    (hShift : Fits W (alphabetBits jStar level * lagrangeWidth (J - level * jStar)))
    (hSpace : ∀ a, PrepComponentRowSetup jStar (J - level * jStar) (alphabetBits jStar level)
      (digit / componentSharedRadix J jStar level) (digit % componentSharedRadix J jStar level) x a →
      a.mem (x.regs 105) = digit / componentSharedRadix J jStar level →
      ReadComponentGeometrySpace W L jStar (J - level * jStar - jStar) (a.comap prepDriverPathBank))
    (hRowBelow : x.regs 104 + 5 < L) (hCandidateBelow : x.regs 105 < L) :
    ∃ y, ExecBounded W L (prepComponentDriverCode jStar) x y
        (22 + readComponentGeometryTime jStar (J - level * jStar - jStar) +
          (6 * lagrangeWidth (J - level * jStar) + 24)) ∧
      PrepComponentDriverResult J jStar level digit trunc hStar x y := by
  obtain ⟨y, _, result, hy⟩ := prep_component_driver_execution trunc hStar hj hWidth hPathWidth
    hRow hRowFit hPre hDigit hShift hSpace
  exact ⟨y, hy hRowBelow hCandidateBelow, result⟩

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt

/-- Set the arithmetic row addresses for a terminal-weight call. Register 66
contains its depth, 67 the terminal count and 68 the scalar output base.
Register 14 already points to the degree-indexed modulus table. -/
def prepTerminalArithmeticCode (jStar : ℕ) : Code Basis.standard 74 :=
  .seq (.op (.const 72 jStar)) <|
  .seq (.op (.bin .add 72 66 72)) <|
  .seq (.op (.const 73 1)) <|
  .seq (.op (.bin .shiftLeft 19 73 72)) <|
  .seq (.op (.bin .add 72 72 73)) <|
  .seq (.op (.bin .mul 19 19 72)) <|
  .seq (.op (.const 72 4)) <|
  .seq (.op (.bin .mul 19 72 19)) <|
  .seq (.op (.bin .add 15 68 67)) <|
  .seq (.op (.bin .add 16 15 19)) <|
  .seq (.op (.bin .add 17 16 19))
    (.op (.bin .add 17 17 73))

/-- Registers for the three reusable interpolation rows. The capacity suffices
for child and lowering interpolation at every stage of the selected path. -/
structure PrepTerminalArithmeticResult (top out terminals : ℕ) (x y : Data 74) : Prop where
  nodes : y.regs 15 = out + terminals
  weights : y.regs 16 = out + terminals + terminalArithmeticCapacity top
  bits : y.regs 17 = out + terminals + terminalArithmeticCapacity top + terminalArithmeticCapacity top + 1
  capacity : y.regs 19 = terminalArithmeticCapacity top
  registers : ∀ i, i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 19 → i ≠ 72 → i ≠ 73 → y.regs i = x.regs i
  memory : y.mem = x.mem

set_option maxHeartbeats 500000 in
theorem prep_terminal_arithmetic_code_execWithin {W jStar depth out d : ℕ} {x : Data 74}
    (hW : 0 < W) (hDepth : x.regs 66 = depth) (hd : x.regs 67 = d) (hOut : x.regs 68 = out)
    (hFit : Fits W (out + d + 3 * terminalArithmeticCapacity (jStar + depth) + 2)) :
    ∃ y, ExecWithin W (prepTerminalArithmeticCode jStar) x y 12 ∧
      PrepTerminalArithmeticResult (jStar + depth) out d x y := by
  let top := jStar + depth
  let cap := terminalArithmeticCapacity top
  let e := out + d + 3 * cap + 2
  have hPos : 1 ≤ 2 ^ top := Nat.one_le_two_pow
  have hCap : cap = 4 * (top + 1) * 2 ^ top := rfl
  have hSize : 4 * (top + 1) ≤ cap := hCap.symm ▸ Nat.le_mul_of_pos_right _ hPos
  have hBase : 2 ^ top ≤ cap := hCap.symm ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hc : Fits W cap := hFit.of_le (by change cap ≤ e; omega)
  have hk : Fits W jStar := hc.of_le (by dsimp [top] at hSize; omega)
  have ht : Fits W (depth + jStar) := hc.of_le (by dsimp [top] at hSize; omega)
  have hs : Fits W (depth + jStar + 1) := hc.of_le (by dsimp [top] at hSize; omega)
  have hp : Fits W (2 ^ (depth + jStar)) := by
    rw [Nat.add_comm depth jStar]
    exact hc.of_le hBase
  have hm : Fits W (2 ^ (depth + jStar) * (depth + jStar + 1)) := by
    rw [Nat.add_comm depth jStar, mul_comm (2 ^ top)]
    apply hc.of_le
    rw [hCap, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 4)
  have hc' : Fits W (4 * (2 ^ (depth + jStar) * (depth + jStar + 1))) := by
    rw [Nat.add_comm depth jStar, mul_comm (2 ^ top), ← mul_assoc]
    exact hc
  have h4 : Fits W 4 := hc.of_le (by omega)
  have hOne := fits_one hW.ne'
  have h1 : Fits W (out + d) := hFit.of_le (by change out + d ≤ e; omega)
  have h2 : Fits W (out + d + cap) := hFit.of_le (by change out + d + cap ≤ e; omega)
  have h3 : Fits W (out + d + cap + cap) := hFit.of_le (by change out + d + cap + cap ≤ e; omega)
  have h4' : Fits W (out + d + cap + cap + 1) := hFit.of_le (by change out + d + cap + cap + 1 ≤ e; omega)
  have hEq : 4 * (2 ^ (depth + jStar) * (depth + jStar + 1)) = cap := by
    rw [Nat.add_comm depth jStar, mul_comm (2 ^ top), ← mul_assoc, hCap]
  obtain ⟨y, hy, hResult⟩ : ∃ y, Exec W (prepTerminalArithmeticCode jStar) x y 12 ∧
      PrepTerminalArithmeticResult top out d x y := by
    unfold prepTerminalArithmeticCode
    wram_exec (disch := assumption) [hDepth, hd, hOut, Nat.shiftLeft_eq, Nat.one_mul, hEq]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
    intro i h15 h16 h17 h19 h72 h73
    wram_simp [h15, h16, h17, h19, h72, h73]
  exact ⟨y, hy.within, hResult⟩

/-- A contiguous degree table and the configured interpolation rows provide the
arithmetic precondition for the selected decoded preorder. -/
theorem prep_terminal_arithmetic_ready {W top out d preorder span : ℕ} {x y : Data 74}
    (hRegs : PrepTerminalArithmeticResult top out d x y)
    (hDegree : stageFieldDegree top < W) (hWidth : lagrangeWidth top ≤ W)
    (hModFit : Fits W (x.regs 14 + stageFieldDegree top))
    (hMod : DegreeModuliAt (x.regs 14) (stageFieldDegree top) x.mem)
    (hModBefore : x.regs 14 + stageFieldDegree top < out)
    (hPreorder : preorder + span ≤ out)
    (hFit : Fits W (out + d + 3 * terminalArithmeticCapacity top + 2)) :
    TerminalArithmeticReady W top preorder span ((y.comap (Fin.castAdd 10)).comap terminalAuxBank) := by
  let aux := (y.comap (Fin.castAdd 10)).comap terminalAuxBank
  have h14 : aux.regs 0 = x.regs 14 := hRegs.registers 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h15 : aux.regs 1 = out + d := hRegs.nodes
  have h16 : aux.regs 2 = out + d + terminalArithmeticCapacity top := hRegs.weights
  have h17 : aux.regs 3 = out + d + terminalArithmeticCapacity top + terminalArithmeticCapacity top + 1 := hRegs.bits
  have h19 : aux.regs 5 = terminalArithmeticCapacity top := hRegs.capacity
  change TerminalArithmeticReady W top preorder span aux
  refine ⟨hDegree, hWidth, h14.symm ▸ hModFit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm hm'
    rw [h14, show aux.mem = x.mem from hRegs.memory]
    exact hMod m hm hm'
  · rw [h15, h16, h19]
  · rw [h16, h17, h19]
  · refine hFit.of_le ?_
    rw [terminalScratchEnd, h17, h19]
    omega
  · left
    rw [h14, h15]
    exact hModBefore.trans_le (Nat.le_add_right ..)
  · left
    rw [h15]
    exact hPreorder.trans (Nat.le_add_right ..)
  · rw [h19]
    exact fun _ => childOtherCount_le_capacity
  · rw [h19]
    exact fun _ h _ => loweringOtherCount_le_capacity h

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeMain Summaries SummariesAlt RamKit

/-- The unit initial multiplier gives the scalar of the frozen stage projection. -/
noncomputable def certifiedStageTerminalScalar {j jStar : ℕ} (stage : CertifiedStage j jStar)
    (η : Fin stage.truncation.labels.count) (ν : Fin (truncationBlocks j jStar)) : StageField jStar :=
  terminalWeightFormula (j - jStar) (stage.trace.label η).val ν 1

theorem certified_stage_terminal_scalar_eq {j jStar : ℕ} (stage : CertifiedStage j jStar)
    (η : Fin stage.truncation.labels.count) (ν : Fin (truncationBlocks j jStar)) (v : StageField jStar) :
    stage.truncation.data.functional η ν v = stageProjection jStar (certifiedStageTerminalScalar stage η ν * v) := by
  have hData := (stage.trace_matches η ν).1
  have hScalar := terminalWeightFormula_eq (j - jStar) stage.trace_valid.1 (stage.trace.label η).val ν
    (1 : StageField (jStar + (j - jStar)))
  have hProjection (a b : ℕ) (h : a = b) :
      cast (congrArg (fun k => StageField k →ₗ[F2] F2) h) (stageProjection a) =
        (stageProjection b).comp (LinearMap.mulLeft F2 1) := by
    subst b
    ext z
    simp
  rw [hProjection _ _ stage.trace.stage_eq.symm, ← hScalar] at hData
  rw [hData]
  rfl

/-- The geometry words use the terminal mask encoding consumed by the factor oracle. -/
theorem prep_terminal_mask_of_geometry {j jStar base : ℕ} {labels : TruncationLabels j jStar}
    (η : Fin labels.count) {mem : ℕ → ℕ}
    (hWords : Block.HoldsList base
      ((List.ofFn fun ν => finsetPositionMask ((labels.path η).terminalAnswerSet ν)) ++
        (List.ofFn fun ν => List.ofFn fun u => ((labels.path η).terminalEmbedding ν u).val).flatten) mem)
    (ν : Fin (truncationBlocks j jStar)) :
    mem (base + ν.val) = terminalAnswerMask ((labels.path η).terminalAnswerSet ν) := by
  have hν : ν.val < (List.ofFn fun ν => finsetPositionMask ((labels.path η).terminalAnswerSet ν)).length := by
    simpa only [List.length_ofFn] using ν.isLt
  have hLen : ν.val < ((List.ofFn fun ν => finsetPositionMask ((labels.path η).terminalAnswerSet ν)) ++
        (List.ofFn fun ν => List.ofFn fun u => ((labels.path η).terminalEmbedding ν u).val).flatten).length := by
    rw [List.length_append]
    omega
  have hm := hWords.get ν.val hLen
  rw [List.getElem_append_left hν, List.getElem_ofFn, finset_position_mask_eq_record_position_mask] at hm
  exact hm


open Cslib.WordRAM Summaries SummariesAlt

/-- Reserve one bounded preorder and geometry workspace per ancestor. Decoded
component, geometry header, and inverse descriptor rows are contiguous. -/
def prepComponentHeaderBase (H count : ℕ) : ℕ := H + 6 * count

def prepComponentDescriptorBase (H count : ℕ) : ℕ := H + 11 * count

def prepComponentPathBase (H count : ℕ) : ℕ := H + 17 * count

def prepComponentPreorderWords (J jStar : ℕ) : ℕ := (14 + 5 * J) * truncationBlocks J jStar

def prepComponentStackWords (J jStar : ℕ) : ℕ := 6 * truncationBlocks J jStar

def prepComponentGeometryWords (J : ℕ) : ℕ := 2 ^ (J + 1)

def prepComponentPathStride (J jStar : ℕ) : ℕ :=
  1 + prepComponentPreorderWords J jStar + prepComponentStackWords J jStar +
    prepComponentGeometryWords J + 2 * J

def prepComponentCandidateBase (H J jStar count index : ℕ) : ℕ :=
  prepComponentPathBase H count + index * prepComponentPathStride J jStar

def prepComponentStackBase (H J jStar count index : ℕ) : ℕ :=
  prepComponentCandidateBase H J jStar count index + 1 + prepComponentPreorderWords J jStar

def prepComponentGeometryBase (H J jStar count index : ℕ) : ℕ :=
  prepComponentStackBase H J jStar count index + prepComponentStackWords J jStar

def prepComponentAncestryBase (H J jStar count index : ℕ) : ℕ :=
  prepComponentGeometryBase H J jStar count index + prepComponentGeometryWords J

def prepComponentModuliBase (H J jStar count : ℕ) : ℕ :=
  prepComponentCandidateBase H J jStar count count

def prepComponentScalarBase (H J jStar count : ℕ) : ℕ :=
  prepComponentModuliBase H J jStar count + (stageFieldDegree J + 1)

def prepComponentWorkspaceEnd (H J jStar count : ℕ) : ℕ :=
  prepComponentScalarBase H J jStar count + truncationBlocks J jStar + 3 * terminalArithmeticCapacity J + 2

structure PrepComponentPathBounds (H J jStar count index top : ℕ) : Prop where
  preorder : prepComponentCandidateBase H J jStar count index + 1 + nodeWorkspaceWords jStar (top - jStar) ≤
    prepComponentStackBase H J jStar count index
  stack : prepComponentStackBase H J jStar count index + 3 * pathDecodeTaskCount (top - jStar) ≤
    prepComponentGeometryBase H J jStar count index
  geometry : prepComponentGeometryBase H J jStar count index + emitPathGeometryWords jStar (top - jStar) ≤
    prepComponentAncestryBase H J jStar count index
  ancestry : prepComponentAncestryBase H J jStar count index + 2 * (top - jStar) ≤
    prepComponentCandidateBase H J jStar count (index + 1)

/-- Every path fits its own slice even though the allocated lengths are computed
once from the largest stage. -/
theorem prep_component_path_bounds (H J jStar count index top : ℕ) (hTop : top ≤ J) (hj : jStar ≤ top) :
    PrepComponentPathBounds H J jStar count index top := by
  have hDepth : top - jStar ≤ J - jStar := Nat.sub_le_sub_right hTop _
  have hCount := Nat.pow_le_pow_right two_pos hDepth
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold prepComponentStackBase prepComponentPreorderWords truncationBlocks
    apply Nat.add_le_add_left
    exact (nodeWorkspaceWords_le jStar (top - jStar)).trans (by
      rw [Nat.mul_comm (2 ^ (top - jStar))]
      exact Nat.mul_le_mul (by omega) hCount)
  · unfold prepComponentGeometryBase prepComponentStackWords truncationBlocks
    apply Nat.add_le_add_left
    rw [pathDecodeTaskCount_eq, pow_succ]
    refine (Nat.mul_le_mul_left 3 (Nat.sub_le ..)).trans ?_
    rw [← mul_assoc, Nat.mul_right_comm 3 _ 2]
    exact Nat.mul_le_mul_left 6 hCount
  · unfold prepComponentAncestryBase prepComponentGeometryWords
    apply Nat.add_le_add_left
    rw [emitPathGeometryWords_eq, Nat.add_sub_of_le hj, lagrangeWidth,
      Nat.sub_add_cancel (Nat.one_le_two_pow)]
    exact Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hTop 1)
  · unfold prepComponentAncestryBase prepComponentGeometryBase prepComponentStackBase
    simp only [prepComponentCandidateBase, Nat.add_mul, Nat.one_mul]
    unfold prepComponentPathStride
    have h := Nat.mul_le_mul_left 2 ((Nat.sub_le top jStar).trans hTop)
    omega

/-- The per-path allocations, moduli and scalar arithmetic fit in a quadratic
number of words in the root-stage power. -/
theorem prep_component_workspace_le (H J jStar count : ℕ) :
    prepComponentWorkspaceEnd H J jStar count ≤ H + (47 * (count + 1)) * (2 ^ J) ^ 2 := by
  let v := 2 ^ J
  let d := truncationBlocks J jStar
  have hp : 1 ≤ v := Nat.two_pow_pos _
  have hv : v ≤ v ^ 2 := Nat.le_self_pow (by decide) _
  have h1 : 1 ≤ v ^ 2 := hp.trans hv
  have hJ : J + 1 ≤ v := Nat.lt_two_pow_self
  have hd : d ≤ v := Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
  have hc : terminalArithmeticCapacity J ≤ 4 * v ^ 2 := by
    unfold terminalArithmeticCapacity
    rw [pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hJ)
  have hDegree : stageFieldDegree J ≤ 4 * v := Nat.mul_le_mul_left 4 hJ
  have hGeom : prepComponentGeometryWords J = 2 * v := by rw [prepComponentGeometryWords, pow_succ, mul_comm]
  have hLen : prepComponentPreorderWords J jStar ≤ 19 * v ^ 2 := by
    calc
      _ ≤ (14 + 5 * v) * v := Nat.mul_le_mul (by omega) hd
      _ = 14 * v + 5 * v ^ 2 := by ring
      _ ≤ _ := by omega
  have hStack : prepComponentStackWords J jStar ≤ 6 * v ^ 2 := Nat.mul_le_mul_left _ (hd.trans hv)
  have hStride : prepComponentPathStride J jStar ≤ 30 * v ^ 2 := by
    unfold prepComponentPathStride
    omega
  have hMul := Nat.mul_le_mul_left count hStride
  have hFixed : 17 * count ≤ (17 * count) * (v ^ 2) := Nat.le_mul_of_pos_right _ h1
  have hRest : stageFieldDegree J + 1 + d + 3 * terminalArithmeticCapacity J + 2 ≤ 20 * v ^ 2 := by omega
  have hSum : 17 * count + count * prepComponentPathStride J jStar ≤ (47 * count) * v ^ 2 := by
    calc
      _ ≤ (17 * count) * v ^ 2 + count * (30 * v ^ 2) := Nat.add_le_add hFixed hMul
      _ = _ := by ring
  unfold prepComponentWorkspaceEnd prepComponentScalarBase prepComponentModuliBase prepComponentCandidateBase
    prepComponentPathBase
  change H + 17 * count + count * prepComponentPathStride J jStar + (stageFieldDegree J + 1) + d +
      3 * terminalArithmeticCapacity J + 2 ≤ _
  have hTarget : 47 * (count + 1) * v ^ 2 = (47 * count) * v ^ 2 + 47 * v ^ 2 := by ring
  rw [hTarget]
  omega

/-- The row addresses produced by the driver satisfy the parser and header ABI. -/
theorem prep_component_space_of_layout {W L H J jStar count index top letter path shared : ℕ}
    {x a : Data 128} (hTop : top ≤ J) (hj : jStar < top) (hWidth : lagrangeWidth top < W)
    (hField : 2 * top + 2 < W) (hFit : Fits W L)
    (hSize : pathCodeLength top jStar ≤ W) (hPath : Fits W path)
    (hCandidate : x.regs 105 = prepComponentCandidateBase H J jStar count index)
    (hStack : x.regs 106 = prepComponentStackBase H J jStar count index)
    (hGeometry : x.regs 107 = prepComponentGeometryBase H J jStar count index)
    (hAncestry : x.regs 108 = prepComponentAncestryBase H J jStar count index)
    (hHeader : x.regs 109 + 5 ≤ prepComponentCandidateBase H J jStar count index)
    (hEnd : prepComponentCandidateBase H J jStar count (index + 1) ≤ L)
    (hArgs : PrepComponentRowSetup jStar top letter path shared x a)
    (hMem : a.mem (x.regs 105) = path) :
    ReadComponentGeometrySpace W L jStar (top - jStar) (a.comap (Fin.castAdd 24)) := by
  let depth := top - jStar
  let packBase := prepComponentCandidateBase H J jStar count index
  let stack := prepComponentStackBase H J jStar count index
  let geom := prepComponentGeometryBase H J jStar count index
  let anc := prepComponentAncestryBase H J jStar count index
  have hSpace := prep_component_path_bounds H J jStar count index top hTop hj.le
  have hReadEnd : packBase + 1 + nodeWorkspaceWords jStar depth ≤ stack := hSpace.preorder
  have hStackEnd : stack + 3 * pathDecodeTaskCount depth ≤ geom := hSpace.stack
  have hGeomEnd : geom + emitPathGeometryWords jStar depth ≤ anc := hSpace.geometry
  have hAncEnd : anc + 2 * depth ≤ L := hSpace.ancestry.trans hEnd
  have hGeomL : geom + emitPathGeometryWords jStar depth ≤ L := hGeomEnd.trans (Nat.le_add_right .. |>.trans hAncEnd)
  have hStackL : stack + 3 * pathDecodeTaskCount depth ≤ L := hStackEnd.trans (Nat.le_add_right .. |>.trans hGeomL)
  have hReadL : packBase + 1 + nodeWorkspaceWords jStar depth ≤ L := hReadEnd.trans (Nat.le_add_right .. |>.trans hStackL)
  have hpL : packBase < L := by omega
  have hHeaderBase : x.regs 109 + 5 ≤ packBase := hHeader
  have hp : a.regs 89 = packBase := hArgs.packed.trans hCandidate
  have hr : a.regs 91 = packBase + 1 := hArgs.preorder.trans (congrArg (· + 1) hCandidate)
  have hs : a.regs 86 = stack := hArgs.stack.trans hStack
  have hg : a.regs 96 = geom := hArgs.geometry.trans hGeometry
  have ha : a.regs 97 = anc := hArgs.ancestry.trans hAncestry
  have hLength : pathCodeLength top jStar = traceCodeLength jStar depth := rfl
  have hCurrent : jStar + depth = top := Nat.add_sub_of_le hj.le
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Nat.sub_pos_of_lt hj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hArgs.cutoff
  · exact hArgs.depth
  · rw [hCurrent]; exact hField
  · rw [hCurrent]; exact hWidth
  · change Fits W (a.regs 90 + traceCodeLength jStar depth)
    rw [hArgs.cursor, zero_add, ← hLength]
    exact hSize.trans_lt Nat.lt_two_pow_self
  · change Fits W (a.regs 91 + nodeWorkspaceWords jStar depth)
    rw [hr]; exact hFit.of_le hReadL
  · change Fits W (a.regs 86 + 3 * pathDecodeTaskCount depth)
    rw [hs]; exact hFit.of_le hStackL
  · change a.regs 91 + nodeWorkspaceWords jStar depth ≤ L
    rwa [hr]
  · change a.regs 86 + 3 * pathDecodeTaskCount depth ≤ L
    rwa [hs]
  · left
    change a.regs 91 + nodeWorkspaceWords jStar depth ≤ a.regs 86
    rwa [hr, hs]
  · intro i hi
    have hi' : i < W := hi.trans_le hSize
    change Fits W (a.regs 89 + (a.regs 90 + i) / W) ∧
      Fits W (a.mem (a.regs 89 + (a.regs 90 + i) / W)) ∧ a.regs 89 + (a.regs 90 + i) / W < L
    rw [hp, hArgs.cursor, zero_add, Nat.div_eq_of_lt hi', Nat.add_zero]
    have hpMem : a.mem packBase = path := by
      rw [show packBase = x.regs 105 from hCandidate.symm, hMem]
    rw [hpMem]
    exact ⟨hFit.of_le hpL.le, hPath, hpL⟩
  · intro i hi
    left
    change a.regs 89 + (a.regs 90 + i) / W < a.regs 91
    rw [hp, hArgs.cursor, hr, zero_add, Nat.div_eq_of_lt (hi.trans_le hSize), Nat.add_zero]
    omega
  · intro i hi
    left
    change a.regs 89 + (a.regs 90 + i) / W < a.regs 86
    rw [hp, hArgs.cursor, hs, zero_add, Nat.div_eq_of_lt (hi.trans_le hSize), Nat.add_zero]
    omega
  · change Fits W (a.regs 96 + emitPathGeometryWords jStar depth)
    rw [hg]; exact hFit.of_le hGeomL
  · change Fits W (a.regs 97 + 2 * depth)
    rw [ha]; exact hFit.of_le hAncEnd
  · change a.regs 96 + emitPathGeometryWords jStar depth ≤ L
    rwa [hg]
  · change a.regs 97 + 2 * depth ≤ L
    rwa [ha]
  · left
    change a.regs 91 + nodeWorkspaceWords jStar depth ≤ a.regs 96
    rw [hr, hg]; omega
  · left
    change a.regs 91 + nodeWorkspaceWords jStar depth ≤ a.regs 97
    rw [hr, ha]; omega
  · left
    change a.regs 96 + emitPathGeometryWords jStar depth ≤ a.regs 97
    rwa [hg, ha]
  · change Fits W (a.regs 99 + 5)
    rw [hArgs.header]; exact hFit.of_le (hHeaderBase.trans hpL.le)
  · change a.regs 99 + 5 ≤ L
    rw [hArgs.header]; exact hHeaderBase.trans hpL.le
  · left
    change a.regs 99 + 5 ≤ a.regs 96
    rw [hArgs.header, hg]; omega
  · left
    change a.regs 99 + 5 ≤ a.regs 91
    rw [hArgs.header, hr]; omega

open Cslib.WordRAM Summaries SummariesAlt

private abbrev decodeStage : Fin 144 := 0
private abbrev decodeSlot : Fin 144 := 1
private abbrev decodeRows : Fin 144 := 2
private abbrev normalizeHeaders : Fin 144 := 13
private abbrev normalizeDescriptors : Fin 144 := 14
private abbrev accepted : Fin 144 := 94
private abbrev rowBase : Fin 144 := 104
private abbrev candidateBase : Fin 144 := 105
private abbrev stackBase : Fin 144 := 106
private abbrev geometryBase : Fin 144 := 107
private abbrev ancestryBase : Fin 144 := 108
private abbrev pathHeader : Fin 144 := 109
private abbrev workspaceBase : Fin 144 := 128
private abbrev rootStage : Fin 144 := 129
private abbrev slotIndex : Fin 144 := 130
private abbrev one : Fin 144 := 131
private abbrev preorderWords : Fin 144 := 132
private abbrev stackWords : Fin 144 := 133
private abbrev geometryWords : Fin 144 := 134
private abbrev ancestryWords : Fin 144 := 135
private abbrev pathStride : Fin 144 := 136
private abbrev pathBase : Fin 144 := 137
private abbrev headerBase : Fin 144 := 138
private abbrev descriptorBase : Fin 144 := 139
private abbrev moduliBase : Fin 144 := 140
private abbrev scalarBase : Fin 144 := 141
private abbrev scratch : Fin 144 := 142
private abbrev capacity : Fin 144 := 143

/-- Size the path slices from the root stage in register 129. Registers 128,
130 and 131 contain the workspace base, component index and one. -/
def prepComponentLayoutCode (jStar count : ℕ) : Code Basis.standard 144 :=
  ram[
    preorderWords ← #jStar; preorderWords ← rootStage - preorderWords; preorderWords ← one <<< preorderWords;
    stackWords ← #6; stackWords ← stackWords * preorderWords;
    geometryWords ← rootStage + one; geometryWords ← one <<< geometryWords;
    ancestryWords ← rootStage + rootStage;
    capacity ← #5; capacity ← capacity * rootStage; scratch ← #14; capacity ← capacity + scratch;
    preorderWords ← capacity * preorderWords;
    pathStride ← preorderWords + stackWords; pathStride ← pathStride + geometryWords; pathStride ← pathStride + ancestryWords; pathStride ← pathStride + one;
    pathBase ← #(17 * count); pathBase ← workspaceBase + pathBase;
    headerBase ← #(6 * count); headerBase ← workspaceBase + headerBase;
    descriptorBase ← #(11 * count); descriptorBase ← workspaceBase + descriptorBase;
    moduliBase ← #count; moduliBase ← moduliBase * pathStride; moduliBase ← pathBase + moduliBase;
    scalarBase ← rootStage + one; scratch ← #4; scalarBase ← scratch * scalarBase; scalarBase ← scalarBase + one;
    scalarBase ← moduliBase + scalarBase;
    accepted ← one
  ]

structure PrepComponentLayoutRegisters (H J jStar count slot : ℕ) (x : Data 144) : Prop where
  base : x.regs 128 = H
  stage : x.regs 129 = J
  index : x.regs 130 = slot
  one : x.regs 131 = 1
  preorderWords : x.regs 132 = prepComponentPreorderWords J jStar
  stackWords : x.regs 133 = prepComponentStackWords J jStar
  geometryWords : x.regs 134 = prepComponentGeometryWords J
  stride : x.regs 136 = prepComponentPathStride J jStar
  pathBase : x.regs 137 = prepComponentPathBase H count
  headerBase : x.regs 138 = prepComponentHeaderBase H count
  descriptorBase : x.regs 139 = prepComponentDescriptorBase H count
  moduliBase : x.regs 140 = prepComponentModuliBase H J jStar count
  scalarBase : x.regs 141 = prepComponentScalarBase H J jStar count

/-- Select the current component row and the corresponding path slice. The
row index is static for the fixed tree leaf and all addresses are runtime. -/
def prepComponentSelectRowCode (i : ℕ) : Code Basis.standard 144 :=
  ram[
    rowBase ← #(6 * i); rowBase ← workspaceBase + rowBase;
    candidateBase ← #i; candidateBase ← candidateBase * pathStride; candidateBase ← pathBase + candidateBase;
    stackBase ← candidateBase + one; stackBase ← stackBase + preorderWords;
    geometryBase ← stackBase + stackWords; ancestryBase ← geometryBase + geometryWords;
    pathHeader ← #(5 * i); pathHeader ← headerBase + pathHeader
  ]

private abbrev prepComponentDriverBank : Fin 128 → Fin 144 := Fin.castAdd 16
private abbrev prepComponentDecodeBank : Fin 13 → Fin 144 := Fin.castAdd 131
private abbrev prepComponentNormalizeBank : Fin 15 → Fin 144 := Fin.castAdd 129

/-- Validate the next ancestor only while all preceding ancestors were accepted. -/
def prepComponentAncestorsCode (jStar : ℕ) : ℕ → Code Basis.standard 144
  | 0 => .op (.copy 94 94)
  | i + 1 => .seq (prepComponentAncestorsCode jStar i) <|
      .branch (.eq 94 131)
        (.seq (prepComponentSelectRowCode i) ((prepComponentDriverCode jStar).rename prepComponentDriverBank))
        (.op (.copy 94 94))

private def prepComponentDecodeArgsCode : Code Basis.standard 144 :=
  ram[decodeStage ← rootStage; decodeSlot ← slotIndex; decodeRows ← workspaceBase]

private def prepComponentNormalizeArgsCode : Code Basis.standard 144 :=
  ram[decodeRows ← workspaceBase; normalizeHeaders ← headerBase; normalizeDescriptors ← descriptorBase]

/-- Initialize the component workspace and split the selected padded slot
into the six-word rows read by the ancestor path decoder. -/
def prepComponentRowsCode (jStar count : ℕ) : Code Basis.standard 144 :=
  .seq (prepComponentLayoutCode jStar count) <|
  .seq prepComponentDecodeArgsCode ((componentDecodeCode jStar count).rename prepComponentDecodeBank)

/-- Decode one component index and normalize the entire descriptor stream only
when every path code and shared word represents an occupied slot. -/
def prepComponentCode (jStar count : ℕ) : Code Basis.standard 144 :=
  .seq (prepComponentRowsCode jStar count) <|
  .seq (prepComponentAncestorsCode jStar count) <|
  .branch (.eq 94 131)
    (.seq prepComponentNormalizeArgsCode ((normalizeComponentPathsCode count).rename prepComponentNormalizeBank))
    (.op (.copy 94 94))

set_option maxHeartbeats 1000000 in
theorem prep_component_layout_code_execWithin {W H J jStar count slot : ℕ} {x : Data 144}
    (hj : jStar ≤ J) (hcount : 0 < count)
    (hBase : x.regs 128 = H) (hStage : x.regs 129 = J) (hSlot : x.regs 130 = slot) (hOne : x.regs 131 = 1)
    (hFit : Fits W (prepComponentWorkspaceEnd H J jStar count)) :
    ∃ y, ExecWithin W (prepComponentLayoutCode jStar count) x y 32 ∧
      PrepComponentLayoutRegisters H J jStar count slot y ∧ y.regs 94 = 1 ∧ y.mem = x.mem := by
  let d := truncationBlocks J jStar
  let A := prepComponentPreorderWords J jStar
  let B := prepComponentStackWords J jStar
  let G := prepComponentGeometryWords J
  let S := prepComponentPathStride J jStar
  let F := prepComponentWorkspaceEnd H J jStar count
  have hA : A = (14 + 5 * J) * d := rfl
  have hB : B = 6 * d := rfl
  have hG : G = 2 ^ (J + 1) := rfl
  have hS : S = 1 + A + B + G + 2 * J := rfl
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hProd : S ≤ count * S := Nat.le_mul_of_pos_left _ hcount
  have hTiny : 14 + 5 * J ≤ A := hA.symm ▸ Nat.le_mul_of_pos_right _ hd
  have hdA : d ≤ A := hA.symm ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hF : F = H + 17 * count + count * S + (stageFieldDegree J + 1) + d + 3 * terminalArithmeticCapacity J + 2 := rfl
  have hGpos : 1 ≤ G := Nat.one_le_two_pow
  have h1 : Fits W 1 := hFit.of_le (by change 1 ≤ F; omega)
  have h14 : Fits W 14 := hFit.of_le (by change 14 ≤ F; omega)
  have h5 : Fits W 5 := hFit.of_le (by change 5 ≤ F; omega)
  have h6 : Fits W 6 := hFit.of_le (by change 6 ≤ F; omega)
  have h4 : Fits W 4 := hFit.of_le (by change 4 ≤ F; omega)
  have hJF : Fits W J := hFit.of_le (by change J ≤ F; omega)
  have hCut := hJF.of_le hj
  have hDiff := hJF.of_le (Nat.sub_le J jStar)
  have hDF : Fits W (2 ^ (J - jStar)) := hFit.of_le (show d ≤ F by omega)
  have hBF : Fits W (6 * 2 ^ (J - jStar)) := hFit.of_le (show B ≤ F by omega)
  have hGF : Fits W (2 ^ (J + 1)) := hFit.of_le (show G ≤ F by omega)
  have hJF1 := hGF.of_le (Nat.lt_two_pow_self (n := J + 1)).le
  have hDg : stageFieldDegree J = 4 * (J + 1) := rfl
  have hAdd : 5 * J + 14 = 14 + 5 * J := by omega
  have hTwice : J + J = 2 * J := by omega
  have hS' : A + B + G + 2 * J + 1 = S := by omega
  have hU (k : ℕ) (hk : k ≤ F) : Fits W k := hFit.of_le hk
  obtain ⟨y, hy, hyResult⟩ : ∃ y, Exec W (prepComponentLayoutCode jStar count) x y 32 ∧
      PrepComponentLayoutRegisters H J jStar count slot y ∧ y.regs 94 = 1 ∧ y.mem = x.mem := by
    unfold prepComponentLayoutCode
    wram_exec (disch := first | assumption | apply hU; omega)
      [hBase, hStage, hSlot, hOne, Nat.shiftLeft_eq, Nat.one_mul, hAdd, hTwice,
        ← hA, ← hB, ← hG, hS', ← hDg, show 2 ^ (J - jStar) = d from rfl]
    refine ⟨?_, rfl, rfl⟩
    exact ⟨hBase, hStage, hSlot, hOne, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨y, hy.within, hyResult⟩

structure PrepComponentRowRegisters (H J jStar count index : ℕ) (x : Data 144) : Prop where
  component : x.regs 104 = H + 6 * index
  candidate : x.regs 105 = prepComponentCandidateBase H J jStar count index
  stack : x.regs 106 = prepComponentStackBase H J jStar count index
  geometry : x.regs 107 = prepComponentGeometryBase H J jStar count index
  ancestry : x.regs 108 = prepComponentAncestryBase H J jStar count index
  header : x.regs 109 = prepComponentHeaderBase H count + 5 * index

set_option maxHeartbeats 700000 in
theorem prep_component_select_row_code_execWithin {W H J jStar count slot index : ℕ} {x : Data 144}
    (h : PrepComponentLayoutRegisters H J jStar count slot x) (hi : index < count)
    (hFit : Fits W (prepComponentModuliBase H J jStar count)) :
    ∃ y, ExecWithin W (prepComponentSelectRowCode index) x y 11 ∧
      PrepComponentRowRegisters H J jStar count index y ∧ y.mem = x.mem := by
  let M := prepComponentModuliBase H J jStar count
  let A := prepComponentPreorderWords J jStar
  let B := prepComponentStackWords J jStar
  let G := prepComponentGeometryWords J
  let S := prepComponentPathStride J jStar
  let P := prepComponentPathBase H count
  let Γ := prepComponentHeaderBase H count
  have hM : M = P + count * S := rfl
  have hP : P = H + 17 * count := rfl
  have hΓ : Γ = H + 6 * count := rfl
  have hS : S = 1 + A + B + G + 2 * J := rfl
  have hSlice : index * S + S ≤ count * S := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  dsimp only [A, B, G, S, P, Γ, M] at hM hP hΓ hS hSlice
  have hFit' (k : ℕ) (hk : k ≤ prepComponentModuliBase H J jStar count) : Fits W k := hFit.of_le hk
  obtain ⟨y, hy, hyPost⟩ : ∃ y, Exec W (prepComponentSelectRowCode index) x y 11 ∧
      PrepComponentRowRegisters H J jStar count index y ∧ y.mem = x.mem := by
    unfold prepComponentSelectRowCode
    wram_exec (disch := first | assumption | apply hFit'; omega)
      [h.base, h.one, h.preorderWords, h.stackWords, h.geometryWords, h.stride, h.pathBase, h.headerBase]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  exact ⟨y, hy.within, hyPost⟩

open Cslib.WordRAM RamKit Summaries SummariesAlt TwoServers

private abbrev terminalModuliPtr : Fin 89 := 14
private abbrev terminalDepth : Fin 89 := 66
private abbrev modulusBase : Fin 89 := 74
private abbrev modulusDegree : Fin 89 := 75
private abbrev terminalModScratch : Fin 89 := 76

private abbrev prepTerminalCalcBank : Fin 74 → Fin 89 := Fin.castAdd 15
private abbrev prepTerminalRunBank : Fin 72 → Fin 89 := Fin.castAdd 17
private abbrev prepTerminalModBank : Fin 15 → Fin 89 := Fin.natAdd 74

private def prepTerminalModArgs (jStar : ℕ) : Code Basis.standard 89 :=
  ram[modulusBase ← terminalModuliPtr; modulusDegree ← #(jStar + 1); modulusDegree ← modulusDegree + terminalDepth; terminalModScratch ← #4; modulusDegree ← terminalModScratch * modulusDegree]

/-- Prepare the degree-indexed arithmetic table and store one scalar per terminal
at the configured output base. All sizes are derived from the decoder's depth. -/
def prepTerminalRowsCode (jStar : ℕ) : Code Basis.standard 89 :=
  .seq (prepTerminalModArgs jStar) <|
  .seq (modulusTableCode.rename prepTerminalModBank) <|
  .seq ((prepTerminalArithmeticCode jStar).rename prepTerminalCalcBank)
    (terminalWeightArrayCode.rename prepTerminalRunBank)

set_option maxHeartbeats 750000 in
private theorem prep_terminal_mod_args_exec {W jStar depth : ℕ} {x : Data 89}
    (hDepth : x.regs 66 = depth) (hD : stageFieldDegree (jStar + depth) < W) :
    ∃ y, Exec W (prepTerminalModArgs jStar) x y 5 ∧ y.regs 74 = x.regs 14 ∧
      y.regs 75 = stageFieldDegree (jStar + depth) ∧ y.mem = x.mem ∧
      (∀ i : Fin 89, i.val < 74 → y.regs i = x.regs i) := by
  have hFit : Fits W (stageFieldDegree (jStar + depth)) := hD.trans Nat.lt_two_pow_self
  have hDegree : 4 * (jStar + 1 + depth) = stageFieldDegree (jStar + depth) := by
    unfold stageFieldDegree
    omega
  have hSize : Fits W (jStar + 1 + depth) := hFit.of_le (by omega)
  have hCut : Fits W (jStar + 1) := hSize.of_le (Nat.le_add_right ..)
  have h4 : Fits W 4 := hFit.of_le (by unfold stageFieldDegree; omega)
  unfold prepTerminalModArgs
  wram_exec [hDepth, hFit, hDegree, hSize, hCut, h4]
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i hi
  have hn (j : Fin 89) (hj : 74 ≤ j.val) : i ≠ j := by rintro rfl; omega
  simp [Data.set, modulusBase, modulusDegree, terminalModScratch,
    hn 74 (by decide), hn 75 (by decide), hn 76 (by decide)]

set_option maxHeartbeats 1000000 in
/-- The scalar preparation uses only the degree table, output row and arithmetic
scratch. In particular the retained preorder and geometry prefix remain available. -/
theorem prep_terminal_rows_code_execWithin {W L jStar depth root out keep : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 89}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages) (ht : TruncationTrace.Valid depth trace)
    (hW : 0 < W) (hDegree : stageFieldDegree (jStar + depth) < W)
    (hWidth : lagrangeWidth (jStar + depth) ≤ W)
    (hRoot : x.regs 64 = root) (hSpan : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hDepth : x.regs 66 = depth) (hd : x.regs 67 = 2 ^ depth) (hOut : x.regs 68 = out)
    (hModFit : Fits W (x.regs 14 + stageFieldDegree (jStar + depth)))
    (hModBound : x.regs 14 + stageFieldDegree (jStar + depth) < L)
    (hModBefore : x.regs 14 + stageFieldDegree (jStar + depth) < out)
    (hKeep : keep ≤ x.regs 14) (hRootKeep : root + nodeWorkspaceWords jStar depth ≤ keep)
    (hFit : Fits W (out + 2 ^ depth + 3 * terminalArithmeticCapacity (jStar + depth) + 2))
    (hWords : Block.HoldsList root (decodedPathOfTrace depth trace).workspaceWords x.mem) :
    ∃ y, ExecWithin W (prepTerminalRowsCode jStar) x y
        (modulusTableTime (stageFieldDegree (jStar + depth)) + terminalWeightArrayBudget jStar depth + 17) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      ∀ a < keep, y.mem a = x.mem a := by
  let top := jStar + depth
  let span := nodeWorkspaceWords jStar depth
  let m := stageFieldDegree top
  let d := 2 ^ depth
  obtain ⟨a, ha, ha74, ha75, haMem, haRegs⟩ := prep_terminal_mod_args_exec hDepth hDegree
  obtain ⟨b, hb, ⟨hbMod, hbFrame, _, _, _⟩, hbRegs⟩ := TreeMain.execBounded_rename_post
    (Fin.natAdd_injective 15 74) (modulus_table_code_execBounded hDegree hModFit hModBound ha74 ha75)
  have hbLow (i : Fin 89) (hi : i.val < 74) : b.regs i = x.regs i :=
    (hbRegs i (fun j hj => by have hh := congrArg Fin.val hj; change 74 + j.val = i.val at hh; omega)).trans (haRegs i hi)
  have hbTerms : b.regs 67 = d := (hbLow 67 (by decide)).trans hd
  have hbOut : b.regs 68 = out := (hbLow 68 (by decide)).trans hOut
  obtain ⟨c, hc, hcResult, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 74 15)
    (prep_terminal_arithmetic_code_execWithin hW ((hbLow 66 (by decide)).trans hDepth) hbTerms hbOut hFit)
  have hc14 : c.regs 14 = x.regs 14 :=
    (hcResult.registers 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hbLow 14 (by decide))
  have hc64 : c.regs 64 = root :=
    (hcResult.registers 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbLow 64 (by decide)).trans hRoot)
  have hc65 : c.regs 65 = span :=
    (hcResult.registers 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbLow 65 (by decide)).trans hSpan)
  have hc66 : c.regs 66 = depth :=
    (hcResult.registers 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbLow 66 (by decide)).trans hDepth)
  have hc67 : c.regs 67 = d :=
    (hcResult.registers 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbTerms
  have hc68 : c.regs 68 = out :=
    (hcResult.registers 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbOut
  have hc15 : c.regs 15 = out + d := hcResult.nodes
  have hcMem : c.mem = b.mem := hcResult.memory
  have hbKeep (addr : ℕ) (hAddr : addr < keep) : b.mem addr = x.mem addr :=
    (hbFrame addr (Or.inl (by omega))).trans (congrFun haMem addr)
  have hLen := (geometryWorkspace_decodedPathOfTrace hstages trace ht).length_words
  have hcWords : HasWorkspaceWords c.mem root (decodedPathOfTrace depth trace).workspaceWords := by
    intro i hi
    have hAddr : root + i < keep := by rw [hLen] at hi; omega
    rw [hcMem, hbKeep _ hAddr]
    exact hWords.get i hi
  have hcReady := prep_terminal_arithmetic_ready hcResult hDegree hWidth
    ((hbLow 14 (by decide)).symm ▸ hModFit) ((hbLow 14 (by decide)).symm ▸ hbMod)
    ((hbLow 14 (by decide)).symm ▸ hModBefore) (hRootKeep.trans (by omega)) hFit
  have hArrayFit : Fits W (out + 2 ^ depth) := hFit.of_le (by omega)
  have hRootOut : root + nodeWorkspaceWords jStar depth ≤ out := by
    have hModOut : x.regs 14 ≤ out := by
      have h := hModBefore
      omega
    exact hRootKeep.trans (hKeep.trans hModOut)
  have hReady : TerminalArithmeticReady W (jStar + depth) root (nodeWorkspaceWords jStar depth)
      (((c.comap prepTerminalRunBank).comap terminalArrayBank).comap terminalAuxBank) := hcReady
  have hExec := terminalWeightArrayCode_execWithin (x := c.comap prepTerminalRunBank)
    hstages hnodes trace hW hc64 hc65 hc66 hc67 hc68 hArrayFit hRootOut (hc14.symm ▸ hModBefore) hc15.ge hcWords hLen hReady
  obtain ⟨y, hy, ⟨hyValue, hyMem⟩, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 72 17) hExec
  refine ⟨y, (ha.within.seq (hb.toExecWithin.seq (hc.seq hy))).mono (by omega), hyValue, ?_⟩
  intro i hi
  exact (hyMem i (by omega)).trans ((congrFun hcMem i).trans (hbKeep i hi))

open Cslib.WordRAM TreeBuild Summaries

/-- The fixed sequence uses the same guarded single-row step at each ancestor.
A failed check stops later row calls and retains the rejection flag. -/
theorem prep_component_ancestors_code_execWithin {W jStar done T : ℕ}
    (P : ℕ → Data 144 → Prop) {x : Data 144} (hInitial : P 0 x)
    (hOne : ∀ i a, P i a → a.regs 131 = 1)
    (hStep : ∀ i < done, ∀ a, P i a → a.regs 94 = 1 →
      ∃ y, ExecWithin W (.seq (prepComponentSelectRowCode i)
        ((prepComponentDriverCode jStar).rename (Fin.castAdd 16))) a y T ∧ P (i + 1) y)
    (hSkip : ∀ i < done, ∀ a, P i a → a.regs 94 ≠ 1 → P (i + 1) a) :
    ∃ y, ExecWithin W (prepComponentAncestorsCode jStar done) x y ((T + 3) * done + 1) ∧ P done y := by
  induction done with
  | zero =>
    refine ⟨x, ?_, hInitial⟩
    simpa only [prepComponentAncestorsCode, Nat.mul_zero, Nat.zero_add, Data.set, Function.update_eq_self] using
      (ExecWithin.copy (B := Basis.standard) (w := W) (x := x) (d := 94) (s := 94))
  | succ done ih =>
    obtain ⟨a, ha, haP⟩ := ih (fun i hi => hStep i (hi.trans (Nat.lt_succ_self _)))
      (fun i hi => hSkip i (hi.trans (Nat.lt_succ_self _)))
    have haOne := hOne done a haP
    have hCond : (Cond.eq (94 : Fin 144) 131).Holds a ↔ a.regs 94 = 1 := by rw [Cond.holds_eq, haOne]
    by_cases hv : a.regs 94 = 1
    · obtain ⟨y, hy, hyP⟩ := hStep done (Nat.lt_succ_self _) a haP hv
      refine ⟨y, (ha.seq (hy.branch_pos (neg := .op (.copy 94 94)) (hCond.mpr hv))).mono ?_, hyP⟩
      rw [Nat.mul_succ]
      omega
    · have hd : ExecWithin W (.op (.copy 94 94) : Code Basis.standard 144) a a 1 := by
        simpa only [Data.set, Function.update_eq_self] using
          (ExecWithin.copy (B := Basis.standard) (w := W) (x := a) (d := 94) (s := 94))
      refine ⟨a, (ha.seq (hd.branch_neg (pos := .seq (prepComponentSelectRowCode done)
        ((prepComponentDriverCode jStar).rename (Fin.castAdd 16))) (hv ∘ hCond.mp))).mono ?_,
        hSkip done (Nat.lt_succ_self _) a haP hv⟩
      rw [Nat.mul_succ]
      omega

/-- The fixed sequence uses the same guarded single-row step at each ancestor.
A failed check stops later row calls and retains the rejection flag. -/
theorem prep_component_ancestors_code_execBounded {W L jStar done T : ℕ}
    (P : ℕ → Data 144 → Prop) {x : Data 144} (hInitial : P 0 x)
    (hOne : ∀ i a, P i a → a.regs 131 = 1)
    (hStep : ∀ i < done, ∀ a, P i a → a.regs 94 = 1 →
      ∃ y, ExecBounded W L (.seq (prepComponentSelectRowCode i)
        ((prepComponentDriverCode jStar).rename (Fin.castAdd 16))) a y T ∧ P (i + 1) y)
    (hSkip : ∀ i < done, ∀ a, P i a → a.regs 94 ≠ 1 → P (i + 1) a) :
    ∃ y, ExecBounded W L (prepComponentAncestorsCode jStar done) x y ((T + 3) * done + 1) ∧ P done y := by
  induction done with
  | zero =>
    refine ⟨x, ?_, hInitial⟩
    simpa only [prepComponentAncestorsCode, Nat.mul_zero, Nat.zero_add, Data.set, Function.update_eq_self] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 94) (s := 94))
  | succ done ih =>
    obtain ⟨a, ha, haP⟩ := ih (fun i hi => hStep i (hi.trans (Nat.lt_succ_self _)))
      (fun i hi => hSkip i (hi.trans (Nat.lt_succ_self _)))
    have haOne := hOne done a haP
    have hCond : (Cond.eq (94 : Fin 144) 131).Holds a ↔ a.regs 94 = 1 := by rw [Cond.holds_eq, haOne]
    by_cases hv : a.regs 94 = 1
    · obtain ⟨y, hy, hyP⟩ := hStep done (Nat.lt_succ_self _) a haP hv
      refine ⟨y, (ha.seq (hy.branch_pos (neg := .op (.copy 94 94)) (hCond.mpr hv))).mono ?_, hyP⟩
      rw [Nat.mul_succ]
      omega
    · have hd : ExecBounded W L (.op (.copy 94 94) : Code Basis.standard 144) a a 1 := by
        simpa only [Data.set, Function.update_eq_self] using
          (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a) (d := 94) (s := 94))
      refine ⟨a, (ha.seq (hd.branch_neg (pos := .seq (prepComponentSelectRowCode done)
        ((prepComponentDriverCode jStar).rename (Fin.castAdd 16))) (hv ∘ hCond.mp))).mono ?_,
        hSkip done (Nat.lt_succ_self _) a haP hv⟩
      rw [Nat.mul_succ]
      omega


open Cslib.WordRAM TreeBuild Summaries

/-- The row driver’s writes lie in its path slice and its five-word header. -/
theorem prep_component_step_execBounded {W L H J jStar count slot : ℕ} (i : Fin count)
    {x : Data 144} (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hRegs : PrepComponentLayoutRegisters H J jStar count slot x)
    (hTop : jStar < J - i.val * jStar)
    (hWidth : lagrangeWidth (J - i.val * jStar) < W) (hField : 2 * (J - i.val * jStar) + 2 < W)
    (hShift : Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar count ≤ L)
    (hRows : ∀ j : Fin 6, x.mem (H + 6 * i.val + j.val) = componentRow J jStar i.val
      (componentPairDigit J jStar count slot i) j) :
    let depth := J - i.val * jStar - jStar
    let digit := componentPairDigit J jStar count slot i
    ∃ y, ExecBounded W L (.seq (prepComponentSelectRowCode i.val)
          ((prepComponentDriverCode jStar).rename (Fin.castAdd 16))) x y
        (11 + (22 + readComponentGeometryTime jStar depth + (6 * lagrangeWidth (J - i.val * jStar) + 24))) ∧
      (∀ j : Fin 144, 128 ≤ j.val → y.regs j = x.regs j) ∧
      (y.regs 94 = 1 ↔ ComponentDigitAccepted J jStar i.val digit trunc hStar) ∧
      (y.regs 94 = 1 → y.mem (prepComponentHeaderBase H count + 5 * i.val) = 1) ∧
      (∀ {n j : ℕ} (u : TaskAt n J jStar i.val j) (tower : Legacy.Statements.lem_tower) (hj : jStar < j)
        (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels),
        ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val = digit →
        let stage := certifiedStage trunc hStar hj
        let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
        let geom := prepComponentGeometryBase H J jStar count i.val
        Block.HoldsList (prepComponentCandidateBase H J jStar count i.val + 1) path.workspaceWords y.mem ∧
        Block.HoldsList geom (path.geometryWords jStar) y.mem ∧
        Block.HoldsList (prepComponentHeaderBase H count + 5 * i.val)
          (componentGeometryHeader jStar (j - jStar) geom path.sharedMask).words y.mem) ∧
      ∀ addr, (addr < prepComponentCandidateBase H J jStar count i.val ∨
          prepComponentCandidateBase H J jStar count (i.val + 1) ≤ addr) →
        (addr < prepComponentHeaderBase H count + 5 * i.val ∨ prepComponentHeaderBase H count + 5 * (i.val + 1) ≤ addr) →
        y.mem addr = x.mem addr := by
  dsimp only
  let top := J - i.val * jStar
  let digit := componentPairDigit J jStar count slot i
  let pBase := prepComponentCandidateBase H J jStar count i.val
  let next := prepComponentCandidateBase H J jStar count (i.val + 1)
  let hBase := prepComponentHeaderBase H count + 5 * i.val
  have hPathSpan := prep_component_path_bounds H J jStar count i.val top (Nat.sub_le ..) hTop.le
  have hP : pBase = H + 17 * count + i.val * prepComponentPathStride J jStar := rfl
  have hHdr : hBase = H + 6 * count + 5 * i.val := rfl
  have hNext : next ≤ prepComponentModuliBase H J jStar count := by
    unfold next prepComponentModuliBase prepComponentCandidateBase
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _
  have hJoin : pBase + 1 ≤ next := by
    unfold pBase next prepComponentCandidateBase
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hs : 1 ≤ prepComponentPathStride J jStar := by unfold prepComponentPathStride; omega
    omega
  have hHeaderEnd : hBase + 5 ≤ pBase := by have hi := i.isLt; omega
  have hRowEnd : H + 6 * i.val + 5 ≤ pBase := by have hi := i.isLt; omega
  have hDigits := (component_pair_digit_lt J jStar count slot i).trans_le (component_pair_radix_le J jStar count i)
  have hDigitsFit := hComp.of_le hDigits.le
  have hPathSize := (prep_component_path_width i rfl hStar hComp).le
  obtain ⟨a, ha, haRegs, haMem⟩ := prep_component_select_row_code_execWithin hRegs i.isLt (hFit.of_le hBound)
  have haRows (j : Fin 6) : (a.comap (Fin.castAdd 16)).mem ((a.comap (Fin.castAdd 16)).regs 104 + j.val) =
      componentRow J jStar i.val digit j := by
    change a.mem (a.regs 104 + j.val) = _
    rw [haRegs.component, haMem]
    exact hRows j
  have haRowEnd : Fits W ((a.comap (Fin.castAdd 16)).regs 104 + 5) := by
    change Fits W (a.regs 104 + 5)
    rw [haRegs.component]
    exact hFit.of_le (hRowEnd.trans ((Nat.le_add_right pBase 1).trans (hJoin.trans (hNext.trans hBound))))
  have haCandidate : Fits W ((a.comap (Fin.castAdd 16)).regs 105 + 1) := by
    change Fits W (a.regs 105 + 1)
    rw [haRegs.candidate]
    exact hFit.of_le (hJoin.trans (hNext.trans hBound))
  have haRowBelow : a.regs 104 + 5 < L := by
    rw [haRegs.component]
    exact hRowEnd.trans_lt ((Nat.lt_succ_self pBase).trans_le (hJoin.trans (hNext.trans hBound)))
  have haCandidateBelow : a.regs 105 < L := by
    rw [haRegs.candidate]
    exact (Nat.lt_succ_self pBase).trans_le (hJoin.trans (hNext.trans hBound))
  obtain ⟨y, hy, hyResult, hyRegs⟩ := TreeMain.execBounded_rename_post (Fin.castAdd_injective 128 16)
    (prep_component_driver_code_execBounded trunc hStar hTop hWidth hPathSize haRows haRowEnd haCandidate hDigitsFit hShift
      (fun v hv hm => prep_component_space_of_layout (Nat.sub_le ..) hTop hWidth hField hFit hPathSize
        (hDigitsFit.of_le (Nat.div_le_self ..)) haRegs.candidate haRegs.stack haRegs.geometry haRegs.ancestry
        (haRegs.header.symm ▸ hHeaderEnd) (hNext.trans hBound) hv hm) haRowBelow haCandidateBelow)
  have haBounded : ExecBounded W L (prepComponentSelectRowCode i.val) x a 11 :=
    ExecBounded.of_execWithin_regOnly (by simp [prepComponentSelectRowCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) ha
  refine ⟨y, haBounded.seq hy, ?_, hyResult.valid, ?_, ?_, ?_⟩
  · intro j hj
    have hLow (k : Fin 128) : k.castAdd 16 ≠ j := by
      intro h
      have he := congrArg Fin.val h
      change k.val = j.val at he
      have := k.isLt
      omega
    refine (hyRegs j hLow).trans (ha.regs_eq ?_)
    have hk (k : Fin 144) (hi : k.val < 128) : k ≠ j := by
      intro he
      exact (Nat.not_lt_of_ge hj) (he ▸ hi)
    simp [prepComponentSelectRowCode, Code.Preserves, Op.dest, Op.bin,
      rowBase, candidateBase, stackBase, geometryBase, ancestryBase, pathHeader,
      hk 104 (by decide), hk 105 (by decide), hk 106 (by decide), hk 107 (by decide), hk 108 (by decide), hk 109 (by decide)]
  · intro h
    have he := hyResult.headerAccepted h
    change y.mem (a.regs 109) = 1 at he
    rwa [haRegs.header] at he
  · intro n j u tower hj p hp
    obtain ⟨hpre, hgeo, hheader⟩ := hyResult.occupied u tower hj p hp
    change Block.HoldsList (a.regs 105 + 1) _ y.mem at hpre
    change Block.HoldsList (a.regs 107) _ y.mem at hgeo
    change Block.HoldsList (a.regs 109) (componentGeometryHeader jStar (j - jStar) (a.regs 107) _).words y.mem at hheader
    rw [haRegs.candidate] at hpre
    rw [haRegs.geometry] at hgeo
    rw [haRegs.header, haRegs.geometry] at hheader
    exact ⟨hpre, hgeo, hheader⟩
  · intro addr hPath hHead
    have hOut (s e : ℕ) (hb : pBase ≤ s) (he : e ≤ next) : addr < s ∨ e ≤ addr :=
      hPath.imp (fun h => h.trans_le hb) (fun h => he.trans h)
    have hStack : pBase ≤ prepComponentStackBase H J jStar count i.val := by
      unfold prepComponentStackBase pBase
      omega
    have hGeo : pBase ≤ prepComponentGeometryBase H J jStar count i.val :=
      hStack.trans (Nat.le_add_right ..)
    have hAnc : pBase ≤ prepComponentAncestryBase H J jStar count i.val :=
      hGeo.trans (Nat.le_add_right ..)
    have hd1 := hPathSpan.preorder.trans ((Nat.le_add_right ..).trans (hPathSpan.stack.trans
      ((Nat.le_add_right ..).trans (hPathSpan.geometry.trans ((Nat.le_add_right ..).trans hPathSpan.ancestry)))))
    have hd2 := hPathSpan.stack.trans ((Nat.le_add_right ..).trans (hPathSpan.geometry.trans
      ((Nat.le_add_right ..).trans hPathSpan.ancestry)))
    have hd3 := hPathSpan.geometry.trans ((Nat.le_add_right ..).trans hPathSpan.ancestry)
    have hNe : addr ≠ a.regs 105 := by rw [haRegs.candidate]; omega
    have hm := hyResult.outside addr hNe
      (haRegs.candidate.symm ▸ hOut _ _ (Nat.le_add_right pBase 1) hd1)
      (haRegs.stack.symm ▸ hOut _ _ hStack hd2) (haRegs.geometry.symm ▸ hOut _ _ hGeo hd3)
      (haRegs.ancestry.symm ▸ hOut _ _ hAnc hPathSpan.ancestry)
      (haRegs.header.symm ▸ hHead.imp id (by rw [Nat.mul_succ]; exact id))
    exact hm.trans (congrFun haMem addr)

/-- The row driver’s writes lie in its path slice and its five-word header. -/
theorem prep_component_step_execWithin {W L H J jStar count slot : ℕ} (i : Fin count)
    {x : Data 144} (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hRegs : PrepComponentLayoutRegisters H J jStar count slot x)
    (hTop : jStar < J - i.val * jStar)
    (hWidth : lagrangeWidth (J - i.val * jStar) < W) (hField : 2 * (J - i.val * jStar) + 2 < W)
    (hShift : Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar count ≤ L)
    (hRows : ∀ j : Fin 6, x.mem (H + 6 * i.val + j.val) = componentRow J jStar i.val
      (componentPairDigit J jStar count slot i) j) :
    let depth := J - i.val * jStar - jStar
    let digit := componentPairDigit J jStar count slot i
    ∃ y, ExecWithin W (.seq (prepComponentSelectRowCode i.val)
          ((prepComponentDriverCode jStar).rename (Fin.castAdd 16))) x y
        (11 + (22 + readComponentGeometryTime jStar depth + (6 * lagrangeWidth (J - i.val * jStar) + 24))) ∧
      (∀ j : Fin 144, 128 ≤ j.val → y.regs j = x.regs j) ∧
      (y.regs 94 = 1 ↔ ComponentDigitAccepted J jStar i.val digit trunc hStar) ∧
      (y.regs 94 = 1 → y.mem (prepComponentHeaderBase H count + 5 * i.val) = 1) ∧
      (∀ {n j : ℕ} (u : TaskAt n J jStar i.val j) (tower : Legacy.Statements.lem_tower) (hj : jStar < j)
        (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels),
        ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val = digit →
        let stage := certifiedStage trunc hStar hj
        let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
        let geom := prepComponentGeometryBase H J jStar count i.val
        Block.HoldsList (prepComponentCandidateBase H J jStar count i.val + 1) path.workspaceWords y.mem ∧
        Block.HoldsList geom (path.geometryWords jStar) y.mem ∧
        Block.HoldsList (prepComponentHeaderBase H count + 5 * i.val)
          (componentGeometryHeader jStar (j - jStar) geom path.sharedMask).words y.mem) ∧
      ∀ addr, (addr < prepComponentCandidateBase H J jStar count i.val ∨
          prepComponentCandidateBase H J jStar count (i.val + 1) ≤ addr) →
        (addr < prepComponentHeaderBase H count + 5 * i.val ∨ prepComponentHeaderBase H count + 5 * (i.val + 1) ≤ addr) →
        y.mem addr = x.mem addr := by
  obtain ⟨y, hy, hr, hv, hh, ho, hm⟩ := prep_component_step_execBounded i trunc hStar hRegs hTop
    hWidth hField hShift hComp hFit hBound hRows
  exact ⟨y, hy.toExecWithin, hr, hv, hh, ho, hm⟩

/-- A decoded row retains the canonical preorder, the geometry words and the
normalizer header for the pair at that component digit. -/
structure PrepComponentRowAt (H J jStar count slot : ℕ) (i : Fin count)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (mem : ℕ → ℕ) : Prop where
  header : mem (prepComponentHeaderBase H count + 5 * i.val) = 1
  occupied : ∀ {n j : ℕ} (u : TaskAt n J jStar i.val j)
    (tower : Legacy.Statements.lem_tower) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels),
    ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val = componentPairDigit J jStar count slot i →
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    let geom := prepComponentGeometryBase H J jStar count i.val
    Block.HoldsList (prepComponentCandidateBase H J jStar count i.val + 1) path.workspaceWords mem ∧
      Block.HoldsList geom (path.geometryWords jStar) mem ∧
      Block.HoldsList (prepComponentHeaderBase H count + 5 * i.val)
        (componentGeometryHeader jStar (j - jStar) geom path.sharedMask).words mem

private theorem prep_component_candidate_mono (H J jStar count : ℕ) :
    Monotone (prepComponentCandidateBase H J jStar count) := by
  intro i k hik
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hik) _

private theorem PrepComponentLayoutRegisters.frame {H J jStar count slot : ℕ} {x y : Data 144}
    (h : PrepComponentLayoutRegisters H J jStar count slot x)
    (hr : ∀ i : Fin 144, 128 ≤ i.val → y.regs i = x.regs i) :
    PrepComponentLayoutRegisters H J jStar count slot y := by
  obtain ⟨h128, h129, h130, h131, h132, h133, h134, h136, h137, h138, h139, h140, h141⟩ := h
  exact ⟨(hr _ (by decide)).trans h128, (hr _ (by decide)).trans h129, (hr _ (by decide)).trans h130,
    (hr _ (by decide)).trans h131, (hr _ (by decide)).trans h132, (hr _ (by decide)).trans h133,
    (hr _ (by decide)).trans h134, (hr _ (by decide)).trans h136, (hr _ (by decide)).trans h137,
    (hr _ (by decide)).trans h138, (hr _ (by decide)).trans h139, (hr _ (by decide)).trans h140,
    (hr _ (by decide)).trans h141⟩

private theorem PrepComponentRowAt.frame {H J jStar count slot : ℕ} {i : Fin count}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {m m' : ℕ → ℕ}
    (h : PrepComponentRowAt H J jStar count slot i trunc hStar m)
    (hPath : ∀ a, prepComponentCandidateBase H J jStar count i.val ≤ a →
      a < prepComponentCandidateBase H J jStar count (i.val + 1) → m' a = m a)
    (hHeader : ∀ a, prepComponentHeaderBase H count + 5 * i.val ≤ a →
      a < prepComponentHeaderBase H count + 5 * (i.val + 1) → m' a = m a) :
    PrepComponentRowAt H J jStar count slot i trunc hStar m' := by
  refine ⟨(hHeader _ le_rfl (by rw [Nat.mul_succ]; omega)).trans h.header, ?_⟩
  intro n j u tower hj p hp
  let stage := certifiedStage trunc hStar hj
  have hShape := geometryWorkspace_decodedPathOfTrace stage.trace_valid.1 (stage.trace.label p.1).val
    (stage.trace.label p.1).property
  have hBounds := prep_component_path_bounds H J jStar count i.val j
    (u.stage_eq.le.trans (Nat.sub_le ..)) hj.le
  obtain ⟨hPre, hGeo, hHead⟩ := h.occupied u tower hj p hp
  dsimp only at hPre hGeo hHead ⊢
  have hs := hBounds.stack
  have hg := hBounds.geometry
  have ha := hBounds.ancestry
  have hp' := hBounds.preorder
  have hSta : prepComponentCandidateBase H J jStar count i.val ≤ prepComponentStackBase H J jStar count i.val := by
    unfold prepComponentStackBase
    omega
  have hGeoBase : prepComponentCandidateBase H J jStar count i.val ≤ prepComponentGeometryBase H J jStar count i.val :=
    hSta.trans (Nat.le_add_right ..)
  refine ⟨hPre.frame ?_, hGeo.frame ?_, hHead.frame ?_⟩
  · intro a hlo hhi
    rw [hShape.length_words] at hhi
    exact hPath a (by omega) (by omega)
  · intro a hlo hhi
    rw [hShape.geometry_length] at hhi
    exact hPath a (hGeoBase.trans hlo) (by omega)
  · intro a hlo hhi
    change a < prepComponentHeaderBase H count + 5 * i.val + 5 at hhi
    apply hHeader a hlo
    rw [Nat.mul_succ]
    exact hhi

/-- Later scratch writes can preserve a decoded ancestor by keeping the
memory preceding its modulus table. -/
theorem PrepComponentRowAt.frame_before_moduli {H J jStar count slot : ℕ} {i : Fin count}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {m m' : ℕ → ℕ}
    (h : PrepComponentRowAt H J jStar count slot i trunc hStar m)
    (hMem : ∀ a < prepComponentModuliBase H J jStar count, m' a = m a) :
    PrepComponentRowAt H J jStar count slot i trunc hStar m' := by
  apply h.frame
  · intro a _ ha
    have hEnd : prepComponentCandidateBase H J jStar count (i.val + 1) ≤ prepComponentModuliBase H J jStar count :=
      prep_component_candidate_mono H J jStar count (Nat.succ_le_of_lt i.isLt)
    exact hMem a (ha.trans_le hEnd)
  · intro a _ ha
    apply hMem a
    have hEnd := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt i.isLt)
    unfold prepComponentHeaderBase at ha
    unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega

/-- The guarded ancestor sweep retains every successful row and identifies the
conjunction of validity checks for the selected padded component slot. -/
structure PrepComponentAncestorsResult (H J jStar count slot done : ℕ) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (origin x : Data 144) : Prop where
  layout : PrepComponentLayoutRegisters H J jStar count slot x
  valid : x.regs 94 = 1 ↔ ∀ i : Fin count, i.val < done →
    ComponentDigitAccepted J jStar i.val (componentPairDigit J jStar count slot i) trunc hStar
  rows : ∀ i : Fin count, i.val < done → x.regs 94 = 1 →
    PrepComponentRowAt H J jStar count slot i trunc hStar x.mem
  component : ∀ (i : Fin count) (field : Fin 6), x.mem (H + 6 * i.val + field.val) =
    componentRow J jStar i.val (componentPairDigit J jStar count slot i) field
  preservedPrefix : ∀ a < H, x.mem a = origin.mem a

set_option maxHeartbeats 1150000 in
theorem prep_component_ancestors_ready_execBounded {W L H J jStar count slot T : ℕ} {x : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x) (hValid : x.regs 94 = 1)
    (hStage : count * jStar < J)
    (hWidth : lagrangeWidth J < W) (hField : 2 * J + 2 < W)
    (hShift : ∀ i : Fin count, Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar count ≤ L)
    (hRows : ∀ (i : Fin count) (field : Fin 6), x.mem (H + 6 * i.val + field.val) =
      componentRow J jStar i.val (componentPairDigit J jStar count slot i) field)
    (hTime : ∀ i : Fin count,
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
        (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T) :
    ∃ y, ExecBounded W L (prepComponentAncestorsCode jStar count) x y ((T + 3) * count + 1) ∧
      PrepComponentAncestorsResult H J jStar count slot count trunc hStar x y := by
  let P := fun done => PrepComponentAncestorsResult H J jStar count slot done trunc hStar x
  refine prep_component_ancestors_code_execBounded P ⟨hLayout, ?_, ?_, hRows, fun _ _ => rfl⟩
    (fun _ _ h => h.layout.one) ?_ ?_
  · simp only [hValid, true_iff]
    exact fun i hi => (Nat.not_lt_zero _ hi).elim
  · exact fun i hi => (Nat.not_lt_zero _ hi).elim
  · intro k hk a hA hAccepted
    let i : Fin count := ⟨k, hk⟩
    have hTop : jStar < J - i.val * jStar := by
      have hm : (i.val + 1) * jStar ≤ count * jStar := Nat.mul_le_mul_right _ i.isLt
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    have hTopWidth : lagrangeWidth (J - i.val * jStar) < W :=
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (Nat.sub_le ..) 1)) 1).trans_lt hWidth
    obtain ⟨y, hy, hyReg, hyValid, hyHeader, hyUsed, hyFrame⟩ := prep_component_step_execBounded i trunc hStar
      hA.layout hTop hTopWidth (by have := Nat.sub_le J (i.val * jStar); omega) (hShift i) hComp hFit hBound (hA.component i)
    have hAll := hA.valid.mp hAccepted
    have hOld (a₀ : ℕ) (ha' : a₀ < H + 6 * count) : y.mem a₀ = a.mem a₀ := by
      apply hyFrame
      · left
        change a₀ < H + 17 * count + i.val * prepComponentPathStride J jStar
        omega
      · left
        change a₀ < H + 6 * count + 5 * i.val
        omega
    refine ⟨y, hy.mono (hTime i), ⟨hA.layout.frame hyReg, ?_, ?_, ?_, ?_⟩⟩
    · refine hyValid.trans ⟨?_, fun h => h i (Nat.lt_succ_self _)⟩
      intro h j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact hAll j hj'
      · obtain rfl : j = i := Fin.ext hj'
        exact h
    · intro j hj hyFlag
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · refine (hA.rows j hj' hAccepted).frame ?_ ?_
        · intro p _ hp
          apply hyFrame p (Or.inl (hp.trans_le (prep_component_candidate_mono H J jStar count hj')))
          right
          have hJp : H + 17 * count ≤ p := (Nat.le_add_right ..).trans ‹prepComponentCandidateBase H J jStar count j.val ≤ p›
          change H + 6 * count + 5 * (i.val + 1) ≤ p
          omega
        · intro p _ hp
          apply hyFrame p
          · left
            change p < H + 17 * count + i.val * prepComponentPathStride J jStar
            unfold prepComponentHeaderBase at hp
            have := j.isLt
            omega
          · left
            unfold prepComponentHeaderBase at hp ⊢
            change p < H + 6 * count + 5 * k
            omega
      · obtain rfl : j = i := Fin.ext hj'
        exact ⟨hyHeader hyFlag, hyUsed⟩
    · intro j field
      rw [hOld]
      · exact hA.component j field
      · have := j.isLt
        have := field.isLt
        omega
    · intro p hp
      exact (hOld p (by omega)).trans (hA.preservedPrefix p hp)
  · intro k hk a hA hv
    refine ⟨hA.layout, ⟨fun h => (hv h).elim, ?_⟩, fun _ _ h => (hv h).elim, hA.component, hA.preservedPrefix⟩
    intro h
    exact hA.valid.mpr fun i hi => h i (hi.trans (Nat.lt_succ_self _))

set_option maxHeartbeats 1150000 in
theorem prep_component_ancestors_ready_execWithin {W L H J jStar count slot T : ℕ} {x : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x) (hValid : x.regs 94 = 1)
    (hStage : count * jStar < J)
    (hWidth : lagrangeWidth J < W) (hField : 2 * J + 2 < W)
    (hShift : ∀ i : Fin count, Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar count ≤ L)
    (hRows : ∀ (i : Fin count) (field : Fin 6), x.mem (H + 6 * i.val + field.val) =
      componentRow J jStar i.val (componentPairDigit J jStar count slot i) field)
    (hTime : ∀ i : Fin count,
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
        (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T) :
    ∃ y, ExecWithin W (prepComponentAncestorsCode jStar count) x y ((T + 3) * count + 1) ∧
      PrepComponentAncestorsResult H J jStar count slot count trunc hStar x y := by
  obtain ⟨y, hy, result⟩ := prep_component_ancestors_ready_execBounded trunc hStar hLayout hValid hStage hWidth
    hField hShift hComp hFit hBound hRows hTime
  exact ⟨y, hy.toExecWithin, result⟩

/-- Interpret the five already-validated header words in memory. -/
def prepComponentHeaderAt (mem : ℕ → ℕ) (base : ℕ) : DescriptorGeometry :=
  ⟨mem base, mem (base + 1), mem (base + 2), mem (base + 3), mem (base + 4)⟩

private theorem prep_component_header_holds (mem : ℕ → ℕ) (base : ℕ) :
    Block.HoldsList base (prepComponentHeaderAt mem base).words mem := by
  change ∀ i : Fin 5, mem (base + i.val) = (prepComponentHeaderAt mem base).words[i.val]
  intro i
  fin_cases i <;> rfl

private theorem prep_component_header_eq {mem : ℕ → ℕ} {base : ℕ} {row : DescriptorGeometry}
    (h : Block.HoldsList base row.words mem) : prepComponentHeaderAt mem base = row := by
  obtain ⟨valid, mask, width, positions, count⟩ := row
  simp only [prepComponentHeaderAt, DescriptorGeometry.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h.get 0 (by simp [DescriptorGeometry.words])
  · exact h.get 1 (by simp [DescriptorGeometry.words])
  · exact h.get 2 (by simp [DescriptorGeometry.words])
  · exact h.get 3 (by simp [DescriptorGeometry.words])
  · exact h.get 4 (by simp [DescriptorGeometry.words])

/-- The decoder leaves a preorder, geometry and exact inverse descriptor at
each occupied ancestor. The validity register describes the whole component. -/
structure PrepComponentResult (H J jStar count slot : ℕ) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (origin x : Data 144) : Prop where
  layout : PrepComponentLayoutRegisters H J jStar count slot x
  valid : x.regs 94 = 1 ↔ ∀ i : Fin count,
    ComponentDigitAccepted J jStar i.val (componentPairDigit J jStar count slot i) trunc hStar
  occupied : ∀ i : Fin count, x.regs 94 = 1 → ∀ {n j : ℕ} (u : TaskAt n J jStar i.val j)
    (tower : Legacy.Statements.lem_tower) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels),
    ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val = componentPairDigit J jStar count slot i →
    let cfg := configuration tower trunc hStar
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    let geom := prepComponentGeometryBase H J jStar count i.val
    Block.HoldsList (prepComponentCandidateBase H J jStar count i.val + 1) path.workspaceWords x.mem ∧
    Block.HoldsList geom (path.geometryWords jStar) x.mem ∧
    Block.HoldsList (prepComponentDescriptorBase H count + 6 * i.val)
      (inverseTaskDescriptor u cfg hj p (geom + truncationBlocks j jStar)).words x.mem
  preservedPrefix : ∀ p < H, x.mem p = origin.mem p

private theorem prep_component_normalize_args_exec {W H J jStar count slot : ℕ} {x : Data 144}
    (h : PrepComponentLayoutRegisters H J jStar count slot x) :
    ∃ y, Exec W prepComponentNormalizeArgsCode x y 3 ∧ y.mem = x.mem ∧
      y.regs 2 = H ∧ y.regs 13 = prepComponentHeaderBase H count ∧ y.regs 14 = prepComponentDescriptorBase H count ∧
      ∀ j : Fin 144, 15 ≤ j.val → y.regs j = x.regs j := by
  unfold prepComponentNormalizeArgsCode
  wram_exec []
  refine ⟨rfl, h.base, h.headerBase, h.descriptorBase, ?_⟩
  intro j hj
  have hn (k : Fin 144) (hk : k.val < 15) : j ≠ k := by
    intro he
    exact (Nat.not_lt_of_ge hj) (he.symm ▸ hk)
  simp [Data.set, decodeRows, normalizeHeaders, normalizeDescriptors, hn 2 (by decide), hn 13 (by decide), hn 14 (by decide)]

set_option maxHeartbeats 1100000 in
/-- The exact accepted headers normalize to the inverse descriptors of the same
canonical pairs, while the preorders and position data remain available. -/
theorem prep_component_normalize_execWithin {W L H J jStar count slot : ℕ} {origin x : Data 144}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    (h : PrepComponentAncestorsResult H J jStar count slot count trunc hStar origin x)
    (hFit : Fits W L) (hBound : prepComponentPathBase H count ≤ L) :
    ∃ y, ExecWithin W (.branch (.eq (94 : Fin 144) 131)
      (.seq prepComponentNormalizeArgsCode ((normalizeComponentPathsCode count).rename (Fin.castAdd 129)))
      (.op (.copy 94 94))) x y (normalizeComponentPathsTime count + 5) ∧
      PrepComponentResult H J jStar count slot trunc hStar origin y := by
  have hCond : (Cond.eq (94 : Fin 144) 131).Holds x ↔ x.regs 94 = 1 := by rw [Cond.holds_eq, h.layout.one]
  by_cases hv : x.regs 94 = 1
  · obtain ⟨a, ha, haMem, ha2, ha13, ha14, haRegs⟩ := prep_component_normalize_args_exec (W := W) h.layout
    let coll := fun (i : Fin count) => componentRow J jStar i.val (componentPairDigit J jStar count slot i)
    let geom := fun (i : Fin count) => prepComponentHeaderAt a.mem (prepComponentHeaderBase H count + 5 * i.val)
    have hb : ComponentPathBuffers W L count ((a.comap (Fin.castAdd 129)).regs 2)
        ((a.comap (Fin.castAdd 129)).regs 13) ((a.comap (Fin.castAdd 129)).regs 14) := by
      change ComponentPathBuffers W L count (a.regs 2) (a.regs 13) (a.regs 14)
      rw [ha2, ha13, ha14]
      unfold prepComponentPathBase at hBound
      unfold prepComponentHeaderBase prepComponentDescriptorBase
      exact ⟨hFit.of_le (by omega), hFit.of_le (by omega), hFit.of_le (by omega), by omega, by omega, by omega,
        Or.inl le_rfl, Or.inl (by omega), Or.inl (by omega)⟩
    have hc (i : Fin count) (tag : Fin 6) : (a.comap (Fin.castAdd 129)).mem
        ((a.comap (Fin.castAdd 129)).regs 2 + 6 * i.val + tag.val) = coll i tag := by
      change a.mem (a.regs 2 + 6 * i.val + tag.val) = _
      rw [ha2, haMem]
      exact h.component i tag
    have hg (i : Fin count) : Block.HoldsList ((a.comap (Fin.castAdd 129)).regs 13 + 5 * i.val)
        (geom i).words (a.comap (Fin.castAdd 129)).mem := by
      change Block.HoldsList (a.regs 13 + 5 * i.val) (geom i).words a.mem
      rw [ha13]
      exact prep_component_header_holds a.mem (prepComponentHeaderBase H count + 5 * i.val)
    have hvg (i : Fin count) : (geom i).valid = 1 := by
      change a.mem (prepComponentHeaderBase H count + 5 * i.val) = 1
      rw [haMem]
      exact (h.rows i i.isLt hv).header
    obtain ⟨y, hy, ⟨_, _, _, hyRows, hyMem⟩, hyRegs⟩ := TreeMain.execBounded_rename_post
      (Fin.castAdd_injective 15 129) (normalize_component_paths_execBounded coll geom hb hc hg hvg)
    have keep (k : Fin 144) (hk : 15 ≤ k.val) : y.regs k = x.regs k :=
      (hyRegs k (fun j hj => by have he := congrArg Fin.val hj; change j.val = k.val at he; have := j.isLt; omega)).trans
        (haRegs k hk)
    have hyValid : y.regs 94 = 1 := (keep 94 (by decide)).trans hv
    have hyExact (p : ℕ) (hp : p < prepComponentDescriptorBase H count ∨ prepComponentPathBase H count ≤ p) :
        y.mem p = x.mem p := by
      have hh : prepComponentDescriptorBase H count + 6 * count = prepComponentPathBase H count := by
        unfold prepComponentDescriptorBase prepComponentPathBase
        omega
      apply Eq.trans (hyMem p ?_) (congrFun haMem p)
      change p < a.regs 14 ∨ a.regs 14 + 6 * count ≤ p
      rwa [ha14, hh]
    refine ⟨y, ((ha.within.seq hy.toExecWithin).branch_pos (neg := .op (.copy 94 94)) (hCond.mpr hv)).mono (by omega),
      ⟨h.layout.frame (fun i hi => keep i (by omega)), ?_, ?_, ?_⟩⟩
    · exact ⟨fun _ i => h.valid.mp hv i i.isLt, fun _ => hyValid⟩
    · intro i _ n j u tower hj p hp
      let stage := certifiedStage trunc hStar hj
      let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
      let g := prepComponentGeometryBase H J jStar count i.val
      obtain ⟨hPre, hGeo, hHead⟩ := (h.rows i i.isLt hv).occupied u tower hj p hp
      have hHead' : Block.HoldsList (prepComponentHeaderBase H count + 5 * i.val)
          (componentGeometryHeader jStar (j - jStar) g path.sharedMask).words a.mem := by rwa [haMem]
      have hGeom := prep_component_header_eq hHead'
      have hEq : descriptorWords (coll i) (geom i) =
          (inverseTaskDescriptor u (configuration tower trunc hStar) hj p (g + truncationBlocks j jStar)).words := by
        change descriptorWords (componentRow J jStar i.val (componentPairDigit J jStar count slot i))
          (prepComponentHeaderAt a.mem (prepComponentHeaderBase H count + 5 * i.val)) = _
        rw [← hp, hGeom, componentGeometryHeader, stage.trace.stage_eq]
        rw [(decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).2.1]
        exact inverse_task_descriptor_normalized u tower trunc hStar hj p
      refine ⟨hPre.frame ?_, hGeo.frame ?_, ?_⟩
      · intro v hlo _
        exact hyExact v (Or.inr ((Nat.le_add_right ..).trans (Nat.le_add_right ..) |>.trans hlo))
      · intro v hlo _
        apply hyExact v
        right
        exact (show prepComponentPathBase H count ≤ g from by
          unfold g prepComponentGeometryBase prepComponentStackBase prepComponentCandidateBase
          omega).trans hlo
      · have hh := hyRows i
        change Block.HoldsList (a.regs 14 + 6 * i.val) (descriptorWords (coll i) (geom i)) y.mem at hh
        rwa [ha14, hEq] at hh
    · intro p hp
      exact (hyExact p (Or.inl (hp.trans_le (Nat.le_add_right ..)))).trans (h.preservedPrefix p hp)
  · have hNo : ExecWithin W (.op (.copy 94 94) : Code Basis.standard 144) x x 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecWithin.copy (B := Basis.standard) (w := W) (x := x) (d := 94) (s := 94))
    refine ⟨x, (hNo.branch_neg (hv ∘ hCond.mp)).mono (by omega), ⟨h.layout, ?_, ?_, h.preservedPrefix⟩⟩
    · exact h.valid.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
    · intro _ he
      exact (hv he).elim

private theorem prep_component_decode_args_exec {W H J jStar count slot : ℕ} {x : Data 144}
    (h : PrepComponentLayoutRegisters H J jStar count slot x) :
    ∃ y, Exec W prepComponentDecodeArgsCode x y 3 ∧ y.mem = x.mem ∧
      y.regs 0 = J ∧ y.regs 1 = slot ∧ y.regs 2 = H ∧
      ∀ i : Fin 144, 13 ≤ i.val → y.regs i = x.regs i := by
  unfold prepComponentDecodeArgsCode
  wram_exec []
  refine ⟨rfl, h.stage, h.index, h.base, ?_⟩
  intro i hi
  have hn (k : Fin 144) (hk : k.val < 13) : i ≠ k := by
    intro he
    exact (Nat.not_lt_of_ge hi) (he.symm ▸ hk)
  simp [Data.set, decodeStage, decodeSlot, decodeRows, hn 0 (by decide), hn 1 (by decide), hn 2 (by decide)]

/-- The component row splitter reads and writes only addresses below the
caller's memory limit, preserving the input and answer prefix below `H`. -/
theorem prep_component_rows_code_execBounded {W L H J jStar count slot : ℕ} {x : Data 144}
    (hStage : count * jStar ≤ J) (hCount : 0 < count)
    (hBase : x.regs 128 = H) (hJ : x.regs 129 = J) (hSlot : x.regs 130 = slot) (hOne : x.regs 131 = 1)
    (hJFit : Fits W J) (hSlotBound : slot < 2 ^ componentBits J jStar count)
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hFitWorkspace : Fits W (prepComponentWorkspaceEnd H J jStar count))
    (hFit : Fits W L) (hRowsEnd : H + 6 * count ≤ L) :
    ∃ y, ExecBounded W L (prepComponentRowsCode jStar count) x y (35 + componentDecodeTime count) ∧
      PrepComponentLayoutRegisters H J jStar count slot y ∧ y.regs 94 = 1 ∧
      (∀ (i : Fin count) (field : Fin 6), y.mem (H + 6 * i.val + field.val) =
        componentRow J jStar i.val (componentPairDigit J jStar count slot i) field) ∧
      ∀ a, a < H ∨ H + 6 * count ≤ a → y.mem a = x.mem a := by
  have hCutoff : jStar ≤ J := (Nat.le_mul_of_pos_left _ hCount).trans hStage
  obtain ⟨a, ha, haState, haValid, haMem⟩ := prep_component_layout_code_execWithin hCutoff hCount hBase hJ hSlot hOne hFitWorkspace
  obtain ⟨b, hb, hbMem, hb0, hb1, hb2, hbRegs⟩ := prep_component_decode_args_exec (W := W) haState
  obtain ⟨y, hy, ⟨_, _, _, hyRows, hyMem⟩, hyRegs⟩ := TreeMain.execBounded_rename_post
    (Fin.castAdd_injective 13 131) (componentDecodeCode_execBounded (x := b.comap prepComponentDecodeBank)
      hb0 hStage hJFit (hb1.symm ▸ hSlotBound) hComp (hb2.symm ▸ hRowsEnd) (hb2.symm ▸ hFit.of_le hRowsEnd))
  have haBound : ExecBounded W L (prepComponentLayoutCode jStar count) x a 32 :=
    ExecBounded.of_execWithin_regOnly (by simp [prepComponentLayoutCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) ha
  have hbBound : ExecBounded W L prepComponentDecodeArgsCode a b 3 :=
    ExecBounded.of_execWithin_regOnly (by decide) hb.within
  have hyKeep (i : Fin 144) (hi : 13 ≤ i.val) : y.regs i = a.regs i := by
    refine (hyRegs i ?_).trans (hbRegs i hi)
    intro j h
    have hj := congrArg Fin.val h
    change j.val = i.val at hj
    have := j.isLt
    omega
  refine ⟨y, (haBound.seq (hbBound.seq hy)).mono (by omega),
    haState.frame (fun i hi => hyKeep i (by omega)), (hyKeep 94 (by decide)).trans haValid, ?_, ?_⟩
  · intro i field
    have hp := hyRows i field
    change y.mem (b.regs 2 + 6 * i.val + field.val) =
      componentRow J jStar i.val (componentPairDigit J jStar count (b.regs 1) i) field at hp
    rwa [hb2, hb1] at hp
  · intro p hp
    exact (hyMem p (hb2.symm ▸ hp)).trans (congrFun (hbMem.trans haMem) p)

/-- The packed component index is decoded, checked root to leaf and normalized
with all original database and output words framed below the component buffer. -/
theorem prep_component_code_execWithin {W L H J jStar count slot T : ℕ} {x : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hStage : count * jStar < J) (hCount : 0 < count)
    (hBase : x.regs 128 = H) (hJ : x.regs 129 = J) (hSlot : x.regs 130 = slot) (hOne : x.regs 131 = 1)
    (hJFit : Fits W J) (hSlotBound : slot < 2 ^ componentBits J jStar count)
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hWidth : lagrangeWidth J < W) (hField : 2 * J + 2 < W)
    (hShift : ∀ i : Fin count, Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hFit : Fits W L) (hBound : prepComponentWorkspaceEnd H J jStar count ≤ L)
    (hTime : ∀ i : Fin count,
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
        (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T) :
    ∃ y, ExecWithin W (prepComponentCode jStar count) x y
        (41 + componentDecodeTime count + ((T + 3) * count + 1) + normalizeComponentPathsTime count) ∧
      PrepComponentResult H J jStar count slot trunc hStar x y := by
  have hBefore : prepComponentPathBase H count ≤ prepComponentModuliBase H J jStar count := Nat.le_add_right ..
  have hModuli : prepComponentModuliBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  have hPath : prepComponentPathBase H count ≤ L := hBefore.trans (hModuli.trans hBound)
  have hRowsEnd : H + 6 * count ≤ L := (show H + 6 * count ≤ prepComponentPathBase H count from by
    unfold prepComponentPathBase
    omega).trans hPath
  obtain ⟨c, hc, hcLayout, hcValid, hcComponent, hcMem⟩ := prep_component_rows_code_execBounded
    hStage.le hCount hBase hJ hSlot hOne hJFit hSlotBound hComp (hFit.of_le hBound) hFit hRowsEnd
  obtain ⟨d, hd, hdRows⟩ := prep_component_ancestors_ready_execWithin trunc hStar hcLayout hcValid hStage hWidth hField
    hShift hComp hFit (hModuli.trans hBound) hcComponent hTime
  obtain ⟨y, hy, hyFinal⟩ := prep_component_normalize_execWithin hdRows hFit hPath
  refine ⟨y, (hc.toExecWithin.seq (hd.seq hy)).mono (by omega), ?_⟩
  exact ⟨hyFinal.layout, hyFinal.valid, hyFinal.occupied, fun p hp => (hyFinal.preservedPrefix p hp).trans (hcMem p (Or.inl hp))⟩

open Cslib.WordRAM DesignPIR.WordRAM Tables RamKit TwoServers TreeBuild Summaries SummariesAlt TreeMain

/-- The canonical leaf callback uses the component, terminal and inverse banks
separately from the region table and factor emitter. -/
def canonicalPrepRegionBanks : PrepRegionBanks 392 18 := consecutivePrepRegionBanks 18 281

def canonicalPrepComponentBank (i : Fin 144) : Fin 392 :=
  prepRegionExtraBank 18 281 (i.castAdd 137)

def canonicalPrepTerminalBank (i : Fin 89) : Fin 392 :=
  prepRegionExtraBank 18 281 ((i.natAdd 144).castAdd 48)

def canonicalPrepInverseBank (i : Fin 48) : Fin 392 :=
  prepRegionExtraBank 18 281 (i.natAdd 233)

private theorem canonicalPrepComponentBank_injective : Function.Injective canonicalPrepComponentBank := by
  intro i j h
  apply Fin.ext
  simpa [canonicalPrepComponentBank, prepRegionExtraBank] using congrArg Fin.val h

private theorem canonicalPrepTerminalBank_injective : Function.Injective canonicalPrepTerminalBank := by
  intro i j h
  apply Fin.ext
  simpa [canonicalPrepTerminalBank, prepRegionExtraBank] using congrArg Fin.val h

private theorem canonicalPrepInverseBank_injective : Function.Injective canonicalPrepInverseBank := by
  intro i j h
  apply Fin.ext
  simpa [canonicalPrepInverseBank, prepRegionExtraBank] using congrArg Fin.val h

def canonicalPrepRegionValid : Fin 392 := canonicalPrepComponentBank 94

theorem canonical_prep_region_initial_bank :
    PrepRegionInitialBank canonicalPrepRegionBanks canonicalPrepRegionValid canonicalPrepInverseBank := by
  refine ⟨canonicalPrepInverseBank_injective, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    rename_i hArg
    intro h
    have he := congrArg Fin.val h
    simp [canonicalPrepInverseBank, canonicalPrepRegionValid, canonicalPrepComponentBank,
      canonicalPrepRegionBanks, consecutivePrepRegionBanks, prepRegionExtraBank] at he
    omega

private abbrev canonicalPrepComponentSources : Fin 4 → Fin 392 :=
  ![canonicalPrepRegionBanks.leaf 24, canonicalPrepRegionBanks.leaf 0,
    canonicalPrepRegionBanks.leaf 27, canonicalPrepRegionBanks.leaf 30]

private abbrev canonicalPrepComponentDestinations : Fin 4 → Fin 392 :=
  ![canonicalPrepComponentBank 128, canonicalPrepComponentBank 129,
    canonicalPrepComponentBank 130, canonicalPrepComponentBank 131]

private def canonicalPrepComponentArgs : Code Basis.standard 392 :=
  copyBank canonicalPrepComponentSources canonicalPrepComponentDestinations (canonicalPrepRegionBanks.leaf 30)

private def canonicalPrepMaskReg : Fin 392 := canonicalPrepRegionBanks.emit (regionFactorOracleBank 18 15)
private def canonicalPrepScalarReg : Fin 392 := canonicalPrepRegionBanks.emit (regionFactorOracleBank 18 16)

private abbrev canonicalPrepTerminalSources : Fin 8 → Fin 392 :=
  ![canonicalPrepComponentBank 140, canonicalPrepComponentBank 105, canonicalPrepComponentBank 129,
    canonicalPrepRegionBanks.tabulate TabulateReg.degree, canonicalPrepComponentBank 141,
    canonicalPrepRegionBanks.leaf 30, canonicalPrepComponentBank 107, canonicalPrepComponentBank 141]

private abbrev canonicalPrepTerminalDestinations : Fin 8 → Fin 392 :=
  ![canonicalPrepTerminalBank 14, canonicalPrepTerminalBank 64, canonicalPrepTerminalBank 71,
    canonicalPrepTerminalBank 67, canonicalPrepTerminalBank 68,
    canonicalPrepTerminalBank 70, canonicalPrepMaskReg, canonicalPrepScalarReg]

private abbrev terminalPreorder : Fin 89 := 64
private abbrev terminalSpan : Fin 89 := 65
private abbrev terminalDepthArg : Fin 89 := 66
private abbrev terminalCountArg : Fin 89 := 67
private abbrev terminalSetupScratch : Fin 89 := 69
private abbrev terminalSetupOne : Fin 89 := 70
private abbrev terminalSetupStage : Fin 89 := 71

/-- Convert the selected row's candidate pointer to its preorder pointer and
compute the precise preorder span from the terminal count and depth. -/
def canonicalPrepTerminalSizes (jStar level : ℕ) : Code Basis.standard 89 :=
  ram[
    terminalPreorder ← terminalPreorder + terminalSetupOne;
    terminalSetupScratch ← #(level * jStar);
    terminalSetupStage ← terminalSetupStage - terminalSetupScratch;
    terminalSetupScratch ← #jStar;
    terminalDepthArg ← terminalSetupStage - terminalSetupScratch;
    terminalSetupScratch ← #5;
    terminalSetupStage ← terminalSetupScratch * terminalSetupStage;
    terminalSetupScratch ← #14;
    terminalSetupStage ← terminalSetupStage + terminalSetupScratch;
    terminalSetupScratch ← #(14 + 5 * jStar);
    terminalSpan ← terminalCountArg * terminalSetupScratch;
    terminalSpan ← terminalSpan - terminalSetupStage
  ]

private def canonicalPrepTerminalArgs (jStar level : ℕ) : Code Basis.standard 392 :=
  .seq (copyBank canonicalPrepTerminalSources canonicalPrepTerminalDestinations (canonicalPrepRegionBanks.leaf 30))
    ((canonicalPrepTerminalSizes jStar level).rename canonicalPrepTerminalBank)

private def canonicalPrepOccupiedGeometry (jStar level : ℕ) : Code Basis.standard 392 :=
  .seq ((prepComponentSelectRowCode level).rename canonicalPrepComponentBank) <|
  .seq (canonicalPrepTerminalArgs jStar level) <|
  .seq ((prepTerminalRowsCode jStar).rename canonicalPrepTerminalBank)
    (prepRegionInitialSetupCode canonicalPrepRegionBanks canonicalPrepInverseBank (canonicalPrepComponentBank 139)
      (alphabetBits jStar level * lagrangeWidth jStar))

/-- Decode the padded component slot, skip the padded regions and prepare the
scalar memo and inverse argument bank for occupied regions. -/
def canonicalPrepRegionGeometry (jStar level : ℕ) : Code Basis.standard 392 :=
  .seq canonicalPrepComponentArgs <|
  .seq ((prepComponentCode jStar (level + 1)).rename canonicalPrepComponentBank) <|
  .branch (.eq canonicalPrepRegionValid (canonicalPrepRegionBanks.leaf 30))
    (canonicalPrepOccupiedGeometry jStar level) (.op (.copy canonicalPrepRegionValid canonicalPrepRegionValid))

private theorem canonicalPrepComponentCopy_injective : Function.Injective canonicalPrepComponentDestinations := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : _ ≠ _) h)

private theorem canonicalPrepTerminalCopy_injective : Function.Injective canonicalPrepTerminalDestinations := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : _ ≠ _) h)

private theorem canonical_prep_component_args_execWithin {W H J slot : ℕ} {x : Data 392}
    (hH : x.regs (canonicalPrepRegionBanks.leaf 24) = H)
    (hJ : x.regs (canonicalPrepRegionBanks.leaf 0) = J)
    (hSlot : x.regs (canonicalPrepRegionBanks.leaf 27) = slot)
    (hOne : x.regs (canonicalPrepRegionBanks.leaf 30) = 1) :
    ∃ y, ExecWithin W canonicalPrepComponentArgs x y 5 ∧ y.mem = x.mem ∧
      (y.comap canonicalPrepComponentBank).regs 128 = H ∧
      (y.comap canonicalPrepComponentBank).regs 129 = J ∧
      (y.comap canonicalPrepComponentBank).regs 130 = slot ∧
      (y.comap canonicalPrepComponentBank).regs 131 = 1 ∧
      ∀ i : Fin 392, i.val < 111 → y.regs i = x.regs i := by
  have hSep (i j) : canonicalPrepComponentSources i ≠ canonicalPrepComponentDestinations j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨y, hy, hMem, hCopy, hFrame⟩ := copyBank_exec (B := Basis.standard) canonicalPrepComponentSources
    canonicalPrepComponentDestinations (canonicalPrepRegionBanks.leaf 30) canonicalPrepComponentCopy_injective hSep W x
  refine ⟨y, hy, hMem, (hCopy 0).trans hH, (hCopy 1).trans hJ, (hCopy 2).trans hSlot, (hCopy 3).trans hOne, ?_⟩
  intro i hi
  apply hFrame
  intro j he
  have h := congrArg Fin.val he
  fin_cases j <;>
    simp [canonicalPrepComponentBank, prepRegionExtraBank] at h <;> omega

private theorem canonicalPrepComponentFrame (j : Fin 144) (i : Fin 392) (hi : i.val < 111) :
    canonicalPrepComponentBank j ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp [canonicalPrepComponentBank, prepRegionExtraBank] at he
  omega

private theorem canonicalPrepTerminalFrame (j : Fin 89) (i : Fin 392) (hi : i.val < 255) :
    canonicalPrepTerminalBank j ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp [canonicalPrepTerminalBank, prepRegionExtraBank] at he
  omega

private theorem canonicalPrepInverseFrame (j : Fin 48) (i : Fin 392) (hi : i.val < 344) :
    canonicalPrepInverseBank j ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp [canonicalPrepInverseBank, prepRegionExtraBank] at he
  omega

set_option maxHeartbeats 500000 in
theorem canonical_prep_terminal_sizes_execWithin {W J jStar level candidate : ℕ} {x : Data 89}
    (hStage : (level + 1) * jStar ≤ J)
    (hRoot : x.regs 64 = candidate) (hCount : x.regs 67 = truncationBlocks (J - level * jStar) jStar)
    (hOne : x.regs 70 = 1) (hJ : x.regs 71 = J) (hJFit : Fits W J)
    (hRootFit : Fits W (candidate + 1))
    (hSpanFit : Fits W (truncationBlocks (J - level * jStar) jStar * (14 + 5 * jStar))) :
    ∃ y, ExecWithin W (canonicalPrepTerminalSizes jStar level) x y 12 ∧ y.mem = x.mem ∧
      y.regs 64 = candidate + 1 ∧
      y.regs 65 = nodeWorkspaceWords jStar (J - level * jStar - jStar) ∧
      y.regs 66 = J - level * jStar - jStar ∧ y.regs 67 = x.regs 67 ∧
      y.regs 68 = x.regs 68 ∧ y.regs 14 = x.regs 14 := by
  let j := J - level * jStar
  let depth := j - jStar
  let d := truncationBlocks j jStar
  have hLevel : level * jStar + jStar ≤ J := by simpa [Nat.add_mul] using hStage
  have hTop : jStar + depth = j := Nat.add_sub_of_le (by dsimp [j]; omega)
  have hSpan := nodeWorkspaceWords_add jStar depth
  rw [hTop] at hSpan
  change nodeWorkspaceWords jStar depth + (14 + 5 * j) = d * (14 + 5 * jStar) at hSpan
  have hFitsSpan (a : ℕ) (ha : a ≤ d * (14 + 5 * jStar)) : Fits W a := hSpanFit.of_le ha
  have hFitsStage (a : ℕ) (ha : a ≤ J) : Fits W a := hJFit.of_le ha
  have hBase : 14 + 5 * jStar ≤ d * (14 + 5 * jStar) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hS : d * (14 + 5 * jStar) - (5 * j + 14) = nodeWorkspaceWords jStar depth := by omega
  have hSubtract := hFitsSpan _ (Nat.sub_le (d * (14 + 5 * jStar)) (5 * j + 14))
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (canonicalPrepTerminalSizes jStar level) x y 12 ∧ y.mem = x.mem ∧
      y.regs 64 = candidate + 1 ∧ y.regs 65 = nodeWorkspaceWords jStar depth ∧
      y.regs 66 = depth ∧ y.regs 67 = x.regs 67 ∧ y.regs 68 = x.regs 68 ∧ y.regs 14 = x.regs 14 := by
    unfold canonicalPrepTerminalSizes
    wram_exec (disch := first | assumption | (apply hFitsSpan; omega) | (apply hFitsStage; dsimp [j, depth] at *; omega))
      [hRoot, hOne, hJ, hCount, ← show j = J - level * jStar from rfl,
        ← show depth = j - jStar from rfl, hS]
    exact ⟨rfl, rfl, hS, rfl, rfl, rfl, rfl⟩
  exact ⟨y, hy.within, hPost⟩

private def CanonicalPrepPreserved (i : Fin 392) : Prop :=
  i.val < 111 ∧ i ≠ canonicalPrepMaskReg ∧ i ≠ canonicalPrepScalarReg

structure CanonicalPrepTerminalArgsResult (H J jStar level : ℕ) (x y : Data 392) : Prop where
  moduli : (y.comap canonicalPrepTerminalBank).regs 14 = prepComponentModuliBase H J jStar (level + 1)
  preorder : (y.comap canonicalPrepTerminalBank).regs 64 = prepComponentCandidateBase H J jStar (level + 1) level + 1
  span : (y.comap canonicalPrepTerminalBank).regs 65 = nodeWorkspaceWords jStar (J - level * jStar - jStar)
  depth : (y.comap canonicalPrepTerminalBank).regs 66 = J - level * jStar - jStar
  count : (y.comap canonicalPrepTerminalBank).regs 67 = truncationBlocks (J - level * jStar) jStar
  scalars : (y.comap canonicalPrepTerminalBank).regs 68 = prepComponentScalarBase H J jStar (level + 1)
  masksReg : y.regs canonicalPrepMaskReg = prepComponentGeometryBase H J jStar (level + 1) level
  scalarsReg : y.regs canonicalPrepScalarReg = prepComponentScalarBase H J jStar (level + 1)
  preserved : ∀ i, CanonicalPrepPreserved i → y.regs i = x.regs i
  component : ∀ i, y.regs (canonicalPrepComponentBank i) = x.regs (canonicalPrepComponentBank i)
  memory : y.mem = x.mem

set_option maxHeartbeats 800000 in
private theorem canonical_prep_terminal_args_execWithin {W H J jStar level : ℕ} {x : Data 392}
    (hStage : (level + 1) * jStar ≤ J)
    (hJ : x.regs (canonicalPrepComponentBank 129) = J) (hJFit : Fits W J)
    (hRow : PrepComponentRowRegisters H J jStar (level + 1) level (x.comap canonicalPrepComponentBank))
    (hModuli : x.regs (canonicalPrepComponentBank 140) = prepComponentModuliBase H J jStar (level + 1))
    (hScalars : x.regs (canonicalPrepComponentBank 141) = prepComponentScalarBase H J jStar (level + 1))
    (hCount : x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.degree) = truncationBlocks (J - level * jStar) jStar)
    (hOne : x.regs (canonicalPrepRegionBanks.leaf 30) = 1)
    (hFit : Fits W (prepComponentModuliBase H J jStar (level + 1))) :
    ∃ y, ExecWithin W (canonicalPrepTerminalArgs jStar level) x y 21 ∧
      CanonicalPrepTerminalArgsResult H J jStar level x y := by
  have hSep (i j) : canonicalPrepTerminalSources i ≠ canonicalPrepTerminalDestinations j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_exec (B := Basis.standard) canonicalPrepTerminalSources
    canonicalPrepTerminalDestinations (canonicalPrepRegionBanks.leaf 30) canonicalPrepTerminalCopy_injective hSep W x
  have hCutoff : jStar ≤ J := by
    rw [Nat.add_mul, Nat.one_mul] at hStage
    omega
  have hSpan : truncationBlocks (J - level * jStar) jStar * (14 + 5 * jStar) ≤
      prepComponentPreorderWords J jStar := by
    unfold prepComponentPreorderWords truncationBlocks
    rw [mul_comm (14 + 5 * J)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right (Nat.sub_le ..) _)) (by omega)
  have hBefore : prepComponentCandidateBase H J jStar (level + 1) level + 1 + prepComponentPreorderWords J jStar ≤
      prepComponentModuliBase H J jStar (level + 1) := by
    unfold prepComponentModuliBase prepComponentCandidateBase
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    unfold prepComponentPathStride
    omega
  have hRootFit := hFit.of_le ((Nat.le_add_right _ _).trans hBefore)
  have hSpanFit := hFit.of_le (hSpan.trans ((Nat.le_add_left _ _).trans hBefore))
  obtain ⟨y, hy, ⟨hyMem, hyRoot, hySpan, hyDepth, hyCount, hyScalars, hyModuli⟩, hyFrame⟩ :=
    ExecWithin.rename_post canonicalPrepTerminalBank_injective
      (canonical_prep_terminal_sizes_execWithin (x := a.comap canonicalPrepTerminalBank) hStage
        ((haCopy 1).trans hRow.candidate) ((haCopy 3).trans hCount) ((haCopy 5).trans hOne)
        ((haCopy 2).trans hJ) hJFit hRootFit hSpanFit)
  refine ⟨y, ha.seq hy, ⟨hyModuli.trans ((haCopy 0).trans hModuli), hyRoot, hySpan, hyDepth,
    hyCount.trans ((haCopy 3).trans hCount), hyScalars.trans ((haCopy 4).trans hScalars), ?_, ?_, ?_, ?_, hyMem.trans haMem⟩⟩
  · exact (hyFrame _ (fun j => canonicalPrepTerminalFrame j _ (by decide))).trans ((haCopy 6).trans hRow.geometry)
  · exact (hyFrame _ (fun j => canonicalPrepTerminalFrame j _ (by decide))).trans ((haCopy 7).trans hScalars)
  · intro i hi
    refine (hyFrame _ (fun j => canonicalPrepTerminalFrame j _ (by have := hi.1; omega))).trans (haFrame _ ?_)
    intro j he
    have h := congrArg Fin.val he
    have hLow := hi.1
    fin_cases j <;> first | exact hi.2.1 he.symm | exact hi.2.2 he.symm |
      (simp [canonicalPrepTerminalBank, prepRegionExtraBank] at h; omega)
  · intro i
    have hi := i.isLt
    have hComp : (canonicalPrepComponentBank i).val < 255 := by
      simp [canonicalPrepComponentBank, prepRegionExtraBank]
      omega
    refine (hyFrame _ (fun j => canonicalPrepTerminalFrame j _ hComp)).trans (haFrame _ ?_)
    intro j he
    have h := congrArg Fin.val he
    fin_cases j <;> simp [canonicalPrepComponentBank, canonicalPrepTerminalBank, canonicalPrepMaskReg,
      canonicalPrepScalarReg, canonicalPrepRegionBanks, consecutivePrepRegionBanks, regionFactorOracleBank,
      prepRegionExtraBank] at h <;> omega

private theorem canonical_prep_component_slot_valid_iff {H n J jStar level j slot : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {u : TaskAt n J jStar level j} {origin x : Data 144}
    (h : PrepComponentResult H J jStar (level + 1) slot trunc hStar origin x)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u) (hj : jStar < j)
    (hs : slot < 2 ^ componentBits J jStar (level + 1)) :
    x.regs 94 = 1 ↔ ∃ κ p, ((u.child (configuration tower trunc hStar) hj).componentCoord (κ, p)).val = slot := by
  have hh := canonical_component_slot_accepted_iff tower trunc hStar (hu.child hj) slot
  constructor
  · intro hv
    obtain ⟨⟨κ, p⟩, he⟩ := hh.mpr ⟨hs, h.valid.mp hv⟩
    exact ⟨κ, p, he⟩
  · rintro ⟨κ, p, hp⟩
    exact h.valid.mpr (hh.mp ⟨(κ, p), hp⟩).2

/-- Each ancestor preorder and its emitted geometry fit before the modulus table. -/
theorem canonical_prep_path_ends_before_moduli {H J jStar count top : ℕ} (i : Fin count)
    (hTop : top ≤ J) (hCutoff : jStar ≤ top) :
    prepComponentCandidateBase H J jStar count i.val + 1 + nodeWorkspaceWords jStar (top - jStar) ≤
      prepComponentModuliBase H J jStar count ∧
    prepComponentGeometryBase H J jStar count i.val + emitPathGeometryWords jStar (top - jStar) ≤
      prepComponentModuliBase H J jStar count := by
  have hPath := prep_component_path_bounds H J jStar count i.val top hTop hCutoff
  have hNext : prepComponentCandidateBase H J jStar count (i.val + 1) ≤ prepComponentModuliBase H J jStar count := by
    dsimp [prepComponentModuliBase, prepComponentCandidateBase]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _
  have hAnc := hPath.ancestry.trans hNext
  have hGeom := hPath.geometry.trans ((Nat.le_add_right ..).trans hAnc)
  exact ⟨hPath.preorder.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hGeom)), hGeom⟩

/-- The terminal mask row and the flattened position rows of an ancestor
both end before the modulus table. -/
theorem prep_component_terminal_geometry_end {H J jStar count top : ℕ} (i : Fin count)
    (hTop : top ≤ J) (hCutoff : jStar ≤ top) :
    let d := truncationBlocks top jStar
    prepComponentGeometryBase H J jStar count i.val + d + d * lagrangeWidth jStar ≤
      prepComponentModuliBase H J jStar count := by
  dsimp only
  let d := truncationBlocks top jStar
  have hLen : emitPathGeometryWords jStar (top - jStar) = d + d * lagrangeWidth jStar := by
    rw [emitPathGeometryWords_eq]
    unfold lagrangeWidth
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _),
      show jStar + (top - jStar) + 1 = jStar + 1 + (top - jStar) by omega, pow_add]
    change 2 ^ (jStar + 1) * d = d + d * (2 ^ (jStar + 1) - 1)
    calc
      _ = d * ((2 ^ (jStar + 1) - 1) + 1) := by rw [Nat.sub_add_cancel (Nat.two_pow_pos _), Nat.mul_comm]
      _ = _ := by ring
  have hEnd := (canonical_prep_path_ends_before_moduli (H := H) i hTop hCutoff).2
  rw [hLen, ← Nat.add_assoc] at hEnd
  exact hEnd

private theorem canonical_prep_descriptor_end {H J jStar count : ℕ} (i : Fin count) :
    prepComponentDescriptorBase H count + 6 * i.val + 6 ≤ prepComponentModuliBase H J jStar count := by
  unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase prepComponentDescriptorBase
  have hi := i.isLt
  omega

/-- Normalized descriptors point past the terminal masks to the flattened
position embeddings in the retained component geometry. -/
private theorem canonical_prep_retained_inverse_rows
    {H n J jStar count slot : ℕ} {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation}
    {hStar : 1 ≤ jStar} {origin x : Data 144} {mem : ℕ → ℕ}
    (h : PrepComponentResult H J jStar count slot trunc hStar origin x)
    (hValid : x.regs 94 = 1) (hMem : ∀ a < prepComponentModuliBase H J jStar count, mem a = x.mem a)
    (i : Fin count) {j : ℕ} (u : TaskAt n J jStar i.val j) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hDigit : ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val =
      componentPairDigit J jStar count slot i) :
    let base := prepComponentGeometryBase H J jStar count i.val
    let d := truncationBlocks j jStar
    prepComponentDescriptorBase H count + 6 * i.val + 5 < prepComponentModuliBase H J jStar count ∧
    base + d + d * lagrangeWidth jStar ≤ prepComponentModuliBase H J jStar count ∧
    Block.HoldsList (prepComponentDescriptorBase H count + 6 * i.val)
      (inverseTaskDescriptor u (configuration tower trunc hStar) hj p (base + d)).words mem ∧
    ∀ (ν : Fin d) (k : Fin (lagrangeWidth jStar)),
      mem (base + d + (ν.val * lagrangeWidth jStar + k.val)) =
        ((((configuration tower trunc hStar).stage j hj).labels.path p.1).terminalEmbedding ν k).val := by
  dsimp only
  let base := prepComponentGeometryBase H J jStar count i.val
  let d := truncationBlocks j jStar
  let stage := certifiedStage trunc hStar hj
  obtain ⟨_, hGeometry, hDescriptor⟩ := h.occupied i hValid u tower hj p hDigit
  have hTop : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  have hGeometryEnd : base + d + d * lagrangeWidth jStar ≤ prepComponentModuliBase H J jStar count :=
    prep_component_terminal_geometry_end i hTop hj.le
  have hDescriptorEnd := canonical_prep_descriptor_end (H := H) (J := J) (jStar := jStar) i
  have hGeometry' : Block.HoldsList base
      ((decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val).geometryWords jStar) mem := by
    apply hGeometry.frame
    intro a hlo hhi
    have hLayout := inverse_decoded_geometry_layout stage.trace stage.trace_valid p.1 x.mem hGeometry
    have hLen' : ((decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val).geometryWords jStar).length =
        d + d * lagrangeWidth jStar := hLayout.2.1
    change a < base + ((decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val).geometryWords jStar).length at hhi
    rw [hLen'] at hhi
    exact hMem a ((by omega : a < base + d + d * lagrangeWidth jStar).trans_le hGeometryEnd)
  refine ⟨by omega, hGeometryEnd, hDescriptor.frame (fun a _ hhi => hMem a (by
    have hw : (inverseTaskDescriptor u (configuration tower trunc hStar) hj p (base + d)).words.length = 6 := rfl
    rw [hw] at hhi
    omega)), ?_⟩
  exact (inverse_decoded_geometry_layout stage.trace stage.trace_valid p.1 mem hGeometry').2.2

private theorem canonical_prep_selection_reg_preserved {W index : ℕ} {x y : Data 144}
    (h : ExecWithin W (prepComponentSelectRowCode index) x y 11) (i : Fin 144)
    (hi : i.val < 104 ∨ 110 ≤ i.val) : y.regs i = x.regs i := by
  apply h.regs_eq
  have hne (j : Fin 144) (hlo : 104 ≤ j.val) (hhi : j.val < 110) : j ≠ i := by
    intro h
    have he := congrArg Fin.val h
    omega
  simp [prepComponentSelectRowCode, Code.Preserves, Op.dest, Op.bin, hne 104 (by decide) (by decide),
    hne 105 (by decide) (by decide), hne 106 (by decide) (by decide), hne 107 (by decide) (by decide),
    hne 108 (by decide) (by decide), hne 109 (by decide) (by decide)]

private theorem canonical_prep_select_execWithin {W H J jStar level slot : ℕ} {x : Data 392}
    (h : PrepComponentLayoutRegisters H J jStar (level + 1) slot (x.comap canonicalPrepComponentBank))
    (hFit : Fits W (prepComponentModuliBase H J jStar (level + 1))) :
    ∃ y, ExecWithin W ((prepComponentSelectRowCode level).rename canonicalPrepComponentBank) x y 11 ∧
      PrepComponentRowRegisters H J jStar (level + 1) level (y.comap canonicalPrepComponentBank) ∧ y.mem = x.mem ∧
      (∀ i : Fin 392, i.val < 111 → y.regs i = x.regs i) ∧
      ∀ i : Fin 144, (i.val < 104 ∨ 110 ≤ i.val) →
        (y.comap canonicalPrepComponentBank).regs i = (x.comap canonicalPrepComponentBank).regs i := by
  obtain ⟨z, hz, hzRow, hzMem⟩ := prep_component_select_row_code_execWithin h (Nat.lt_succ_self level) hFit
  obtain ⟨y, hy, ⟨hyRow, hyMem, hyLocal⟩, hyFrame⟩ := ExecWithin.rename_post canonicalPrepComponentBank_injective
    (Q := fun b => PrepComponentRowRegisters H J jStar (level + 1) level b ∧ b.mem = x.mem ∧
      ∀ i : Fin 144, (i.val < 104 ∨ 110 ≤ i.val) → b.regs i = (x.comap canonicalPrepComponentBank).regs i)
    ⟨z, hz, hzRow, hzMem, canonical_prep_selection_reg_preserved hz⟩
  exact ⟨y, hy, hyRow, hyMem, fun i hi => hyFrame i (fun j => canonicalPrepComponentFrame j i hi), hyLocal⟩

private theorem canonicalPrepPreserved_leaf (i : Fin 32) : CanonicalPrepPreserved (canonicalPrepRegionBanks.leaf i) := by
  refine ⟨?_, ?_, ?_⟩
  · have := i.isLt
    simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks]
    omega
  all_goals
    intro h
    have he := congrArg Fin.val h
    have := i.isLt
    simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks, canonicalPrepMaskReg, canonicalPrepScalarReg,
      regionFactorOracleBank] at he
    omega

private theorem canonicalPrepPreserved_tabulate (i : Fin 32) :
    CanonicalPrepPreserved (canonicalPrepRegionBanks.tabulate i) := by
  refine ⟨?_, ?_, ?_⟩
  · have := i.isLt
    simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks]
    omega
  all_goals
    intro h
    have he := congrArg Fin.val h
    simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks, canonicalPrepMaskReg, canonicalPrepScalarReg,
      regionFactorOracleBank] at he
    omega

private theorem canonicalPrepPreserved_copy (i : Fin 13) :
    CanonicalPrepPreserved (canonicalPrepRegionBanks.copy i) := by
  refine ⟨?_, ?_, ?_⟩
  · have := i.isLt
    simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks]
    omega
  all_goals
    intro h
    have he := congrArg Fin.val h
    simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks, canonicalPrepMaskReg, canonicalPrepScalarReg,
      regionFactorOracleBank] at he
    omega

private theorem canonicalPrepPreserved_emit (i : Fin 34) (hi : i.val < 16) :
    CanonicalPrepPreserved (canonicalPrepRegionBanks.emit i) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks]
    omega
  all_goals
    intro h
    have he := congrArg Fin.val h
    simp [canonicalPrepRegionBanks, consecutivePrepRegionBanks, canonicalPrepMaskReg, canonicalPrepScalarReg,
      regionFactorOracleBank] at he
    omega

private theorem canonical_prep_region_setup_of_frame {d q μ dstBase dstOffset : ℕ}
    {buf : PrepRegionBuffers} {x y z : Data 392}
    (h : PrepRegionSetupResult canonicalPrepRegionBanks d q μ dstBase dstOffset buf x y)
    (hRegs : ∀ i, CanonicalPrepPreserved i → z.regs i = y.regs i) :
    PrepRegionSetupResult canonicalPrepRegionBanks d q μ dstBase dstOffset buf z z := by
  have hTab (i) := hRegs _ (canonicalPrepPreserved_tabulate i)
  have hEmit (i) (hi) := hRegs _ (canonicalPrepPreserved_emit i hi)
  refine ⟨(hTab _).trans h.tabulateDegree, (hTab _).trans h.tabulateAlphabet, (hTab _).trans h.tabulateSummary,
    (hTab _).trans h.tabulateArray, (hTab _).trans h.tabulateFactor, (hTab _).trans h.tabulateOutput,
    (hTab _).trans h.tabulateScratch, (hEmit _ (by decide)).trans h.emitDegree,
    (hEmit _ (by decide)).trans h.emitAlphabet, (hEmit _ (by decide)).trans h.emitSummary,
    (hEmit _ (by decide)).trans h.emitBase, (hRegs _ (canonicalPrepPreserved_copy 1)).trans h.copyBase,
    (hRegs _ (canonicalPrepPreserved_copy 2)).trans h.copyOffset, fun _ => rfl, rfl⟩

set_option maxHeartbeats 850000 in
private theorem canonical_prep_occupied_geometry_execWithin {W L H J jStar level slot : ℕ}
    {stages : TruncationStages jStar (J - level * jStar - jStar)} {x : Data 392}
    (hLayout : PrepComponentLayoutRegisters H J jStar (level + 1) slot (x.comap canonicalPrepComponentBank))
    (hStages : TruncationStages.Valid (J - level * jStar - jStar) stages)
    (hNodes : TruncationStages.UsesNodes canonicalNodeChoice (J - level * jStar - jStar) stages)
    (trace : TruncationTrace jStar (J - level * jStar - jStar) stages)
    (hTrace : TruncationTrace.Valid (J - level * jStar - jStar) trace)
    (hStage : (level + 1) * jStar ≤ J) (hW : 0 < W) (hJFit : Fits W J)
    (hField : stageFieldDegree J < W) (hWidth : lagrangeWidth J ≤ W)
    (hFit : Fits W L) (hEnd : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L)
    (hOne : x.regs (canonicalPrepRegionBanks.leaf 30) = 1)
    (hCount : x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.degree) = truncationBlocks (J - level * jStar) jStar)
    (hSize : Fits W (prepTerminalAlphabet jStar level ^ truncationBlocks (J - level * jStar) jStar))
    (hWords : Block.HoldsList (prepComponentCandidateBase H J jStar (level + 1) level + 1)
      (decodedPathOfTrace (J - level * jStar - jStar) trace).workspaceWords x.mem) :
    let top := J - level * jStar
    let depth := top - jStar
    let d := truncationBlocks top jStar
    let out := prepComponentScalarBase H J jStar (level + 1)
    let buf := prepComponentModuliBase H J jStar (level + 1)
    ∃ y, ExecWithin W (canonicalPrepOccupiedGeometry jStar level) x y
        (modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar depth + 60) ∧
      PrepRegionInitialSetupResult canonicalPrepInverseBank (prepComponentDescriptorBase H (level + 1))
        (x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.factorBase))
        (x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.outputBase))
        (x.regs (canonicalPrepRegionBanks.leaf 18)) (x.regs (canonicalPrepRegionBanks.leaf 16))
        (x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.arrayBase))
        (prepTerminalAlphabet jStar level ^ d) y y ∧
      y.regs canonicalPrepMaskReg = prepComponentGeometryBase H J jStar (level + 1) level ∧
      y.regs canonicalPrepScalarReg = out ∧
      (∀ i : Fin d, y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      (∀ a < buf, y.mem a = x.mem a) ∧
      (∀ i, CanonicalPrepPreserved i → y.regs i = x.regs i) ∧
      y.regs canonicalPrepRegionValid = x.regs canonicalPrepRegionValid := by
  dsimp only
  let count := level + 1
  let top := J - level * jStar
  let depth := top - jStar
  let d := truncationBlocks top jStar
  let out := prepComponentScalarBase H J jStar count
  let buf := prepComponentModuliBase H J jStar count
  have hCutoff : jStar ≤ top := by
    have h := hStage
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp [top]
    omega
  have hTop : top ≤ J := Nat.sub_le ..
  have hSum : jStar + depth = top := Nat.add_sub_of_le hCutoff
  have hDegreeLe : stageFieldDegree top ≤ stageFieldDegree J := by unfold stageFieldDegree; omega
  have hWidthLe : lagrangeWidth top ≤ lagrangeWidth J := by
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hTop 1)) _
  have hBelow : buf + stageFieldDegree top < out := by unfold out prepComponentScalarBase; omega
  have hOutLe : out ≤ L := (show out ≤ prepComponentWorkspaceEnd H J jStar count from Nat.le_add_right .. |>.trans
    (Nat.le_add_right .. |>.trans (Nat.le_add_right ..))).trans hEnd
  have hTerminalEnd : out + d + 3 * terminalArithmeticCapacity top + 2 ≤ L := hEnd.trans' (by
    unfold prepComponentWorkspaceEnd
    have hd : d ≤ truncationBlocks J jStar := Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hTop _)
    have hcap : terminalArithmeticCapacity top ≤ terminalArithmeticCapacity J := by
      unfold terminalArithmeticCapacity
      gcongr
    gcongr)
  obtain ⟨a, ha, haRow, haMem, haLow, haComp⟩ := canonical_prep_select_execWithin hLayout
    (hFit.of_le (show buf ≤ L by omega))
  obtain ⟨b, hb, hbArgs⟩ := canonical_prep_terminal_args_execWithin hStage ((haComp 129 (Or.inr (by decide))).trans hLayout.stage)
    hJFit haRow ((haComp 140 (Or.inr (by decide))).trans hLayout.moduliBase)
    ((haComp 141 (Or.inr (by decide))).trans hLayout.scalarBase)
    ((haLow _ (canonicalPrepPreserved_tabulate TabulateReg.degree).1).trans hCount)
    ((haLow _ (canonicalPrepPreserved_leaf 30).1).trans hOne) (hFit.of_le (show buf ≤ L by omega))
  have hbRegs (i) (hi : CanonicalPrepPreserved i) := (hbArgs.preserved i hi).trans (haLow i hi.1)
  have hbWords := hWords.frame (fun p _ _ => congrFun (hbArgs.memory.trans haMem) p)
  have hbMod : (b.comap canonicalPrepTerminalBank).regs 14 = buf := hbArgs.moduli
  have hbModBefore : (b.comap canonicalPrepTerminalBank).regs 14 + stageFieldDegree (jStar + depth) < out := by
    rw [hbMod, hSum]
    exact hBelow
  have hbModBound := hbModBefore.trans_le hOutLe
  have hRows := prep_terminal_rows_code_execWithin (x := b.comap canonicalPrepTerminalBank) hStages hNodes trace hTrace hW
    (hSum.symm ▸ hDegreeLe.trans_lt hField) (hSum.symm ▸ hWidthLe.trans hWidth) hbArgs.preorder hbArgs.span
    hbArgs.depth hbArgs.count hbArgs.scalars (hFit.of_le hbModBound.le) hbModBound hbModBefore hbMod.ge
    (canonical_prep_path_ends_before_moduli (H := H) (Fin.last level) hTop hCutoff).1
    (hFit.of_le (by rw [hSum]; exact hTerminalEnd)) hbWords
  obtain ⟨c, hc, ⟨hcScalar, hcMem⟩, hcFrame⟩ := ExecWithin.rename_post canonicalPrepTerminalBank_injective hRows
  have hcRegs (i) (hi : CanonicalPrepPreserved i) : c.regs i = x.regs i :=
    (hcFrame i (fun j => canonicalPrepTerminalFrame j i (by have := hi.1; omega))).trans (hbRegs i hi)
  have hcComp (i : Fin 144) (hi : i.val < 104 ∨ 110 ≤ i.val) : c.regs (canonicalPrepComponentBank i) = x.regs (canonicalPrepComponentBank i) := by
    have hcLow : (canonicalPrepComponentBank i).val < 255 := by
      have := i.isLt
      simp [canonicalPrepComponentBank, prepRegionExtraBank]
      omega
    exact (hcFrame _ (fun j => canonicalPrepTerminalFrame j _ hcLow)).trans ((hbArgs.component i).trans (haComp i hi))
  have hInitSep (i : Fin 48) : canonicalPrepComponentBank 139 ≠ canonicalPrepInverseBank i :=
    (canonicalPrepInverseFrame i _ (by decide)).symm
  have hSize' : Fits W (2 ^ ((alphabetBits jStar level * lagrangeWidth jStar) * d)) := by
    simpa only [prepTerminalAlphabet, ← pow_mul] using hSize
  obtain ⟨y, hy, hyInit⟩ := prep_region_initial_setup_code_execWithin canonical_prep_region_initial_bank hInitSep
    (Nat.one_le_two_pow : 1 ≤ d) ((hcRegs _ (canonicalPrepPreserved_leaf 30)).trans hOne)
    ((hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.degree)).trans hCount) hSize'
  have hyFrame (i : Fin 392) (hi : i.val < 344) := hyInit.registerFrame i (fun j => canonicalPrepInverseFrame j i hi)
  have hyMem (p) (hp : p < buf) :=
    (congrFun hyInit.memory p).trans ((hcMem p hp).trans (congrFun (hbArgs.memory.trans haMem) p))
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, ?_, ?_, ?_, ?_, hyMem, ?_, ?_⟩
  · change 11 + (21 + ((modulusTableTime (stageFieldDegree (jStar + depth)) + terminalWeightArrayBudget jStar depth + 17) + 11)) ≤
        modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar depth + 60
    rw [hSum]
    omega
  · refine ⟨hyInit.descriptorBase.trans ((hcComp 139 (Or.inr (by decide))).trans hLayout.descriptorBase),
      hyInit.pairScratch.trans (hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.factorBase)),
      hyInit.parentScratch.trans (hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.outputBase)),
      hyInit.databaseBase.trans (hcRegs _ (canonicalPrepPreserved_leaf 18)),
      hyInit.databaseLength.trans (hcRegs _ (canonicalPrepPreserved_leaf 16)), hyInit.one,
      hyInit.array.trans (hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.arrayBase)), ?_, fun _ _ => rfl, rfl⟩
    simpa only [prepTerminalAlphabet, ← pow_mul, truncationBlocks, top, depth] using hyInit.size
  · exact (hyFrame _ (by decide)).trans ((hcFrame _ (fun j => canonicalPrepTerminalFrame j _ (by decide))).trans hbArgs.masksReg)
  · exact (hyFrame _ (by decide)).trans ((hcFrame _ (fun j => canonicalPrepTerminalFrame j _ (by decide))).trans hbArgs.scalarsReg)
  · intro i
    exact (congrFun hyInit.memory _).trans (hcScalar i)
  · intro i hi
    exact (hyFrame i (by have := hi.1; omega)).trans (hcRegs i hi)
  · exact (hyFrame _ (by decide)).trans (hcComp 94 (Or.inl (by decide)))


private def canonicalPrepFactorKeyWidth (jStar level : ℕ) : ℕ :=
  terminalFactorWidth jStar (2 ^ alphabetBits jStar level) (alphabetBits jStar level * lagrangeWidth jStar)

private def canonicalPrepOracleTime (jStar level : ℕ) : ℕ :=
  terminalFactorTime jStar (2 ^ alphabetBits jStar level) (alphabetBits jStar level * lagrangeWidth jStar) + 5

private theorem canonical_prep_region_alphabet_le (jStar level : ℕ) :
    prepTerminalAlphabet jStar level ≤ 2 ^ summaryLength jStar (2 ^ alphabetBits jStar level) := by
  exact Nat.pow_le_pow_right two_pos (inverse_terminal_alphabet_bits_le_summary jStar (alphabetBits jStar level))

private theorem canonical_prep_region_array_le (J jStar level : ℕ) :
    prepTerminalAlphabet jStar level ^ truncationBlocks (J - level * jStar) jStar ≤ prepLeafRegionLength J jStar level := by
  unfold prepLeafRegionLength
  rw [pow_mul]
  exact Nat.pow_le_pow_left (canonical_prep_region_alphabet_le jStar level) _

private theorem prep_region_geometry_ready_mono {r oracleRegs W d q μ outEnd dstBase dstOffset oldCost newCost depth time : ℕ}
    {banks : PrepRegionBanks r oracleRegs} {init : Fin 48 → Fin r} {buf : PrepRegionBuffers}
    {tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))} {oracle : Code Basis.standard oracleRegs}
    {slots : RegionFactorOracleRegs oracleRegs} {P : Data oracleRegs → Prop} {x : Data r}
    (h : PrepRegionGeometryReady banks init W d q μ outEnd dstBase dstOffset oldCost depth time buf tables oracle slots P x)
    (hle : oldCost ≤ newCost) :
    PrepRegionGeometryReady banks init W d q μ outEnd dstBase dstOffset newCost depth time buf tables oracle slots P x := by
  refine ⟨h.registers, h.bounds, h.outputBeforeArray, ?_, h.factorInvariant, h.initializeArray⟩
  have hf := h.factorSpec
  refine ⟨hf.width_pos, hf.alphabet_pos, hf.degree_fits, hf.table_bits_fit, hf.output_end_fits,
    hf.separate, ?_, hf.output_store⟩
  intro z ν h σ hz
  obtain ⟨y, s, hy, ht, hyResult, hyInv, hyMem⟩ := hf.oracle_exec z ν h σ hz
  exact ⟨y, s, hy, ht.trans hle, hyResult, hyInv, hyMem⟩

open Classical in
set_option maxHeartbeats 1600000 in
private theorem canonical_prep_region_geometry_execWithin {n t jStar W evalCost : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (ht : 2 ≤ t) (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (db : Bits n)
    (hW : 2 ≤ W) (hFitN : Fits W n) (hJFit : Fits W (firstTreeStage n))
    (hWidth : lagrangeWidth (firstTreeStage n) < W) (hField : stageFieldDegree (firstTreeStage n) < W)
    (hInverse : logWidth (2 ^ (Nat.clog 2 (t + 1) + 1)) n ≤ W)
    (hKey : Fits W (2 ^ canonicalPrepFactorKeyWidth jStar (serverLeafLevel t b)))
    (hCost : canonicalPrepOracleTime jStar (serverLeafLevel t b) ≤ evalCost)
    (hShift : ∀ i : Fin (serverLeafLevel t b + 1),
      Fits W (alphabetBits jStar i.val * lagrangeWidth (firstTreeStage n - i.val * jStar))) :
    let cfg := configuration tower trunc hStar
    let ℓ := serverLeafLevel t b
    let J := firstTreeStage n
    let C := 2 ^ componentBits J jStar (ℓ + 1)
    let top := J - ℓ * jStar
    let d := truncationBlocks top jStar
    let q := prepTerminalAlphabet jStar ℓ
    let μ := summaryLength jStar (2 ^ alphabetBits jStar ℓ)
    let R := prepLeafRegionLength J jStar ℓ
    let header := 3 + packedWordCount W n
    let H := header + 1 + packedWordCount W (C * R)
    let buf := prepRegionBuffers H R d q μ
    let table := prepLeafTable cfg hn ht hJ b db
    let origin : Data 392 := .init (n :: b.val :: pack W db)
    let T := 2300 * (2 ^ J) ^ 4
    let K := (Nat.clog 2 (t + 1)) * (80 * 2 ^ (Nat.clog 2 (t + 1) * jStar + 1) + 58) + 49
    Fits W C → Fits W (H + R + (q + 4) * R) → prepComponentWorkspaceEnd H J jStar (ℓ + 1) ≤ H + R →
    4 * lagrangeWidth J ≤ R →
    (∀ i : Fin (ℓ + 1), 11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
      (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T) →
    ∀ (slot : Fin C) (x a : Data 392),
      PrepLeafRegionCall canonicalPrepRegionBanks.leaf W n J header C R table origin slot a →
      PrepRegionSetupResult canonicalPrepRegionBanks d q μ (header + 1) (slot.val * R) buf x a →
      ∃ z, ExecWithin W (canonicalPrepRegionGeometry jStar ℓ) a z
        (41 + componentDecodeTime (ℓ + 1) + ((T + 3) * (ℓ + 1) + 1) + normalizeComponentPathsTime (ℓ + 1) +
          (modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar (top - jStar) + 66)) ∧
      PrepRegionGeometryPost canonicalPrepRegionBanks canonicalPrepRegionValid canonicalPrepInverseBank
        (canonicalPrepTerminalOracle tower trunc hStar (alphabetBits jStar ℓ)) prepTerminalFactorSlots
        W n J header C d q μ evalCost (ℓ + 1) (K * (d * R)) table origin slot z := by
  dsimp only
  let cfg := configuration tower trunc hStar
  let r := Nat.clog 2 (t + 1)
  let ℓ := serverLeafLevel t b
  let J := firstTreeStage n
  let C := 2 ^ componentBits J jStar (ℓ + 1)
  let top := J - ℓ * jStar
  let d := truncationBlocks top jStar
  let q := prepTerminalAlphabet jStar ℓ
  let μ := summaryLength jStar (2 ^ alphabetBits jStar ℓ)
  let R := prepLeafRegionLength J jStar ℓ
  let header := 3 + packedWordCount W n
  let H := header + 1 + packedWordCount W (C * R)
  let buf := prepRegionBuffers H R d q μ
  let table := prepLeafTable cfg hn ht hJ b db
  let origin : Data 392 := .init (n :: b.val :: pack W db)
  let T := 2300 * (2 ^ J) ^ 4
  let K := r * (80 * 2 ^ (r * jStar + 1) + 58) + 49
  intro hC hFit hWorkspace hPair hTime slot x a hCall hSetup
  change 4 * lagrangeWidth J ≤ R at hPair
  let decodeTime := 41 + componentDecodeTime (ℓ + 1) + ((T + 3) * (ℓ + 1) + 1) + normalizeComponentPathsTime (ℓ + 1)
  let terminalTime := modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar (top - jStar)
  have hDepth := server_leaf_depth cfg hn ht hJ b
  have hLevel : ℓ < r := by
    have hDepthBound := (leaf_depth_le_height (tree t) (leaves t b)).trans (tree_height_le t)
    rw [hDepth] at hDepthBound
    exact hDepthBound
  have hStage : (ℓ + 1) * jStar < J := (Nat.mul_le_mul_right jStar hLevel).trans_lt hJ
  obtain ⟨level, j, u, hj, huDepth, huServer, huAnc⟩ := scheme_inverse_leaf_parent cfg hn ht hJ b
  have he : level = ℓ := Nat.add_right_cancel (huDepth.symm.trans hDepth)
  subst level
  have hTopEq : j = top := u.stage_eq
  subst j
  have hOut : header + 1 + (pack W (prepLeafPrefix table slot.val)).length ≤ H := by
    rw [length_pack (by omega)]
  have hWorkspaceFit : Fits W (H + R) := hFit.of_le (Nat.le_add_right ..)
  obtain ⟨aa, haa, haaMem, haaBase, haaStage, haaSlot, haaOne, haaRegs⟩ := canonical_prep_component_args_execWithin
    (W := W) hCall.state.regs.scratchBase hCall.state.regs.stage hCall.state.regs.index hCall.state.regs.one
  have hField' : 2 * J + 2 < W := by
    have hField : stageFieldDegree J < W := hField
    unfold stageFieldDegree at hField
    omega
  obtain ⟨y, hy, hyComponent, hyRegs⟩ := ExecWithin.rename_post canonicalPrepComponentBank_injective
    (prep_component_code_execWithin trunc hStar hStage (Nat.succ_pos ℓ) haaBase haaStage haaSlot haaOne hJFit
      slot.isLt hC hWidth hField' hShift hWorkspaceFit hWorkspace hTime)
  have hyLow (i : Fin 392) (hi : i.val < 111) : y.regs i = a.regs i :=
    (hyRegs i (fun j => canonicalPrepComponentFrame j i hi)).trans (haaRegs i hi)
  have hyPrefix (i : ℕ) (hi : i < H) : y.mem i = a.mem i :=
    (hyComponent.preservedPrefix i hi).trans (congrFun haaMem i)
  have hyCall := prep_leaf_call_of_frame hCall (fun i => hyLow _ (canonicalPrepPreserved_leaf i).1)
    (fun i hi => hyPrefix i (hi.trans_le hOut))
  have hyCond : (Cond.eq canonicalPrepRegionValid (canonicalPrepRegionBanks.leaf 30)).Holds y ↔
      y.regs canonicalPrepRegionValid = 1 := by rw [Cond.holds_eq, hyCall.state.regs.one]
  have hyValid : y.regs canonicalPrepRegionValid = 1 ↔
      ∃ κ p, ((u.child cfg hj).componentCoord (κ, p)).val = slot.val :=
    canonical_prep_component_slot_valid_iff (tower := tower) hyComponent huAnc hj slot.isLt
  unfold canonicalPrepRegionGeometry
  by_cases hv : y.regs canonicalPrepRegionValid = 1
  · obtain ⟨κ, p, hp⟩ := hyValid.mp hv
    let stage := certifiedStage trunc hStar hj
    let path := (stage.trace.label p.1).val
    let i := Fin.last ℓ
    have hLast : (cfg.pairCoord hj u.letterCoord p).val = componentPairDigit J jStar (ℓ + 1) slot.val i := by
      rw [componentPairDigit_last, ← hp]
      exact (childComponentCoord_split u cfg hj κ p).2.symm
    obtain ⟨hPreorder, hGeometry, _⟩ := hyComponent.occupied i hv u tower hj p hLast
    have hSize : Fits W (q ^ d) := hWorkspaceFit.of_le ((canonical_prep_region_array_le J jStar ℓ).trans (Nat.le_add_left ..))
    obtain ⟨z, hz, hzInit, hzMasks, hzScalars, hzValues, hzMem, hzRegs, hzValid⟩ := canonical_prep_occupied_geometry_execWithin
      hyComponent.layout stage.trace_valid.1 stage.trace_nodes path (stage.trace.label p.1).property hStage.le
      (by omega) hJFit hField hWidth.le hWorkspaceFit hWorkspace hyCall.state.regs.one
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.degree).1).trans hSetup.tabulateDegree) hSize hPreorder
    have hzLow (i : Fin 392) (hi : CanonicalPrepPreserved i) : z.regs i = a.regs i := (hzRegs i hi).trans (hyLow i hi.1)
    let M := prepComponentModuliBase H J jStar (ℓ + 1)
    let masksBase := prepComponentGeometryBase H J jStar (ℓ + 1) ℓ
    let scalarsBase := prepComponentScalarBase H J jStar (ℓ + 1)
    have hHMod : H ≤ M := by unfold M prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase; omega
    have hMScalar : M ≤ scalarsBase := Nat.le_add_right ..
    have hSArray : scalarsBase + d ≤ buf.arrayBase := by
      refine le_trans ?_ hWorkspace
      unfold prepComponentWorkspaceEnd
      change scalarsBase + d ≤ scalarsBase + truncationBlocks J jStar + 3 * terminalArithmeticCapacity J + 2
      have he : d ≤ truncationBlocks J jStar := Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right (Nat.sub_le ..) _)
      omega
    have hMArray : M ≤ buf.arrayBase := hMScalar.trans ((Nat.le_add_right ..).trans hSArray)
    have hzCall := prep_leaf_call_of_frame hyCall (fun i => hzRegs _ (canonicalPrepPreserved_leaf i))
      (fun i hi => hzMem i (hi.trans_le (hOut.trans hHMod)))
    have hExec := haa.seq (hy.seq (hz.branch_pos (neg := .op (.copy canonicalPrepRegionValid canonicalPrepRegionValid)) (hyCond.mpr hv)))
    refine ⟨z, hExec.mono ?_, hzCall, fun h => (h (hzValid.trans hv)).elim, ?_⟩
    · change 5 + (decodeTime + (terminalTime + 60 + 1)) ≤ decodeTime + (terminalTime + 66)
      omega
    intro _
    have hOutArray : header + 1 + (pack W (prepLeafPrefix table slot.val)).length ≤ buf.arrayBase :=
      hOut.trans (hHMod.trans hMArray)
    have hAlpha : Fintype.card u.Alphabet = 2 ^ alphabetBits jStar ℓ := u.alphabet_card.trans (congrArg (2 ^ ·) (alphabet_bits_eq ..))
    have hAlphaLog : (depirLevelBounds J jStar ℓ).alphabetLog = alphabetBits jStar ℓ := alphabet_bits_eq ..
    have hQ : 2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar) = q := by rw [hAlphaLog]; rfl
    have hμ : summaryLength jStar (Fintype.card u.Alphabet) = μ := by rw [hAlpha]
    let letter := childLetterCoord (jStar := jStar) u.letterCoord
    let A := (regionTables (u.summaries cfg hj) p (padArray u.arity_le u.diamond (u.task.arrays db κ)) letter leafSummaryCode).1
    let ζ := certifiedStageTerminalScalar stage p.1
    let masks := ((cfg.stage top hj).labels.path p.1).terminalAnswerSet
    let layout := cfg.summaryLayout u.letterCoord
    let factors := prepTerminalFactors layout letter masks ζ
    have hSlot : Fin.cast (component_count_eq_two_pow ..).symm slot = (u.leafLayout cfg hj).componentCoord (κ, p) :=
      Fin.ext hp.symm
    let geomBase (i : ℕ) := prepComponentGeometryBase H J jStar (ℓ + 1) i + truncationBlocks (J - i * jStar) jStar
    let geometry (i : ℕ) := (geomBase i, fun w => z.mem (geomBase i + w))
    have hBase : (z.comap canonicalPrepInverseBank).regs 40 = buf.arrayBase := hzInit.array.trans
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.arrayBase).1).trans hSetup.tabulateArray)
    have hDB : (z.comap canonicalPrepInverseBank).regs 35 = 3 := hzInit.databaseBase.trans hyCall.state.regs.databaseBase
    have hDBEnd : (z.comap canonicalPrepInverseBank).regs 35 + (pack W db).length ≤ buf.arrayBase := by
      rw [hDB, length_pack (by omega)]
      change header ≤ buf.arrayBase
      exact (show header ≤ H by dsimp [H]; omega).trans (hHMod.trans hMArray)
    have hDBWords : Block.HoldsList ((z.comap canonicalPrepInverseBank).regs 35) (pack W db) (z.comap canonicalPrepInverseBank).mem := by
      rw [hDB]
      change Block.HoldsList 3 (pack W db) z.mem
      exact hzCall.state.holds_database (by omega) rfl
    have hzPair : (z.comap canonicalPrepInverseBank).regs 33 = buf.factorBase := hzInit.pairScratch.trans
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.factorBase).1).trans hSetup.tabulateFactor)
    have hzParent : (z.comap canonicalPrepInverseBank).regs 34 = buf.temporary := hzInit.parentScratch.trans
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.outputBase).1).trans hSetup.tabulateOutput)
    have hPairParent : (z.comap canonicalPrepInverseBank).regs 33 + 4 * lagrangeWidth J ≤
        (z.comap canonicalPrepInverseBank).regs 34 := by
      rw [hzPair, hzParent]
      apply Nat.add_le_add_left
      exact hPair.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have hParentEnd : Fits W ((z.comap canonicalPrepInverseBank).regs 34 + lagrangeWidth J) := by
      rw [hzParent]
      apply hFit.of_le
      change H + R + R + q * R + lagrangeWidth J ≤ H + R + (q + 4) * R
      rw [Nat.add_mul]
      omega
    have hRows (i : Fin (ℓ + 1)) {j : ℕ} (v : TaskAt n J jStar i.val j) (h : jStar < j)
        (pair : TabulationPair v.Alphabet (cfg.stage j h).labels) (_ : CanonicalTaskAncestry cfg v)
        (hDigit : componentPairDigit J jStar (ℓ + 1) ((u.child cfg hj).componentCoord (κ, p)).val i =
          (cfg.pairCoord h v.letterCoord pair).val) :
        (z.comap canonicalPrepInverseBank).regs 32 + 6 * i.val + 5 < buf.arrayBase ∧
        (geometry i.val).1 + truncationBlocks j jStar * lagrangeWidth jStar ≤ buf.arrayBase ∧
        Block.HoldsList ((z.comap canonicalPrepInverseBank).regs 32 + 6 * i.val)
          (inverseTaskDescriptor v cfg h pair (geometry i.val).1).words (z.comap canonicalPrepInverseBank).mem ∧
        (∀ a < truncationBlocks j jStar * lagrangeWidth jStar,
          (z.comap canonicalPrepInverseBank).mem ((geometry i.val).1 + a) = (geometry i.val).2 a) ∧
        ∀ (ν : Fin (truncationBlocks j jStar)) (k : Fin (lagrangeWidth jStar)),
          (geometry i.val).2 (ν.val * lagrangeWidth jStar + k.val) =
            (((cfg.stage j h).labels.path pair.1).terminalEmbedding ν k).val := by
      rw [hp] at hDigit
      obtain ⟨hDesc, hGeo, hDescRow, hEmbed⟩ :=
        canonical_prep_retained_inverse_rows hyComponent hv hzMem i v h pair hDigit.symm
      have hDescBase : (z.comap canonicalPrepInverseBank).regs 32 = prepComponentDescriptorBase H (ℓ + 1) := hzInit.descriptorBase
      rw [hDescBase]
      have hGeometryBase : (geometry i.val).1 = prepComponentGeometryBase H J jStar (ℓ + 1) i.val + truncationBlocks j jStar := by
        dsimp [geometry, geomBase]
        rw [v.stage_eq]
      refine ⟨hDesc.trans_le hMArray, ?_, ?_, fun _ _ => rfl, ?_⟩
      · rw [hGeometryBase]
        exact hGeo.trans hMArray
      · rw [hGeometryBase]
        exact hDescRow
      · intro ν k
        change z.mem ((geometry i.val).1 + (ν.val * lagrangeWidth jStar + k.val)) = _
        rw [hGeometryBase]
        exact hEmbed ν k
    have hArrayEnd : Fits W (buf.arrayBase + R) := hFit.of_le (by
      change H + R + R ≤ H + R + (q + 4) * R
      rw [Nat.add_mul]
      omega)
    obtain ⟨v, hvExec, hvArray, hvMem⟩ := prep_canonical_inverse_exec (x := z.comap canonicalPrepInverseBank)
      huAnc hj κ p geometry db hn (by omega) hLevel hJ.le hInverse hzInit.one hBase
      (hzInit.databaseLength.trans hyCall.state.regs.databaseLength) hFitN hDBWords hDBEnd hzInit.size hArrayEnd
      (hzPair.symm ▸ (le_rfl : buf.arrayBase + R ≤ buf.factorBase)) hPairParent hParentEnd hRows
    have hInvTime : (ℓ + 1) * (80 * 2 ^ (r * jStar + 1) + 58) + 49 ≤ K :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hLevel) _
    have hInv : ∃ v, ExecWithin W (inverseInitialArrayCode (ℓ + 1)) (z.comap canonicalPrepInverseBank) v (K * (d * R)) ∧
        PackedTableAt W v buf.arrayBase A ∧ ∀ a < buf.arrayBase, v.mem a = z.mem a :=
      ⟨v, hvExec.mono (Nat.mul_le_mul_right _ hInvTime), hvArray, hvMem⟩
    have hTopLe : top ≤ J := Nat.sub_le ..
    have hGeomLayout := decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1
    have hGeomLength : ((decodedPathOfTrace (top - jStar) path).geometryWords jStar).length =
        d + d * lagrangeWidth jStar := (inverse_decoded_geometry_layout stage.trace stage.trace_valid p.1 y.mem hGeometry).2.1
    have hGeomEnd : masksBase + d + d * lagrangeWidth jStar ≤ M :=
      (canonical_prep_retained_inverse_rows hyComponent hv hzMem i u hj p hLast).2.1
    have hzGeom : Block.HoldsList masksBase ((decodedPathOfTrace (top - jStar) path).geometryWords jStar) z.mem := by
      apply hGeometry.frame
      intro a _ ha
      change a < masksBase + ((decodedPathOfTrace (top - jStar) path).geometryWords jStar).length at ha
      rw [hGeomLength, ← Nat.add_assoc] at ha
      exact hzMem a (ha.trans_le hGeomEnd)
    have hMasks := prep_terminal_mask_of_geometry (mem := z.mem) p.1 (hGeomLayout.2.2 ▸ hzGeom)
    have hMaskEnd : masksBase + d ≤ buf.arrayBase := (show masksBase + d ≤ M by omega).trans hMArray
    have hMemo : PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ
        ((z.comap canonicalPrepRegionBanks.emit).comap (regionFactorOracleBank 18)) := ⟨hzMasks, hzScalars, hMasks, hzValues⟩
    have hQLe := canonical_prep_region_alphabet_le jStar ℓ
    have hμPos : 1 ≤ μ := by
      have h := inverse_terminal_alphabet_bits_le_summary jStar (alphabetBits jStar ℓ)
      have hw : 1 ≤ lagrangeWidth jStar := by
        unfold lagrangeWidth
        have h := Nat.one_lt_two_pow (n := jStar + 1) (by omega)
        omega
      have ha : 1 ≤ alphabetBits jStar ℓ := Nat.pow_pos hw
      exact (Nat.mul_pos ha hw).trans_le h
    have hBounds := prep_region_buffer_bounds (outputEnd := H) (workWords := R)
      (μ := summaryLength jStar (Fintype.card u.Alphabet)) A hW
      (Nat.one_le_two_pow : 1 ≤ 2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
      (by rwa [hQ, hμ]) (Nat.one_le_two_pow : 1 ≤ d) (by rwa [hμ]) (by rwa [hQ, hμ])
    have hBuf : prepRegionBuffers H R d (2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
        (summaryLength jStar (Fintype.card u.Alphabet)) = buf := by rw [hQ, hμ]
    rw [hBuf] at hBounds
    have hSetup' := canonical_prep_region_setup_of_frame hSetup hzLow
    have hSetupTyped : PrepRegionSetupResult canonicalPrepRegionBanks d
        (2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
        (summaryLength jStar (Fintype.card u.Alphabet)) (header + 1) (slot.val * R) buf z z := by
      rwa [hQ, hμ]
    have hBoundsTyped : PrepRegionBufferBounds W d (2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
        (summaryLength jStar (Fintype.card u.Alphabet)) (header + 1 + (pack W (prepLeafPrefix table slot.val)).length) buf A := by
      have hb := hBounds
      -- Only the end of the packed output prefix is needed at the call boundary.
      exact ⟨hb.width, hb.alphabet, hb.alphabetLe, hb.degree, hb.degreeFits, hb.factorBitsFit, hb.arrayEndFits,
        hb.factorEndFits, hb.temporaryEndFits, hb.scratchEndFits, hb.scratchArray, hb.scratchFactor, hb.scratchTemporary,
        hb.evaluatorArray, hb.factorArray, hOut.trans hb.factorAfter, hOut.trans hb.evaluatorAfter,
        hOut.trans hb.temporaryAfter, hOut.trans hb.scratchAfter⟩
    have hFieldJStar : stageFieldDegree jStar < W := by
      have h := hj.le.trans hTopLe
      have h₁ : stageFieldDegree jStar ≤ stageFieldDegree J := by unfold stageFieldDegree; omega
      exact h₁.trans_lt hField
    have hFactorReady := prep_region_geometry_ready_of_terminal_rows (initialBank := canonicalPrepInverseBank)
      layout letter A masks ζ hSetupTyped hBoundsTyped hOutArray hMaskEnd hSArray
      (hMaskEnd.trans (Nat.le_add_right ..)) (hSArray.trans (Nat.le_add_right ..))
      (Or.inl (Nat.le_add_right ..))
      hFieldJStar
      (by simpa only [hAlpha, alphabet_bits_eq, canonicalPrepFactorKeyWidth] using hKey) hMemo hInv
    have hOracle := canonical_prep_terminal_oracle_eq tower trunc hStar u.letterCoord
    have hOracleReindex := (congrArg (canonicalPrepTerminalOracle tower trunc hStar) hAlphaLog).symm.trans hOracle
    have hCost' : terminalFactorTime jStar (Fintype.card u.Alphabet) ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar) + 5 ≤ evalCost := by
      simpa only [hAlpha, hAlphaLog, canonicalPrepOracleTime] using hCost
    have hReady := prep_region_geometry_ready_mono hFactorReady hCost'
    rw [← hOracleReindex] at hReady
    let typedQ := 2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar)
    let typedμ := summaryLength jStar (Fintype.card u.Alphabet)
    have hTyped : ∃ (tables : Bits (typedQ ^ d) × (Fin d → Bits (2 ^ typedμ * typedQ)))
        (invariant : Data 18 → Prop),
        PrepRegionGeometryReady canonicalPrepRegionBanks canonicalPrepInverseBank W d typedQ typedμ
          (header + 1 + (pack W (prepLeafPrefix table slot.val)).length) (header + 1) (slot.val * R) evalCost
          (ℓ + 1) (K * (d * R)) buf tables (canonicalPrepTerminalOracle tower trunc hStar (alphabetBits jStar ℓ))
          prepTerminalFactorSlots invariant z ∧ ∀ i' : Fin R, ∀ k : Fin (2 ^ (typedμ * d)),
            i'.val = k.val → tabulateResult tables k = prepLeafRegion table slot i' := by
      refine ⟨(A, factors), _, hReady, ?_⟩
      intro i' k hk
      have he : k = Fin.cast ((prep_leaf_region_length_eq u).trans (congrArg (2 ^ ·) (Nat.mul_comm _ _))) i' := Fin.ext hk.symm
      rw [he]
      exact prep_leaf_region_eq_terminal_factors cfg hn ht hJ b u hj huServer db slot κ p hSlot ζ
        (certified_stage_terminal_scalar_eq stage p.1) i'
    have hTypedQ : typedQ = q := hQ
    have hTypedμ : typedμ = μ := hμ
    rw [hTypedQ, hTypedμ] at hTyped
    obtain ⟨tables, invariant, hzReady, hzResult⟩ := hTyped
    exact ⟨buf, tables, invariant, hzReady, funext fun i' => hzResult i' i' rfl⟩
  · have hIdle : ExecWithin W (.op (.copy canonicalPrepRegionValid canonicalPrepRegionValid) : Code Basis.standard 392) y y 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecWithin.copy (B := Basis.standard) (w := W) (x := y) (d := canonicalPrepRegionValid) (s := canonicalPrepRegionValid))
    have hExec := haa.seq (hy.seq (hIdle.branch_neg (pos := canonicalPrepOccupiedGeometry jStar ℓ) (hv ∘ hyCond.mp)))
    refine ⟨y, hExec.mono ?_, hyCall, ?_, fun h => (hv h).elim⟩
    · change 5 + (decodeTime + (1 + 2)) ≤ decodeTime + (terminalTime + 66)
      omega
    intro _
    refine prep_leaf_table_region_padding cfg hn ht hJ b u hj huServer db slot ?_
    rintro ⟨⟨κ, p⟩, he⟩
    exact hv (hyValid.mpr ⟨κ, p, congrArg Fin.val he⟩)

open Filter

theorem canonical_prep_path_time_le {J jStar top : ℕ} (hTop : top ≤ J) (hCutoff : jStar ≤ top) :
    11 + (22 + readComponentGeometryTime jStar (top - jStar) + (6 * lagrangeWidth top + 24)) ≤
      2300 * (2 ^ J) ^ 4 := by
  let v := 2 ^ J
  let depth := top - jStar
  have hv : 1 ≤ v := Nat.one_le_two_pow
  have hTopV : top + 1 ≤ v := (show top + 1 ≤ 2 ^ top from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right two_pos hTop)
  have hD : depth + 2 ≤ 2 * v := by have := Nat.sub_le top jStar; omega
  have hW : lagrangeWidth top + 1 ≤ 2 * v := by
    unfold lagrangeWidth
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _), pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hTop)
  have hSum : jStar + depth = top := Nat.add_sub_of_le hCutoff
  have hGeom := readPathGeometryBudget_le jStar depth
  rw [hSum] at hGeom
  have hGeomV : readPathGeometryBudget jStar depth ≤ 2160 * v ^ 4 := by
    calc
      _ ≤ (2 * v) * (540 * v ^ 2 * (2 * v)) := hGeom.trans (by gcongr)
      _ = _ := by ring
  have hV4 : v ≤ v ^ 4 := Nat.le_self_pow (by decide) _
  have hOne4 : 1 ≤ v ^ 4 := hv.trans hV4
  unfold readComponentGeometryTime
  change 11 + (22 + (readPathGeometryBudget jStar depth + (1 + ((11 + 11) + 2))) + (6 * lagrangeWidth top + 24)) ≤ 2300 * v ^ 4
  omega

private def canonicalPrepGeometryPoly (jStar level : ℕ) : ℕ :=
  2300 * (level + 1) + (41 + componentDecodeTime (level + 1) + 3 * (level + 1) + 1 +
    normalizeComponentPathsTime (level + 1) + 66) +
    (12019 * (2 ^ jStar) ^ 8 + 10300 * (2 ^ jStar) ^ 9)

private theorem canonical_prep_geometry_time_le {J jStar level : ℕ} (hStage : (level + 1) * jStar ≤ J) :
    let depth := J - level * jStar - jStar
    let top := J - level * jStar
    let T := 2300 * (2 ^ J) ^ 4
    41 + componentDecodeTime (level + 1) + ((T + 3) * (level + 1) + 1) + normalizeComponentPathsTime (level + 1) +
      (modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar depth + 66) ≤
        canonicalPrepGeometryPoly jStar level * (2 ^ J) ^ 9 := by
  dsimp only
  let top := J - level * jStar
  let d := truncationBlocks top jStar
  let v := 2 ^ J
  have hTop : top ≤ J := Nat.sub_le ..
  have hSum : level * jStar + jStar ≤ J := by simpa [Nat.add_mul] using hStage
  have hCutoff : jStar ≤ top := by dsimp [top]; omega
  have hv : 0 < v := Nat.two_pow_pos _
  have hd : d ≤ v := Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans hTop)
  have h4 : v ^ 4 ≤ v ^ 9 := Nat.pow_le_pow_right hv (by decide)
  have h8 : d ^ 8 ≤ v ^ 9 := (Nat.pow_le_pow_left hd 8).trans (Nat.pow_le_pow_right hv (by decide))
  have h9 : d ^ 9 ≤ v ^ 9 := Nat.pow_le_pow_left hd 9
  have hOne : 1 ≤ v ^ 9 := Nat.pow_pos hv
  have hTerminal : terminalWeightArrayBudget jStar (top - jStar) ≤ (12019 * (2 ^ jStar) ^ 8) * v ^ 9 :=
    (terminalWeightArraySteps_le_blocks top jStar hCutoff).trans (Nat.mul_le_mul_left _ h8)
  have hModulus : modulusTableTime (stageFieldDegree top) ≤ (10300 * (2 ^ jStar) ^ 9) * v ^ 9 :=
    (modulusTableTime_le_blocks top jStar hCutoff).trans (Nat.mul_le_mul_left _ h9)
  let excess := 41 + componentDecodeTime (level + 1) + 3 * (level + 1) + 1 +
    normalizeComponentPathsTime (level + 1) + 66
  have hExtra : excess ≤ excess * v ^ 9 := Nat.le_mul_of_pos_right _ hOne
  have hPath := Nat.mul_le_mul_left (2300 * (level + 1)) h4
  unfold canonicalPrepGeometryPoly
  change 41 + componentDecodeTime (level + 1) + ((2300 * v ^ 4 + 3) * (level + 1) + 1) +
      normalizeComponentPathsTime (level + 1) + (modulusTableTime (stageFieldDegree top) +
        terminalWeightArrayBudget jStar (top - jStar) + 66) ≤
    (2300 * (level + 1) + excess + (12019 * (2 ^ jStar) ^ 8 + 10300 * (2 ^ jStar) ^ 9)) * v ^ 9
  calc
    _ = (2300 * (level + 1)) * v ^ 4 + excess +
        (terminalWeightArrayBudget jStar (top - jStar) + modulusTableTime (stageFieldDegree top)) := by dsimp [excess]; ring
    _ ≤ _ := by
      calc
        _ ≤ (2300 * (level + 1)) * v ^ 9 + excess * v ^ 9 +
            ((12019 * (2 ^ jStar) ^ 8) * v ^ 9 + (10300 * (2 ^ jStar) ^ 9) * v ^ 9) :=
          Nat.add_le_add (Nat.add_le_add hPath hExtra) (Nat.add_le_add hTerminal hModulus)
        _ = _ := by ring

private def canonicalPrepWorkspacePoly (jStar level : ℕ) : ℕ :=
  max (max (47 * (level + 2)) 8) (canonicalPrepGeometryPoly jStar level)

private theorem eventually_canonical_prep_numeric (jStar level : ℕ) :
    ∀ᶠ n in atTop, let J := firstTreeStage n
      let R := prepLeafRegionLength J jStar level
      (∀ H, prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + R) ∧
      4 * lagrangeWidth J ≤ R ∧
      canonicalPrepGeometryPoly jStar level * (2 ^ J) ^ 9 ≤ R := by
  filter_upwards [eventually_prep_leaf_polynomial_le_region jStar level (canonicalPrepWorkspacePoly jStar level) 9]
    with n hn
  dsimp only at hn ⊢
  let J := firstTreeStage n
  let C := canonicalPrepWorkspacePoly jStar level
  let v := 2 ^ J
  have hv : 0 < v := Nat.two_pow_pos _
  have h2 := Nat.pow_le_pow_right hv (show 2 ≤ 9 by decide)
  have h9 := Nat.le_self_pow (n := 9) (by decide) v
  refine ⟨fun H => (prep_component_workspace_le H J jStar (level + 1)).trans
    (Nat.add_le_add_left ((Nat.mul_le_mul ?_ h2).trans hn) H), ?_, (Nat.mul_le_mul_right _ (le_max_right ..)).trans hn⟩
  · exact (le_max_left (47 * (level + 2)) 8).trans (le_max_left ..)
  · have hw : lagrangeWidth J ≤ 2 * v := by
      unfold lagrangeWidth
      rw [pow_succ, Nat.mul_comm]
      exact Nat.sub_le ..
    calc
      4 * lagrangeWidth J ≤ 4 * (2 * v) := Nat.mul_le_mul_left 4 hw
      _ = 8 * v := by ring
      _ ≤ _ := (Nat.mul_le_mul ((le_max_right (47 * (level + 2)) 8).trans (le_max_left ..)) h9).trans hn

private def canonicalPrepGeometryWidth (jStar r level : ℕ) : ℕ :=
  max (max 5 (2 ^ (r + 1))) <|
    max (prepRegionSourceWidth jStar level 1) <|
    max (canonicalPrepFactorKeyWidth jStar level + 1) (2 * alphabetBits jStar level)

private theorem canonical_prep_geometry_shift_fit {n W jStar level : ℕ} (hn : 2 ≤ n)
    (hW : logWidth (2 * alphabetBits jStar level) n ≤ W) :
    ∀ i : Fin (level + 1), Fits W (alphabetBits jStar i.val * lagrangeWidth (firstTreeStage n - i.val * jStar)) := by
  intro i
  have hAlpha : alphabetBits jStar i.val ≤ alphabetBits jStar level := by
    unfold alphabetBits
    apply Nat.pow_le_pow_right _ (Nat.le_of_lt_succ i.isLt)
    unfold lagrangeWidth
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hWidth : lagrangeWidth (firstTreeStage n - i.val * jStar) ≤ 2 * (Nat.log 2 n + 1) := by
    unfold lagrangeWidth
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right two_pos (Nat.sub_le ..)).trans (stage_power_le_log_succ hn)))
  have hProd := Nat.mul_le_mul hAlpha hWidth
  have hBound : alphabetBits jStar level * (2 * (Nat.log 2 n + 1)) ≤ W := by
    rw [← mul_assoc, mul_comm (alphabetBits jStar level) 2]
    exact hW
  exact (hProd.trans hBound).trans_lt Nat.lt_two_pow_self

set_option maxHeartbeats 900000 in
/-- The fixed code prepares the exact padded component, with enough scratch for
its validated ancestor paths and the terminal weights of the occupied region. -/
theorem canonical_prep_region_geometry_for {t jStar : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t) :
    PrepRegionGeometryFor (configuration tower trunc hStar) ht := by
  let r := Nat.clog 2 (t + 1)
  let K := r * (80 * 2 ^ (r * jStar + 1) + 58) + 49
  let width (b : Fin (t + 1)) := canonicalPrepGeometryWidth jStar r (serverLeafLevel t b)
  let cost (b : Fin (t + 1)) := canonicalPrepOracleTime jStar (serverLeafLevel t b)
  let k := Finset.univ.sup width
  let evalCost := Finset.univ.sup cost
  have hEvent (b : Fin (t + 1)) := eventually_atTop.mp (eventually_canonical_prep_numeric jStar (serverLeafLevel t b))
  choose N hN using hEvent
  let n₀ := Finset.univ.sup N
  refine ⟨360, 18, k, n₀, 1, 1, K, evalCost, canonicalPrepRegionBanks, rfl,
    consecutive_prep_region_setup_bank_injective 18 281, canonicalPrepRegionValid, canonicalPrepInverseBank,
    fun b => canonicalPrepRegionGeometry jStar (serverLeafLevel t b),
    fun b => canonicalPrepTerminalOracle tower trunc hStar (alphabetBits jStar (serverLeafLevel t b)),
    prepTerminalFactorSlots, canonical_prep_region_initial_bank, ?_⟩
  intro n hn₀ hn hJ b db W hWidth hW
  dsimp only
  let ℓ := serverLeafLevel t b
  let J := firstTreeStage n
  let C := 2 ^ componentBits J jStar (ℓ + 1)
  let R := prepLeafRegionLength J jStar ℓ
  let q := prepTerminalAlphabet jStar ℓ
  let d := truncationBlocks (J - ℓ * jStar) jStar
  let H := 3 + packedWordCount W n + 1 + packedWordCount W (C * R)
  have hbWidth : width b ≤ k := Finset.le_sup (f := width) (Finset.mem_univ b)
  have hBound (a : ℕ) (ha : a ≤ width b) : logWidth a n ≤ W := (logWidth_mono (ha.trans hbWidth) le_rfl).trans hWidth
  have hbCost : cost b ≤ evalCost := Finset.le_sup (f := cost) (Finset.mem_univ b)
  have hbN : N b ≤ n := (Finset.le_sup (f := N) (Finset.mem_univ b)).trans hn₀
  obtain ⟨hWork, hPair, hTime⟩ := hN b n hbN
  have hFive := hBound 5 ((le_max_left 5 (2 ^ (r + 1))).trans (le_max_left ..))
  have hW2 : 2 ≤ W := by unfold logWidth at hFive; omega
  have hFitN := fits_of_le_of_log_width (by decide : 1 ≤ 5) hFive (le_rfl : n ≤ n)
  have hInv := hBound (2 ^ (r + 1)) ((le_max_right 5 (2 ^ (r + 1))).trans (le_max_left ..))
  have hRegionWidth : logWidth (prepRegionSourceWidth jStar ℓ 1) n ≤ W :=
    hBound _ ((le_max_left (prepRegionSourceWidth jStar ℓ 1) _).trans (le_max_right ..))
  have hKeyWidth := hBound (canonicalPrepFactorKeyWidth jStar ℓ + 1)
    ((le_max_left _ (2 * alphabetBits jStar ℓ)).trans ((le_max_right (prepRegionSourceWidth jStar ℓ 1) _).trans (le_max_right ..)))
  have hKey : Fits W (2 ^ canonicalPrepFactorKeyWidth jStar ℓ) := by
    have h : canonicalPrepFactorKeyWidth jStar ℓ + 1 ≤ W :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hKeyWidth
    unfold Fits
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have hShiftWidth := hBound (2 * alphabetBits jStar ℓ)
    ((le_max_right (canonicalPrepFactorKeyWidth jStar ℓ + 1) _).trans
      ((le_max_right (prepRegionSourceWidth jStar ℓ 1) _).trans (le_max_right ..)))
  obtain ⟨hField, hLagrange⟩ := prepDecoder_width hn hFive
  obtain ⟨hJFit, hFits, hFit⟩ := prep_region_source_addresses_fit hn hRegionWidth
  have hC : Fits W C := hFits.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hStage : (ℓ + 1) * jStar ≤ J := by
    have hd := (leaf_depth_le_height (tree t) (leaves t b)).trans (tree_height_le t)
    rw [server_leaf_depth (configuration tower trunc hStar) hn ht hJ b] at hd
    exact (Nat.mul_le_mul_right _ hd).trans hJ.le
  have hTimePath (i : Fin (ℓ + 1)) :
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
        (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ 2300 * (2 ^ J) ^ 4 := by
    apply canonical_prep_path_time_le (Nat.sub_le ..)
    have hSub := (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt i.isLt)).trans hStage
    rw [Nat.succ_mul] at hSub
    omega
  have hLocal := canonical_prep_region_geometry_execWithin tower trunc hStar ht hn hJ b db hW2 hFitN hJFit hLagrange
    hField hInv hKey hbCost (canonical_prep_geometry_shift_fit hn hShiftWidth) hC (by simpa only [Nat.one_mul] using hFit)
      (hWork H) hPair hTimePath
  refine ⟨hJFit, hFits, hFit, ?_⟩
  intro slot x a hCall hSetup
  obtain ⟨z, hz, hzSpec⟩ := hLocal slot x a hCall (by simpa only [Nat.one_mul] using hSetup)
  have hSteps := (canonical_prep_geometry_time_le hStage).trans hTime
  have hDR : R ≤ d * R := Nat.le_mul_of_pos_left R (Nat.two_pow_pos _)
  have hSteps' := hz.mono (hSteps.trans hDR)
  exact ⟨z, by simpa only [Nat.one_mul] using hSteps', hzSpec⟩

end DesignPIR.Lib.TreeServers
