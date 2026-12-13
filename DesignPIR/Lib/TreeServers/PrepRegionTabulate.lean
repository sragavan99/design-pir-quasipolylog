import DesignPIR.Lib.TreeServers.PrepAssembly
import DesignPIR.Lib.TreeServers.BlockFactor
import DesignPIR.Lib.TreeServers.RegionTabulate
import DesignPIR.Lib.TreeServers.Tabulation
import DesignPIR.Lib.TwoServers.RegionFactors

/-! Install the selected padded tree region using the checked factor emitter,
partial summation, and packed region copy. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Tables RamKit TwoServers TreeBuild Finset

open Classical in
/-- The frozen leaf uses the same block and bit order as partial summation. -/
theorem tabulate_result_eq_leaf_region {DB Alphabet X I O : Type}
    [Fintype Alphabet] {j jStar D e q a c terminalAlphabet : ℕ}
    {stage : DepirStageData j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : DB) (κ : I)
    (p : TabulationPair Alphabet stage.labels)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin terminalAlphabet)
    (offset : Fin (2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))) :
    tabulateResult (regionTables summaries p (padArray hD diamond (task.arrays db κ))
        letter leafSummaryCode) (Fin.cast (congrArg (2 ^ ·) (Nat.mul_comm _ _)) offset) =
      leafPrep task hD diamond stage summaries layout db
        (finProdFinEquiv (layout.componentCoord (κ, p), offset)) := by
  rw [leafPrep_region_apply]
  let h := leafSummaryTupleCode.symm offset
  have hIndex : Fin.cast (congrArg (2 ^ ·) (Nat.mul_comm _ _)) offset =
      regionIndex leafSummaryCode h := by
    rw [← leafSummaryTupleCode.apply_symm_apply offset, leafSummaryTupleCode_apply]
    exact Fin.ext rfl
  rw [hIndex]
  exact tabulate_result_eq_tabulated_database summaries p (padArray hD diamond (task.arrays db κ))
    letter leafSummaryCode h

/-- The three subroutines receive separate banks and leave the leaf loop registers alone. -/
structure PrepRegionBanks (r oracleRegs : ℕ) where
  leaf : Fin 32 → Fin r
  emit : Fin (oracleRegs + 16) → Fin r
  tabulate : Fin 32 → Fin r
  copy : Fin 13 → Fin r
  emitInjective : Function.Injective emit
  tabulateInjective : Function.Injective tabulate
  copyInjective : Function.Injective copy
  emitLeaf : ∀ i j, emit i ≠ leaf j
  emitTabulate : ∀ i j, emit i ≠ tabulate j
  emitCopy : ∀ i j, emit i ≠ copy j
  tabulateLeaf : ∀ i j, tabulate i ≠ leaf j
  copyLeaf : ∀ i j, copy i ≠ leaf j
  tabulateCopy : ∀ i j, tabulate i ≠ copy j

/-- Word addresses of the packed array, packed factors, temporary output,
and the two workspaces used by factor evaluation and partial summation. -/
structure PrepRegionBuffers where
  arrayBase : ℕ
  factorBase : ℕ
  temporary : ℕ
  tabulateScratch : ℕ
  evaluatorScratch : ℕ
  evaluatorWords : ℕ

/-- The workspace bounds independent of the computed factor entries. All
writes before the final copy lie beyond the packed leaf output. -/
structure PrepRegionBufferBounds (W d q μ outputEnd : ℕ) (buf : PrepRegionBuffers)
    (A : Bits (q ^ d)) : Prop where
  width : 2 ≤ W
  alphabet : 1 ≤ q
  alphabetLe : q ≤ 2 ^ μ
  degree : 1 ≤ d
  degreeFits : Fits W d
  factorBitsFit : Fits W (2 ^ μ * q)
  arrayEndFits : Fits W (buf.arrayBase + q ^ d)
  factorEndFits : Fits W (buf.factorBase + d * tableWords W (2 ^ μ * q))
  temporaryEndFits : Fits W (buf.temporary + 2 ^ (μ * d))
  scratchEndFits : Fits W (buf.tabulateScratch + 2 * 2 ^ (μ * d))
  scratchArray : DisjointWords buf.tabulateScratch (2 * 2 ^ (μ * d))
    buf.arrayBase (pack W A).length
  scratchFactor : DisjointWords buf.tabulateScratch (2 * 2 ^ (μ * d))
    buf.factorBase (d * tableWords W (2 ^ μ * q))
  scratchTemporary : DisjointWords buf.tabulateScratch (2 * 2 ^ (μ * d))
    buf.temporary (tableWords W (2 ^ (μ * d)))
  evaluatorArray : DisjointWords buf.evaluatorScratch buf.evaluatorWords
    buf.arrayBase (pack W A).length
  factorArray : DisjointWords buf.factorBase (d * tableWords W (2 ^ μ * q))
    buf.arrayBase (pack W A).length
  factorAfter : outputEnd ≤ buf.factorBase
  evaluatorAfter : outputEnd ≤ buf.evaluatorScratch
  temporaryAfter : outputEnd ≤ buf.temporary
  scratchAfter : outputEnd ≤ buf.tabulateScratch

/-- Register setup and exact packed source data supplied by the valid preparation callback.
The binary array can come from the guarded inverse. The scalar oracle is called once per
factor entry at the corresponding block, summary, and terminal word. -/
structure PrepRegionTabulateReady {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (W d q μ outputEnd dstBase dstOffset evalCost : ℕ) (buf : PrepRegionBuffers)
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs)
    (invariant : Data oracleRegs → Prop) (x : Data r) : Prop where
  bounds : PrepRegionBufferBounds W d q μ outputEnd buf tables.1
  inputArray : PackedTableAt W x buf.arrayBase tables.1
  factorSpec : RegionFactorSpec W d q μ buf.factorBase buf.evaluatorScratch
    buf.evaluatorWords evalCost tables.2 oracle slots invariant
  factorInvariant : invariant ((x.comap banks.emit).comap (regionFactorOracleBank oracleRegs))
  emitDegree : (x.comap banks.emit).regs FactorEmitReg.degree = d
  emitAlphabet : (x.comap banks.emit).regs FactorEmitReg.alphabet = q
  emitSummary : (x.comap banks.emit).regs FactorEmitReg.summaryWidth = μ
  emitBase : (x.comap banks.emit).regs FactorEmitReg.base = buf.factorBase
  tabulateDegree : x.regs (banks.tabulate TabulateReg.degree) = d
  tabulateAlphabet : x.regs (banks.tabulate TabulateReg.alphabet) = q
  tabulateSummary : x.regs (banks.tabulate TabulateReg.summaryWidth) = μ
  tabulateArray : x.regs (banks.tabulate TabulateReg.arrayBase) = buf.arrayBase
  tabulateFactor : x.regs (banks.tabulate TabulateReg.factorBase) = buf.factorBase
  tabulateOutput : x.regs (banks.tabulate TabulateReg.outputBase) = buf.temporary
  tabulateScratch : x.regs (banks.tabulate TabulateReg.scratchBase) = buf.tabulateScratch
  copyBase : x.regs (banks.copy 1) = dstBase
  copyOffset : x.regs (banks.copy 2) = dstOffset

/-- Emit the packed factor tables, run partial summation, then install the
result at the potentially unaligned bit offset of the selected region. -/
def prepRegionEmitTabulateCode {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs) :
    Code Basis.standard r :=
  .seq ((regionFactorsCode oracle slots).rename banks.emit) (regionTabulateCode banks.tabulate banks.copy)

/-- Total budget for a fixed alphabet and scalar evaluator, after the array
and geometry preparation. The multiplier is independent of degree and word width. -/
def prepRegionTabulateTime (d q μ evalCost prepareTime : ℕ) : ℕ :=
  prepareTime + (q * (evalCost + 40) + 110 * q + 24 + 9) * (d * 2 ^ (μ * d))

private theorem packed_table_frame {W n r base : ℕ} {bits : Bits n} {x y : Data r}
    (h : PackedTableAt W x base bits)
    (frame : ∀ i < (pack W bits).length, y.mem (base + i) = x.mem (base + i)) :
    PackedTableAt W y base bits := by
  intro i hi
  exact (frame i hi).trans (h i hi)

set_option maxHeartbeats 650000 in
/-- Once the array and factor oracle are ready, this callback installs precisely
the selected leaf region and preserves the original input and leaf loop state. -/
theorem prep_region_emit_tabulate_execWithin {r oracleRegs W n J header C d q μ evalCost : ℕ}
    {banks : PrepRegionBanks r oracleRegs} {buf : PrepRegionBuffers}
    {tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))}
    {table : Bits (C * 2 ^ (μ * d))} {origin x : Data r} {slot : Fin C}
    {oracle : Code Basis.standard oracleRegs} {slots : RegionFactorOracleRegs oracleRegs}
    {invariant : Data oracleRegs → Prop}
    (leafCall : PrepLeafRegionCall banks.leaf W n J header C (2 ^ (μ * d)) table origin slot x)
    (call : PrepRegionTabulateReady banks W d q μ
      (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
      (header + 1) (slot.val * 2 ^ (μ * d)) evalCost buf tables oracle slots invariant x)
    (hIndex : Fits W (C * 2 ^ (μ * d)))
    (hOutput : Fits W (header + 1 + (pack W (prepLeafPrefix table slot.val)).length))
    (hValue : tabulateResult tables = prepLeafRegion table slot) :
    ∃ y, ExecWithin W (prepRegionEmitTabulateCode banks oracle slots) x y
        (d * (2 ^ μ * q) * (evalCost + 40) + 110 * (d * q * 2 ^ (μ * d)) + 24 * 2 ^ (μ * d) + 8) ∧
      PrepLeafRegionResult banks.leaf W n J header C (2 ^ (μ * d)) table origin slot y := by
  let R := 2 ^ (μ * d)
  let leafPrefix := prepLeafPrefix table slot.val
  let E := d * tableWords W (2 ^ μ * q)
  let T := d * (2 ^ μ * q) * (evalCost + 40)
  have hReady : ∃ t, ExecWithin W (regionFactorsCode oracle slots) (x.comap banks.emit) t T ∧
      (∀ ν : Fin d, PackedTableAt W t (buf.factorBase + ν.val * tableWords W (2 ^ μ * q))
        (tables.2 ν)) ∧
      (∀ j, OutsideWords buf.evaluatorScratch buf.evaluatorWords j →
        OutsideWords buf.factorBase E j → t.mem j = x.mem j) := by
    obtain ⟨t, steps, he, htime, ht, _, hf⟩ := region_factors_exec call.factorSpec
      call.bounds.degree call.emitDegree call.emitAlphabet call.emitSummary call.emitBase call.factorInvariant
    exact ⟨t, he.within.mono htime, ht, hf⟩
  obtain ⟨t, ht, ⟨htFactors, htFrame⟩, htRegs⟩ := ExecWithin.rename_post banks.emitInjective hReady
  have htArray : PackedTableAt W t buf.arrayBase tables.1 := by
    apply packed_table_frame call.inputArray
    intro i hi
    exact htFrame _ (outside_words_of_disjoint call.bounds.evaluatorArray hi)
      (outside_words_of_disjoint call.bounds.factorArray hi)
  have hW : 0 < W := Nat.zero_lt_of_lt call.bounds.width
  have hTmpLen : (pack W (tabulateResult tables)).length = tableWords W R :=
    length_pack_eq_table_words hW (Nat.two_pow_pos _) _
  have htab : TabulateCall W d q μ buf.arrayBase buf.factorBase buf.temporary buf.tabulateScratch
      tables (t.comap banks.tabulate) := by
    refine ⟨call.bounds.width, call.bounds.alphabet, call.bounds.alphabetLe, call.bounds.degree,
      call.bounds.degreeFits, call.bounds.factorBitsFit, call.bounds.arrayEndFits, call.bounds.factorEndFits,
      call.bounds.temporaryEndFits, call.bounds.scratchEndFits, call.bounds.scratchArray,
      call.bounds.scratchFactor, hTmpLen.symm ▸ call.bounds.scratchTemporary, htArray, htFactors,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact (htRegs _ (fun i => banks.emitTabulate i _)).trans (by first
      | exact call.tabulateDegree
      | exact call.tabulateAlphabet
      | exact call.tabulateSummary
      | exact call.tabulateArray
      | exact call.tabulateFactor
      | exact call.tabulateOutput
      | exact call.tabulateScratch)
  have hBase := (htRegs _ (fun i => banks.emitCopy i 1)).trans call.copyBase
  have hOffset := (htRegs _ (fun i => banks.emitCopy i 2)).trans call.copyOffset
  have hBefore : ∀ j < header + 1 + (pack W leafPrefix).length, t.mem j = x.mem j :=
    fun j hj => htFrame j (Or.inl (hj.trans_le call.bounds.evaluatorAfter))
      (Or.inl (hj.trans_le call.bounds.factorAfter))
  have hdst : RegionTabulateDestination W buf.temporary buf.tabulateScratch R
      (t.regs (banks.copy 1)) (t.regs (banks.copy 2)) leafPrefix t.mem := by
    rw [hBase, hOffset]
    have hEnd : slot.val * R + R ≤ C * R := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ slot.isLt
    exact ⟨leafCall.state.packed.frame (fun j _ hj => hBefore j hj), hEnd, hIndex.of_le hEnd, hOutput,
      Or.inr call.bounds.temporaryAfter, Or.inr call.bounds.scratchAfter⟩
  obtain ⟨y, hy, hyPacked, hyMem, _, _, hyRegs⟩ := regionTabulateCode_execWithin banks.tabulate banks.copy
    banks.tabulateInjective banks.copyInjective (fun i => ⟨banks.tabulateCopy i 1, banks.tabulateCopy i 2⟩)
    (banks.tabulateCopy TabulateReg.outputBase 4).symm htab hdst
  have hLeaf (i : Fin 32) : y.regs (banks.leaf i) = x.regs (banks.leaf i) :=
    (hyRegs _ (fun a => banks.tabulateLeaf a i) (fun a => banks.copyLeaf a i)).trans
      (htRegs _ (fun a => banks.emitLeaf a i))
  refine ⟨y, (ht.seq hy).mono ?_, ⟨?_, ?_, ?_⟩⟩
  · dsimp only [T]
    omega
  · obtain ⟨h0, h4, h6, h16, h18, h20, h24, h25, h26, h27, h28, h30⟩ := leafCall.state.regs
    exact ⟨(hLeaf 0).trans h0, (hLeaf 4).trans h4, (hLeaf 6).trans h6, (hLeaf 16).trans h16,
      (hLeaf 18).trans h18, (hLeaf 20).trans h20, (hLeaf 24).trans h24, (hLeaf 25).trans h25,
      (hLeaf 26).trans h26, (hLeaf 27).trans h27, (hLeaf 28).trans h28, (hLeaf 30).trans h30⟩
  · simpa only [hBase, hOffset, hValue] using hyPacked
  · intro j hj
    rw [← leafCall.state.inputFrame j hj, ← hBefore j (by omega)]
    apply hyMem
    · exact Or.inl (hj.trans_le ((show header ≤ header + 1 +
          (pack W (prepLeafPrefix table slot.val)).length by omega).trans call.bounds.temporaryAfter))
    · exact Or.inl (hj.trans_le ((show header ≤ header + 1 +
          (pack W (prepLeafPrefix table slot.val)).length by omega).trans call.bounds.scratchAfter))
    · intro i _
      rw [hBase]
      exact (hj.trans_le ((Nat.le_succ _).trans (Nat.le_add_right _ _))).ne

/-- Prepare the source data and skip the tabulator for padding. The leaf loop
already holds zero in the entire suffix that starts with this region. -/
def prepRegionTabulateCode {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (valid : Fin r) (prepare : Code Basis.standard r)
    (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs) : Code Basis.standard r :=
  .seq prepare (.branch (.eq valid (banks.leaf 30))
    (prepRegionEmitTabulateCode banks oracle slots) (.op (.copy valid valid)))

/-- A padding region is already present in the zero suffix of the current packed prefix. -/
theorem overwrite_prep_leaf_padding {C R : ℕ} (table : Bits (C * R)) (slot : Fin C)
    (hpadding : prepLeafRegion table slot = fun _ => 0) :
    overwritePackedRegion (prepLeafPrefix table slot.val) (slot.val * R) (prepLeafRegion table slot) =
      prepLeafPrefix table slot.val := by
  rw [hpadding]
  funext i
  unfold overwritePackedRegion
  split
  · rename_i hi
    simp [prepLeafPrefix, Nat.not_lt_of_ge hi.1]
  · rfl

/-- The source preparation may skip an unused component. An occupied component
supplies the packed initial array and the exact scalar evaluator contract. -/
def PrepRegionSourceReady {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (valid : Fin r) (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs)
    (W n J header C d q μ evalCost : ℕ) (table : Bits (C * 2 ^ (μ * d)))
    (origin : Data r) (slot : Fin C) (z : Data r) : Prop :=
  PrepLeafRegionCall banks.leaf W n J header C (2 ^ (μ * d)) table origin slot z ∧
    (z.regs valid ≠ 1 → prepLeafRegion table slot = fun _ => 0) ∧
    (z.regs valid = 1 → ∃ buf tables invariant,
      PrepRegionTabulateReady banks W d q μ
        (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
        (header + 1) (slot.val * 2 ^ (μ * d)) evalCost buf tables oracle slots invariant z ∧
      tabulateResult tables = prepLeafRegion table slot)


set_option maxHeartbeats 650000 in
/-- Supply exact array preparation and a scalar evaluator to obtain a full
region callback for the leaf loop. Its charge is linear in degree times
region length for a fixed alphabet and scalar evaluator. -/
theorem prep_region_tabulate_code_execWithin {r oracleRegs W n J header C d q μ evalCost prepareTime : ℕ}
    {banks : PrepRegionBanks r oracleRegs} {valid : Fin r}
    {table : Bits (C * 2 ^ (μ * d))} {origin x : Data r} {slot : Fin C}
    {prepare : Code Basis.standard r} {oracle : Code Basis.standard oracleRegs}
    {slots : RegionFactorOracleRegs oracleRegs}
    (hd : 1 ≤ d)
    (hIndex : Fits W (C * 2 ^ (μ * d)))
    (hOutput : Fits W (header + 1 + (pack W (prepLeafPrefix table slot.val)).length))
    (hprepare : ∃ z, ExecWithin W prepare x z prepareTime ∧
      PrepRegionSourceReady banks valid oracle slots W n J header C d q μ evalCost table origin slot z) :
    ∃ y, ExecWithin W (prepRegionTabulateCode banks valid prepare oracle slots) x y
        (prepRegionTabulateTime d q μ evalCost prepareTime) ∧
      PrepLeafRegionResult banks.leaf W n J header C (2 ^ (μ * d)) table origin slot y := by
  obtain ⟨z, hz, hCall, hUnused, hUsed⟩ := hprepare
  let R := 2 ^ (μ * d)
  have hOne : z.regs (banks.leaf 30) = 1 := hCall.state.regs.one
  have hDecide : (Cond.eq valid (banks.leaf 30)).Holds z ↔ z.regs valid = 1 := by
    rw [Cond.holds_eq, hOne]
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have hDR : 1 ≤ d * R := Nat.mul_pos hd hR
  have hRD : R ≤ d * R := Nat.le_mul_of_pos_left _ hd
  by_cases h : z.regs valid = 1
  · obtain ⟨buf, tables, invariant, hReady, hValue⟩ := hUsed h
    obtain ⟨y, hy, hPost⟩ := prep_region_emit_tabulate_execWithin hCall hReady hIndex hOutput hValue
    refine ⟨y, (hz.seq (hy.branch_pos (hDecide.mpr h))).mono ?_, hPost⟩
    have hS : 2 ^ μ ≤ R := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ hd)
    have hEmit : d * (2 ^ μ * q) * (evalCost + 40) ≤ (q * (evalCost + 40)) * (d * R) := by
      calc
        _ ≤ d * (R * q) * (evalCost + 40) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS))
        _ = _ := by ring
    change prepareTime + (_ + 110 * (d * q * R) + 24 * R + 8 + 1) ≤
      prepareTime + (q * (evalCost + 40) + 110 * q + 24 + 9) * (d * R)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have hSummation : 110 * (d * q * R) = (110 * q) * (d * R) := by ring
    rw [hSummation]
    have hRest : 8 + 1 ≤ 9 * (d * R) := by simpa using Nat.mul_le_mul_left 9 hDR
    have hCost := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hEmit (le_refl ((110 * q) * (d * R))))
      (Nat.mul_le_mul_left 24 hRD)) hRest
    exact Nat.add_le_add_left (by simpa only [Nat.add_assoc, show 8 + 1 = 9 from rfl] using hCost) _
  · have hCopy : ExecWithin W (.op (.copy valid valid) : Code Basis.standard r) z z 1 := by
      have hz' : z.set valid (z.regs valid) = z := Data.ext (Function.update_eq_self _ _) rfl
      simpa only [hz'] using (Exec.copy (w := W) (B := Basis.standard) (d := valid) (s := valid) (x := z)).within
    refine ⟨z, (hz.seq (hCopy.branch_neg (h ∘ hDecide.mp))).mono ?_,
      hCall.state.regs, ?_, hCall.state.inputFrame⟩
    · change prepareTime + 3 ≤ prepareTime + _ * (d * R)
      exact Nat.add_le_add_left ((by omega : 3 ≤ q * (evalCost + 40) + 110 * q + 24 + 9).trans
        (Nat.le_mul_of_pos_right _ hDR)) _
    · rw [overwrite_prep_leaf_padding table slot (hUnused h)]
      exact hCall.state.packed

/-- The padded numeric region length is the exact typed leaf region length. -/
theorem prep_leaf_region_length_eq {n J jStar level j : ℕ}
    (u : TaskAt n J jStar level j) :
    prepLeafRegionLength J jStar level =
      2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card u.Alphabet)) := by
  rw [prepLeafRegionLength, u.alphabet_card, alphabet_bits_eq]
  have hd := congrArg (fun s => truncationBlocks s jStar) u.stage_eq
  rw [hd, Nat.mul_comm (truncationBlocks (J - level * jStar) jStar)]

private theorem prep_serverAt_cast {n s : ℕ} {P : PreprocessedPIRScheme n s} {b : Fin s}
    {server : DepirStoredServer (Bits n)} (hServer : serverAt P b = server) (db : Bits n)
    (i : Fin server.storedLength) :
    P.prep b db (Fin.cast (congrArg DepirStoredServer.storedLength hServer).symm i) = server.prep db i := by
  subst server
  rfl

/-- Index the selected packed output region through its typed leaf layout. -/
theorem prep_leaf_table_region_eq {n t jStar j : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (h : jStar < j)
    (hServer : serverAt (scheme cfg n t hn ht hJ) b = u.leaf cfg h) (db : Bits n)
    (slot : Fin (2 ^ componentBits (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (i : Fin (prepLeafRegionLength (firstTreeStage n) jStar (serverLeafLevel t b))) :
    prepLeafRegion (prepLeafTable cfg hn ht hJ b db) slot i =
      (u.leaf cfg h).prep db (finProdFinEquiv
        (Fin.cast (component_count_eq_two_pow ..).symm slot, Fin.cast (prep_leaf_region_length_eq u) i)) := by
  let P := scheme cfg n t hn ht hJ
  let slot' := Fin.cast (component_count_eq_two_pow ..).symm slot
  let i' := Fin.cast (prep_leaf_region_length_eq u) i
  let k : Fin (u.leaf cfg h).storedLength := finProdFinEquiv (slot', i')
  change P.prep b db (Fin.cast (prep_leaf_length cfg hn ht hJ b).symm
    (finProdFinEquiv (slot, i))) = (u.leaf cfg h).prep db k
  rw [← prep_serverAt_cast hServer db k]
  congr 1
  apply Fin.ext
  change i.val + prepLeafRegionLength (firstTreeStage n) jStar (serverLeafLevel t b) * slot.val =
    i.val + 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card u.Alphabet)) * slot.val
  exact congrArg (fun len => i.val + len * slot.val) (prep_leaf_region_length_eq u)

/-- A padded component outside the leaf's coordinate image is an all-zero region. -/
theorem prep_leaf_table_region_padding {n t jStar j : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (h : jStar < j)
    (hServer : serverAt (scheme cfg n t hn ht hJ) b = u.leaf cfg h) (db : Bits n)
    (slot : Fin (2 ^ componentBits (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (hUsed : Fin.cast (component_count_eq_two_pow ..).symm slot ∉ Set.range (u.leafLayout cfg h).componentCoord) :
    prepLeafRegion (prepLeafTable cfg hn ht hJ b db) slot = fun _ => 0 := by
  funext i
  rw [prep_leaf_table_region_eq cfg hn ht hJ b u h hServer]
  exact leafPrep_region_eq_zero u.task u.arity_le u.diamond (cfg.stage j h) (u.summaries cfg h)
    (u.leafLayout cfg h) db _ hUsed _

open Classical in
/-- A used component region is the tabulation of the typed fiber array and
the per-terminal factors, with increasing block numbers in both inputs. -/
theorem prep_leaf_table_region_used {n t jStar j : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (h : jStar < j)
    (hServer : serverAt (scheme cfg n t hn ht hJ) b = u.leaf cfg h) (db : Bits n)
    (slot : Fin (2 ^ componentBits (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (hSlot : Fin.cast (component_count_eq_two_pow ..).symm slot = (u.leafLayout cfg h).componentCoord (κ, p))
    (i : Fin (prepLeafRegionLength (firstTreeStage n) jStar (serverLeafLevel t b))) :
    let hR := (prep_leaf_region_length_eq u).trans (congrArg (2 ^ ·) (Nat.mul_comm _ _))
    prepLeafRegion (prepLeafTable cfg hn ht hJ b db) slot i =
      tabulateResult (regionTables (u.summaries cfg h) p (padArray u.arity_le u.diamond (u.task.arrays db κ))
        (childLetterCoord u.letterCoord) leafSummaryCode) (Fin.cast hR i) := by
  dsimp only
  rw [prep_leaf_table_region_eq cfg hn ht hJ b u h hServer, hSlot]
  exact (tabulate_result_eq_leaf_region u.task u.arity_le u.diamond (u.summaries cfg h)
    (u.leafLayout cfg h) db κ p (childLetterCoord u.letterCoord)
    (Fin.cast (prep_leaf_region_length_eq u) i)).symm

/-- Reserve consecutive buffers for one region. The caller's retained path
data and oracle work area both lie in its initial workspace. -/
def prepRegionBuffers (outputEnd workWords d q μ : ℕ) : PrepRegionBuffers :=
  let R := 2 ^ (μ * d)
  let a := outputEnd + workWords
  let phi := a + R
  let tmp := phi + q * R
  ⟨a, phi, tmp, tmp + R, outputEnd, workWords⟩

/-- A single end-address bound suffices for the packed factors and both
tabulation work arrays. The layout depends on the logical region length. -/
theorem prep_region_buffer_bounds {W d q μ outputEnd workWords : ℕ} (A : Bits (q ^ d))
    (hW : 2 ≤ W) (hq : 1 ≤ q) (hQ : q ≤ 2 ^ μ) (hd : 1 ≤ d) (hμ : 1 ≤ μ)
    (hFit : Fits W (outputEnd + workWords + (q + 4) * 2 ^ (μ * d))) :
    PrepRegionBufferBounds W d q μ outputEnd (prepRegionBuffers outputEnd workWords d q μ) A := by
  let R := 2 ^ (μ * d)
  let S := 2 ^ μ
  let F := tableWords W (S * q)
  let a := outputEnd + workWords
  let phi := a + R
  let tmp := phi + q * R
  let scratch := tmp + R
  have hR : 0 < R := Nat.two_pow_pos _
  have hSR : S * d ≤ R := by
    have hS : 2 ≤ S := by
      simpa only [pow_one] using Nat.pow_le_pow_right two_pos hμ
    have hd' : d ≤ 2 ^ (d - 1) := by
      have hp := Nat.lt_two_pow_self (n := d - 1)
      omega
    have hD := hd'.trans (Nat.pow_le_pow_left hS (d - 1))
    calc
      S * d ≤ S * S ^ (d - 1) := Nat.mul_le_mul_left _ hD
      _ = R := by
        rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
        exact (pow_mul 2 μ d).symm
  have hFR : d * F ≤ q * R := by
    have hF : F ≤ S * q := by
      have hpos : 0 < S * q := Nat.mul_pos (Nat.two_pow_pos _) hq
      have hdiv := Nat.div_le_self (S * q - 1) W
      unfold F tableWords
      omega
    calc
      _ ≤ d * (S * q) := Nat.mul_le_mul_left _ hF
      _ = q * (S * d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hSR
  have hAR : q ^ d ≤ R := by
    change q ^ d ≤ 2 ^ (μ * d)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hQ _
  have hA : (pack W A).length ≤ R := (length_pack_le_self (by omega) A).trans hAR
  have hT : tableWords W R ≤ R := by
    have hdiv := Nat.div_le_self (R - 1) W
    unfold tableWords
    omega
  have hEnd : a + (q + 4) * R = scratch + 2 * R := by
    dsimp [scratch, tmp, phi]
    ring
  change Fits W (a + (q + 4) * R) at hFit
  rw [hEnd] at hFit
  have hLe (k : ℕ) (hk : k ≤ scratch + 2 * R) : Fits W k := hFit.of_le hk
  have hdR : d ≤ R := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos μ)).trans hSR
  have hSR' : S ≤ R := (Nat.le_mul_of_pos_right _ hd).trans hSR
  have hFactor : S * q ≤ q * R := by rw [Nat.mul_comm S]; exact Nat.mul_le_mul_left _ hSR'
  change PrepRegionBufferBounds W d q μ outputEnd ⟨a, phi, tmp, scratch, outputEnd, workWords⟩ A
  have ha : Fits W (a + q ^ d) := hLe _ (by dsimp only [scratch, tmp, phi]; omega)
  have hphi : Fits W (phi + d * F) := hLe _ (by dsimp only [scratch, tmp, phi]; omega)
  have htmp : Fits W (tmp + R) := hLe _ (by dsimp only [scratch]; omega)
  have hSepArray : a + (pack W A).length ≤ scratch := by dsimp only [scratch, tmp, phi]; omega
  have hSepFactor : phi + d * F ≤ scratch := by dsimp only [scratch, tmp]; omega
  have hSepTmp : tmp + tableWords W R ≤ scratch := Nat.add_le_add_left hT _
  have hSepEmit : a + (pack W A).length ≤ phi := Nat.add_le_add_left hA _
  have hphiAfter : outputEnd ≤ phi := by dsimp only [phi, a]; omega
  have htmpAfter : outputEnd ≤ tmp := (hphiAfter.trans (Nat.le_add_right ..))
  have hscratchAfter : outputEnd ≤ scratch := (htmpAfter.trans (Nat.le_add_right ..))
  refine ⟨hW, hq, hQ, hd, hLe d (by dsimp only [scratch, tmp, phi]; omega),
    hLe (S * q) (by dsimp only [scratch, tmp, phi]; omega), ha, hphi, htmp, hFit,
    Or.inr hSepArray, Or.inr hSepFactor, Or.inr hSepTmp, Or.inl le_rfl, Or.inr hSepEmit,
    hphiAfter, le_rfl, htmpAfter, hscratchAfter⟩

/-- The fixed alphabet of packed terminal words at one leaf. -/
def prepTerminalAlphabet (jStar level : ℕ) : ℕ :=
  2 ^ (alphabetBits jStar level * lagrangeWidth jStar)

/-- Uniform source preparation for the exact tree preprocessing routine.
The programs are fixed for each leaf. They prepare the initial array and the
factor evaluator's source data before the checked region tabulation runs. -/
def PrepRegionSourcesFor {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) : Prop :=
  ∃ (scratch oracleRegs k n₀ K evalCost : ℕ) (banks : PrepRegionBanks (32 + scratch) oracleRegs),
    banks.leaf = Fin.castAdd scratch ∧
    ∃ (valid : Fin (32 + scratch))
      (prepare : Fin (t + 1) → Code Basis.standard (32 + scratch))
      (oracle : Fin (t + 1) → Code Basis.standard oracleRegs)
      (slots : RegionFactorOracleRegs oracleRegs),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (db : Bits n) (W : ℕ), logWidth k n ≤ W → 0 < W →
      let ℓ := serverLeafLevel t b
      let J := firstTreeStage n
      let C := 2 ^ componentBits J jStar (ℓ + 1)
      let d := truncationBlocks (J - ℓ * jStar) jStar
      let q := prepTerminalAlphabet jStar ℓ
      let μ := summaryLength jStar (2 ^ alphabetBits jStar ℓ)
      let R := 2 ^ (μ * d)
      let header := 3 + packedWordCount W n
      let table := prepLeafTable cfg hn ht hJ b db
      let origin : Data (32 + scratch) := .init (n :: b.val :: pack W db)
      ∀ (slot : Fin C) (x : Data (32 + scratch)),
        PrepLeafRegionCall banks.leaf W n J header C R table origin slot x →
        Fits W (C * R) ∧ Fits W (header + 1 + (pack W (prepLeafPrefix table slot.val)).length) ∧
        ∃ z, ExecWithin W (prepare b) x z (K * (d * R)) ∧
          PrepRegionSourceReady banks valid (oracle b) slots W n J header C d q μ evalCost table origin slot z

set_option maxHeartbeats 500000 in
/-- Source preparation and scalar evaluation suffice for every leaf-region callback. -/
theorem prep_regions_for_of_sources {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t)
    (hSources : PrepRegionSourcesFor cfg ht) : PrepRegionsFor cfg ht := by
  obtain ⟨scratch, oracleRegs, k, n₀, K, evalCost, banks, hLeaf, valid, prepare, oracle, slots, hSource⟩ := hSources
  let qMax := ∑ b : Fin (t + 1), prepTerminalAlphabet jStar (serverLeafLevel t b)
  let scale := K + (qMax * (evalCost + 40) + 110 * qMax + 24 + 9)
  refine ⟨scratch, k, n₀, scale, fun b => prepRegionTabulateCode banks valid (prepare b) (oracle b) slots, ?_⟩
  intro n hn₀ hn hJ b db W hWidth hW
  dsimp only
  intro slot x hCall
  let ℓ := serverLeafLevel t b
  let J := firstTreeStage n
  let d := truncationBlocks (J - ℓ * jStar) jStar
  let q := prepTerminalAlphabet jStar ℓ
  let μ := summaryLength jStar (2 ^ alphabetBits jStar ℓ)
  let R := 2 ^ (μ * d)
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hq : q ≤ qMax := single_le_sum (f := fun b => prepTerminalAlphabet jStar (serverLeafLevel t b))
    (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hCall' : PrepLeafRegionCall banks.leaf W n J (3 + packedWordCount W n)
      (2 ^ componentBits J jStar (ℓ + 1)) R (prepLeafTable cfg hn ht hJ b db)
      (.init (n :: b.val :: pack W db)) slot x := by
    simpa only [hLeaf, prepLeafRegionLength, ℓ, J, R, μ, d] using hCall
  obtain ⟨hIndex, hOutput, hPrepare⟩ := hSource n hn₀ hn hJ b db W hWidth hW slot x hCall'
  obtain ⟨y, hy, hResult⟩ := prep_region_tabulate_code_execWithin hd hIndex hOutput hPrepare
  refine ⟨y, hy.mono ?_, ?_⟩
  · change prepRegionTabulateTime d q μ evalCost (K * (d * R)) ≤ scale * (d * R)
    let left := q * (evalCost + 40) + 110 * q + 24 + 9
    let right := qMax * (evalCost + 40) + 110 * qMax + 24 + 9
    have hScale : left ≤ right := by dsimp only [left, right]; gcongr
    change K * (d * R) + left * (d * R) ≤ (K + right) * (d * R)
    rw [Nat.add_mul K right]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hScale) _
  · simpa only [hLeaf, prepLeafRegionLength, ℓ, J, R, μ, d] using hResult

/-- Use consecutive registers for the leaf loop, emitter and oracle, tabulator,
and packed copy. Additional registers are available to the source preparation. -/
def consecutivePrepRegionBanks (oracleRegs extra : ℕ) :
    PrepRegionBanks (32 + (oracleRegs + 61 + extra)) oracleRegs where
  leaf := Fin.castAdd _
  emit i := ⟨32 + i.val, by have := i.isLt; omega⟩
  tabulate i := ⟨32 + (oracleRegs + 16) + i.val, by have := i.isLt; omega⟩
  copy i := ⟨64 + (oracleRegs + 16) + i.val, by have := i.isLt; omega⟩
  emitInjective := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  tabulateInjective := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  copyInjective := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  emitLeaf := by intro i j h; have := congrArg Fin.val h; dsimp at this; have := j.isLt; omega
  emitTabulate := by intro i j h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
  emitCopy := by intro i j h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
  tabulateLeaf := by intro i j h; have := congrArg Fin.val h; dsimp at this; have := j.isLt; omega
  copyLeaf := by intro i j h; have := congrArg Fin.val h; dsimp at this; have := j.isLt; omega
  tabulateCopy := by intro i j h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega

/-- Registers reserved for the array initializer and the path geometry preparation. -/
def prepRegionExtraBank (oracleRegs extra : ℕ) (i : Fin extra) :
    Fin (32 + (oracleRegs + 61 + extra)) :=
  ⟨32 + (oracleRegs + 61) + i.val, by have := i.isLt; omega⟩

/-- Registers used by the numeric workspace setup. -/
def prepRegionSetupBank {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs) : Fin 12 → Fin r :=
  ![banks.leaf 0, banks.leaf 28, banks.leaf 24, banks.copy 3,
    banks.tabulate TabulateReg.degree, banks.tabulate TabulateReg.alphabet,
    banks.tabulate TabulateReg.summaryWidth, banks.tabulate TabulateReg.arrayBase,
    banks.tabulate TabulateReg.factorBase, banks.tabulate TabulateReg.outputBase,
    banks.tabulate TabulateReg.scratchBase, banks.copy 0]

private def prepRegionRegisterSources {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs) :
    Fin 6 → Fin r :=
  ![banks.tabulate TabulateReg.degree, banks.tabulate TabulateReg.alphabet,
    banks.tabulate TabulateReg.summaryWidth, banks.tabulate TabulateReg.factorBase,
    banks.leaf 25, banks.leaf 29]

private def prepRegionRegisterDestinations {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs) :
    Fin 6 → Fin r :=
  ![banks.emit FactorEmitReg.degree, banks.emit FactorEmitReg.alphabet,
    banks.emit FactorEmitReg.summaryWidth, banks.emit FactorEmitReg.base, banks.copy 1, banks.copy 2]

private def prepRegionSetupCore (jStar level : ℕ) : Code Basis.standard 12 :=
  .seq (.op (.const 4 ((level + 1) * jStar))) <|
  .seq (.op (.bin .sub 4 0 4)) <|
  .seq (.op (.const 11 1)) <|
  .seq (.op (.bin .shiftLeft 4 11 4)) <|
  .seq (.op (.const 5 (prepTerminalAlphabet jStar level))) <|
  .seq (.op (.const 6 (summaryLength jStar (2 ^ alphabetBits jStar level)))) <|
  .seq (.op (.bin .add 7 2 3)) <|
  .seq (.op (.bin .add 8 7 1)) <|
  .seq (.op (.bin .mul 9 5 1)) <|
  .seq (.op (.bin .add 9 8 9)) (.op (.bin .add 10 9 1))

/-- Initialize all tabulation registers for the selected leaf region. The caller
puts the path and evaluator workspace reservation in copy slot 3. -/
def prepRegionSetupCode {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (jStar level : ℕ) : Code Basis.standard r :=
  .seq ((prepRegionSetupCore jStar level).rename (prepRegionSetupBank banks))
    (copyBank (prepRegionRegisterSources banks) (prepRegionRegisterDestinations banks) (banks.leaf 30))

/-- The register state supplied to the factor emitter, tabulator, and region copy. -/
structure PrepRegionSetupResult {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (d q μ dstBase dstOffset : ℕ) (buf : PrepRegionBuffers) (x y : Data r) : Prop where
  tabulateDegree : y.regs (banks.tabulate TabulateReg.degree) = d
  tabulateAlphabet : y.regs (banks.tabulate TabulateReg.alphabet) = q
  tabulateSummary : y.regs (banks.tabulate TabulateReg.summaryWidth) = μ
  tabulateArray : y.regs (banks.tabulate TabulateReg.arrayBase) = buf.arrayBase
  tabulateFactor : y.regs (banks.tabulate TabulateReg.factorBase) = buf.factorBase
  tabulateOutput : y.regs (banks.tabulate TabulateReg.outputBase) = buf.temporary
  tabulateScratch : y.regs (banks.tabulate TabulateReg.scratchBase) = buf.tabulateScratch
  emitDegree : (y.comap banks.emit).regs FactorEmitReg.degree = d
  emitAlphabet : (y.comap banks.emit).regs FactorEmitReg.alphabet = q
  emitSummary : (y.comap banks.emit).regs FactorEmitReg.summaryWidth = μ
  emitBase : (y.comap banks.emit).regs FactorEmitReg.base = buf.factorBase
  copyBase : y.regs (banks.copy 1) = dstBase
  copyOffset : y.regs (banks.copy 2) = dstOffset
  leafRegisters : ∀ i, y.regs (banks.leaf i) = x.regs (banks.leaf i)
  memory : y.mem = x.mem

private theorem prep_region_setup_core_exec {W J jStar level H workWords : ℕ} {x : Data 12}
    (hStage : (level + 1) * jStar ≤ J) (hJ : x.regs 0 = J) (hJFit : Fits W J)
    (hH : x.regs 2 = H) (hwork : x.regs 3 = workWords)
    (hR : x.regs 1 = prepLeafRegionLength J jStar level)
    (hFit : Fits W (H + workWords + (prepTerminalAlphabet jStar level + 4) * prepLeafRegionLength J jStar level)) :
    let d := truncationBlocks (J - level * jStar) jStar
    let q := prepTerminalAlphabet jStar level
    let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
    let buf := prepRegionBuffers H workWords d q μ
    ∃ y, ExecWithin W (prepRegionSetupCore jStar level) x y 11 ∧
      (∀ i : Fin 7, y.regs ((i.natAdd 4).castAdd 1) =
        (![d, q, μ, buf.arrayBase, buf.factorBase, buf.temporary, buf.tabulateScratch] : Fin 7 → ℕ) i) ∧
      (∀ i : Fin 4, y.regs (i.castAdd 8) = x.regs (i.castAdd 8)) ∧ y.mem = x.mem := by
  dsimp only
  let d := truncationBlocks (J - level * jStar) jStar
  let q := prepTerminalAlphabet jStar level
  let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
  let R := prepLeafRegionLength J jStar level
  let a := H + workWords
  let phi := a + R
  let tmp := phi + q * R
  have hPow : 1 <<< (J - (level + 1) * jStar) = d := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.add_mul, Nat.one_mul, ← Nat.sub_sub]
    rfl
  have hRd : R = 2 ^ (μ * d) := rfl
  have hRpos : 0 < R := Nat.two_pow_pos _
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hμ : 0 < μ := by
    unfold μ summaryLength stageFieldDegree
    positivity
  have hμR : μ ≤ R := by
    rw [hRd]
    exact (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hdR : d ≤ R := by
    rw [hRd]
    exact (Nat.le_mul_of_pos_left _ hμ).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hEnd : H + workWords + (q + 4) * R = tmp + R + 2 * R := by
    dsimp [tmp, phi, a]
    ring
  have hFitEnd : Fits W (tmp + R + 2 * R) := hEnd ▸ hFit
  have h1 : Fits W 1 := hFitEnd.of_le (by dsimp only [tmp, phi, a]; omega)
  have hcutFit := hJFit.of_le hStage
  have hsubFit := hJFit.of_le (Nat.sub_le J ((level + 1) * jStar))
  have hdFit : Fits W d := hFitEnd.of_le (by dsimp only [tmp, phi, a]; omega)
  have hqFit : Fits W q := hFitEnd.of_le (by
    have hqR := Nat.le_mul_of_pos_right q hRpos
    dsimp only [tmp, phi, a]
    omega)
  have hμFit : Fits W μ := hFitEnd.of_le (by dsimp only [tmp, phi, a]; omega)
  have haFit : Fits W a := hFitEnd.of_le (by dsimp only [tmp, phi, a]; omega)
  have hphiFit : Fits W phi := hFitEnd.of_le (by dsimp only [tmp, phi]; omega)
  have hmulFit : Fits W (q * R) := hFitEnd.of_le (by dsimp only [tmp]; omega)
  have htmpFit : Fits W tmp := hFitEnd.of_le (by omega)
  have hscratchFit : Fits W (tmp + R) := hFitEnd.of_le (by omega)
  have hR' : x.regs 1 = R := hR
  obtain ⟨y, hy, hyTabs, hyFrame, hyMem⟩ :
      ∃ y, Exec W (prepRegionSetupCore jStar level) x y 11 ∧
        (∀ i : Fin 7, y.regs ((i.natAdd 4).castAdd 1) =
          (![d, q, μ, a, phi, tmp, tmp + R] : Fin 7 → ℕ) i) ∧
        (∀ i : Fin 4, y.regs (i.castAdd 8) = x.regs (i.castAdd 8)) ∧ y.mem = x.mem := by
    unfold prepRegionSetupCore
    wram_exec (disch := assumption) [hJ, hH, hwork, hR', hPow]
    refine ⟨?_, ?_, rfl⟩
    · intro i
      fin_cases i <;> wram_simp [hJ, hH, hwork, hR', hPow, a, phi, tmp] <;> rfl
    · intro i
      fin_cases i <;> simp [Data.set]
  exact ⟨y, hy.within, hyTabs, hyFrame, hyMem⟩

private theorem prep_region_register_dest_injective {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs) :
    Function.Injective (prepRegionRegisterDestinations banks) := by
  have hEC := banks.emitCopy
  have hCE (i j) : banks.copy j ≠ banks.emit i := (hEC i j).symm
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [prepRegionRegisterDestinations, banks.emitInjective.eq_iff, banks.copyInjective.eq_iff,
      hEC, hCE] at hij ⊢

private theorem prep_region_register_source_dest_disjoint {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs) :
    ∀ i j, prepRegionRegisterSources banks i ≠ prepRegionRegisterDestinations banks j := by
  have hTE (i j) : banks.tabulate j ≠ banks.emit i := (banks.emitTabulate i j).symm
  have hLE (i j) : banks.leaf j ≠ banks.emit i := (banks.emitLeaf i j).symm
  have hLC (i j) : banks.leaf j ≠ banks.copy i := (banks.copyLeaf i j).symm
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [prepRegionRegisterSources, prepRegionRegisterDestinations, hTE, hLE, hLC, banks.tabulateCopy]

set_option maxHeartbeats 550000 in
/-- Compute and distribute the fitted table addresses while preserving the
input and every register of the outer leaf loop. -/
theorem prep_region_setup_code_execWithin {r oracleRegs W J jStar level H workWords : ℕ}
    (banks : PrepRegionBanks r oracleRegs) {x : Data r}
    (hCore : Function.Injective (prepRegionSetupBank banks))
    (hJ : x.regs (banks.leaf 0) = J) (hStage : (level + 1) * jStar ≤ J) (hJFit : Fits W J)
    (hH : x.regs (banks.leaf 24) = H) (hwork : x.regs (banks.copy 3) = workWords)
    (hR : x.regs (banks.leaf 28) = prepLeafRegionLength J jStar level)
    (hFit : Fits W (H + workWords + (prepTerminalAlphabet jStar level + 4) * prepLeafRegionLength J jStar level)) :
    let d := truncationBlocks (J - level * jStar) jStar
    let q := prepTerminalAlphabet jStar level
    let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
    let buf := prepRegionBuffers H workWords d q μ
    ∃ y, ExecWithin W (prepRegionSetupCode banks jStar level) x y 18 ∧
      PrepRegionSetupResult banks d q μ (x.regs (banks.leaf 25)) (x.regs (banks.leaf 29)) buf x y := by
  dsimp only
  obtain ⟨a, ha, ⟨hTabAux, hStable, haMem⟩, hFrame⟩ :=
    ExecWithin.rename_post (x := x) hCore
      (prep_region_setup_core_exec (x := x.comap (prepRegionSetupBank banks))
        hStage hJ hJFit hH hwork hR hFit)
  have haLeaf (i : Fin 32) : a.regs (banks.leaf i) = x.regs (banks.leaf i) := by
    by_cases h : ∃ j, prepRegionSetupBank banks j = banks.leaf i
    · obtain ⟨j, hj⟩ := h
      have hjLt : j.val < 4 := by
        fin_cases j <;> simp [prepRegionSetupBank, banks.tabulateLeaf, banks.copyLeaf] at hj ⊢
      rw [← hj]
      exact hStable ⟨j.val, hjLt⟩
    · exact hFrame _ (fun j hj => h ⟨j, hj⟩)
  obtain ⟨y, hy, hyMem, hyCopy, hyFrame⟩ := copyBank_exec (B := Basis.standard)
    (prepRegionRegisterSources banks) (prepRegionRegisterDestinations banks) (banks.leaf 30)
    (prep_region_register_dest_injective banks) (prep_region_register_source_dest_disjoint banks) W a
  have hTC (i j) : banks.copy j ≠ banks.tabulate i := (banks.tabulateCopy i j).symm
  have hyTab (i : Fin 32) : y.regs (banks.tabulate i) = a.regs (banks.tabulate i) := by
    apply hyFrame
    intro j
    fin_cases j <;> simp [prepRegionRegisterDestinations, banks.emitTabulate, hTC]
  have hyLeaf (i : Fin 32) : y.regs (banks.leaf i) = x.regs (banks.leaf i) := by
    apply Eq.trans _ (haLeaf i)
    apply hyFrame
    intro j
    fin_cases j <;> simp [prepRegionRegisterDestinations, banks.emitLeaf, banks.copyLeaf]
  refine ⟨y, ha.seq hy, ?_⟩
  have hd := hTabAux 0
  have hq := hTabAux 1
  have hμ := hTabAux 2
  have haar := hTabAux 3
  have hphi := hTabAux 4
  have htmp := hTabAux 5
  have hscratch := hTabAux 6
  exact ⟨(hyTab _).trans hd, (hyTab _).trans hq, (hyTab _).trans hμ,
    (hyTab _).trans haar, (hyTab _).trans hphi, (hyTab _).trans htmp, (hyTab _).trans hscratch,
    (hyCopy 0).trans hd, (hyCopy 1).trans hq, (hyCopy 2).trans hμ, (hyCopy 3).trans hphi,
    (hyCopy 4).trans (haLeaf 25), (hyCopy 5).trans (haLeaf 29), hyLeaf, hyMem.trans haMem⟩

set_option maxHeartbeats 800000 in
theorem consecutive_prep_region_setup_bank_injective (oracleRegs extra : ℕ) :
    Function.Injective (prepRegionSetupBank (consecutivePrepRegionBanks oracleRegs extra)) := by
  intro i j h
  have he := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> simp [prepRegionSetupBank, consecutivePrepRegionBanks] at he ⊢ <;> omega

/-- The read-only factor evaluator uses the shared summary and terminal word
slots of the underlying terminal kernel. -/
def prepTerminalFactorSlots : RegionFactorOracleRegs 18 := ⟨14, 1, 2, 5⟩

private def prepTerminalFactorBank : Fin 14 → Fin 18 := Fin.castAdd 4

private def prepTerminalFactorFetch : Code Basis.standard 18 :=
  .seq (.op (.bin .add 17 15 14)) <|
  .seq (.op (.load 0 17)) <|
  .seq (.op (.bin .add 17 16 14)) <|
  .seq (.op (.load 3 17)) (.op (.const 4 1))

/-- Read a terminal's mask and scalar and evaluate its base coefficient.
On a word inconsistent with the fixed shared letters, the input array is
zero, so the tabulation identity permits the same unconditional evaluator. -/
noncomputable def prepTerminalFactorOracle {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 18 :=
  .seq prepTerminalFactorFetch ((terminalFactorCode layout wordCode).rename prepTerminalFactorBank)

/-- The scalar and answer-mask rows retained by the caller for the chosen path. -/
structure PrepTerminalFactorRows (jStar d masksBase scalarsBase : ℕ)
    (masks : Fin d → Finset (Fin (lagrangeWidth jStar))) (ζ : Fin d → StageField jStar)
    (x : Data 18) : Prop where
  masksReg : x.regs 15 = masksBase
  scalarsReg : x.regs 16 = scalarsBase
  masksMem : ∀ ν, x.mem (masksBase + ν.val) = terminalAnswerMask (masks ν)
  scalarsMem : ∀ ν, x.mem (scalarsBase + ν.val) = stageWord jStar (ζ ν)

/-- The low-first terminal factor tables, including the unused inconsistent entries. -/
noncomputable def prepTerminalFactors {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits d : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (masks : Fin d → Finset (Fin (lagrangeWidth jStar))) (ζ : Fin d → StageField jStar) :
    Fin d → Bits (2 ^ summaryLength jStar (Fintype.card Alphabet) * 2 ^ wordBits) :=
  fun ν a =>
    let (h, word) := finProdFinEquiv.symm a
    stageProjection jStar (ζ ν * (lagrangeTower jStar).evalAnswerCoefficient (masks ν)
      (layout.entries (leafSummaryCode.symm h) (wordCode.symm word)))

private theorem prep_terminal_factor_fetch_exec {W jStar d masksBase scalarsBase : ℕ}
    {masks : Fin d → Finset (Fin (lagrangeWidth jStar))} {ζ : Fin d → StageField jStar}
    {x : Data 18} (hW : 0 < W) (hm : Fits W (masksBase + d)) (hs : Fits W (scalarsBase + d))
    (rows : PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ x)
    (ν : Fin d) (hν : x.regs 14 = ν.val) :
    ∃ y, Exec W prepTerminalFactorFetch x y 5 ∧
      y.regs 0 = terminalAnswerMask (masks ν) ∧ y.regs 3 = stageWord jStar (ζ ν) ∧ y.regs 4 = 1 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 15 = x.regs 15 ∧ y.regs 16 = x.regs 16 ∧
      y.mem = x.mem := by
  have hone := fits_one hW.ne'
  have hm' := hm.of_le (Nat.add_le_add_left ν.isLt.le masksBase)
  have hs' := hs.of_le (Nat.add_le_add_left ν.isLt.le scalarsBase)
  unfold prepTerminalFactorFetch
  wram_exec (disch := assumption) [hν, rows.masksReg, rows.scalarsReg, rows.masksMem ν, rows.scalarsMem ν]
  simp [Data.set]

/-- The packed factor emitter may call the fixed terminal kernel with no
oracle scratch writes. Its memoized scalar and mask rows remain available
through all evaluations and all stores to the separate factor output. -/
theorem prep_terminal_factor_spec {Alphabet : Type} [Fintype Alphabet]
    {W jStar wordBits d masksBase scalarsBase phi : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (masks : Fin d → Finset (Fin (lagrangeWidth jStar))) (ζ : Fin d → StageField jStar)
    (hWidth : stageFieldDegree jStar < W)
    (hKey : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits))
    (hm : Fits W (masksBase + d)) (hs : Fits W (scalarsBase + d))
    (hMasksBefore : masksBase + d ≤ phi) (hScalarsBefore : scalarsBase + d ≤ phi)
    (hBits : Fits W (2 ^ summaryLength jStar (Fintype.card Alphabet) * 2 ^ wordBits))
    (hOut : Fits W (phi + d * tableWords W (2 ^ summaryLength jStar (Fintype.card Alphabet) * 2 ^ wordBits))) :
    RegionFactorSpec W d (2 ^ wordBits) (summaryLength jStar (Fintype.card Alphabet)) phi 0 0
      (terminalFactorTime jStar (Fintype.card Alphabet) wordBits + 5)
      (prepTerminalFactors layout wordCode masks ζ) (prepTerminalFactorOracle layout wordCode)
      prepTerminalFactorSlots (PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ) := by
  have hW : 0 < W := Nat.zero_lt_of_lt hWidth
  refine ⟨hW, Nat.two_pow_pos _, hm.of_le (Nat.le_add_left _ _), hBits, hOut,
    Or.inl (Nat.zero_le _), ?_, ?_⟩
  · intro z ν h σ rows
    let x := setFactorArgs prepTerminalFactorSlots z ν.val h.val σ.val
    have hxMem : x.mem = z.mem := rfl
    have hx15 : x.regs 15 = z.regs 15 := by simp [x, setFactorArgs, prepTerminalFactorSlots, Data.set]
    have hx16 : x.regs 16 = z.regs 16 := by simp [x, setFactorArgs, prepTerminalFactorSlots, Data.set]
    have hxν : x.regs 14 = ν.val := by simp [x, setFactorArgs, prepTerminalFactorSlots, Data.set]
    have hxh : x.regs 1 = h.val := by simp [x, setFactorArgs, prepTerminalFactorSlots, Data.set]
    have hxσ : x.regs 2 = σ.val := by simp [x, setFactorArgs, prepTerminalFactorSlots, Data.set]
    have hxRows : PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ x :=
      ⟨hx15.trans rows.masksReg, hx16.trans rows.scalarsReg, rows.masksMem, rows.scalarsMem⟩
    obtain ⟨a, ha, ha0, ha3, ha4, ha1, ha2, ha15, ha16, haMem⟩ :=
      prep_terminal_factor_fetch_exec hW hm hs hxRows ν hxν
    have hcallh : (a.comap prepTerminalFactorBank).regs 1 = (leafSummaryCode (leafSummaryCode.symm h)).val := by
      rw [Equiv.apply_symm_apply]
      exact ha1.trans hxh
    have hcallσ : (a.comap prepTerminalFactorBank).regs 2 = (wordCode (wordCode.symm σ)).val := by
      rw [Equiv.apply_symm_apply]
      exact ha2.trans hxσ
    obtain ⟨y, hy, ⟨hyVal, hyMem⟩, hyFrame⟩ := ExecWithin.rename_post (Fin.castAdd_injective 14 4)
      (terminal_factor_code_exec (x := a.comap prepTerminalFactorBank) layout wordCode (masks ν)
        (leafSummaryCode.symm h) (wordCode.symm σ) (ζ ν) true hWidth hKey ha0 hcallh hcallσ ha3 ha4)
    have hMemory : y.mem = z.mem := hyMem.trans (haMem.trans hxMem)
    have hExec : ExecWithin W (prepTerminalFactorOracle layout wordCode) x y
        (terminalFactorTime jStar (Fintype.card Alphabet) wordBits + 5) :=
      (ha.within.seq hy).mono (by omega)
    obtain ⟨steps, hSteps, he⟩ := hExec
    refine ⟨y, steps, he, hSteps, ?_, ?_, fun p _ => congrFun hMemory p⟩
    · change y.regs 5 = _ at hyVal
      simpa only [prepTerminalFactorSlots, prepTerminalFactors, Equiv.symm_apply_apply,
        Bool.true_eq, ↓reduceIte] using hyVal
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact (hyFrame 15 (by decide)).trans (ha15.trans (hx15.trans rows.masksReg))
      · exact (hyFrame 16 (by decide)).trans (ha16.trans (hx16.trans rows.scalarsReg))
      · intro i
        rw [hMemory, rows.masksMem]
      · intro i
        rw [hMemory, rows.scalarsMem]
  · intro z a v rows hphi _ _
    refine ⟨rows.masksReg, rows.scalarsReg, ?_, ?_⟩
    · intro ν
      have := ν.isLt
      rw [Data.write_mem, Function.update_of_ne (by omega : masksBase + ν.val ≠ a), rows.masksMem]
    · intro ν
      have := ν.isLt
      rw [Data.write_mem, Function.update_of_ne (by omega : scalarsBase + ν.val ≠ a), rows.scalarsMem]

set_option maxHeartbeats 550000 in
/-- Compatible terminal entries suffice because every incompatible tuple has
zero input-array weight. This is stated in the leaf's increasing block order. -/
theorem tabulate_result_eq_of_consistent_block {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar q : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q)
    (factors : Fin (truncationBlocks j jStar) → Bits (2 ^ summaryLength jStar (Fintype.card Alphabet) * q))
    (heval : ∀ ν h σ, wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ →
      factors ν (finProdFinEquiv (leafSummaryCode h, letter σ)) = (S p ν).evaluate h σ)
    (offset : Fin (2 ^ (summaryLength jStar (Fintype.card Alphabet) * truncationBlocks j jStar))) :
    tabulateResult ((regionTables S p ξ letter leafSummaryCode).1, factors) offset =
      tabulateResult (regionTables S p ξ letter leafSummaryCode) offset := by
  classical
  unfold tabulateResult
  apply Finset.sum_congr rfl
  intro σ _
  let words := fun ν => letter.symm (σ ν)
  let d := truncationBlocks j jStar
  let μ := summaryLength jStar (Fintype.card Alphabet)
  have ha : (regionTables S p ξ letter leafSummaryCode).1 (finFunctionFinEquiv σ) = fiberArray p ξ words := by
    simp only [regionTables, Equiv.symm_apply_apply, words]
  rw [ha]
  by_cases hrec : ∃ z : Fin (lagrangeWidth j) → Alphabet,
    (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
      terminalRecord (labels.path p.1) z = words
  · obtain ⟨z, hz, hwords⟩ := hrec
    congr 1
    apply Finset.prod_congr rfl
    intro ν _
    let summary := finFunctionFinEquiv.symm (Fin.cast (pow_mul 2 μ d) offset) ν
    let word := words ν
    have hc : wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 word := by
      intro i hi
      have hcoord := congrFun (congrFun hwords ν) i
      exact hcoord.symm.trans (congrFun hz ⟨_, hi⟩)
    have hs := (leafSummaryCode (μ := μ)).apply_symm_apply summary
    have hw := letter.apply_symm_apply (σ ν)
    have hEval := heval ν (leafSummaryCode.symm summary) word hc
    simp only [regionTables, Equiv.symm_apply_apply]
    change factors ν (finProdFinEquiv (summary, σ ν)) =
      (S p ν).evaluate (leafSummaryCode.symm summary) word
    rw [hs, show letter word = σ ν from hw] at hEval
    exact hEval
  · rw [fiber_array_eq_zero_of_no_record p ξ words hrec]
    simp only [zero_mul]

/-- The unconditional factor oracle yields the exact region when paired
with the fixed-component fiber array. -/
theorem prep_terminal_factors_tabulate {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    [Nonempty Alphabet] {j jStar wordBits : ℕ} {labels : TruncationLabels j jStar}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels) (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (hζ : ∀ ν x, data.functional p.1 ν x = stageProjection jStar (ζ ν * x))
    (offset : Fin (2 ^ (summaryLength jStar (Fintype.card Alphabet) * truncationBlocks j jStar))) :
    let S := Block.summaryFamily data layout
    tabulateResult ((regionTables S p ξ wordCode leafSummaryCode).1,
      prepTerminalFactors layout wordCode (labels.path p.1).terminalAnswerSet ζ) offset =
      tabulateResult (regionTables S p ξ wordCode leafSummaryCode) offset := by
  classical
  dsimp only
  apply tabulate_result_eq_of_consistent_block
  intro ν h σ hσ
  unfold prepTerminalFactors
  simp only [Equiv.symm_apply_apply]
  change _ = (if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
    data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
      ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ)) else 0)
  rw [ite_eq_left hσ, hζ]

end DesignPIR.Lib.TreeServers
