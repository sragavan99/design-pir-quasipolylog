import DesignPIR.Lib.RTreeTime.RegionTabulate
import DesignPIR.Lib.TreeServers.PrepRegionTabulate
import DesignPIR.Lib.RTwoTime.PrepRegionFactors
import DesignPIR.Lib.TwoServers.ServerSetup

open private isRegOnly_rename from DesignPIR.Lib.TwoServers.ServerSetup
open private prepTerminalFactorFetch prepTerminalFactorBank packed_table_frame from DesignPIR.Lib.TreeServers.PrepRegionTabulate

/-! Address certificate for emitting factors and installing one tree preparation region. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM
open Tables RamKit TwoServers TreeServers TreeBuild Finset

/-- Numerical endpoints for the regions touched by one tabulator call, independent of
the values in the packed tables. -/
structure PrepRegionAddresses (W L d q μ : ℕ) (buf : PrepRegionBuffers) : Prop where
  array : buf.arrayBase + q ^ d ≤ L
  factor : buf.factorBase + d * tableWords W (2 ^ μ * q) ≤ L
  temporary : buf.temporary + 2 ^ (μ * d) ≤ L
  tabulate : buf.tabulateScratch + 2 * 2 ^ (μ * d) ≤ L
  evaluator : buf.evaluatorScratch + buf.evaluatorWords ≤ L

/-- The canonical region's final scratch endpoint bounds its array, factors, evaluator
workspace, and temporary output. -/
theorem prep_region_addresses_of_endpoint {W L d q μ outputEnd workWords : ℕ}
    (hq : 0 < q) (hQ : q ≤ 2 ^ μ) (hd : 0 < d) (hμ : 0 < μ)
    (hL : outputEnd + workWords + (q + 4) * 2 ^ (μ * d) ≤ L) :
    PrepRegionAddresses W L d q μ (prepRegionBuffers outputEnd workWords d q μ) := by
  let R := 2 ^ (μ * d)
  let S := 2 ^ μ
  let F := tableWords W (S * q)
  let a := outputEnd + workWords
  let phi := a + R
  let tmp := phi + q * R
  let scratch := tmp + R
  have hAR : q ^ d ≤ R := by
    rw [show R = S ^ d by simp [R, S, pow_mul]]
    exact Nat.pow_le_pow_left hQ _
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
  have hF : F ≤ S * q := by
    have hpos : 0 < S * q := Nat.mul_pos (Nat.two_pow_pos _) hq
    have hdiv := Nat.div_le_self (S * q - 1) W
    unfold F tableWords
    omega
  have hFR : d * F ≤ q * R := by
    calc
      _ ≤ d * (S * q) := Nat.mul_le_mul_left _ hF
      _ = q * (S * d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hSR
  have hEnd : a + (q + 4) * R = scratch + 2 * R := by
    dsimp [scratch, tmp, phi]
    ring
  change a + (q + 4) * R ≤ L at hL
  rw [hEnd] at hL
  refine ⟨?_, ?_, ?_, hL, ?_⟩
  · change a + q ^ d ≤ L
    dsimp only [scratch, tmp, phi] at hL
    omega
  · change phi + d * F ≤ L
    dsimp only [scratch, tmp] at hL
    omega
  · change tmp + R ≤ L
    dsimp only [scratch] at hL
    omega
  · change a ≤ L
    dsimp only [scratch, tmp, phi] at hL
    omega

set_option maxHeartbeats 650000 in
/-- A bounded factor emitter and the five buffer endpoints certify the region
callback, with its selected region, input frame and leaf loop state unchanged. -/
theorem prep_region_emit_tabulate_execBounded {r oracleRegs W L n J header C d q μ evalCost : ℕ}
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
    (hValue : tabulateResult tables = prepLeafRegion table slot)
    (hOracle : ∀ (z : Data oracleRegs) (ν : Fin d) (h : Fin (2 ^ μ)) (σ : Fin q), invariant z →
      ∃ z', ExecBounded W L oracle (setFactorArgs slots z ν h σ) z' evalCost)
    (hAddress : PrepRegionAddresses W L d q μ buf)
    (hDestinationAddress : header + 1 + (pack W (prepLeafPrefix table slot.val)).length ≤ L) :
    ∃ y, ExecBounded W L (prepRegionEmitTabulateCode banks oracle slots) x y
        (d * (2 ^ μ * q) * (evalCost + 40) + 110 * (d * q * 2 ^ (μ * d)) + 24 * 2 ^ (μ * d) + 8) ∧
      PrepLeafRegionResult banks.leaf W n J header C (2 ^ (μ * d)) table origin slot y := by
  let R := 2 ^ (μ * d)
  let leafPrefix := prepLeafPrefix table slot.val
  let E := d * tableWords W (2 ^ μ * q)
  let T := d * (2 ^ μ * q) * (evalCost + 40)
  have hReady : ∃ t, ExecBounded W L (regionFactorsCode oracle slots) (x.comap banks.emit) t T ∧
      (∀ ν : Fin d, PackedTableAt W t (buf.factorBase + ν.val * tableWords W (2 ^ μ * q))
        (tables.2 ν)) ∧
      (∀ j, OutsideWords buf.evaluatorScratch buf.evaluatorWords j →
        OutsideWords buf.factorBase E j → t.mem j = x.mem j) := by
    obtain ⟨t, he, ht, _, hf⟩ := RTwoTime.region_factors_execBounded call.factorSpec
      hAddress.factor hAddress.evaluator hOracle call.bounds.degree
      call.emitDegree call.emitAlphabet call.emitSummary call.emitBase call.factorInvariant
    exact ⟨t, he, ht, hf⟩
  obtain ⟨t, ht, ⟨htFactors, htFrame⟩, htRegs⟩ :=
    TreeMain.execBounded_rename_post banks.emitInjective hReady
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
  have hdestination : t.regs (banks.copy 1) + (pack W leafPrefix).length ≤ L := by
    rw [hBase]
    exact hDestinationAddress
  obtain ⟨y, hy, hyPacked, hyMem, _, _, hyRegs⟩ := regionTabulateCode_execBounded banks.tabulate banks.copy
    banks.tabulateInjective banks.copyInjective (fun i => ⟨banks.tabulateCopy i 1, banks.tabulateCopy i 2⟩)
    (banks.tabulateCopy TabulateReg.outputBase 4).symm htab hdst
    hAddress.array hAddress.factor hAddress.temporary hAddress.tabulate hdestination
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

/-- The terminal oracle reads its mask and scalar at the selected block index.
Its subsequent computation uses only registers. -/
theorem prep_terminal_factor_oracle_execBounded {Alphabet : Type} [Fintype Alphabet]
    {W L jStar wordBits d masksBase scalarsBase phi scratch scratchWords evalCost : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    {masks : Fin d → Finset (Fin (lagrangeWidth jStar))} {ζ : Fin d → StageField jStar}
    {Φ : Fin d → Bits (2 ^ summaryLength jStar (Fintype.card Alphabet) * 2 ^ wordBits)}
    (hspec : RegionFactorSpec W d (2 ^ wordBits) (summaryLength jStar (Fintype.card Alphabet))
      phi scratch scratchWords evalCost Φ (prepTerminalFactorOracle layout wordCode)
      prepTerminalFactorSlots (PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ))
    (hMasks : masksBase + d ≤ L) (hScalars : scalarsBase + d ≤ L)
    (z : Data 18) (ν : Fin d) (h : Fin (2 ^ summaryLength jStar (Fintype.card Alphabet)))
    (σ : Fin (2 ^ wordBits)) (rows : PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ z) :
    ∃ z', ExecBounded W L (prepTerminalFactorOracle layout wordCode)
      (setFactorArgs prepTerminalFactorSlots z ν h σ) z' evalCost := by
  let args := setFactorArgs prepTerminalFactorSlots z ν h σ
  have h14 : args.regs 14 = ν.val := by simp [args, setFactorArgs, prepTerminalFactorSlots, Data.set]
  have h15 : args.regs 15 = masksBase := by simp [args, setFactorArgs, prepTerminalFactorSlots, Data.set, rows.masksReg]
  have h16 : args.regs 16 = scalarsBase := by simp [args, setFactorArgs, prepTerminalFactorSlots, Data.set, rows.scalarsReg]
  obtain ⟨y, steps, he, htime, -, -, -⟩ := hspec.oracle_exec z ν h σ rows
  have hFetch : RTables.Checks W L prepTerminalFactorFetch args (fun _ => True) := by
    have hm : masksBase + ν.val < L := (Nat.add_lt_add_left ν.isLt _).trans_le hMasks
    have hs : scalarsBase + ν.val < L := (Nat.add_lt_add_left ν.isLt _).trans_le hScalars
    refine RTables.Checks.segment ?_ trivial
    simpa (disch := decide) only [prepTerminalFactorFetch, RTables.segmentAddresses, RTables.segmentData,
      RTables.stepData_bin, RTables.stepData_load, RTables.boundedAccess_bin,
      RTables.boundedAccess_load, RTables.boundedAccess_const, Data.set_regs_self, Data.set_regs_of_ne,
      h14, h15, h16, BinOp.eval, true_and, and_true] using And.intro hm hs
  have hOracle : RTables.Checks W L (prepTerminalFactorOracle layout wordCode) args (fun _ => True) :=
    RTables.Checks.seq hFetch fun _ _ _ _ hRun =>
      ⟨ExecBoundedExact.of_exec_regOnly (isRegOnly_rename _ (terminalFactorCode_regOnly ..)) hRun, trivial⟩
  exact ⟨y, steps, htime, (hOracle y steps he).1⟩

/-- Occupied components supply a tabulator call, endpoints, and a bounded oracle.
Padding components retain the existing leaf-state and zero-region conditions. -/
def PrepRegionBoundedSourceReady {r oracleRegs : ℕ} (banks : PrepRegionBanks r oracleRegs)
    (valid : Fin r) (oracle : Code Basis.standard oracleRegs) (slots : RegionFactorOracleRegs oracleRegs)
    (W L n J header C d q μ evalCost : ℕ) (table : Bits (C * 2 ^ (μ * d)))
    (origin : Data r) (slot : Fin C) (z : Data r) : Prop :=
  PrepLeafRegionCall banks.leaf W n J header C (2 ^ (μ * d)) table origin slot z ∧
    (z.regs valid ≠ 1 → prepLeafRegion table slot = fun _ => 0) ∧
    (z.regs valid = 1 → ∃ buf tables invariant,
      PrepRegionTabulateReady banks W d q μ
        (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
        (header + 1) (slot.val * 2 ^ (μ * d)) evalCost buf tables oracle slots invariant z ∧
      tabulateResult tables = prepLeafRegion table slot ∧ PrepRegionAddresses W L d q μ buf ∧
      ∀ (x : Data oracleRegs) (ν : Fin d) (h : Fin (2 ^ μ)) (σ : Fin q), invariant x →
        ∃ x', ExecBounded W L oracle (setFactorArgs slots x ν h σ) x' evalCost)

set_option maxHeartbeats 650000 in
/-- A bounded source preparation and bounded evaluator certify the guarded leaf
callback. Unoccupied components retain the zero padding without running the tabulator. -/
theorem prep_region_tabulate_code_execBounded {r oracleRegs W L n J header C d q μ evalCost prepareTime : ℕ}
    {banks : PrepRegionBanks r oracleRegs} {valid : Fin r}
    {table : Bits (C * 2 ^ (μ * d))} {origin x : Data r} {slot : Fin C}
    {prepare : Code Basis.standard r} {oracle : Code Basis.standard oracleRegs}
    {slots : RegionFactorOracleRegs oracleRegs}
    (hd : 1 ≤ d)
    (hIndex : Fits W (C * 2 ^ (μ * d)))
    (hOutput : Fits W (header + 1 + (pack W (prepLeafPrefix table slot.val)).length))
    (hDestination : header + 1 + (pack W (prepLeafPrefix table slot.val)).length ≤ L)
    (hprepare : ∃ z, ExecBounded W L prepare x z prepareTime ∧
      PrepRegionBoundedSourceReady banks valid oracle slots W L n J header C d q μ evalCost table origin slot z) :
    ∃ y, ExecBounded W L (prepRegionTabulateCode banks valid prepare oracle slots) x y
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
  · obtain ⟨buf, tables, invariant, hReady, hValue, hAddress, hOracle⟩ := hUsed h
    obtain ⟨y, hy, hPost⟩ :=
      prep_region_emit_tabulate_execBounded hCall hReady hIndex hOutput hValue hOracle hAddress hDestination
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
  · have hCopy : ExecBounded W L (.op (.copy valid valid) : Code Basis.standard r) z z 1 := by
      have hz' : z.set valid (z.regs valid) = z := Data.ext (Function.update_eq_self _ _) rfl
      simpa only [hz'] using (ExecBounded.copy (w := W) (L := L) (B := Basis.standard) (d := valid) (s := valid) (x := z))
    refine ⟨z, (hz.seq (hCopy.branch_neg (h ∘ hDecide.mp))).mono ?_,
      hCall.state.regs, ?_, hCall.state.inputFrame⟩
    · change prepareTime + 3 ≤ prepareTime + _ * (d * R)
      exact Nat.add_le_add_left ((by omega : 3 ≤ q * (evalCost + 40) + 110 * q + 24 + 9).trans
        (Nat.le_mul_of_pos_right _ hDR)) _
    · rw [overwrite_prep_leaf_padding table slot (hUnused h)]
      exact hCall.state.packed

end DesignPIR.Lib.RTreeTime
