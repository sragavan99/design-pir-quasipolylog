import DesignPIR.Lib.TreeServers.SelectorProduct
import DesignPIR.Lib.TreeBuild.Bounds

/-! Word-width-independent space and time estimates for the prepared colex products. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit SummariesAlt Tables TreeClient

private theorem selector_mask_length_mono (N : ℕ) {a cap : ℕ} (h : a ≤ cap) :
    maskLength N a ≤ maskLength N cap :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

/-- Each stage allocates one rank per input pair and one word per output coordinate. -/
def selectorProductRankBound (N cap factors : ℕ) : ℕ :=
  factors * (maskLength N cap ^ 2 + maskLength N cap)

/-- Reusable scratch for the Pascal table, two sparse dictionaries and colex
traversal. The allocation also bounds the auxiliary register products. -/
def selectorProductScratchBound (N cap : ℕ) : ℕ :=
  (N + 1) * (cap + 1) + 2 * (maskLength N cap * (cap + 1)) + (N + 2) +
    2 * cap + maskLength N cap * (N + 1)

private def selectorProductStageTime (N cap degree : ℕ) : ℕ :=
  16 * ((N + 1) * (cap + 1)) + (46 * cap + 59) * maskLength N cap +
    (58 * cap + 11 * degree + 45) * maskLength N cap ^ 2 + 14 * cap + 111

/-- Instructions for preparation, all coefficient products and their fixed setup and exit. -/
def selectorProductTimeBound (N cap factors degree : ℕ) : ℕ :=
  11 + factors * selectorProductStageTime N cap degree

/-- A bound on the ambient count, cap, dictionary length and field degree gives
quadratic space and cubic time per factor stage. -/
theorem selector_product_bounds_polynomial {N cap factors degree C : ℕ}
    (hN : N ≤ C) (hCap : cap ≤ C) (hMask : maskLength N cap ≤ C) (hDegree : degree ≤ C) :
    selectorProductScratchBound N cap ≤ 8 * (C + 1) ^ 2 ∧
    selectorProductRankBound N cap factors ≤ 2 * factors * (C + 1) ^ 2 ∧
    selectorProductTimeBound N cap factors degree ≤ 11 + 256 * factors * (C + 1) ^ 3 := by
  let B := C + 1
  have hB : 1 ≤ B := Nat.le_add_left 1 C
  have hSquare : B ≤ B ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left B hB
  have hCube : B ^ 2 ≤ B ^ 3 := by
    calc
      B ^ 2 = B ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ B ^ 2 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 3 := (pow_succ B 2).symm
  have hNBC : N + 1 ≤ B := Nat.succ_le_succ hN
  have hCBC : cap + 1 ≤ B := Nat.succ_le_succ hCap
  have hMBC : maskLength N cap ≤ B := hMask.trans (Nat.le_succ C)
  have hNtwo : N + 2 ≤ 2 * B := by dsimp [B]; omega
  have hCapTwo : 2 * cap ≤ 2 * B := by dsimp [B]; omega
  have hLin : 46 * cap + 59 ≤ 59 * B := by dsimp [B]; omega
  have hQuad : 58 * cap + 11 * degree + 45 ≤ 69 * B := by dsimp [B]; omega
  have hConst : 14 * cap + 111 ≤ 111 * B := by dsimp [B]; omega
  have hStage : selectorProductStageTime N cap degree ≤ 256 * B ^ 3 := by
    unfold selectorProductStageTime
    calc
      _ ≤ 16 * (B * B) + (59 * B) * B + (69 * B) * B ^ 2 + 111 * B := by
        have hProd := Nat.mul_le_mul hNBC hCBC
        have hLinear := Nat.mul_le_mul hLin hMBC
        have hQuadratic := Nat.mul_le_mul hQuad (Nat.pow_le_pow_left hMBC 2)
        omega
      _ = 75 * B ^ 2 + 69 * B ^ 3 + 111 * B := by ring
      _ ≤ _ := by omega
  refine ⟨?_, ?_, ?_⟩
  · change selectorProductScratchBound N cap ≤ 8 * B ^ 2
    unfold selectorProductScratchBound
    calc
      _ ≤ B * B + 2 * (B * B) + 2 * B + 2 * B + B * B := by gcongr
      _ = 4 * B ^ 2 + 4 * B := by ring
      _ ≤ _ := by omega
  · change selectorProductRankBound N cap factors ≤ 2 * factors * B ^ 2
    unfold selectorProductRankBound
    calc
      _ ≤ factors * (B ^ 2 + B) := by gcongr
      _ ≤ factors * (2 * B ^ 2) := Nat.mul_le_mul_left factors (by omega)
      _ = _ := by ring
  · change selectorProductTimeBound N cap factors degree ≤ 11 + 256 * factors * B ^ 3
    unfold selectorProductTimeBound
    calc
      _ ≤ 11 + factors * (256 * B ^ 3) := Nat.add_le_add_left (Nat.mul_le_mul_left factors hStage) _
      _ = _ := by ring

private theorem selector_product_caps_step {N j target cap aCap : ℕ}
    (f : SelectorFactor N j) (tail : List (SelectorFactor N j))
    (hTarget : target ≤ cap) (hTotal : aCap + ((f :: tail).map SelectorFactor.cap).sum ≤ cap) :
    let next := selectorPrepNextCap target aCap f.cap tail
    aCap ≤ cap ∧ f.cap ≤ cap ∧ next ≤ cap ∧ next + (tail.map SelectorFactor.cap).sum ≤ cap := by
  have hSum : aCap + f.cap + (tail.map SelectorFactor.cap).sum ≤ cap := by
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hTotal
  have hNext : selectorPrepNextCap target aCap f.cap tail + (tail.map SelectorFactor.cap).sum ≤ cap := by
    cases tail with
    | nil => simpa [selectorPrepNextCap] using hTarget
    | cons g tail => simpa [selectorPrepNextCap] using hSum
  exact ⟨by omega, by omega, by omega, hNext⟩

/-- The uniform cap bounds the Pascal and sparse dictionary scratch at a single stage. -/
theorem selector_prep_scratch_le {N cap a b c : ℕ}
    (ha : a ≤ cap) (hb : b ≤ cap) (hc : c ≤ cap) :
    selectorPrepScratchSpace N a b c ≤ selectorProductScratchBound N cap := by
  have hPascal : pascalTableSpace N c ≤ (N + 1) * (cap + 1) :=
    Nat.mul_le_mul_left (N + 1) (Nat.succ_le_succ hc)
  have hLeft : sparseMaskRowsSpace N a ≤ maskLength N cap * (cap + 1) :=
    Nat.mul_le_mul (selector_mask_length_mono N ha) (Nat.succ_le_succ ha)
  have hRight : sparseMaskRowsSpace N b ≤ maskLength N cap * (cap + 1) :=
    Nat.mul_le_mul (selector_mask_length_mono N hb) (Nat.succ_le_succ hb)
  unfold selectorPrepScratchSpace selectorProductScratchBound
  omega

/-- A final cap-zero identity factor lets the same product program emit the
requested output cap even when there are no selected factors. -/
theorem selector_prep_caps_append_one {N j target aCap oneBase : ℕ}
    (factors : List (SelectorFactor N j))
    (hCap : min N (aCap + (factors.map SelectorFactor.cap).sum) ≤ target) :
    SelectorPrepCaps target aCap (factors ++ [constantSelectorFactor oneBase 1]) := by
  induction factors generalizing aCap with
  | nil => simpa [SelectorPrepCaps, selectorPrepNextCap, constantSelectorFactor] using hCap
  | cons f tail ih =>
    simp only [List.cons_append, SelectorPrepCaps, selectorPrepNextCap]
    rw [ite_eq_right (by simp)]
    refine ⟨min_le_right _ _, ih ?_⟩
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hCap

/-- One fitted block of the stated size supplies every preparer workspace premise. -/
theorem selector_prep_workspace_of_bound {N j W cells target aCap cap : ℕ}
    (factors : List (SelectorFactor N j)) (hTarget : target ≤ cap)
    (hTotal : aCap + (factors.map SelectorFactor.cap).sum ≤ cap)
    (hSpace : selectorProductScratchBound N cap ≤ cells) (hFit : Fits W cells) :
    SelectorPrepWorkspace W cells target aCap factors := by
  induction factors generalizing aCap with
  | nil => trivial
  | cons f tail ih =>
    obtain ⟨hA, hB, hC, hNext⟩ := selector_product_caps_step f tail hTarget hTotal
    let cCap := selectorPrepNextCap target aCap f.cap tail
    have hCaps : aCap + f.cap ≤ 2 * cap := by omega
    have hCapsFit : Fits W (2 * cap) := hFit.of_le (hSpace.trans' (by unfold selectorProductScratchBound; omega))
    have hMaskFit : Fits W (maskLength N cap * (N + 1)) :=
      hFit.of_le ((Nat.le_add_left ..).trans hSpace)
    exact ⟨(selector_prep_scratch_le hA hB hC).trans hSpace, hCapsFit.of_le hCaps,
      hMaskFit.of_le (Nat.mul_le_mul_right _ (selector_mask_length_mono N hB)),
      hMaskFit.of_le (Nat.mul_le_mul_right _ (selector_mask_length_mono N hC)),
      ih (aCap := cCap) hNext⟩

/-- Every computed rank grid and output row fits in the given allocation after 'rankBase'. -/
theorem selector_prep_plan_end_le {N j target aCap aBase rankBase cap : ℕ}
    (factors : List (SelectorFactor N j)) (h : SelectorPrepCaps target aCap factors)
    (hTarget : target ≤ cap) (hTotal : aCap + (factors.map SelectorFactor.cap).sum ≤ cap) :
    (selectorPrepPlan target aCap aBase rankBase factors h).endAddr ≤
      rankBase + selectorProductRankBound N cap factors.length := by
  induction factors generalizing aCap aBase rankBase with
  | nil => simp [selectorPrepPlan, selectorProductRankBound]
  | cons f tail ih =>
    obtain ⟨hA, hB, hC, hNext⟩ := selector_product_caps_step f tail hTarget hTotal
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let d := selectorPrepDescriptor aCap aBase rankBase cCap f
    have hTail := ih (aCap := cCap) (aBase := d.outBase) (rankBase := d.outBase + d.C) h.2 hNext
    have hPair : maskLength N aCap * maskLength N f.cap ≤ maskLength N cap ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul (selector_mask_length_mono N hA) (selector_mask_length_mono N hB)
    have hRow := selector_mask_length_mono N hC
    change (selectorPrepPlan target cCap d.outBase (d.outBase + d.C) tail h.2).endAddr ≤ _
    apply hTail.trans
    change rankBase + maskLength N aCap * maskLength N f.cap + maskLength N cCap +
        selectorProductRankBound N cap tail.length ≤
      rankBase + selectorProductRankBound N cap (f :: tail).length
    simp only [selectorProductRankBound, List.length_cons, Nat.succ_mul]
    dsimp only [cCap] at hRow ⊢
    omega

/-- The amount of persistent rank and output storage is independent of the allocation base. -/
theorem selector_prep_plan_span_le {N j target aCap aBase rankBase cap : ℕ}
    (factors : List (SelectorFactor N j)) (h : SelectorPrepCaps target aCap factors)
    (hTarget : target ≤ cap) (hTotal : aCap + (factors.map SelectorFactor.cap).sum ≤ cap) :
    (selectorPrepPlan target aCap aBase rankBase factors h).endAddr - rankBase ≤
      selectorProductRankBound N cap factors.length := by
  have hEnd := selector_prep_plan_end_le factors h hTarget hTotal (rankBase := rankBase) (aBase := aBase)
  omega

private theorem selector_product_stage_time_le {N j aCap aBase rankBase cCap cap : ℕ}
    (f : SelectorFactor N j) (ha : aCap ≤ cap) (hb : f.cap ≤ cap) (hc : cCap ≤ cap) :
    57 + 7 * min N f.cap + 7 * min N cCap +
      (pascalTableTime N cCap + (sparseMaskRowsTime N aCap + (sparseMaskRowsTime N f.cap +
        unionRankGridTime (maskLength N aCap) (maskLength N f.cap) aCap f.cap))) + 2 +
      (selectorPrepDescriptor aCap aBase rankBase cCap f).time j ≤
      selectorProductStageTime N cap (stageFieldDegree j) := by
  let M := maskLength N cap
  have hLeft : maskLength N aCap ≤ M := selector_mask_length_mono N ha
  have hRight : maskLength N f.cap ≤ M := selector_mask_length_mono N hb
  have hOut : maskLength N cCap ≤ M := selector_mask_length_mono N hc
  have hPair : maskLength N aCap * maskLength N f.cap ≤ M ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hLeft hRight
  have hMinA : min N aCap ≤ cap := (min_le_right ..).trans ha
  have hMinB : min N f.cap ≤ cap := (min_le_right ..).trans hb
  have hMinC : min N cCap ≤ cap := (min_le_right ..).trans hc
  have hPL : pascalTableTime N cCap ≤ 16 * ((N + 1) * (cap + 1)) + 7 := by
    unfold pascalTableTime pascalTableSpace
    gcongr
  have hLA : sparseMaskRowsTime N aCap ≤ (23 * cap + 27) * M + 7 := by
    unfold sparseMaskRowsTime
    gcongr
  have hRB : sparseMaskRowsTime N f.cap ≤ (23 * cap + 27) * M + 7 := by
    unfold sparseMaskRowsTime
    gcongr
  have hGrid : unionRankGridTime (maskLength N aCap) (maskLength N f.cap) aCap f.cap ≤
      (29 * (cap + cap) + 24) * (M ^ 2) + 5 := by
    unfold unionRankGridTime
    gcongr
  have hField : (selectorPrepDescriptor aCap aBase rankBase cCap f).time j ≤
      5 * M + (11 * stageFieldDegree j + 21) * M ^ 2 + 26 := by
    unfold FieldSelectorDescriptor.time selectorPrepDescriptor
    gcongr
  calc
    _ ≤ 57 + 7 * cap + 7 * cap +
          (16 * ((N + 1) * (cap + 1)) + 7 +
            ((23 * cap + 27) * M + 7 + ((23 * cap + 27) * M + 7 +
              ((29 * (cap + cap) + 24) * M ^ 2 + 5)))) + 2 +
          (5 * M + (11 * stageFieldDegree j + 21) * M ^ 2 + 26) := by omega
    _ = _ := by
      unfold selectorProductStageTime
      change _ = 16 * ((N + 1) * (cap + 1)) +
          (46 * cap + 59) * M + (58 * cap + 11 * stageFieldDegree j + 45) * M ^ 2 + 14 * cap + 111
      ring

/-- The convolution executor and the preparer share this width-independent allowance. -/
theorem selector_prep_product_time_le {N j target aCap aBase rankBase cap : ℕ}
    (factors : List (SelectorFactor N j)) (h : SelectorPrepCaps target aCap factors)
    (hTarget : target ≤ cap) (hTotal : aCap + (factors.map SelectorFactor.cap).sum ≤ cap) :
    selectorPrepTime target aCap factors + (selectorPrepPlan target aCap aBase rankBase factors h).plan.time + 8 ≤
      selectorProductTimeBound N cap factors.length (stageFieldDegree j) := by
  induction factors generalizing aCap aBase rankBase with
  | nil => simp [selectorPrepTime, selectorPrepPlan, FieldSelectorProductPlan.time,
      FieldSelectorProductPlan.stages, selectorProductTimeBound]
  | cons f tail ih =>
    obtain ⟨hA, hB, hC, hNext⟩ := selector_product_caps_step f tail hTarget hTotal
    let cCap := selectorPrepNextCap target aCap f.cap tail
    let d := selectorPrepDescriptor aCap aBase rankBase cCap f
    let p := selectorPrepPlan target cCap d.outBase (d.outBase + d.C) tail h.2
    have hTail := ih (aCap := cCap) (aBase := d.outBase) (rankBase := d.outBase + d.C) h.2 hNext
    have hStep := selector_product_stage_time_le (aBase := aBase) (rankBase := rankBase) f hA hB hC
    change 57 + 7 * min N f.cap + 7 * min N cCap +
      (pascalTableTime N cCap + (sparseMaskRowsTime N aCap + (sparseMaskRowsTime N f.cap +
        unionRankGridTime (maskLength N aCap) (maskLength N f.cap) aCap f.cap))) + 2 +
      selectorPrepTime target cCap tail + (d.time j + p.plan.time) + 8 ≤ _
    dsimp only [selectorProductTimeBound] at hTail
    simp only [selectorProductTimeBound, List.length_cons, Nat.succ_mul]
    change selectorPrepTime target cCap tail + p.plan.time + 8 ≤
      11 + tail.length * selectorProductStageTime N cap (stageFieldDegree j) at hTail
    change _ + 2 + d.time j ≤ selectorProductStageTime N cap (stageFieldDegree j) at hStep
    dsimp only [cCap] at hTail hStep ⊢
    omega

/-- Run the generic product with a single fitted frontier and the uniform
scratch, rank storage and step allowances. -/
theorem selectorProductCode_execBounded_of_bound
    {N j W L scratch cells desc ptr aCap aBase rankBase target cap : ℕ} {x : Data 56}
    (factors : List (SelectorFactor N j)) (hc : SelectorPrepCaps target aCap factors)
    (a : Fin (maskLength N aCap) → StageField j) (hW : stageFieldDegree j < W)
    (hTarget : target ≤ cap) (hTotal : aCap + (factors.map SelectorFactor.cap).sum ≤ cap)
    (hSpace : selectorProductScratchBound N cap ≤ cells)
    (hScratch : scratch + cells ≤ desc) (hDesc : desc + 7 * factors.length ≤ rankBase)
    (hMeta : ptr + 2 * factors.length ≤ scratch) (hLeft : aBase + maskLength N aCap ≤ scratch)
    (hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch)
    (hFit : Fits W (rankBase + selectorProductRankBound N cap factors.length))
    (hBound : rankBase + selectorProductRankBound N cap factors.length ≤ L)
    (hRegs : SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) aBase aCap
      rankBase target (x.comap selectorProductPrepBank))
    (hMod : x.regs 54 = stageModulus j) (hDegree : x.regs 55 = stageFieldDegree j)
    (hMetadata : Block.HoldsList ptr (selectorFactorWords factors) x.mem)
    (hRows : SelectorFactorsAt factors x.mem)
    (hInitial : ∀ i : Fin (maskLength N aCap), x.mem (aBase + i) = stageWord j (a i)) :
    let p := selectorPrepPlan target aCap aBase rankBase factors hc
    ∃ y, ExecBounded W L selectorProductCode x y
        (selectorProductTimeBound N cap factors.length (stageFieldDegree j)) ∧
      y.regs 34 = p.base ∧ y.regs 35 = p.cap ∧ y.regs 36 = maskLength N p.cap ∧ y.regs 37 = p.endAddr ∧
      (∀ i : Fin (maskLength N p.cap), y.mem (p.base + i) = stageWord j (p.plan.coefficients a i)) ∧
      ∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * factors.length) addr →
        OutsideWords rankBase (selectorProductRankBound N cap factors.length) addr → y.mem addr = x.mem addr := by
  have hCellsFit : Fits W cells := hFit.of_le (by omega)
  have hEnd := selector_prep_plan_end_le (aBase := aBase) (rankBase := rankBase) factors hc hTarget hTotal
  have hSpan := selector_prep_plan_span_le (aBase := aBase) (rankBase := rankBase) factors hc hTarget hTotal
  have hTime := selector_prep_product_time_le (aBase := aBase) (rankBase := rankBase) factors hc hTarget hTotal
  have hWorkspace := selector_prep_workspace_of_bound factors hTarget hTotal hSpace hCellsFit
  obtain ⟨y, hy, hyBase, hyCap, hySize, hyEnd, hyRow, hyFrame⟩ :=
    selectorProductCode_execBounded factors hc a hW hWorkspace hScratch hDesc hMeta hLeft hRight
      (hFit.of_le hEnd) (hEnd.trans hBound) hRegs hMod hDegree hMetadata hRows hInitial
  refine ⟨y, hy.mono hTime, hyBase, hyCap, hySize, hyEnd, hyRow, ?_⟩
  intro addr hs hd hr
  exact hyFrame addr hs hd (hr.imp id (fun h => (Nat.add_le_add_left hSpan rankBase).trans h))

section Selected

variable {DB Alphabet X I O : Type} [DecidableEq X] [DecidableEq Alphabet]
  {D w N : ℕ} {U : Finset (Finset (Fin w))}
  (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
  (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (e j : ℕ)
  (base : Fin D → Alphabet → ℕ) (zeroBase oneBase : ℕ) (a : TableCoordinate Alphabet U)

theorem selected_selector_factors_length :
    (selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a).length =
      a.1.val.card + 1 := by
  simp [selectedSelectorFactors]

/-- The final identity factor does not increase the cumulative cap. -/
theorem selected_selector_factors_cap_sum_le :
    ((selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a).map
      SelectorFactor.cap).sum ≤ e * a.1.val.card := by
  let f := fun i =>
    let p := a.1.val.orderIsoOfFin rfl i
    paddedSelectorFactor task hD diamond κ position e j base zeroBase oneBase p (a.2 p)
  change (((List.ofFn f) ++ [constantSelectorFactor oneBase 1]).map SelectorFactor.cap).sum ≤ _
  rw [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, constantSelectorFactor, Nat.add_zero]
  calc
    (∑ i, (f i).cap) ≤ ∑ _ : Fin a.1.val.card, e :=
      Finset.sum_le_sum fun i _ => paddedSelectorFactor_cap_le task hD diamond κ position
        e j base zeroBase oneBase _ _
    _ = _ := by simp [Nat.mul_comm]

end Selected

/-- Emit the exact coefficient row for a selected padded coordinate, with a
uniform allowance for every coordinate using at most `count` positions. -/
theorem selectedSelectorProduct_execBounded_of_bound
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D w N j e W L scratch cells desc ptr zeroBase oneBase rankBase target count cap : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data 56}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N)
    (base : Fin D → Alphabet → ℕ) (a : TableCoordinate Alphabet U)
    (hSelectorDegree : task.hasSelectorDegree e)
    (hCap : min N (e * a.1.val.card) ≤ target) (hTarget : target ≤ cap)
    (hCount : a.1.val.card ≤ count) (hTotal : e * count ≤ cap)
    (hW : stageFieldDegree j < W)
    (hMod : x.regs 54 = stageModulus j) (hDegree : x.regs 55 = stageFieldDegree j)
    (hOne : x.mem oneBase = 1) :
    let factors := selectedSelectorFactors task hD diamond κ position e j base zeroBase oneBase a
    let hc := selectedSelectorFactors_caps task hD diamond κ position e j target base zeroBase oneBase a hCap
    let p := selectorPrepPlan target 0 oneBase rankBase factors hc
    selectorProductScratchBound N cap ≤ cells →
    scratch + cells ≤ desc →
    desc + 7 * (count + 1) ≤ rankBase →
    ptr + 2 * factors.length ≤ scratch →
    oneBase + maskLength N 0 ≤ scratch →
    (∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch) →
    Fits W (rankBase + selectorProductRankBound N cap (count + 1)) →
    rankBase + selectorProductRankBound N cap (count + 1) ≤ L →
    SelectorPrepRegisters N scratch desc ptr (ptr + 2 * factors.length) oneBase 0 rankBase
      target (x.comap selectorProductPrepBank) →
    Block.HoldsList ptr (selectorFactorWords factors) x.mem →
    SelectorFactorsAt factors x.mem →
    ∃ y, ExecBounded W L selectorProductCode x y
        (selectorProductTimeBound N cap (count + 1) (stageFieldDegree j)) ∧
      y.regs 34 = p.base ∧ y.regs 35 = target ∧ y.regs 36 = maskLength N target ∧ y.regs 37 = p.endAddr ∧
      BitsAt p.base y.mem (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
      ∀ addr, OutsideWords scratch cells addr → OutsideWords desc (7 * (count + 1)) addr →
        OutsideWords rankBase (selectorProductRankBound N cap (count + 1)) addr → y.mem addr = x.mem addr := by
  intro factors hc p hSpace hScratch hDesc hMeta hLeft hRight hFit hBound hRegs hMetadata hRows
  have hLen : factors.length ≤ count + 1 := by
    rw [selected_selector_factors_length task hD diamond κ position e j base zeroBase oneBase a]
    exact Nat.succ_le_succ hCount
  have hCaps : 0 + (factors.map SelectorFactor.cap).sum ≤ cap := by
    rw [Nat.zero_add]
    exact (selected_selector_factors_cap_sum_le task hD diamond κ position e j base zeroBase oneBase a).trans
      ((Nat.mul_le_mul_left e hCount).trans hTotal)
  have hCellsFit : Fits W cells := hFit.of_le (by omega)
  have hRank : selectorProductRankBound N cap factors.length ≤ selectorProductRankBound N cap (count + 1) :=
    Nat.mul_le_mul_right _ hLen
  have hEnd : p.endAddr ≤ rankBase + selectorProductRankBound N cap (count + 1) :=
    (selector_prep_plan_end_le factors hc hTarget hCaps).trans (Nat.add_le_add_left hRank _)
  have hSpan : p.endAddr - rankBase ≤ selectorProductRankBound N cap (count + 1) := by omega
  have hTime := selector_prep_product_time_le (aBase := oneBase) (rankBase := rankBase) factors hc hTarget hCaps
  have hTimeMono : selectorProductTimeBound N cap factors.length (stageFieldDegree j) ≤
      selectorProductTimeBound N cap (count + 1) (stageFieldDegree j) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) _
  have hWorkspace := selector_prep_workspace_of_bound factors hTarget hCaps hSpace hCellsFit
  have hDescs := Nat.mul_le_mul_left 7 hLen
  have hDescActual : desc + 7 * factors.length ≤ rankBase :=
    (Nat.add_le_add_left hDescs desc).trans hDesc
  obtain ⟨y, hy, hyBase, hyCap, hySize, hyEnd, hyRow, hyFrame⟩ :=
    selectedSelectorProduct_execBounded task hD diamond κ position base a hSelectorDegree hCap
      hW hMod hDegree hOne hWorkspace hScratch hDescActual hMeta hLeft hRight
      (hFit.of_le hEnd) (hEnd.trans hBound) hRegs hMetadata hRows
  refine ⟨y, hy.mono (hTime.trans hTimeMono), hyBase, hyCap, hySize, hyEnd, hyRow, ?_⟩
  intro addr hs hd hr
  exact hyFrame addr hs (hd.imp id (fun h => (Nat.add_le_add_left hDescs desc).trans h))
    (hr.imp id (fun h => (Nat.add_le_add_left hSpan rankBase).trans h))

private theorem selector_query_cap_le_two_pow (j : ℕ) : lagrangeQueryCap j ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold lagrangeQueryCap at ih ⊢
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_succ]
    change 1 + (j + j.choose 2) ≤ 2 ^ j * 2
    have hj : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
    omega

/-- A single bound on the next target length controls every dimension of the
selector-product workspace at this level. -/
theorem selector_product_bounds_of_target_length_le {J jStar level factors S : ℕ}
    (hMul : level * jStar ≤ J) (hNext : TreeBuild.targetLength J jStar (level + 1) ≤ S)
    (hFactors : factors ≤ lagrangeQueryCap (J - level * jStar) + 1) :
    let j := J - level * jStar
    let N := TreeBuild.targetLength J jStar level
    let cap := TreeBuild.selectorDegree jStar level * lagrangeQueryCap j
    let B := 4 * (S + 1) + 1
    selectorProductScratchBound N cap ≤ 8 * B ^ 2 ∧
    selectorProductRankBound N cap factors ≤ 2 * B ^ 3 ∧
    selectorProductTimeBound N cap factors (stageFieldDegree j) ≤ 11 + 256 * B ^ 4 := by
  let j := J - level * jStar
  let N := TreeBuild.targetLength J jStar level
  let cap := TreeBuild.selectorDegree jStar level * lagrangeQueryCap j
  let C := 4 * (S + 1)
  let B := C + 1
  have hj : j ≤ J := Nat.sub_le _ _
  have hQueryPow := selector_query_cap_le_two_pow j
  have hPowWidth : 2 ^ J ≤ lagrangeWidth J := by
    unfold lagrangeWidth
    rw [pow_succ]
    have hPos : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    omega
  have hWidth : lagrangeWidth J ≤ S :=
    (target_length_mono J jStar (Nat.zero_le _)).trans hNext
  have hCapPow : cap ≤ 2 ^ J := by
    change TreeBuild.selectorDegree jStar level * lagrangeQueryCap j ≤ _
    rcases Nat.eq_zero_or_pos level with rfl | hPos
    · simpa [TreeBuild.selectorDegree, j] using hQueryPow
    · have hStep : jStar ≤ level * jStar := by
        simpa using Nat.mul_le_mul_right jStar hPos
      have hExp : jStar + j ≤ J := by dsimp only [j]; omega
      calc
        _ ≤ 2 ^ jStar * 2 ^ j := Nat.mul_le_mul (TreeBuild.selectorDegree_le ..) hQueryPow
        _ = 2 ^ (jStar + j) := (pow_add ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp
  have hPowS : 2 ^ J ≤ S := hPowWidth.trans hWidth
  have hN : N ≤ S := (target_length_mono J jStar (Nat.le_succ _)).trans hNext
  have hMask : maskLength N cap ≤ S := hNext
  have hSC : S ≤ C := by dsimp [C]; omega
  have hjS : j ≤ S := hj.trans (Nat.lt_two_pow_self.le.trans hPowS)
  have hDC : stageFieldDegree j ≤ C := Nat.mul_le_mul_left _ (Nat.succ_le_succ hjS)
  have hFC : factors ≤ B := by
    have hQuery : lagrangeQueryCap j ≤ S :=
      hQueryPow.trans ((Nat.pow_le_pow_right (by decide) hj).trans hPowS)
    change factors ≤ lagrangeQueryCap j + 1 at hFactors
    dsimp only [B, C]
    omega
  obtain ⟨hScratch, hRank, hTime⟩ :=
    selector_product_bounds_polynomial (factors := factors) (hN.trans hSC)
      (hCapPow.trans (hPowS.trans hSC)) (hMask.trans hSC) hDC
  change _ ≤ 8 * B ^ 2 ∧ _ ≤ 2 * B ^ 3 ∧ _ ≤ 11 + 256 * B ^ 4
  refine ⟨hScratch, ?_, ?_⟩
  · calc
      _ ≤ 2 * factors * B ^ 2 := hRank
      _ ≤ 2 * B * B ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFC)
      _ = _ := by ring
  · calc
      _ ≤ 11 + 256 * factors * B ^ 3 := hTime
      _ ≤ 11 + 256 * B * B ^ 3 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFC)) _
      _ = _ := by ring

/-- The canonical TREE communication bounds both the root and nonroot selector
products, up to fixed powers. The factor count includes the final identity. -/
theorem selector_product_bounds_at_level {n t jStar level factors : ℕ}
    (cfg : TreeBuild.Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hLevel : level < (TreeBuild.tree t).height)
    (hFactors : factors ≤ lagrangeQueryCap (firstTreeStage n - level * jStar) + 1) :
    let J := firstTreeStage n
    let j := J - level * jStar
    let N := TreeBuild.targetLength J jStar level
    let cap := TreeBuild.selectorDegree jStar level * lagrangeQueryCap j
    let B := 4 * ((TreeBuild.scheme cfg n t hn ht hJ).toPIRScheme.comm + 1) + 1
    selectorProductScratchBound N cap ≤ 8 * B ^ 2 ∧
    selectorProductRankBound N cap factors ≤ 2 * B ^ 3 ∧
    selectorProductTimeBound N cap factors (stageFieldDegree j) ≤ 11 + 256 * B ^ 4 := by
  have hMul : level * jStar ≤ firstTreeStage n :=
    (Nat.mul_le_mul_right jStar (hLevel.le.trans (TreeBuild.tree_height_le t))).trans hJ.le
  exact selector_product_bounds_of_target_length_le hMul
    (level_lengths_le_comm cfg hn ht hJ hLevel).1 hFactors

private theorem selector_product_budget_le_rpow {S E : ℝ} (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hLength : S ≤ (2 : ℝ) ^ E) :
    11 + 256 * (4 * (S + 1) + 1) ^ 4 ≤ (2 : ℝ) ^ (21 + 4 * E) := by
  let U := (2 : ℝ) ^ E
  have hU : 1 ≤ U := by
    calc
      1 = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ U := Real.rpow_le_rpow_of_exponent_le one_le_two hE
  have hB : 4 * (S + 1) + 1 ≤ 9 * U := by
    change S ≤ U at hLength
    linarith only [hLength, hU]
  have hB₀ : 0 ≤ 4 * (S + 1) + 1 := by positivity
  have hFour : U ^ 4 = (2 : ℝ) ^ (4 * E) := by
    dsimp only [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [mul_comm]
  calc
    _ ≤ 11 + 256 * (9 * U) ^ 4 := by gcongr
    _ ≤ 2097152 * U ^ 4 := by
      rw [mul_pow]
      norm_num
      linarith only [one_le_pow₀ hU (n := 4)]
    _ = _ := by
      rw [Real.rpow_add (by norm_num), hFour, show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num

/-- At a leaf just below this level, the selector-product budget fits the
level-dependent exponential factor in the online and direct bounds. -/
theorem selector_product_budget_le_at_depth (hcounts : Statements.lem_depir_counts)
    {J jStar r level : ℕ} (hj : 1 ≤ jStar) (hStage : r * jStar < J) (hLevel : level < r) :
    let S : ℝ := TreeBuild.targetLength J jStar (level + 1)
    11 + 256 * (4 * (S + 1) + 1) ^ 4 ≤
      (2 : ℝ) ^ ((21 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1)) * (J : ℝ) ^ (2 * level + 3)) := by
  let S : ℝ := TreeBuild.targetLength J jStar (level + 1)
  let A := (2 : ℝ) ^ ((jStar + 1) * r + 1)
  let P := (J : ℝ) ^ (2 * level + 3)
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hP : 1 ≤ P := one_le_pow₀ hJ₁
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCount := ((hcounts J jStar r hj hStage).1 (level + 1) (Nat.succ_le_of_lt hLevel)).1
  have hCoef : (2 : ℝ) ^ ((jStar + 1) * (level + 1) + 1) ≤ A :=
    pow_le_pow_right₀ one_le_two (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hLevel)) _)
  have hLen : S ≤ (depirLevelBounds J jStar (level + 1)).targetLength := by
    dsimp only [S]
    exact_mod_cast (TreeBuild.level_lengths_le J jStar (level + 1)).1
  have hPow : S ≤ (2 : ℝ) ^ (A * P) := by
    apply hLen.trans
    apply (le_add_of_nonneg_left zero_le_one).trans
    apply (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).1
    apply hCount.trans
    rw [show 2 * (level + 1) + 1 = 2 * level + 3 by omega]
    exact mul_le_mul_of_nonneg_right hCoef (by positivity)
  change 11 + 256 * (4 * (S + 1) + 1) ^ 4 ≤ (2 : ℝ) ^ ((21 + 4 * A) * P)
  calc
    _ ≤ (2 : ℝ) ^ (21 + 4 * (A * P)) :=
      selector_product_budget_le_rpow (by dsimp only [S]; positivity)
        (mul_nonneg hA (zero_le_one.trans hP)) hPow
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith only [hP])

/-- The complete selector-product time fits the online and direct leaf budget. -/
theorem selector_product_time_le_at_depth (hcounts : Statements.lem_depir_counts)
    {J jStar r level factors : ℕ} (hj : 1 ≤ jStar) (hStage : r * jStar < J) (hLevel : level < r)
    (hFactors : factors ≤ lagrangeQueryCap (J - level * jStar) + 1) :
    let j := J - level * jStar
    let N := TreeBuild.targetLength J jStar level
    let cap := TreeBuild.selectorDegree jStar level * lagrangeQueryCap j
    (selectorProductTimeBound N cap factors (stageFieldDegree j) : ℝ) ≤
      (2 : ℝ) ^ ((21 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1)) * (J : ℝ) ^ (2 * level + 3)) := by
  have hMul := (Nat.mul_le_mul_right jStar hLevel.le).trans hStage.le
  have hTime := (selector_product_bounds_of_target_length_le hMul le_rfl hFactors).2.2
  refine le_trans ?_ (selector_product_budget_le_at_depth hcounts hj hStage hLevel)
  exact_mod_cast hTime

open Filter in
/-- The shared selector-product envelope fits below any positive power of the
database size at a sufficiently large input size. -/
theorem eventually_selector_product_budget_le (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : TreeBuild.Configuration jStar) (ht : 2 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
        let comm : ℝ := (TreeBuild.scheme cfg n t hn ht hJ).toPIRScheme.comm
        11 + 256 * (4 * (comm + 1) + 1) ^ 4 ≤ (n : ℝ) ^ δ := by
  let r := Nat.clog 2 (t + 1)
  let m := 2 * r + 1
  let A := DepirT.commCoefficient r jStar
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    DepirT.eventually_two_rpow_loglog_pow_le m (21 + 4 * A) hδ] with n hn₄ hsmall hn hJ
  let comm : ℝ := (TreeBuild.scheme cfg n t hn ht hJ).toPIRScheme.comm
  have hComm : comm ≤ (2 : ℝ) ^ (A * loglog n ^ m) := TreeBuild.scheme_comm_le hcounts cfg hn₄ ht hJ
  have hL : 1 ≤ loglog n := CodeCors.one_le_loglog hn₄
  have hLp : 1 ≤ loglog n ^ m := one_le_pow₀ hL
  have hA : 0 ≤ A := by unfold A DepirT.commCoefficient; positivity
  change 11 + 256 * (4 * (comm + 1) + 1) ^ 4 ≤ (n : ℝ) ^ δ
  calc
    _ ≤ (2 : ℝ) ^ (21 + 4 * (A * loglog n ^ m)) :=
      selector_product_budget_le_rpow (by dsimp only [comm]; positivity)
        (mul_nonneg hA (zero_le_one.trans hLp)) hComm
    _ ≤ (2 : ℝ) ^ ((21 + 4 * A) * loglog n ^ m) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith only [hLp])
    _ ≤ _ := hsmall

end DesignPIR.Lib.TreeServers
