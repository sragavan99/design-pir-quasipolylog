import DesignPIR.Lib.TreeBuild.Leaf
import DesignPIR.Lib.TreeServers.Occurrences
import DesignPIR.Lib.TreeServers.Tabulation

/-! The weighted sum of leaf probes, evaluated over the padded component order. -/

namespace DesignPIR.Lib.TreeServers

open TreeBuild Finset

variable {n J j jStar e D q a c : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
  [Fintype I] [DecidableEq X]

open Classical in
/-- The contribution from a padded component slot, with zero for each unused slot. -/
noncomputable def componentContribution
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (probe : I × TabulationPair Alphabet stage.labels → F2) (slot : Fin c) : Bits a :=
  fun i => if h : slot ∈ Set.range layout.componentCoord then
    let component := h.choose
    let (o, s) := layout.answerCoord.symm i
    task.decodingCoefficient hD diamond o component.1
      (tabulationCoordinate stage.valid.labels_valid component.2) s.val * probe component
  else 0

open Classical in
/-- At a used slot the accumulator takes that component's weight times its probe. -/
theorem component_contribution_apply
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (probe : I × TabulationPair Alphabet stage.labels → F2)
    (i : I × TabulationPair Alphabet stage.labels) (o : O) (s : MaskCoordinate X e j) :
    componentContribution task hD diamond stage layout probe (layout.componentCoord i)
      (layout.answerCoord (o, s)) =
    task.decodingCoefficient hD diamond o i.1
      (tabulationCoordinate stage.valid.labels_valid i.2) s.val * probe i := by
  have h : layout.componentCoord i ∈ Set.range layout.componentCoord := ⟨i, rfl⟩
  have hi : h.choose = i := layout.componentCoord.injective h.choose_spec
  rw [componentContribution, dite_eq_left h, hi, Equiv.symm_apply_apply]

open Classical in
/-- Both leaf programs can sum contributions in padded component order. Online, each
used contribution reads the stored probe from its summary address. -/
theorem leaf_answer_eq_sum_components [Fintype X]
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (stored : Bits (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (query : Bits q) (i : Fin a) :
    leafAnswer task hD diamond stage summaries layout stored query i =
      ∑ slot : Fin c, componentContribution task hD diamond stage layout
        (fun p => stored (leafReadAddress task hD diamond stage summaries layout query p.1 p.2)) slot i := by
  classical
  let probe := fun p : I × TabulationPair Alphabet stage.labels =>
    stored (leafReadAddress task hD diamond stage summaries layout query p.1 p.2)
  let contrib := fun slot => componentContribution task hD diamond stage layout probe slot
  have hi : i = layout.answerCoord (layout.answerCoord.symm i) := (layout.answerCoord.apply_symm_apply i).symm
  rw [hi]
  obtain ⟨o, s⟩ := layout.answerCoord.symm i
  rw [leafAnswer_apply]
  let value := fun p : I × TabulationPair Alphabet stage.labels =>
    task.decodingCoefficient hD diamond o p.1 (tabulationCoordinate stage.valid.labels_valid p.2) s.val * probe p
  change (∑ κ, ∑ p, value (κ, p)) = ∑ slot, contrib slot (layout.answerCoord (o, s))
  rw [← Fintype.sum_prod_type value]
  rw [← sum_subset (f := fun slot => contrib slot (layout.answerCoord (o, s)))
    (subset_univ (univ.map layout.componentCoord))]
  · rw [sum_map]
    refine sum_congr rfl fun p _ => ?_
    exact (component_contribution_apply task hD diamond stage layout probe p o s).symm
  · intro slot _ hslot
    have h : slot ∉ Set.range layout.componentCoord := by
      simpa only [mem_map, mem_univ, true_and, Set.mem_range] using hslot
    change componentContribution task hD diamond stage layout probe slot _ = 0
    unfold componentContribution
    rw [dite_eq_right h]

omit [Fintype I] [DecidableEq X] in
open Classical in
/-- The leaf's regional output at the address corresponding to a given summary tuple
is exactly the packed tabulation routine's semantic result at that tuple. -/
theorem leaf_prep_eq_tabulate_result
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : Bits n)
    (κ : I) (p : TabulationPair Alphabet stage.labels) {q' : ℕ}
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q')
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) :
    leafPrep task hD diamond stage summaries layout db
      (finProdFinEquiv (layout.componentCoord (κ, p), leafSummaryTupleCode h)) =
      tabulateResult (regionTables summaries p (padArray hD diamond (task.arrays db κ))
        letter leafSummaryCode) (regionIndex leafSummaryCode h) := by
  rw [leafPrep_region_apply, Equiv.symm_apply_apply, tabulate_result_eq_tabulated_database]

open Classical in
/-- The direct server's probe is obtained by streaming the occurrences of its parent task. -/
noncomputable def directProbe (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    {diamond : Alphabet} (path : TreeArrayPath n J jStar j e task diamond)
    {labels : TruncationLabels j jStar} (summaries : BlockSummaryFamily Alphabet labels)
    (db : Bits n) (κ : I) (addr : TabulationAddress Alphabet labels) : F2 :=
  foldTreeArrays path db 0 fun acc (κ', z) => acc +
    if κ' = κ ∧ (fun i : (labels.path addr.1.1).sharedPositions => z i) = addr.1.2 then
      ∏ ν, (summaries addr.1 ν).evaluate (addr.2 ν) (z ∘ (labels.path addr.1.1).terminalEmbedding ν)
    else 0

open Classical in
/-- Substituting direct occurrence accumulation for stored reads leaves the same leaf answer. -/
theorem leaf_answer_eq_sum_direct_probes [Fintype X] (harrays : Statements.lem_tree_arrays)
    (task : PolynomialSelectorTask (Bits n) Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : Bits n) (query : Bits q) (i : Fin a) :
    leafAnswer task hD diamond stage summaries layout
        (leafPrep task hD diamond stage summaries layout db) query i =
      ∑ slot : Fin c, componentContribution task hD diamond stage layout
        (fun p => directProbe task path summaries db p.1
          (tabulationReadAddress summaries
            (task.maskedTable hD diamond (lagrangeQueryDictionary j) p.1
              (fun s => query (layout.queryCoord s))) p.2)) slot i := by
  rw [leaf_answer_eq_sum_components]
  have hprobe (p : I × TabulationPair Alphabet stage.labels) :
      leafPrep task hD diamond stage summaries layout db
        (leafReadAddress task hD diamond stage summaries layout query p.1 p.2) =
      directProbe task path summaries db p.1
        (tabulationReadAddress summaries
          (task.maskedTable hD diamond (lagrangeQueryDictionary j) p.1
            (fun s => query (layout.queryCoord s))) p.2) := by
    rw [leafReadAddress, leafPrep_apply, tabulated_database_eq_fold_tree_arrays harrays path hD]
    rfl
  simp only [hprobe]

end DesignPIR.Lib.TreeServers
