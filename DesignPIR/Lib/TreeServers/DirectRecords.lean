import DesignPIR.Lib.TreeServers.LeafAnswer
import DesignPIR.Lib.TreeServers.SharedEncoding
import DesignPIR.Lib.TreeServers.RecordForward
import DesignPIR.Lib.TreeMain.ComponentRecords

/-! A direct probe takes one contribution from each original database index. -/

namespace DesignPIR.Lib.TreeServers

open Finset Cslib.WordRAM

/-- One forward machine step retains exactly the compatible records and returns the
canonical encoding of their padded child records. -/
theorem record_forward_code_exec_component {Alphabet : Type} {j jStar m W L geom : ℕ}
    {labels : TruncationLabels j jStar} {x : Data 24}
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (hzero : (letter diamond).val = 0)
    (p : TabulationPair Alphabet labels) (z : Fin (lagrangeWidth j) → Alphabet)
    (positions : ℕ → ℕ)
    (hpositions : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) =
        ((labels.path p.1).terminalEmbedding ν i).val)
    (call : RecordForwardCall W L (recordCode letter z).val
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val
      (lagrangeWidth j) m geom (truncationBlocks j jStar * lagrangeWidth jStar) positions x) :
    ∃ y, ExecBounded W L recordForwardCode x y
        (17 * lagrangeWidth j + 11 * (truncationBlocks j jStar * lagrangeWidth jStar) + 20) ∧
      y.regs 5 < 2 ∧
      (y.regs 5 = 1 ↔ (fun i : (labels.path p.1).sharedPositions => z i) = p.2) ∧
      (y.regs 5 = 1 → y.regs 0 = (recordCode (TreeBuild.childLetterCoord letter)
        (TreeMain.componentChildWord diamond labels p.1 z)).val) ∧ y.mem = x.mem := by
  obtain ⟨y, he, hbit, hagree, hproj, hm⟩ := record_forward_code_execBounded call
  refine ⟨y, he, hbit, hagree.trans (record_shared_matches_code_iff ..), ?_, hm⟩
  intro hy
  have hzero' : (TreeBuild.childLetterCoord letter (fun _ => diamond) :
      Fin (2 ^ (m * lagrangeWidth jStar))).val = 0 := by
    simp only [TreeBuild.childLetterCoord_val, hzero, zero_mul, sum_const_zero]
  have hd : truncationBlocks j jStar ≤ lagrangeWidth (j - jStar) := by
    have hp := Nat.two_pow_pos (j - jStar)
    simp only [truncationBlocks, lagrangeWidth, pow_succ]
    omega
  have hchild := project_record_eq_terminal_words (jStar := jStar) letter z
    (fun ν i => (labels.path p.1).terminalEmbedding ν i) positions hpositions
  rw [hproj hy, hchild]
  exact (record_code_pad (TreeBuild.childLetterCoord letter) _
    hzero' (fun ν i => z ((labels.path p.1).terminalEmbedding ν i)) hd).symm

open Classical in
/-- Follow one original database record through the component's fixed ancestor path. -/
noncomputable def componentRecordAt {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → I → Fin n →
      Option (Fin (lagrangeWidth j) → Alphabet)
  | _, _, _, _, _, _, _, _, _, .root record _ _, _, i => some (record i)
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ diamond parent _ stage _ _ _ _, κ, i => do
    let z ← componentRecordAt parent κ.1 i
    if (fun p : (stage.labels.path κ.2.1).sharedPositions => z p) = κ.2.2 then
      some (TreeMain.componentChildWord diamond stage.labels κ.2.1 z)
    else none

open Classical in
/-- The component traversal can advance each original record on its own. -/
theorem component_records_eq_filterMap_indices {n J jStar j e : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (db : Bits n) (κ : I) :
    TreeMain.componentRecords path db κ =
      (List.finRange n).filterMap (fun i => if db i = 1 then componentRecordAt path κ i else none) := by
  induction path with
  | root =>
    cases κ
    rfl
  | child parent _ stage _ _ _ _ ih =>
    rw [TreeMain.componentRecords, ih, List.filterMap_filterMap]
    apply congrArg (fun f => (List.finRange n).filterMap f)
    funext i
    by_cases h : db i = 1 <;> simp [componentRecordAt, h]

private theorem sum_filterMap_values {α β : Type} (l : List α) (f : α → Option β) (g : β → F2) :
    ((l.filterMap f).map g).sum = (l.map fun i => (f i).elim 0 g).sum := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    cases h : f v <;> simp [h, ih]

open Classical in
private theorem sum_component_values {I Z : Type} (entries : List (I × Z)) (κ : I) (weight : Z → F2) :
    (entries.map fun p => if p.1 = κ then weight p.2 else 0).sum =
      ((entries.filterMap fun p => if p.1 = κ then some p.2 else none).map weight).sum := by
  rw [sum_filterMap_values]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  split <;> rfl

open Classical in
/-- The bit contributed by one original record, once its database bit is known to be one. -/
noncomputable def directRecordContribution {n J jStar j e : ℕ} {Alphabet X I O : Type}
    [Fintype Alphabet] {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D}
    {diamond : Alphabet} (path : TreeArrayPath n J jStar j e task diamond)
    {labels : TruncationLabels j jStar} (summaries : BlockSummaryFamily Alphabet labels)
    (κ : I) (a : TabulationAddress Alphabet labels) (i : Fin n) : F2 :=
  (componentRecordAt path κ i).elim 0 fun z =>
    if (fun p : (labels.path a.1.1).sharedPositions => z p) = a.1.2 then
      ∏ ν, (summaries a.1 ν).evaluate (a.2 ν) (z ∘ (labels.path a.1.1).terminalEmbedding ν)
    else 0

open Classical in
/-- The fixed-component direct probe is precisely the checksum of the original packed DB
scan with the indicated record-contribution function. -/
theorem direct_probe_eq_sum_record_contributions {n J jStar j e : ℕ} {Alphabet X I O : Type}
    [Fintype Alphabet] {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D}
    {diamond : Alphabet} (path : TreeArrayPath n J jStar j e task diamond)
    {labels : TruncationLabels j jStar} (summaries : BlockSummaryFamily Alphabet labels)
    (db : Bits n) (κ : I) (a : TabulationAddress Alphabet labels) :
    directProbe task path summaries db κ a =
      ∑ i : Fin n, if db i = 1 then directRecordContribution path summaries κ a i else 0 := by
  let weight := fun z : Fin (lagrangeWidth j) → Alphabet =>
    if (fun p : (labels.path a.1.1).sharedPositions => z p) = a.1.2 then
      ∏ ν, (summaries a.1 ν).evaluate (a.2 ν) (z ∘ (labels.path a.1.1).terminalEmbedding ν)
    else (0 : F2)
  unfold directProbe
  rw [fold_tree_arrays_eq_foldl_entries]
  have hfold : (path.entries db).foldl (fun acc (κ', z) => acc +
      if κ' = κ ∧ (fun p : (labels.path a.1.1).sharedPositions => z p) = a.1.2 then
        ∏ ν, (summaries a.1 ν).evaluate (a.2 ν) (z ∘ (labels.path a.1.1).terminalEmbedding ν)
      else 0) 0 =
      ((path.entries db).map fun p => if p.1 = κ then weight p.2 else 0).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
    congr 1
    funext acc p
    obtain ⟨k, z⟩ := p
    by_cases h : k = κ <;> simp [weight, h]
  rw [hfold, sum_component_values, ← TreeMain.componentRecords_eq_filterMap_entries,
    component_records_eq_filterMap_indices, sum_filterMap_values]
  have heq (i : Fin n) :
      (if db i = 1 then componentRecordAt path κ i else none).elim 0 weight =
        if db i = 1 then directRecordContribution path summaries κ a i else 0 := by
    by_cases h : db i = 1 <;> simp [h, weight, directRecordContribution]
  simp only [heq]
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

end DesignPIR.Lib.TreeServers
