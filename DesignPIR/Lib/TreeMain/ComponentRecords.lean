import DesignPIR.Defs.TimeTables

/-! Follow the single ancestor path specified by a component of the masked tree. -/

namespace DesignPIR.Lib.TreeMain

/-- The child record for one fixed path label and a parent record. -/
def componentChildWord {Alphabet : Type} {j jStar : ℕ} (diamond : Alphabet)
    (labels : TruncationLabels j jStar) (η : Fin labels.count)
    (z : Fin (lagrangeWidth j) → Alphabet) :
    Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet :=
  fun p => if hp : p.val < truncationBlocks j jStar then
    z ∘ (labels.path η).terminalEmbedding ⟨p.val, hp⟩
  else fun _ => diamond

open Classical in
/-- Scan the records in increasing database order, retaining only the records that
match the component's fixed shared word at each level. -/
noncomputable def componentRecords {n J jStar : ℕ} :
    {j e : ℕ} → {Alphabet X I O : Type} → {D : ℕ} →
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} → {diamond : Alphabet} →
    TreeArrayPath n J jStar j e task diamond → Bits n → I →
      List (Fin (lagrangeWidth j) → Alphabet)
  | _, _, _, _, _, _, _, _, _, .root record _ _, db, _ =>
    (List.finRange n).filterMap fun i => if db i = 1 then some (record i) else none
  | _, _, _, _, _, _, _, _, _,
      @TreeArrayPath.child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ diamond parent _ stage _ _ _ _,
      db, κ =>
    (componentRecords parent db κ.1).filterMap fun z =>
      if (fun i : (stage.labels.path κ.2.1).sharedPositions => z i) = κ.2.2 then
        some (componentChildWord diamond stage.labels κ.2.1 z)
      else none

private theorem filterMap_only_at {α β : Type} [DecidableEq α] (l : List α)
    (hl : l.Nodup) {a : α} (ha : a ∈ l) (v : Option β) :
    l.filterMap (fun b => if b = a then v else none) = v.toList := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hnotmem, hnodup⟩ := List.nodup_cons.1 hl
    by_cases he : b = a
    · subst b
      have htail : l.filterMap (fun b => if b = a then v else none) = [] :=
        by
          apply List.filterMap_eq_nil_iff.2
          intro b hb
          simp [show b ≠ a from fun he => hnotmem (he ▸ hb)]
      cases v <;> simp [htail]
    · rw [List.filterMap_cons, ite_eq_right he]
      exact ih hnodup ((List.mem_cons.1 ha).resolve_left (Ne.symm he))

open Classical in
private theorem filter_component_of_childList {I Alphabet : Type} {j jStar : ℕ}
    (diamond : Alphabet) (labels : TruncationLabels j jStar)
    (parent : List (I × (Fin (lagrangeWidth j) → Alphabet))) (κ : I)
    (η : Fin labels.count) (γ : (labels.path η).sharedPositions → Alphabet) :
    (treeArrayChildList diamond labels parent).filterMap
        (fun x => if x.1 = (κ, ⟨η, γ⟩) then some x.2 else none) =
      (parent.filterMap (fun x => if x.1 = κ then some x.2 else none)).filterMap
        (fun z => if (fun i : (labels.path η).sharedPositions => z i) = γ then
          some (componentChildWord diamond labels η z) else none) := by
  rw [treeArrayChildList, List.filterMap_flatMap, List.filterMap_filterMap]
  conv_rhs => rw [List.filterMap_eq_flatMap_toList]
  refine congrArg (fun f => parent.flatMap f) ?_
  funext x
  obtain ⟨κ', z⟩ := x
  dsimp only
  rw [List.filterMap_map]
  by_cases hκ : κ' = κ
  · subst κ'
    rw [ite_eq_left rfl]
    simp only [Option.bind]
    have hfun :
        (fun η' : Fin labels.count =>
          if (κ, (⟨η', fun i => z i⟩ : TabulationPair Alphabet labels)) = (κ, ⟨η, γ⟩) then
            some (componentChildWord diamond labels η' z) else none) =
        (fun η' : Fin labels.count => if η' = η then
          (if (fun i : (labels.path η).sharedPositions => z i) = γ then
            some (componentChildWord diamond labels η z) else none) else none) := by
      funext η'
      by_cases hη : η' = η
      · subst η'
        simp
      · have hne : (κ, (⟨η', fun i => z i⟩ : TabulationPair Alphabet labels)) ≠
            (κ, ⟨η, γ⟩) := fun h => hη (congrArg (fun p => p.2.1) h)
        simp only [ite_eq_right hη, ite_eq_right hne]
    change (List.finRange labels.count).filterMap (fun η' =>
      if (κ, (⟨η', fun i => z i⟩ : TabulationPair Alphabet labels)) = (κ, ⟨η, γ⟩) then
        some (componentChildWord diamond labels η' z) else none) = _
    rw [hfun]
    exact filterMap_only_at _ (List.nodup_finRange _) (List.mem_finRange η) _
  · rw [ite_eq_right hκ]
    change _ = []
    apply List.filterMap_eq_nil_iff.2
    intro η' _
    change (if (κ', (⟨η', fun i => z i⟩ : TabulationPair Alphabet labels)) = (κ, ⟨η, γ⟩)
      then some (componentChildWord diamond labels η' z) else none) = none
    exact ite_eq_right (fun h => hκ (congrArg Prod.fst h))

open Classical in
/-- Filtering all occurrences to a component gives exactly the records obtained by
following the labels and shared words of that component alone. -/
theorem componentRecords_eq_filterMap_entries {n J jStar j e : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (db : Bits n) (κ : I) :
    componentRecords path db κ =
      (path.entries db).filterMap (fun x => if x.1 = κ then some x.2 else none) := by
  induction path with
  | root record task harray =>
    cases κ
    rw [componentRecords, TreeArrayPath.entries, treeArrayRootList, List.filterMap_filterMap]
    refine congrArg (fun f => (List.finRange n).filterMap f) ?_
    funext i
    by_cases h : db i = 1 <;> simp [h]
  | child parent _ stage _ _ _ _ ih =>
    obtain ⟨κ, η, γ⟩ := κ
    rw [componentRecords, ih, TreeArrayPath.entries]
    convert (filter_component_of_childList _ stage.labels (parent.entries db) κ η γ).symm using 3

end DesignPIR.Lib.TreeMain
