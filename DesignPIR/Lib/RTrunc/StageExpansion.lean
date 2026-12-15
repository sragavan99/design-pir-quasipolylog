import DesignPIR.Lib.RTrunc.Common
import DesignPIR.Lib.RTrunc.StagePrefixes

/-! # The full expansion through one chosen-tower stage -/

namespace DesignPIR.Lib.RTrunc

open Finset TruncStages

noncomputable section

private theorem stageExpansion_valid_of_trace
    (htower : Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
    (choices : LagrangeFieldChoices)
    {j : ℕ} {data : StageExpansionData j} {trace : StageExpansionTrace data}
    (ht : trace.ValidWith choices) : data.ValidWith choices := by
  classical
  let T := ValidPrefix j trace.lowerings (Nat.le_refl j)
  let e : Fin data.count ≃ T := trace.label.trans (fullPrefixEquiv trace.lowerings).symm
  have hL (i : Fin j) : (trace.lowerings i).ValidWith choices (loweringSize j i.val) := (ht.1 i).1
  have hpivot (β) : data.pivot β = (e β).1.pivot := (ht.2 β).1
  have hchild (β) : data.childAnswerSet β = (e β).1.childAnswerSet := (ht.2 β).2.1
  have hanswer (β) : data.answerSet β = (e β).1.answer := (ht.2 β).2.2.1
  have hlifted (β) : data.liftedAnswerSet β = (e β).1.liftedAnswer :=
    congrArg₂ (lagrangeLiftedAnswerSet j) (hpivot β) (hchild β)
  have hweight (β) : data.weight β = (e β).1.weight := by
    rw [(ht.2 β).2.2.2.1, TracePrefix.weight]
    apply prod_congr rfl
    intro k _
    have hc : (e β).1.choice k = (trace.label β).1.choice k := rfl
    rw [hc]
    rcases hk : (trace.label β).1.choice k with _ | ⟨s, x⟩ <;> rfl
  have hmap (β) : data.entryMap β = (e β).1.entryMap := by
    rw [(ht.2 β).2.2.2.2, TracePrefix.entryMap]
    congr 1
    apply congrArg List.ofFn
    funext k
    have hc : (e β).1.choice k = (trace.label β).1.choice k := rfl
    rw [hc]
    rcases hk : (trace.label β).1.choice k with _ | ⟨s, x⟩ <;> rfl
  have hsize : loweringSize j j = j + 1 := by unfold loweringSize; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using (Fintype.card_congr e).le.trans
      (card_valid_full_prefix_le hdict hL)
  · intro β side
    rw [hchild]
    exact (e β).2.1 side
  · intro β
    have h := (e β).1.answer_card_le (e β).2
    rw [hsize] at h
    simpa only [hanswer] using h
  · intro β
    rw [hanswer, hlifted]
    exact (e β).1.current_subset_lifted (e β).2 _
  · intro β u
    rw [hlifted]
    simpa only [hmap] using prefixCoordinateSupport hL (e β) u
  · intro b y
    rw [tracePrefix_expands_tower htower hcube choices trace.lowerings hL, sum_filter, sum_filter]
    refine (Fintype.sum_equiv e _ _ fun β => ?_).symm
    simp only [hpivot, hchild, hanswer, hweight, hmap, prefixSummand]

private theorem stageLowering_size_range {j : ℕ} (k : Fin j) :
    2 ≤ j + 1 ∧ (j + 1) + 1 ≤ loweringSize j k.val ∧ loweringSize j k.val ≤ 2 * (j + 1) - 1 := by
  have := k.isLt
  unfold loweringSize
  omega

theorem stage_expansion
    (htower : Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    (hlowering : Statements.lem_lowering_interp)
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k) :
    Statements.lem_stage_expansion := by
  classical
  intro choices j
  suffices h : ∀ ξ : NodeChoice, ξ.ValidStageLowerings j →
      ∃ (data : StageExpansionData j) (trace : StageExpansionTrace data),
        data.ValidWith choices ∧ trace.ValidWith choices ∧ trace.UsesNodes ξ by
    obtain ⟨data, trace, hd, ht, _⟩ :=
      h _ (validStageLowerings_of_valid Summaries.canonicalNodeChoice_valid j)
    exact ⟨⟨data, trace, hd, ht⟩, h, fun _ _ ht =>
      stageExpansion_valid_of_trace htower hcube hdict choices ht⟩
  intro ξ hξ
  have hL (k : Fin j) : ∃ L : LoweringInterpolationData (j + 1),
      L.nodes = ξ.lowering (j + 1) (loweringSize j k.val) ∧
        L.ValidWith choices (loweringSize j k.val) ∧ L.FollowsFormulaWith choices (loweringSize j k.val) := by
    obtain ⟨hj, hlow, hhigh⟩ := stageLowering_size_range k
    exact (hlowering choices (j + 1) (loweringSize j k.val) hj hlow hhigh).2.1 _ (hξ k)
  choose lowerings hnodes hvalid hformula using hL
  let T := ValidPrefix j lowerings (Nat.le_refl j)
  let key := (Fintype.equivFin T).symm
  let data : StageExpansionData j :=
    ⟨Fintype.card T, fun β => (key β).1.pivot, fun β => (key β).1.childAnswerSet,
      fun β => (key β).1.answer, fun β => (key β).1.weight, fun β => (key β).1.entryMap⟩
  let trace : StageExpansionTrace data := ⟨lowerings, key.trans (fullPrefixEquiv lowerings)⟩
  have ht : trace.ValidWith choices := by
    refine ⟨fun k => ⟨hvalid k, hformula k⟩, fun β => ⟨rfl, rfl, rfl, ?_, ?_⟩⟩
    · change (key β).1.weight = _
      unfold TracePrefix.weight
      apply prod_congr rfl
      intro k _
      have hc : (key β).1.choice k = (trace.label β).1.choice k := rfl
      rw [hc]
      rcases hk : (trace.label β).1.choice k with _ | ⟨s, x⟩ <;> rfl
    · change (key β).1.entryMap = _
      unfold TracePrefix.entryMap
      congr 1
      apply congrArg List.ofFn
      funext k
      have hc : (key β).1.choice k = (trace.label β).1.choice k := rfl
      rw [hc]
      rcases hk : (trace.label β).1.choice k with _ | ⟨s, x⟩ <;> rfl
  exact ⟨data, trace, stageExpansion_valid_of_trace htower hcube hdict choices ht, ht, hnodes⟩

end

end DesignPIR.Lib.RTrunc
