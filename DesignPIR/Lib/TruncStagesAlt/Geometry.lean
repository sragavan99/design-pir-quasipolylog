import DesignPIR.Lib.TruncStagesAlt.Trace

/-! # The positions and coordinate support of a truncation trace -/

namespace DesignPIR.Lib.TruncStagesAlt

open Finset

noncomputable section

variable {jStar d : ℕ} (stage : TruncationStage (jStar + d))
  (earlier : TruncationStages jStar d) (ρ : Fin stage.childLabels.count)
  (left right : TruncationTrace jStar d earlier) (i : Fin (2 ^ d))

theorem terminalGeometry_left :
    TruncationTrace.terminalGeometry (d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inl i)) =
      ((TruncationTrace.terminalGeometry d left i).1,
        lagrangeChildMap (jStar + d) (stage.expansion.pivot (stage.childLabels.parent ρ)) false ∘
          (TruncationTrace.terminalGeometry d left i).2) := by
  simp only [TruncationTrace.terminalGeometry, splitTerminalIndex_left, Bool.false_eq_true, ite_false]

theorem terminalGeometry_right :
    TruncationTrace.terminalGeometry (d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inr i)) =
      ((TruncationTrace.terminalGeometry d right i).1,
        lagrangeChildMap (jStar + d) (stage.expansion.pivot (stage.childLabels.parent ρ)) true ∘
          (TruncationTrace.terminalGeometry d right i).2) := by
  simp only [TruncationTrace.terminalGeometry, splitTerminalIndex_right, ite_true]

theorem terminalFactors_left :
    TruncationTrace.terminalFactors (d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inl i)) =
      ((TruncationTrace.terminalFactors d left i).1 ∘ stage.childTrace.childFunctional ρ false,
       (TruncationTrace.terminalFactors d left i).2 ∘ stage.childTrace.childEntries ρ false) := by
  simp only [TruncationTrace.terminalFactors, splitTerminalIndex_left, Bool.false_eq_true, ite_false]

theorem terminalFactors_right :
    TruncationTrace.terminalFactors (d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inr i)) =
      ((TruncationTrace.terminalFactors d right i).1 ∘ stage.childTrace.childFunctional ρ true,
       (TruncationTrace.terminalFactors d right i).2 ∘ stage.childTrace.childEntries ρ true) := by
  simp only [TruncationTrace.terminalFactors, splitTerminalIndex_right, ite_true]

theorem terminalGeometry_injective {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d} (t : TruncationTrace jStar d stages) ν,
      Function.Injective (TruncationTrace.terminalGeometry d t ν).2 := by
  intro d
  induction d with
  | zero =>
    intro stages t ν
    exact Function.injective_id
  | succ d ih =>
    rintro ⟨stage, earlier⟩ ⟨ρ, left, right⟩ ν
    obtain ⟨i | i, rfl⟩ := (terminalSumEquiv d).symm.surjective ν
    · rw [terminalGeometry_left]
      exact (lagrangeChildMap_injective _ _ _).comp (ih left i)
    · rw [terminalGeometry_right]
      exact (lagrangeChildMap_injective _ _ _).comp (ih right i)

def traceBlock {jStar d : ℕ} {stages : TruncationStages jStar d}
    (t : TruncationTrace jStar d stages) (ν : Fin (2 ^ d)) :
    Finset (Fin (lagrangeWidth (jStar + d))) :=
  univ.image (TruncationTrace.terminalGeometry d t ν).2

theorem traceBlock_left :
    traceBlock (jStar := jStar) (d := d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inl i)) =
      (traceBlock left i).image
        (lagrangeChildMap (jStar + d) (stage.expansion.pivot (stage.childLabels.parent ρ)) false) := by
  simp only [traceBlock, terminalGeometry_left stage earlier ρ left right i, image_image]

theorem traceBlock_right :
    traceBlock (jStar := jStar) (d := d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inr i)) =
      (traceBlock right i).image
        (lagrangeChildMap (jStar + d) (stage.expansion.pivot (stage.childLabels.parent ρ)) true) := by
  simp only [traceBlock, terminalGeometry_right stage earlier ρ left right i, image_image]

theorem traceBlock_disjoint {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d} (t : TruncationTrace jStar d stages)
      (ν ν' : Fin (2 ^ d)), ν ≠ ν' → Disjoint (traceBlock t ν) (traceBlock t ν') := by
  intro d
  induction d with
  | zero =>
    intro stages t ν ν' h
    exact (h ((Fin.subsingleton_iff_le_one.mpr (by simp)) |>.elim ν ν')).elim
  | succ d ih =>
    rintro ⟨stage, earlier⟩ ⟨ρ, left, right⟩ ν ν' h
    obtain ⟨i | i, rfl⟩ := (terminalSumEquiv d).symm.surjective ν
    all_goals obtain ⟨i' | i', rfl⟩ := (terminalSumEquiv d).symm.surjective ν'
    · rw [traceBlock_left, traceBlock_left]
      exact (Finset.disjoint_image (lagrangeChildMap_injective _ _ _)).2
        (ih left i i' (fun he => h (by rw [he])))
    · rw [traceBlock_left, traceBlock_right]
      exact (lagrangeChildMaps_disjoint _ _).mono (image_subset_image (subset_univ _))
        (image_subset_image (subset_univ _))
    · rw [traceBlock_right, traceBlock_left]
      exact (lagrangeChildMaps_disjoint _ _).symm.mono (image_subset_image (subset_univ _))
        (image_subset_image (subset_univ _))
    · rw [traceBlock_right, traceBlock_right]
      exact (Finset.disjoint_image (lagrangeChildMap_injective _ _ _)).2
        (ih right i i' (fun he => h (by rw [he])))

theorem traceBlock_cover {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d} (t : TruncationTrace jStar d stages)
      (x : Fin (lagrangeWidth (jStar + d))),
      x ∈ TruncationTrace.sharedPositions d t ∨ ∃ ν, x ∈ traceBlock t ν := by
  intro d
  induction d with
  | zero =>
    intro stages t x
    exact Or.inr ⟨0, mem_image_of_mem _ (mem_univ x)⟩
  | succ d ih =>
    rintro ⟨stage, earlier⟩ ⟨ρ, left, right⟩ x
    let β := stage.childLabels.parent ρ
    let p := stage.expansion.pivot β
    rcases lagrangeChildMaps_cover (jStar + d) p x with rfl | hx | hx
    · exact Or.inl (mem_union_left _ (mem_union_left _ (pivot_mem_liftedAnswerSet _ _)))
    · obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      rcases ih left u with hu | ⟨ν, hν⟩
      · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu)))
      · refine Or.inr ⟨(terminalSumEquiv d).symm (Sum.inl ν), ?_⟩
        rw [traceBlock_left]
        exact mem_image_of_mem _ hν
    · obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      rcases ih right u with hu | ⟨ν, hν⟩
      · exact Or.inl (mem_union_right _ (mem_image_of_mem _ hu))
      · refine Or.inr ⟨(terminalSumEquiv d).symm (Sum.inr ν), ?_⟩
        rw [traceBlock_right]
        exact mem_image_of_mem _ hν

theorem sharedPositions_card_le {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d}, TruncationStages.Valid d stages →
      ∀ t : TruncationTrace jStar d stages,
        (TruncationTrace.sharedPositions d t).card + (2 * (jStar + d) + 3) ≤
          (2 * jStar + 3) * 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro stages hs t
    simp [TruncationTrace.sharedPositions]
  | succ d ih =>
    rintro ⟨stage, earlier⟩ hs ⟨ρ, left, right⟩
    let β := stage.childLabels.parent ρ
    let p := stage.expansion.pivot β
    let a := stage.expansion.liftedAnswerSet β
    let l := (TruncationTrace.sharedPositions d left).image (lagrangeChildMap (jStar + d) p false)
    let r := (TruncationTrace.sharedPositions d right).image (lagrangeChildMap (jStar + d) p true)
    have ha : a.card ≤ 2 * (jStar + d) + 1 := liftedAnswerSet_card_le hs.1 β
    have hl := le_trans (Nat.add_le_add_right (card_image_le (f := lagrangeChildMap
      (jStar + d) p false) (s := TruncationTrace.sharedPositions d left)) (2 * (jStar + d) + 3))
      (ih hs.2.2.2 left)
    have hr := le_trans (Nat.add_le_add_right (card_image_le (f := lagrangeChildMap
      (jStar + d) p true) (s := TruncationTrace.sharedPositions d right)) (2 * (jStar + d) + 3))
      (ih hs.2.2.2 right)
    have hUnion := (card_union_le (a ∪ l) r).trans (Nat.add_le_add_right (card_union_le a l) _)
    have hPower : (2 * jStar + 3) * 2 ^ (d + 1) =
        (2 * jStar + 3) * 2 ^ d + (2 * jStar + 3) * 2 ^ d := by rw [pow_succ]; ring
    change (a ∪ l ∪ r).card + (2 * (jStar + (d + 1)) + 3) ≤ _
    change l.card + _ ≤ _ at hl
    change r.card + _ ≤ _ at hr
    rw [hPower]
    omega

theorem terminalFactors_linear {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d} (t : TruncationTrace jStar d stages) ν,
      ∃ M : StageEntries (jStar + d) →ₗ[F2] StageEntries jStar,
        ∀ y, M y = (TruncationTrace.terminalFactors d t ν).2 y := by
  intro d
  induction d with
  | zero =>
    intro stages t ν
    exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ d ih =>
    rintro ⟨stage, earlier⟩ ⟨ρ, left, right⟩ ν
    obtain ⟨i | i, rfl⟩ := (terminalSumEquiv d).symm.surjective ν
    · obtain ⟨M, hM⟩ := ih left i
      refine ⟨M.comp (childEntryMap stage.childTrace ρ false), fun y => ?_⟩
      rw [LinearMap.comp_apply, childEntryMap_apply, hM, terminalFactors_left]
      rfl
    · obtain ⟨M, hM⟩ := ih right i
      refine ⟨M.comp (childEntryMap stage.childTrace ρ true), fun y => ?_⟩
      rw [LinearMap.comp_apply, childEntryMap_apply, hM, terminalFactors_right]
      rfl

theorem childEntries_support {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels) (hs : stage.Valid)
    (ρ : Fin labels.count) (c : Bool) (u : Finset (Fin (lagrangeWidth j))) :
    EntryVector.DependsOn (fun y => trace.childEntries ρ c y u)
      (extendedEntryIndices (u.image (lagrangeChildMap j (stage.pivot (labels.parent ρ)) c))
        (stage.liftedAnswerSet (labels.parent ρ))) := by
  intro y z h
  have he := hs.coordinate_support (labels.parent ρ)
    (u.image (lagrangeChildMap j (stage.pivot (labels.parent ρ)) c)) y z h
  let x : StageField j := if c then (trace.label ρ).2.2.2.val else (trace.label ρ).2.2.1.val
  exact congrArg (evaluatePowerBasis (stageFieldBasis (j + 1)) x) he

private theorem extendedEntryIndices_mono {X : Type} [DecidableEq X] {u a b : Finset X}
    (h : a ⊆ b) : extendedEntryIndices u a ⊆ extendedEntryIndices u b :=
  image_subset_image (powerset_mono.mpr h)

theorem terminalFactors_support {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d}, TruncationStages.Valid d stages →
      ∀ (t : TruncationTrace jStar d stages) ν (u : Finset (Fin (lagrangeWidth jStar))),
        let φ := (TruncationTrace.terminalGeometry d t ν).2
        EntryVector.DependsOn (fun y => (TruncationTrace.terminalFactors d t ν).2 y u)
          (extendedEntryIndices (u.image φ) (TruncationTrace.sharedPositions d t)) := by
  intro d
  induction d with
  | zero =>
    intro stages _ t ν u
    dsimp only
    intro y z h
    apply h
    exact mem_extendedEntryIndices.mpr ⟨∅, empty_subset _, by simp [TruncationTrace.terminalGeometry]⟩
  | succ d ih =>
    rintro ⟨stage, earlier⟩ hs ⟨ρ, left, right⟩ ν u
    obtain ⟨i | i, rfl⟩ := (terminalSumEquiv d).symm.surjective ν
    · dsimp only
      rw [terminalGeometry_left, terminalFactors_left]
      let β := stage.childLabels.parent ρ
      let φ := lagrangeChildMap (jStar + d) (stage.expansion.pivot β) false
      let χ := (TruncationTrace.terminalGeometry d left i).2
      let a := stage.expansion.liftedAnswerSet β
      let v := TruncationTrace.sharedPositions d left
      have hf := dependsOn_child_comp (stage.childTrace.childEntries ρ false)
        (fun y => (TruncationTrace.terminalFactors d left i).2 y u) φ (u.image χ) v a
        (childEntries_support stage.childTrace hs.1 ρ false) (ih hs.2.2.2 left i u)
      intro y z h
      apply hf y z
      intro m hm
      apply h m
      rw [← image_image]
      exact extendedEntryIndices_mono subset_union_left hm
    · dsimp only
      rw [terminalGeometry_right, terminalFactors_right]
      let β := stage.childLabels.parent ρ
      let φ := lagrangeChildMap (jStar + d) (stage.expansion.pivot β) true
      let χ := (TruncationTrace.terminalGeometry d right i).2
      let a := stage.expansion.liftedAnswerSet β
      let v := TruncationTrace.sharedPositions d right
      have hf := dependsOn_child_comp (stage.childTrace.childEntries ρ true)
        (fun y => (TruncationTrace.terminalFactors d right i).2 y u) φ (u.image χ) v a
        (childEntries_support stage.childTrace hs.1 ρ true) (ih hs.2.2.2 right i u)
      intro y z h
      apply hf y z
      intro m hm
      apply h m
      rw [← image_image]
      exact extendedEntryIndices_mono (union_subset (subset_union_left.trans subset_union_left)
        subset_union_right) hm

end

end DesignPIR.Lib.TruncStagesAlt
