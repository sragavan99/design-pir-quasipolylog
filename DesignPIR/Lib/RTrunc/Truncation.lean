import DesignPIR.Lib.RTrunc.Common
import DesignPIR.Lib.RTower.Fields
import DesignPIR.Lib.TruncStagesAlt.Geometry

/-! # Recursive terminal factors and the truncation identity -/

namespace DesignPIR.Lib.RTrunc

open Finset TruncStagesAlt

noncomputable section

section TerminalSplit

variable {jStar d : ℕ} (stage : TruncationStage (jStar + d))
  (earlier : TruncationStages jStar d) (ρ : Fin stage.childLabels.count)
  (left right : TruncationTrace jStar d earlier) (i : Fin (2 ^ d))

private theorem terminalFactors_left (choices : LagrangeFieldChoices) :
    TruncationTrace.terminalFactorsWith choices (d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inl i)) =
      ((TruncationTrace.terminalFactorsWith choices d left i).1 ∘ stage.childTrace.childFunctionalWith choices ρ false,
       (TruncationTrace.terminalFactorsWith choices d left i).2 ∘ stage.childTrace.childEntriesWith choices ρ false) := by
  simp only [TruncationTrace.terminalFactorsWith, splitTerminalIndex_left, Bool.false_eq_true, ite_false]

private theorem terminalFactors_right (choices : LagrangeFieldChoices) :
    TruncationTrace.terminalFactorsWith choices (d + 1) (stages := (stage, earlier)) (ρ, left, right)
      ((terminalSumEquiv d).symm (Sum.inr i)) =
      ((TruncationTrace.terminalFactorsWith choices d right i).1 ∘ stage.childTrace.childFunctionalWith choices ρ true,
       (TruncationTrace.terminalFactorsWith choices d right i).2 ∘ stage.childTrace.childEntriesWith choices ρ true) := by
  simp only [TruncationTrace.terminalFactorsWith, splitTerminalIndex_right, ite_true]

end TerminalSplit

private theorem liftedAnswerSet_card_le {choices : LagrangeFieldChoices}
    {j : ℕ} {stage : StageExpansionData j} (hs : stage.ValidWith choices) (β : Fin stage.count) :
    (stage.liftedAnswerSet β).card ≤ 2 * j + 1 := by
  apply (card_insert_le _ _).trans
  have hl : ((stage.childAnswerSet β false).image
      (lagrangeChildMap j (stage.pivot β) false)).card ≤ j :=
    card_image_le.trans (hs.child_answer_card_le β false)
  have hr : ((stage.childAnswerSet β true).image
      (lagrangeChildMap j (stage.pivot β) true)).card ≤ j :=
    card_image_le.trans (hs.child_answer_card_le β true)
  have h := card_union_le ((stage.childAnswerSet β false).image
      (lagrangeChildMap j (stage.pivot β) false)) ((stage.childAnswerSet β true).image
      (lagrangeChildMap j (stage.pivot β) true))
  omega

private theorem sharedPositions_card_le {choices : LagrangeFieldChoices} {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d}, TruncationStages.ValidWith choices d stages →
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

private theorem terminalFactors_linear (choices : LagrangeFieldChoices) {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d} (t : TruncationTrace jStar d stages) ν,
      ∃ M : StageEntries (jStar + d) →ₗ[F2] StageEntries jStar,
        ∀ y, M y = (TruncationTrace.terminalFactorsWith choices d t ν).2 y := by
  intro d
  induction d with
  | zero =>
    intro stages t ν
    exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ d ih =>
    rintro ⟨stage, earlier⟩ ⟨ρ, left, right⟩ ν
    obtain ⟨i | i, rfl⟩ := (terminalSumEquiv d).symm.surjective ν
    · obtain ⟨M, hM⟩ := ih left i
      refine ⟨M.comp (childEntryMapWith choices stage.childTrace ρ false), fun y => ?_⟩
      rw [LinearMap.comp_apply, childEntryMapWith_apply, hM, terminalFactors_left]
      rfl
    · obtain ⟨M, hM⟩ := ih right i
      refine ⟨M.comp (childEntryMapWith choices stage.childTrace ρ true), fun y => ?_⟩
      rw [LinearMap.comp_apply, childEntryMapWith_apply, hM, terminalFactors_right]
      rfl

private theorem childEntries_support {choices : LagrangeFieldChoices} {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels) (hs : stage.ValidWith choices)
    (ρ : Fin labels.count) (c : Bool) (u : Finset (Fin (lagrangeWidth j))) :
    EntryVector.DependsOn (fun y => trace.childEntriesWith choices ρ c y u)
      (extendedEntryIndices (u.image (lagrangeChildMap j (stage.pivot (labels.parent ρ)) c))
        (stage.liftedAnswerSet (labels.parent ρ))) := by
  intro y z h
  have he := hs.coordinate_support (labels.parent ρ)
    (u.image (lagrangeChildMap j (stage.pivot (labels.parent ρ)) c)) y z h
  let x : StageField j := if c then (trace.label ρ).2.2.2.val else (trace.label ρ).2.2.1.val
  exact congrArg (evaluatePowerBasis (choices.stageBasis (j + 1)) x) he

private theorem extendedEntryIndices_mono {X : Type} [DecidableEq X] {u a b : Finset X}
    (h : a ⊆ b) : extendedEntryIndices u a ⊆ extendedEntryIndices u b :=
  image_subset_image (powerset_mono.mpr h)

private theorem terminalFactors_support {choices : LagrangeFieldChoices} {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d}, TruncationStages.ValidWith choices d stages →
      ∀ (t : TruncationTrace jStar d stages) ν (u : Finset (Fin (lagrangeWidth jStar))),
        let φ := (TruncationTrace.terminalGeometry d t ν).2
        EntryVector.DependsOn (fun y => (TruncationTrace.terminalFactorsWith choices d t ν).2 y u)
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
      have hf := dependsOn_child_comp (stage.childTrace.childEntriesWith choices ρ false)
        (fun y => (TruncationTrace.terminalFactorsWith choices d left i).2 y u) φ (u.image χ) v a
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
      have hf := dependsOn_child_comp (stage.childTrace.childEntriesWith choices ρ true)
        (fun y => (TruncationTrace.terminalFactorsWith choices d right i).2 y u) φ (u.image χ) v a
        (childEntries_support stage.childTrace hs.1 ρ true) (ih hs.2.2.2 right i u)
      intro y z h
      apply hf y z
      intro m hm
      apply h m
      rw [← image_image]
      exact extendedEntryIndices_mono (union_subset (subset_union_left.trans subset_union_left)
        subset_union_right) hm

/-- Evaluate the product recorded by one truncation trace. -/
private def traceValue (choices : LagrangeFieldChoices) {jStar d : ℕ} {stages : TruncationStages jStar d}
    (t : TruncationTrace jStar d stages) (ψ : StageField (jStar + d) →ₗ[F2] F2)
    (y : StageEntries (jStar + d)) : F2 :=
  ∏ ν : Fin (2 ^ d), (TruncationTrace.terminalFactorsWith choices d t ν).1 ψ
    ((lagrangeTowerWith choices jStar).evalAnswerCoefficient (TruncationTrace.terminalGeometry d t ν).1
      ((TruncationTrace.terminalFactorsWith choices d t ν).2 y))

private theorem traceValue_succ (choices : LagrangeFieldChoices) {jStar d : ℕ} (stage : TruncationStage (jStar + d))
    (earlier : TruncationStages jStar d) (ρ : Fin stage.childLabels.count)
    (left right : TruncationTrace jStar d earlier)
    (ψ : StageField (jStar + (d + 1)) →ₗ[F2] F2) (y : StageEntries (jStar + (d + 1))) :
    traceValue choices (jStar := jStar) (d := d + 1) (stages := (stage, earlier)) (ρ, left, right) ψ y =
      traceValue choices left (stage.childTrace.childFunctionalWith choices ρ false ψ) (stage.childTrace.childEntriesWith choices ρ false y) *
      traceValue choices right (stage.childTrace.childFunctionalWith choices ρ true ψ) (stage.childTrace.childEntriesWith choices ρ true y) := by
  unfold traceValue
  rw [← (terminalSumEquiv d).symm.prod_comp, Fintype.prod_sum_type]
  simp only [terminalGeometry_left, terminalGeometry_right, terminalFactors_left,
    terminalFactors_right, Function.comp_apply]

private theorem sum_endingTrace (children : Statements.lem_two_children)
    (choices : LagrangeFieldChoices) {jStar : ℕ} (hs : 1 ≤ jStar) :
    ∀ (d : ℕ) (stages : TruncationStages jStar d), TruncationStages.ValidWith choices d stages →
      ∀ b (ψ : StageField (jStar + d) →ₗ[F2] F2) (y : StageEntries (jStar + d)),
        ψ ((lagrangeTowerWith choices (jStar + d)).evalAnswerCoefficient b y) =
          ∑ t : EndingTrace stages b, traceValue choices t.val ψ y := by
  classical
  intro d
  induction d with
  | zero =>
    intro stages _ b ψ y
    rw [← (endingTraceZeroEquiv jStar stages b).symm.sum_comp]
    simp [traceValue, endingTraceZeroEquiv, TruncationTrace.terminalFactorsWith,
      TruncationTrace.terminalGeometry]
    rfl
  | succ d ih =>
    rintro ⟨stage, earlier⟩ hv b ψ y
    let k := jStar + d
    have hk : 1 ≤ k := hs.trans (Nat.le_add_right _ _)
    have hChild := ((children choices k hk).2.2 stage.expansion hv.1 stage.childLabels stage.childTrace
      hv.2.2.1 ψ (childrenDataWith choices stage.childTrace ψ) (childrenDataWith_matches choices stage.childTrace ψ)).expansion b y
    let this : Fintype (EndingTrace (jStar := jStar) (d := d + 1) (stage, earlier) b) :=
      endingTraceFintype (jStar := jStar) (d := d + 1) (stage, earlier) b
    rw (config := { transparency := .default })
      [hChild, ← (endingTraceSuccEquiv stage earlier b).symm.sum_comp, Fintype.sum_sigma,
      ← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [Fintype.sum_prod_type]
    simp only [childrenDataWith, childEntryMapWith_apply]
    rw [ih earlier hv.2.2.2, ih earlier hv.2.2.2]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact (traceValue_succ choices stage earlier ρ.val l.val r.val ψ y).symm

private theorem count_step (k base depth n m : ℕ)
    (hn : n ≤ 2 ^ (40 * (k + 1) ^ 2))
    (hm : m * 2 ^ truncationConstant k ≤ 2 ^ (base * 2 ^ depth)) :
    n * (m * m) * 2 ^ truncationConstant (k + 1) ≤ 2 ^ (base * 2 ^ (depth + 1)) := by
  have hC : 40 * (k + 1) ^ 2 + truncationConstant (k + 1) =
      truncationConstant k + truncationConstant k := by
    unfold truncationConstant
    ring
  calc
    _ ≤ 2 ^ (40 * (k + 1) ^ 2) * (m * m) * 2 ^ truncationConstant (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    _ = (m * 2 ^ truncationConstant k) * (m * 2 ^ truncationConstant k) := by
      calc
        _ = (m * m) * (2 ^ (40 * (k + 1) ^ 2) * 2 ^ truncationConstant (k + 1)) := by
          generalize (2 : ℕ) ^ (40 * (k + 1) ^ 2) = a
          generalize (2 : ℕ) ^ truncationConstant (k + 1) = b
          ac_rfl
        _ = (m * m) * (2 ^ truncationConstant k * 2 ^ truncationConstant k) := by
          rw [← pow_add, ← pow_add, hC]
        _ = _ := by
          generalize (2 : ℕ) ^ truncationConstant k = a
          ac_rfl
    _ ≤ 2 ^ (base * 2 ^ depth) * 2 ^ (base * 2 ^ depth) := Nat.mul_le_mul hm hm
    _ = _ := by
      rw [← pow_add, pow_succ]
      congr 1
      ring

private theorem labelTree_card_le (children : Statements.lem_two_children)
    (choices : LagrangeFieldChoices) {jStar : ℕ} (hs : 1 ≤ jStar) :
    ∀ (d : ℕ) (stages : TruncationStages jStar d), TruncationStages.ValidWith choices d stages →
      Fintype.card (LabelTree d stages) * 2 ^ truncationConstant (jStar + d) ≤
        2 ^ (truncationConstant jStar * 2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro stages _
    change Fintype.card Unit * 2 ^ truncationConstant (jStar + 0) ≤ _
    simp
  | succ d ih =>
    rintro ⟨stage, earlier⟩ hstages
    let k := jStar + d
    have hk : 1 ≤ k := hs.trans (Nat.le_add_right _ _)
    have hc : stage.childLabels.count ≤ 2 ^ (40 * (k + 1) ^ 2) :=
      ((children choices k hk).2.2 stage.expansion hstages.1 stage.childLabels stage.childTrace hstages.2.2.1 0
        (childrenDataWith choices stage.childTrace 0) (childrenDataWith_matches choices stage.childTrace 0)).count_le
    have hcard : @Fintype.card (LabelTree (jStar := jStar) (d + 1) (stage, earlier))
        (labelTreeFintype (d + 1) (stage, earlier)) =
        stage.childLabels.count * (Fintype.card (LabelTree d earlier) *
          Fintype.card (LabelTree d earlier)) := by
      change Fintype.card (Fin stage.childLabels.count × LabelTree d earlier ×
        LabelTree d earlier) = _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    exact count_step k (truncationConstant jStar) d _ _ hc (ih earlier hstages.2.2.2)

set_option maxRecDepth 1500 in
private theorem truncation_valid_of_equivs (children : Statements.lem_two_children)
    (choices : LagrangeFieldChoices) {j jStar d : ℕ} (hs : 1 ≤ jStar) (hd : 0 < d)
    (he : jStar + d = j) {labels : TruncationLabels j jStar}
    (stages : TruncationStages jStar d) (hv : TruncationStages.ValidWith choices d stages)
    (label : Fin labels.count ≃ {t : TruncationTrace jStar d stages // TruncationTrace.Valid d t})
    (terminal : TruncationTrace jStar d stages → Fin (truncationBlocks j jStar) ≃ Fin (2 ^ d))
    (hgeometry : ∀ η,
      let t := (label η).val
      let p := labels.path η
      let rename := Fin.cast (congrArg lagrangeWidth he)
      p.answerSet = (TruncationTrace.answerSet d t).image rename ∧
      p.sharedPositions = (TruncationTrace.sharedPositions d t).image rename ∧
      ∀ ν,
        let g := TruncationTrace.terminalGeometry d t (terminal t ν)
        p.terminalAnswerSet ν = g.1 ∧ ∀ x, p.terminalEmbedding ν x = rename (g.2 x))
    (ψ : StageField j →ₗ[F2] F2) (data : TruncationData labels)
    (hmatches : ∀ η ν,
      let t := (label η).val
      let f := TruncationTrace.terminalFactorsWith choices d t (terminal t ν)
      data.functional η ν = f.1
        (cast (congrArg (fun k => StageField k →ₗ[F2] F2) he.symm) ψ) ∧
      ∀ y : StageEntries j, data.entryMap η ν y =
        f.2 (cast (congrArg StageEntries he.symm) y)) :
    data.ValidWith choices ψ := by
  classical
  subst j
  have hanswer (η) : (labels.path η).answerSet = TruncationTrace.answerSet d (label η).val := by
    simpa only [Fin.cast_refl, image_id] using (hgeometry η).1
  have hshared (η) :
      (labels.path η).sharedPositions = TruncationTrace.sharedPositions d (label η).val := by
    simpa only [Fin.cast_refl, image_id] using (hgeometry η).2.1
  have hterminalAnswer (η ν) : (labels.path η).terminalAnswerSet ν =
      (TruncationTrace.terminalGeometry d (label η).val (terminal (label η).val ν)).1 :=
    ((hgeometry η).2.2 ν).1
  have hembedding (η ν) : ((labels.path η).terminalEmbedding ν :
      Fin (lagrangeWidth jStar) → Fin (lagrangeWidth (jStar + d))) =
      (TruncationTrace.terminalGeometry d (label η).val (terminal (label η).val ν)).2 :=
    funext ((hgeometry η).2.2 ν).2
  have hblock (η ν) : (labels.path η).terminalBlock ν = traceBlock (label η).val (terminal (label η).val ν) := by
    rw [TruncationPath.terminalBlock, traceBlock, ← hembedding, map_eq_image]
  have hfunctional (η ν) : data.functional η ν =
      (TruncationTrace.terminalFactorsWith choices d (label η).val (terminal (label η).val ν)).1 ψ :=
    (hmatches η ν).1
  have hentry (η ν) (y : StageEntries (jStar + d)) : data.entryMap η ν y =
      (TruncationTrace.terminalFactorsWith choices d (label η).val (terminal (label η).val ν)).2 y :=
    (hmatches η ν).2 y
  have hblocks : truncationBlocks (jStar + d) jStar = 2 ^ d := by
    simp [truncationBlocks]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hblocks]
    have hcount : labels.count ≤ Fintype.card (LabelTree d stages) := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have h := Fintype.card_le_of_injective
        (fun η => toLabelTree (e + 1) (label η).val)
        ((toLabelTree_injective stages).comp label.injective)
      simpa only [Fintype.card_fin] using h
    apply hcount.trans
    apply le_trans _ (labelTree_card_le children choices hs d stages hv)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · intro η
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hanswer]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rcases stages with ⟨stage, earlier⟩
      exact hv.1.answer_card_le _
    · rw [hanswer, hshared]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rcases stages with ⟨stage, earlier⟩
      exact (hv.1.answer_subset _).trans (subset_union_left.trans subset_union_left)
    · rw [hshared, hblocks]
      exact le_trans (Nat.le_add_right _ _) (sharedPositions_card_le d hv (label η).val)
    · intro ν ν' hne
      rw [hblock, hblock]
      exact traceBlock_disjoint d (label η).val _ _ (fun h => hne ((terminal (label η).val).injective h))
    · rw [hshared]
      apply eq_univ_of_forall
      intro x
      rcases traceBlock_cover d (label η).val x with hx | ⟨ν, hx⟩
      · exact mem_union_left _ hx
      · apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨(terminal (label η).val).symm ν, mem_univ _, ?_⟩
        rwa [hblock, Equiv.apply_symm_apply]
  · intro η ν u
    dsimp only
    rw [hembedding, hshared]
    simpa only [hentry] using terminalFactors_support d hv (label η).val (terminal (label η).val ν) u
  · intro b y
    let e : {η : Fin labels.count // (labels.path η).answerSet = b} ≃ EndingTrace stages b :=
      { toFun := fun η => ⟨(label η.val).val, (label η.val).property,
          (hanswer η.val).symm.trans η.property⟩
        invFun := fun t => ⟨label.symm ⟨t.val, t.property.1⟩, by
          rw [hanswer, label.apply_symm_apply]
          exact t.property.2⟩
        left_inv := fun η => Subtype.ext (label.symm_apply_apply η.val)
        right_inv := fun t => by
          apply Subtype.ext
          change (label (label.symm ⟨t.val, t.property.1⟩)).val = t.val
          rw [Equiv.apply_symm_apply] }
    rw [sum_endingTrace children choices hs d stages hv b ψ y, ← e.sum_comp,
      ← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    apply sum_congr rfl
    intro η _
    change traceValue choices (label η.val).val ψ y = _
    rw [traceValue, ← (terminal (label η.val).val).prod_comp]
    apply prod_congr rfl
    intro ν _
    rw [hfunctional, hterminalAnswer, hentry]
  · rintro rfl b y
    rw [RTower.evalAnswerCoefficient_ofBinary, RTower.stageProjection_algebraMap]

theorem truncationConstruction_valid_data (children : Statements.lem_two_children)
    (choices : LagrangeFieldChoices) {j jStar : ℕ} (hs : 1 ≤ jStar) (hj : jStar < j)
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (order : TruncationBlockOrder j jStar) (hv : construction.ValidWith choices order)
    (ψ : StageField j →ₗ[F2] F2) (data : TruncationData labels)
    (hm : construction.MatchesDataWith choices data ψ order) :
    data.ValidWith choices ψ :=
  truncation_valid_of_equivs children choices hs (Nat.sub_pos_of_lt hj) construction.stage_eq
    construction.stages hv.1 construction.label (order construction.stages) hv.2 ψ data hm

private def stageEntriesTransport {a b : ℕ} (h : a = b) :
    StageEntries a →ₗ[F2] StageEntries b :=
  h ▸ (LinearMap.id : StageEntries a →ₗ[F2] StageEntries a)

private theorem stageEntriesTransport_apply {a b : ℕ} (h : a = b) (y : StageEntries a) :
    stageEntriesTransport h y = cast (congrArg StageEntries h) y := by
  cases h
  rfl

theorem truncationData_exists_of_construction (choices : LagrangeFieldChoices) {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (order : TruncationBlockOrder j jStar)
    (ψ : StageField j →ₗ[F2] F2) :
    ∃ data : TruncationData labels, construction.MatchesDataWith choices data ψ order := by
  classical
  let d := j - jStar
  let t (η : Fin labels.count) := (construction.label η).val
  let M := fun η ν => Classical.choose (terminalFactors_linear choices d (t η) (order construction.stages (t η) ν))
  let h := construction.stage_eq.symm
  refine ⟨{ functional := fun η ν => (TruncationTrace.terminalFactorsWith choices d (t η) (order construction.stages (t η) ν)).1
                (cast (congrArg (fun k => StageField k →ₗ[F2] F2) h) ψ)
            entryMap := fun η ν => (M η ν).comp (stageEntriesTransport h) }, ?_⟩
  intro η ν
  refine ⟨rfl, fun y => ?_⟩
  rw [LinearMap.comp_apply, stageEntriesTransport_apply]
  exact Classical.choose_spec (terminalFactors_linear choices d (t η) (order construction.stages (t η) ν)) _

private theorem truncationStages_exists (expansion : Statements.lem_stage_expansion)
    (children : Statements.lem_two_children) (choices : LagrangeFieldChoices) (ξ : NodeChoice)
    {jStar : ℕ} (hs : 1 ≤ jStar) :
    ∀ d, ξ.ValidTruncation (jStar + d) jStar → ∃ stages : TruncationStages jStar d,
      TruncationStages.ValidWith choices d stages ∧ TruncationStages.UsesNodes ξ d stages := by
  intro d
  induction d with
  | zero => intro _; exact ⟨(), trivial, trivial⟩
  | succ d ih =>
    intro hξ
    obtain ⟨earlier, hv, hnodes⟩ := ih (fun i hi hlt => hξ i hi (by omega))
    let k := jStar + d
    have hk : 1 ≤ k := hs.trans (Nat.le_add_right _ _)
    obtain ⟨hlowering, hchild⟩ := hξ k (Nat.le_add_right _ _) (by omega)
    obtain ⟨stage, expansionTrace, hs, ht, hu⟩ := (expansion choices k).2.1 ξ hlowering
    obtain ⟨labels, childTrace, hn, hc, _⟩ :=
      (children choices k hk).2.1 (ξ.child k) hchild stage hs
    exact ⟨(⟨stage, expansionTrace, labels, childTrace⟩, earlier), ⟨hs, ht, hc, hv⟩,
      ⟨hu, hn, hnodes⟩⟩

theorem truncationConstruction_exists (expansion : Statements.lem_stage_expansion)
    (children : Statements.lem_two_children) (choices : LagrangeFieldChoices) (ξ : NodeChoice)
    {j jStar : ℕ} (hs : 1 ≤ jStar) (hj : jStar < j) (hξ : ξ.ValidTruncation j jStar)
    (order : TruncationBlockOrder j jStar) :
    ∃ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
      construction.ValidWith choices order ∧ construction.UsesNodes ξ := by
  classical
  let d := j - jStar
  have he : jStar + d = j := Nat.add_sub_of_le hj.le
  obtain ⟨stages, hv, hn⟩ := truncationStages_exists expansion children choices ξ hs d (he.symm ▸ hξ)
  let T := {t : TruncationTrace jStar d stages // TruncationTrace.Valid d t}
  let this : Fintype T := Fintype.ofFinite _
  let label := (Fintype.equivFin T).symm
  let rename := Fin.cast (congrArg lagrangeWidth he)
  let path (η : Fin (Fintype.card T)) : TruncationPath j jStar :=
    let t := (label η).val
    { answerSet := (TruncationTrace.answerSet d t).image rename
      sharedPositions := (TruncationTrace.sharedPositions d t).image rename
      terminalEmbedding := fun ν =>
        let i := order stages t ν
        ⟨rename ∘ (TruncationTrace.terminalGeometry d t i).2,
          (finCongr (congrArg lagrangeWidth he)).injective.comp (terminalGeometry_injective d t i)⟩
      terminalAnswerSet := fun ν => (TruncationTrace.terminalGeometry d t (order stages t ν)).1 }
  let labels : TruncationLabels j jStar := ⟨_, path⟩
  exact ⟨labels, ⟨he, stages, label⟩, ⟨hv, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩, hn⟩

theorem truncation (expansion : Statements.lem_stage_expansion)
    (children : Statements.lem_two_children) : Statements.prop_truncation := by
  intro choices j jStar hs hj order
  suffices h :
      ∀ ξ : NodeChoice, ξ.ValidTruncation j jStar →
        ∃ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
          construction.ValidWith choices order ∧ construction.UsesNodes ξ ∧
          ∀ ψ : StageField j →ₗ[F2] F2, ∃ data : TruncationData labels,
            data.ValidWith choices ψ ∧ construction.MatchesDataWith choices data ψ order by
    obtain ⟨labels, construction, hv, _, hd⟩ :=
      h _ (validTruncation_of_valid Summaries.canonicalNodeChoice_valid hs)
    exact ⟨⟨labels, construction, hv, hd⟩, h, fun _ construction hv ψ data hm =>
      truncationConstruction_valid_data children choices hs hj construction order hv ψ data hm⟩
  intro ξ hξ
  obtain ⟨labels, construction, hv, hn⟩ :=
    truncationConstruction_exists expansion children choices ξ hs hj hξ order
  refine ⟨labels, construction, hv, hn, fun ψ => ?_⟩
  obtain ⟨data, hm⟩ := truncationData_exists_of_construction choices construction order ψ
  exact ⟨data, truncationConstruction_valid_data children choices hs hj construction order hv ψ data hm, hm⟩

end

end DesignPIR.Lib.RTrunc
