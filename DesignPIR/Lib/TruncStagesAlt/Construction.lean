import DesignPIR.Lib.TruncStagesAlt.Expansion

/-! # Validity and witnesses for truncation constructions -/

namespace DesignPIR.Lib.TruncStagesAlt

open Finset

noncomputable section

set_option maxRecDepth 1500 in
theorem truncation_valid_of_equivs (tower : Legacy.Statements.lem_tower)
    (children : Legacy.Statements.lem_two_children) {j jStar d : ℕ} (hs : 1 ≤ jStar) (hd : 0 < d)
    (he : jStar + d = j) {labels : TruncationLabels j jStar}
    (stages : TruncationStages jStar d) (hv : TruncationStages.Valid d stages)
    (label : Fin labels.count ≃ {t : TruncationTrace jStar d stages // TruncationTrace.Valid d t})
    (terminal : Fin (truncationBlocks j jStar) ≃ Fin (2 ^ d))
    (hgeometry : ∀ η,
      let t := (label η).val
      let p := labels.path η
      let rename := Fin.cast (congrArg lagrangeWidth he)
      p.answerSet = (TruncationTrace.answerSet d t).image rename ∧
      p.sharedPositions = (TruncationTrace.sharedPositions d t).image rename ∧
      ∀ ν,
        let g := TruncationTrace.terminalGeometry d t (terminal ν)
        p.terminalAnswerSet ν = g.1 ∧ ∀ x, p.terminalEmbedding ν x = rename (g.2 x))
    (ψ : StageField j →ₗ[F2] F2) (data : TruncationData labels)
    (hmatches : ∀ η ν,
      let t := (label η).val
      let f := TruncationTrace.terminalFactors d t (terminal ν)
      data.functional η ν = f.1
        (cast (congrArg (fun k => StageField k →ₗ[F2] F2) he.symm) ψ) ∧
      ∀ y : StageEntries j, data.entryMap η ν y =
        f.2 (cast (congrArg StageEntries he.symm) y)) :
    data.Valid ψ := by
  classical
  subst j
  have hanswer (η) : (labels.path η).answerSet = TruncationTrace.answerSet d (label η).val := by
    simpa only [Fin.cast_refl, image_id] using (hgeometry η).1
  have hshared (η) :
      (labels.path η).sharedPositions = TruncationTrace.sharedPositions d (label η).val := by
    simpa only [Fin.cast_refl, image_id] using (hgeometry η).2.1
  have hterminalAnswer (η ν) : (labels.path η).terminalAnswerSet ν =
      (TruncationTrace.terminalGeometry d (label η).val (terminal ν)).1 :=
    ((hgeometry η).2.2 ν).1
  have hembedding (η ν) : ((labels.path η).terminalEmbedding ν :
      Fin (lagrangeWidth jStar) → Fin (lagrangeWidth (jStar + d))) =
      (TruncationTrace.terminalGeometry d (label η).val (terminal ν)).2 :=
    funext ((hgeometry η).2.2 ν).2
  have hblock (η ν) : (labels.path η).terminalBlock ν = traceBlock (label η).val (terminal ν) := by
    rw [TruncationPath.terminalBlock, traceBlock, ← hembedding, map_eq_image]
  have hfunctional (η ν) : data.functional η ν =
      (TruncationTrace.terminalFactors d (label η).val (terminal ν)).1 ψ :=
    (hmatches η ν).1
  have hentry (η ν) (y : StageEntries (jStar + d)) : data.entryMap η ν y =
      (TruncationTrace.terminalFactors d (label η).val (terminal ν)).2 y :=
    (hmatches η ν).2 y
  have hblocks : truncationBlocks (jStar + d) jStar = 2 ^ d := by
    simpa only [Fintype.card_fin] using Fintype.card_congr terminal
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hblocks]
    have hcount : labels.count ≤ Fintype.card (LabelTree d stages) := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      have h := Fintype.card_le_of_injective
        (fun η => toLabelTree (e + 1) (label η).val)
        ((toLabelTree_injective stages).comp label.injective)
      simpa only [Fintype.card_fin] using h
    apply hcount.trans
    apply le_trans _ (labelTree_card_le children hs d stages hv)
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
      exact traceBlock_disjoint d (label η).val _ _ (fun h => hne (terminal.injective h))
    · rw [hshared]
      apply eq_univ_of_forall
      intro x
      rcases traceBlock_cover d (label η).val x with hx | ⟨ν, hx⟩
      · exact mem_union_left _ hx
      · apply mem_union_right
        apply mem_biUnion.mpr
        refine ⟨terminal.symm ν, mem_univ _, ?_⟩
        rwa [hblock, terminal.apply_symm_apply]
  · intro η ν u
    dsimp only
    rw [hembedding, hshared]
    simpa only [hentry] using terminalFactors_support d hv (label η).val (terminal ν) u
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
    rw [sum_endingTrace children hs d stages hv b ψ y, ← e.sum_comp,
      ← Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    apply sum_congr rfl
    intro η _
    change traceValue (label η.val).val ψ y = _
    rw [traceValue, ← terminal.prod_comp]
    apply prod_congr rfl
    intro ν _
    rw [hfunctional, hterminalAnswer, hentry]
  · rintro rfl b y
    rw [evalAnswerCoefficient_ofBinary tower, stageProjection_algebraMap]

theorem truncationConstruction_valid_data (tower : Legacy.Statements.lem_tower)
    (children : Legacy.Statements.lem_two_children) {j jStar : ℕ} (hs : 1 ≤ jStar) (hj : jStar < j)
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hv : construction.Valid) (ψ : StageField j →ₗ[F2] F2) (data : TruncationData labels)
    (hm : construction.MatchesData data ψ) :
    data.Valid ψ :=
  truncation_valid_of_equivs tower children hs (Nat.sub_pos_of_lt hj) construction.stage_eq
    construction.stages hv.1 construction.label (Equiv.refl _) hv.2 ψ data hm

private def stageEntriesTransport {a b : ℕ} (h : a = b) :
    StageEntries a →ₗ[F2] StageEntries b :=
  h ▸ (LinearMap.id : StageEntries a →ₗ[F2] StageEntries a)

private theorem stageEntriesTransport_apply {a b : ℕ} (h : a = b) (y : StageEntries a) :
    stageEntriesTransport h y = cast (congrArg StageEntries h) y := by
  cases h
  rfl

theorem truncationData_exists_of_construction {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (ψ : StageField j →ₗ[F2] F2) :
    ∃ data : TruncationData labels, construction.MatchesData data ψ := by
  classical
  let d := j - jStar
  let t (η : Fin labels.count) := (construction.label η).val
  let M := fun η ν => Classical.choose (terminalFactors_linear d (t η) ν)
  let h := construction.stage_eq.symm
  refine ⟨{ functional := fun η ν => (TruncationTrace.terminalFactors d (t η) ν).1
                (cast (congrArg (fun k => StageField k →ₗ[F2] F2) h) ψ)
            entryMap := fun η ν => (M η ν).comp (stageEntriesTransport h) }, ?_⟩
  intro η ν
  refine ⟨rfl, fun y => ?_⟩
  rw [LinearMap.comp_apply, stageEntriesTransport_apply]
  exact Classical.choose_spec (terminalFactors_linear d (t η) ν) _

theorem truncationStages_exists (expansion : Legacy.Statements.lem_stage_expansion)
    (children : Legacy.Statements.lem_two_children) (ξ : NodeChoice) (hξ : ξ.Valid)
    {jStar : ℕ} (hs : 1 ≤ jStar) :
    ∀ d, ∃ stages : TruncationStages jStar d,
      TruncationStages.Valid d stages ∧ TruncationStages.UsesNodes ξ d stages := by
  intro d
  induction d with
  | zero => exact ⟨(), trivial, trivial⟩
  | succ d ih =>
    obtain ⟨earlier, hv, hnodes⟩ := ih
    let k := jStar + d
    have hk : 1 ≤ k := hs.trans (Nat.le_add_right _ _)
    obtain ⟨stage, hs, expansionTrace, ht, hu⟩ := expansion.1 ξ hξ k
    obtain ⟨labels, childTrace, hn, hc, _⟩ := (children k hk).1 (ξ.child k) (hξ.2 k hk) stage hs
    exact ⟨(⟨stage, expansionTrace, labels, childTrace⟩, earlier), ⟨hs, ht, hc, hv⟩,
      ⟨hu, hn, hnodes⟩⟩

theorem truncationConstruction_exists (expansion : Legacy.Statements.lem_stage_expansion)
    (children : Legacy.Statements.lem_two_children) (ξ : NodeChoice) (hξ : ξ.Valid)
    {j jStar : ℕ} (hs : 1 ≤ jStar) (hj : jStar < j) :
    ∃ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
      construction.Valid ∧ construction.UsesNodes ξ := by
  classical
  let d := j - jStar
  have he : jStar + d = j := Nat.add_sub_of_le hj.le
  obtain ⟨stages, hv, hn⟩ := truncationStages_exists expansion children ξ hξ hs d
  let T := {t : TruncationTrace jStar d stages // TruncationTrace.Valid d t}
  let this : Fintype T := Fintype.ofFinite _
  let label := (Fintype.equivFin T).symm
  let rename := Fin.cast (congrArg lagrangeWidth he)
  let path (η : Fin (Fintype.card T)) : TruncationPath j jStar :=
    let t := (label η).val
    { answerSet := (TruncationTrace.answerSet d t).image rename
      sharedPositions := (TruncationTrace.sharedPositions d t).image rename
      terminalEmbedding := fun ν =>
        ⟨rename ∘ (TruncationTrace.terminalGeometry d t ν).2,
          (finCongr (congrArg lagrangeWidth he)).injective.comp (terminalGeometry_injective d t ν)⟩
      terminalAnswerSet := fun ν => (TruncationTrace.terminalGeometry d t ν).1 }
  let labels : TruncationLabels j jStar := ⟨_, path⟩
  exact ⟨labels, ⟨he, stages, label⟩, ⟨hv, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩, hn⟩

end

end DesignPIR.Lib.TruncStagesAlt
