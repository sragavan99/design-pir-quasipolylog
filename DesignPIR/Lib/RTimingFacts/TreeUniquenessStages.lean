import DesignPIR.Defs.TimingLayouts

/-! # Agreement of the interpolated stages at fixed nodes -/

namespace DesignPIR.Lib.RTimingFacts

open Finset

noncomputable section

private def nodeCongr {A : Type} {s t : Finset A} (h : s = t) : s ≃ t :=
  Equiv.cast (congrArg (fun u : Finset A => ↥u) h)

@[simp] private theorem nodeCongr_val {A : Type} {s t : Finset A} (h : s = t) (x : s) :
    (nodeCongr h x).val = x.val := by
  subst t
  rfl

private def choiceCongr {A X Y : Type} (e : X ≃ Y) : Option (A × X) ≃ Option (A × Y) :=
  (Equiv.refl A).prodCongr e |>.optionCongr

private def mapLoweringTrace {j : ℕ} {L R : Fin j → LoweringInterpolationData (j + 1)}
    (nodes : ∀ k, (L k).nodes ≃ (R k).nodes) (t : StageLoweringTrace j L) :
    StageLoweringTrace j R :=
  ⟨t.pivot, t.childAnswerSet, t.current, fun k => choiceCongr (nodes k) (t.choice k)⟩

private theorem mapLoweringTrace_valid_iff {j : ℕ} {L R : Fin j → LoweringInterpolationData (j + 1)}
    (nodes : ∀ k, (L k).nodes ≃ (R k).nodes) (t : StageLoweringTrace j L) :
    (mapLoweringTrace nodes t).Valid ↔ t.Valid := by
  unfold StageLoweringTrace.Valid
  dsimp only [mapLoweringTrace]
  refine and_congr_right' (and_congr_right' (forall_congr' fun k => ?_))
  cases t.choice k <;> rfl

private def loweringTraceEquiv {j : ℕ} {L R : Fin j → LoweringInterpolationData (j + 1)}
    (nodes : ∀ k, (L k).nodes = (R k).nodes) :
    {t : StageLoweringTrace j L // t.Valid} ≃ {t : StageLoweringTrace j R // t.Valid} :=
  let e (k : Fin j) := nodeCongr (nodes k)
  { toFun := fun t => ⟨mapLoweringTrace e t, (mapLoweringTrace_valid_iff e t).mpr t.property⟩
    invFun := fun t => ⟨mapLoweringTrace (fun k => (e k).symm) t,
      (mapLoweringTrace_valid_iff (L := R) (R := L) (fun k => (e k).symm) t).mpr t.property⟩
    left_inv := by
      rintro ⟨⟨pivot, child, current, choice⟩, ht⟩
      apply Subtype.ext
      change StageLoweringTrace.mk pivot child current _ = _
      congr 1
      funext k
      exact (choiceCongr (e k)).symm_apply_apply (choice k)
    right_inv := by
      rintro ⟨⟨pivot, child, current, choice⟩, ht⟩
      apply Subtype.ext
      change StageLoweringTrace.mk pivot child current _ = _
      congr 1
      funext k
      exact (choiceCongr (e k)).apply_symm_apply (choice k) }

private theorem loweringTraceEquiv_bits {j : ℕ}
    {L R : Fin j → LoweringInterpolationData (j + 1)}
    (nodes : ∀ k, (L k).nodes = (R k).nodes)
    (t : {t : StageLoweringTrace j L // t.Valid}) (k : Fin j) :
    timingLoweringBits (loweringTraceEquiv nodes t).val k = timingLoweringBits t.val k := by
  unfold timingLoweringBits
  change (match choiceCongr (nodeCongr (nodes k)) (t.val.choice k) with
      | none => true :: List.replicate (6 * (j + 1) - 1) false
      | some (s, x) => false ::
        (timingSetBits (2 * j + 1) (t.val.current k.castSucc) (t.val.current k.succ) ++
          timingSetBits (2 * j + 1) (t.val.current k.castSucc) s ++
          timingFieldBits (2 * j + 3) (timingFieldValue (j + 1) x))) = _
  rcases t.val.choice k with _ | ⟨s, x⟩
  · rfl
  · have h : choiceCongr (nodeCongr (nodes k)) (some (s, x)) =
        some (s, nodeCongr (nodes k) x) := rfl
    rw [h]
    simp only [nodeCongr_val]

private theorem loweringFormula_agreement {j ℓ : ℕ}
    {L R : LoweringInterpolationData j} (hn : L.nodes = R.nodes)
    (hL : L.FollowsFormula ℓ) (hR : R.FollowsFormula ℓ)
    {a b s : Finset (Fin (lagrangeWidth j))} (ha : a.card = ℓ) (hpos : 0 < a.card)
    (hb : b ⊂ a) (hs : s ⊆ b) (x : L.nodes) :
    L.weight a s x = R.weight a s (nodeCongr hn x) ∧
      L.entryMap a s x = R.entryMap a s (nodeCongr hn x) := by
  rcases L with ⟨leftNodes, leftWeight, leftEntry⟩
  rcases R with ⟨rightNodes, rightWeight, rightEntry⟩
  change leftNodes = rightNodes at hn
  subst rightNodes
  have hl := hL a ha hpos b hb s hs x
  have hr := hR a ha hpos b hb s hs x
  exact ⟨hl.1.trans hr.1.symm, LinearMap.ext fun y => funext fun u =>
    (hl.2 y u).trans (hr.2 y u).symm⟩

private theorem loweringTraceEquiv_choices {j : ℕ}
    {L R : Fin j → LoweringInterpolationData (j + 1)}
    (nodes : ∀ k, (L k).nodes = (R k).nodes)
    (hL : ∀ k : Fin j, (L k).FollowsFormula (2 * (j + 1) - 1 - k.val))
    (hR : ∀ k : Fin j, (R k).FollowsFormula (2 * (j + 1) - 1 - k.val))
    (t : {t : StageLoweringTrace j L // t.Valid}) (k : Fin j) :
    let a := t.val.current k.castSucc
    (match t.val.choice k with | none => (1 : StageField (j + 1)) | some (s, x) => (L k).weight a s x) =
        (match (loweringTraceEquiv nodes t).val.choice k with
          | none => 1 | some (s, x) => (R k).weight a s x) ∧
    (match t.val.choice k with | none => LinearMap.id | some (s, x) => (L k).entryMap a s x) =
        (match (loweringTraceEquiv nodes t).val.choice k with
          | none => LinearMap.id | some (s, x) => (R k).entryMap a s x) := by
  have ht := t.property.2.2 k
  change (let ℓ := 2 * (j + 1) - 1 - k.val
    match t.val.choice k with
    | none => (t.val.current k.castSucc).card < ℓ ∧ t.val.current k.succ = t.val.current k.castSucc
    | some (s, _) => (t.val.current k.castSucc).card = ℓ ∧
      t.val.current k.succ ⊂ t.val.current k.castSucc ∧ s ⊆ t.val.current k.succ) at ht
  have hc : (loweringTraceEquiv nodes t).val.choice k =
      choiceCongr (nodeCongr (nodes k)) (t.val.choice k) := rfl
  rw [hc]
  rcases he : t.val.choice k with _ | ⟨s, x⟩
  · exact ⟨rfl, rfl⟩
  · simp only [he] at ht
    have hpos := (Nat.zero_le _).trans_lt (card_lt_card ht.2.1)
    exact loweringFormula_agreement (nodes k) (hL k) (hR k) ht.1 hpos ht.2.1 ht.2.2 x

/-- The matching child labels have the same geometry, one-step maps and numerical code. -/
structure TimingChildAgreement {j : ℕ} (L R : TruncationStage j) where
  labels : Fin L.childLabels.count ≃ Fin R.childLabels.count
  pivot : ∀ ρ, L.expansion.pivot (L.childLabels.parent ρ) =
    R.expansion.pivot (R.childLabels.parent (labels ρ))
  childAnswerSet : ∀ ρ, L.expansion.childAnswerSet (L.childLabels.parent ρ) =
    R.expansion.childAnswerSet (R.childLabels.parent (labels ρ))
  answerSet : ∀ ρ, L.expansion.answerSet (L.childLabels.parent ρ) =
    R.expansion.answerSet (R.childLabels.parent (labels ρ))
  childFunctional : ∀ ρ side ψ, L.childTrace.childFunctional ρ side ψ =
    R.childTrace.childFunctional (labels ρ) side ψ
  childEntries : ∀ ρ side, L.childTrace.childEntries ρ side =
    R.childTrace.childEntries (labels ρ) side
  bits : ∀ ρ, timingStageBits L ρ = timingStageBits R (labels ρ)

private theorem interpolationWeight_nodeCongr {K E : Type} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] [DecidableEq E]
    (θ : K) (ψ : K →ₗ[F2] F2) {s t : Finset E} (h : s = t) (x : s) :
    interpolationWeight θ ψ s x = interpolationWeight θ ψ t (nodeCongr h x) := by
  subst t
  rfl

/-- Align stages by the lowering traces and interpolation choices underlying their labels. -/
def timingChildAgreement {j : ℕ} (L R : TruncationStage j)
    (hL : L.expansionTrace.Valid) (hR : R.expansionTrace.Valid)
    (hcL : L.childTrace.Valid) (hcR : R.childTrace.Valid)
    (hnL : L.expansionTrace.UsesNodes timingNodeChoice)
    (hnR : R.expansionTrace.UsesNodes timingNodeChoice)
    (hc : L.childTrace.nodes = R.childTrace.nodes) : TimingChildAgreement L R := by
  classical
  let nodes (k : Fin j) := (hnL k).trans (hnR k).symm
  let traces := loweringTraceEquiv nodes
  let expansions := L.expansionTrace.label.trans (traces.trans R.expansionTrace.label.symm)
  have he (β : Fin L.expansion.count) :
      R.expansionTrace.label (expansions β) = traces (L.expansionTrace.label β) := by
    simp [expansions]
  have hpivot (β) : L.expansion.pivot β = R.expansion.pivot (expansions β) := by
    rw [(hL.2 β).1, (hR.2 (expansions β)).1, he]
    rfl
  have hchild (β) : L.expansion.childAnswerSet β = R.expansion.childAnswerSet (expansions β) := by
    rw [(hL.2 β).2.1, (hR.2 (expansions β)).2.1, he]
    rfl
  have hanswer (β) : L.expansion.answerSet β = R.expansion.answerSet (expansions β) := by
    rw [(hL.2 β).2.2.1, (hR.2 (expansions β)).2.2.1, he]
    rfl
  have hcurrent (β) :
      (traces (L.expansionTrace.label β)).val.current = (L.expansionTrace.label β).val.current :=
    rfl
  have hweight (β) : L.expansion.weight β = R.expansion.weight (expansions β) := by
    rw [(hL.2 β).2.2.2.1, (hR.2 (expansions β)).2.2.2.1, he]
    apply prod_congr rfl
    intro k _
    have h := (loweringTraceEquiv_choices nodes (fun k => (hL.1 k).2) (fun k => (hR.1 k).2)
      (L.expansionTrace.label β) k).1
    have : traces = loweringTraceEquiv nodes := rfl
    rw [← this] at h
    rcases hl : (L.expansionTrace.label β).val.choice k with _ | ⟨s, x⟩ <;>
      rcases hr : (traces (L.expansionTrace.label β)).val.choice k with _ | ⟨s', x'⟩ <;>
      simp only [hl, hr, hcurrent] at h ⊢
    all_goals exact h
  have hentry (β) : L.expansion.entryMap β = R.expansion.entryMap (expansions β) := by
    rw [(hL.2 β).2.2.2.2, (hR.2 (expansions β)).2.2.2.2, he]
    congr 1
    apply congrArg List.ofFn
    funext k
    have h := (loweringTraceEquiv_choices nodes (fun k => (hL.1 k).2) (fun k => (hR.1 k).2)
      (L.expansionTrace.label β) k).2
    have : traces = loweringTraceEquiv nodes := rfl
    rw [← this] at h
    rcases hl : (L.expansionTrace.label β).val.choice k with _ | ⟨s, x⟩ <;>
      rcases hr : (traces (L.expansionTrace.label β)).val.choice k with _ | ⟨s', x'⟩ <;>
      simp only [hl, hr, hcurrent] at h ⊢
    all_goals exact h
  let points := nodeCongr hc
  let components := expansions.prodCongr
    ((Equiv.refl (Fin (stageFieldDegree (j + 1)))).prodCongr (points.prodCongr points))
  let labels := L.childTrace.label.trans (components.trans R.childTrace.label.symm)
  have hlabel (ρ) : R.childTrace.label (labels ρ) = components (L.childTrace.label ρ) := by
    simp [labels]
  have hparent (ρ) : R.childLabels.parent (labels ρ) = expansions (L.childLabels.parent ρ) := by
    rw [hcL.2 ρ, hcR.2 (labels ρ), hlabel]
    rfl
  refine
    { labels := labels
      pivot := fun ρ => (hpivot _).trans (congrArg R.expansion.pivot (hparent ρ).symm)
      childAnswerSet := fun ρ => (hchild _).trans (congrArg R.expansion.childAnswerSet (hparent ρ).symm)
      answerSet := fun ρ => (hanswer _).trans (congrArg R.expansion.answerSet (hparent ρ).symm)
      childFunctional := ?_
      childEntries := ?_
      bits := ?_ }
  · intro ρ side ψ
    rcases hl : L.childTrace.label ρ with ⟨β, i, left, right⟩
    have hr : R.childTrace.label (labels ρ) = (expansions β, i, points left, points right) := by
      rw [hlabel, hl]
      rfl
    unfold TwoChildrenTrace.childFunctional
    rw [hl, hr]
    cases side
    · simp only [Bool.false_eq_true, ite_false, points, ← interpolationWeight_nodeCongr _ _ hc]
    · simp only [hparent, ← hweight, ite_true, points, ← interpolationWeight_nodeCongr _ _ hc]
  · intro ρ side
    funext y u
    rcases hl : L.childTrace.label ρ with ⟨β, i, left, right⟩
    have hr : R.childTrace.label (labels ρ) = (expansions β, i, points left, points right) := by
      rw [hlabel, hl]
      rfl
    unfold TwoChildrenTrace.childEntries
    rw [hl, hr]
    dsimp only
    simp only [hparent, ← hpivot, ← hentry, points, nodeCongr_val]
  · intro ρ
    rcases hl : L.childTrace.label ρ with ⟨β, i, left, right⟩
    have hr : R.childTrace.label (labels ρ) = (expansions β, i, points left, points right) := by
      rw [hlabel, hl]
      rfl
    unfold timingStageBits
    rw [hl, hr]
    dsimp only
    rw [he]
    have hLower : timingLoweringBits (traces (L.expansionTrace.label β)).val =
        timingLoweringBits (L.expansionTrace.label β).val :=
      funext (loweringTraceEquiv_bits nodes (L.expansionTrace.label β))
    simp only [hLower, points, nodeCongr_val]
    rfl

end

end DesignPIR.Lib.RTimingFacts
