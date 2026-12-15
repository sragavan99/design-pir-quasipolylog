import DesignPIR.Lib.TruncStages.PrefixExpansion
import DesignPIR.Lib.RTrunc.StageLift

/-! # Expansion, support and count along the scheduled lowering prefixes -/

namespace DesignPIR.Lib.RTrunc

open Finset TruncStages

noncomputable section

def prefixSummand (choices : LagrangeFieldChoices) {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j}
    (t : TracePrefix j lowerings hn) (y : StageEntries (j + 1)) : StageField (j + 1) :=
  t.weight *
    (lagrangeTowerWith choices j).evalAnswerCoefficient (t.childAnswerSet false)
      ((t.entryMap y).pullback (lagrangeChildMap j t.pivot false)) *
    (lagrangeTowerWith choices j).evalAnswerCoefficient (t.childAnswerSet true)
      ((t.entryMap y).pullback (lagrangeChildMap j t.pivot true))

private theorem prefixSummand_snoc (choices : LagrangeFieldChoices) {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n + 1 ≤ j}
    (t : TracePrefix j lowerings (Nat.le_of_succ_le hn)) (b : StageAnswer j)
    (choice : LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)) (y : StageEntries (j + 1)) :
    prefixSummand choices (t.snoc (hn := hn) b choice) y =
      loweringChoiceWeight t.answer choice * prefixSummand choices t (loweringChoiceMap t.answer choice y) := by
  unfold prefixSummand
  rw [TracePrefix.weight_snoc, TracePrefix.entryMap_snoc]
  simp only [LinearMap.comp_apply, TracePrefix.snoc]
  ac_rfl

open Classical in
private theorem sum_loweringChoices {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    (ℓ : ℕ) (a b : StageAnswer j) (f : LoweringChoice data → StageField (j + 1)) :
    (∑ v : ValidLoweringStep data ℓ a, if v.1.1 = b then f v.1.2 else 0) =
      (if a.card < ℓ ∧ b = a then f none else 0) +
      if a.card = ℓ ∧ b ⊂ a then ∑ s ∈ b.powerset, ∑ x : data.nodes, f (some (s, x)) else 0 := by
  classical
  have hreindex :
      (∑ v : ValidLoweringStep data ℓ a, if v.1.1 = b then f v.1.2 else 0) =
        ∑ choice ∈ univ.filter (validLoweringChoice ℓ a b), f choice := by
    rw [← sum_filter]
    refine sum_bij' (fun v _ => v.1.2)
      (fun choice hc => ⟨(b, choice), (mem_filter.mp hc).2⟩) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2 ▸ v.2⟩
    · exact fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩
    · intro v hv
      exact Subtype.ext (Prod.ext (mem_filter.mp hv).2.symm rfl)
    · intro choice _
      rfl
    · intro v _
      rfl
  rw [hreindex, sum_filter, Fintype.sum_option, Fintype.sum_prod_type]
  have hnone : (if validLoweringChoice ℓ a b (none : LoweringChoice data) then f none else 0) =
      (if a.card < ℓ ∧ b = a then f none else 0) := by
    by_cases h : a.card < ℓ ∧ b = a <;> simp [validLoweringChoice, h]
  have hsome (s : StageAnswer j) (x : data.nodes) :
      (if validLoweringChoice ℓ a b (some (s, x)) then f (some (s, x)) else 0) =
        (if a.card = ℓ ∧ b ⊂ a ∧ s ⊆ b then f (some (s, x)) else 0) := by
    by_cases h : a.card = ℓ ∧ b ⊂ a ∧ s ⊆ b <;> simp [validLoweringChoice, h]
  simp_rw [hnone, hsome]
  apply congrArg (fun r : StageField (j + 1) => (if a.card < ℓ ∧ b = a then f none else 0) + r)
  by_cases h : a.card = ℓ ∧ b ⊂ a
  · rw [ite_eq_left h]
    have hsum (s : StageAnswer j) :
        (∑ x : data.nodes, if a.card = ℓ ∧ b ⊂ a ∧ s ⊆ b then f (some (s, x)) else 0) =
          if s ⊆ b then ∑ x : data.nodes, f (some (s, x)) else 0 := by
      by_cases hs : s ⊆ b <;> simp [h.1, h.2, hs]
    simp_rw [hsum]
    rw [← sum_filter]
    congr 1
    ext s
    simp
  · rw [ite_eq_right h]
    apply sum_eq_zero fun s _ => sum_eq_zero fun x _ => ?_
    exact ite_eq_right (fun hs => h ⟨hs.1, hs.2.1⟩)

open Classical in
/-- The expansion of a coefficient as a sum over prefixes with its requested current answer set. -/
private def prefixExpands (choices : LagrangeFieldChoices) {j n : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1))
    (hn : n ≤ j) : Prop :=
  ∀ (b : StageAnswer j), b.card ≤ loweringSize j n → ∀ y : StageEntries (j + 1),
    (lagrangeStagePolynomialWith choices (j + 1) n).evalAnswerCoefficient b y =
      ∑ t ∈ univ.filter (fun t : ValidPrefix j lowerings hn => t.1.answer = b), prefixSummand choices t.1 y

private theorem sum_loweringPrefix_snoc (choices : LagrangeFieldChoices) {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} (hn : n + 1 ≤ j)
    (b : StageAnswer j) (y : StageEntries (j + 1)) :
    (∑ t ∈ univ.filter (fun t : ValidPrefix j lowerings hn => t.1.answer = b), prefixSummand choices t.1 y) =
      ∑ t : ValidPrefix j lowerings (Nat.le_of_succ_le hn),
        ((if t.1.answer.card < loweringSize j n ∧ b = t.1.answer then prefixSummand choices t.1 y else 0) +
          if t.1.answer.card = loweringSize j n ∧ b ⊂ t.1.answer then
            ∑ s ∈ b.powerset, ∑ x : (lowerings ⟨n, Nat.lt_of_succ_le hn⟩).nodes,
              (lowerings ⟨n, Nat.lt_of_succ_le hn⟩).weight t.1.answer s x *
              prefixSummand choices t.1 ((lowerings ⟨n, Nat.lt_of_succ_le hn⟩).entryMap t.1.answer s x y)
          else 0) := by
  classical
  rw [sum_filter]
  let e := prefixSuccEquiv lowerings hn
  have h := Fintype.sum_equiv e.symm
    (fun v => if (e.symm v).1.answer = b then prefixSummand choices (e.symm v).1 y else 0)
    (fun t => if t.1.answer = b then prefixSummand choices t.1 y else 0) fun _ => rfl
  rw [← h, Fintype.sum_sigma]
  apply sum_congr rfl
  intro t _
  change (∑ v : ValidLoweringStep (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)
      (loweringSize j n) t.1.answer,
      if (t.1.snoc (hn := hn) v.1.1 v.1.2).answer = b then
        prefixSummand choices (t.1.snoc (hn := hn) v.1.1 v.1.2) y else 0) = _
  simp only [TracePrefix.answer_snoc, prefixSummand_snoc]
  rw [sum_loweringChoices _ _ _ (fun choice =>
    loweringChoiceWeight t.1.answer choice * prefixSummand choices t.1 (loweringChoiceMap t.1.answer choice y))]
  simp only [loweringChoiceWeight, loweringChoiceMap, LinearMap.id_apply, one_mul]

private theorem sum_reindex_by_answer {A T R : Type} [Fintype A] [Fintype T]
    [DecidableEq A] [AddCommMonoid R] (answer : T → A) (s : Finset A) (f : A → T → R) :
    (∑ a ∈ s, ∑ t ∈ univ.filter (fun t => answer t = a), f a t) =
      ∑ t ∈ univ.filter (fun t => answer t ∈ s), f (answer t) t := by
  classical
  rw [← sum_fiberwise_eq_sum_filter (s := (univ : Finset T)) (t := s) (g := answer)]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t ht
  rw [(mem_filter.mp ht).2]

private theorem prefixExpands_succ (choices : LagrangeFieldChoices) {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n + 1 ≤ j}
    (hL : (lowerings ⟨n, Nat.lt_of_succ_le hn⟩).ValidWith choices (loweringSize j n))
    (h : prefixExpands choices lowerings (Nat.le_of_succ_le hn)) :
    prefixExpands choices lowerings hn := by
  classical
  intro b hb y
  let L := lowerings ⟨n, Nat.lt_of_succ_le hn⟩
  let ℓ := loweringSize j n
  have hb' : b.card < ℓ := by dsimp only [ℓ, loweringSize] at hb ⊢; omega
  have hn' : loweringPrefix (j + 1) ℓ = n := by dsimp only [ℓ, loweringPrefix, loweringSize]; omega
  have he := hL.expansion b hb' y
  dsimp only at he
  rw [hn'] at he
  rw [he, sum_loweringPrefix_snoc choices, sum_add_distrib, h b hb'.le y]
  congr 1
  · rw [sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases ht : t.1.answer = b
    · simp [ht, show b.card < loweringSize j n from hb']
    · simp [ht, Ne.symm ht]
  · let P := ValidPrefix j lowerings (Nat.le_of_succ_le hn)
    let f (a : StageAnswer j) (t : P) :=
      ∑ s ∈ b.powerset, ∑ x : L.nodes, L.weight a s x * prefixSummand choices t.1 (L.entryMap a s x y)
    trans ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
      ∑ t ∈ univ.filter (fun t : P => t.1.answer = a), f a t
    · apply sum_congr rfl
      intro a ha
      have ha' := (mem_filter.mp ha).2.2
      simp_rw [h a ha'.le, mul_sum, f]
      let ts := univ.filter (fun t : P => t.1.answer = a)
      calc
        (∑ s ∈ b.powerset, ∑ x : L.nodes, ∑ t ∈ ts,
            L.weight a s x * prefixSummand choices t.1 (L.entryMap a s x y)) =
          ∑ s ∈ b.powerset, ∑ t ∈ ts, ∑ x : L.nodes,
            L.weight a s x * prefixSummand choices t.1 (L.entryMap a s x y) := by
          exact sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_comm
    · rw [sum_reindex_by_answer, sum_filter]
      simp only [mem_filter, mem_univ, true_and, and_comm, f, ℓ, L]
      apply sum_congr rfl
      intro t _
      by_cases ht : t.1.answer.card = loweringSize j n ∧ b ⊂ t.1.answer <;> simp [ht]


private theorem tracePrefix_expands_zero (htower : Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    (choices : LagrangeFieldChoices) {j : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1)) :
    prefixExpands choices lowerings (Nat.zero_le j) := by
  classical
  intro b _ y
  rw [evalAnswerCoefficient_cycleLift htower hcube choices, sum_filter]
  let e := prefixZeroEquiv lowerings
  have h := Fintype.sum_equiv e.symm
    (fun start => if (e.symm start).1.answer = b then prefixSummand choices (e.symm start).1 y else 0)
    (fun t => if t.1.answer = b then prefixSummand choices t.1 y else 0) fun _ => rfl
  rw [← h, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  let f (a : CappedAnswer j × CappedAnswer j) :=
    if lagrangeLiftedAnswerSet j p (fun side => if side then a.2.1 else a.1.1) = b then
      (lagrangeTowerWith choices j).evalAnswerCoefficient a.1.1 (y.pullback (lagrangeChildMap j p false)) *
        (lagrangeTowerWith choices j).evalAnswerCoefficient a.2.1 (y.pullback (lagrangeChildMap j p true))
    else 0
  trans ∑ a, f a
  · exact (Fintype.sum_prod_type f).symm
  refine (Fintype.sum_equiv (Equiv.boolArrowEquivProd (CappedAnswer j)) _ f (fun a => ?_)).symm
  dsimp only [f, Equiv.boolArrowEquivProd, Equiv.coe_fn_mk]
  simp only [e, prefixZeroEquiv_symm_answer, prefixSummand, prefixZeroEquiv_symm_weight,
    prefixZeroEquiv_symm_entryMap, LinearMap.id_apply, one_mul]
  have ha : (fun side => (a side).val) = fun side => if side then (a true).val else (a false).val := by
    funext side
    cases side <;> rfl
  have he : (lagrangeLiftedAnswerSet j p (fun side => (a side).val) = b) ↔
      (lagrangeLiftedAnswerSet j p (fun side => if side then (a true).val else (a false).val) = b) := by
    rw [← ha]
  apply ite_congr (propext he)
  · intro _
    rfl
  · intro _
    rfl

private theorem tracePrefix_expands (htower : Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    (choices : LagrangeFieldChoices) {j n : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1))
    (hL : ∀ k : Fin j, (lowerings k).ValidWith choices (loweringSize j k.val)) (hn : n ≤ j) :
    prefixExpands choices lowerings hn := by
  induction n with
  | zero => exact tracePrefix_expands_zero htower hcube choices lowerings
  | succ n ih => exact prefixExpands_succ choices (hL _) (ih (Nat.le_of_succ_le hn))

open Classical in
theorem tracePrefix_expands_tower (htower : Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    (choices : LagrangeFieldChoices) {j : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1))
    (hL : ∀ k : Fin j, (lowerings k).ValidWith choices (loweringSize j k.val))
    (b : StageAnswer j) (y : StageEntries (j + 1)) :
    (lagrangeTowerWith choices (j + 1)).evalAnswerCoefficient b y =
      ∑ t ∈ univ.filter (fun t : ValidPrefix j lowerings (Nat.le_refl j) => t.1.answer = b),
        prefixSummand choices t.1 y := by
  classical
  have hsize : loweringSize j j = j + 1 := by unfold loweringSize; omega
  by_cases hb : b.card ≤ j + 1
  · exact tracePrefix_expands htower hcube choices lowerings hL (Nat.le_refl j) b (hsize.symm ▸ hb) y
  · unfold MLPoly.evalAnswerCoefficient
    have hterms : (lagrangeTowerWith choices (j + 1)).terms.filter (fun m => m.1 = b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun m hm => hb ?_
      have ⟨hm₀, hm₁⟩ := mem_filter.mp hm
      rw [← hm₁]
      exact (htower choices (j + 1)).2.2.1 _ (mem_image_of_mem Prod.fst hm₀)
    rw [hterms, sum_empty]
    symm
    refine sum_eq_zero fun t ht => False.elim (hb ?_)
    have hc := t.1.answer_card_le t.2
    rw [hsize, (mem_filter.mp ht).2] at hc
    exact hc

private theorem dependsOn_comp {R S T X : Type} [DecidableEq X]
    {M : EntryVector R X → EntryVector S X} {c : EntryVector S X → T} {u a : Finset X}
    (hM : ∀ v, EntryVector.DependsOn (fun y => M y v) (extendedEntryIndices v a))
    (hc : EntryVector.DependsOn c (extendedEntryIndices u a)) :
    EntryVector.DependsOn (c ∘ M) (extendedEntryIndices u a) := by
  intro y z h
  apply hc
  intro v hv
  obtain ⟨s, hs, rfl⟩ := mem_extendedEntryIndices.mp hv
  apply hM
  intro q hq
  obtain ⟨t, ht, rfl⟩ := mem_extendedEntryIndices.mp hq
  apply h
  exact mem_extendedEntryIndices.mpr ⟨s ∪ t, union_subset hs ht, (union_assoc u s t).symm⟩

private theorem loweringChoice_coordinate_support {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    {choices : LagrangeFieldChoices} {ℓ : ℕ} {a b A : StageAnswer j}
    {choice : LoweringChoice data} (hd : data.ValidWith choices ℓ)
    (hs : a ⊆ A) (hc : validLoweringChoice ℓ a b choice) (u : StageAnswer j) :
    EntryVector.DependsOn (fun y => loweringChoiceMap a choice y u) (extendedEntryIndices u A) := by
  intro y z h
  rcases choice with _ | ⟨s, x⟩
  · apply h u
    exact mem_extendedEntryIndices.mpr ⟨∅, empty_subset _, union_empty _⟩
  · apply hd.coordinate_support a hc.1 b hc.2.1 s hc.2.2 x u y z
    intro v hv
    apply h v
    apply mem_extendedEntryIndices.mpr
    obtain rfl | ⟨p, hp, rfl⟩ := mem_insert.mp hv |>.imp id mem_image.mp
    · exact ⟨∅, empty_subset _, union_empty _⟩
    · exact ⟨{p}, singleton_subset_iff.mpr (hs hp), union_singleton p u⟩

theorem prefixCoordinateSupport {choices : LagrangeFieldChoices} {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j}
    (hl : ∀ i : Fin j, (lowerings i).ValidWith choices (loweringSize j i.val))
    (t : ValidPrefix j lowerings hn) (u : StageAnswer j) :
    EntryVector.DependsOn (fun y => t.1.entryMap y u)
      (extendedEntryIndices u t.1.liftedAnswer) := by
  induction n with
  | zero =>
    intro y z hyz
    apply hyz u
    exact mem_extendedEntryIndices.mpr ⟨∅, empty_subset _, union_empty _⟩
  | succ n ih =>
    let e := prefixSuccEquiv lowerings hn
    obtain ⟨⟨prev, q⟩, rfl⟩ := e.symm.surjective t
    change EntryVector.DependsOn
      (fun y => (prev.1.snoc (hn := hn) q.1.1 q.1.2).entryMap y u)
      (extendedEntryIndices u prev.1.liftedAnswer)
    rw [TracePrefix.entryMap_snoc]
    apply dependsOn_comp (c := fun y => prev.1.entryMap y u)
    · exact loweringChoice_coordinate_support (hl ⟨n, Nat.lt_of_succ_le hn⟩)
        (prev.1.current_subset_lifted prev.2 _) q.2
    · exact ih prev

private def loweringStepCode {j ℓ : ℕ} {data : LoweringInterpolationData (j + 1)}
    {a : StageAnswer j} :
    ValidLoweringStep data ℓ a → Option (a.powerset × a.powerset × data.nodes)
  | ⟨(_, none), _⟩ => none
  | ⟨(b, some (s, x)), h⟩ => some
      (⟨b, mem_powerset.mpr h.2.1.le⟩, ⟨s, mem_powerset.mpr (h.2.2.trans h.2.1.le)⟩, x)

private theorem lowering_step_code_injective {j ℓ : ℕ}
    {data : LoweringInterpolationData (j + 1)} {a : StageAnswer j} :
    Function.Injective (loweringStepCode (data := data) (ℓ := ℓ) (a := a)) := by
  rintro ⟨⟨b, c⟩, hb⟩ ⟨⟨b', c'⟩, hb'⟩ h
  rcases c with _ | ⟨s, x⟩ <;> rcases c' with _ | ⟨s', x'⟩
  · exact Subtype.ext (Prod.ext (hb.2.trans hb'.2.symm) rfl)
  · cases h
  · cases h
  · simp only [loweringStepCode, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (by simpa only [Prod.mk.injEq, Option.some.injEq] using h)

private theorem card_valid_lowering_step_le {choices : LagrangeFieldChoices} {j ℓ : ℕ}
    {data : LoweringInterpolationData (j + 1)} (hd : data.ValidWith choices ℓ)
    {a : StageAnswer j} (ha : a.card ≤ 2 * j + 1) :
    Fintype.card (ValidLoweringStep data ℓ a) ≤ 2 ^ (6 * (j + 1)) := by
  have hcard := Fintype.card_le_of_injective _ (lowering_step_code_injective (data := data)
    (ℓ := ℓ) (a := a))
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, card_powerset] at hcard
  have hp : 2 ^ a.card ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by decide) ha
  have hx : data.nodes.card ≤ 2 ^ (2 * (j + 1) + 1) := hd.nodes_card_le.trans hd.bound_le
  calc
    _ ≤ 2 ^ a.card * (2 ^ a.card * data.nodes.card) + 1 := hcard
    _ ≤ 2 ^ (2 * j + 1) * (2 ^ (2 * j + 1) * 2 ^ (2 * (j + 1) + 1)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hp (Nat.mul_le_mul hp hx)) 1
    _ = 2 ^ (6 * j + 5) + 1 := by
      rw [← pow_add, ← pow_add]
      congr 2
      omega
    _ ≤ _ := by
      rw [show 6 * (j + 1) = 6 * j + 5 + 1 by omega, pow_succ 2 (6 * j + 5), mul_two]
      exact Nat.add_le_add_left (Nat.one_le_pow (6 * j + 5) 2 (by decide)) _

private theorem card_trace_start_le
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k) (j : ℕ) :
    Fintype.card (TraceStart j) ≤ 2 ^ ((j + 2) + 2 * ((j + 1) * j)) := by
  have hw : lagrangeWidth j + 1 = 2 ^ (j + 1) :=
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hdict' := hdict (lagrangeWidth j) j
  rw [hw, ← pow_mul] at hdict'
  have hp : lagrangeWidth (j + 1) ≤ 2 ^ (j + 2) := Nat.sub_le _ _
  have hadd : 2 * ((j + 1) * j) = (j + 1) * j + (j + 1) * j := two_mul _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, pow_two, hadd, pow_add 2 (j + 2), pow_add 2 ((j + 1) * j)]
  exact Nat.mul_le_mul hp (Nat.mul_le_mul hdict' hdict')

private theorem card_valid_prefix_le
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
    {choices : LagrangeFieldChoices} {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (hL : ∀ i : Fin j, (lowerings i).ValidWith choices (loweringSize j i.val)) (hn : n ≤ j) :
    Fintype.card (ValidPrefix j lowerings hn) ≤
      2 ^ ((j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * n) := by
  induction n with
  | zero =>
    rw [Fintype.card_congr (prefixZeroEquiv lowerings)]
    exact card_trace_start_le hdict j
  | succ n ih =>
    rw [Fintype.card_congr (prefixSuccEquiv lowerings hn), Fintype.card_sigma]
    have hexp : (j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * (n + 1) =
        ((j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * n) + 6 * (j + 1) := by ring
    rw [hexp, pow_add]
    calc
      _ ≤ ∑ _ : ValidPrefix j lowerings (Nat.le_of_succ_le hn), 2 ^ (6 * (j + 1)) := by
        apply sum_le_sum
        intro t _
        apply card_valid_lowering_step_le (hL ⟨n, Nat.lt_of_succ_le hn⟩)
        exact (t.1.answer_card_le t.2).trans (by unfold loweringSize; omega)
      _ = Fintype.card (ValidPrefix j lowerings (Nat.le_of_succ_le hn)) *
          2 ^ (6 * (j + 1)) := by
        rw [sum_const, card_univ, Nat.nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hn))

/-- The full trace count combines the pivot, the two capped sets, and a logarithmic
bound of `6 * (j + 1)` per lowering choice. -/
theorem card_valid_full_prefix_le
    (hdict : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
    {choices : LagrangeFieldChoices} {j : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (hL : ∀ i : Fin j, (lowerings i).ValidWith choices (loweringSize j i.val)) :
    Fintype.card (ValidPrefix j lowerings (Nat.le_refl j)) ≤ 2 ^ ((j + 2) + 8 * (j + 1) * j) := by
  have hexp : (j + 2) + 2 * ((j + 1) * j) + 6 * (j + 1) * j =
      (j + 2) + 8 * (j + 1) * j := by ring
  simpa only [hexp] using card_valid_prefix_le hdict hL (Nat.le_refl j)

end

end DesignPIR.Lib.RTrunc
