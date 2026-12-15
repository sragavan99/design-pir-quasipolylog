import DesignPIR.Lib.TruncStages.Prefixes
import DesignPIR.Lib.TruncStages.CycleLift

/-! Coefficient expansion along successive prefixes of a lowering trace. -/

namespace DesignPIR.Lib.TruncStages

open Finset

noncomputable section

def TracePrefix.summand {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j}
    (t : TracePrefix j lowerings hn) (y : StageEntries (j + 1)) : StageField (j + 1) :=
  t.weight *
    (lagrangeTower j).evalAnswerCoefficient (t.childAnswerSet false)
      ((t.entryMap y).pullback (lagrangeChildMap j t.pivot false)) *
    (lagrangeTower j).evalAnswerCoefficient (t.childAnswerSet true)
      ((t.entryMap y).pullback (lagrangeChildMap j t.pivot true))

theorem TracePrefix.summand_snoc {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n + 1 ≤ j}
    (t : TracePrefix j lowerings (Nat.le_of_succ_le hn)) (b : StageAnswer j)
    (choice : LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)) (y : StageEntries (j + 1)) :
    (t.snoc (hn := hn) b choice).summand y =
      loweringChoiceWeight t.answer choice * t.summand (loweringChoiceMap t.answer choice y) := by
  unfold TracePrefix.summand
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
def TracePrefix.Expands {j n : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1))
    (hn : n ≤ j) : Prop :=
  ∀ (b : StageAnswer j), b.card ≤ loweringSize j n → ∀ y : StageEntries (j + 1),
    (lagrangeStagePolynomial (j + 1) n).evalAnswerCoefficient b y =
      ∑ t ∈ univ.filter (fun t : ValidPrefix j lowerings hn => t.1.answer = b), t.1.summand y

private theorem sum_loweringPrefix_snoc {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} (hn : n + 1 ≤ j)
    (b : StageAnswer j) (y : StageEntries (j + 1)) :
    (∑ t ∈ univ.filter (fun t : ValidPrefix j lowerings hn => t.1.answer = b), t.1.summand y) =
      ∑ t : ValidPrefix j lowerings (Nat.le_of_succ_le hn),
        ((if t.1.answer.card < loweringSize j n ∧ b = t.1.answer then t.1.summand y else 0) +
          if t.1.answer.card = loweringSize j n ∧ b ⊂ t.1.answer then
            ∑ s ∈ b.powerset, ∑ x : (lowerings ⟨n, Nat.lt_of_succ_le hn⟩).nodes,
              (lowerings ⟨n, Nat.lt_of_succ_le hn⟩).weight t.1.answer s x *
              t.1.summand ((lowerings ⟨n, Nat.lt_of_succ_le hn⟩).entryMap t.1.answer s x y)
          else 0) := by
  classical
  rw [sum_filter]
  let e := prefixSuccEquiv lowerings hn
  have h := Fintype.sum_equiv e.symm
    (fun v => if (e.symm v).1.answer = b then (e.symm v).1.summand y else 0)
    (fun t => if t.1.answer = b then t.1.summand y else 0) fun _ => rfl
  rw [← h, Fintype.sum_sigma]
  apply sum_congr rfl
  intro t _
  change (∑ v : ValidLoweringStep (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)
      (loweringSize j n) t.1.answer,
      if (t.1.snoc (hn := hn) v.1.1 v.1.2).answer = b then
        (t.1.snoc (hn := hn) v.1.1 v.1.2).summand y else 0) = _
  simp only [TracePrefix.answer_snoc, TracePrefix.summand_snoc]
  rw [sum_loweringChoices _ _ _ (fun choice =>
    loweringChoiceWeight t.1.answer choice * t.1.summand (loweringChoiceMap t.1.answer choice y))]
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

theorem TracePrefix.Expands.succ {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n + 1 ≤ j}
    (hL : (lowerings ⟨n, Nat.lt_of_succ_le hn⟩).Valid (loweringSize j n))
    (h : TracePrefix.Expands lowerings (Nat.le_of_succ_le hn)) :
    TracePrefix.Expands lowerings hn := by
  classical
  intro b hb y
  let L := lowerings ⟨n, Nat.lt_of_succ_le hn⟩
  let ℓ := loweringSize j n
  have hb' : b.card < ℓ := by dsimp only [ℓ, loweringSize] at hb ⊢; omega
  have hn' : loweringPrefix (j + 1) ℓ = n := by dsimp only [ℓ, loweringPrefix, loweringSize]; omega
  have he := hL.expansion b hb' y
  dsimp only at he
  rw [hn'] at he
  rw [he, sum_loweringPrefix_snoc, sum_add_distrib, h b hb'.le y]
  congr 1
  · rw [sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases ht : t.1.answer = b
    · simp [ht, show b.card < loweringSize j n from hb']
    · simp [ht, Ne.symm ht]
  · let P := ValidPrefix j lowerings (Nat.le_of_succ_le hn)
    let f (a : StageAnswer j) (t : P) :=
      ∑ s ∈ b.powerset, ∑ x : L.nodes, L.weight a s x * t.1.summand (L.entryMap a s x y)
    trans ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
      ∑ t ∈ univ.filter (fun t : P => t.1.answer = a), f a t
    · apply sum_congr rfl
      intro a ha
      have ha' := (mem_filter.mp ha).2.2
      simp_rw [h a ha'.le, mul_sum, f]
      let ts := univ.filter (fun t : P => t.1.answer = a)
      calc
        (∑ s ∈ b.powerset, ∑ x : L.nodes, ∑ t ∈ ts,
            L.weight a s x * t.1.summand (L.entryMap a s x y)) =
          ∑ s ∈ b.powerset, ∑ t ∈ ts, ∑ x : L.nodes,
            L.weight a s x * t.1.summand (L.entryMap a s x y) := by
          exact sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_comm
    · rw [sum_reindex_by_answer, sum_filter]
      simp only [mem_filter, mem_univ, true_and, and_comm, f, ℓ, L]
      apply sum_congr rfl
      intro t _
      by_cases ht : t.1.answer.card = loweringSize j n ∧ b ⊂ t.1.answer <;> simp [ht]


theorem tracePrefix_expands_zero (htower : Legacy.Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    {j : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1)) :
    TracePrefix.Expands lowerings (Nat.zero_le j) := by
  classical
  intro b _ y
  rw [evalAnswerCoefficient_cycleLift htower hcube, sum_filter]
  let e := prefixZeroEquiv lowerings
  have h := Fintype.sum_equiv e.symm
    (fun start => if (e.symm start).1.answer = b then (e.symm start).1.summand y else 0)
    (fun t => if t.1.answer = b then t.1.summand y else 0) fun _ => rfl
  rw [← h, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  let f (a : CappedAnswer j × CappedAnswer j) :=
    if lagrangeLiftedAnswerSet j p (fun side => if side then a.2.1 else a.1.1) = b then
      (lagrangeTower j).evalAnswerCoefficient a.1.1 (y.pullback (lagrangeChildMap j p false)) *
        (lagrangeTower j).evalAnswerCoefficient a.2.1 (y.pullback (lagrangeChildMap j p true))
    else 0
  trans ∑ a, f a
  · exact (Fintype.sum_prod_type f).symm
  refine (Fintype.sum_equiv (Equiv.boolArrowEquivProd (CappedAnswer j)) _ f (fun a => ?_)).symm
  dsimp only [f, Equiv.boolArrowEquivProd, Equiv.coe_fn_mk]
  simp only [e, prefixZeroEquiv_symm_answer, TracePrefix.summand, prefixZeroEquiv_symm_weight,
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

theorem tracePrefix_expands (htower : Legacy.Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    {j n : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1))
    (hL : ∀ k : Fin j, (lowerings k).Valid (loweringSize j k.val)) (hn : n ≤ j) :
    TracePrefix.Expands lowerings hn := by
  induction n with
  | zero => exact tracePrefix_expands_zero htower hcube lowerings
  | succ n ih => exact TracePrefix.Expands.succ (hL _) (ih (Nat.le_of_succ_le hn))

open Classical in
theorem tracePrefix_expands_tower (htower : Legacy.Statements.lem_tower) (hcube : Statements.lem_boolean_cube)
    {j : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1))
    (hL : ∀ k : Fin j, (lowerings k).Valid (loweringSize j k.val))
    (b : StageAnswer j) (y : StageEntries (j + 1)) :
    (lagrangeTower (j + 1)).evalAnswerCoefficient b y =
      ∑ t ∈ univ.filter (fun t : ValidPrefix j lowerings (Nat.le_refl j) => t.1.answer = b),
        t.1.summand y := by
  classical
  have hsize : loweringSize j j = j + 1 := by unfold loweringSize; omega
  by_cases hb : b.card ≤ j + 1
  · exact tracePrefix_expands htower hcube lowerings hL (Nat.le_refl j) b (hsize.symm ▸ hb) y
  · unfold MLPoly.evalAnswerCoefficient
    have hterms : (lagrangeTower (j + 1)).terms.filter (fun m => m.1 = b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun m hm => hb ?_
      have ⟨hm₀, hm₁⟩ := mem_filter.mp hm
      rw [← hm₁]
      exact (htower (j + 1)).2.2.1 _ (mem_image_of_mem Prod.fst hm₀)
    rw [hterms, sum_empty]
    symm
    refine sum_eq_zero fun t ht => False.elim (hb ?_)
    have hc := t.1.answer_card_le t.2
    rw [hsize, (mem_filter.mp ht).2] at hc
    exact hc

end

end DesignPIR.Lib.TruncStages
