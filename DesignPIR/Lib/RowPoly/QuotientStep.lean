import DesignPIR.Lib.RowPoly.Evaluation

/-! Passing a difference with at most one detecting form to the quotient (“Interpolation identities from flags”). -/

namespace DesignPIR.Lib.RowPoly

open Finset

variable {V I X : Type} [AddCommGroup V] [Module F2 V]
  [AddCommGroup X]

private theorem cubeCoeff_option_difference {J : Type} [DecidableEq J]
    (f : (Option J → F2) → X) (R : Finset J) :
    cubeCoeff (fun x => f (fun i => i.elim 0 x) + f (fun i => i.elim 1 x)) R =
      cubeCoeff f (insert none (R.map Function.Embedding.some)) := by
  let e : J ↪ Option J := Function.Embedding.some
  have hnone : none ∉ R.map e := by simp [e]
  have hmap : (R.map e).powerset = R.powerset.map (Finset.mapEmbedding e).toEmbedding := by
    simp only [Finset.map_eq_image, Finset.powerset_image, RelEmbedding.coe_toEmbedding]
    congr 1
    funext U
    exact (Finset.map_eq_image e U).symm
  rw [cubeCoeff, cubeCoeff, sum_powerset_insert hnone, hmap, sum_map, sum_map, sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intro U _ <;> congr 1 <;> funext i <;> cases i <;>
    simp [ind, e]

private theorem cube_degree_option_difference {J : Type} [Fintype J] [DecidableEq J]
    {f : (Option J → F2) → X} {k : ℕ} (hf : cubeDeg f ≤ ((k + 1 : ℕ) : WithBot ℕ)) :
    cubeDeg (fun x => f (fun i => i.elim 0 x) + f (fun i => i.elim 1 x)) ≤ (k : WithBot ℕ) := by
  apply (cube_degrees_le_iff_coefficients _ k).2
  intro R hR
  rw [cubeCoeff_option_difference]
  apply (cube_degrees_le_iff_coefficients f (k + 1)).1 hf
  rw [card_insert_of_notMem (by simp), card_map]
  omega

variable [Module F2 X]

private theorem cube_degree_direction_difference {J K : Type}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (b : Module.Basis J F2 V) (f : V → X) {k : ℕ}
    (hf : cubeDeg (fun z => f (b.equivFun.symm z)) ≤ ((k + 1 : ℕ) : WithBot ℕ))
    (s : (K → F2) →ₗ[F2] V) (w : V) :
    cubeDeg (fun z => f (s z) + f (s z + w)) ≤ (k : WithBot ℕ) := by
  let r : (Option K → F2) →ₗ[F2] (K → F2) :=
    LinearMap.pi fun i => LinearMap.proj (some i)
  let l : (Option K → F2) →ₗ[F2] V := s.comp r + (LinearMap.proj none).smulRight w
  let A := b.equivFun.toLinearMap.comp l
  have hl : cubeDeg (fun z => f (l z)) ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
    have hA := (DesignPIR.lem_boolean_cube.2.1 J X (fun z => f (b.equivFun.symm z))).2.2.2
      (Option K) A.toAffineMap
    simpa only [A, LinearMap.coe_toAffineMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hA.trans hf
  have hrest (a : F2) (z : K → F2) : r (fun i => i.elim a z) = z := rfl
  simpa [l, hrest] using cube_degree_option_difference hl

namespace Difference

variable (δ : Difference V I)

private noncomputable def extendForms (τ : δ.QuotientIndex → Dual δ.PointQuotient) : I → Dual V :=
  fun i => if hi : δ.forms i δ.direction = 0 then
    (τ ⟨i, hi⟩).comp (F2 ∙ δ.direction).mkQ
  else δ.forms i

private theorem extendForms_quotientForms : δ.extendForms δ.quotientForms = δ.forms := by
  funext i
  by_cases hi : δ.forms i δ.direction = 0
  · simp only [extendForms, dite_eq_left hi, quotientForms, Submodule.liftQ_mkQ]
  · simp only [extendForms, dite_eq_right hi]

private noncomputable def restrictPointFunction (g : PointFunction V I X) (x : V) :
    MultilinearMap (RingHom.id F2) (fun _ : δ.QuotientIndex => Dual δ.PointQuotient) X :=
  ((g x).domDomRestrict (fun i => δ.forms i δ.direction = 0) (fun i => δ.forms i.1)).compLinearMap
    (fun _ => (F2 ∙ δ.direction).mkQ.dualMap)

private theorem restrictPointFunction_apply (g : PointFunction V I X) (x : V)
    (τ : δ.QuotientIndex → Dual δ.PointQuotient) :
    δ.restrictPointFunction g x τ = g x (δ.extendForms τ) := rfl

private noncomputable def quotientPointFunction (s : δ.PointQuotient →ₗ[F2] V)
    (g : PointFunction V I X) : PointFunction δ.PointQuotient δ.QuotientIndex X :=
  fun q => δ.restrictPointFunction g (s q) + δ.restrictPointFunction g (s q + δ.direction)

private theorem quotientPointFunction_apply (s : δ.PointQuotient →ₗ[F2] V)
    (g : PointFunction V I X) (q : δ.PointQuotient) (τ : δ.QuotientIndex → Dual δ.PointQuotient) :
    δ.quotientPointFunction s g q τ =
      g (s q) (δ.extendForms τ) + g (s q + δ.direction) (δ.extendForms τ) := rfl

private theorem quotientPointFunction_degree [FiniteDimensional F2 V]
    (s : δ.PointQuotient →ₗ[F2] V) {g : PointFunction V I X} {k : ℕ}
    (hg : point_degree_at_most (k + 1) g) :
    point_degree_at_most k (δ.quotientPointFunction s g) := by
  intro τ
  let b := Module.finBasis F2 δ.PointQuotient
  have hd := cube_degree_direction_difference (Module.finBasis F2 V)
    (fun x => g x (δ.extendForms τ)) (hg (δ.extendForms τ))
    (s.comp b.equivFun.symm.toLinearMap) δ.direction
  simpa only [quotientPointFunction_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, b] using hd

private theorem mkQ_add_direction (x : V) :
    (F2 ∙ δ.direction).mkQ (x + δ.direction) = (F2 ∙ δ.direction).mkQ x := by
  rw [map_add, Submodule.mkQ_apply _ δ.direction]
  rw [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self δ.direction), add_zero]

private theorem add_direction_eq_y : δ.x + δ.direction = δ.y := by
  rw [direction, ← add_assoc, add_self_eq_zero_of_module, zero_add]

omit [Module F2 X] in
/-- Translation along a quotient fiber either preserves or swaps the two summands. -/
private theorem difference_eq_of_mkQ_eq (f : V → X) {x y : V}
    (hxy : (F2 ∙ δ.direction).mkQ x = (F2 ∙ δ.direction).mkQ y) :
    f x + f (x + δ.direction) = f y + f (y + δ.direction) := by
  have hs : x - y ∈ F2 ∙ δ.direction := by
    rw [← Submodule.ker_mkQ (p := F2 ∙ δ.direction), LinearMap.mem_ker, map_sub, hxy, sub_self]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs
  have h : ∀ a : F2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl
  · have hxy' : x = y := sub_eq_zero.mp (by simpa only [zero_smul] using ha.symm)
    rw [hxy']
  · have hxy' : x = y + δ.direction := by
      rw [one_smul] at ha
      rw [ha, add_sub_cancel]
    rw [hxy', add_assoc, add_self_eq_zero_of_module, add_zero, add_comm]

private theorem quotientPointFunction_quotientEvaluation
    (s : δ.PointQuotient →ₗ[F2] V)
    (hs : ∀ u, (F2 ∙ δ.direction).mkQ (s u) = u) (g : PointFunction V I X) :
    δ.quotientPointFunction s g δ.quotientEvaluation.1 δ.quotientEvaluation.2 = δ.apply g := by
  simp only [quotientEvaluation, quotientPointFunction_apply, extendForms_quotientForms,
    Difference.apply]
  have h := δ.difference_eq_of_mkQ_eq (fun x => g x δ.forms) (hs ((F2 ∙ δ.direction).mkQ δ.x))
  simpa only [add_direction_eq_y] using h

private theorem detectionCount_extendForms_le [Fintype I] {x : V} {q : δ.PointQuotient}
    (hx : (F2 ∙ δ.direction).mkQ x = q) (τ : δ.QuotientIndex → Dual δ.PointQuotient) :
    detectionCount (x, δ.extendForms τ) ≤ detectionCount (q, τ) + δ.count := by
  classical
  let p : I → Prop := fun i => δ.forms i δ.direction = 0
  let a : Finset I := univ.filter fun i => δ.extendForms τ i x ≠ 0
  let b : Finset δ.QuotientIndex := univ.filter fun i => τ i q ≠ 0
  have hap : a.filter p = b.map (Function.Embedding.subtype p) := by
    ext i
    by_cases hi : p i
    · have hi' : δ.forms i δ.direction = 0 := hi
      have hform : δ.extendForms τ i x = τ ⟨i, hi⟩ q := by
        unfold extendForms
        rw [dite_eq_left hi', LinearMap.comp_apply, hx]
      have hmem : i ∈ b.map (Function.Embedding.subtype p) ↔ (⟨i, hi⟩ : δ.QuotientIndex) ∈ b :=
        Finset.mem_map' (Function.Embedding.subtype p) (a := ⟨i, hi⟩) (s := b)
      rw [hmem]
      simp only [a, b, mem_filter, mem_univ, true_and, hi, and_true, hform]
    · have hi' : δ.forms i δ.direction ≠ 0 := hi
      simp only [a, mem_filter, mem_univ, true_and]
      exact iff_of_false (fun h => hi h.2) fun h => hi (property_of_mem_map_subtype b h)
  have han : (a.filter (fun i => ¬ p i)).card ≤ δ.count := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  change a.card ≤ b.card + δ.count
  rw [← card_filter_add_card_filter_not (s := a) p, hap, card_map]
  exact Nat.add_le_add_left han _

private noncomputable def liftEvaluation (s : δ.PointQuotient →ₗ[F2] V)
    (t : Evaluation δ.PointQuotient δ.QuotientIndex) : List (Evaluation V I) :=
  [(s t.1, δ.extendForms t.2), (s t.1 + δ.direction, δ.extendForms t.2)]

private theorem evaluationSum_liftEvaluation (s : δ.PointQuotient →ₗ[F2] V)
    (Lq : List (Evaluation δ.PointQuotient δ.QuotientIndex)) (g : PointFunction V I X) :
    evaluationSum (Lq.flatMap (δ.liftEvaluation s)) g =
      evaluationSum Lq (δ.quotientPointFunction s g) := by
  induction Lq with
  | nil => rfl
  | cons t Lq ih =>
    simp only [List.flatMap_cons, liftEvaluation, evaluationSum, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons, quotientPointFunction_apply] at ih ⊢
    rw [ih, add_assoc]

end Difference

/-- A quotient evaluation expansion lifts to the original difference with one additional
detecting slot allowed (“Interpolation identities from flags”, `lem:quotient-step`). -/
theorem quotient_step [FiniteDimensional F2 V] [Fintype I] {k : ℕ} {δ : Difference V I}
    (_hdir : δ.direction ≠ 0) (hcount : δ.count ≤ 1)
    (Lq : List (Evaluation δ.PointQuotient δ.QuotientIndex))
    (hLq : is_evaluation_expansion k δ.quotientEvaluation Lq) :
    ∃ L : List (Evaluation V I), (∀ t ∈ L, detectionCount t ≤ k + 1) ∧
      ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
        point_degree_at_most (k + 1) g → δ.apply g = evaluationSum L g := by
  let p := (F2 ∙ δ.direction).mkQ
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2
    (F2 ∙ δ.direction).mkQ_surjective)
  have hp (q : δ.PointQuotient) : (F2 ∙ δ.direction).mkQ (s q) = q :=
    LinearMap.congr_fun hs q
  refine ⟨Lq.flatMap (δ.liftEvaluation s), ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, htu⟩ := List.mem_flatMap.mp ht
    have h₁ := δ.detectionCount_extendForms_le (hp u.1) u.2
    have h₂ := δ.detectionCount_extendForms_le
      ((δ.mkQ_add_direction (s u.1)).trans (hp u.1)) u.2
    have hbound := Nat.add_le_add (hLq.1 u hu) hcount
    simp only [Difference.liftEvaluation, List.mem_cons, List.mem_nil_iff, or_false] at htu
    rcases htu with rfl | rfl
    · exact h₁.trans hbound
    · exact h₂.trans hbound
  · intro Y _ _ g hg
    rw [δ.evaluationSum_liftEvaluation, ← δ.quotientPointFunction_quotientEvaluation s hp g]
    exact hLq.2 Y (δ.quotientPointFunction s g) (δ.quotientPointFunction_degree s hg)

end DesignPIR.Lib.RowPoly
