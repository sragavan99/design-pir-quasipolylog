import DesignPIR.Defs.Designs

/-! Consecutive-layer interpolation on the Boolean cube (“Interpolation identities from flags”). -/

namespace DesignPIR.Lib.RowPoly

open Finset

section

variable {I : Type} [DecidableEq I]

/-- Evaluation at the indicator of `z` using the coefficients below degree `d`. -/
private def lowEval {X : Type} [AddCommMonoid X] (d : ℕ) (c : Finset I → X)
    (z : Finset I) : X :=
  ∑ S ∈ z.powerset.filter (fun S => S.card < d), c S

private theorem sum_map_toList {α X : Type} [AddCommMonoid X] (s : Finset α) (f : α → X) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  change (s.toList.map f).sum = (s.val.map f).sum
  rw [← Finset.coe_toList s]
  rfl

private theorem sum_map_flatMap {α β X : Type} [AddCommMonoid X] (L : List α)
    (p : α → List β) (f : β → X) :
    ((L.flatMap p).map f).sum = (L.map fun a => ((p a).map f).sum).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

private theorem lowEval_eq_sum_ite [Fintype I] {X : Type} [AddCommMonoid X]
    (d : ℕ) (c : Finset I → X) (z : Finset I) :
    lowEval d c z = ∑ S : Finset I, if S.card < d ∧ S ⊆ z then c S else 0 := by
  rw [lowEval, ← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, and_comm]

/-- The low-degree part sums to zero on the free coordinates in `T`. Each
monomial omits a coordinate in `T`, so its two values at that coordinate cancel. -/
private theorem sum_lowEval_subcube_eq_zero [Fintype I] {X : Type} [AddCommGroup X] [Module F2 X]
    (d : ℕ) (c : Finset I → X) (z T : Finset I) (hT : T.card = d) :
    (∑ R ∈ T.powerset, lowEval d c (z ∪ R)) = 0 := by
  simp_rw [lowEval_eq_sum_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S _
  by_cases hS : S.card < d
  · simp only [hS, true_and]
    have hnsub : ¬ T ⊆ S := fun h => (not_le_of_gt hS) (hT ▸ Finset.card_le_card h)
    obtain ⟨p, hpT, hpS⟩ := Finset.not_subset.mp hnsub
    rw [← Finset.insert_erase hpT, Finset.sum_powerset_insert (Finset.notMem_erase _ _)]
    simp only [Finset.union_insert, Finset.subset_insert_iff_of_notMem hpS,
      ZModModule.add_self]
  · simp only [hS, false_and, ite_false, Finset.sum_const_zero]

private theorem lowEval_eq_sum_powerset_erase [Fintype I] {X : Type}
    [AddCommGroup X] [Module F2 X] (d : ℕ) (c : Finset I → X) (z T : Finset I)
    (hT : T.card = d) :
    lowEval d c z = ∑ R ∈ T.powerset.erase ∅, lowEval d c (z ∪ R) := by
  have h := sum_lowEval_subcube_eq_zero d c z T hT
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset T), Finset.union_empty] at h
  exact (eq_neg_of_add_eq_zero_right h).trans (ZModModule.neg_eq_self _)

private theorem exists_layer_points [Fintype I] (d u : ℕ)
    (hu : u + d - 1 ≤ Fintype.card I) (z : Finset I) (hz : z.card ≤ u + d - 1) :
    ∃ points : List (Finset I), (∀ p ∈ points, u ≤ p.card ∧ p.card ≤ u + d - 1) ∧
      ∀ (X : Type) [AddCommGroup X] [Module F2 X] (c : Finset I → X),
        lowEval d c z = (points.map (lowEval d c)).sum := by
  classical
  induction hdist : u - z.card using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    by_cases hzu : u ≤ z.card
    · refine ⟨[z], ?_, ?_⟩
      · simpa using And.intro hzu hz
      · intros
        simp
    have hroom : d ≤ ((univ : Finset I) \ z).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ z), Finset.card_univ]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hroom
    let subsets := (T.powerset.erase ∅).toList
    have bounds (R : Finset I) (hmem : R ∈ subsets) :
        z.card < (z ∪ R).card ∧ (z ∪ R).card ≤ u + d - 1 := by
      have hR := Finset.mem_erase.mp (Finset.mem_toList.mp hmem)
      have hRT : R ⊆ T := Finset.mem_powerset.mp hR.2
      have hdisj : Disjoint z R :=
        disjoint_of_subset_right (hRT.trans hTsub) Finset.disjoint_sdiff
      have hRpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR.1)
      have hRle := Finset.card_le_card hRT
      rw [Finset.card_union_of_disjoint hdisj]
      omega
    have hexpand (R : {R // R ∈ subsets}) :
        ∃ points : List (Finset I), (∀ p ∈ points, u ≤ p.card ∧ p.card ≤ u + d - 1) ∧
          ∀ (X : Type) [AddCommGroup X] [Module F2 X] (c : Finset I → X),
            lowEval d c (z ∪ R.val) = (points.map (lowEval d c)).sum := by
      obtain ⟨hinc, hle⟩ := bounds R.val R.property
      have hlt : u - (z ∪ R.val).card < k := by omega
      exact ih _ hlt _ hle rfl
    choose pieces hpieces hsum using hexpand
    refine ⟨subsets.attach.flatMap pieces, ?_, ?_⟩
    · intro p hp
      obtain ⟨R, _, hpR⟩ := List.mem_flatMap.mp hp
      exact hpieces R p hpR
    · intro X _ _ c
      rw [lowEval_eq_sum_powerset_erase d c z T hTcard, sum_map_flatMap]
      rw [← sum_map_toList, ← List.attach_map_val]
      apply congrArg List.sum
      exact List.map_congr_left fun R _ => hsum R X c

omit [DecidableEq I] in
private theorem lowEval_eq_full_add_high {X : Type} [AddCommGroup X] [Module F2 X]
    (d : ℕ) (c : Finset I → X) (z : Finset I) :
    lowEval d c z =
      (∑ S ∈ z.powerset, c S) + ∑ S ∈ z.powerset.filter (fun S => d ≤ S.card), c S := by
  have h := Finset.sum_filter_add_sum_filter_not z.powerset (fun S => S.card < d) c
  simp only [not_lt] at h
  rw [← h, ← lowEval, add_assoc, ZModModule.add_self, add_zero]

end

/-- `lem:layer-interp` (“Interpolation identities from flags”). Interpolate the constant coefficient using evaluations
on consecutive Hamming layers and corrections supported on high-degree coefficients.
The lists may retain repeated summands, which cancel in pairs over `F2`. -/
theorem layer_interpolation {I : Type} [Fintype I] [DecidableEq I] (d u : ℕ) (hd : 1 ≤ d)
    (hu : u + d - 1 ≤ Fintype.card I) :
    ∃ points corrections : List (Finset I),
      (∀ z ∈ points, u ≤ z.card ∧ z.card ≤ u + d - 1) ∧
      (∀ S ∈ corrections, d ≤ S.card) ∧
      ∀ (X : Type) [AddCommGroup X] [Module F2 X] (c : Finset I → X),
        c ∅ = (points.map (fun z => ∑ S ∈ z.powerset, c S)).sum + (corrections.map c).sum := by
  obtain ⟨points, hpoints, hEval⟩ :=
    exists_layer_points d u hu (∅ : Finset I) (by simp)
  let highSets (z : Finset I) := (z.powerset.filter fun S => d ≤ S.card).toList
  refine ⟨points, points.flatMap highSets, hpoints, ?_, ?_⟩
  · intro S hS
    obtain ⟨z, _, hSz⟩ := List.mem_flatMap.mp hS
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hSz)).2
  · intro X _ _ c
    have hconst : c ∅ = lowEval d c ∅ := by
      rw [lowEval, Finset.powerset_empty, Finset.filter_true_of_mem]
      · simp only [Finset.sum_singleton]
      · intro S hS
        rw [Finset.mem_singleton.mp hS, Finset.card_empty]
        exact hd
    rw [hconst, hEval X c, sum_map_flatMap]
    change (points.map fun z => lowEval d c z).sum = _
    simp only [lowEval_eq_full_add_high, List.sum_map_add, highSets, sum_map_toList]

end DesignPIR.Lib.RowPoly
