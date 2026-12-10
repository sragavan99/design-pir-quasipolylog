import DesignPIR.Lib.RowPoly.Evaluation

/-! Restricting a dual flag and its profile bound to a point quotient. -/

namespace DesignPIR.Lib.RowPoly

open Finset Module

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

/-- Quotienting by a nonzero direction removes one dimension. -/
theorem finrank_pointQuotient_add_one {δ : Difference V I} (hdir : δ.direction ≠ 0) :
    finrank F2 δ.PointQuotient + 1 = finrank F2 V := by
  simpa only [finrank_span_singleton hdir] using
    (F2 ∙ δ.direction).finrank_quotient_add_finrank

private theorem finrank_inf_ker_add_one (e : Dual V →ₗ[F2] F2)
    (S : Submodule F2 (Dual V)) (hS : ¬ S ≤ LinearMap.ker e) :
    finrank F2 (S ⊓ LinearMap.ker e : Submodule F2 (Dual V)) + 1 = finrank F2 S := by
  let f := e.comp S.subtype
  have hf : f ≠ 0 := by
    intro h0
    apply hS
    intro u hu
    exact LinearMap.mem_ker.mpr (congrFun (congrArg DFunLike.coe h0) ⟨u, hu⟩)
  have hsurj : Function.Surjective f :=
    surjective_of_ne_zero_of_finrank_eq_one (K := F2) (A := F2) (V := S) (W := F2)
      (finrank_self F2) (f := f) hf
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := F2) (V := S) f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self] at hrank
  have hker : finrank F2 (LinearMap.ker f) =
      finrank F2 (S ⊓ LinearMap.ker e : Submodule F2 (Dual V)) := by
    change finrank F2 ((LinearMap.ker e).comap S.subtype) = _
    exact (Submodule.submoduleOfEquivInf (LinearMap.ker e) S).finrank_eq
  omega

/-- Restrict a complete dual flag along the quotient projection. The surviving tuple of forms
has the same profile bound by the inclusion of each original flag space in its adjusted space,
as in `lem:flag-restrict` and the induction in `lem:general-interp`. -/
theorem exists_quotientFlag [Fintype I] {δ : Difference V I} (hdir : δ.direction ≠ 0)
    (flag : DualFlag V) (L : ℝ) (hL : has_profile_bound flag δ.forms L) :
    ∃ flag' : DualFlag δ.PointQuotient, has_profile_bound flag' δ.quotientForms L := by
  classical
  let W : Submodule F2 V := F2 ∙ δ.direction
  let pull : Dual δ.PointQuotient →ₗ[F2] Dual V := W.mkQ.dualMap
  let e : Dual V →ₗ[F2] F2 := Module.Dual.eval F2 V δ.direction
  have hpull : Function.Injective pull :=
    LinearMap.dualMap_injective_of_surjective W.mkQ_surjective
  have hrange : LinearMap.range pull = LinearMap.ker e := by
    change LinearMap.range W.mkQ.dualMap = _
    rw [Submodule.range_dualMap_mkQ_eq]
    ext φ
    change φ ∈ ((F2 ∙ δ.direction).dualAnnihilator : Set (Dual V)) ↔ φ ∈ LinearMap.ker e
    rw [Submodule.coe_dualAnnihilator_span]
    simp [e]
  have hcomap (S : Submodule F2 (Dual V)) :
      finrank F2 (S.comap pull) = finrank F2 (S ⊓ LinearMap.ker e : Submodule F2 (Dual V)) := by
    calc
      _ = finrank F2 ((S.comap pull).map pull) :=
        (Submodule.equivMapOfInjective pull hpull _).finrank_eq
      _ = _ := by rw [Submodule.map_comap_eq, hrange, inf_comm]
  have hdimKer : finrank F2 (LinearMap.ker e) = finrank F2 δ.PointQuotient := by
    rw [← hrange, LinearMap.finrank_range_of_inj hpull, Subspace.dual_finrank_eq]
  have hdimQ := finrank_pointQuotient_add_one hdir
  let adjusted (j : ℕ) : Submodule F2 (Dual V) :=
    if flag.subspace (j + 1) ≤ LinearMap.ker e then flag.subspace j else flag.subspace (j + 1)
  have hadjusted (j : ℕ) : flag.subspace j ≤ adjusted j := by
    unfold adjusted
    split_ifs
    · exact le_rfl
    · exact flag.monotone_subspace (Nat.le_succ j)
  let flag' : DualFlag δ.PointQuotient :=
    { subspace := fun j => (adjusted j).comap pull
      monotone_subspace := by
        intro j k hjk
        apply Submodule.comap_mono
        by_cases hk : flag.subspace (k + 1) ≤ LinearMap.ker e
        · have hj := (flag.monotone_subspace (Nat.add_le_add_right hjk 1)).trans hk
          simp only [adjusted, ite_eq_left hk, ite_eq_left hj]
          exact flag.monotone_subspace hjk
        · rw [show adjusted k = flag.subspace (k + 1) from ite_eq_right hk]
          unfold adjusted
          split_ifs
          · exact flag.monotone_subspace (hjk.trans (Nat.le_succ k))
          · exact flag.monotone_subspace (Nat.add_le_add_right hjk 1)
      finrank_subspace := by
        intro j
        rw [hcomap]
        by_cases hj : flag.subspace (j + 1) ≤ LinearMap.ker e
        · have hbound := Submodule.finrank_mono hj
          rw [flag.finrank_subspace, hdimKer] at hbound
          rw [show adjusted j = flag.subspace j from ite_eq_left hj,
            inf_eq_left.mpr ((flag.monotone_subspace (Nat.le_succ j)).trans hj),
            flag.finrank_subspace]
          omega
        · have hrank := finrank_inf_ker_add_one e _ hj
          rw [flag.finrank_subspace] at hrank
          rw [show adjusted j = flag.subspace (j + 1) from ite_eq_right hj]
          omega }
  have hforms (i : δ.QuotientIndex) : pull (δ.quotientForms i) = δ.forms i := by
    change (δ.quotientForms i).comp W.mkQ = δ.forms i
    exact W.liftQ_mkQ _ _
  refine ⟨flag', fun j => ?_⟩
  have hcount : outsideCount flag' j δ.quotientForms ≤ outsideCount flag j δ.forms := by
    unfold outsideCount
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i hi
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
    change δ.quotientForms i ∉ (adjusted j).comap pull at hi
    intro hin
    apply hi
    change pull (δ.quotientForms i) ∈ adjusted j
    rw [hforms]
    exact hadjusted j hin
  have hcount' : (outsideCount flag' j δ.quotientForms : ℝ) ≤ outsideCount flag j δ.forms := by
    exact_mod_cast hcount
  exact (mul_le_mul_of_nonneg_right hcount' (by positivity)).trans (hL j)

end DesignPIR.Lib.RowPoly
