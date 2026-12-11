import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPolyInterp.QuotientFlag

namespace DesignPIR

open Finset Module

theorem lem_flag_restrict : Statements.lem_flag_restrict := by
  classical
  intro V _ _ _ _ flag w hw W
  let pull : Dual (V ⧸ W) →ₗ[F2] Dual V := W.mkQ.dualMap
  let ann := W.dualAnnihilator
  have hpull : Function.Injective pull :=
    LinearMap.dualMap_injective_of_surjective W.mkQ_surjective
  have hrange : LinearMap.range pull = ann := Submodule.range_dualMap_mkQ_eq W
  have hmap (S : Submodule F2 (Dual V)) : (S.comap pull).map pull = S ⊓ ann := by
    rw [Submodule.map_comap_eq, hrange, inf_comm]
  have hdimAnn : finrank F2 ann = finrank F2 (V ⧸ W) := by
    rw [← hrange, LinearMap.finrank_range_of_inj hpull, Subspace.dual_finrank_eq]
  have hdimQ : finrank F2 (V ⧸ W) + 1 = finrank F2 V := by
    simpa only [W, finrank_span_singleton hw] using W.finrank_quotient_add_finrank
  let adjusted (j : ℕ) : Submodule F2 (Dual V) :=
    if flag.subspace (j + 1) ≤ ann then flag.subspace j else flag.subspace (j + 1)
  have hadjusted (j : ℕ) : flag.subspace j ≤ adjusted j := by
    unfold adjusted
    split_ifs
    · exact le_rfl
    · exact flag.monotone_subspace (Nat.le_succ j)
  let flag' : DualFlag (V ⧸ W) :=
    { subspace := fun j => (adjusted j).comap pull
      monotone_subspace := by
        intro j k hjk
        apply Submodule.comap_mono
        by_cases hk : flag.subspace (k + 1) ≤ ann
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
        rw [(Submodule.equivMapOfInjective pull hpull _).finrank_eq, hmap]
        by_cases hj : flag.subspace (j + 1) ≤ ann
        · have hbound := Submodule.finrank_mono hj
          rw [flag.finrank_subspace, hdimAnn] at hbound
          rw [show adjusted j = flag.subspace j from ite_eq_left hj,
            inf_eq_left.mpr ((flag.monotone_subspace (Nat.le_succ j)).trans hj),
            flag.finrank_subspace]
          omega
        · have hdim := Lib.RowPolyInterp.finrank_inf_dualAnnihilator_add_one w _ hj
          rw [flag.finrank_subspace] at hdim
          rw [show adjusted j = flag.subspace (j + 1) from ite_eq_right hj]
          change finrank F2 (flag.subspace (j + 1) ⊓ (F2 ∙ w).dualAnnihilator :
            Submodule F2 (Dual V)) = _
          omega }
  have hspaces (j : ℕ) (hj : j < finrank F2 V) :
      restrictFlagSpace flag w j = adjusted j ⊓ ann := by
    by_cases hsucc : flag.subspace (j + 1) ≤ ann
    · have hjann := (flag.monotone_subspace (Nat.le_succ j)).trans hsucc
      change (if flag.subspace j ≤ ann then flag.subspace j else flag.subspace (j + 1) ⊓ ann) =
        adjusted j ⊓ ann
      rw [ite_eq_left hjann, show adjusted j = flag.subspace j from ite_eq_left hsucc,
        inf_eq_left.mpr hjann]
    · rw [show adjusted j = flag.subspace (j + 1) from ite_eq_right hsucc]
      change (if flag.subspace j ≤ ann then flag.subspace j else flag.subspace (j + 1) ⊓ ann) = _
      split_ifs with hjann
      · apply Submodule.eq_of_le_of_finrank_eq (le_inf (flag.monotone_subspace (Nat.le_succ j)) hjann)
        have hdim := Lib.RowPolyInterp.finrank_inf_dualAnnihilator_add_one w _ hsucc
        rw [flag.finrank_subspace] at hdim
        rw [flag.finrank_subspace]
        change min j (finrank F2 V) = finrank F2
          (flag.subspace (j + 1) ⊓ (F2 ∙ w).dualAnnihilator : Submodule F2 (Dual V))
        omega
      · rfl
  refine ⟨flag', ?_, ?_, ?_⟩
  · intro j hj
    change j ≤ finrank F2 (V ⧸ W) at hj
    exact (hmap _).trans (hspaces j (by omega)).symm
  · intro j hj
    rw [hspaces j hj]
    exact ⟨fun h => by rw [show adjusted j = flag.subspace (j + 1) from ite_eq_right h],
      inf_le_inf (hadjusted j) le_rfl⟩
  · intro I _ τ j _
    unfold outsideCount
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    intro h
    exact hi (hadjusted j h)

end DesignPIR
