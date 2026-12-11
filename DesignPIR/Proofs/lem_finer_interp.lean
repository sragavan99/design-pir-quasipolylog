import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerInterp.Admissibility
import DesignPIR.Lib.RowPoly.Evaluation
import DesignPIR.Proofs.lem_flag_restrict
import DesignPIR.Proofs.lem_quotient_step
import DesignPIR.Proofs.lem_finer_tree
import DesignPIR.Proofs.lem_finer_quotient

namespace DesignPIR

open Lib.FinerInterp

theorem lem_finer_interp : Statements.lem_finer_interp := by
  classical
  have hind (k : ℕ) :
      ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
        (flag : DualFlag V) (ν : ℤ) (ρ : I → Dual V), is_finer_admissible flag ν ρ →
        (1 ≤ k → ν + 6 * (k : ℤ) - 7 ≤ Module.finrank F2 V) →
        ∀ x : V, ∃ L : List (Evaluation V I), is_evaluation_expansion k (x, ρ) L := by
    induction k with
    | zero =>
      intro V I _ _ _ _ _ _ ρ _ _ x
      refine ⟨[(0, ρ)], ?_, ?_⟩
      · intro t ht
        rw [List.mem_singleton] at ht
        subst t
        simp [detectionCount, hammingWeight, ← Pi.zero_def]
      · intro X _ _ g hg
        simpa [evaluationSum] using Lib.RowPoly.point_function_eq_of_degree_zero g hg x ρ
    | succ k ih =>
      intro V I _ _ _ _ flag ν ρ hρ hbudget x
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hbudget := hbudget hk
      obtain ⟨leaves, hleaves, hdecomp⟩ := lem_finer_tree V I flag ν ρ (by omega) hρ x
      have hexpand (δ : Difference V I) (hδ : δ ∈ leaves) :
          ∃ E : List (Evaluation V I), (∀ t ∈ E, detectionCount t ≤ k + 1) ∧
            ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
              point_degree_at_most (k + 1) g → δ.apply g = evaluationSum E g := by
        by_cases hzero : δ.direction = 0
        · have hxy : δ.x = δ.y := by
            simpa [Difference.direction, add_assoc, Lib.RowPoly.add_self_eq_zero_of_module] using
              congrArg (fun v => v + δ.y) hzero
          exact ⟨[], by simp, fun X _ _ g _ => by
            simp [Difference.apply, evaluationSum, hxy, Lib.RowPoly.add_self_eq_zero_of_module]⟩
        · have hdim := finrank_pointQuotient_add_one hzero
          have hm : 1 ≤ Module.finrank F2 V := by omega
          obtain ⟨flag', hflag', _, _⟩ := lem_flag_restrict V hm flag δ.direction hzero
          have hadm : is_finer_admissible flag' (ν + 5) δ.quotientForms := by
            -- The quotient and the surviving slots both depend on the direction.
            let admissibleQuotient (w : V) : Prop :=
              ∀ qflag : DualFlag (V ⧸ (F2 ∙ w)), quotientFlagMatches flag w qflag →
                is_finer_admissible qflag (ν + 5) (fun i : {i : I // δ.forms i w = 0} =>
                  (F2 ∙ w).liftQ (δ.forms i) (Submodule.span_le.mpr
                    (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr i.property))))
            have hq : admissibleQuotient (δ.direction + 0) :=
              lem_finer_quotient V I flag δ.direction (ν + 5) δ.forms hm hzero (hleaves δ hδ).2
            rw [add_zero] at hq
            exact hq flag' hflag'
          obtain ⟨Lq, hLq⟩ := ih δ.PointQuotient δ.QuotientIndex flag' (ν + 5) δ.quotientForms
            hadm (fun _ => by omega) δ.quotientEvaluation.1
          apply lem_quotient_step V I (k + 1) hk δ hzero (hleaves δ hδ).1
          exact ⟨Lq, by simpa only [Nat.add_sub_cancel, Difference.quotientEvaluation] using hLq⟩
      let lift (δ : Difference V I) : List (Evaluation V I) :=
        if hδ : δ ∈ leaves then Classical.choose (hexpand δ hδ) else []
      have hlift (δ : Difference V I) (hδ : δ ∈ leaves) :
          (∀ t ∈ lift δ, detectionCount t ≤ k + 1) ∧
          ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
            point_degree_at_most (k + 1) g → δ.apply g = evaluationSum (lift δ) g := by
        simpa only [lift, dite_eq_left hδ] using Classical.choose_spec (hexpand δ hδ)
      refine ⟨(0, ρ) :: leaves.flatMap lift, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · simp [detectionCount, hammingWeight, ← Pi.zero_def]
        · obtain ⟨δ, hδ, hmem⟩ := List.mem_flatMap.mp ht
          exact (hlift δ hδ).1 t hmem
      · intro X _ _ g hg
        have hmap : leaves.map (fun δ => δ.apply g) =
            leaves.map (fun δ => evaluationSum (lift δ) g) :=
          List.map_congr_left fun δ hδ => (hlift δ hδ).2 X g hg
        have hsum : Difference.listSum leaves g = evaluationSum (leaves.flatMap lift) g := by
          rw [Difference.listSum, evaluationSum, Lib.RowPoly.sum_list_flatMap]
          exact congrArg List.sum hmap
        calc
          evaluationSum [(x, ρ)] g = g x ρ := by simp [evaluationSum]
          _ = g 0 ρ + (Difference.mk x 0 ρ).apply g := by
            change g x ρ = g 0 ρ + (g x ρ + g 0 ρ)
            rw [add_left_comm, Lib.RowPoly.add_self_eq_zero_of_module, add_zero]
          _ = evaluationSum ((0, ρ) :: leaves.flatMap lift) g := by
            rw [hdecomp (k + 1) X g hg, hsum]
            rfl
  intro V I _ _ _ _ flag k ν ρ hρ hbudget x
  exact hind k V I flag ν ρ hρ hbudget x

end DesignPIR
