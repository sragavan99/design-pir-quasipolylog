import DesignPIR.Lib.RowPoly.FieldFlag
import DesignPIR.Lib.RowPoly.QuotientFlag
import DesignPIR.Lib.RowPoly.QuotientStep
import DesignPIR.Lib.RowPoly.SplitTree

/-! Interpolation identities from dual flags, following “Interpolation identities from flags”. -/

namespace DesignPIR.Lib.RowPoly

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

private lemma quotient_profile_budget {δ : Difference V I} {k : ℕ} {L : ℝ}
    (hdir : δ.direction ≠ 0) (hL : 0 ≤ L)
    (hbudget : (256 : ℝ) ^ (k + 1) * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V) :
    (256 : ℝ) ^ k * (166 * L) ≤ (Real.sqrt 2) ^ Module.finrank F2 δ.PointQuotient := by
  have hdim := finrank_pointQuotient_add_one hdir
  have hγ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsmall : 166 * Real.sqrt 2 ≤ 256 := by
    have h : Real.sqrt 2 < (3 : ℝ) / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  apply le_of_mul_le_mul_right _ hγ
  calc
    (256 : ℝ) ^ k * (166 * L) * Real.sqrt 2 =
        ((256 : ℝ) ^ k * L) * (166 * Real.sqrt 2) := by ring
    _ ≤ ((256 : ℝ) ^ k * L) * 256 := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (256 : ℝ) ^ (k + 1) * L := by rw [pow_succ]; ring
    _ ≤ (Real.sqrt 2) ^ Module.finrank F2 δ.PointQuotient * Real.sqrt 2 := by
      rwa [← pow_succ, hdim]

/-- The degree induction in `lem:general-interp`. -/
lemma exists_general_interpolation (k : ℕ) :
    ∀ (V I : Type) [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
      (flag : DualFlag V) (e : Evaluation V I) (L : ℝ),
      has_profile_bound flag e.2 L →
      (256 : ℝ) ^ k * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V →
      ∃ E : List (Evaluation V I), is_evaluation_expansion k e E := by
  classical
  induction k with
  | zero =>
    intro V I _ _ _ _ _ e _ _ _
    refine ⟨[(0, e.2)], ?_, ?_⟩
    · intro t ht
      rw [List.mem_singleton] at ht
      subst t
      simp [detectionCount, hammingWeight]
    · intro X _ _ g hg
      simpa [evaluationSum] using point_function_eq_of_degree_zero g hg e.1 e.2
  | succ k ih =>
    intro V I _ _ _ _ flag e L hprofile hbudget
    have hL : 0 ≤ L := le_trans (by positivity) (hprofile 0)
    have hsplit : 256 * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hL) hbudget
      rw [pow_succ]
      exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
    obtain ⟨leaves, hleaves, hdecomp⟩ := exists_bounded_split_tree_leaves flag e.2 e.1 L hprofile hsplit
    have hexpand (δ : Difference V I) (hδ : δ ∈ leaves) :
        ∃ E : List (Evaluation V I), (∀ t ∈ E, detectionCount t ≤ k + 1) ∧
          ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
            point_degree_at_most (k + 1) g → δ.apply g = evaluationSum E g := by
      by_cases hzero : δ.direction = 0
      · have hxy : δ.x = δ.y := by
          simpa [Difference.direction, add_assoc, add_self_eq_zero_of_module] using
            congrArg (fun v => v + δ.y) hzero
        exact ⟨[], by simp, fun X _ _ g _ => by
          simp [Difference.apply, evaluationSum, hxy, add_self_eq_zero_of_module]⟩
      · obtain ⟨flag', hprofile'⟩ := exists_quotientFlag hzero flag (166 * L) (hleaves δ hδ).2
        obtain ⟨Lq, hLq⟩ := ih δ.PointQuotient δ.QuotientIndex flag' δ.quotientEvaluation
          (166 * L) hprofile' (quotient_profile_budget hzero hL hbudget)
        exact quotient_step hzero (hleaves δ hδ).1 Lq hLq
    let lift (δ : Difference V I) : List (Evaluation V I) :=
      if hδ : δ ∈ leaves then Classical.choose (hexpand δ hδ) else []
    have hlift (δ : Difference V I) (hδ : δ ∈ leaves) :
        (∀ t ∈ lift δ, detectionCount t ≤ k + 1) ∧
        ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
          point_degree_at_most (k + 1) g → δ.apply g = evaluationSum (lift δ) g := by
      simpa only [lift, dite_eq_left hδ] using Classical.choose_spec (hexpand δ hδ)
    refine ⟨(0, e.2) :: leaves.flatMap lift, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [detectionCount, hammingWeight]
      · obtain ⟨δ, hδ, hmem⟩ := List.mem_flatMap.mp ht
        exact (hlift δ hδ).1 t hmem
    · intro X _ _ g hg
      have hmap : leaves.map (fun δ => δ.apply g) =
          leaves.map (fun δ => evaluationSum (lift δ) g) :=
        List.map_congr_left fun δ hδ => (hlift δ hδ).2 X g hg
      have hsum : Difference.listSum leaves g = evaluationSum (leaves.flatMap lift) g := by
        rw [Difference.listSum, evaluationSum, sum_list_flatMap]
        exact congrArg List.sum hmap
      calc
        g e.1 e.2 = g 0 e.2 + (Difference.mk e.1 0 e.2).apply g := by
          change g e.1 e.2 = g 0 e.2 + (g e.1 e.2 + g 0 e.2)
          rw [add_left_comm, add_self_eq_zero_of_module, add_zero]
        _ = evaluationSum ((0, e.2) :: leaves.flatMap lift) g := by
          rw [hdecomp X g, hsum]
          rfl

/-- The flag starts with the chosen form taking value one at the field's unit
(`cor:hd-exists` in “Interpolation identities from flags”). -/
lemma exists_field_interpolation_identity {h D m : ℕ} (hm : 1 ≤ m)
    (hprofile : (256 : ℝ) ^ (h - 1) * D ≤ (Real.sqrt 2) ^ m) :
    ∃ (φ : Dual (GaloisField 2 m)) (L : List (Evaluation (GaloisField 2 m) (Fin D))),
      φ 1 = 1 ∧ is_interpolation_identity h 1 φ L := by
  obtain ⟨φ, flag, hφ, hp⟩ := exists_field_flag_profile (D := D) hm
  obtain ⟨L, hL⟩ := exists_general_interpolation (h - 1) (GaloisField 2 m) (Fin D)
    flag (1, fun _ => φ) D hp (by rwa [GaloisField.finrank 2 (by omega)])
  exact ⟨φ, L, hφ, hL⟩

end DesignPIR.Lib.RowPoly
