import DesignPIR.Lib.RowPoly.Flags

/-! The finite-field flag and constant tuple used in `cor:hd-exists`. -/

namespace DesignPIR.Lib.RowPoly

open Finset

/-- Choose a form sending one to one and a flag whose first subspace contains it. The constant
tuple of this form has profile bound `D`. -/
lemma exists_field_flag_profile {D m : ℕ} (_hm : 1 ≤ m) :
    ∃ (φ : Dual (GaloisField 2 m)) (flag : DualFlag (GaloisField 2 m)),
      φ 1 = 1 ∧ has_profile_bound (I := Fin D) flag (fun _ => φ) D := by
  classical
  have hone : (1 : GaloisField 2 m) ∉ (⊥ : Submodule F2 (GaloisField 2 m)) := by
    simp only [Submodule.mem_bot, one_ne_zero, not_false_eq_true]
  obtain ⟨φ, _, hφ⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule F2 (GaloisField 2 m)) →ₗ[F2] F2) hone 1
  obtain ⟨flag, hflag⟩ := exists_flag_mem_one 1 φ hφ
  refine ⟨φ, flag, hφ, ?_⟩
  intro j
  cases j with
  | zero =>
    have hne : φ ≠ 0 := by
      intro h
      exact zero_ne_one (by simpa only [h, LinearMap.zero_apply] using hφ)
    simp only [outsideCount, flag.subspace_zero, Submodule.mem_bot, hne, not_false_eq_true,
      filter_true, card_univ, Fintype.card_fin, pow_zero, mul_one, le_refl]
  | succ j =>
    have hj : φ ∈ flag.subspace j.succ :=
      flag.monotone_subspace (Nat.succ_le_succ (Nat.zero_le j)) hflag
    simp only [outsideCount, hj, not_true_eq_false, filter_false, card_empty, Nat.cast_zero,
      zero_mul, Nat.cast_nonneg]

end DesignPIR.Lib.RowPoly
