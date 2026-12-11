import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.Interpolation

namespace DesignPIR

open Finset

theorem lem_general_interp : Statements.lem_general_interp := by
  intro V I _ _ _ _ k flag ρ hb x
  let flag' : Lib.RowPoly.DualFlag V :=
    ⟨flag.subspace, flag.monotone_subspace, flag.finrank_subspace⟩
  have hprof : Lib.RowPoly.has_profile_bound flag' ρ (flagProfile flag ρ) := by
    intro j
    by_cases hj : j ≤ Module.finrank F2 V
    · have hle := le_sup' (fun j => (Real.sqrt 2) ^ j * (outsideCount flag j ρ : ℝ))
        (show j ∈ range (Module.finrank F2 V + 1) by simp; omega)
      have : (Lib.RowPoly.outsideCount flag' j ρ : ℝ) = outsideCount flag j ρ := rfl
      rw [this, mul_comm]
      exact hle
    · have htop : flag.subspace j = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [flag.finrank_subspace, Subspace.dual_finrank_eq]
        omega
      have h0 : Lib.RowPoly.outsideCount flag' j ρ = 0 := by
        simp [Lib.RowPoly.outsideCount, flag', htop]
      rw [h0]
      simp only [Nat.cast_zero, zero_mul]
      refine le_trans ?_ (le_sup' (fun j => (Real.sqrt 2) ^ j * (outsideCount flag j ρ : ℝ))
        (show 0 ∈ range (Module.finrank F2 V + 1) by simp))
      positivity
  obtain ⟨E, hdet, hagree⟩ := Lib.RowPoly.exists_general_interpolation k V I flag' (x, ρ) _ hprof hb
  refine ⟨E, fun t ht => ?_, fun X _ _ g hg => ?_⟩
  · have := hdet t ht
    simpa [detectionCount, Lib.RowPoly.detectionCount, hammingWeight,
      Lib.RowPoly.hammingWeight, hammingNorm] using this
  · have := hagree X g hg
    simpa [evaluationSum, Lib.RowPoly.evaluationSum] using this

end DesignPIR
