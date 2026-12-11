import DesignPIR.Statements.DesignsMore
import DesignPIR.Lib.Tasks.Shift

namespace DesignPIR

open Finset Lib.Tasks

theorem lem_shift_identity : Statements.lem_shift_identity := by
  intro w F hF Alphabet _ _ _ U A hU hA ξ Y σ
  refine ⟨shift_identity F hF hU hA ξ Y σ, fun i => ?_⟩
  dsimp only
  rw [shift_identity F hF hU hA ξ Y σ]
  classical
  simp only [prod_pointSelectors, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end DesignPIR
