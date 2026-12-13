import DesignPIR.Defs.Tower
import DesignPIR.Lib.BooleanCube.Designs

/-! Extracting the answer coefficients of binary design polynomials. -/

namespace DesignPIR.Lib.Lagrange

open Finset

/-- The coefficient indexed by an answer set sums precisely the entry monomials of terms
with that answer set. -/
theorem answer_coefficient_eq_sum {X : Type} [Fintype X] [DecidableEq X]
    (F : MLPoly X) (a : Finset X) (y : Finset X → F2) :
    F.answerCoefficient a y =
      ∑ m ∈ F.terms.filter (fun m => m.1 = a), ∏ u ∈ m.2, y u := by
  have h (l : X → F2) : F l y =
      ∑ m ∈ F.terms, cubeMono m.1 l * cubeMono m.2 y :=
    congrFun (congrFun (BooleanCube.eq_sum_terms F) l) y
  calc
    _ = ∑ b ∈ a.powerset, ∑ m ∈ F.terms, cubeMono m.1 (ind b) * cubeMono m.2 y := by
      simp only [MLPoly.answerCoefficient, cubeCoeff, h]
    _ = ∑ m ∈ F.terms, cubeCoeff (cubeMono m.1) a * cubeMono m.2 y := by
      rw [sum_comm]
      simp only [cubeCoeff, sum_mul]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      rw [BooleanCube.cubeCoeff_cubeMono]
      by_cases hma : m.1 = a
      · simp only [hma, ite_true, one_mul, cubeMono]
      · simp only [hma, Ne.symm hma, ite_false, zero_mul]

end DesignPIR.Lib.Lagrange
