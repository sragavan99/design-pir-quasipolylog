import DesignPIR.Lib.BooleanCube.Coefficients

/-! The Boolean-cube expansion in the two sets of variables of a design. -/

namespace DesignPIR.Lib.BooleanCube

open Finset

variable {X : Type} [DecidableEq X]

private theorem coeff_swap (F : MLPoly X) (a : Finset X) (B : Finset (Finset X)) :
    cubeCoeff (fun y => cubeCoeff (fun l => F l y) a) B = F.coeff a B := by
  unfold MLPoly.coeff cubeCoeff
  exact sum_comm

theorem eq_sum_terms [Fintype X] (F : MLPoly X) :
    F = fun l y => ∑ m ∈ F.terms, monomial m.1 m.2 l y := by
  funext l y
  calc
    F l y = ∑ a : Finset X, cubeMono a l * cubeCoeff (fun l' => F l' y) a := by
      simpa only [smul_eq_mul] using eq_sum_cubeMono_smul_cubeCoeff (fun l' => F l' y) l
    _ = ∑ a : Finset X, ∑ B : Finset (Finset X), F.coeff a B * monomial a B l y := by
      refine sum_congr rfl fun a _ => ?_
      rw [eq_sum_cubeMono_smul_cubeCoeff (fun y' => cubeCoeff (fun l' => F l' y') a) y]
      simp only [smul_eq_mul, coeff_swap, mul_sum, monomial, cubeMono]
      exact sum_congr rfl fun _ _ => by ac_rfl
    _ = ∑ m : Finset X × Finset (Finset X),
        if F.coeff m.1 m.2 ≠ 0 then monomial m.1 m.2 l y else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun B _ => ?_
      rcases bit_eq_zero_or_one (F.coeff a B) with h | h <;> simp [h]
    _ = ∑ m ∈ F.terms, monomial m.1 m.2 l y := (sum_filter _ _).symm

theorem coeff_monomial [Fintype X] (m n : Finset X × Finset (Finset X)) :
    (monomial m.1 m.2).coeff n.1 n.2 = if n = m then 1 else 0 := by
  calc
    _ = cubeCoeff (cubeMono m.1) n.1 * cubeCoeff (cubeMono m.2) n.2 := by
      simp only [MLPoly.coeff, monomial, cubeCoeff, cubeMono, mul_sum, sum_mul]
      exact sum_comm
    _ = _ := by
      rw [cubeCoeff_cubeMono, cubeCoeff_cubeMono]
      by_cases h₁ : n.1 = m.1 <;> by_cases h₂ : n.2 = m.2 <;> simp [Prod.ext_iff, h₁, h₂]

theorem coeff_sum_monomial [Fintype X] (M : Finset (Finset X × Finset (Finset X)))
    (n : Finset X × Finset (Finset X)) :
    MLPoly.coeff (fun l y => ∑ m ∈ M, monomial m.1 m.2 l y) n.1 n.2 =
      if n ∈ M then 1 else 0 := by
  calc
    _ = ∑ m ∈ M, (monomial m.1 m.2).coeff n.1 n.2 := by
      unfold MLPoly.coeff
      simp_rw [sum_comm (t := M)]
    _ = _ := by
      simp_rw [coeff_monomial, eq_comm (a := n)]
      simp

theorem terms_eq_of_eq_sum_monomial [Fintype X] {F : MLPoly X}
    (M : Finset (Finset X × Finset (Finset X)))
    (h : F = fun l y => ∑ m ∈ M, monomial m.1 m.2 l y) : F.terms = M := by
  ext m
  rw [h]
  simp only [MLPoly.terms, mem_filter, mem_univ, true_and, coeff_sum_monomial]
  by_cases hm : m ∈ M <;> simp [hm]

end DesignPIR.Lib.BooleanCube
