import DesignPIR.Defs.Designs

/-! The difference operator on monomials (paper, “Designs and the difference operator”). -/

namespace DesignPIR.Lib.DiffBasic

open Finset

variable {X : Type} [DecidableEq X]

private theorem bit_eq_of_zero_iff {x y : F2} (h : x = 0 ↔ y = 0) : x = y := by
  fin_cases x <;> fin_cases y
  · rfl
  · exact (one_ne_zero (h.mp rfl)).elim
  · exact (one_ne_zero (h.mpr rfl)).elim
  · rfl

private theorem shift_mul_prod_shift (l : X → F2) (a : Finset X) (S : Finset (Finset X)) :
    shift l a * (∏ u ∈ S, shift l u) = shift l (a ∪ S.biUnion id) := by
  apply bit_eq_of_zero_iff
  simp only [shift, mul_eq_zero, prod_eq_zero_iff, mem_union, mem_biUnion, id_eq]
  aesop

/-- Expanding the shift chooses a subset of entries to replace by their answer monomials.
The empty subset cancels with the unshifted monomial. -/
theorem diff_monomial (a : Finset X) (S : Finset (Finset X)) :
    diff (monomial a S) = fun l y =>
      ∑ S' ∈ S.powerset.filter (· ≠ ∅), monomial (a ∪ S'.biUnion id) (S \ S') l y := by
  funext l y
  have hshift :
      monomial a S l (y + shift l) =
        ∑ S' ∈ S.powerset, monomial (a ∪ S'.biUnion id) (S \ S') l y := by
    unfold monomial
    simp only [Pi.add_apply, add_comm (a := y _), prod_add, mul_sum]
    refine sum_congr rfl fun S' _ => ?_
    rw [← mul_assoc]
    exact congrArg (· * ∏ u ∈ S \ S', y u) (shift_mul_prod_shift l a S')
  have hfilter : S.powerset.filter (fun T => ¬T ≠ ∅) = {∅} := by
    ext T
    simp only [mem_filter, mem_powerset, not_ne_iff, mem_singleton]
    exact ⟨And.right, fun h => ⟨h ▸ empty_subset _, h⟩⟩
  rw [diff, hshift, ← sum_filter_add_sum_filter_not S.powerset (· ≠ ∅), hfilter]
  simp only [sum_singleton, biUnion_empty, union_empty, sdiff_empty, add_assoc,
    ZModModule.add_self, add_zero]

end DesignPIR.Lib.DiffBasic
