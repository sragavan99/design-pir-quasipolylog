import DesignPIR.Defs.Designs

/-! Finite sums of multilinear polynomials. -/

namespace DesignPIR.Lib.Pass

open Finset

variable {X : Type} {ι : Type*}

/-- The difference operator commutes with finite sums. -/
theorem diff_sum (s : Finset ι) (G : ι → MLPoly X) :
    diff (fun l y => ∑ i ∈ s, G i l y) = fun l y => ∑ i ∈ s, diff (G i) l y := by
  funext l y
  simp only [diff, Finset.sum_add_distrib]

variable [DecidableEq X]

private theorem coeff_sum (s : Finset ι) (G : ι → MLPoly X)
    (a : Finset X) (S : Finset (Finset X)) :
    MLPoly.coeff (fun l y => ∑ i ∈ s, G i l y) a S =
      ∑ i ∈ s, (G i).coeff a S := by
  unfold MLPoly.coeff
  calc
    _ = ∑ a' ∈ a.powerset, ∑ i ∈ s, ∑ S' ∈ S.powerset, G i (ind a') (ind S') := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

variable [Fintype X]

/-- A term of a finite sum occurs in at least one summand. -/
theorem mem_terms_of_sum (s : Finset ι) (G : ι → MLPoly X)
    {m : Finset X × Finset (Finset X)}
    (hm : m ∈ MLPoly.terms (fun l y => ∑ i ∈ s, G i l y)) :
    ∃ i ∈ s, m ∈ (G i).terms := by
  classical
  by_contra! h
  have hz (i : ι) (hi : i ∈ s) : (G i).coeff m.1 m.2 = 0 := by
    simpa only [MLPoly.terms, mem_filter, mem_univ, true_and, not_not] using h i hi
  exact (mem_filter.mp hm).2 ((coeff_sum s G m.1 m.2).trans (sum_eq_zero hz))

end DesignPIR.Lib.Pass
