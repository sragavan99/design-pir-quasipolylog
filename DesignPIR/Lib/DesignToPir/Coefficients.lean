import DesignPIR.Defs.Designs

/-!
# Collecting a design's coefficients by answer set

The reconstruction calculation in “The scheme of a design” groups the multilinear expansion by position monomial.
The expansion here uses the coefficient formula of “Preliminaries” and is independent of the labelled proofs.
-/

namespace DesignPIR.Lib.DesignToPir

open Finset

private theorem sum_powerset_sum_powerset {α : Type} [DecidableEq α]
    (s : Finset α) (f : Finset α → F2) :
    ∑ a ∈ s.powerset, ∑ b ∈ a.powerset, f b = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi]
    have h (a : Finset α) (ha : a ∈ s.powerset) : i ∉ a :=
      fun hia => hi (Finset.mem_powerset.mp ha hia)
    rw [Finset.sum_congr rfl (fun a ha => Finset.sum_powerset_insert (h a ha) f)]
    rw [Finset.sum_add_distrib, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact ih (fun b => f (insert i b))

private theorem cubeMono_ind {α : Type} [DecidableEq α] (a s : Finset α) :
    cubeMono a (ind s) = if a ⊆ s then 1 else 0 :=
  Finset.prod_boole

private theorem sum_cubeMono_mul_cubeCoeff {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → F2) → F2) (x : α → F2) :
    (∑ a : Finset α, cubeMono a x * cubeCoeff f a) = f x := by
  let s := univ.filter fun i => x i = 1
  have hx : x = ind s := by
    funext i
    simp only [ind, s, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hb : ∀ b : F2, b = 0 ∨ b = 1 := by decide
    rcases hb (x i) with h | h <;> simp [h]
  rw [hx]
  simp only [cubeMono_ind, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hs : (univ.filter fun a : Finset α => a ⊆ s) = s.powerset := by
    ext a
    simp
  rw [hs]
  exact sum_powerset_sum_powerset s (fun t => f (ind t))

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The table polynomial multiplying the position monomial for answer set `a` in “The scheme of a design”. -/
def answerCoeff (F : MLPoly X) (a : Finset X) (y : Finset X → F2) : F2 :=
  ∑ S : Finset (Finset X), cubeMono S y * F.coeff a S

private theorem answerCoeff_eq_cubeCoeff (F : MLPoly X) (a : Finset X) (y : Finset X → F2) :
    answerCoeff F a y = cubeCoeff (fun l => F l y) a := by
  unfold answerCoeff MLPoly.coeff cubeCoeff
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [cubeCoeff, Finset.mul_sum] using sum_cubeMono_mul_cubeCoeff (F (ind b)) y

private theorem coeff_eq_zero_of_notMem_answerSets (F : MLPoly X) (a : Finset X)
    (ha : a ∉ F.answerSets) (S : Finset (Finset X)) : F.coeff a S = 0 := by
  by_contra h
  apply ha
  exact Finset.mem_image.mpr ⟨(a, S), by simp [MLPoly.terms, h], rfl⟩

/-- The position expansion of a design uses only answer sets in the answer dictionary. -/
theorem sum_cubeMono_mul_answerCoeff (F : MLPoly X) (A : Finset (Finset X))
    (hA : F.answerSets ⊆ A) (l : X → F2) (y : Finset X → F2) :
    (∑ a ∈ A, cubeMono a l * answerCoeff F a y) = F l y := by
  calc
    (∑ a ∈ A, cubeMono a l * answerCoeff F a y) =
        ∑ a : Finset X, cubeMono a l * answerCoeff F a y := by
      apply Finset.sum_subset (Finset.subset_univ A)
      intro a _ ha
      have h : a ∉ F.answerSets := fun hm => ha (hA hm)
      simp [answerCoeff, coeff_eq_zero_of_notMem_answerSets F a h]
    _ = F l y := by
      simp only [answerCoeff_eq_cubeCoeff]
      exact sum_cubeMono_mul_cubeCoeff (fun l => F l y) l

/-- Agreement of table entries in the query dictionary gives identical design evaluations. -/
theorem eval_eq_of_eq_on_querySets (F : MLPoly X) (l : X → F2) {y y' : Finset X → F2}
    (h : ∀ u ∈ F.querySets, y u = y' u) : F l y = F l y' := by
  rw [← sum_cubeMono_mul_answerCoeff F F.answerSets (Finset.Subset.refl _) l y,
    ← sum_cubeMono_mul_answerCoeff F F.answerSets (Finset.Subset.refl _) l y']
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  by_cases hc : F.coeff a S = 0
  · rw [hc, mul_zero, mul_zero]
  · congr 1
    apply Finset.prod_congr rfl
    intro u hu
    apply h u
    exact Finset.mem_biUnion.mpr ⟨(a, S), by simp [MLPoly.terms, hc], hu⟩

end DesignPIR.Lib.DesignToPir
