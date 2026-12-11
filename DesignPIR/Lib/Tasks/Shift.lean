import DesignPIR.Defs.DesignsMore
import DesignPIR.Lib.BooleanCube.Coefficients
import DesignPIR.Lib.DesignToPir.Coefficients

namespace DesignPIR.Lib.Tasks

open Finset

variable {X Alphabet : Type} [Fintype X] [DecidableEq X] [Fintype Alphabet]
  [DecidableEq Alphabet] {U A : Finset (Finset X)}

omit [DecidableEq X] [Fintype Alphabet] in
/-- A product of point selectors is the indicator of equality of words. -/
theorem prod_pointSelectors (i z : X → Alphabet) :
    (∏ p, pointSelectors i p (z p)) = if z = i then 1 else 0 := by
  simp only [pointSelectors, Fintype.prod_boole, funext_iff]

private theorem answerCoeff_eq_answerCoefficient (F : MLPoly X) (a : Finset X)
    (y : Finset X → F2) : DesignToPir.answerCoeff F a y = F.answerCoefficient a y := by
  unfold DesignToPir.answerCoeff MLPoly.answerCoefficient MLPoly.coeff cubeCoeff
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [cubeCoeff, smul_eq_mul, Finset.mul_sum] using
    (BooleanCube.eq_sum_cubeMono_smul_cubeCoeff (F (ind b)) y).symm

/-- Summing a table answer against selectors evaluates the position expansion of the design. -/
private theorem dotProduct_designAnswer (F : MLPoly X) (hA : F.answerSets ⊆ A)
    (ξ : (X → Alphabet) → F2) (Y : TableCoordinate Alphabet U → F2) (τ : X → Alphabet → F2) :
    dotProduct (designAnswer F ξ Y) (selectorVector (S := A) τ) =
      ∑ z, ξ z * F (fun p => τ p (z p)) (tableRead Y z) := by
  classical
  unfold dotProduct designAnswer
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  calc
    (∑ a : A, ∑ γ : ↥(a : Finset X) → Alphabet, ∑ z : X → Alphabet,
      if (fun p : (a : Finset X) => z p) = γ then
        ξ z * F.answerCoefficient a (tableRead Y z) * selectorVector τ (⟨a, γ⟩ : TableCoordinate Alphabet A)
      else 0) =
      ∑ a : A, ∑ z : X → Alphabet,
        ξ z * F.answerCoefficient a (tableRead Y z) * cubeMono a (fun p => τ p (z p)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, selectorVector, cubeMono]
          rw [Finset.prod_coe_sort (a : Finset X) (fun p => τ p (z p))]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← DesignToPir.sum_cubeMono_mul_answerCoeff F A hA, Finset.mul_sum]
      conv_rhs =>
        rw [← Finset.sum_attach A (fun a =>
          ξ z * (cubeMono a (fun p => τ p (z p)) * DesignToPir.answerCoeff F a (tableRead Y z))),
          Finset.attach_eq_univ]
      apply Finset.sum_congr rfl
      intro a _
      rw [answerCoeff_eq_answerCoefficient]
      ac_rfl

omit [Fintype Alphabet] [DecidableEq Alphabet] in
private theorem eval_tableRead_add_selector (F : MLPoly X) (hU : F.querySets ⊆ U)
    (Y : TableCoordinate Alphabet U → F2) (τ : X → Alphabet → F2) (z : X → Alphabet) :
    F (fun p => τ p (z p)) (tableRead (Y + selectorVector (S := U) τ) z) =
      F (fun p => τ p (z p)) (tableRead Y z + shift (fun p => τ p (z p))) := by
  apply DesignToPir.eval_eq_of_eq_on_querySets
  intro u hu
  simp only [tableRead, dite_eq_left (hU hu), Pi.add_apply, selectorVector, shift]
  rw [Finset.prod_coe_sort u (fun p => τ p (z p))]

/-- The general selector identity, including both values of the secret bit. -/
theorem shift_identity (F : MLPoly X) (hF : IsDesign F) (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A)
    (ξ : (X → Alphabet) → F2) (Y : TableCoordinate Alphabet U → F2) (σ : F2)
    (τ : X → Alphabet → F2) :
    dotProduct (designAnswer (A := A) F ξ (Y + σ • selectorVector (S := U) τ) +
      designAnswer (A := A) F ξ Y) (selectorVector (S := A) τ) =
      σ * ∑ z, ξ z * ∏ p, τ p (z p) := by
  rcases BooleanCube.bit_eq_zero_or_one σ with rfl | rfl
  · simp [CharTwo.add_self_eq_zero]
  · rw [one_smul, one_mul, add_dotProduct, dotProduct_designAnswer F hA,
      dotProduct_designAnswer F hA, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [eval_tableRead_add_selector F hU, ← mul_add]
    change ξ z * diff F (fun p => τ p (z p)) (tableRead Y z) = _
    rw [hF]

end DesignPIR.Lib.Tasks
