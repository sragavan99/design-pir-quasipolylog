import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation
import DesignPIR.Lib.BooleanCube.Designs

/-! Evaluating the multilinear extension of a function on the binary cube. -/

namespace DesignPIR.Lib.TruncInterp

open Finset

noncomputable section

variable {I E : Type} [Fintype I] [DecidableEq I] [Field E]

/-- Evaluate the multilinear extension of a cube function at field-valued entries. -/
def cubeEvaluate (y : I → E) : ((I → F2) → E) →ₗ[E] E :=
  ∑ B : Finset I, (∏ u ∈ B, y u) • ∑ z ∈ B.powerset, LinearMap.proj (ind z)

theorem cubeEvaluate_apply (y : I → E) (f : (I → F2) → E) :
    cubeEvaluate y f = ∑ B : Finset I, (∏ u ∈ B, y u) * cubeCoeff f B := by
  simp [cubeEvaluate, LinearMap.sum_apply, cubeCoeff, smul_eq_mul]

theorem cubeEvaluate_cubeMono [Algebra F2 E] (y : I → E) (B : Finset I) :
    cubeEvaluate y (fun z => algebraMap F2 E (cubeMono B z)) = ∏ u ∈ B, y u := by
  rw [cubeEvaluate_apply]
  have h (C : Finset I) :
      cubeCoeff (fun z => algebraMap F2 E (cubeMono B z)) C =
        algebraMap F2 E (cubeCoeff (cubeMono B) C) := by
    simp [cubeCoeff, map_sum]
  simp only [h, BooleanCube.cubeCoeff_cubeMono, apply_ite, map_one, map_zero,
    mul_one, mul_zero]
  simp

theorem cubeEvaluate_const_mul (y : I → E) (c : E) (f : (I → F2) → E) :
    cubeEvaluate y (fun z => c * f z) = c * cubeEvaluate y f :=
  (cubeEvaluate y).map_smul c f

theorem cubeEvaluate_sum {α : Type*} (y : I → E) (S : Finset α) (f : α → (I → F2) → E) :
    cubeEvaluate y (fun z => ∑ s ∈ S, f s z) = ∑ s ∈ S, cubeEvaluate y (f s) := by
  rw [← map_sum]
  congr 1
  funext z
  rw [Finset.sum_apply]

theorem evalAnswerCoefficient_eq_cubeEvaluate [Algebra F2 E] (F : MLPoly I) (b : Finset I)
    (y : EntryVector E I) :
    F.evalAnswerCoefficient b y =
      cubeEvaluate y (fun z => algebraMap F2 E (F.answerCoefficient b z)) := by
  classical
  rw [MLPoly.evalAnswerCoefficient, cubeEvaluate_apply]
  have hc (B : Finset (Finset I)) :
      cubeCoeff (fun z => algebraMap F2 E (F.answerCoefficient b z)) B =
        algebraMap F2 E (F.coeff b B) := by
    simp only [MLPoly.answerCoefficient, cubeCoeff, MLPoly.coeff, ← map_sum]
    rw [sum_comm]
  simp_rw [hc]
  rw [MLPoly.terms, filter_filter, sum_filter, Fintype.sum_prod_type]
  rw [sum_comm, Finset.sum_congr rfl]
  intro B _
  rw [Finset.sum_eq_single b]
  · obtain h | h := BooleanCube.bit_eq_zero_or_one (F.coeff b B) <;> simp [h]
  · intro a _ ha
    simp [ha]
  · simp

theorem evalAnswerCoefficient_sum [Algebra F2 E] {α : Type*} (S : Finset α) (F : α → MLPoly I)
    (b : Finset I) (y : EntryVector E I) :
    MLPoly.evalAnswerCoefficient (fun l z => ∑ a ∈ S, F a l z) b y =
      ∑ a ∈ S, (F a).evalAnswerCoefficient b y := by
  simp_rw [evalAnswerCoefficient_eq_cubeEvaluate, MLPoly.answerCoefficient, cubeCoeff]
  simp_rw [sum_comm (s := b.powerset), map_sum]
  exact cubeEvaluate_sum _ _ _

theorem evalAnswerCoefficient_monomial (a b : Finset I) (S : Finset (Finset I))
    (y : EntryVector E I) :
    (monomial a S).evalAnswerCoefficient b y = if a = b then ∏ u ∈ S, y u else 0 := by
  rw [MLPoly.evalAnswerCoefficient, show (monomial a S).terms = {(a, S)} from
    BooleanCube.terms_eq_of_eq_sum_monomial _ (by simp)]
  simp [Finset.sum_filter, Finset.sum_singleton]

/-- A product with one linear form per row has a multilinear extension if the selected
coordinates from distinct rows are distinct. -/
theorem cubeEvaluate_prod_linear [Algebra F2 E] {J D : Type} [Fintype J] [Fintype D]
    (y : I → E) (c : J → D → E) (v : J → D → I)
    (hv : ∀ d : J → D, Function.Injective (fun j => v j (d j))) :
    cubeEvaluate y (fun z => ∏ j, ∑ d, c j d * algebraMap F2 E (z (v j d))) =
      ∏ j, ∑ d, c j d * y (v j d) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [cubeEvaluate_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [cubeEvaluate_const_mul]
  apply congrArg ((∏ j, c j (d j)) * ·)
  let B : Finset I := univ.image (fun j => v j (d j))
  have hprod (f : I → E) :
      (∏ j, f (v j (d j))) = ∏ i ∈ B, f i :=
    (Finset.prod_image (fun _ _ _ _ hij => hv d hij)).symm
  have hfun : (fun z => ∏ j, algebraMap F2 E (z (v j (d j)))) =
      (fun z => algebraMap F2 E (cubeMono B z)) := by
    funext z
    rw [cubeMono, map_prod]
    exact hprod (fun i => algebraMap F2 E (z i))
  rw [hfun]
  exact (cubeEvaluate_cubeMono y B).trans (hprod y).symm

end

end DesignPIR.Lib.TruncInterp
