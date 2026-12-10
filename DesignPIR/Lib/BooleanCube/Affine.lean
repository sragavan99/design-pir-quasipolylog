import DesignPIR.Lib.BooleanCube.Coefficients

/-! Degree bounds for affine substitution and for the products of its coordinates. -/

namespace DesignPIR.Lib.BooleanCube

open Finset

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem cubeDeg_le_iff {V : Type} [AddCommMonoid V]
    {g : (S → F2) → V} {d : WithBot ℕ} :
    cubeDeg g ≤ d ↔ ∀ R, cubeCoeff g R ≠ 0 → (R.card : WithBot ℕ) ≤ d := by
  classical
  simp [cubeDeg, Finset.sup_le_iff]

omit [Fintype S] in
private theorem cubeCoeff_sum {I V : Type} [AddCommMonoid V]
    (M : Finset I) (f : I → (S → F2) → V) (T : Finset S) :
    cubeCoeff (fun x => ∑ i ∈ M, f i x) T = ∑ i ∈ M, cubeCoeff (f i) T := by
  unfold cubeCoeff
  exact sum_comm

omit [Fintype S] in
private theorem cubeCoeff_add {V : Type} [AddCommMonoid V]
    (f g : (S → F2) → V) (T : Finset S) :
    cubeCoeff (fun x => f x + g x) T = cubeCoeff f T + cubeCoeff g T := by
  unfold cubeCoeff
  exact sum_add_distrib

omit [Fintype S] in
private theorem cubeCoeff_smul_const {V : Type} [AddCommMonoid V] [Module F2 V]
    (f : (S → F2) → F2) (v : V) (T : Finset S) :
    cubeCoeff (fun x => f x • v) T = cubeCoeff f T • v := by
  unfold cubeCoeff
  exact sum_smul.symm

private theorem cubeDeg_sum_le {I V : Type} [AddCommMonoid V]
    {M : Finset I} {f : I → (S → F2) → V} {d : WithBot ℕ}
    (h : ∀ i ∈ M, cubeDeg (f i) ≤ d) : cubeDeg (fun x => ∑ i ∈ M, f i x) ≤ d := by
  refine cubeDeg_le_iff.mpr fun T hT => ?_
  by_contra hTd
  apply hT
  rw [cubeCoeff_sum]
  refine sum_eq_zero fun i hi => ?_
  by_contra hne
  exact hTd ((cubeDeg_le_iff.mp (h i hi)) T hne)

private theorem cubeDeg_add_le {V : Type} [AddCommMonoid V]
    {f g : (S → F2) → V} {d : WithBot ℕ}
    (hf : cubeDeg f ≤ d) (hg : cubeDeg g ≤ d) : cubeDeg (fun x => f x + g x) ≤ d := by
  refine cubeDeg_le_iff.mpr fun T hT => ?_
  by_cases hne : cubeCoeff f T = 0
  · rw [cubeCoeff_add, hne, zero_add] at hT
    exact cubeDeg_le_iff.mp hg T hT
  · exact cubeDeg_le_iff.mp hf T hne

private theorem cubeDeg_smul_const_le {V : Type} [AddCommMonoid V] [Module F2 V]
    (f : (S → F2) → F2) (v : V) : cubeDeg (fun x => f x • v) ≤ cubeDeg f := by
  refine cubeDeg_le_iff.mpr fun T hT => card_le_cubeDeg ?_
  intro h
  apply hT
  rw [cubeCoeff_smul_const, h, zero_smul]

private theorem cubeDeg_cubeMono_le (T : Finset S) : cubeDeg (cubeMono T) ≤ T.card := by
  refine cubeDeg_le_iff.mpr fun U hU => ?_
  rw [cubeCoeff_cubeMono] at hU
  by_cases h : U = T
  · simp [h]
  · simp [h] at hU

private theorem cubeMono_union (R T : Finset S) (x : S → F2) :
    cubeMono (R ∪ T) x = cubeMono R x * cubeMono T x := by
  obtain ⟨U, rfl⟩ := (indEquiv (S := S)).surjective x
  change cubeMono (R ∪ T) (ind U) = cubeMono R (ind U) * cubeMono T (ind U)
  by_cases hR : R ⊆ U <;> by_cases hT : T ⊆ U <;> simp [cubeMono_ind, union_subset_iff, hR, hT]

/-- Multiplying two expansions unions the variable sets of the monomials. -/
private theorem cubeDeg_mul_le {f g : (S → F2) → F2} {a b : ℕ}
    (hf : cubeDeg f ≤ a) (hg : cubeDeg g ≤ b) :
    cubeDeg (fun x => f x * g x) ≤ ((a + b : ℕ) : WithBot ℕ) := by
  have expand : (fun x => f x * g x) = fun x =>
      ∑ R : Finset S, ∑ U : Finset S, cubeMono (R ∪ U) x • (cubeCoeff f R * cubeCoeff g U) := by
    funext x
    rw [eq_sum_cubeMono_smul_cubeCoeff f x, eq_sum_cubeMono_smul_cubeCoeff g x]
    simp only [smul_eq_mul]
    rw [sum_mul]
    simp only [mul_sum, cubeMono_union]
    exact sum_congr rfl fun R _ => sum_congr rfl fun U _ => by ac_rfl
  refine cubeDeg_le_iff.mpr fun T hT => ?_
  by_contra hbound
  apply hT
  rw [expand]
  simp only [cubeCoeff_sum, cubeCoeff_smul_const, cubeCoeff_cubeMono]
  refine sum_eq_zero fun R _ => sum_eq_zero fun U _ => ?_
  by_cases hR : cubeCoeff f R = 0
  · simp [hR]
  by_cases hU : cubeCoeff g U = 0
  · simp [hU]
  by_cases h : T = R ∪ U
  · subst T
    have hRa := WithBot.coe_le_coe.mp ((card_le_cubeDeg hR).trans hf)
    have hUb := WithBot.coe_le_coe.mp ((card_le_cubeDeg hU).trans hg)
    exact (hbound (WithBot.coe_le_coe.mpr ((card_union_le R U).trans
      (Nat.add_le_add hRa hUb)))).elim
  · simp [h]

variable {S' : Type} [Fintype S'] [DecidableEq S']

omit [Fintype S] [DecidableEq S] in
private theorem cubeDeg_affine_apply_le (A : (S' → F2) →ᵃ[F2] (S → F2)) (i : S) :
    cubeDeg (fun x => A x i) ≤ 1 := by
  have expand : (fun x => A x i) = fun x =>
      (∑ j : S', cubeMono {j} x • A.linear (Pi.single j 1) i) + cubeMono ∅ x • A 0 i := by
    funext x
    have hx : (∑ j : S', x j • Pi.single j (1 : F2)) = x := by
      simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
    have hlin : A.linear x = ∑ j : S', x j • A.linear (Pi.single j 1) := by
      calc
        A.linear x = A.linear (∑ j : S', x j • Pi.single j (1 : F2)) :=
          congrArg A.linear hx.symm
        _ = _ := by simp only [map_sum, LinearMap.map_smul]
    have hA : A x = A.linear x + A 0 := congrFun A.decomp x
    simp only [hA, hlin, Pi.add_apply, cubeMono, prod_singleton, prod_empty, one_smul,
      Finset.sum_apply, Pi.smul_apply]
  rw [expand]
  apply cubeDeg_add_le
  · apply cubeDeg_sum_le
    intro j _
    exact (cubeDeg_smul_const_le _ _).trans ((cubeDeg_cubeMono_le {j}).trans
      (by rw [card_singleton]; rfl))
  · exact (cubeDeg_smul_const_le _ _).trans ((cubeDeg_cubeMono_le ∅).trans
      (by rw [card_empty]; exact zero_le_one))

omit [Fintype S] in
/-- A pulled-back monomial is a product of as many affine functions as it has coordinates. -/
private theorem cubeDeg_cubeMono_affine_le (A : (S' → F2) →ᵃ[F2] (S → F2)) (R : Finset S) :
    cubeDeg (fun x => cubeMono R (A x)) ≤ R.card := by
  induction R using Finset.induction_on with
  | empty =>
    exact cubeDeg_cubeMono_le (S := S') ∅
  | @insert i R hi ih =>
    have heq : (fun x => cubeMono (insert i R) (A x)) =
        fun x => cubeMono R (A x) * A x i := by
      funext x
      simp [cubeMono, prod_insert hi, mul_comm]
    rw [heq, card_insert_of_notMem hi]
    exact cubeDeg_mul_le ih (cubeDeg_affine_apply_le A i)

/-- Pullback along an affine map does not increase the Boolean degree. -/
theorem cubeDeg_affine {V : Type} [AddCommGroup V] [Module F2 V]
    (g : (S → F2) → V) (A : (S' → F2) →ᵃ[F2] (S → F2)) :
    cubeDeg (fun x => g (A x)) ≤ cubeDeg g := by
  have expand : (fun x => g (A x)) = fun x =>
      ∑ R : Finset S, cubeMono R (A x) • cubeCoeff g R :=
    funext fun x => eq_sum_cubeMono_smul_cubeCoeff g (A x)
  rw [expand]
  apply cubeDeg_sum_le
  intro R _
  by_cases h : cubeCoeff g R = 0
  · refine cubeDeg_le_iff.mpr fun T hT => ?_
    exact (hT (by rw [cubeCoeff_smul_const, h, smul_zero])).elim
  · exact (cubeDeg_smul_const_le _ _).trans
      ((cubeDeg_cubeMono_affine_le A R).trans (card_le_cubeDeg h))

end DesignPIR.Lib.BooleanCube
