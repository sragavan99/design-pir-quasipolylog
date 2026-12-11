import DesignPIR.Lib.TranscendenceBound.Curve
import DesignPIR.Lib.TranscendenceBound.MonomialCounting

/-! The linear parametrizations of the points associated with a query. -/

namespace DesignPIR.Lib.TranscendenceBound

open Finset

/-- A row of the linear map that takes response coefficients to a point. -/
noncomputable def linearForm {K : Type*} [CommRing K] {m d : ℕ}
    (A : Fin d → Fin m → K) (j : Fin d) : MvPolynomial (Fin m) K :=
  ∑ t, MvPolynomial.C (A j t) * MvPolynomial.X t

/-- The point of the linear parametrization at the chosen response coefficients. -/
def linearPoint {K : Type*} [CommRing K] {m d : ℕ}
    (A : Fin d → Fin m → K) (v : Fin m → K) (j : Fin d) : K :=
  ∑ t, A j t * v t

@[simp] theorem eval_linearForm {K : Type*} [CommRing K] {m d : ℕ}
    (A : Fin d → Fin m → K) (v : Fin m → K) (j : Fin d) :
    MvPolynomial.eval v (linearForm A j) = linearPoint A v j := by
  simp only [linearForm, linearPoint, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem totalDegree_linearForm_le {K : Type*} [Field K] {m d : ℕ}
    (A : Fin d → Fin m → K) (j : Fin d) : (linearForm A j).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private noncomputable def restrictLinear {K : Type*} [Field K] {m d : ℕ}
    (p : Finset (Fin d) → K) (A : Fin d → Fin m → K) : MvPolynomial (Fin m) K :=
  multilinearEval MvPolynomial.C p (linearForm A)

private theorem totalDegree_restrictLinear_le {K : Type*} [Field K] {m d k : ℕ}
    (p : Finset (Fin d) → K) (hp : Homogeneous k p) (A : Fin d → Fin m → K) :
    (restrictLinear p A).totalDegree ≤ k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s _
  by_cases hs : s.card = k
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, ← hs]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa only [sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun j (_ : j ∈ s) => totalDegree_linearForm_le A j)
  · simp only [hp s hs, map_zero, zero_mul, MvPolynomial.totalDegree_zero, zero_le]

/-- When the number of squarefree degree-`k` monomials exceeds the number of restricted
coefficients, some nonzero degree-`k` squarefree polynomial vanishes along every given map. -/
theorem exists_homogeneous_vanishing {K ι : Type*} [Field K] [Fintype ι] {m d k : ℕ}
    (A : ι → Fin d → Fin m → K)
    (h : Fintype.card ι * Nat.choose (m + k) k < Nat.choose d k) :
    ∃ p : Finset (Fin d) → K, p ≠ 0 ∧ Homogeneous k p ∧
      ∀ a v, multilinearEval (RingHom.id K) p (linearPoint (A a) v) = 0 := by
  classical
  let S := (univ : Finset (Fin d)).powersetCard k
  let extend (c : S → K) (s : Finset (Fin d)) : K := if hs : s ∈ S then c ⟨s, hs⟩ else 0
  have hextAdd (c c' : S → K) (s : Finset (Fin d)) :
      extend (c + c') s = extend c s + extend c' s := by
    by_cases hs : s ∈ S <;> simp [extend, hs]
  have hextSMul (u : K) (c : S → K) (s : Finset (Fin d)) :
      extend (u • c) s = u * extend c s := by
    by_cases hs : s ∈ S <;> simp [extend, hs]
  let L : (S → K) →ₗ[K] ((ι × BoundedExponents m k) → K) :=
    { toFun := fun c a => (restrictLinear (extend c) (A a.1)).coeff a.2.val
      map_add' := by
        intro c c'
        funext a
        simp only [restrictLinear, multilinearEval, hextAdd, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, add_mul, sum_add_distrib, Pi.add_apply]
      map_smul' := by
        intro u c
        funext a
        simp only [restrictLinear, multilinearEval, hextSMul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, mul_assoc, ← mul_sum, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  have hdim : Module.finrank K ((ι × BoundedExponents m k) → K) <
      Module.finrank K (S → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_coe,
      card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (card_boundedExponents_le m k)).trans_lt h
  have hninj : ¬ Function.Injective L := fun hinj =>
    (not_le_of_gt hdim) (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : LinearMap.ker L ≠ ⊥ := fun he => hninj (LinearMap.ker_eq_bot.mp he)
  obtain ⟨c, hc, hcn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hp : Homogeneous k (extend c) := by
    intro s hs
    have hns : s ∉ S := fun hmem => hs (mem_powersetCard.mp hmem).2
    simp only [extend, dite_eq_right hns]
  refine ⟨extend c, ?_, hp, ?_⟩
  · intro hz
    apply hcn
    funext s
    have hf := congrFun hz s.val
    simpa only [extend, dite_eq_left s.prop, Pi.zero_apply] using hf
  · intro a v
    have hzero : restrictLinear (extend c) (A a) = 0 := by
      apply eq_zero_of_coeff_boundedExponents_eq_zero _ (totalDegree_restrictLinear_le _ hp _)
      intro s
      exact congrFun (LinearMap.mem_ker.mp hc) (a, s)
    have hs := congrArg (MvPolynomial.eval v) hzero
    simpa only [restrictLinear, map_multilinearEval, eval_linearForm,
      show (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id K by ext x; simp,
      map_zero] using hs

end DesignPIR.Lib.TranscendenceBound
