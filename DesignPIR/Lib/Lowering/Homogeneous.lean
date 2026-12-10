import DesignPIR.Defs.RowPoly

/-! Homogeneous evaluation of a row polynomial and its translate. -/

namespace DesignPIR.Lib.Lowering

open Finset MvPolynomial

noncomputable section

variable {D : ℕ}

private theorem sum_exponents (β : Fin D →₀ ℕ) :
    β.sum (fun _ e => e) = ∑ i, β i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem sum_exponents_le_totalDegree {P : MvPolynomial (Fin D) F2}
    {β : Fin D →₀ ℕ} (hβ : β ∈ P.support) :
    ∑ i, β i ≤ P.totalDegree := by
  rw [← sum_exponents]
  exact le_totalDegree hβ

theorem totalDegree_translate_le (P : MvPolynomial (Fin D) F2) (b : Fin D → F2) :
    (translate P b).totalDegree ≤ P.totalDegree := by
  let s : Fin D → MvPolynomial (Fin D) F2 := fun i => X i + C (b i)
  change (aeval s P).totalDegree ≤ P.totalDegree
  have hs (i : Fin D) : (s i).totalDegree ≤ 1 := by
    simpa [s] using totalDegree_add (X i) (C (b i))
  have hsum : aeval s P = ∑ β ∈ P.support, aeval s (MvPolynomial.monomial β (P.coeff β)) := by
    rw [← map_sum, ← P.as_sum]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro β hβ
  rw [aeval_def, eval₂_monomial, Finsupp.prod_pow]
  calc
    (algebraMap F2 (MvPolynomial (Fin D) F2) (P.coeff β) * ∏ i, s i ^ β i).totalDegree
        ≤ (∏ i, s i ^ β i).totalDegree := by
      simpa using totalDegree_mul (C (P.coeff β)) (∏ i, s i ^ β i)
    _ ≤ ∑ i, (s i ^ β i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i, β i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (s i ^ β i).totalDegree ≤ β i * (s i).totalDegree := totalDegree_pow _ _
        _ ≤ β i := by simpa using Nat.mul_le_mul_left (β i) (hs i)
    _ ≤ P.totalDegree := sum_exponents_le_totalDegree hβ

/-- Evaluate the homogenization to degree Q at the new variable t and the old variables z. -/
def homogeneousEval {R : Type} [CommSemiring R] (f : F2 →+* R) (Q : ℕ)
    (P : MvPolynomial (Fin D) F2) (t : R) (z : Fin D → R) : R :=
  ∑ β ∈ P.support, f (P.coeff β) * t ^ (Q - ∑ i, β i) * ∏ i, z i ^ β i

private theorem map_homogeneousEval {R S : Type} [CommSemiring R] [CommSemiring S]
    (g : R →+* S) (f : F2 →+* R) (Q : ℕ) (P : MvPolynomial (Fin D) F2) (t : R)
    (z : Fin D → R) :
    g (homogeneousEval f Q P t z) =
      homogeneousEval (g.comp f) Q P (g t) (fun i => g (z i)) := by
  simp [homogeneousEval, map_sum, map_prod]

private theorem homogeneousEval_eq_of_ne_zero {K : Type} [Field K] (f : F2 →+* K)
    (Q : ℕ) (P : MvPolynomial (Fin D) F2) (hP : P.totalDegree ≤ Q) {t : K} (ht : t ≠ 0)
    (z : Fin D → K) :
    homogeneousEval f Q P t z = t ^ Q * P.eval₂ f (fun i => z i / t) := by
  rw [homogeneousEval, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hβQ := (sum_exponents_le_totalDegree hβ).trans hP
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ t ht hβQ, div_eq_mul_inv]
  -- The remaining terms differ only by order of multiplication.
  ring

private theorem eval₂_translate {R : Type} [CommSemiring R] (f : F2 →+* R)
    (P : MvPolynomial (Fin D) F2) (b : Fin D → F2) (z : Fin D → R) :
    (translate P b).eval₂ f z = P.eval₂ f (fun i => z i + f (b i)) := by
  let g := eval₂Hom f z
  have hg : g.comp C = f := by ext a; simp [g]
  change g (aeval (fun i => X i + C (b i)) P) = _
  rw [map_aeval]
  change eval₂Hom (g.comp C) _ P = _
  simp only [hg, map_add, g, eval₂Hom_X', eval₂Hom_C, coe_eval₂Hom]

private theorem homogeneousEval_translate_of_ne_zero {K : Type} [Field K] (f : F2 →+* K)
    (Q : ℕ) (P : MvPolynomial (Fin D) F2) (hP : P.totalDegree ≤ Q)
    (b : Fin D → F2) {t : K} (ht : t ≠ 0) (z : Fin D → K) :
    homogeneousEval f Q P t (fun i => z i + f (b i) * t) =
      homogeneousEval f Q (translate P b) t z := by
  rw [homogeneousEval_eq_of_ne_zero f Q P hP ht,
    homogeneousEval_eq_of_ne_zero f Q _ ((totalDegree_translate_le P b).trans hP) ht,
    eval₂_translate]
  congr 2
  ext i
  rw [add_div, mul_div_cancel_right₀ _ ht]

/-- Translating the old variables before homogenizing equals translating them by multiples of
the homogenizing variable afterward. The identity also holds when that variable is zero. -/
theorem homogeneousEval_translate {K : Type} [Field K] (f : F2 →+* K)
    (Q : ℕ) (P : MvPolynomial (Fin D) F2) (hP : P.totalDegree ≤ Q)
    (b : Fin D → F2) (t : K) (z : Fin D → K) :
    homogeneousEval f Q P t (fun i => z i + f (b i) * t) =
      homogeneousEval f Q (translate P b) t z := by
  let T := Polynomial K
  let L := FractionRing T
  let j := algebraMap T L
  let f' : F2 →+* T := Polynomial.C.comp f
  have hj : Function.Injective j := IsFractionRing.injective T L
  have hX : j Polynomial.X ≠ 0 := fun h => Polynomial.X_ne_zero (hj (h.trans j.map_zero.symm))
  have hpoly :
      homogeneousEval f' Q P Polynomial.X (fun i => Polynomial.C (z i) + f' (b i) * Polynomial.X) =
        homogeneousEval f' Q (translate P b) Polynomial.X (fun i => Polynomial.C (z i)) := by
    apply hj
    simp only [map_homogeneousEval, map_add, map_mul]
    exact homogeneousEval_translate_of_ne_zero (j.comp f') Q P hP b hX _
  have heval : (Polynomial.evalRingHom t).comp f' = f := by ext i; simp [f']
  simpa only [map_homogeneousEval, heval, map_add, map_mul, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, f', RingHom.comp_apply] using
    congrArg (Polynomial.evalRingHom t) hpoly

end

end DesignPIR.Lib.Lowering
