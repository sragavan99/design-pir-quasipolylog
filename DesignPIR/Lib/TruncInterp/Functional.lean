import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation

/-! Interpolation followed by a binary-linear functional. -/

namespace DesignPIR.Lib.TruncInterp

open Finset
open scoped BigOperators Polynomial

noncomputable section

theorem sum_interpolationWeight_mul_pow {K E : Type*} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] [DecidableEq E]
    (θ : K) (ψ : K →ₗ[F2] F2) (nodes : Finset E) {i : ℕ}
    (hi : i < nodes.card) :
    (∑ x : nodes, interpolationWeight θ ψ nodes x * (x : E) ^ i) =
      algebraMap F2 E (ψ (θ ^ i)) := by
  have h := Lagrange.eq_interpolate (s := nodes) (v := id) (f := (Polynomial.X : E[X]) ^ i)
    (fun _ _ _ _ h => h) (by simpa using hi)
  have hc (k : ℕ) :
      (∑ x : nodes, (Lagrange.basis nodes id (x : E)).coeff k * (x : E) ^ i) =
        if i = k then 1 else 0 := by
    have h' := congrArg (fun p : E[X] => p.coeff k) h
    simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, id_eq] at h'
    rw [← Finset.sum_attach] at h'
    simpa only [mul_comm, Finset.attach_eq_univ, eq_comm] using h'.symm
  simp only [interpolationWeight, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hc, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · simp [hi]

@[simp] theorem coeff_applyCoefficientFunctional {K σ : Type*} [Field K] [Algebra F2 K]
    (ψ : K →ₗ[F2] F2) (g : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (applyCoefficientFunctional ψ g).coeff m = ψ (g.coeff m) := by
  classical
  simp only [applyCoefficientFunctional, Finsupp.sum, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hnm
    simp [hnm]
  · intro hm
    have hz : g.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    simp [hz]

theorem interp_functional : Statements.lem_interp_functional := by
  classical
  intro K E _ _ _ _ θ ψ nodes σ g hg
  by_cases hg0 : g = 0
  · subst g
    ext m
    simp [MvPolynomial.coeff_map]
  have hn : g.natDegree < nodes.card := by
    exact_mod_cast (Polynomial.degree_eq_natDegree hg0 ▸ hg)
  have hcoeff {L : Type} [Field L] [Algebra F2 L] (z : L) (m : σ →₀ ℕ) :
      (g.eval₂ (MvPolynomial.map (algebraMap F2 L)) (MvPolynomial.C z)).coeff m =
        ∑ i ∈ range nodes.card, algebraMap F2 L ((g.coeff i).coeff m) * z ^ i := by
    rw [Polynomial.eval₂_eq_sum_range' _ hn]
    simp only [MvPolynomial.coeff_sum, ← map_pow, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext m
  simp only [MvPolynomial.coeff_map, coeff_applyCoefficientFunctional, hcoeff,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, map_sum]
  simp_rw [← Algebra.smul_def (R := F2) (A := K), map_smul, smul_eq_mul, map_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← sum_interpolationWeight_mul_pow θ ψ nodes (mem_range.mp hi), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end

end DesignPIR.Lib.TruncInterp
