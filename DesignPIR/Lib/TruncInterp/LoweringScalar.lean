import DesignPIR.Lib.TruncInterp.Functional
import DesignPIR.Lib.TruncInterp.LoweringData

/-! Interpolating the value of an individual lowering on binary entries. -/

namespace DesignPIR.Lib.TruncInterp

open Finset
open scoped Polynomial

noncomputable section

private theorem interpolate_scalar {K E : Type} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] [DecidableEq E]
    (θ : K) (ψ : K →ₗ[F2] F2) (nodes : Finset E) (g : Polynomial F2)
    (hg : g.natDegree < nodes.card) :
    algebraMap F2 E (ψ (g.eval₂ (algebraMap F2 K) θ)) =
      ∑ x : nodes, interpolationWeight θ ψ nodes x * g.eval₂ (algebraMap F2 E) (x : E) := by
  simp_rw [Polynomial.eval₂_eq_sum_range' _ hg, map_sum,
    ← Algebra.smul_def (R := F2) (A := K), map_smul, smul_eq_mul, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← sum_interpolationWeight_mul_pow θ ψ nodes (mem_range.mp hi), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private def powerBasisPolynomial {K : Type} [Field K] [Algebra F2 K] {n : ℕ}
    (B : Module.Basis (Fin n) F2 K) (c : K) : Polynomial F2 :=
  ∑ i : Fin n, Polynomial.C (B.coord i c) * Polynomial.X ^ i.val

private theorem powerBasisPolynomial_natDegree_le {K : Type} [Field K] [Algebra F2 K] {n : ℕ}
    (B : Module.Basis (Fin n) F2 K) (c : K) :
    (powerBasisPolynomial B c).natDegree ≤ n - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem eval₂_powerBasisPolynomial {K E : Type} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] {n : ℕ} (B : Module.Basis (Fin n) F2 K) (x : E) (c : K) :
    (powerBasisPolynomial B c).eval₂ (algebraMap F2 E) x = evaluatePowerBasis B x c := by
  simp [powerBasisPolynomial, evaluatePowerBasis, Polynomial.eval₂_finsetSum]

private theorem galoisBasis_eq_pow (m : ℕ) (hm : 0 < m) (i : Fin m) :
    galoisBasis m hm i = (galoisPowerBasis m).1.gen ^ i.val := by
  simp only [galoisBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    finCongr_symm_apply_coe]

private theorem loweringBasis_eq_pow {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (i : Fin a.card) :
    loweringBasis a ha (a.orderIsoOfFin rfl i) = loweringGenerator a ^ i.val := by
  rw [loweringBasis, Module.Basis.reindex_apply]
  change galoisBasis a.card ha
      ((a.orderIsoOfFin rfl).toEquiv.symm ((a.orderIsoOfFin rfl).toEquiv i)) = _
  rw [Equiv.symm_apply_apply]
  exact galoisBasis_eq_pow _ _ _

private theorem eval₂_powerBasisPolynomial_loweringGenerator {w : ℕ}
    (a : Finset (Fin w)) (ha : 0 < a.card) (c : GaloisField 2 a.card) :
    (powerBasisPolynomial (galoisBasis a.card ha) c).eval₂ (algebraMap F2 _) (loweringGenerator a)
      = c := by
  rw [eval₂_powerBasisPolynomial, evaluatePowerBasis]
  simpa only [galoisBasis_eq_pow, Algebra.smul_def, Module.Basis.coord_apply, loweringGenerator] using
    (galoisBasis a.card ha).sum_repr c

private theorem rowPolynomial_natDegree_le {w : ℕ} (a : Finset (Fin w))
    (s u : Finset (Fin w)) (z : EntryVector F2 (Fin w)) :
    (∑ i : Fin a.card, let p : Fin w := a.orderIsoOfFin rfl i
      Polynomial.C (z (insert p u) + if p ∈ s then z u else 0) * Polynomial.X ^ i.val :
        Polynomial F2).natDegree ≤ a.card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private def rowPolynomial {w : ℕ} (a s u : Finset (Fin w)) (z : EntryVector F2 (Fin w)) :
    Polynomial F2 :=
  ∑ i : Fin a.card, let p : Fin w := a.orderIsoOfFin rfl i
    Polynomial.C (z (insert p u) + if p ∈ s then z u else 0) * Polynomial.X ^ i.val

private theorem eval₂_rowPolynomial {w : ℕ} {E : Type} [Field E] [Algebra F2 E]
    (a s u : Finset (Fin w)) (z : EntryVector F2 (Fin w)) (x : E) :
    (rowPolynomial a s u z).eval₂ (algebraMap F2 E) x =
      loweringEntryMap a s x (EntryVector.ofBinary z) u := by
  rw [rowPolynomial, Polynomial.eval₂_finsetSum, loweringEntryMap_apply]
  apply sum_congr rfl
  intro i _
  dsimp only
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, map_add, EntryVector.ofBinary]
  split <;> simp_all [mul_comm]

private theorem eval₂_rowPolynomial_loweringGenerator {w : ℕ} (a s u : Finset (Fin w))
    (ha : 0 < a.card) (z : EntryVector F2 (Fin w)) :
    (rowPolynomial a s u z).eval₂ (algebraMap F2 _) (loweringGenerator a) =
      Lowering.invariantRow (loweringBasis a ha) u (ind s) z := by
  rw [eval₂_rowPolynomial, loweringEntryMap_apply, Lowering.invariantRow_apply]
  refine Fintype.sum_equiv (a.orderIsoOfFin rfl).toEquiv _ _ fun i => ?_
  change _ = loweringBasis a ha (a.orderIsoOfFin rfl i) * _
  dsimp only [EntryVector.ofBinary]
  rw [loweringBasis_eq_pow]
  simp only [ind]
  split <;> simp_all

theorem loweringAlpha_eq_packedAnswer {w : ℕ} (a s : Finset (Fin w)) (ha : 0 < a.card)
    (z : EntryVector F2 (Fin w)) :
    loweringAlpha a s ha = Lowering.packedAnswer (loweringBasis a ha) (ind s) z := by
  rw [loweringAlpha, Lowering.packedAnswer_apply]
  apply sum_congr rfl
  intro p _
  simp only [ind]
  split
  · rw [map_one, CharTwo.add_self_eq_zero, mul_zero]
  · rw [map_zero, add_zero, mul_one]

theorem interpolate_lowering_on_binary {w : ℕ} {E : Type} [Field E]
    [Algebra F2 E] [DecidableEq E] (a s : Finset (Fin w)) (ha : 0 < a.card)
    (S : Finset (Finset (Fin w))) (nodes : Finset E) (z : EntryVector F2 (Fin w))
    (hnodes : (S.card + 1) * (a.card - 1) < nodes.card) :
    algebraMap F2 E (loweringProjection a ha
      (loweringAlpha a s ha ^ (2 ^ a.card - 1 - S.card) *
        ∏ u ∈ S, Lowering.invariantRow (loweringBasis a ha) u (ind s) z)) =
      ∑ x : nodes, interpolationWeight (loweringGenerator a) (loweringProjection a ha) nodes x *
        evaluatePowerBasis (galoisBasis a.card ha) (x : E)
          (loweringAlpha a s ha ^ (2 ^ a.card - 1 - S.card)) *
        ∏ u ∈ S, loweringEntryMap a s (x : E) (EntryVector.ofBinary z) u := by
  let P := powerBasisPolynomial (galoisBasis a.card ha)
    (loweringAlpha a s ha ^ (2 ^ a.card - 1 - S.card))
  let Q := ∏ u ∈ S, rowPolynomial a s u z
  have hP : P.natDegree ≤ a.card - 1 := powerBasisPolynomial_natDegree_le _ _
  have hQ : Q.natDegree ≤ S.card * (a.card - 1) := by
    dsimp only [Q]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    exact (sum_le_sum fun u _ => rowPolynomial_natDegree_le a s u z).trans
      (by simp)
  have hg : (P * Q).natDegree < nodes.card :=
    (Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add hP hQ).trans (by rw [Nat.add_mul, one_mul, add_comm]))).trans_lt hnodes
  have h := interpolate_scalar (loweringGenerator a) (loweringProjection a ha) nodes (P * Q) hg
  have eval_prod {L : Type} [Field L] (f : F2 →+* L) (x : L) :
      Q.eval₂ f x = ∏ u ∈ S, (rowPolynomial a s u z).eval₂ f x :=
    map_prod (Polynomial.eval₂RingHom f x) _ _
  simp only [Polynomial.eval₂_mul, eval_prod, P] at h
  rw [eval₂_powerBasisPolynomial_loweringGenerator] at h
  have hrows :
      (∏ u ∈ S, (rowPolynomial a s u z).eval₂ (algebraMap F2 _) (loweringGenerator a)) =
        ∏ u ∈ S, Lowering.invariantRow (loweringBasis a ha) u (ind s) z :=
    prod_congr rfl (fun u _ => eval₂_rowPolynomial_loweringGenerator a s u ha z)
  rw [hrows] at h
  simpa only [eval₂_powerBasisPolynomial, eval₂_rowPolynomial, mul_assoc] using h

end

end DesignPIR.Lib.TruncInterp
