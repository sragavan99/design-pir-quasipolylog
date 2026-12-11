import DesignPIR.Statements.LowerBound

/-! Counting target-query events using the common marginals. -/

namespace DesignPIR.Lib.TranscendenceBound

open scoped ENNReal
open Finset

private theorem sum_marginal_event_le {F : Type} {n : ℕ} (P : LowerBoundScheme F n)
    (priv : P.Private) (i₀ : Fin n) (b : Fin 2) (targets : P.Query b → Finset (Fin n))
    (M : ℕ) (hM : ∀ u, (targets u).card ≤ M) :
    (∑ i, (P.law i).toOuterMeasure {q | i ∈ targets (q b)}) ≤ (M : ℝ≥0∞) := by
  classical
  simp_rw [show ∀ i : Fin n,
      (P.law i).toOuterMeasure {q | i ∈ targets (q b)} =
        (P.marginal i₀ b).toOuterMeasure {u | i ∈ targets u} by
    intro i
    rw [← priv b i i₀, LowerBoundScheme.marginal, PMF.toOuterMeasure_map_apply]
    rfl]
  simp_rw [PMF.toOuterMeasure_apply]
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  rw [tsum_comm]
  simp_rw [tsum_fintype]
  calc
    _ = ∑' u, (targets u).card * (P.marginal i₀ b) u := by
      apply tsum_congr
      intro u
      simp only [Set.indicator, Set.mem_ofPred_eq]
      let f : Fin n → ℝ≥0∞ := fun _ => (P.marginal i₀ b) u
      calc
        _ = ∑ i, if i ∈ targets u then f i else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ targets u <;> simp [hi, f]
        _ = ∑ i ∈ univ.filter (fun i => i ∈ targets u), f i :=
          (Finset.sum_filter (fun i => i ∈ targets u) f).symm
        _ = _ := by
          rw [show univ.filter (fun i => i ∈ targets u) = targets u by ext; simp]
          simp [f, nsmul_eq_mul]
    _ ≤ ∑' u, M * (P.marginal i₀ b) u :=
      tsum_le_tsum fun u => by
        gcongr
        exact hM u
    _ = M := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- If every supported query pair with the selected query in `H` belongs to one of `k` events
indexed by the query at a single server, and each such query has at most `M` eligible targets,
then the selected query mass times `n` is at most `k * M`. -/
theorem queryMass_mul_le_of_cover {F : Type} {n k : ℕ} (P : LowerBoundScheme F n)
    (priv : P.Private) (i₀ : Fin n) (b : Fin 2) (H : Finset (P.Query b))
    (server : Fin k → Fin 2) (targets : (r : Fin k) → P.Query (server r) → Finset (Fin n))
    (M : ℕ) (hM : ∀ r u, (targets r u).card ≤ M)
    (cover : ∀ i q, q ∈ (P.law i).support → q b ∈ H → ∃ r, i ∈ targets r (q (server r))) :
    P.queryMass i₀ b H * n ≤ (k * M : ℕ) := by
  classical
  let A := (P.marginal i₀ b).toOuterMeasure (H : Set (P.Query b))
  have hA : ∀ i : Fin n, A = (P.law i).toOuterMeasure {q | q b ∈ H} := by
    intro i
    rw [show A = (P.marginal i₀ b).toOuterMeasure (H : Set (P.Query b)) from rfl,
      ← priv b i i₀, LowerBoundScheme.marginal, PMF.toOuterMeasure_map_apply]
    rfl
  have hbound : A * (n : ℝ≥0∞) ≤ (k * M : ℕ) := by
    calc
      A * (n : ℝ≥0∞) = ∑ i : Fin n, A := by simp [mul_comm]
      _ ≤ ∑ i : Fin n, ∑ r : Fin k,
          (P.law i).toOuterMeasure {q | i ∈ targets r (q (server r))} := by
        apply sum_le_sum
        intro i _
        rw [hA i]
        refine ((P.law i).toOuterMeasure_mono ?_).trans
          (MeasureTheory.measure_iUnion_fintype_le _ _)
        intro q hq
        obtain ⟨r, hr⟩ := cover i q hq.2 hq.1
        exact Set.mem_iUnion.mpr ⟨r, hr⟩
      _ = ∑ r : Fin k, ∑ i : Fin n,
          (P.law i).toOuterMeasure {q | i ∈ targets r (q (server r))} := sum_comm
      _ ≤ ∑ _r : Fin k, (M : ℝ≥0∞) :=
        sum_le_sum fun r _ => sum_marginal_event_le P priv i₀ (server r) (targets r) M (hM r)
      _ = (k * M : ℕ) := by simp
  have hh := ENNReal.toReal_mono (ENNReal.natCast_ne_top (k * M)) hbound
  change A.toReal * n ≤ _
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hh

end DesignPIR.Lib.TranscendenceBound
