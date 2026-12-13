import DesignPIR.Defs.Probes

/-! # From per-server to total communication for two servers -/

namespace DesignPIR.Lib.DepirTwo

/-- The iterated logarithm is at least one once the database contains four bits. -/
theorem one_le_loglog {n : ℕ} (hn : 4 ≤ n) : 1 ≤ loglog n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    apply (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    exact hn'
  unfold loglog
  apply (Real.le_logb_iff_rpow_le one_lt_two (by linarith only [hlog])).2
  simpa using hlog

/-- Summing the two per-server bounds costs at most one in the exponent constant. -/
theorem comm_le_of_per_server {n : ℕ} (hn : 4 ≤ n) {P : PIRScheme n 2} {C : ℝ}
    (h : ∀ b, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3)) :
    (P.comm : ℝ) ≤ (2 : ℝ) ^ ((C + 1) * loglog n ^ 3) := by
  have hL : 1 ≤ loglog n ^ 3 := one_le_pow₀ (one_le_loglog hn)
  rw [Scheme.comm, Fin.sum_univ_two, Nat.cast_add]
  calc
    ((P.qlen 0 + P.alen 0 : ℕ) : ℝ) + ((P.qlen 1 + P.alen 1 : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (C * loglog n ^ 3) + (2 : ℝ) ^ (C * loglog n ^ 3) :=
      add_le_add (h 0) (h 1)
    _ = (2 : ℝ) ^ (C * loglog n ^ 3 + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
      ring
    _ ≤ (2 : ℝ) ^ ((C + 1) * loglog n ^ 3) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [add_mul, one_mul]; gcongr)

/-- The two-server probe conclusion gives the introductory communication and storage
conclusion for the same scheme. -/
theorem intro_conclusion_of_depir_two {n : ℕ} (hn : 4 ≤ n) {P : PreprocessedPIRScheme n 2}
    {α ε C Kstorage Kanswer : ℝ} (h : P.DepirTwoConclusion α ε C Kstorage Kanswer) :
    P.IntroDepirConclusion α (C + 1) Kstorage :=
  ⟨h.1, h.2.1, comm_le_of_per_server hn (fun b => (h.2.2 b).1), fun b => (h.2.2 b).2.1⟩

end DesignPIR.Lib.DepirTwo
