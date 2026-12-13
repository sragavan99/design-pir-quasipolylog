import DesignPIR.Lib.DepirT.Asymptotic
import DesignPIR.Lib.DepirT.ReadOnly
import DesignPIR.Proofs.thm_depir_t_probes

namespace DesignPIR

open Filter Lib.DepirT

theorem cor_probe_only : Statements.cor_probe_only := by
  classical
  intro t ht ε hε
  obtain ⟨α, C, Ks, Ka, n₀, _, hscheme⟩ := thm_depir_t_probes t ht ε hε
  obtain ⟨n₁, hcomm⟩ := eventually_atTop.mp
    (eventually_two_rpow_loglog_pow_le (2 * Nat.clog 2 (t + 1) + 1) C hε)
  let N := max n₀ n₁
  let s : ℝ := t + 1
  refine ⟨max α 0, max Ks N, max Ka N, max (1 + s * Ka) (s * N), ?_⟩
  intro n hn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hεpow : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hnR hε.le
  by_cases hN : N ≤ n
  · obtain ⟨P, hcorrect, hprivate, hC, hb⟩ := hscheme n ((le_max_left n₀ n₁).trans hN)
    choose p g hp _ hxor using fun b => (hb b).2
    unfold ReadsWithXor at hxor
    choose addr C₀ hanswer using hxor
    refine ⟨probeOnly P p g addr C₀, probeOnly_correct P p g addr C₀ hcorrect hanswer,
      probeOnly_tPrivate P p g addr C₀ hprivate, ?_, ?_⟩
    · calc
        _ ≤ (P.toPIRScheme.comm : ℝ) + s * (Ka * (n : ℝ) ^ ε) :=
          by simpa only [s, Nat.cast_add, Nat.cast_one] using probeOnly_comm_le P p g addr C₀ hp
        _ ≤ (n : ℝ) ^ ε + s * (Ka * (n : ℝ) ^ ε) :=
          add_le_add (hC.trans (hcomm n ((le_max_right n₀ n₁).trans hN))) le_rfl
        _ = (1 + s * Ka) * (n : ℝ) ^ ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · intro b
      refine ⟨?_, ?_, probeOnly_readsOnly P p g addr C₀ b⟩
      · change (P.dlen b : ℝ) ≤ _
        calc
          _ ≤ Ks * (n : ℝ) ^ α := (hb b).1
          _ ≤ max Ks N * (n : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hnR (le_max_left _ _))
            ((Nat.cast_nonneg N).trans (le_max_right _ _))
      · exact (hp b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hN)
    have hs : 0 ≤ s := by dsimp [s]; positivity
    have hNR : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    refine ⟨fullDatabaseScheme n t, fullDatabaseScheme_correct n t,
      fullDatabaseScheme_tPrivate n t, ?_, ?_⟩
    · rw [fullDatabaseScheme_comm, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      change s * (n : ℝ) ≤ _
      calc
        _ ≤ s * N := mul_le_mul_of_nonneg_left hnN hs
        _ ≤ max (1 + s * Ka) (s * N) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right ((mul_nonneg hs hNR).trans (le_max_right _ _)) hεpow
    · intro b
      refine ⟨?_, ?_, fullDatabaseScheme_readsOnly n t b⟩
      · change (n : ℝ) ≤ _
        exact hnN.trans ((le_max_right _ _).trans
          (le_mul_of_one_le_right (hNR.trans (le_max_right _ _))
            (Real.one_le_rpow hnR (le_max_right _ _))))
      · change (n : ℝ) ≤ _
        exact hnN.trans ((le_max_right _ _).trans
          (le_mul_of_one_le_right (hNR.trans (le_max_right _ _)) hεpow))

end DesignPIR
