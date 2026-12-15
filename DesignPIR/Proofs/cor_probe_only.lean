import DesignPIR.Proofs.thm_depir_t_probes
import DesignPIR.Lib.DepirT.Asymptotic
import DesignPIR.Lib.RProbes.Raw

namespace DesignPIR

open Filter Lib

theorem cor_probe_only : Statements.cor_probe_only := by
  intro t ht ε hε
  obtain ⟨α, C, Ks, Ka, n₀, _, hscheme⟩ := thm_depir_t_probes t ht ε hε
  obtain ⟨n₁, hcomm⟩ := eventually_atTop.mp
    (DepirT.eventually_two_rpow_loglog_pow_le (2 * Nat.clog 2 (t + 1) + 1) C hε)
  let N := max n₀ n₁
  let s := ((t + 1 : ℕ) : ℝ)
  refine ⟨max α 0, max Ks (s * N), max Ka N, max (1 + s * Ka) (s * N), ?_⟩
  intro n hn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hεpow : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hnR hε.le
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hStorageBound : 0 ≤ max Ks (s * (N : ℝ)) :=
    (mul_nonneg hs (Nat.cast_nonneg N)).trans (le_max_right _ _)
  by_cases hN : N ≤ n
  · obtain ⟨P, hP, hLeaf⟩ := hscheme n ((le_max_left n₀ n₁).trans hN)
    obtain ⟨Q, hc, hprivate, hC, hlen, hreads, hLayout⟩ :=
      RProbes.exists_probeOnly_of_depirT hP hLeaf
    refine ⟨Q, hc, hprivate, ?_, ?_, fun b => ⟨?_, (hreads b).2⟩, hLayout⟩
    · calc
        _ ≤ (P.toPIRScheme.comm : ℝ) + s * (Ka * (n : ℝ) ^ ε) := hC
        _ ≤ (n : ℝ) ^ ε + s * (Ka * (n : ℝ) ^ ε) :=
          add_le_add (hP.2.2.1.trans (hcomm n ((le_max_right n₀ n₁).trans hN))) le_rfl
        _ = (1 + s * Ka) * (n : ℝ) ^ ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [hlen]
      calc
        _ ≤ Ks * (n : ℝ) ^ α := hP.2.2.2.1
        _ ≤ max Ks (s * N) * (n : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hnR (le_max_left _ _)) hStorageBound
    · exact (hreads b).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hN)
    have hNR : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    let Q := RTimingFacts.withCommonLeafStorage (DepirT.fullDatabaseScheme n t)
    obtain ⟨hc, hprivate, hC, hlen, hreads, hLayout⟩ := RProbes.fullDatabaseCommon_probe_bounds n t
    refine ⟨Q, hc, hprivate, ?_, ?_, fun b => ⟨?_, (hreads b).2⟩, fun _ => hLayout⟩
    · rw [hC, Nat.cast_mul]
      change s * (n : ℝ) ≤ _
      calc
        _ ≤ s * N := mul_le_mul_of_nonneg_left hnN hs
        _ ≤ max (1 + s * Ka) (s * N) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right ((mul_nonneg hs hNR).trans (le_max_right _ _)) hεpow
    · rw [hlen, Nat.cast_mul]
      change s * (n : ℝ) ≤ _
      calc
        _ ≤ s * N := mul_le_mul_of_nonneg_left hnN hs
        _ ≤ max Ks (s * N) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right hStorageBound (Real.one_le_rpow hnR (le_max_right _ _))
    · rw [(hreads b).1]
      exact hnN.trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right (hNR.trans (le_max_right _ _)) hεpow))

end DesignPIR
