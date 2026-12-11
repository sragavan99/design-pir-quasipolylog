import DesignPIR.Proofs.thm_loglog_servers
import DesignPIR.Proofs.lem_smooth_code_compile
import DesignPIR.Lib.CodeCors.Bounds

namespace DesignPIR

open Lib.CodeCors

theorem cor_loglog_query_code : Statements.cor_loglog_query_code := by
  obtain ⟨K, n₀, hK, h⟩ := thm_loglog_servers
  let C := loglogPartiesConstant
  have hC : 0 < C := loglogPartiesConstant_pos
  refine ⟨C, 8 * C, 2, hC, by positivity, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  obtain ⟨R, hRpos, hR, P, hPc, hPp, hPl, hPx, hQ, hQlast, hSeed, hComm⟩ := h n hn2
  let w := ⌈Real.logb 2 n⌉₊
  let N := 1 + w + w.choose 2
  obtain ⟨hservers, hwidth⟩ := loglog_server_bounds hn4 hR
  have hsum : ((R * N : ℕ) : ℝ) ≤ C * loglog n * (7 * (Real.logb 2 n) ^ 2) := by
    push_cast
    exact mul_le_mul (le_trans (by push_cast; linarith) hservers) hwidth (by positivity)
      (mul_nonneg hC.le ((by linarith [one_le_loglog hn4]) : 0 ≤ loglog n))
  have hs : 1 ≤ R + 1 := by omega
  have hlen : 1 ≤ (R + 1) * Fintype.card P.Seed := Nat.mul_pos hs Fintype.card_pos
  obtain ⟨⟨code, d, hDe, hDs⟩, _⟩ :=
    lem_smooth_code_compile n (R + 1) P hn2 hs hPc hPp hPl hPx
  refine ⟨R + 1, (R + 1) * Fintype.card P.Seed, hs, hlen, hservers, ?_, code, d, hDe, hDs⟩
  change Fintype.card P.Seed = 2 ^ (R * N) at hSeed
  rw [hSeed, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hscale : 1 ≤ (Real.logb 2 n) ^ 2 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (one_le_log_two hn2) 2
  calc
    _ ≤ C * loglog n + C * loglog n * (7 * (Real.logb 2 n) ^ 2) :=
      add_le_add ((log_two_nat_le hs).trans hservers) hsum
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg hC.le (zero_le_one.trans (one_le_loglog hn4)))
        (sub_nonneg.mpr hscale)]

end DesignPIR
