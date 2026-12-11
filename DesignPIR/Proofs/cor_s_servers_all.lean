import DesignPIR.Lib.SServers.Padding
import DesignPIR.Proofs.cor_s_servers_tradeoff
import DesignPIR.Proofs.thm_main

/-! Proof of `cor:s-servers-all` in the paper's answer-recursion section. -/

namespace DesignPIR

open Lib.SServers
open Filter

private theorem comm_le_of_logb_le (C : ℕ) (x : ℝ) (h : Real.logb 2 C ≤ x) :
    (C : ℝ) ≤ (2 : ℝ) ^ x := by
  by_cases hC : C = 0
  · simpa only [hC, Nat.cast_zero] using Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) x
  · exact (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hC)).mp h

theorem cor_s_servers_all : Statements.cor_s_servers_all := by
  obtain ⟨hgamma, f, hf, hmain⟩ := thm_main
  obtain ⟨Ktrade, ntrade, hKtrade, htrade⟩ := cor_s_servers_tradeoff
  have hf_bound : ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ 1 * ‖loglog n ^ 2‖ :=
    hf.bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨nmain, hnmain⟩ := eventually_atTop.mp hf_bound
  let K := max (2 * Ktrade) 80
  let N := max 16 (max nmain ntrade)
  have hKN : (80 : ℝ) ≤ K := le_max_right _ _
  have hKT : 2 * Ktrade ≤ K := le_max_left _ _
  have hN16 : 16 ≤ N := le_max_left _ _
  refine ⟨K, N, by linarith only [hKN], by omega, ?_⟩
  intro n hnN s hs
  have hn16 : 16 ≤ n := hN16.trans hnN
  have hn : 2 ≤ n := by omega
  let x := binaryRecursionStart n
  let H := loglog n
  let D := Real.logb 2 (min (s : ℝ) (Real.logb 2 n))
  let R₀ := min (Nat.log 2 s) x
  obtain ⟨hbudget, hD, hD2, hD8⟩ := server_budget_bounds hn16 hs
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hR₀x : R₀ ≤ x := min_le_right _ _
  by_cases hR₀ : 8 ≤ R₀
  · obtain ⟨m, hm, P, hc, hp, ha, hr, _, _, hcomm⟩ := htrade n hn R₀ hR₀ hR₀x
    have hnt : ntrade ≤ n :=
      (le_max_right nmain ntrade).trans ((le_max_right 16 (max nmain ntrade)).trans hnN)
    have hD2' : D / 2 ≤ (R₀ : ℝ) := by linarith only [hD2]
    have hC : Real.logb 2 P.comm ≤ K * H ^ 2 / D := by
      calc
        _ ≤ Ktrade * H ^ 2 / R₀ := hcomm hnt
        _ ≤ Ktrade * H ^ 2 / (D / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD2'
        _ = (2 * Ktrade) * H ^ 2 / D := by ring
        _ ≤ K * H ^ 2 / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKT (sq_nonneg _)) hDpos.le
    have hms : m ≤ s := hm.trans hbudget
    obtain ⟨Q, hQc, hQp, hQa, hQr, hQ⟩ := exists_padded_scheme P hms hc hp ha hr
    exact ⟨Q, hQc, hQp, hQa, hQr, by rw [hQ]; exact comm_le_of_logb_le P.comm _ hC⟩
  · obtain ⟨P, hc, hp, ha, hr, hcomm⟩ := hmain n hn
    have hnm : nmain ≤ n :=
      (le_max_left nmain ntrade).trans ((le_max_right 16 (max nmain ntrade)).trans hnN)
    have hD8' : D ≤ 8 := hD8 (by omega)
    have hf_le : f n ≤ H ^ 2 := by
      have hf := hnmain n hnm
      change ‖f n‖ ≤ 1 * ‖H ^ 2‖ at hf
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg H)] at hf
      exact (le_abs_self _).trans hf
    have hh : gamma 24 / 2 * H ^ 2 ≤ 9 * H ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hgamma]) (sq_nonneg H)
    have hC : Real.logb 2 P.comm ≤ K * H ^ 2 / D := by
      calc
        _ ≤ 10 * H ^ 2 := by linarith only [hcomm, hh, hf_le]
        _ ≤ 80 * H ^ 2 / D := by
          apply (le_div_iff₀ hDpos).mpr
          calc
            (10 * H ^ 2) * D ≤ (10 * H ^ 2) * 8 :=
              mul_le_mul_of_nonneg_left hD8' (by positivity)
            _ = 80 * H ^ 2 := by ring
        _ ≤ K * H ^ 2 / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKN (sq_nonneg _)) hDpos.le
    obtain ⟨Q, hQc, hQp, hQa, hQr, hQ⟩ := exists_padded_scheme P hs hc hp ha hr
    exact ⟨Q, hQc, hQp, hQa, hQr, by rw [hQ]; exact comm_le_of_logb_le P.comm _ hC⟩

end DesignPIR
