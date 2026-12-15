import DesignPIR.Statements.Codes
import DesignPIR.Lib.Legacy.Statements.Codes
import DesignPIR.Proofs.thm_loglog_servers
import DesignPIR.Proofs.thm_s_servers
import DesignPIR.Proofs.cor_s_servers_tradeoff
import DesignPIR.Lib.CodeCors.DPF
import DesignPIR.Lib.CodeCors.Bounds

namespace DesignPIR

open Lib.CodeCors

private theorem binaryRecursionStart_mono : Monotone binaryRecursionStart :=
  fun _ _ h => Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.clog_mono_right 2 h) 1)

theorem cor_many_party_dpf : Statements.cor_many_party_dpf := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, n₀, hC, h⟩ := thm_s_servers
    refine ⟨2 * C, max n₀ 2, by positivity, ?_⟩
    intro c hc
    let p := 17 * c - 36
    let a : ℝ := 1 / (c : ℝ)
    have hcR : (4 : ℝ) ≤ c := by exact_mod_cast hc
    have ha : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    obtain ⟨K, hK, h⟩ := h c hc
    refine ⟨5 * (8 : ℝ) ^ p, by positivity, ?_⟩
    intro n hn
    have hn4 : 4 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn' : 2 ≤ n + 1 := by omega
    let x := Real.logb 2 n
    let y := loglog n
    let x' := Real.logb 2 (↑(n + 1) : ℝ)
    let y' := loglog (n + 1)
    let x₀ := binaryRecursionStart (n + 1)
    have hy : 1 ≤ y := one_le_loglog hn4
    have hy' : 1 ≤ y' := one_le_loglog (by omega)
    have hx' : 1 ≤ x' := one_le_log_two hn'
    have hxcmp : x' ≤ 2 * x := log_two_succ_le hn2
    have hycmp : y' ≤ 2 * y := loglog_succ_le hn4
    obtain ⟨hlo, hhi, R, hRp, hR, P, hPc, hPp, hPl, hPx, hQ, hBound⟩ := h (n + 1) hn'
    have hx₀ : (x₀ : ℝ) ≤ 4 * y := by
      change (x₀ : ℝ) ≤ y' + 2 at hhi
      linarith
    have hRy : (R : ℝ) ≤ 5 * y := by
      change (R : ℝ) ≤ (x₀ : ℝ) / c + 4 at hR
      have hdiv : (x₀ : ℝ) / c ≤ y := by
        apply (div_le_iff₀ (by positivity)).mpr
        exact hx₀.trans (calc
          4 * y = y * 4 := mul_comm _ _
          _ ≤ y * c := mul_le_mul_of_nonneg_left hcR (by linarith))
      linarith
    have hpow : (2 : ℝ) ^ x₀ ≤ 8 * x := by
      rw [← Real.rpow_natCast]
      change (x₀ : ℝ) ≤ y' + 2 at hhi
      calc
        _ ≤ (2 : ℝ) ^ (y' + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hhi
        _ = 4 * x' := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hyEq : (2 : ℝ) ^ y' = x' := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
          rw [hyEq]
          norm_num
          ring
        _ ≤ _ := by linarith
    have hs : 1 ≤ 2 ^ R := Nat.one_le_two_pow
    obtain ⟨D, hDc, hDp, hlen⟩ := exists_binary_dpf (by omega : 1 ≤ n) hs P hPc hPp hPx
    refine ⟨2 ^ R, hs, D, hDc, hDp, ?_, ?_⟩
    · have hS := (hBound (by omega)).1
      push_cast
      change (2 : ℝ) ^ R ≤ 2 * C * x ^ a
      change (2 : ℝ) ^ R ≤ C * x' ^ a at hS
      calc
        _ ≤ _ := hS
        _ ≤ C * ((2 * x) ^ a) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) hxcmp ha) hC.le
        _ = C * (2 ^ a * x ^ a) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
        _ ≤ _ := by
          have htwo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1
          rw [Real.rpow_one] at htwo
          calc
            _ ≤ C * (2 * x ^ a) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (by linarith) _)) hC.le
            _ = _ := by ring
    · have hk : D.keySize ≤ R * 2 ^ (p * x₀) := by
        apply dpf_keySize_le
        intro b i g ω
        rw [hlen]
        exact hQ b
      change (D.keySize : ℝ) ≤ 5 * (8 : ℝ) ^ p * x ^ p * y
      calc
        _ ≤ ((R * 2 ^ (p * x₀) : ℕ) : ℝ) := by exact_mod_cast hk
        _ = (R : ℝ) * ((2 : ℝ) ^ x₀) ^ p := by
          push_cast
          rw [Nat.mul_comm p x₀, pow_mul]
        _ ≤ (5 * y) * (8 * x) ^ p := mul_le_mul hRy
          (pow_le_pow_left₀ (by positivity) hpow _) (by positivity) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  · obtain ⟨K, n₀, hK, h⟩ := cor_s_servers_tradeoff
    refine ⟨4 * K, max n₀ 2, by positivity, ?_⟩
    intro n hn R₀ hR₀ hR
    have hn4 : 4 ≤ n := by omega
    obtain ⟨s, hs, P, hPc, hPp, hPl, hPr, hPx, hExact, hComm⟩ :=
      h (n + 1) (by omega) R₀ hR₀ (hR.trans (binaryRecursionStart_mono (Nat.le_succ n)))
    have hsp := scheme_servers_pos P (by omega) hPc hPx
    obtain ⟨D, hDc, hDp, hlen⟩ := exists_binary_dpf (by omega : 1 ≤ n) hsp P hPc hPp hPx
    refine ⟨s, hsp, hs, D, hDc, hDp, ?_⟩
    intro i g ω
    have hTotal : (∑ b, (D.gen i g ω b).val.length) ≤ P.comm := by
      rw [Scheme.comm]
      exact Finset.sum_le_sum fun b _ => (hlen b i g ω).le.trans (Nat.le_add_right _ _)
    have hPosComm : 0 < (P.comm : ℝ) := by exact_mod_cast scheme_comm_pos P hsp hPx
    have hExp := (Real.logb_le_iff_le_rpow (by norm_num) hPosComm).mp (hComm (by omega))
    have hPos : 0 ≤ loglog (n + 1) := zero_le_one.trans (one_le_loglog (by omega))
    have hsq := pow_le_pow_left₀ hPos (loglog_succ_le hn4) 2
    calc
      _ ≤ (P.comm : ℝ) := by exact_mod_cast hTotal
      _ ≤ _ := hExp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          _ ≤ K * (2 * loglog n) ^ 2 := mul_le_mul_of_nonneg_left hsq hK.le
          _ = _ := by ring)
  · obtain ⟨K, n₀, hK, h⟩ := thm_loglog_servers
    let C := loglogPartiesConstant
    have hC : 0 < C := loglogPartiesConstant_pos
    refine ⟨2 * C, 56 * C, 2, by positivity, by positivity, ?_⟩
    intro n hn
    have hn4 : 4 ≤ n := by omega
    have hn4' : 4 ≤ n + 1 := by omega
    obtain ⟨R, hRpos, hR, P, hPc, hPp, hPl, hPx, hQ, hQlast, hSeed, hComm⟩ :=
      h (n + 1) (by omega)
    let x := Real.logb 2 n
    let x' := Real.logb 2 (↑(n + 1) : ℝ)
    let y := loglog n
    let y' := loglog (n + 1)
    let w := ⌈x'⌉₊
    let N := 1 + w + w.choose 2
    obtain ⟨hServers, hWidth⟩ := loglog_server_bounds hn4' hR
    have hx : 1 ≤ x := one_le_log_two (by omega)
    have hx' : 1 ≤ x' := one_le_log_two (by omega)
    have hy : 1 ≤ y := one_le_loglog hn4
    have hS : ((R + 1 : ℕ) : ℝ) ≤ 2 * C * y := by
      calc
        _ ≤ C * y' := hServers
        _ ≤ C * (2 * y) := mul_le_mul_of_nonneg_left (loglog_succ_le hn4) hC.le
        _ = _ := by ring
    have hN : (N : ℝ) ≤ 28 * x ^ 2 := by
      calc
        _ ≤ 7 * x' ^ 2 := hWidth
        _ ≤ 7 * (2 * x) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hx') (log_two_succ_le (by omega)) _) (by norm_num)
        _ = _ := by ring
    have hsp : 1 ≤ R + 1 := by omega
    obtain ⟨D, hDc, hDp, hlen⟩ := exists_binary_dpf (by omega : 1 ≤ n) hsp P hPc hPp hPx
    refine ⟨R + 1, hsp, D, hDc, hDp, hS, ?_⟩
    have hk : D.keySize ≤ R * N := by
      apply dpf_keySize_le
      intro b i g ω
      rw [hlen]
      induction b using Fin.lastCases with
      | last => exact hQlast.le
      | cast j => exact (hQ j).le.trans (Nat.mul_le_mul_right N j.isLt)
    calc
      (D.keySize : ℝ) ≤ (R : ℝ) * N := by exact_mod_cast hk
      _ ≤ (2 * C * y) * (28 * x ^ 2) := mul_le_mul
        (le_trans (by push_cast; linarith) hS) hN (by positivity) (by positivity)
      _ = _ := by ring

end DesignPIR
