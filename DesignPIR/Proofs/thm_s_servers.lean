import DesignPIR.Lib.SServers.Estimates
import DesignPIR.Proofs.lem_chain_x0
import DesignPIR.Proofs.prop_binary_recursion

/-! Proof of `thm:s-servers` in the paper's answer-recursion section. -/

namespace DesignPIR

open Lib.SServers

theorem thm_s_servers : Statements.thm_s_servers := by
  refine ⟨64, 16, by norm_num, ?_⟩
  intro c hc
  let k := 17 * c - 36
  refine ⟨256 * (4 : ℝ) ^ k, by positivity, ?_⟩
  intro n hn
  let x := binaryRecursionStart n
  let w := 2 ^ x - 1
  let L := Real.logb 2 n
  have ⟨hx, hnwidth, hxl, hxu, hxpow⟩ := binary_recursion_start_bounds hn
  have hw : 1 ≤ w := by
    have h : (2 : ℕ) ^ 1 ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hx
    dsimp [w]
    omega
  obtain ⟨R, hR, hRbound, levels, hz, hlast, _, hstep⟩ := lem_chain_x0 c x hc hx
  let T (j : Fin (R + 1)) := 2 ^ levels j - 1
  have hT0 : T 0 = w := by simp only [T, hz, w]
  have hTR : T (Fin.last R) = 0 := by simp only [T, hlast, pow_zero, Nat.sub_self]
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨P, hcorrect, hprivate, hlin, hxor, _, hM, _, hanswer, _⟩ :=
    prop_binary_recursion w k R hw hk hR T hT0 hTR hstep n hn hnwidth
  obtain ⟨hQ, _, _⟩ := hanswer
  have hq (b : Fin (2 ^ R)) : P.qlen b ≤ R * 2 ^ (k * x) := by
    have hwp : w + 1 = 2 ^ x := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide) _))
    rw [hQ b, Nat.mul_comm k x, pow_mul, ← hwp]
    exact hM
  refine ⟨hxl, hxu, R, hR, hRbound, P, hcorrect, hprivate, hlin, hxor, hq, ?_⟩
  intro hn16
  let a := 1 / (c : ℝ)
  have hcR : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  have ha1 : a ≤ 1 := (div_le_iff₀ hcR).mpr (by simpa using hc1)
  have ha0 : 0 ≤ a := div_nonneg zero_le_one hcR.le
  have hL : 1 ≤ L := one_le_logb_two hn
  have hLlog : 2 ≤ loglog n := two_le_loglog hn16
  have hserv : (2 : ℝ) ^ R ≤ 64 * L ^ a := by
    calc
      (2 : ℝ) ^ R ≤ (2 : ℝ) ^ ((x : ℝ) / c + 4) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hRbound
      _ = 16 * ((2 : ℝ) ^ x) ^ a := by
        have he : (x : ℝ) / c = (x : ℝ) * a := by simp [a, div_eq_mul_inv]
        have hfour : (2 : ℝ) ^ (4 : ℝ) = 16 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        rw [Real.rpow_add (by norm_num), hfour, he, Real.rpow_mul (by norm_num),
          Real.rpow_natCast, mul_comm]
      _ ≤ 16 * (4 * L) ^ a := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hxpow ha0) (by norm_num)
      _ = 16 * (4 ^ a * L ^ a) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
      _ ≤ 64 * L ^ a := by
        have h4 : (4 : ℝ) ^ a ≤ 4 := by
          calc
            (4 : ℝ) ^ a ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ = 4 := Real.rpow_one _
        have hp := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by linarith : 0 ≤ L) a)
        linarith only [hp]
  refine ⟨hserv, ?_⟩
  have hRlog : (R : ℝ) + 1 ≤ 4 * loglog n := by
    have hc4 : (4 : ℝ) ≤ c := by exact_mod_cast hc
    have hdiv : (x : ℝ) / c ≤ (x : ℝ) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hc4
    linarith only [hRbound, hdiv, hxu, hLlog]
  have hpow : (2 : ℝ) ^ (k * x) ≤ (4 : ℝ) ^ k * L ^ k :=
    calc
      (2 : ℝ) ^ (k * x) = ((2 : ℝ) ^ x) ^ k := by rw [Nat.mul_comm k x, pow_mul]
      _ ≤ (4 * L) ^ k := pow_le_pow_left₀ (by positivity) hxpow _
      _ = (4 : ℝ) ^ k * L ^ k := mul_pow _ _ _
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (k * x) := one_le_pow₀ (by norm_num)
  have hupload : (R : ℝ) * (2 : ℝ) ^ (k * x) + 1 ≤
      (4 * loglog n) * ((4 : ℝ) ^ k * L ^ k) := by
    calc
      _ ≤ ((R : ℝ) + 1) * (2 : ℝ) ^ (k * x) := by linarith only [hone]
      _ ≤ (4 * loglog n) * ((4 : ℝ) ^ k * L ^ k) :=
        mul_le_mul hRlog hpow (by positivity) (by linarith only [hLlog])
  have hcomm : (P.comm : ℝ) ≤ (2 : ℝ) ^ R * ((R : ℝ) * (2 : ℝ) ^ (k * x) + 1) := by
    exact_mod_cast comm_le_of_xor hq hxor
  have hkR : (k : ℝ) = 17 * (c : ℝ) - 36 := by
    dsimp [k]
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  calc
    _ ≤ (64 * L ^ a) * ((4 * loglog n) * ((4 : ℝ) ^ k * L ^ k)) :=
      hcomm.trans (mul_le_mul hserv hupload (by positivity) (by
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith : 0 ≤ L) _)))
    _ = 256 * (4 : ℝ) ^ k * L ^ (17 * (c : ℝ) - 36 + 1 / (c : ℝ)) * loglog n := by
      rw [← hkR]
      change _ = 256 * (4 : ℝ) ^ k * L ^ ((k : ℝ) + a) * loglog n
      rw [Real.rpow_add (by linarith : 0 < L), Real.rpow_natCast]
      ring

end DesignPIR
