import DesignPIR.Statements.LowerBound

/-!
# Binomial estimates for the logarithmic lower bound
-/

namespace DesignPIR.Lib.LinearLB

/-- The choice of degree in the proof of `cor:lb-log-form`. -/
lemma exists_degree (h m k : ℕ) (hh : 0 < h) (hm : 2 ≤ m) (hk : 0 < k) (hkm : k ≤ m) :
    ∃ d : ℕ, k ≤ d ∧ h * m.choose k < d.choose k ∧
      (k * (2 * d * k + 1) : ℝ) ≤ (h : ℝ) ^ (1 / (k : ℝ)) * (m : ℝ) ^ 7 := by
  let r : ℝ := (h : ℝ) ^ (1 / (k : ℝ))
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hh) (by positivity)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hrm : (m : ℝ) ≤ r * m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg m)
  let d : ℕ := ⌈2 * (r * m)⌉₊
  have hd : 2 * (r * m) ≤ (d : ℝ) := Nat.le_ceil _
  have hd' : (d : ℝ) < 2 * (r * m) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hkd : k ≤ d := by
    exact_mod_cast (show (k : ℝ) ≤ d by linarith only [hkmR, hrm, hd, hmR])
  have hsub : r * m < ((d + 1 - k : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : k ≤ d + 1)]
    linarith only [hd, hrm, hkmR]
  have hrpow : r ^ k = (h : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg h), one_div, inv_mul_cancel₀ hkR.ne',
      Real.rpow_one]
  have hchoose : h * m.choose k < d.choose k := by
    have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    exact_mod_cast (calc
      (h : ℝ) * m.choose k ≤ (h : ℝ) * ((m : ℝ) ^ k / k.factorial) :=
        mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div (α := ℝ) k m) (by positivity)
      _ = (r * m) ^ k / k.factorial := by rw [mul_pow, hrpow, mul_div_assoc]
      _ < ((d + 1 - k : ℕ) : ℝ) ^ k / k.factorial :=
        div_lt_div_of_pos_right (pow_lt_pow_left₀ hsub (by positivity) hk.ne') hfact
      _ ≤ (d.choose k : ℝ) := Nat.pow_le_choose (α := ℝ) k d)
  refine ⟨d, hkd, hchoose, ?_⟩
  have hdk : (1 : ℝ) ≤ (d : ℝ) * k := by
    exact_mod_cast (show 1 ≤ d * k by exact Nat.mul_pos (by omega) hk)
  have hceil : (d : ℝ) ≤ 3 * r * m := by linarith only [hd', hrm, hmR]
  have hfour : (9 : ℝ) ≤ (m : ℝ) ^ 4 := by
    calc
      (9 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hmR _
  calc
    (k * (2 * d * k + 1) : ℝ) ≤ k * (3 * d * k) := by gcongr; linarith only [hdk]
    _ ≤ m * (3 * (3 * r * m) * m) := by gcongr
    _ = r * (m : ℝ) ^ 3 * 9 := by ring
    _ ≤ r * (m : ℝ) ^ 3 * (m : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left hfour (by positivity)
    _ = r * (m : ℝ) ^ 7 := by ring

end DesignPIR.Lib.LinearLB
