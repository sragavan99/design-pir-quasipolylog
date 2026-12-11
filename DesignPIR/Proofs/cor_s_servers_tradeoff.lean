import DesignPIR.Proofs.thm_s_servers

/-! Proof of `cor:s-servers-tradeoff` in the paper's answer-recursion section. -/

namespace DesignPIR

open Lib.SServers

private theorem twice_le_two_pow {r : ℕ} (hr : 1 ≤ r) : 2 * r ≤ 2 ^ r := by
  have h : r ≤ 2 ^ (r - 1) := by
    have hp := Nat.lt_two_pow_self (n := r - 1)
    omega
  conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  omega

theorem cor_s_servers_tradeoff : Statements.cor_s_servers_tradeoff := by
  refine ⟨280, 16, by norm_num, ?_⟩
  intro n hn R₀ hR8 hR₀x
  let x := binaryRecursionStart n
  let d := (R₀ : ℝ) - 4
  let c := max 4 ⌈(x : ℝ) / d⌉₊
  have hc : 4 ≤ c := le_max_left _ _
  have hR8R : (8 : ℝ) ≤ R₀ := by exact_mod_cast hR8
  have hRpos : (0 : ℝ) < R₀ := by linarith
  have hR₀xR : (R₀ : ℝ) ≤ x := by exact_mod_cast hR₀x
  have hd : 0 < d := by dsimp [d]; linarith
  have hRat : 1 ≤ (x : ℝ) / R₀ := (le_div_iff₀ hRpos).mpr (by simpa using hR₀xR)
  have hclow : (x : ℝ) / d ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (4 : ℕ) ⌈(x : ℝ) / d⌉₊)
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hcup : (c : ℝ) ≤ 4 * ((x : ℝ) / R₀) := by
    have hhalf : (R₀ : ℝ) / 2 ≤ d := by dsimp [d]; linarith
    have hdiv : (x : ℝ) / d ≤ 2 * ((x : ℝ) / R₀) := by
      rw [show 2 * ((x : ℝ) / R₀) = (x : ℝ) / ((R₀ : ℝ) / 2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (x : ℝ) / d by positivity)).le
    have hceil' : (⌈(x : ℝ) / d⌉₊ : ℝ) ≤ 4 * ((x : ℝ) / R₀) := by
      linarith only [hceil, hdiv, hRat]
    dsimp [c]
    rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith only [hRat]) hceil'
  obtain ⟨_, _, _, hservers⟩ := thm_s_servers
  obtain ⟨_, _, hschemes⟩ := hservers c hc
  obtain ⟨_, hxu, R, hR, hRbound, P, hcorrect, hprivate, hlin, hxor, hq, _⟩ := hschemes n hn
  have hRleR : (R : ℝ) ≤ R₀ := by
    have hmul := (div_le_iff₀ hd).mp hclow
    have hdiv : (x : ℝ) / c ≤ d := (div_le_iff₀ hcpos).mpr (by simpa only [mul_comm] using hmul)
    dsimp [d] at hdiv
    linarith only [hRbound, hdiv]
  have hRle : R ≤ R₀ := by exact_mod_cast hRleR
  have hcomm : P.comm ≤ 2 ^ (2 * R₀ + 17 * c * x) := by
    let p := (2 : ℕ) ^ (17 * c * x)
    have hp : 0 < p := by dsimp [p]; positivity
    have hle : (2 : ℕ) ^ ((17 * c - 36) * x) ≤ p :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right x (Nat.sub_le _ _))
    have h1 : 1 ≤ R₀ * p := Nat.succ_le_of_lt (Nat.mul_pos (by omega) hp)
    calc
      P.comm ≤ 2 ^ R * (R * 2 ^ ((17 * c - 36) * x) + 1) := comm_le_of_xor hq hxor
      _ ≤ 2 ^ R₀ * (R₀ * p + 1) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hRle)
          (Nat.add_le_add_right (Nat.mul_le_mul hRle hle) 1)
      _ ≤ 2 ^ R₀ * ((2 * R₀) * p) := by
        apply Nat.mul_le_mul_left
        rw [two_mul, add_mul]
        omega
      _ ≤ 2 ^ R₀ * (2 ^ R₀ * p) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p (twice_le_two_pow (by omega)))
      _ = 2 ^ (2 * R₀ + 17 * c * x) := by rw [two_mul, pow_add, pow_add, mul_assoc]
  have hcommpos : 0 < P.comm := comm_pos_of_xor (by positivity) hxor
  have hcommR : (P.comm : ℝ) ≤ (2 : ℝ) ^ (2 * R₀ + 17 * c * x) := by exact_mod_cast hcomm
  have hlog : Real.logb 2 P.comm ≤ 2 * (R₀ : ℝ) + 17 * (c : ℝ) * (x : ℝ) := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hcommpos)).mpr
      (by rw [Real.rpow_natCast]; exact hcommR :
        (P.comm : ℝ) ≤ (2 : ℝ) ^ ((2 * R₀ + 17 * c * x : ℕ) : ℝ))
    exact_mod_cast h
  have hRsq : (R₀ : ℝ) ≤ (x : ℝ) ^ 2 / R₀ := by
    apply (le_div_iff₀ hRpos).mpr
    rw [← pow_two]
    exact pow_le_pow_left₀ (by positivity) hR₀xR _
  have hcx : 17 * (c : ℝ) * (x : ℝ) ≤ 68 * (x : ℝ) ^ 2 / R₀ := by
    calc
      _ ≤ 17 * (4 * ((x : ℝ) / R₀)) * (x : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcup (by norm_num)) (by positivity)
      _ = _ := by ring
  have hC : Real.logb 2 P.comm ≤ 70 * (x : ℝ) ^ 2 / R₀ := by
    have heq₁ : 68 * (x : ℝ) ^ 2 / R₀ = 68 * ((x : ℝ) ^ 2 / R₀) := by ring
    have heq₂ : 70 * (x : ℝ) ^ 2 / R₀ = 70 * ((x : ℝ) ^ 2 / R₀) := by ring
    rw [heq₁] at hcx
    rw [heq₂]
    linarith only [hlog, hRsq, hcx]
  refine ⟨2 ^ R, Nat.pow_le_pow_right (by decide) hRle, P, hcorrect, hprivate, hlin,
    linear_reconstruction_of_xor hxor, hxor, hC, ?_⟩
  intro h16
  have hL := two_le_loglog h16
  have hxl : (x : ℝ) ≤ 2 * loglog n := by linarith only [hxu, hL]
  have hs : (x : ℝ) ^ 2 ≤ 4 * loglog n ^ 2 := by
    calc
      _ ≤ (2 * loglog n) ^ 2 := pow_le_pow_left₀ (by positivity) hxl _
      _ = _ := by ring
  calc
    Real.logb 2 P.comm ≤ 70 * (x : ℝ) ^ 2 / R₀ := hC
    _ ≤ 70 * (4 * loglog n ^ 2) / R₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hRpos.le
    _ = 280 * loglog n ^ 2 / R₀ := by ring

end DesignPIR
