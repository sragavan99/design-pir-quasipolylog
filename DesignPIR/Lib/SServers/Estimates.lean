import DesignPIR.Statements.MultiServer

/-! # Starting width and communication bounds for binary recursion -/

namespace DesignPIR.Lib.SServers

open Finset

theorem one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [← Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

theorem two_le_loglog {n : ℕ} (hn : 16 ≤ n) : 2 ≤ loglog n := by
  have hln : (4 : ℝ) ≤ Real.logb 2 n := by
    have h : (2 : ℝ) ^ (4 : ℝ) ≤ n := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_cast
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr h
  apply (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num
  exact hln

/-- The least starting exponent gives room for all records and approximates `loglog n`. -/
theorem binary_recursion_start_bounds {n : ℕ} (hn : 2 ≤ n) :
    let x := binaryRecursionStart n
    1 ≤ x ∧ n ≤ 2 ^ (2 ^ x - 1) ∧ loglog n < (x : ℝ) ∧
      (x : ℝ) ≤ loglog n + 2 ∧ (2 : ℝ) ^ x ≤ 4 * Real.logb 2 n := by
  let L := Real.logb 2 n
  let u := Nat.clog 2 n
  let x := binaryRecursionStart n
  have hL : 1 ≤ L := one_le_logb_two hn
  have hu : 1 ≤ u := Nat.clog_pos (by decide) (by omega)
  have hx : 1 ≤ x := Nat.clog_pos (by decide) (by omega : 1 < u + 1)
  have hceil : ⌈L⌉₊ = u := Real.natCeil_logb_natCast 2 n
  have huu : L ≤ (u : ℝ) := hceil ▸ Nat.le_ceil L
  have hult : (u : ℝ) < L + 1 := hceil ▸ Nat.ceil_lt_add_one (by linarith)
  have hup : u + 1 ≤ 2 ^ x := Nat.le_pow_clog (by decide) (u + 1)
  have hwidth : u ≤ 2 ^ x - 1 := by omega
  have hnwidth : n ≤ 2 ^ (2 ^ x - 1) := by
    exact (Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) hwidth)
  have hpred : 2 ^ (x - 1) < u + 1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hpowN : 2 ^ x ≤ 2 * u := by
    conv_lhs => rw [← Nat.sub_add_cancel hx, pow_succ]
    omega
  have hpowR : (2 : ℝ) ^ x ≤ 2 * (u : ℝ) := by exact_mod_cast hpowN
  have h4 : (2 : ℝ) ^ x ≤ 4 * L := by linarith only [hpowR, hult, hL]
  have hltR : L < (2 : ℝ) ^ x := by
    have ht : (u : ℝ) + 1 ≤ (2 : ℝ) ^ x := by exact_mod_cast hup
    linarith only [huu, ht]
  refine ⟨hx, hnwidth, ?_, ?_, h4⟩
  · change Real.logb 2 L < (x : ℝ)
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith), Real.rpow_natCast]
    exact hltR
  · change (x : ℝ) ≤ Real.logb 2 L + 2
    have h4log : Real.logb 2 (4 * L) = Real.logb 2 L + 2 := by
      rw [Real.logb_mul (by norm_num) (by linarith : L ≠ 0)]
      have hlog : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num), mul_one]
        norm_num
      linarith only [hlog]
    rw [← h4log, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
    exact h4

theorem comm_le_of_xor {n s M : ℕ} {P : PIRScheme n s} (hQ : ∀ b, P.qlen b ≤ M)
    (hX : P.XorReconstruction) : P.comm ≤ s * (M + 1) := by
  unfold Scheme.comm
  calc
    _ ≤ ∑ _ : Fin s, (M + 1) := Finset.sum_le_sum fun b _ => by
      rw [hX.1 b]
      exact Nat.add_le_add_right (hQ b) 1
    _ = s * (M + 1) := by simp

theorem comm_pos_of_xor {n s : ℕ} {P : PIRScheme n s} (hs : 0 < s) (h : P.XorReconstruction) :
    0 < P.comm := by
  let b : Fin s := ⟨0, hs⟩
  have hb := Finset.single_le_sum (f := fun b : Fin s => P.qlen b + P.alen b)
    (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hc := h.1 b
  unfold Scheme.comm
  omega

theorem linear_reconstruction_of_xor {n s : ℕ} {P : PIRScheme n s}
    (h : P.XorReconstruction) : P.LinearReconstruction := by
  intro st
  exact ⟨fun _ _ => 1, fun a => by simpa only [one_mul] using h.2 st a⟩

/-- Bounds for the denominator and the integer server budget in the two branches of
the all-server corollary. -/
theorem server_budget_bounds {n s : ℕ} (hn : 16 ≤ n) (hs : 2 ≤ s) :
    let r := min (Nat.log 2 s) (binaryRecursionStart n)
    let D := Real.logb 2 (min (s : ℝ) (Real.logb 2 n))
    2 ^ r ≤ s ∧ 1 ≤ D ∧ D ≤ 2 * (r : ℝ) ∧ (r < 8 → D ≤ 8) := by
  let x := binaryRecursionStart n
  let r := min (Nat.log 2 s) x
  let L := Real.logb 2 n
  let D := Real.logb 2 (min (s : ℝ) L)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hx, _, hxL, _, _⟩ := binary_recursion_start_bounds hn2
  have hb : (1 : ℝ) < 2 := by norm_num
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hL : 2 ≤ L := by
    calc
      2 = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
        simp [Real.logb_pow]
      _ ≤ L := Real.logb_le_logb_of_le hb (by positivity) (by exact_mod_cast (by omega : 4 ≤ n))
  have hmin : 2 ≤ min (s : ℝ) L := le_min hsR hL
  have hpos : 0 < min (s : ℝ) L := (by norm_num : (0 : ℝ) < 2).trans_le hmin
  have hD : 1 ≤ D := by
    rw [← Real.logb_self_eq_one hb]
    exact Real.logb_le_logb_of_le hb (by norm_num) hmin
  have hpow : 2 ^ r ≤ s :=
    (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
      (Nat.pow_log_le_self _ (by omega))
  have hD₁ : D < (Nat.log 2 s : ℝ) + 1 := by
    have hu : (s : ℝ) < (2 : ℝ) ^ (Nat.log 2 s + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
    have hlog : Real.logb 2 (s : ℝ) < (Nat.log 2 s : ℝ) + 1 := by
      apply (Real.logb_lt_iff_lt_rpow hb (by positivity)).mpr
      rw [← Nat.cast_add_one, Real.rpow_natCast]
      exact hu
    exact (Real.logb_le_logb_of_le hb hpos (min_le_left _ _)).trans_lt hlog
  have hD₂ : D < (x : ℝ) :=
    (Real.logb_le_logb_of_le hb hpos (min_le_right _ _)).trans_lt hxL
  have hr : 1 ≤ r := by
    apply le_min _ hx
    exact (Nat.le_log_iff_pow_le (by decide : (1 : ℕ) < 2) (by omega : s ≠ 0)).mpr (by simpa using hs)
  have hD' : D < (r : ℝ) + 1 := by
    dsimp [r]
    rw [Nat.cast_min]
    rcases le_total (Nat.log 2 s : ℝ) x with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      linarith only [hD₂]
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨hpow, hD, by linarith only [hD', hrR], ?_⟩
  intro hsmall
  have hsmallR : (r : ℝ) + 1 ≤ 8 := by
    exact_mod_cast (by omega : r + 1 ≤ 8)
  exact hD'.le.trans hsmallR

end DesignPIR.Lib.SServers
