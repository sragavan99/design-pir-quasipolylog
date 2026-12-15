import DesignPIR.Lib.TwoServers.DirectEmitter
import DesignPIR.Lib.RAddr.WideMasks

/-! The legacy direct routine's packed position mask needs more than address admission supplies. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM Filter

/-- For any linear address coefficient and any cutoff, there is a padded-size input
and an admitted word length no greater than the width of its record. Consequently,
the direct emitter's strict single-word position-mask hypothesis needs a new execution
proof or a different representation at some admitted widths. -/
theorem direct_address_admission_allows_short_record_word (K jStar : ℕ) :
    ∃ n W, 2 ≤ n ∧ jStar < firstTreeStage n ∧ n + K * n ≤ 2 ^ W ∧
      W ≤ lagrangeWidth (firstTreeStage n) := by
  let c := Nat.clog 2 (K + 1)
  let J := max (jStar + 1) (c + 1)
  let k := 2 ^ J
  let n := 2 ^ (k - 1) + 1
  let W := k + c
  have hJj : jStar < J := by dsimp only [J]; omega
  have hJc : c < J := by dsimp only [J]; omega
  have hk : 1 ≤ k := Nat.one_le_two_pow
  have hn : 2 ≤ n := by have := Nat.one_le_two_pow (n := k - 1); dsimp only [n]; omega
  have hnUpper : n ≤ 2 ^ k := by
    have he : k - 1 + 1 = k := by omega
    conv_rhs => rw [← he, pow_succ]
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    dsimp only [n]
    omega
  have hnLower : 2 ^ (k - 1) < n := Nat.lt_succ_self _
  have hnClog : Nat.clog 2 n = k := by
    apply le_antisymm (Nat.clog_le_of_le_pow hnUpper)
    have h := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hnLower
    omega
  have hStage : firstTreeStage n = J := by
    rw [TwoClient.first_tree_stage_eq_log_clog hn, hnClog]
    exact Nat.log_pow (by decide : 1 < (2 : ℕ)) J
  have hc : K + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide) _
  have hWadmit : n + K * n ≤ 2 ^ W := by
    rw [show n + K * n = n * (K + 1) by ring, show W = k + c by rfl, pow_add]
    exact Nat.mul_le_mul hnUpper hc
  have hWlen : W ≤ lagrangeWidth J := by
    have hTwo : 1 ≤ k := hk
    have hck : c < k := hJc.trans Nat.lt_two_pow_self
    rw [lagrangeWidth, pow_succ]
    change k + c ≤ k * 2 - 1
    omega
  exact ⟨n, W, hn, hStage ▸ hJj, hWadmit, hStage ▸ hWlen⟩

private theorem stage_power_le_clog {n : ℕ} (hn : 2 ≤ n) :
    2 ^ firstTreeStage n ≤ Nat.clog 2 n := by
  rw [TwoClient.first_tree_stage_eq_log_clog hn]
  exact Nat.pow_log_le_self _ (Nat.clog_pos (by decide) (by omega : 1 < n)).ne'

private theorem clog_lt_of_double_le_pow {n W : ℕ} (hn : 2 ≤ n)
    (hW : n + n ≤ 2 ^ W) : Nat.clog 2 n < W := by
  cases W with
  | zero => simp at hW; omega
  | succ k =>
    rw [pow_succ] at hW
    exact Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (by omega))

private theorem field_degree_lt_stage_power {j : ℕ} (hj : 5 ≤ j) :
    stageFieldDegree j < 2 ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, pow_succ]
    unfold stageFieldDegree at ih ⊢
    omega

/-- Linear address admission leaves one-word children, a two-word root, and room
for the field elements and cutoff-specific constants above a fixed size. -/
theorem eventually_direct_word_widths (fixed : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W L, n ≤ L → n + L ≤ 2 ^ W →
      (∀ j < firstTreeStage n, lagrangeWidth j < W) ∧
      lagrangeWidth (firstTreeStage n) < 2 * W ∧
      stageFieldDegree (firstTreeStage n) < W ∧ fixed < W := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop (max 5 fixed)] with n hn hJ
  intro W L hL hW
  have hp := stage_power_le_clog hn
  have hc := clog_lt_of_double_le_pow hn ((Nat.add_le_add_left hL _).trans hW)
  have hPower := hp.trans_lt hc
  have hfield := field_degree_lt_stage_power ((le_max_left _ _).trans hJ)
  have hFixed := ((le_max_right _ _).trans hJ).trans Nat.lt_two_pow_self.le
  have hFit : Fits W n := (show n < n + L by omega).trans_le hW
  refine ⟨?_, RAddr.lagrangeWidth_first_stage_lt_twice hn hFit, hfield.trans hPower,
    hFixed.trans_lt hPower⟩
  intro j hj
  exact ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hj)).trans_lt hPower

end DesignPIR.Lib.RTwoTime
