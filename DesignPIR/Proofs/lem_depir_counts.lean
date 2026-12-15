import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree

namespace DesignPIR.Lib.TreePartsAlt

private theorem logb_natCast_le_of_le_two_pow {n e : ℕ} (h : n ≤ 2 ^ e) :
    Real.logb 2 (n : ℝ) ≤ (e : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ e) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast h)
      _ = e := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem one_add_lagrangeWidth (J : ℕ) : 1 + lagrangeWidth J = 2 ^ (J + 1) := by
  unfold lagrangeWidth
  have : 0 < (2 : ℕ) ^ (J + 1) := by positivity
  omega

private theorem lagrangeQueryCap_le_sq {J : ℕ} (hJ : 1 ≤ J) :
    lagrangeQueryCap J ≤ J ^ 2 := by
  have hmul : J * (J - 1) + J = J ^ 2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hJ, pow_two]
  unfold lagrangeQueryCap
  rw [Nat.choose_two_right]
  exact (Nat.add_le_add hJ (Nat.div_le_self _ _)).trans (by omega)

/-- The common factor in the target and output exponents at a level. -/
private def levelFactor (J jStar ℓ : ℕ) : ℕ :=
  2 ^ ((jStar + 1) * ℓ) * J ^ (2 * ℓ)

private theorem levelFactor_succ (J jStar ℓ : ℕ) :
    levelFactor J jStar (ℓ + 1) = (2 ^ (jStar + 1) * J ^ 2) * levelFactor J jStar ℓ := by
  simp only [levelFactor, Nat.mul_add, Nat.mul_one, pow_add]
  ac_rfl

private theorem target_output_pow_bounds (J jStar : ℕ) (hJ : 1 ≤ J) (ℓ : ℕ) :
    1 + (depirLevelBounds J jStar ℓ).targetLength ≤
        2 ^ (2 * J * levelFactor J jStar ℓ) ∧
      (depirLevelBounds J jStar ℓ).outputCount ≤ 2 ^ (ℓ * levelFactor J jStar ℓ) := by
  induction ℓ with
  | zero =>
    simp only [depirLevelBounds, levelFactor, mul_zero, pow_zero, mul_one, le_refl, and_true]
    rw [one_add_lagrangeWidth]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ ℓ ih =>
    let W := levelFactor J jStar ℓ
    let X := 2 * J * W
    let A := 2 ^ (jStar + 1) * J ^ 2
    let z := 1 + (depirLevelBounds J jStar ℓ).targetLength
    let k := 2 ^ jStar * lagrangeQueryCap J
    have hW : 1 ≤ W := by
      have : 0 < J := hJ
      change 0 < 2 ^ ((jStar + 1) * ℓ) * J ^ (2 * ℓ)
      positivity
    have hA : 1 ≤ A := by
      have : 0 < J := hJ
      change 0 < 2 ^ (jStar + 1) * J ^ 2
      positivity
    have hz : z ≤ 2 ^ X := ih.1
    have hk : 1 + X * k ≤ 2 * J * (A * W) := by
      have hp : 1 ≤ 2 ^ jStar * J ^ 2 * X := by
        have : 0 < J := hJ
        have : 0 < W := hW
        change 0 < 2 ^ jStar * J ^ 2 * (2 * J * W)
        positivity
      calc
        1 + X * k ≤ 1 + 2 ^ jStar * J ^ 2 * X := by
          apply Nat.add_le_add_left
          rw [Nat.mul_comm X]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lagrangeQueryCap_le_sq hJ))
        _ ≤ 2 * (2 ^ jStar * J ^ 2 * X) := by omega
        _ = 2 * J * (A * W) := by dsimp only [A, X]; rw [pow_succ (2 : ℕ) jStar]; ring
    constructor
    · change 1 + z ^ k ≤ 2 ^ (2 * J * levelFactor J jStar (ℓ + 1))
      rw [levelFactor_succ]
      calc
        1 + z ^ k ≤ 2 * z ^ k := by
          have hzpow : 1 ≤ z ^ k := Nat.pow_pos (by dsimp only [z]; omega)
          omega
        _ ≤ 2 * (2 ^ X) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)
        _ = 2 ^ (1 + X * k) := by rw [← pow_mul (2 : ℕ) X k, pow_add, pow_one]
        _ ≤ 2 ^ (2 * J * (A * W)) := Nat.pow_le_pow_right (by decide) hk
    · change (depirLevelBounds J jStar ℓ).outputCount * z ^ (2 ^ jStar * J) ≤
        2 ^ ((ℓ + 1) * levelFactor J jStar (ℓ + 1))
      rw [levelFactor_succ]
      have hWA : W ≤ A * W := by simpa only [one_mul] using Nat.mul_le_mul_right W hA
      have hstep : X * (2 ^ jStar * J) = A * W := by
        dsimp only [X, A]
        rw [pow_succ (2 : ℕ) jStar]
        ring
      calc
        _ ≤ 2 ^ (ℓ * W) * (2 ^ X) ^ (2 ^ jStar * J) :=
          Nat.mul_le_mul ih.2 (Nat.pow_le_pow_left hz _)
        _ = 2 ^ (ℓ * W + A * W) := by rw [← pow_mul (2 : ℕ) X (2 ^ jStar * J), hstep, ← pow_add]
        _ ≤ _ := by
          apply Nat.pow_le_pow_right (by decide)
          rw [Nat.add_mul, one_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hWA) _

private theorem alphabetLog_eq_pow (J jStar ℓ : ℕ) :
    (depirLevelBounds J jStar ℓ).alphabetLog = lagrangeWidth jStar ^ ℓ := by
  induction ℓ with
  | zero => simp [depirLevelBounds]
  | succ ℓ ih => simp only [depirLevelBounds, ih, pow_succ]

private def componentExponent (J jStar r : ℕ) : ℕ :=
  2 ^ (J - jStar) * (truncationConstant jStar + 2 ^ r * (2 * jStar + 3))

private theorem tabulationPairBound_le_pow {J jStar r h : ℕ} (hJ : r * jStar < J)
    (hh : h < r) :
    tabulationPairBound (J - h * jStar) jStar (2 ^ (depirLevelBounds J jStar h).alphabetLog) ≤
      2 ^ componentExponent J jStar r := by
  let d := 2 ^ (J - h * jStar - jStar)
  let a := lagrangeWidth jStar ^ h
  let b := 2 ^ (J - jStar)
  let c := truncationConstant jStar
  let q := 2 * jStar + 3
  have hprod : h * jStar + jStar ≤ J := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hh)).trans hJ.le
  have hsub : h * (jStar + 1) + (J - h * jStar - jStar) = J - jStar + h := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hd : d ≤ b := Nat.pow_le_pow_right (by decide) (by omega)
  have ha : a * d ≤ 2 ^ r * b := by
    calc
      _ ≤ (2 ^ (jStar + 1)) ^ h * d := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_left
        exact Nat.sub_le _ _
      _ = 2 ^ h * b := by
        dsimp only [d, b]
        rw [← pow_mul, ← pow_add, Nat.mul_comm (jStar + 1) h, hsub, pow_add, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh.le)
  rw [alphabetLog_eq_pow, tabulationPairBound, truncationBlocks]
  change 2 ^ (c * d) * (2 ^ a) ^ (q * d) ≤ 2 ^ (b * (c + 2 ^ r * q))
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    c * d + a * (q * d) = c * d + q * (a * d) := by ring
    _ ≤ c * b + q * (2 ^ r * b) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ ha)
    _ = _ := by ring

private theorem componentCount_le_pow {J jStar r : ℕ} (hJ : r * jStar < J)
    (ℓ : ℕ) (hℓ : ℓ ≤ r) :
    (depirLevelBounds J jStar ℓ).componentCount ≤ 2 ^ (ℓ * componentExponent J jStar r) := by
  induction ℓ with
  | zero => simp [depirLevelBounds]
  | succ ℓ ih =>
    have hlt : ℓ < r := hℓ
    simp only [depirLevelBounds]
    calc
      _ ≤ 2 ^ (ℓ * componentExponent J jStar r) * 2 ^ componentExponent J jStar r :=
        Nat.mul_le_mul (ih hlt.le) (tabulationPairBound_le_pow hJ hlt)
      _ = _ := by rw [← pow_add, Nat.add_mul, one_mul]

end DesignPIR.Lib.TreePartsAlt

namespace DesignPIR

open Lib.TreePartsAlt

theorem lem_depir_counts : Statements.lem_depir_counts := by
  intro J jStar r _ hJ
  have hJpos : 1 ≤ J := by omega
  constructor
  · intro ℓ _
    obtain ⟨hN, hR⟩ := target_output_pow_bounds J jStar hJpos ℓ
    dsimp only
    constructor
    · have h := logb_natCast_le_of_le_two_pow hN
      push_cast [levelFactor] at h
      rw [pow_succ (2 : ℝ), pow_succ (J : ℝ)]
      exact h.trans_eq (by ring)
    · have h := logb_natCast_le_of_le_two_pow hR
      push_cast [levelFactor] at h
      simpa only [mul_assoc] using h
  · intro ℓ hℓ
    have hle := componentCount_le_pow hJ (ℓ + 1) (Nat.succ_le_of_lt hℓ)
    have h := logb_natCast_le_of_le_two_pow
      (hle.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right (componentExponent J jStar r) (Nat.succ_le_of_lt hℓ))))
    push_cast [componentExponent] at h
    simpa only [mul_assoc] using h

end DesignPIR
