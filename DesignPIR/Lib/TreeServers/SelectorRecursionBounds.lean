import DesignPIR.Lib.TreeServers.RootSelectorProductBounds
import DesignPIR.Lib.RamKit.Word

/-! Time and space for a chain of selector row providers at fixed maximum depth. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit

/-- Each nonroot provider pays its local work and calls its predecessor at most
the given number of times. A constant linear in the depth covers the chain. -/
theorem selector_recursion_time_le {J r : ℕ} {C : ℝ} (hJ : 1 ≤ J) (hC : 0 ≤ C)
    {time overhead calls : ℕ → ℕ}
    (hRoot : (time 0 : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ 3))
    (hRec : ∀ depth < r, time (depth + 1) ≤ overhead (depth + 1) + calls (depth + 1) * time depth)
    (hLocal : ∀ depth < r, (overhead (depth + 1) : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * (depth + 1) + 3)))
    (hCalls : ∀ depth < r, (calls (depth + 1) : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * (depth + 1) + 3))) :
    ∀ depth ≤ r, (time depth : ℝ) ≤
      (2 : ℝ) ^ (((C + 1) * ((r : ℝ) + 1)) * (J : ℝ) ^ (2 * depth + 3)) := by
  have hJReal : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hCoeff : 0 ≤ C + 1 := by linarith
  have hDepth (depth : ℕ) (hDepth : depth ≤ r) :
      (time depth : ℝ) ≤ (2 : ℝ) ^ (((C + 1) * ((depth : ℝ) + 1)) * (J : ℝ) ^ (2 * depth + 3)) := by
    induction depth with
    | zero =>
      refine hRoot.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      simp only [Nat.cast_zero, zero_add, mul_one]
      gcongr
      linarith
    | succ depth ih =>
      have hPrev : depth < r := by omega
      have hP : 1 ≤ (J : ℝ) ^ (2 * (depth + 1) + 3) := one_le_pow₀ hJReal
      let P := (J : ℝ) ^ (2 * (depth + 1) + 3)
      let D := (C + 1) * ((depth : ℝ) + 1)
      have hD : 0 ≤ D := mul_nonneg hCoeff (by positivity)
      have hPmono : (J : ℝ) ^ (2 * depth + 3) ≤ P := pow_le_pow_right₀ hJReal (by omega)
      have hParent : (time depth : ℝ) ≤ (2 : ℝ) ^ (D * P) :=
        (ih hPrev.le).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hPmono hD))
      have hParentFactor : (1 : ℝ) ≤ (2 : ℝ) ^ (D * P) :=
        Real.one_le_rpow one_le_two (mul_nonneg hD (le_trans zero_le_one hP))
      have hRecReal : (time (depth + 1) : ℝ) ≤ overhead (depth + 1) + calls (depth + 1) * time depth := by
        exact_mod_cast hRec depth hPrev
      calc
        _ ≤ (overhead (depth + 1) : ℝ) + (calls (depth + 1) : ℝ) * (time depth : ℝ) := hRecReal
        _ ≤ (2 : ℝ) ^ (C * P) + (2 : ℝ) ^ (C * P) * (2 : ℝ) ^ (D * P) :=
          add_le_add (hLocal depth hPrev)
            (mul_le_mul (hCalls depth hPrev) hParent (Nat.cast_nonneg _) (by positivity))
        _ ≤ 2 * (2 : ℝ) ^ (C * P) * (2 : ℝ) ^ (D * P) := by
          have h := mul_le_mul_of_nonneg_left hParentFactor (by positivity : 0 ≤ (2 : ℝ) ^ (C * P))
          linarith only [h]
        _ = (2 : ℝ) ^ (1 + C * P + D * P) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
          change 1 + C * P + D * P ≤ (C + 1) * (((depth + 1 : ℕ) : ℝ) + 1) * P
          push_cast
          unfold D
          nlinarith only [show 1 ≤ P from hP])
  intro depth hd
  refine (hDepth depth hd).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  gcongr

/-- The exact root row budget can initialize the recurrence at every later
field stage used by a provider. -/
theorem tree_selector_recursion_time_le (hcounts : Statements.lem_depir_counts)
    {n j jStar r : ℕ} {C : ℝ} (hj : 1 ≤ jStar) (hStage : r * jStar < firstTreeStage n)
    (hr : 0 < r) (hField : j ≤ firstTreeStage n)
    (hC : 22 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1) ≤ C)
    {time overhead calls : ℕ → ℕ}
    (hRoot : time 0 ≤ rootSelectorProductTime (lagrangeWidth (firstTreeStage n))
      (lagrangeQueryCap (firstTreeStage n)) (stageFieldDegree j))
    (hRec : ∀ depth < r, time (depth + 1) ≤ overhead (depth + 1) + calls (depth + 1) * time depth)
    (hLocal : ∀ depth < r, (overhead (depth + 1) : ℝ) ≤
      (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * (depth + 1) + 3)))
    (hCalls : ∀ depth < r, (calls (depth + 1) : ℝ) ≤
      (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * (depth + 1) + 3))) :
    ∀ depth ≤ r, (time depth : ℝ) ≤
      (2 : ℝ) ^ (((C + 1) * ((r : ℝ) + 1)) * (firstTreeStage n : ℝ) ^ (2 * depth + 3)) := by
  have hRootReal : (time 0 : ℝ) ≤
      rootSelectorProductTime (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n))
        (stageFieldDegree j) := by exact_mod_cast hRoot
  have hC₀ : 0 ≤ C := (show 0 ≤ 22 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1) by positivity).trans hC
  refine selector_recursion_time_le (by omega) hC₀
    (overhead := overhead) (calls := calls) ?_ hRec hLocal hCalls
  refine hRootReal.trans ((root_selector_product_time_le_at_depth (level := 0) hcounts hj hStage hr hField).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- Workspaces for simultaneous recursive calls are allocated consecutively. -/
def selectorRecursionWords (scratch : ℕ → ℕ) (depth : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (depth + 1), scratch i

/-- A sum of the stage allocations is charged by the same leaf envelope. -/
theorem selector_recursion_words_le {J r : ℕ} {C : ℝ} (hJ : 1 ≤ J) (hC : 0 ≤ C)
    {scratch : ℕ → ℕ}
    (hScratch : ∀ depth ≤ r, (scratch depth : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * depth + 3))) :
    ∀ depth ≤ r, (selectorRecursionWords scratch depth : ℝ) ≤
      (2 : ℝ) ^ (((C + 1) * ((r : ℝ) + 1)) * (J : ℝ) ^ (2 * depth + 3)) := by
  apply selector_recursion_time_le (r := r) (overhead := scratch) (calls := fun _ => 1) hJ hC
  · simpa [selectorRecursionWords] using hScratch 0 (Nat.zero_le r)
  · intro depth _
    unfold selectorRecursionWords
    rw [Finset.sum_range_succ, one_mul, Nat.add_comm (scratch (depth + 1))]
  · intro depth hDepth
    exact hScratch (depth + 1) (by omega)
  · intro depth _
    exact Real.one_le_rpow one_le_two (by positivity)

/-- The resulting envelope has arbitrary positive-power headroom uniformly at
every stage, including the root and the maximum stage. -/
theorem eventually_selector_recursion_factor_le (r : ℕ) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ depth ≤ r,
      (2 : ℝ) ^ (((C + 1) * ((r : ℝ) + 1)) * (firstTreeStage n : ℝ) ^ (2 * depth + 3)) ≤ (n : ℝ) ^ δ := by
  filter_upwards [eventually_level_factor_le (r + 1) ((C + 1) * ((r : ℝ) + 1)) hδ] with n hn depth hd
  exact hn ⟨depth, by omega⟩

/-- The total stack allocation has arbitrary positive-power headroom. -/
theorem eventually_selector_recursion_words_le (r : ℕ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (scratch : ℕ → ℕ),
      (∀ depth ≤ r, (scratch depth : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * depth + 3))) →
      ∀ depth ≤ r, (selectorRecursionWords scratch depth : ℝ) ≤ (n : ℝ) ^ δ := by
  filter_upwards [eventually_selector_recursion_factor_le r C hδ,
    DepirT.tendsto_firstTreeStage.eventually (eventually_ge_atTop (1 : ℕ))]
    with n hn hJ scratch hScratch depth hd
  exact (selector_recursion_words_le hJ hC hScratch depth hd).trans (hn depth hd)

/-- For sufficiently large inputs all stage allocations fit after a prefix
bounded by `(n + 1)^k` at word width `logWidth (k + 1) n`. -/
theorem eventually_selector_recursion_end_fits (r : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (scratch : ℕ → ℕ),
      (∀ depth ≤ r, (scratch depth : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * depth + 3))) →
      ∀ depth ≤ r, ∀ k W base : ℕ, 1 ≤ k → logWidth (k + 1) n ≤ W → base ≤ (n + 1) ^ k →
        Fits W (base + selectorRecursionWords scratch depth) := by
  filter_upwards [eventually_selector_recursion_words_le r hC (δ := 1) one_pos,
    eventually_ge_atTop (1 : ℕ)] with n hn hnPos scratch hScratch depth hd k W base hk hW hBase
  have hWordsReal := hn scratch hScratch depth hd
  rw [Real.rpow_one] at hWordsReal
  have hWords : selectorRecursionWords scratch depth ≤ n := by exact_mod_cast hWordsReal
  apply fits_of_lt_succ_pow hW
  have hPower : 2 ≤ (n + 1) ^ k := (show 2 ≤ n + 1 by omega).trans
    (by simpa using Nat.pow_le_pow_right (Nat.succ_pos n) hk)
  have hExtra := Nat.mul_le_mul_left n hPower
  rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((n + 1) ^ k) n]
  omega

end DesignPIR.Lib.TreeServers
