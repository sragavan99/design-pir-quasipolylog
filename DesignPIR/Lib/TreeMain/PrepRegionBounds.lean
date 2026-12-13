import DesignPIR.Lib.TreeServers.PrepLeaf
import DesignPIR.Lib.TreeServers.Budget

/-! The padded region absorbs polynomial preprocessing overhead at any fixed depth. -/

namespace DesignPIR.Lib.TreeMain

open Filter TreeServers

/-- Every fixed polynomial in the root block count eventually fits inside one
padded leaf region. The fixed depth changes the terminal count by a constant factor. -/
theorem eventually_prep_leaf_polynomial_le_region (jStar level C m : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (2 ^ firstTreeStage n) ^ m ≤
      prepLeafRegionLength (firstTreeStage n) jStar level := by
  let offset := level * jStar + jStar
  let coeff := C * (2 ^ offset) ^ m
  let c := max coeff 1
  have hc : (0 : ℝ) < c := by
    exact_mod_cast (show 0 < c from Nat.zero_lt_one.trans_le (le_max_right _ _))
  obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (DepirT.eventually_pow_le_mul_two_rpow m (div_pos (one_pos : (0 : ℝ) < 1) hc)))
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually_ge_atTop (offset + k)] with n hn
  let J := firstTreeStage n
  let d := truncationBlocks (J - level * jStar) jStar
  have hOffset : offset ≤ J := by omega
  have hdEq : d = 2 ^ (J - offset) := by
    unfold d truncationBlocks offset
    rw [Nat.sub_sub]
  have hd : k ≤ d := by
    rw [hdEq]
    exact (show k ≤ J - offset by omega).trans Nat.lt_two_pow_self.le
  have hPoly := hk d hd
  change (d : ℝ) ^ m ≤ (1 / (c : ℝ)) * (2 : ℝ) ^ (d : ℝ) at hPoly
  rw [Real.rpow_natCast, one_div, inv_mul_eq_div] at hPoly
  have hNat : d ^ m * c ≤ 2 ^ d := by exact_mod_cast (le_div_iff₀ hc).mp hPoly
  have hRoot : 2 ^ J = 2 ^ offset * d := by
    rw [hdEq, ← pow_add, Nat.add_sub_of_le hOffset]
  have hSummary : 0 < summaryLength jStar (2 ^ alphabetBits jStar level) := by
    unfold summaryLength stageFieldDegree
    positivity
  change C * (2 ^ J) ^ m ≤ prepLeafRegionLength J jStar level
  calc
    _ = coeff * d ^ m := by
      rw [hRoot, mul_pow]
      exact (Nat.mul_assoc C _ _).symm
    _ ≤ c * d ^ m := Nat.mul_le_mul_right _ (le_max_left _ _)
    _ ≤ 2 ^ d := by simpa only [Nat.mul_comm (d ^ m)] using hNat
    _ ≤ _ := by
      unfold prepLeafRegionLength
      rw [Nat.mul_comm (summaryLength jStar (2 ^ alphabetBits jStar level))]
      exact Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right d hSummary)

end DesignPIR.Lib.TreeMain
