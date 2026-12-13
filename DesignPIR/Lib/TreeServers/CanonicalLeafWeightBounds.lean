import DesignPIR.Lib.TreeServers.CanonicalLeafPreparationBounds

/-! Word and slice bounds for the outer decoding-weight sweep. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Filter RamKit TreeBuild TreeClient

/-- Each retained colex row uses one share of slice 6. The radices and their
decoded digits share slice 4. -/
structure CanonicalLeafWeightBounds (mode : ServerSetupMode) (n t jStar W : ℕ)
    (b : Fin (t + 1)) : Prop where
  dimensions : ∀ i < serverLeafLevel t b + 1, MessageDimensionsFit W (firstTreeStage n) jStar i
  root : Fits W (2 ^ (firstTreeStage n + 1))
  digits_room : 8 * (serverLeafLevel t b + 1) ≤
    n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  row_room : ∀ i < serverLeafLevel t b + 1,
    maskLength (targetLength (firstTreeStage n) jStar i)
      (selectorDegree jStar i * lagrangeQueryCap (firstTreeStage n - i * jStar)) ≤
    (n / answerScratchSliceCount (Nat.clog 2 (t + 1))) / (serverLeafLevel t b + 1)

theorem CanonicalLeafWeightBounds.caps {mode n t jStar W b}
    (h : CanonicalLeafWeightBounds mode n t jStar W b) {i : ℕ}
    (hi : i < serverLeafLevel t b + 1) :
    Fits W ((selectorDegree jStar i + 2) * (firstTreeStage n + 1) ^ 2) :=
  (h.dimensions i hi).caps

theorem CanonicalLeafWeightBounds.query {mode n t jStar W b}
    (h : CanonicalLeafWeightBounds mode n t jStar W b) {i : ℕ}
    (hi : i < serverLeafLevel t b + 1) :
    Fits W (targetLength (firstTreeStage n) jStar (i + 1) *
      (targetLength (firstTreeStage n) jStar i + 1)) :=
  (h.dimensions i hi).query

/-- Existing selector arithmetic already bounds the mixed-radix dimensions. -/
theorem canonical_leaf_weight_bounds_of_room {mode n t jStar W b}
    (h : CanonicalLeafPreparationBounds mode n t jStar W b)
    (hDigits : 8 * (serverLeafLevel t b + 1) ≤ n / answerScratchSliceCount (Nat.clog 2 (t + 1)))
    (hRows : ∀ i < serverLeafLevel t b + 1,
      targetLength (firstTreeStage n) jStar (i + 1) ≤
        (n / answerScratchSliceCount (Nat.clog 2 (t + 1))) / (serverLeafLevel t b + 1)) :
    CanonicalLeafWeightBounds mode n t jStar W b := by
  let J := firstTreeStage n
  have hRoot : 2 ^ (J + 1) ≤ 4 * lagrangeWidth J := by
    have hTwo : 2 ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 1 J)
    unfold lagrangeWidth
    omega
  have hRootFit : Fits W (2 ^ (J + 1)) := h.selector.scratch.of_le
    (hRoot.trans (h.selector.room.completion.trans ((Nat.div_le_self n _).trans (Nat.le_add_left ..))))
  refine ⟨?_, hRootFit, hDigits, hRows⟩
  intro i hi
  have hFit := h.selector.dimensions i (Nat.lt_succ_iff.mp hi)
  exact ⟨hFit.caps, hFit.query, hFit.answer, hFit.output⟩

/-- One subdivision by the maximum leaf count works uniformly for all rows
retained by any leaf. The level-dependent row bound gives the extra room. -/
theorem eventually_canonical_leaf_weight_bounds (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (_hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
        (mode : ServerSetupMode) (W : ℕ) (b : Fin (t + 1)),
        CanonicalLeafPreparationBounds mode n t jStar W b →
        CanonicalLeafWeightBounds mode n t jStar W b := by
  let r := Nat.clog 2 (t + 1)
  let M := answerScratchSliceCount r
  let C := 21 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1)
  have hr : 0 < r := Nat.clog_pos (by decide) (by omega)
  have hM : 0 < M := by unfold M answerScratchSliceCount; omega
  filter_upwards [eventually_answer_scratch_slice_room (Nat.mul_pos hM hr),
    eventually_level_factor_le r C (δ := 1 / 2) (by norm_num),
    eventually_ge_atTop (8 * r * M)] with n hRoom hSize hDigit hJ mode W b h
  let span := n / M
  have hLevel : serverLeafLevel t b < r := server_leaf_level_lt_clog ht b
  have hCount : serverLeafLevel t b + 1 ≤ r := Nat.succ_le_of_lt hLevel
  apply canonical_leaf_weight_bounds_of_room h
  · change 8 * (serverLeafLevel t b + 1) ≤ n / M
    exact (Nat.mul_le_mul_left 8 hCount).trans ((Nat.le_div_iff_mul_le hM).2 hDigit)
  · intro i hi
    have hir : i < r := hi.trans_le hCount
    have hBudget := selector_product_budget_le_at_depth hcounts hStar hJ hir
    let S : ℝ := targetLength (firstTreeStage n) jStar (i + 1)
    let B : ℝ := 4 * (S + 1) + 1
    have hS₀ : 0 ≤ S := by positivity
    have hB₁ : 1 ≤ B := by unfold B; linarith
    have hSB : S ≤ B := by unfold B; linarith
    have hB₄ : B ≤ B ^ (4 : ℕ) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hB₁ (show 1 ≤ (4 : ℕ) by decide))
    have hCast : (targetLength (firstTreeStage n) jStar (i + 1) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine ((hSB.trans hB₄).trans ?_).trans (hBudget.trans (hSize ⟨i, hir⟩))
      have hPos : 0 ≤ B ^ (4 : ℕ) := by positivity
      linarith
    have hEach : targetLength (firstTreeStage n) jStar (i + 1) ≤ span / r := by
      rw [show span = n / M from rfl, Nat.div_div_eq_div_mul]
      exact hRoom.2 _ hCast
    exact hEach.trans (Nat.div_le_div_left hCount (Nat.succ_pos _))

end DesignPIR.Lib.TreeServers
