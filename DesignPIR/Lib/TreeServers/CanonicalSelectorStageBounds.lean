import DesignPIR.Lib.TreeServers.CanonicalSelectorTermBounds
import DesignPIR.Lib.TreeServers.CanonicalSelectorChildSetup
import DesignPIR.Lib.TreeServers.RecursiveSelectorCostBounds
import DesignPIR.Lib.TreeServers.LeafPreparationPrefixBounds

/-! Common numerical allowances for all canonical TREE selector providers. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit Summaries SummariesAlt TreeBuild TreeClient TwoServers

private theorem stage_query_cap_le_pow (j : ℕ) : lagrangeQueryCap j ≤ 2 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · decide
  · have h := Nat.choose_lt_two_pow j 2 hj
    unfold lagrangeQueryCap
    omega

private theorem stage_width_le {i j : ℕ} (h : i ≤ j) : lagrangeWidth i ≤ lagrangeWidth j := by
  unfold lagrangeWidth
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ h)) _

private theorem stage_pow_le_width (j : ℕ) : 2 ^ j ≤ lagrangeWidth j := by
  unfold lagrangeWidth
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := j)
  omega

private theorem stage_mask_length_le (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    maskLength N a ≤ maskLength N b := by
  unfold maskLength
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ (min_le_min_left N h))) (fun _ _ _ => Nat.zero_le _)

/-- A common communication envelope admits both products of one nonroot provider. -/
theorem canonical_selector_rooms_of_target_length {J jStar level S stride : ℕ}
    (hStage : level * jStar ≤ J) (hLevel : 0 < level)
    (hNext : targetLength J jStar (level + 1) ≤ S)
    (hFit : 11 + 256 * (4 * (S + 1) + 1) ^ 4 ≤ stride) :
    let j := J - level * jStar
    let N := targetLength J jStar level
    let e := 2 ^ jStar
    let limit := lagrangeQueryCap j
    CanonicalSelectorTermRoom N jStar stride ∧
      CanonicalNonrootSliceRoom stride (lagrangeWidth j) N e (e * limit) limit := by
  let j := J - level * jStar
  let N := targetLength J jStar level
  let e := 2 ^ jStar
  let limit := lagrangeQueryCap j
  let C := 4 * (S + 1)
  let B := C + 1
  have he : e = selectorDegree jStar level := by simp [e, selectorDegree, hLevel.ne']
  have hNext' : maskLength N (e * limit) ≤ S := by
    simpa only [he, N, limit, j, targetLength] using hNext
  have hN : N ≤ S := (target_length_mono J jStar (Nat.le_succ _)).trans hNext
  have hWroot : lagrangeWidth J ≤ S := (target_length_mono J jStar (Nat.zero_le _)).trans hNext
  have hWidth : lagrangeWidth j ≤ S := (stage_width_le (Nat.sub_le _ _)).trans hWroot
  have hLimit : limit ≤ S := (stage_query_cap_le_pow j).trans ((stage_pow_le_width j).trans hWidth)
  have hMul : jStar ≤ level * jStar := by
    simpa only [one_mul] using Nat.mul_le_mul_right jStar (show 1 ≤ level from hLevel)
  have hCut : jStar ≤ J := hMul.trans hStage
  have hE : e ≤ S := (Nat.pow_le_pow_right two_pos hCut).trans ((stage_pow_le_width J).trans hWroot)
  have hLimitPos : 1 ≤ limit := Nat.le_add_right _ _
  have hSmall : maskLength N e ≤ S :=
    (stage_mask_length_le N (Nat.le_mul_of_pos_right e hLimitPos)).trans hNext'
  have hCap : e * limit ≤ S := by
    have hExp : jStar + j ≤ J := by dsimp only [j]; omega
    calc
      _ ≤ 2 ^ jStar * 2 ^ j := Nat.mul_le_mul_left _ (stage_query_cap_le_pow j)
      _ = 2 ^ (jStar + j) := (pow_add ..).symm
      _ ≤ 2 ^ J := Nat.pow_le_pow_right two_pos hExp
      _ ≤ S := (stage_pow_le_width J).trans hWroot
  have hSC : S ≤ C := by dsimp [C]; omega
  obtain ⟨hTerm, hTermRank, _⟩ :=
    selector_product_bounds_polynomial (factors := e) (degree := 0)
      (hN.trans hSC) (hE.trans hSC) (hSmall.trans hSC) (Nat.zero_le C)
  obtain ⟨hOuter, hOuterRank, _⟩ :=
    selector_product_bounds_polynomial (factors := limit + 1) (degree := 0)
      (hN.trans hSC) (hCap.trans hSC) (hNext'.trans hSC) (Nat.zero_le C)
  have hB : 1 ≤ B := by dsimp [B, C]; omega
  have hSB : S + 1 ≤ B := Nat.succ_le_succ hSC
  have hE' : e ≤ B := hE.trans (Nat.le_succ_of_le hSC)
  have hLimit' : limit + 1 ≤ B := (Nat.succ_le_succ hLimit).trans hSB
  have hB₂ : B ≤ B ^ 2 := Nat.le_self_pow (by decide) _
  have hB₄ : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by decide)
  have hFit' : 11 + 256 * B ^ 4 ≤ stride := hFit
  have hPoly : 8 * B ^ 2 ≤ stride := by omega
  have hRank (factors : ℕ) (hf : factors ≤ B) : 2 * factors * B ^ 2 ≤ stride := by
    calc
      _ ≤ 2 * B * B ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
      _ = 2 * B ^ 3 := by ring
      _ ≤ 11 + 256 * B ^ 4 := by
        have := Nat.pow_le_pow_right hB (show 3 ≤ 4 by decide)
        omega
      _ ≤ stride := hFit'
  have hOne : 1 ≤ stride := by omega
  have hRowTerm : e * (N + 1) ≤ B ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hE' ((Nat.succ_le_succ hN).trans hSB)
  have hRowOuter : limit * maskLength N e ≤ B ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul ((Nat.le_succ _).trans hLimit') (hSmall.trans (Nat.le_succ_of_le hSC))
  change CanonicalSelectorTermRoom N jStar stride ∧
    CanonicalNonrootSliceRoom stride (lagrangeWidth j) N e (e * limit) limit
  refine ⟨⟨show e * (N + 1) ≤ stride from hRowTerm.trans (by omega),
      show 2 * e ≤ stride from by omega, hOne, hTerm.trans hPoly,
      show 7 * e ≤ stride from by omega, hTermRank.trans (hRank e hE')⟩,
    ⟨?_, by omega, by omega, hOne, hOuter.trans hPoly, by omega, hOuterRank.trans (hRank _ hLimit')⟩⟩
  have hWB : lagrangeWidth j ≤ B := hWidth.trans (Nat.le_succ_of_le hSC)
  omega

/-- Uniform cost used to pad every active matching-term loop. -/
noncomputable def canonicalSelectorProviderTime (n jStar : ℕ) : ℕ → ℕ
  | 0 => canonicalRootSelectorTime n jStar
  | d + 1 =>
    let J := firstTreeStage n
    let j := J - d * jStar
    let N := targetLength J jStar (d + 1)
    let cap := selectorDegree jStar (d + 1) * lagrangeQueryCap (j - jStar)
    recursiveSelectorStepTime j jStar N cap (canonicalSelectorChildPrepareTime J jStar d)
      (30 + terminalTermMasksTime jStar) (lagrangeTower jStar).terms.card 7 (canonicalSelectorProviderTime n jStar d)

private noncomputable def stageSetupCoefficient (jStar r : ℕ) : ℕ :=
  70 * 2 ^ jStar * (r + 1) + 202 + canonicalSelectorTermAddressTime (2 ^ jStar) +
    (30 + terminalTermMasksTime jStar) + (lagrangeTower jStar).terms.card + 7

private theorem stage_slot_exp_bound {J depth K : ℕ} (hJ : 1 ≤ J) :
    ((K * twoSummarySlotWords J : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((((K + 64 : ℕ) : ℝ)) * (J : ℝ) ^ (2 * depth + 3)) := by
  have hNum : K * twoSummarySlotWords J ≤ 2 ^ (K + 64 * J ^ 3) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : (J : ℝ) ^ 3 ≤ (J : ℝ) ^ (2 * depth + 3) := pow_le_pow_right₀ hJR (by omega)
  have hP₁ : (1 : ℝ) ≤ (J : ℝ) ^ (2 * depth + 3) := one_le_pow₀ hJR
  calc
    _ ≤ ((2 ^ (K + 64 * J ^ 3) : ℕ) : ℝ) := by exact_mod_cast hNum
    _ = (2 : ℝ) ^ ((K : ℝ) + 64 * (J : ℝ) ^ 3) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
      push_cast
      nlinarith only [hP, mul_le_mul_of_nonneg_left hP₁ (Nat.cast_nonneg (α := ℝ) K)])

private theorem stage_setup_time_le_slot {J jStar d r : ℕ} (hJ : 1 ≤ J) (hCut : 1 ≤ jStar)
    (hStage : r * jStar < J) (hd : d + 1 < r) :
    canonicalSelectorChildPrepareTime J jStar d ≤ stageSetupCoefficient jStar r * twoSummarySlotWords J := by
  let S := twoSummarySlotWords J
  let B := 70 * (2 ^ jStar * J ^ 2)
  let j := J - d * jStar
  have hLevel : (d + 1) * jStar < J := (Nat.mul_le_mul_right _ hd.le).trans_lt hStage
  have hj : jStar ≤ j := by dsimp only [j]; rw [Nat.add_mul, Nat.one_mul] at hLevel; omega
  have hStep (i : ℕ) : lengthStepTime J jStar i ≤ B := by
    have ht := length_table_time_le (jStar := jStar) hJ [0] i
    simp only [lengthTableTime, List.length_cons, List.length_nil] at ht
    dsimp only [B]
    omega
  have hDim (i : ℕ) : serverDimensionTime J jStar i ≤ B * (i + 1) := by
    induction i with
    | zero => simpa only [serverDimensionTime, zero_add, mul_one] using hStep 0
    | succ i ih =>
      rw [serverDimensionTime, Nat.mul_succ]
      exact Nat.add_le_add ih (hStep (i + 1))
  have hS₁ : 1 ≤ S := Nat.one_le_two_pow
  have hS₂ : J ^ 2 ≤ S := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by
    calc
      J ^ 2 ≤ J ^ 3 := Nat.pow_le_pow_right hJ (by decide)
      _ ≤ 64 * J ^ 3 := Nat.le_mul_of_pos_left _ (by decide)))
  have hStack : canonicalSelectorStackWords jStar (j - jStar) ≤ S := by
    rw [canonical_selector_stack_words_eq]
    exact (twoSummary_stack_le_slot (hCut.trans hj) hj).trans
      (canonical_selector_summary_slot_le (Nat.sub_le _ _))
  have hNonroot := (canonical_row_dimensions_time_le hLevel).trans (hDim (d + 1))
  have hDimSmall : canonicalRowDimensionsTime J jStar (d + 1) ≤ 70 * 2 ^ jStar * (r + 1) * S := by
    apply hNonroot.trans
    dsimp only [B]
    calc
      _ = 70 * 2 ^ jStar * ((d + 1) + 1) * J ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hS₂
  have hConst := Nat.le_mul_of_pos_right (198 + canonicalSelectorTermAddressTime (2 ^ jStar)) hS₁
  unfold canonicalSelectorChildPrepareTime canonicalNonrootRowSetupTime canonicalSelectorTermSetupTime
  change canonicalRowDimensionsTime J jStar (d + 1) + 133 +
    (65 + 4 * canonicalSelectorStackWords jStar (j - jStar) + canonicalSelectorTermAddressTime (2 ^ jStar)) ≤ _
  have hBig : (70 * 2 ^ jStar * (r + 1) + 202 + canonicalSelectorTermAddressTime (2 ^ jStar)) * S ≤
      stageSetupCoefficient jStar r * S := Nat.mul_le_mul_right _ (by unfold stageSetupCoefficient; omega)
  apply le_trans _ hBig
  rw [Nat.add_mul, Nat.add_mul]
  rw [Nat.add_mul] at hConst
  omega

/-- A uniform coefficient controls the complete recursive run at every internal depth. -/
noncomputable def canonicalSelectorTimeCoefficient (jStar r : ℕ) : ℝ :=
  let A := (2 : ℝ) ^ ((jStar + 1) * r + 1)
  let C := max (23 + 4 * A) ((stageSetupCoefficient jStar r + 64 : ℕ) : ℝ)
  (41 + 7 * max (max C 18) A + 1) * ((r - 1 : ℕ) + 1 : ℝ)

set_option maxHeartbeats 800000 in
theorem canonical_selector_provider_time_le (hcounts : Statements.lem_depir_counts)
    {n jStar r : ℕ} (hCut : 1 ≤ jStar) (hr : 0 < r) (hStage : r * jStar < firstTreeStage n) :
    ∀ level < r, (canonicalSelectorProviderTime n jStar level : ℝ) ≤
      (2 : ℝ) ^ (canonicalSelectorTimeCoefficient jStar r * (firstTreeStage n : ℝ) ^ (2 * level + 3)) := by
  let J := firstTreeStage n
  let K := stageSetupCoefficient jStar r
  let A := (2 : ℝ) ^ ((jStar + 1) * r + 1)
  let C := max (23 + 4 * A) ((K + 64 : ℕ) : ℝ)
  have hJ : 1 ≤ J := by omega
  have hStar : jStar ≤ J := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right jStar (show 1 ≤ r from hr)).trans hStage.le
  have hRoot : (canonicalSelectorProviderTime n jStar 0 : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ 3) := by
    refine (canonical_root_selector_time_le_at_depth (depth := 0) hcounts hCut hStage hr hStar).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_left (23 + 4 * A) _) (by positivity))
  have hBounds := recursive_selector_provider_time_le (C := C) hcounts hCut hStage (setup := fun level =>
    if level = 0 then 0 else canonicalSelectorChildPrepareTime J jStar (level - 1))
    (factorSetup := fun _ => 30 + terminalTermMasksTime jStar)
    (terms := fun _ => (lagrangeTower jStar).terms.card) (header := fun _ => 7)
    hRoot (fun d _ => by simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, canonicalSelectorProviderTime]; exact le_rfl)
  intro level hl
  apply hBounds _ level hl
  intro i hi
  let P := (J : ℝ) ^ (2 * i + 3)
  have hE : ((K * twoSummarySlotWords J : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * P) :=
    (stage_slot_exp_bound hJ).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hSetup : (if i = 0 then 0 else canonicalSelectorChildPrepareTime J jStar (i - 1)) ≤
      K * twoSummarySlotWords J := by
    cases i with
    | zero => simp
    | succ i => simpa using stage_setup_time_le_slot hJ hCut hStage hi
  have hConst (v : ℕ) (hv : v ≤ K) : (v : ℝ) ≤ (2 : ℝ) ^ (C * P) :=
    (show (v : ℝ) ≤ ((K * twoSummarySlotWords J : ℕ) : ℝ) by
      exact_mod_cast hv.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))).trans hE
  exact ⟨(Nat.cast_le.mpr hSetup).trans hE,
    hConst _ (by dsimp [K, stageSetupCoefficient]; omega),
    hConst _ (by dsimp [K, stageSetupCoefficient]; omega),
    hConst _ (by dsimp [K, stageSetupCoefficient]; omega)⟩

/-- Room for all providers of a fixed tree, using the same stride at every leaf. -/
structure CanonicalSelectorStageRoom (n t jStar : ℕ) : Prop where
  count : answerScratchSliceCount (Nat.clog 2 (t + 1)) ≤ n
  root : rootSelectorProductWords (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) ≤
    n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  summary : twoSummarySlotWords (firstTreeStage n) ≤ n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  masks : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  scalars : Nat.clog 2 (t + 1) * truncationBlocks (firstTreeStage n) jStar ≤
    n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  completion : 4 * lagrangeWidth (firstTreeStage n) ≤ n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  moduli : firstTreeStage n + 1 ≤ n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  component : ∀ level ≤ Nat.clog 2 (t + 1), ∀ H,
    prepComponentWorkspaceEnd H (firstTreeStage n) jStar (level + 1) ≤
      H + n / answerScratchSliceCount (Nat.clog 2 (t + 1))
  child : ∀ level, 0 < level → level < (tree t).height →
    let J := firstTreeStage n
    let N := targetLength J jStar level
    let j := J - level * jStar
    let stride := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    CanonicalSelectorTermRoom N jStar stride ∧ CanonicalNonrootSliceRoom stride (lagrangeWidth j)
      N (2 ^ jStar) (2 ^ jStar * lagrangeQueryCap j) (lagrangeQueryCap j)

private theorem stage_completion_le_slot {J : ℕ} (hJ : 1 ≤ J) :
    4 * lagrangeWidth J ≤ twoSummarySlotWords J := by
  have hPow : J ≤ J ^ 3 := Nat.le_self_pow (by decide) _
  unfold lagrangeWidth twoSummarySlotWords
  calc
    _ ≤ 4 * 2 ^ (J + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 ^ (J + 3) := by
      rw [show J + 3 = 2 + (J + 1) by omega, pow_add (2 : ℕ) 2 (J + 1)]
      rfl
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

theorem eventually_canonical_selector_stage_room (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : 2 ≤ n) (_ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      CanonicalSelectorStageRoom n t jStar := by
  let r := Nat.clog 2 (t + 1)
  let M := answerScratchSliceCount r
  let K := r + (lagrangeTower jStar).terms.card * 2 ^ jStar + 1
  have hM : 0 < M := by unfold M answerScratchSliceCount; omega
  filter_upwards [eventually_canonical_root_selector_room hcounts cfg ht r,
    eventually_answer_scratch_slice_room hM, eventually_leaf_preparation_prefix_room r,
    eventually_selector_product_budget_le hcounts cfg ht (δ := 1 / 2) (by norm_num),
    eventually_level_factor_le 1 (((K + 64 : ℕ) : ℝ)) (δ := 1 / 2) (by norm_num)]
    with n hRoot hRoom hPrefix hProduct hSlots hn hStage
  let J := firstTreeStage n
  have hJ : 1 ≤ J := by omega
  have hLarge : K * twoSummarySlotWords J ≤ n / M := hRoom.2 _
    ((stage_slot_exp_bound (K := K) (depth := 0) hJ).trans (hSlots (0 : Fin 1)))
  have hSummary : twoSummarySlotWords J ≤ n / M := (Nat.le_mul_of_pos_left _
    (show 0 < K by unfold K; omega)).trans hLarge
  have hMask : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ n / M :=
    ((show (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ K by unfold K; omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))).trans hLarge
  have hScalar : r * truncationBlocks J jStar ≤ n / M :=
    (Nat.mul_le_mul (show r ≤ K by unfold K; omega) (twoSummary_blocks_le_slot hJ)).trans hLarge
  refine ⟨hRoom.1, hRoot hn hStage, hSummary, hMask, hScalar, (stage_completion_le_slot hJ).trans hSummary,
    hPrefix.2.1, fun level hLevel H => hPrefix.2.2 level hLevel H jStar, ?_⟩
  intro level hPos hLevel
  let S := (scheme cfg n t hn ht hStage).toPIRScheme.comm
  have hDepth := hLevel.le.trans (tree_height_le t)
  have hLevelStage := (Nat.mul_le_mul_right jStar hDepth).trans hStage.le
  have hEnvelope : 11 + 256 * (4 * (S + 1) + 1) ^ 4 ≤ n / M := by
    apply hRoom.2
    push_cast
    exact hProduct hn hStage
  exact canonical_selector_rooms_of_target_length hLevelStage hPos
    (level_lengths_le_comm cfg hn ht hStage hLevel).1 hEnvelope

/-- One word-width multiplier for leaf setup and every packed ancestor input. -/
def canonicalSelectorStageWidth (t jStar : ℕ) : ℕ :=
  max (allLeafAnswerWidth t jStar) (max 5 (2 ^ (Nat.clog 2 (t + 1) + 1)))

theorem canonical_selector_parent_words_fit {n t jStar level W : ℕ} (hn : 2 ≤ n)
    (hCut : 1 ≤ jStar) (hStage : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hLevel : level < Nat.clog 2 (t + 1))
    (hW : logWidth (canonicalSelectorStageWidth t jStar) n ≤ W) :
    let J := firstTreeStage n
    let j := J - level * jStar
    let m := lagrangeWidth jStar ^ level
    m < W ∧ m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W := by
  let r := Nat.clog 2 (t + 1)
  let J := firstTreeStage n
  let j := J - level * jStar
  let m := lagrangeWidth jStar ^ level
  have hj : jStar ≤ j := by
    have h := (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt hLevel)).trans_lt hStage
    rw [Nat.succ_mul] at h
    dsimp only [j, J]
    omega
  have hTop := (Nat.mul_le_mul_right jStar hLevel.le).trans hStage.le
  have hMul : m * lagrangeWidth j ≤ W := inverse_ancestor_word_width_at_log hn hLevel.le hTop <|
    (logWidth_mono ((le_max_right 5 (2 ^ (r + 1))).trans (le_max_right (allLeafAnswerWidth t jStar) _))
      le_rfl).trans hW
  have h2 : 2 ≤ lagrangeWidth j := by
    have hStageOne := (stage_width_le (hCut.trans hj) : lagrangeWidth 1 ≤ lagrangeWidth j)
    exact (by decide : 2 ≤ lagrangeWidth 1).trans hStageOne
  have hm : 0 < m := Nat.pow_pos ((by decide : 0 < lagrangeWidth 1).trans_le (stage_width_le hCut))
  have hm2 := Nat.mul_le_mul_left m h2
  exact ⟨by omega, by rw [max_eq_right (stage_width_le hj)]; exact hMul⟩

/-- Install the arithmetic and address side conditions of the fixed native child setup. -/
theorem canonical_selector_child_setup_bounds_of_room {n d maxDepth count jStar base W L : ℕ}
    (hDepth : d + 1 ≤ maxDepth) (hCount : d < count) (hStage : (d + 1) * jStar ≤ firstTreeStage n)
    (hStagePos : 1 ≤ jStar) (hM : answerScratchSliceCount maxDepth ≤ n)
    (hComp : prepComponentWorkspaceEnd base (firstTreeStage n) jStar count ≤
      base + n / answerScratchSliceCount maxDepth)
    (hFit : Fits W (base + n)) (hBound : base + n ≤ L)
    (hWidth : stageFieldDegree (firstTreeStage n) < W)
    (hBits : Fits W (lagrangeWidth jStar ^ (d + 1)))
    (hLevels : ∀ i ≤ d + 1, LevelFits W (firstTreeStage n) jStar i)
    (hTerm : CanonicalSelectorTermRoom (targetLength (firstTreeStage n) jStar (d + 1)) jStar
      (n / answerScratchSliceCount maxDepth))
    (hSummary : twoSummarySlotWords (firstTreeStage n) ≤ n / answerScratchSliceCount maxDepth) :
    CanonicalSelectorChildSetupBounds W L (firstTreeStage n) jStar d count base base
      (n / answerScratchSliceCount maxDepth) := by
  let J := firstTreeStage n
  let s := n / answerScratchSliceCount maxDepth
  let A := canonicalSelectorSlice base s (d + 1)
  let j := J - d * jStar
  have hCut : jStar ≤ j := by rw [Nat.add_mul, Nat.one_mul] at hStage; dsimp [j, J]; omega
  have hj : j ≤ J := Nat.sub_le ..
  have hStar := hCut.trans hj
  have hField : stageFieldDegree jStar < W :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ hStar)).trans_lt hWidth
  have hModulus : Fits W (stageModulus jStar) :=
    (galois_modulus_lt (stageFieldDegree jStar)).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt hField))
  have hEnd (slot : Fin 20) : A slot ≤ base + n := canonical_selector_slice_window hDepth slot
  have hWork : prepComponentWorkspaceEnd base J jStar count ≤ base + n :=
    hComp.trans (Nat.add_le_add_left (Nat.div_le_self ..) _)
  have hStack : canonicalSelectorStackWords jStar (j - jStar) ≤ s := by
    rw [canonical_selector_stack_words_eq]
    exact (twoSummary_stack_le_slot (hStagePos.trans hCut) hCut).trans
      ((canonical_selector_summary_slot_le hj).trans hSummary)
  have hRank : A 9 + selectorProductRankBound (targetLength J jStar (d + 1)) (2 ^ jStar) (2 ^ jStar) ≤
      base + n := (canonical_selector_slice_end_le (by decide : (9 : Fin 20) < 10) hTerm.rank).trans (hEnd 10)
  have hOne : A 6 + 1 ≤ base + n :=
    (canonical_selector_slice_end_le (by decide : (6 : Fin 20) < 7) hTerm.identity).trans (hEnd 7)
  have hIndex : answerProviderSlice (d + 1) 9 ≤ base + n :=
    (answer_provider_slice_lt hDepth 9).le.trans (hM.trans (Nat.le_add_left ..))
  have hDepthFit : Fits W (j - jStar + (2 * jStar + 1)) := by
    have h := Nat.sub_le j jStar
    change 4 * (J + 1) < W at hWidth
    have h' : j - jStar + (2 * jStar + 1) ≤ W := by omega
    exact h'.trans_lt Nat.lt_two_pow_self
  exact
    { stage := hStage
      ancestor := hCount
      workspace_fit := hFit.of_le hWork
      workspace_bound := hWork.trans hBound
      cells_pos := hTerm.identity
      scratch_fit := hFit.of_le (hEnd 18)
      bits_fit := hBits
      caps_fit := fun i hi => (hLevels i hi).caps
      query_fit := fun i hi => (hLevels i hi).query
      index_fit := hFit.of_le hIndex
      modulus_fit := hModulus
      degree_fit := hField.le.trans_lt Nat.lt_two_pow_self
      width_pos := by omega
      depth_fit := hDepthFit
      stack_room := hStack
      rank_fit := hFit.of_le hRank
      identity_bound := (show A 6 < base + n by omega).trans_le hBound }

/-- Fitted bounds for every canonical selector call on one leaf. -/
structure CanonicalSelectorLeafBounds (mode : ServerSetupMode) (n t jStar W : ℕ) (b : Fin (t + 1)) : Prop where
  room : CanonicalSelectorStageRoom n t jStar
  word : logWidth 5 n ≤ W
  scratch : Fits W (answerLeafScratchBase mode W n jStar (serverLeafLevel t b) + n)
  dimensions : ∀ i ≤ serverLeafLevel t b, LevelFits W (firstTreeStage n) jStar i
  initial_stage : Fits W (firstTreeStage n)
  components : Fits W (answerLeafComponents n jStar (serverLeafLevel t b))
  initial_width : lagrangeWidth (firstTreeStage n) < W
  field : stageFieldDegree (firstTreeStage n) < W
  parent_words : ∀ level ≤ serverLeafLevel t b,
    let j := firstTreeStage n - level * jStar
    let m := lagrangeWidth jStar ^ level
    m < W ∧ m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W
  child_setup : ∀ d < serverLeafLevel t b, ∀ L,
    let H := answerLeafScratchBase mode W n jStar (serverLeafLevel t b)
    H + n ≤ L → CanonicalSelectorChildSetupBounds W L (firstTreeStage n) jStar d
      (serverLeafLevel t b + 1) H H (n / answerScratchSliceCount (Nat.clog 2 (t + 1)))
  cost : ∀ level ≤ serverLeafLevel t b,
    (canonicalSelectorProviderTime n jStar level : ℝ) ≤
      (2 : ℝ) ^ (canonicalSelectorTimeCoefficient jStar (Nat.clog 2 (t + 1)) *
        (firstTreeStage n : ℝ) ^ (2 * level + 3))
  cost_fit : ∀ level ≤ serverLeafLevel t b, Fits W (canonicalSelectorProviderTime n jStar level)

/-- One cutoff and one width multiplier suffice for all finite leaf depths and
both packed input modes. The selector costs also fit inside the machine word. -/
theorem canonical_selector_leaf_bounds (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ t ≤ n ∧ 2 ^ jStar + 2 ≤ n ∧
      Nat.clog 2 (t + 1) * jStar < firstTreeStage n ∧
      ∀ mode (b : Fin (t + 1)) W, logWidth (canonicalSelectorStageWidth t jStar) n ≤ W →
        CanonicalSelectorLeafBounds mode n t jStar W b := by
  let r := Nat.clog 2 (t + 1)
  have hr : 0 < r := Nat.clog_pos (by decide) (by omega)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (max t (2 ^ jStar + 2)),
    DepirT.eventually_tree_stage_bounds r jStar (η := 1) one_pos,
    eventually_comm_le_database htree hcounts cfg ht, eventually_canonical_selector_stage_room hcounts cfg ht,
    eventually_level_factor_le r (canonicalSelectorTimeCoefficient jStar r) (δ := 1) one_pos]
    with n hn hStage hComm hRoom hCost
  obtain ⟨hn₄, hJ, _⟩ := hStage
  have hTwo : 2 ≤ n := by omega
  have hCutN : 2 ^ jStar + 2 ≤ n := (le_max_right ..).trans hn
  have hBounds := hRoom hTwo hJ
  have hCeil := canonical_selector_provider_time_le hcounts cfg.cutoff_pos hr hJ
  refine ⟨hn₄, (le_max_left ..).trans hn, hCutN, hJ, ?_⟩
  intro mode b W hW
  let level := serverLeafLevel t b
  let H := answerLeafScratchBase mode W n jStar level
  let V := canonicalSelectorStageWidth t jStar
  have hLevel : level < r := server_leaf_level_lt_clog ht b
  have hLeafStage : (level + 1) * jStar < firstTreeStage n :=
    (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt hLevel)).trans_lt hJ
  have hHeight : level < (tree t).height := by
    have hd := server_leaf_depth cfg hTwo ht hJ b
    have hh := leaf_depth_le_height (tree t) (leaves t b)
    omega
  have hV₅ : 5 ≤ V := (le_max_left ..).trans (le_max_right ..)
  have hW₅ : logWidth 5 n ≤ W := (logWidth_mono hV₅ le_rfl).trans hW
  have hAns : allLeafAnswerWidth t jStar ≤ V := le_max_left ..
  have hAll : allLeafSetupWidth t jStar ≤ allLeafAnswerWidth t jStar := Nat.le_mul_of_pos_left _ (by decide)
  have hSetup : serverSetupWidth jStar level ≤ V := (server_setup_width_le_all t jStar b).trans (hAll.trans hAns)
  have hSetupWidth := (logWidth_mono hSetup le_rfl).trans hW
  obtain ⟨_, hLevels, _⟩ :=
    server_setup_fits_of_comm_le mode cfg hn₄ ht hJ (hComm hTwo hJ) hHeight hCutN hSetupWidth
  have hWin : Fits W (H + n) := answer_scratch_slices_fits mode cfg ht hn₄ hCutN hJ (hComm hTwo hJ)
    ((logWidth_mono hAns le_rfl).trans hW) b
  have hStorage : storageWidth jStar level ≤ serverSetupWidth jStar level := by
    unfold serverSetupWidth
    exact (Finset.single_le_sum (s := Finset.range (level + 1)) (f := storageWidth jStar)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans (Nat.le_add_left ..)
  have hShift : 2 ^ (level + 1) ≤ V :=
    (Nat.pow_le_pow_right two_pos (show level + 1 ≤ r + 1 by omega)).trans
      ((le_max_right 5 (2 ^ (r + 1))).trans (le_max_right (allLeafAnswerWidth t jStar) _))
  have hPrep : leafPreparationWidth jStar level ≤ V :=
    max_le hV₅ (max_le (hStorage.trans hSetup) hShift)
  obtain ⟨hJFit, hCompFit, hWidth, hField, hBits⟩ :=
    leaf_preparation_width_fits hTwo hLeafStage ((logWidth_mono hPrep le_rfl).trans hW)
  refine ⟨hBounds, hW₅, hWin, hLevels, hJFit, hCompFit, hWidth, hField, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact canonical_selector_parent_words_fit hTwo cfg.cutoff_pos hJ (hi.trans_lt hLevel) hW
  · intro d hd L
    dsimp only
    intro hL
    have hd' : d + 1 ≤ level := Nat.succ_le_of_lt hd
    have hRank := (hBounds.child (d + 1) (Nat.succ_pos _) (hd'.trans_lt hHeight)).1
    have hBitFit := hBits ⟨d + 1, hd'.trans_lt (Nat.lt_succ_self _)⟩
    have hBit : Fits W (lagrangeWidth jStar ^ (d + 1)) :=
      hBitFit.of_le (Nat.le_mul_of_pos_right _ ((Nat.two_pow_pos _).trans_le (stage_pow_le_width _)))
    exact canonical_selector_child_setup_bounds_of_room (hd'.trans hLevel.le) (by omega)
      ((Nat.mul_le_mul_right _ (hd'.trans (Nat.le_succ _))).trans hLeafStage.le)
      cfg.cutoff_pos hBounds.count (hBounds.component level hLevel.le H) hWin hL hField hBit
      (fun i hi => hLevels i (hi.trans hd')) hRank hBounds.summary
  · intro i hi
    exact hCeil i (hi.trans_lt hLevel)
  · intro i hi
    have hit := hi.trans_lt hLevel
    have hReal := (hCeil i hit).trans (hCost ⟨i, hit⟩)
    rw [Real.rpow_one] at hReal
    have hNat : canonicalSelectorProviderTime n jStar i ≤ n := by exact_mod_cast hReal
    exact fits_of_le_of_log_width (by decide) hW₅ hNat

end DesignPIR.Lib.TreeServers
