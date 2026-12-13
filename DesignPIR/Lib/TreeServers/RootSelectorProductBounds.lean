import DesignPIR.Lib.TreeServers.RootSelectorProduct
import DesignPIR.Lib.TreeServers.Budget

/-! Workspace and leaf-local time bounds for the root selector product. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit TreeBuild TreeClient

theorem root_selector_product_time_le_twice (N cap degree : ℕ) :
    rootSelectorProductTime N cap degree ≤ 2 * selectorProductTimeBound N cap (cap + 1) degree := by
  let step := 16 * ((N + 1) * (cap + 1)) + (46 * cap + 59) * maskLength N cap +
    (58 * cap + 11 * degree + 45) * maskLength N cap ^ 2 + 14 * cap + 111
  have hBase : N + 1 ≤ (N + 1) * (cap + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hStep : 16 * (N + 1) + 111 ≤ step := by
    have h := Nat.mul_le_mul_left 16 hBase
    dsimp only [step]
    omega
  have hStage : 4 * (N + 1) + 26 ≤ 16 * (N + 1) + 111 := by omega
  have hOver : 14 * N + cap * (4 * (N + 1) + 26) + 44 ≤ (cap + 1) * (16 * (N + 1) + 111) := by
    have h := Nat.mul_le_mul_left cap hStage
    calc
      _ ≤ cap * (16 * (N + 1) + 111) + (16 * (N + 1) + 111) := by omega
      _ = _ := (Nat.succ_mul cap _).symm
  have hAll : (cap + 1) * (16 * (N + 1) + 111) ≤ selectorProductTimeBound N cap (cap + 1) degree :=
    (Nat.mul_le_mul_left _ hStep).trans (show (cap + 1) * step ≤ 11 + (cap + 1) * step from Nat.le_add_left ..)
  unfold rootSelectorProductTime rootSelectorFactorsBudget
  omega

private theorem root_selector_product_time_mono_degree (N cap : ℕ) {d d' : ℕ} (h : d ≤ d') :
    rootSelectorProductTime N cap d ≤ rootSelectorProductTime N cap d' := by
  unfold rootSelectorProductTime selectorProductTimeBound
  let stage (m : ℕ) := 16 * ((N + 1) * (cap + 1)) + (46 * cap + 59) * maskLength N cap +
    (58 * cap + 11 * m + 45) * maskLength N cap ^ 2 + 14 * cap + 111
  have hs : stage d ≤ stage d' := by
    unfold stage
    gcongr
  change 14 * N + 7 + rootSelectorFactorsBudget N cap + (11 + (cap + 1) * stage d) + 28 ≤
    14 * N + 7 + rootSelectorFactorsBudget N cap + (11 + (cap + 1) * stage d') + 28
  gcongr

theorem root_selector_product_time_le_at_depth (hcounts : Statements.lem_depir_counts)
    {n j jStar r level : ℕ} (hj : 1 ≤ jStar) (hStage : r * jStar < firstTreeStage n)
    (hLevel : level < r) (hField : j ≤ firstTreeStage n) :
    let J := firstTreeStage n
    (rootSelectorProductTime (lagrangeWidth J) (lagrangeQueryCap J) (stageFieldDegree j) : ℝ) ≤
      (2 : ℝ) ^ ((22 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1)) * (J : ℝ) ^ (2 * level + 3)) := by
  let J := firstTreeStage n
  let A := (2 : ℝ) ^ ((jStar + 1) * r + 1)
  let P := (J : ℝ) ^ (2 * level + 3)
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ firstTreeStage n by omega)
  have hA : 0 ≤ A := by positivity
  have hP : 1 ≤ P := one_le_pow₀ hJ
  have hMono : (J : ℝ) ^ 3 ≤ P := pow_le_pow_right₀ hJ (by omega)
  have hProd := selector_product_time_le_at_depth (level := 0) (factors := lagrangeQueryCap J + 1)
    hcounts hj hStage (by omega) (by simp [J])
  have hRoot : (selectorProductTimeBound (lagrangeWidth J) (lagrangeQueryCap J)
      (lagrangeQueryCap J + 1) (stageFieldDegree J) : ℝ) ≤ (2 : ℝ) ^ ((21 + 4 * A) * (J : ℝ) ^ 3) := by
    simpa [J, A, targetLength, selectorDegree] using hProd
  have hDegree : stageFieldDegree j ≤ stageFieldDegree J := Nat.mul_le_mul_left _ (Nat.succ_le_succ hField)
  calc
    _ ≤ (rootSelectorProductTime (lagrangeWidth J) (lagrangeQueryCap J) (stageFieldDegree J) : ℝ) := by
      exact_mod_cast root_selector_product_time_mono_degree (lagrangeWidth J) (lagrangeQueryCap J) hDegree
    _ ≤ 2 * (selectorProductTimeBound (lagrangeWidth J) (lagrangeQueryCap J)
        (lagrangeQueryCap J + 1) (stageFieldDegree J) : ℝ) := by
      exact_mod_cast root_selector_product_time_le_twice (lagrangeWidth J) (lagrangeQueryCap J) (stageFieldDegree J)
    _ ≤ 2 * (2 : ℝ) ^ ((21 + 4 * A) * (J : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hRoot (by norm_num)
    _ = (2 : ℝ) ^ (1 + (21 + 4 * A) * (J : ℝ) ^ 3) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
      change 1 + (21 + 4 * A) * (J : ℝ) ^ 3 ≤ (22 + 4 * A) * P
      have h := mul_le_mul_of_nonneg_left hMono (show 0 ≤ 21 + 4 * A by positivity)
      linarith only [h, hP])

/-- Address layout for one root row call, beginning at the caller's work base. -/
structure RootSelectorProductRegions where
  rows : ℕ
  metadata : ℕ
  identity : ℕ
  scratch : ℕ
  descriptors : ℕ
  ranks : ℕ

/-- Place each root region immediately after the previous region. -/
def rootSelectorProductRegions (N cap base : ℕ) : RootSelectorProductRegions :=
  let rows := base + 2 * N
  let metadata := rows + cap * (N + 1)
  let identity := metadata + 2 * (cap + 1)
  let scratch := identity + 1
  let descriptors := scratch + selectorProductScratchBound N cap
  ⟨rows, metadata, identity, scratch, descriptors, descriptors + 7 * (cap + 1)⟩

/-- Total allocation, including the input selection buffers and all product work. -/
def rootSelectorProductWords (N cap : ℕ) : ℕ :=
  2 * N + cap * (N + 1) + 2 * (cap + 1) + 1 + selectorProductScratchBound N cap +
    7 * (cap + 1) + selectorProductRankBound N cap (cap + 1)

theorem root_selector_product_regions_workspace (N cap base : ℕ) :
    let r := rootSelectorProductRegions N cap base
    RootSelectorProductWorkspace N cap base r.rows r.metadata r.identity r.scratch
      (selectorProductScratchBound N cap) r.descriptors r.ranks := by
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem root_selector_product_regions_end (N cap base : ℕ) :
    rootSelectorProductEnd N cap (rootSelectorProductRegions N cap base).ranks =
      base + rootSelectorProductWords N cap := by
  simp only [rootSelectorProductEnd, rootSelectorProductRegions, rootSelectorProductWords, Nat.add_assoc]

private theorem root_selector_product_words_le_scratch (N cap : ℕ) :
    rootSelectorProductWords N cap ≤
      13 * selectorProductScratchBound N cap + selectorProductRankBound N cap (cap + 1) := by
  let space := selectorProductScratchBound N cap
  have hN : N ≤ space := by dsimp [space, selectorProductScratchBound]; omega
  have hRows : cap * (N + 1) ≤ space := by
    calc
      cap * (N + 1) = (N + 1) * cap := Nat.mul_comm ..
      _ ≤ (N + 1) * (cap + 1) := Nat.mul_le_mul_left _ (Nat.le_succ cap)
      _ ≤ space := by dsimp [space, selectorProductScratchBound]; omega
  have hMeta : 2 * (cap + 1) ≤ space := by dsimp [space, selectorProductScratchBound]; omega
  have hOne : 1 ≤ space := by omega
  have hCap : cap + 1 ≤ space := by omega
  have hDesc := Nat.mul_le_mul_left 7 hCap
  unfold rootSelectorProductWords
  change 2 * N + cap * (N + 1) + 2 * (cap + 1) + 1 + space + 7 * (cap + 1) + _ ≤ 13 * space + _
  omega

/-- The entire root layout is bounded by the communication envelope used for the
selector products at all tree levels. -/
theorem root_selector_product_words_le_comm {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    let J := firstTreeStage n
    let S := (scheme cfg n t hn ht hJ).toPIRScheme.comm
    rootSelectorProductWords (lagrangeWidth J) (lagrangeQueryCap J) ≤ 11 + 256 * (4 * (S + 1) + 1) ^ 4 := by
  let J := firstTreeStage n
  let N := lagrangeWidth J
  let cap := lagrangeQueryCap J
  let S := (scheme cfg n t hn ht hJ).toPIRScheme.comm
  let B := 4 * (S + 1) + 1
  have hLevel : 0 < (tree t).height := by
    have h := tree_ne_nil (t := t) (by omega)
    cases hTree : tree t with
    | nil => exact (h hTree).elim
    | node _ _ _ => simp [BinaryTree.height]
  have hs := selector_product_bounds_at_level (level := 0) (factors := cap + 1) cfg hn ht hJ hLevel (by simp [cap, J])
  have hBounds : selectorProductScratchBound N cap ≤ 8 * B ^ 2 ∧
      selectorProductRankBound N cap (cap + 1) ≤ 2 * B ^ 3 := by
    simpa [targetLength, selectorDegree, N, cap, J, S, B] using And.intro hs.1 hs.2.1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hSquare : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB (by decide)
  have hCube : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by decide)
  change rootSelectorProductWords N cap ≤ 11 + 256 * B ^ 4
  calc
    _ ≤ 13 * selectorProductScratchBound N cap + selectorProductRankBound N cap (cap + 1) :=
      root_selector_product_words_le_scratch ..
    _ ≤ 13 * (8 * B ^ 2) + 2 * B ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left _ hBounds.1) hBounds.2
    _ ≤ 11 + 256 * B ^ 4 := by omega

/-- Both the workspace and the root callback work have arbitrary positive-power
headroom in the database length, uniformly in the caller's selected coordinate. -/
theorem eventually_root_selector_product_budget_le (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : 2 ≤ n) (_ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let J := firstTreeStage n
      ((rootSelectorProductWords (lagrangeWidth J) (lagrangeQueryCap J) : ℝ) ≤ (n : ℝ) ^ δ) ∧
      (∀ j ≤ J, (rootSelectorProductTime (lagrangeWidth J) (lagrangeQueryCap J) (stageFieldDegree j) : ℝ)
        ≤ (n : ℝ) ^ δ) := by
  let r := Nat.clog 2 (t + 1)
  let C := 22 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1)
  have hr : 0 < r := Nat.clog_pos (by decide) (by omega)
  filter_upwards [eventually_selector_product_budget_le hcounts cfg ht hδ,
    eventually_level_factor_le r C hδ] with n hSpace hTime hn hJ
  refine ⟨?_, ?_⟩
  · exact (Nat.cast_le.mpr (root_selector_product_words_le_comm cfg hn ht hJ)).trans (by
      simpa using hSpace hn hJ)
  · intro j hj
    exact (root_selector_product_time_le_at_depth (level := 0) hcounts cfg.cutoff_pos hJ hr hj).trans
      (by simpa [C] using hTime ⟨0, hr⟩)

/-- A caller may place the fitted root allocation after any prefix bounded by
`(n+1)^k` at a word width of at least `logWidth (k+1) n`. -/
theorem root_selector_product_end_fits {n N cap W k base : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hW : logWidth (k + 1) n ≤ W)
    (hBase : base ≤ (n + 1) ^ k) (hWords : rootSelectorProductWords N cap ≤ n) :
    Fits W (rootSelectorProductEnd N cap (rootSelectorProductRegions N cap base).ranks) := by
  rw [root_selector_product_regions_end]
  apply fits_of_lt_succ_pow hW
  have hPower : 2 ≤ (n + 1) ^ k := (show 2 ≤ n + 1 by omega).trans
    (by simpa using Nat.pow_le_pow_right (Nat.succ_pos n) hk)
  have hExtra := Nat.mul_le_mul_left n hPower
  rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((n + 1) ^ k) n]
  omega

/-- For all sufficiently large record counts, the complete root layout fits once
placed after a caller prefix with a fitted polynomial bound. -/
theorem eventually_root_selector_product_end_fits (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : 2 ≤ n) (_ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (k W base : ℕ), 1 ≤ k → logWidth (k + 1) n ≤ W → base ≤ (n + 1) ^ k →
      let J := firstTreeStage n
      let N := lagrangeWidth J
      let cap := lagrangeQueryCap J
      Fits W (rootSelectorProductEnd N cap (rootSelectorProductRegions N cap base).ranks) := by
  filter_upwards [eventually_root_selector_product_budget_le hcounts cfg ht (δ := 1) one_pos]
    with n hBudget hn hJ k W base hk hW hPrefix
  apply root_selector_product_end_fits (by omega) hk hW hPrefix
  have hw := (hBudget hn hJ).1
  rw [Real.rpow_one] at hw
  exact_mod_cast hw

private theorem root_stage_power_le_log {n : ℕ} (hn : 2 ≤ n) :
    2 ^ firstTreeStage n ≤ Nat.log 2 n + 1 := by
  rw [TwoClient.first_tree_stage_eq_log_clog hn]
  have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  exact (Nat.pow_log_le_self 2 hc.ne').trans
    (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le)

/-- The packed record and mask fit even when the caller supplies an arbitrary
root record instead of a database index. -/
theorem root_selector_product_words_fit {n W : ℕ} (hn : 2 ≤ n) (hW : logWidth 2 n ≤ W)
    (record : Fin (lagrangeWidth (firstTreeStage n)) → F2)
    (positions : Finset (Fin (lagrangeWidth (firstTreeStage n)))) :
    Fits W (recordCode rootLetterCoord record).val ∧ Fits W (recordPositionMask positions) := by
  have hWidth : lagrangeWidth (firstTreeStage n) ≤ W := by
    unfold lagrangeWidth
    rw [pow_succ']
    exact (Nat.sub_le ..).trans ((Nat.mul_le_mul_left 2 (root_stage_power_le_log hn)).trans hW)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hWidth
  have hRecord := (recordCode rootLetterCoord record).isLt
  exact ⟨hRecord.trans_le (by rwa [Nat.one_mul]), (word_of_bits_lt (ind positions)).trans_le hpow⟩

/-- The field arithmetic fits at a fixed word multiplier for every stage used
in a root call. -/
theorem root_selector_product_field_fits {n j W : ℕ} (hn : 2 ≤ n) (hj : j ≤ firstTreeStage n)
    (hW : logWidth 5 n ≤ W) : stageFieldDegree j < W := by
  have hSucc : firstTreeStage n + 1 ≤ 2 ^ firstTreeStage n := Nat.lt_two_pow_self
  have hDeg : stageFieldDegree j ≤ 4 * (Nat.log 2 n + 1) :=
    Nat.mul_le_mul_left 4 ((Nat.succ_le_succ hj).trans (hSucc.trans (root_stage_power_le_log hn)))
  exact hDeg.trans_lt ((show 4 * (Nat.log 2 n + 1) < logWidth 5 n by change _ < 5 * _; omega).trans_le hW)

end DesignPIR.Lib.TreeServers
