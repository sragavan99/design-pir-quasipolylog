import DesignPIR.Lib.TwoServers.SummaryPrepare
import DesignPIR.Lib.DepirT.Stage
import DesignPIR.Lib.TwoClient.Sizes
import DesignPIR.Lib.TwoServers.Bounds
import DesignPIR.Lib.TwoServers.PrepTerminalBounds
import DesignPIR.Lib.TwoServers.WidePairRank
import DesignPIR.Lib.TwoServers.WideTerminalWeights

/-! A common width-independent allocation for the two summary call sites. -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM Finset Filter RamKit Summaries SummariesAlt Tables

/-- Capacity of one private interval, computed from the stage by multiplication and a shift. -/
def twoSummarySlotWords (J : ℕ) : ℕ := 2 ^ (64 * J ^ 3)

/-- The common allocation. The summary output begins at `base`, followed by four
generator/interpreter scratch intervals and a separate read-only modulus interval. -/
def twoSummaryWorkspace (J jStar base tree positions : ℕ) : TwoSummaryWorkspace :=
  let start := base + truncationBlocks J jStar
  let slot := twoSummarySlotWords J
  { tree := tree
    moduli := start + 4 * slot
    descriptors := start
    frames := start + slot
    stream := start + 2 * slot
    stack := start + 3 * slot
    positions := positions
    query := 3
    scratch := start
    scratchWords := 4 * slot
    stackWords := slot }

/-- Exclusive end of the summary output, work intervals and modulus table. -/
def twoSummaryWorkspaceEnd (J jStar base : ℕ) : ℕ :=
  base + truncationBlocks J jStar + 5 * twoSummarySlotWords J

private theorem stage_le_cube {J : ℕ} (hJ : 1 ≤ J) : J ≤ J ^ 3 := by
  simpa only [pow_one] using Nat.pow_le_pow_right hJ (show 1 ≤ 3 by decide)

private theorem stage_sq_le_cube {J : ℕ} (hJ : 1 ≤ J) : J ^ 2 ≤ J ^ 3 :=
  Nat.pow_le_pow_right hJ (by decide)

private theorem one_le_stage_cube {J : ℕ} (hJ : 1 ≤ J) : 1 ≤ J ^ 3 :=
  hJ.trans (stage_le_cube hJ)

private theorem stage_small_le_pow {J v : ℕ} (bound : ℕ) (hv : v ≤ bound * J ^ 3) :
    v ≤ 2 ^ (bound * J ^ 3) :=
  hv.trans Nat.lt_two_pow_self.le

private theorem stage_pow_le_slot {J v exponent : ℕ} (hev : exponent ≤ 64 * J ^ 3)
    (hv : v ≤ 2 ^ exponent) : v ≤ twoSummarySlotWords J :=
  hv.trans (Nat.pow_le_pow_right two_pos hev)

/-- The terminal count fits in one slot. -/
theorem twoSummary_blocks_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) :
    truncationBlocks J jStar ≤ twoSummarySlotWords J :=
  stage_pow_le_slot (by have := stage_le_cube hJ; omega) le_rfl

/-- Terminal-major positions fit in one slot. -/
theorem twoSummary_positions_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    TwoSummaryPositionWords J jStar ≤ twoSummarySlotWords J := by
  apply stage_pow_le_slot (exponent := J + (J + 1)) (by
    have := stage_le_cube hJ
    have := one_le_stage_cube hJ
    omega)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.sub_le J jStar))
    ((Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by omega)))

/-- The stage-indexed modulus table fits in one slot. -/
theorem twoSummary_moduli_le_slot {J : ℕ} (hJ : 1 ≤ J) : J + 1 ≤ twoSummarySlotWords J :=
  stage_pow_le_slot (by have := stage_le_cube hJ; omega) (Nat.succ_le_of_lt Nat.lt_two_pow_self)

private theorem entry_levels_le_stage_cube {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    entryLevelCount jStar (J - jStar) ≤ 3 * J ^ 3 := by
  rw [entry_level_count_closed, Nat.add_sub_of_le hj]
  apply (Nat.div_le_self ..).trans
  calc
    (J - jStar) * (J + jStar + 1) ≤ J * (3 * J) :=
      Nat.mul_le_mul (Nat.sub_le ..) (by omega)
    _ = 3 * J ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (stage_sq_le_cube hJ)

/-- Each generator frame uses six words and the initial frame is included. -/
theorem twoSummary_frames_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    6 * (entryLevelCount jStar (J - jStar) + 1) ≤ twoSummarySlotWords J := by
  apply stage_pow_le_slot (exponent := 24 * J ^ 3) (by omega)
  apply stage_small_le_pow
  have := entry_levels_le_stage_cube hJ hj
  have := one_le_stage_cube hJ
  omega

/-- Branch descriptors use six words per level. -/
theorem twoSummary_descriptors_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    6 * entryLevelCount jStar (J - jStar) ≤ twoSummarySlotWords J :=
  (Nat.mul_le_mul_left 6 (Nat.le_succ _)).trans (twoSummary_frames_le_slot hJ hj)

private theorem branch_le_stage_cube {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    (J - jStar) + loweringCount jStar (J - jStar) ≤ 2 * J ^ 3 := by
  have hl := loweringCount_le jStar (J - jStar)
  rw [Nat.add_sub_of_le hj] at hl
  have hd := Nat.div_le_self (J ^ 2) 2
  have := stage_sq_le_cube hJ
  have := stage_le_cube hJ
  omega

/-- The interpreter needs two value cells per plan level and one initial cell. -/
theorem twoSummary_stack_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    2 * ((J - jStar) + loweringCount jStar (J - jStar)) + 1 ≤ twoSummarySlotWords J := by
  apply stage_pow_le_slot (exponent := 5 * J ^ 3) (by omega)
  apply stage_small_le_pow
  have := branch_le_stage_cube hJ hj
  have := one_le_stage_cube hJ
  omega

private theorem entry_calls_le_stage_pow {J : ℕ} (hJ : 1 ≤ J) :
    (2 * J) ^ (J ^ 2 / 2) ≤ 2 ^ (2 * J ^ 3) := by
  have hBase : 2 * J ≤ 2 ^ (J + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  calc
    (2 * J) ^ (J ^ 2 / 2) ≤ (2 ^ (J + 1)) ^ (J ^ 2 / 2) := Nat.pow_le_pow_left hBase _
    _ = 2 ^ ((J + 1) * (J ^ 2 / 2)) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by
      calc
        (J + 1) * (J ^ 2 / 2) ≤ (2 * J) * J ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.div_le_self ..)
        _ = _ := by ring)

/-- One slot holds the entire interpreter stream, including the eight words of each instruction. -/
theorem twoSummary_stream_budget_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    8 * (((J - jStar) + loweringCount jStar (J - jStar) + 1) * (2 * J) ^ (J ^ 2 / 2)) ≤
      twoSummarySlotWords J := by
  have hBranch := branch_le_stage_cube hJ hj
  have hC := one_le_stage_cube hJ
  have hB : (J - jStar) + loweringCount jStar (J - jStar) + 1 ≤ 2 ^ (3 * J ^ 3) :=
    stage_small_le_pow _ (by omega)
  apply stage_pow_le_slot (exponent := 3 + 3 * J ^ 3 + 2 * J ^ 3) (by omega)
  rw [pow_add, pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 hB) (entry_calls_le_stage_pow hJ)

private theorem node_workspace_add_le {bottom depth top : ℕ} (h : bottom + depth ≤ top) :
    nodeWorkspaceWords bottom depth + (9 + 5 * top) ≤ (9 + 5 * top) * 2 ^ depth := by
  induction depth with
  | zero => simp [nodeWorkspaceWords]
  | succ d ih =>
    have hPrev := ih (by omega)
    have hRow : 9 + 5 * (bottom + d) ≤ 9 + 5 * top := by omega
    rw [nodeWorkspaceWords, pow_succ, ← Nat.mul_assoc]
    omega

/-- The decoded preorder workspace is also below the stage envelope. -/
theorem twoSummary_tree_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    nodeWorkspaceWords jStar (J - jStar) ≤ twoSummarySlotWords J := by
  have hPoly : 9 + 5 * J ≤ 2 ^ (14 * J ^ 3) :=
    stage_small_le_pow _ (by have := stage_le_cube hJ; have := one_le_stage_cube hJ; omega)
  have h := node_workspace_add_le (bottom := jStar) (depth := J - jStar) (top := J) (by omega)
  apply stage_pow_le_slot (exponent := 14 * J ^ 3 + J) (by have := stage_le_cube hJ; omega)
  rw [pow_add]
  exact ((Nat.le_add_right _ _).trans h).trans
    (Nat.mul_le_mul hPoly (Nat.pow_le_pow_right two_pos (Nat.sub_le J jStar)))

/-- A stage allocation uses at most eight slots, including its output. -/
theorem twoSummary_workspace_end_le {J jStar base : ℕ} (hJ : 1 ≤ J) :
    twoSummaryWorkspaceEnd J jStar base ≤ base + 2 ^ (64 * J ^ 3 + 3) := by
  have h := twoSummary_blocks_le_slot (jStar := jStar) hJ
  rw [pow_add, ← twoSummarySlotWords]
  unfold twoSummaryWorkspaceEnd
  omega

/-- One spare width bit above both the caller's base and the allocation exponent suffices. -/
theorem twoSummary_workspace_end_fits {J jStar base W₀ W : ℕ} (hJ : 1 ≤ J)
    (hBase : Fits W₀ base) (hWidth : W₀ + 1 ≤ W) (hAllocation : 64 * J ^ 3 + 4 ≤ W) :
    Fits W (twoSummaryWorkspaceEnd J jStar base) := by
  let w := max W₀ (64 * J ^ 3 + 3)
  have hw : w + 1 ≤ W := by
    dsimp only [w]
    exact (max_le (show W₀ ≤ W - 1 by omega) (show 64 * J ^ 3 + 3 ≤ W - 1 by omega)).trans_lt
      (by omega)
  have hB := hBase.mono (le_max_left W₀ (64 * J ^ 3 + 3))
  have hS : 2 ^ (64 * J ^ 3 + 3) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (le_max_right ..)
  unfold Fits at hB ⊢
  apply (twoSummary_workspace_end_le hJ).trans_lt
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right two_pos hw)
  change base < 2 ^ w at hB
  rw [pow_succ (2 : ℕ) w]
  omega

/-- The concrete entry stream for any terminal and query mask fits its allocated slot. -/
theorem twoSummary_stream_le_slot {J jStar : ℕ} {labels : TruncationLabels J jStar}
    (construction : TruncationConstruction labels) (η : Fin labels.count)
    (ν : Fin (truncationBlocks J jStar)) (u : Finset (Fin (lagrangeWidth jStar)))
    (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ twoSummarySlotWords J := by
  let plan := pathEntryPlan construction η ν u
  let depth := J - jStar
  let branch := depth + loweringCount jStar depth
  have hDepth : entryPlanDepth plan ≤ branch := by
    simpa only [plan, pathEntryPlan, branch, depth, Nat.zero_add] using
      (entry_terminal_plan_depth_le (B := 0) depth (construction.label η).val ν
        EntryPlan.query (fun _ => Nat.zero_le _) u)
  have hCalls : plan.calls ≤ (2 * J) ^ (J ^ 2 / 2) := by
    simpa only [plan, pathEntryPlan, depth, Nat.add_sub_of_le hj] using
      (calls_terminalPlan_query_le depth (construction.label η).val ν u)
  exact (Nat.mul_le_mul_left 8 ((entry_stream_length_le plan 0).trans
    (Nat.mul_le_mul (Nat.succ_le_succ hDepth) hCalls))).trans (twoSummary_stream_budget_le_slot hJ hj)

private theorem query_length_le_stage_pow (J : ℕ) :
    TwoClient.queryLength J ≤ 2 ^ ((J ^ 3 + J ^ 2) / 2 + 3) := by
  apply (Nat.le_add_right (TwoClient.queryLength J) (TwoClient.answerLength J)).trans
  rw [TwoClient.queryLength, TwoClient.answerLength, TwoClient.table_length_eq_cost,
    TwoClient.table_length_eq_cost]
  exact Lagrange.communication_le J

private theorem table_count_exp_le {J : ℕ} (hJ : 1 ≤ J) :
    (J ^ 3 + J ^ 2) / 2 + 3 ≤ 4 * J ^ 3 := by
  have := stage_sq_le_cube hJ
  have := one_le_stage_cube hJ
  omega

private theorem twoSummary_count_le_stage_pow {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    twoSummaryCount jStar ≤ 2 ^ (4 * J ^ 3) := by
  change Fintype.card (TwoBuild.QueryCoord jStar) ≤ _
  rw [← TwoClient.query_length_eq_card]
  apply (query_length_le_stage_pow jStar).trans
  apply Nat.pow_le_pow_right two_pos
  have hCube := Nat.pow_le_pow_left hj 3
  have hSq := (Nat.pow_le_pow_left hj 2).trans (stage_sq_le_cube hJ)
  have := one_le_stage_cube hJ
  omega

/-- The cutoff table cardinality fits even when the cutoff varies with the stage. -/
theorem twoSummary_count_le_slot {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    twoSummaryCount jStar ≤ twoSummarySlotWords J :=
  stage_pow_le_slot (by omega) (twoSummary_count_le_stage_pow hJ hj)

/-- All in-flight counts used by the table lookup fit in one slot. -/
theorem twoSummary_table_arithmetic_le_slot {J : ℕ} (hJ : 1 ≤ J) :
    2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J) ≤
      twoSummarySlotWords J := by
  have hw : lagrangeWidth J + 1 = 2 ^ (J + 1) :=
    Nat.sub_add_cancel (Nat.one_le_two_pow)
  rw [hw]
  change 2 * 2 ^ (J + 1) * TwoClient.queryLength J ≤ _
  apply stage_pow_le_slot (exponent := 1 + (J + 1) + 4 * J ^ 3) (by
    have := stage_le_cube hJ
    have := one_le_stage_cube hJ
    omega)
  rw [pow_add (2 : ℕ) (1 + (J + 1)) (4 * J ^ 3), pow_add (2 : ℕ) 1 (J + 1)]
  exact Nat.mul_le_mul_left _ ((query_length_le_stage_pow J).trans
    (Nat.pow_le_pow_right two_pos (table_count_exp_le hJ)))

private theorem query_cap_le_stage_cube {J : ℕ} (hJ : 1 ≤ J) :
    lagrangeQueryCap J ≤ 2 * J ^ 3 := by
  have hc := Nat.choose_le_pow J 2
  have := stage_sq_le_cube hJ
  have := one_le_stage_cube hJ
  unfold lagrangeQueryCap
  omega

/-- Discharging the summary producer's numeric premises only requires the common
end bound and the two read-only input ranges to end before the output. -/
theorem twoSummaryBounds_of_workspace {W L J jStar base tree positions : ℕ}
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hCut : 1 ≤ jStar) (hStage : jStar ≤ J) (hWidth : lagrangeWidth J ≤ W)
    (hDegree : stageFieldDegree J < W) (hSummary : summaryLength jStar 2 ≤ W)
    (hQuery : 3 + (WordRAM.pack W q).length ≤ base)
    (hPositions : positions + TwoSummaryPositionWords J jStar ≤ base)
    (hFit : Fits W (twoSummaryWorkspaceEnd J jStar base))
    (hBelow : twoSummaryWorkspaceEnd J jStar base ≤ L) :
    TwoSummaryBounds W L J jStar base (twoSummaryWorkspace J jStar base tree positions) q := by
  let slot := twoSummarySlotWords J
  let outEnd := base + truncationBlocks J jStar
  have hJ := hCut.trans hStage
  have hBase : base ≤ twoSummaryWorkspaceEnd J jStar base := by unfold twoSummaryWorkspaceEnd; omega
  have hOut : outEnd ≤ twoSummaryWorkspaceEnd J jStar base := by
    unfold twoSummaryWorkspaceEnd outEnd
    omega
  have hSlot : slot ≤ twoSummaryWorkspaceEnd J jStar base := by
    unfold twoSummaryWorkspaceEnd slot
    omega
  have hStack : outEnd + 3 * slot + slot ≤ twoSummaryWorkspaceEnd J jStar base := by
    unfold twoSummaryWorkspaceEnd outEnd slot
    omega
  have hCutFit : Fits W jStar :=
    hFit.of_le ((Nat.le_succ_of_le hStage).trans ((twoSummary_moduli_le_slot hJ).trans hSlot))
  have hCapFit : Fits W (lagrangeQueryCap J) :=
    hFit.of_le (((stage_small_le_pow 2 (query_cap_le_stage_cube hJ)).trans
      (stage_pow_le_slot (by omega) le_rfl)).trans hSlot)
  have hTableFit : Fits W (2 * (lagrangeWidth J + 1) *
      TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J)) :=
    hFit.of_le ((twoSummary_table_arithmetic_le_slot hJ).trans hSlot)
  have hCutWidth : lagrangeWidth jStar ≤ W := by
    apply le_trans _ hWidth
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) _
  refine
    { eval :=
        { cutoff := hCut
          cutoffFits := hCutFit
          width := hWidth
          degree := hDegree
          cap := hCapFit
          table := hTableFit
          queryFits := hFit.of_le (hQuery.trans hBase)
          queryBelow := hQuery.trans (hBase.trans hBelow)
          queryStack := Or.inl (hQuery.trans (by change base ≤ outEnd + 3 * slot; dsimp [outEnd]; omega))
          stackSize := twoSummary_stack_le_slot hJ hStage
          stackFits := hFit.of_le hStack
          stackBelow := hStack.trans hBelow
          stackStart := by change outEnd ≤ outEnd + 3 * slot; omega
          stackEnd := by change outEnd + 3 * slot + slot ≤ outEnd + 4 * slot; omega
          scratchQuery := Or.inr (hQuery.trans (Nat.le_add_right ..)) }
      positive := Nat.zero_lt_of_lt hDegree
      cutoffWidth := hCutWidth
      tableCount := hFit.of_le ((twoSummary_count_le_slot hJ hStage).trans hSlot)
      summaryWidth := hSummary
      outputFits := hFit.of_le hOut
      outputBelow := hOut.trans hBelow
      positionsFit := hFit.of_le (hPositions.trans hBase)
      positionsBelow := hPositions.trans (hBase.trans hBelow)
      scratchPositions := Or.inr (hPositions.trans (Nat.le_add_right ..))
      scratchOutput := Or.inr le_rfl
      outputPositions := Or.inr hPositions
      outputQuery := Or.inr hQuery }

/-- The exponent covering all scratch after the answer buffer eventually fits
below the binary logarithm of the database size. -/
theorem eventually_twoSummary_total_exponent_le_log :
    ∀ᶠ n : ℕ in atTop, 64 * (firstTreeStage n) ^ 3 + 4 ≤ Nat.log 2 n := by
  filter_upwards [eventually_stage_pow_le_blocks 1 3 68,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (2 : ℕ)] with n hp hJ hn
  let J := firstTreeStage n
  have hE : 68 * J ^ 3 ≤ truncationBlocks J 1 := by exact_mod_cast hp
  have hJLog : 2 ^ J ≤ Nat.log 2 n + 1 := by
    have hc : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
    dsimp only [J]
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact (Nat.pow_log_le_self _ (Nat.clog_pos (by decide) (by omega : 1 < n)).ne').trans hc
  have hBlockLog : truncationBlocks J 1 ≤ Nat.log 2 n := by
    have hLt : 2 ^ (J - 1) < 2 ^ J := Nat.pow_lt_pow_right (by decide) (by omega)
    unfold truncationBlocks
    omega
  have hCube : 1 ≤ J ^ 3 := one_le_stage_cube hJ
  change 64 * J ^ 3 + 4 ≤ Nat.log 2 n
  omega

/-- The common summary allocation, starting at its output, uses a smaller exponent. -/
theorem eventually_twoSummary_allocation_exponent_le_log :
    ∀ᶠ n : ℕ in atTop, 64 * (firstTreeStage n) ^ 3 + 3 ≤ Nat.log 2 n :=
  eventually_twoSummary_total_exponent_le_log.mono (fun _ h => (Nat.le_succ _).trans h)

/-- At growing database sizes the entire stage allocation fits in a linear addendum to
any direct frontier. -/
theorem eventually_twoSummary_workspace_end_le (jStar : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ base, twoSummaryWorkspaceEnd (firstTreeStage n) jStar base ≤ base + n := by
  filter_upwards [eventually_twoSummary_allocation_exponent_le_log,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (2 : ℕ)] with n hExp hJ hn
  have hWords : 2 ^ (64 * (firstTreeStage n) ^ 3 + 3) ≤ n :=
    (Nat.pow_le_pow_right two_pos hExp).trans (Nat.pow_log_le_self _ (by omega))
  intro base
  exact (twoSummary_workspace_end_le (jStar := jStar) (base := base) hJ).trans
    (Nat.add_le_add_left hWords base)

private theorem stageBound_mono {J a k l : ℕ} (h : a ≤ 2 ^ (k * J ^ 3)) (hkl : k ≤ l) :
    a ≤ 2 ^ (l * J ^ 3) :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hkl))

private theorem stageBound_const {J a k : ℕ} (hJ : 1 ≤ J) (ha : a ≤ 2 ^ k) :
    a ≤ 2 ^ (k * J ^ 3) :=
  ha.trans (Nat.pow_le_pow_right two_pos (by
    simpa only [mul_one] using Nat.mul_le_mul_left k (one_le_stage_cube hJ)))

private theorem stageBound_poly {J a c k m : ℕ} (hJ : 1 ≤ J) (hc : c ≤ 2 ^ k)
    (ha : a ≤ c * J ^ m) : a ≤ 2 ^ ((k + m) * J ^ 3) := by
  calc
    a ≤ c * J ^ m := ha
    _ ≤ 2 ^ k * (2 ^ J) ^ m :=
      Nat.mul_le_mul hc (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (k + J * m) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by
      calc
        k + J * m ≤ k * J ^ 3 + J ^ 3 * m :=
          Nat.add_le_add
            (by simpa only [mul_one] using Nat.mul_le_mul_left k (one_le_stage_cube hJ))
            (Nat.mul_le_mul_right m (stage_le_cube hJ))
        _ = _ := by ring)

private theorem stageBound_mul {J a b k l : ℕ} (ha : a ≤ 2 ^ (k * J ^ 3)) (hb : b ≤ 2 ^ (l * J ^ 3)) :
    a * b ≤ 2 ^ ((k + l) * J ^ 3) := by
  rw [Nat.add_mul, pow_add]
  exact Nat.mul_le_mul ha hb

private theorem stageBound_add {J a b k : ℕ} (hJ : 1 ≤ J)
    (ha : a ≤ 2 ^ (k * J ^ 3)) (hb : b ≤ 2 ^ (k * J ^ 3)) :
    a + b ≤ 2 ^ ((k + 1) * J ^ 3) := by
  calc
    a + b ≤ 2 ^ (k * J ^ 3) + 2 ^ (k * J ^ 3) := Nat.add_le_add ha hb
    _ = 2 ^ (k * J ^ 3 + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [Nat.add_mul, Nat.one_mul]; have := one_le_stage_cube hJ; omega)

private theorem entry_levels_cost_le_stage_pow {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    entryLevelsCost jStar (J - jStar) ≤ 2 ^ (10 * J ^ 3) := by
  change 11 + ((40 * (jStar + (J - jStar) + 1) + 60) * (J - jStar) + 2) ≤ _
  rw [Nat.add_sub_of_le hj]
  have hProd := Nat.mul_le_mul (show 40 * (J + 1) + 60 ≤ 140 * J by omega) (Nat.sub_le J jStar)
  have hSq : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
  exact stageBound_poly (k := 8) (m := 2) hJ (show 160 ≤ 2 ^ 8 by decide) (by
    nlinarith only [hProd, hSq])

/-- The entry generator runs within an exponential in the cube of the initial stage. -/
theorem twoSummary_generator_cost_le {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    entryGeneratorCost jStar (J - jStar) ≤ 2 ^ (18 * J ^ 3) := by
  let branch := (J - jStar) + loweringCount jStar (J - jStar)
  let calls := (2 * J) ^ (J ^ 2 / 2)
  change entryLevelsCost jStar (J - jStar) + (3 * branch + 1) *
    (2 * (jStar + (J - jStar))) ^ ((jStar + (J - jStar)) ^ 2 / 2) *
    (8 * (jStar + (J - jStar) + 1) + 80 + 2) + 30 ≤ _
  rw [Nat.add_sub_of_le hj]
  change entryLevelsCost jStar (J - jStar) + (3 * branch + 1) * calls * (8 * (J + 1) + 82) + 30 ≤ _
  have hBranch : branch ≤ 2 * J ^ 3 := branch_le_stage_cube hJ hj
  have hCube := one_le_stage_cube hJ
  have hRows : 3 * branch + 1 ≤ 2 ^ (6 * J ^ 3) :=
    stageBound_poly (k := 3) (m := 3) hJ (show 7 ≤ 2 ^ 3 by decide) (by omega)
  have hStep : 8 * (J + 1) + 82 ≤ 2 ^ (8 * J ^ 3) :=
    stageBound_poly (k := 7) (m := 1) hJ (show 98 ≤ 2 ^ 7 by decide) (by simp [pow_one]; omega)
  have hRun : (3 * branch + 1) * calls * (8 * (J + 1) + 82) ≤ 2 ^ (16 * J ^ 3) :=
    stageBound_mul (stageBound_mul hRows (entry_calls_le_stage_pow hJ)) hStep
  have hSetup := stageBound_mono (entry_levels_cost_le_stage_pow hJ hj) (show 10 ≤ 16 by decide)
  exact stageBound_add hJ (stageBound_add hJ hSetup hRun) (stageBound_const hJ (show 30 ≤ 2 ^ 17 by decide))

private theorem entry_instruction_cost_le {J : ℕ} (hJ : 1 ≤ J) :
    entryInstructionCost J ≤ 2 ^ (12 * J ^ 3) := by
  have hDegree : stageFieldDegree J ≤ 8 * J := by unfold stageFieldDegree; omega
  have hOther : 11 * stageFieldDegree J + 14 ≤ 102 * J := by omega
  have hMul := Nat.mul_le_mul hDegree hOther
  have hSq : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
  unfold entryInstructionCost
  exact stageBound_poly (k := 10) (m := 2) hJ (show 880 ≤ 2 ^ 10 by decide) (by
    nlinarith only [hMul, hSq])

private theorem query_cap_le_stage_sq {J : ℕ} (hJ : 1 ≤ J) :
    lagrangeQueryCap J ≤ 2 * J ^ 2 := by
  have hc := Nat.choose_le_pow J 2
  have hSq : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
  unfold lagrangeQueryCap
  omega

private theorem query_oracle_cost_le {J : ℕ} (hJ : 1 ≤ J) :
    queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J) ≤ 2 ^ (11 * J ^ 3) := by
  let cap := lagrangeQueryCap J
  let width := lagrangeWidth J
  have hCap : cap ≤ 2 * J ^ 2 := query_cap_le_stage_sq hJ
  have hSq : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
  have hWidth : width ≤ 2 ^ (2 * J ^ 3) :=
    (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by
      have := stage_le_cube hJ
      have := one_le_stage_cube hJ
      omega))
  have hBody : 6 * cap + 30 ≤ 2 ^ (8 * J ^ 3) :=
    stageBound_poly (k := 6) (m := 2) hJ (show 42 ≤ 2 ^ 6 by decide) (by omega)
  have hTail : 9 * cap + 57 ≤ 2 ^ (9 * J ^ 3) :=
    stageBound_poly (k := 7) (m := 2) hJ (show 75 ≤ 2 ^ 7 by decide) (by omega)
  calc
    queryOracleCost width cap = width * (6 * cap + 30) + (9 * cap + 57) := by
      unfold queryOracleCost
      ring
    _ ≤ _ := stageBound_add hJ (stageBound_mul hWidth hBody) (stageBound_mono hTail (by decide))

private theorem twoSummary_entry_time_le_stage_pow {J jStar : ℕ} (hCut : 1 ≤ jStar) (hj : jStar ≤ J) :
    twoSummaryEntryTime J jStar (entryGeneratorCost jStar (J - jStar)) ≤ 2 ^ (26 * J ^ 3) := by
  have hJ := hCut.trans hj
  let branch := (J - jStar) + loweringCount jStar (J - jStar)
  let calls := (2 * J) ^ (J ^ 2 / 2)
  let gen := entryGeneratorCost jStar (J - jStar)
  let cap := lagrangeQueryCap jStar
  let count := twoSummaryCount jStar
  let work := (branch + 1) * calls * entryInstructionCost J
  let query := calls * queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J)
  change gen + (work + query + 6) + 17 + 8 * cap + 16 + 3 * count ≤ _
  have hBranch : branch ≤ 2 * J ^ 3 := branch_le_stage_cube hJ hj
  have hCube := one_le_stage_cube hJ
  have hRows : branch + 1 ≤ 2 ^ (5 * J ^ 3) :=
    stageBound_poly (k := 2) (m := 3) hJ (show 3 ≤ 2 ^ 2 by decide) (by omega)
  have hWork : work ≤ 2 ^ (19 * J ^ 3) :=
    stageBound_mul (stageBound_mul hRows (entry_calls_le_stage_pow hJ)) (entry_instruction_cost_le hJ)
  have hQuery : query ≤ 2 ^ (13 * J ^ 3) :=
    stageBound_mul (entry_calls_le_stage_pow hJ) (query_oracle_cost_le hJ)
  have hWorkQuery : work + query ≤ 2 ^ (20 * J ^ 3) :=
    stageBound_add hJ hWork (stageBound_mono hQuery (by decide))
  have hInterpret : work + query + 6 ≤ 2 ^ (21 * J ^ 3) :=
    stageBound_add hJ hWorkQuery (stageBound_const hJ (show 6 ≤ 2 ^ 20 by decide))
  have hEval : gen + (work + query + 6) + 17 ≤ 2 ^ (23 * J ^ 3) :=
    stageBound_add hJ (stageBound_add hJ
      (stageBound_mono (twoSummary_generator_cost_le hJ hj) (by decide)) hInterpret)
      (stageBound_const hJ (show 17 ≤ 2 ^ 22 by decide))
  have hCap : cap ≤ 2 * J ^ 2 :=
    (query_cap_le_stage_sq hCut).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hj 2))
  have hScatter : 8 * cap ≤ 2 ^ (6 * J ^ 3) :=
    stageBound_poly (k := 4) (m := 2) hJ (show 16 ≤ 2 ^ 4 by decide) (by omega)
  have hDispatch : 3 * count ≤ 2 ^ (6 * J ^ 3) :=
    stageBound_mul (stageBound_const hJ (show 3 ≤ 2 ^ 2 by decide)) (twoSummary_count_le_stage_pow hJ hj)
  exact stageBound_add hJ
    (stageBound_add hJ (stageBound_add hJ hEval (stageBound_mono hScatter (by decide)))
      (stageBound_const hJ (show 16 ≤ 2 ^ 24 by decide)))
    (stageBound_mono hDispatch (by decide))

/-- The common summary producer's allowance is bounded by one width-independent slot. -/
theorem twoSummary_time_le_slot {J jStar : ℕ} (hCut : 1 ≤ jStar) (hj : jStar ≤ J) :
    twoSummaryTime J jStar (entryGeneratorCost jStar (J - jStar)) ≤ twoSummarySlotWords J := by
  let call := twoSummaryEntryTime J jStar (entryGeneratorCost jStar (J - jStar))
  let N := twoSummaryCount jStar
  let d := truncationBlocks J jStar
  have hJ := hCut.trans hj
  have hd : d ≤ 2 ^ (1 * J ^ 3) := by
    exact Nat.pow_le_pow_right two_pos (by have := stage_le_cube hJ; omega)
  have hCall : call + 8 ≤ 2 ^ (27 * J ^ 3) :=
    stageBound_add hJ (twoSummary_entry_time_le_stage_pow hCut hj)
      (stageBound_const hJ (show 8 ≤ 2 ^ 26 by decide))
  have hInner : N * (call + 8) + 10 ≤ 2 ^ (32 * J ^ 3) :=
    stageBound_add hJ
      (stageBound_mul (twoSummary_count_le_stage_pow hJ hj) hCall)
      (stageBound_const hJ (show 10 ≤ 2 ^ 31 by decide))
  change d * (N * (call + 8) + 10) + 4 ≤ _
  exact stage_pow_le_slot (exponent := 34 * J ^ 3) (by omega) (stageBound_add hJ
    (stageBound_mul hd hInner) (stageBound_const hJ (show 4 ≤ 2 ^ 33 by decide)))

/-- The descriptor reader's scalar, geometry and stage modulus values fit at the
same width used for the summary allocation and the field arithmetic. -/
theorem twoSummary_entry_levels_fit {J W : ℕ} (hJ : 1 ≤ J)
    (hSlot : Fits W (twoSummarySlotWords J)) (hDegree : stageFieldDegree J < W) :
    EntryLevelsFit W J := by
  have hSq := Nat.mul_le_mul (show J + 1 ≤ 2 * J by omega) (show J + 1 ≤ 2 * J by omega)
  have hSqPos : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
  have hScalar : 12 * (J + 1) ^ 2 + 32 ≤ 2 ^ (9 * J ^ 3) :=
    stageBound_poly (k := 7) (m := 2) hJ (show 80 ≤ 2 ^ 7 by decide) (by
      nlinarith only [hSq, hSqPos])
  have hPow : 2 ^ (J + 1) ≤ 2 ^ (2 * J ^ 3) := Nat.pow_le_pow_right two_pos (by
    have := one_le_stage_cube hJ
    have := stage_le_cube hJ
    omega)
  have hGeometry : 3 * 2 ^ (J + 1) ≤ 2 ^ (4 * J ^ 3) :=
    stageBound_mul (stageBound_const hJ (show 3 ≤ 2 ^ 2 by decide)) hPow
  exact ⟨hSlot.of_le (stage_pow_le_slot (by omega) hScalar),
    hSlot.of_le (stage_pow_le_slot (by omega) hGeometry),
    fun j hj => (galois_modulus_lt (stageFieldDegree j)).trans_le (Nat.pow_le_pow_right two_pos (by
      unfold stageFieldDegree at *
      omega))⟩

/-- The allocated stream and generator scratch are disjoint from the decoder's
preorder array and the modulus table. All ends lie below the common frontier. -/
theorem twoSummaryGeneratorBounds_of_workspace {W L J jStar base tree positions : ℕ}
    (hCut : 1 ≤ jStar) (hStage : jStar ≤ J) (hWidth : lagrangeWidth J < W)
    (hDegree : stageFieldDegree J < W)
    (hTree : tree + nodeWorkspaceWords jStar (J - jStar) ≤ base)
    (hFit : Fits W (twoSummaryWorkspaceEnd J jStar base))
    (hBelow : twoSummaryWorkspaceEnd J jStar base ≤ L) :
    TwoSummaryGeneratorBounds W L J jStar (twoSummaryStreamWords J jStar)
      (twoSummaryWorkspace J jStar base tree positions) := by
  let A := base + truncationBlocks J jStar
  let S := twoSummarySlotWords J
  let D := twoSummaryDescriptorWords J jStar
  let F := twoSummaryGeneratorFrameWords J jStar
  let G := twoSummaryStreamWords J jStar
  have hJ := hCut.trans hStage
  have hDS : D ≤ S := twoSummary_descriptors_le_slot hJ hStage
  have hFS : F ≤ S := twoSummary_frames_le_slot hJ hStage
  have hGS : G ≤ S := by
    simpa only [G, twoSummaryStreamWords, Nat.mul_assoc] using twoSummary_stream_budget_le_slot hJ hStage
  have hMS : J + 1 ≤ S := twoSummary_moduli_le_slot hJ
  have hBase : base ≤ A := Nat.le_add_right _ _
  have hCap : Fits W (A + 5 * S) := hFit
  have hFrontier : A + 5 * S ≤ L := hBelow
  have hSfit : Fits W S := hCap.of_le (by omega)
  refine
    { numeric := twoSummary_entry_levels_fit hJ hSfit hDegree
      width := hWidth
      degree := hDegree.le
      treeFits := hCap.of_le (hTree.trans (hBase.trans (by omega)))
      moduliFit := hCap.of_le (by change A + 4 * S + J ≤ _; omega)
      descriptorsFit := hCap.of_le (by change A + D ≤ _; omega)
      framesFit := hCap.of_le (by change A + S + F ≤ _; omega)
      streamFits := hCap.of_le (by change A + 2 * S + G ≤ _; omega)
      treeBelow := hTree.trans (hBase.trans ((Nat.le_add_right A _).trans hFrontier))
      moduliBelow := by change A + 4 * S + J + 1 ≤ L; omega
      scratchBelow := by change A + 4 * S ≤ L; omega
      scratchStart := le_rfl
      descriptorsEnd := Nat.add_le_add_left hDS A
      framesEnd := by change A + S + F ≤ A + 2 * S; omega
      streamEnd := by change A + 2 * S + G ≤ A + 3 * S; omega
      stackEnd := by change A + 3 * S + S ≤ A + 4 * S; omega
      scratchTree := Or.inr (hTree.trans hBase)
      scratchModuli := Or.inl le_rfl
      streamSize := le_rfl }

/-- The summary driver charges the generator once per terminal and cutoff coordinate. -/
theorem twoSummary_time_add_gen (J jStar genTime : ℕ) :
    twoSummaryTime J jStar genTime =
      truncationBlocks J jStar * twoSummaryCount jStar * genTime + twoSummaryTime J jStar 0 := by
  let e := twoSummaryEntryTime J jStar 0
  let branch := (J - jStar) + loweringCount jStar (J - jStar)
  let calls := (2 * J) ^ (J ^ 2 / 2)
  let eval := (branch + 1) * calls * entryInstructionCost J +
    calls * queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J) + 6
  have he : twoSummaryEntryTime J jStar genTime = genTime + e := by
    change genTime + eval + 17 + 8 * lagrangeQueryCap jStar + 16 + 3 * twoSummaryCount jStar =
      genTime + (0 + eval + 17 + 8 * lagrangeQueryCap jStar + 16 + 3 * twoSummaryCount jStar)
    ring
  simp only [twoSummaryTime, summaryWordsTime, he]
  ring

/-- A generator allowance exponential in a stage power gives the same form of bound
for the common summary driver. -/
theorem twoSummary_time_from_generator_bound {J jStar genTime C m : ℕ}
    (hCut : 1 ≤ jStar) (hj : jStar ≤ J) (hGen : genTime ≤ 2 ^ (C * J ^ m)) :
    twoSummaryTime J jStar genTime ≤ 2 ^ ((C + 65) * J ^ max 3 m) := by
  let r := max 3 m
  let cap := J ^ r
  let exponent := (C + 64) * cap
  have hJ := hCut.trans hj
  have hCube : J ^ 3 ≤ cap := Nat.pow_le_pow_right hJ (le_max_left ..)
  have hM : J ^ m ≤ cap := Nat.pow_le_pow_right hJ (le_max_right ..)
  have hPos : 1 ≤ cap := Nat.one_le_pow _ _ hJ
  have hBlock : truncationBlocks J jStar ≤ 2 ^ (1 * J ^ 3) :=
    Nat.pow_le_pow_right two_pos (by have := stage_le_cube hJ; omega)
  have hCalls : truncationBlocks J jStar * twoSummaryCount jStar ≤ 2 ^ (5 * J ^ 3) :=
    stageBound_mul hBlock (twoSummary_count_le_stage_pow hJ hj)
  have hZero : twoSummaryTime J jStar 0 ≤ twoSummarySlotWords J := by
    have hActual := twoSummary_time_le_slot hCut hj
    rw [twoSummary_time_add_gen] at hActual
    omega
  have hPrefix : truncationBlocks J jStar * twoSummaryCount jStar * genTime ≤ 2 ^ exponent := by
    calc
      _ ≤ 2 ^ (5 * J ^ 3) * 2 ^ (C * J ^ m) := Nat.mul_le_mul hCalls hGen
      _ = 2 ^ (5 * J ^ 3 + C * J ^ m) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by
        calc
          _ ≤ 64 * cap + C * cap := Nat.add_le_add
            ((Nat.mul_le_mul_right (J ^ 3) (show 5 ≤ 64 by decide)).trans (Nat.mul_le_mul_left 64 hCube))
            (Nat.mul_le_mul_left C hM)
          _ = exponent := by dsimp only [exponent]; ring)
  have hSuffix : twoSummaryTime J jStar 0 ≤ 2 ^ exponent :=
    hZero.trans (Nat.pow_le_pow_right two_pos (by
      dsimp only [exponent]
      exact (Nat.mul_le_mul_left 64 hCube).trans (Nat.mul_le_mul_right cap (by omega))))
  rw [twoSummary_time_add_gen]
  calc
    _ ≤ 2 ^ exponent + 2 ^ exponent := Nat.add_le_add hPrefix hSuffix
    _ = 2 ^ (exponent + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by
      change exponent + 1 ≤ (C + 65) * cap
      rw [show (C + 65) * cap = exponent + cap by dsimp only [exponent]; ring]
      omega)

private theorem modulusTable_time_le_stage_pow {J : ℕ} (hJ : 1 ≤ J) :
    modulusTableTime (stageFieldDegree J) ≤ 2 ^ (26 * J ^ 3) := by
  let degree := stageFieldDegree J
  have hDegree : degree ≤ 8 * J := by dsimp [degree, stageFieldDegree]; omega
  have hPow : (2 ^ degree : ℕ) ^ 2 ≤ 2 ^ (16 * J ^ 3) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by have := stage_le_cube hJ; omega)
  have hBody : 10 * (2 ^ degree : ℕ) ^ 2 + 13 ≤ 2 ^ (21 * J ^ 3) :=
    stageBound_add hJ
      (stageBound_mul (stageBound_const hJ (show 10 ≤ 2 ^ 4 by decide)) hPow)
      (stageBound_const hJ (show 13 ≤ 2 ^ 20 by decide))
  have hCount : degree ≤ 2 ^ (4 * J ^ 3) :=
    stageBound_poly (k := 3) (m := 1) hJ (show 8 ≤ 2 ^ 3 by decide) (by simpa only [pow_one] using hDegree)
  exact stageBound_add hJ (stageBound_mul hCount hBody) (stageBound_const hJ (show 4 ≤ 2 ^ 25 by decide))

private theorem stageModulusTable_time_le_stage_pow {J : ℕ} (hJ : 1 ≤ J) :
    stageModulusTableTime (J + 1) ≤ 2 ^ (6 * J ^ 3) := by
  unfold stageModulusTableTime
  exact stageBound_poly (k := 5) (m := 1) hJ (show 23 ≤ 2 ^ 5 by decide) (by simp [pow_one]; omega)

private theorem summaryStack_init_time_le_stage_pow {J : ℕ} (hJ : 1 ≤ J) :
    4 * twoSummarySlotWords J + 4 ≤ 2 ^ (67 * J ^ 3) :=
  stageBound_add hJ (stageBound_mul (stageBound_const hJ (show 4 ≤ 2 ^ 2 by decide))
    (show twoSummarySlotWords J ≤ 2 ^ (64 * J ^ 3) from le_rfl))
    (stageBound_const hJ (show 4 ≤ 2 ^ 66 by decide))

private theorem wideFinish_time_le_stage_pow {J jStar : ℕ} (hJ : 1 ≤ J) :
    9 * truncationBlocks J jStar + 23 ≤ 2 ^ (6 * J ^ 3) := by
  have hBlock : truncationBlocks J jStar ≤ 2 ^ (1 * J ^ 3) :=
    Nat.pow_le_pow_right two_pos (by have := stage_le_cube hJ; omega)
  exact stageBound_add hJ
    (stageBound_mul (stageBound_const hJ (show 9 ≤ 2 ^ 4 by decide)) hBlock)
    (stageBound_const hJ (show 23 ≤ 2 ^ 5 by decide))

/-- The concrete pair decoder and coordinate ranker fit the wide online allowance. -/
theorem widePairRankSteps_le_stage_pow {J jStar : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J) :
    widePairRankSteps J jStar ≤ 2 ^ (24 * J ^ 3) := by
  let d := truncationBlocks J jStar
  let p := 2 ^ jStar
  have hStage := stage_le_cube hJ
  have hCube := one_le_stage_cube hJ
  have hd : d ≤ 2 ^ (1 * J ^ 3) := Nat.pow_le_pow_right two_pos (by omega)
  have hp : p ≤ 2 ^ (1 * J ^ 3) := Nat.pow_le_pow_right two_pos (by omega)
  have hd2 : d ^ 2 ≤ 2 ^ (2 * J ^ 3) := by
    simpa only [pow_two] using stageBound_mul hd hd
  have hd3 : d ^ 3 ≤ 2 ^ (3 * J ^ 3) := by
    rw [show d ^ 3 = d ^ 2 * d by ring]
    exact stageBound_mul hd2 hd
  have hp2 : p ^ 2 ≤ 2 ^ (2 * J ^ 3) := by
    simpa only [pow_two] using stageBound_mul hp hp
  have hWidth (j : ℕ) (h : j ≤ J) : lagrangeWidth j ≤ 2 ^ (2 * J ^ 3) :=
    (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hRead : readPathBudget jStar (J - jStar) ≤ 2 ^ (16 * J ^ 3) := by
    apply (readPathBudget_le_blocks J jStar hj).trans
    exact stageBound_mul
      (stageBound_add hJ (stageBound_mul (stageBound_const hJ (show 800 ≤ 2 ^ 10 by decide)) hp2)
        (stageBound_const hJ (show 26 ≤ 2 ^ 12 by decide))) hd3
  have hGeometry : emitPathGeometryBudget jStar (J - jStar) ≤ 2 ^ (10 * J ^ 3) := by
    apply (emitPathGeometryBudget_le_blocks J jStar).trans
    exact stageBound_mul (stageBound_add hJ (stageBound_const hJ (show 97 ≤ 2 ^ 7 by decide))
      (stageBound_mono (stageBound_mul (stageBound_const hJ (show 13 ≤ 2 ^ 4 by decide)) (hWidth jStar hj))
        (show 6 ≤ 7 by decide))) hd2
  have hShared : pairSharedCheckSteps J ≤ 2 ^ (7 * J ^ 3) :=
    stageBound_add hJ (stageBound_mul (stageBound_const hJ (show 16 ≤ 2 ^ 4 by decide)) (hWidth J le_rfl))
      (stageBound_const hJ (show 20 ≤ 2 ^ 6 by decide))
  have hPair : pairCoordinateSteps J ≤ 2 ^ (12 * J ^ 3) := by
    apply (pairCoordinateSteps_le_blocks J jStar hj).trans
    exact stageBound_mul (stageBound_mul (stageBound_const hJ (show 130 ≤ 2 ^ 8 by decide)) hp2) hd2
  have hRead' := stageBound_mono hRead (show 16 ≤ 20 by decide)
  have hGeometry' := stageBound_mono hGeometry (show 10 ≤ 20 by decide)
  have hShared' := stageBound_mono hShared (show 7 ≤ 20 by decide)
  have hPair' := stageBound_mono hPair (show 12 ≤ 20 by decide)
  have hConst := stageBound_const hJ (show 30 ≤ 2 ^ 20 by decide)
  unfold widePairRankSteps widePairDecodeSteps widePathDecodeSteps widePathGeometrySteps
  apply le_trans _ (Nat.pow_le_pow_right two_pos (show 20 * J ^ 3 + 3 ≤ 24 * J ^ 3 by omega))
  rw [pow_add (2 : ℕ) (20 * J ^ 3) 3]
  change _ ≤ 2 ^ (20 * J ^ 3) * 8
  omega

/-- The online callback's initialization, summary production and packed finish
have an exponential bound once the pair rank and generator do. The last allowance
covers base computation and branching. -/
theorem wideSummary_time_from_generator_bound {J jStar rank genTime C m : ℕ}
    (hCut : 1 ≤ jStar) (hj : jStar ≤ J) (hRank : rank ≤ 2 ^ (24 * J ^ 3))
    (hGen : genTime ≤ 2 ^ (C * J ^ m)) :
    rank + (31 + (modulusTableTime (stageFieldDegree J) +
      (stageModulusTableTime (J + 1) + (4 * twoSummarySlotWords J + 4)) +
        twoSummaryTime J jStar genTime)) + (9 * truncationBlocks J jStar + 23) + 64 ≤
      2 ^ ((C + 73) * J ^ max 3 m) := by
  let cap := J ^ max 3 m
  let e := (C + 70) * cap
  have hJ := hCut.trans hj
  have hCube : J ^ 3 ≤ cap := Nat.pow_le_pow_right hJ (le_max_left ..)
  have hPos : 1 ≤ cap := Nat.one_le_pow _ _ hJ
  have widen {v k : ℕ} (hk : k ≤ 70) (hv : v ≤ 2 ^ (k * J ^ 3)) : v ≤ 2 ^ e :=
    hv.trans (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul (hk.trans (by change 70 ≤ C + 70; omega)) hCube))
  have hRank' := widen (by decide) hRank
  have hSetup := widen (by decide) (stageBound_const hJ (show 31 ≤ 2 ^ 5 by decide))
  have hMod := widen (by decide) (modulusTable_time_le_stage_pow hJ)
  have hStageMod := widen (by decide) (stageModulusTable_time_le_stage_pow hJ)
  have hStack := widen (by decide) (summaryStack_init_time_le_stage_pow hJ)
  have hTime : twoSummaryTime J jStar genTime ≤ 2 ^ e :=
    (twoSummary_time_from_generator_bound hCut hj hGen).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right cap (show C + 65 ≤ C + 70 by omega)))
  have hFinish := widen (by decide) (wideFinish_time_le_stage_pow (jStar := jStar) hJ)
  have hExtra := widen (by decide) (stageBound_const hJ (show 64 ≤ 2 ^ 6 by decide))
  apply le_trans _ (Nat.pow_le_pow_right two_pos (show e + 3 ≤ (C + 73) * cap from by
    rw [show (C + 73) * cap = e + 3 * cap by dsimp only [e]; ring]
    omega))
  rw [pow_add (2 : ℕ) e 3]
  change _ ≤ 2 ^ e * 8
  omega

private theorem terminal_weights_end_le_stage_pow {H J jStar : ℕ} (hJ : 1 ≤ J)
    (hj : jStar ≤ J) :
    twoTerminalWeightsEnd H J jStar ≤ H + 2 ^ (10 * J ^ 3) := by
  let d := truncationBlocks J jStar
  let p := 2 ^ jStar
  let geometry := twoPrepGeometryEnd H J jStar
  have hStage := stage_le_cube hJ
  have hd : d ≤ 2 ^ (1 * J ^ 3) := Nat.pow_le_pow_right two_pos (by omega)
  have hp : p ≤ 2 ^ (1 * J ^ 3) := Nat.pow_le_pow_right two_pos (by omega)
  have hd2 : d ^ 2 ≤ 2 ^ (2 * J ^ 3) := by
    simpa only [pow_two] using stageBound_mul hd hd
  have hp2 : p ^ 2 ≤ 2 ^ (2 * J ^ 3) := by
    simpa only [pow_two] using stageBound_mul hp hp
  have hGeometryWords : (16 + 9 * p) * d ^ 2 ≤ 2 ^ (8 * J ^ 3) :=
    stageBound_mul
      (stageBound_add hJ (stageBound_const hJ (show 16 ≤ 2 ^ 5 by decide))
        (stageBound_mul (stageBound_const hJ (show 9 ≤ 2 ^ 4 by decide)) hp)) hd2
  have hGeometry : geometry ≤ H + 2 ^ (8 * J ^ 3) :=
    (twoPrepGeometryEnd_le H J jStar hj).trans (Nat.add_le_add_left hGeometryWords H)
  have hWeightWords : stageFieldDegree J + 1 + 3 * terminalArithmeticCapacity J + 2 + d ≤ 2 ^ (9 * J ^ 3) :=
    (twoPrepTerminalWords_le J jStar hj).trans
      (stageBound_mul (stageBound_mul (stageBound_const hJ (show 20 ≤ 2 ^ 5 by decide)) hp2) hd2)
  change geometry + stageFieldDegree J + 1 + d + 3 * terminalArithmeticCapacity J + 2 ≤ _
  calc
    _ ≤ H + (2 ^ (8 * J ^ 3) + 2 ^ (9 * J ^ 3)) := by omega
    _ ≤ _ := Nat.add_le_add_left
      (stageBound_add hJ (stageBound_mono (le_rfl : 2 ^ (8 * J ^ 3) ≤ _) (show 8 ≤ 9 by decide)) le_rfl) H

/-- Starting the summary output at or before the end of the terminal-weight allocation
bounds the complete online or direct work area in terms of its initial address. -/
theorem twoSummary_total_workspace_end_le {H J jStar base : ℕ} (hJ : 1 ≤ J) (hj : jStar ≤ J)
    (hBase : base ≤ twoTerminalWeightsEnd H J jStar) :
    twoSummaryWorkspaceEnd J jStar base ≤ H + 2 ^ (64 * J ^ 3 + 4) := by
  have hEnd := terminal_weights_end_le_stage_pow (H := H) hJ hj
  have hPre : 2 ^ (10 * J ^ 3) ≤ 2 ^ (64 * J ^ 3 + 3) := Nat.pow_le_pow_right two_pos (by omega)
  calc
    _ ≤ base + 2 ^ (64 * J ^ 3 + 3) := twoSummary_workspace_end_le hJ
    _ ≤ H + 2 * 2 ^ (64 * J ^ 3 + 3) := by omega
    _ = _ := by
      rw [show 64 * J ^ 3 + 4 = (64 * J ^ 3 + 3) + 1 by omega]
      exact congrArg (H + ·) (pow_succ' (2 : ℕ) (64 * J ^ 3 + 3)).symm

/-- Below the machine-word capacity, the online workspace may begin after the packed
answer, with room for the decoded path and complete summary suffix. -/
theorem twoSummary_total_workspace_end_fits {H J jStar base W₀ W : ℕ}
    (hJ : 1 ≤ J) (hj : jStar ≤ J) (hBase : base ≤ twoTerminalWeightsEnd H J jStar)
    (hPackedEnd : Fits W₀ H) (hWidth : W₀ + 1 ≤ W) (hAllocation : 64 * J ^ 3 + 5 ≤ W) :
    Fits W (twoSummaryWorkspaceEnd J jStar base) := by
  let w := max W₀ (64 * J ^ 3 + 4)
  have hw : w + 1 ≤ W := by
    dsimp only [w]
    have hMax : max W₀ (64 * J ^ 3 + 4) ≤ W - 1 := max_le (by omega) (by omega)
    omega
  have hH : H < 2 ^ w := hPackedEnd.mono (le_max_left ..)
  have hSize : 2 ^ (64 * J ^ 3 + 4) ≤ 2 ^ w := Nat.pow_le_pow_right two_pos (le_max_right ..)
  apply (twoSummary_total_workspace_end_le hJ hj hBase).trans_lt
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right two_pos hw)
  rw [pow_succ (2 : ℕ) w]
  omega

/-- The direct call site can use a frontier extending its initial address by
one database length, including all terminal and summary scratch. -/
theorem eventually_twoSummary_direct_workspace_end_le (jStar : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H, twoSummaryWorkspaceEnd (firstTreeStage n) jStar
      (twoTerminalWeightsEnd H (firstTreeStage n) jStar) ≤ H + n := by
  filter_upwards [eventually_twoSummary_total_exponent_le_log,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop (1 : ℕ),
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar, eventually_ge_atTop (2 : ℕ)]
    with n hExp hJ hj hn
  have hWords : 2 ^ (64 * (firstTreeStage n) ^ 3 + 4) ≤ n :=
    (Nat.pow_le_pow_right two_pos hExp).trans (Nat.pow_log_le_self _ (by omega))
  intro H
  exact (twoSummary_total_workspace_end_le (H := H) hJ hj le_rfl).trans (Nat.add_le_add_left hWords H)

end DesignPIR.Lib.TwoServers
