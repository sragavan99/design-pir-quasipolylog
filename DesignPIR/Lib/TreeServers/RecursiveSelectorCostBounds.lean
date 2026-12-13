import DesignPIR.Lib.TreeServers.NonrootSelectorRow
import DesignPIR.Lib.TreeServers.NonrootTableProduct
import DesignPIR.Lib.TreeServers.ParentUnitOracle
import DesignPIR.Lib.TreeServers.SelectorLinearTermCall
import DesignPIR.Lib.TreeServers.SelectorRecursionBounds
import DesignPIR.Lib.TwoServers.SummaryBounds

/-! Local instruction bounds for the recursive TREE selector table provider. -/

namespace DesignPIR.Lib.TreeServers

open Summaries SummariesAlt TreeClient

/-- One unit evaluation generates the entry program and interprets it using
the parent selector provider. Here `j` is the parent tower stage. -/
def recursiveSelectorUnitTime (j jStar header parentTime : ℕ) : ℕ :=
  entryGeneratorCost jStar (j - jStar) +
    summaryUnitPathTime j jStar (parentUnitOracleTime j (header + 3 + parentTime)) + 1

/-- The only parent calls occur inside the entry interpreter, once per unit
coefficient, linear factor, matching term, and selected table position. -/
def recursiveSelectorParentCalls (j jStar N terms : ℕ) : ℕ :=
  lagrangeQueryCap (j - jStar) * terms * 2 ^ jStar * N * (2 * j) ^ (j ^ 2 / 2)

/-- The table step scans the child stage. Its genuine factor completes a
parent-stage record and writes the coefficient row over the cutoff field.
The supplied setup costs cover stage setup and the genuine factor's setup
and geometry scan. -/
def recursiveSelectorStepTime (j jStar N cap setup factorSetup terms header parentTime : ℕ) : ℕ :=
  let len := maskLength N (2 ^ jStar)
  let termTime := selectorLinearTermCallTime jStar N
    (recursiveSelectorUnitTime j jStar header parentTime) + 2
  let genuineTime := factorSetup + verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
    (1 + (2 + selectorRowWriterTime jStar len terms termTime))
  setup + nonrootTableProductTime (lagrangeWidth (j - jStar)) N cap
    (lagrangeQueryCap (j - jStar)) (max genuineTime (4 * len + 8) + 2) (stageFieldDegree jStar)

private theorem recursive_selector_unit_time_affine {j jStar header parentTime : ℕ} (hj : jStar ≤ j) :
    recursiveSelectorUnitTime j jStar header parentTime =
      recursiveSelectorUnitTime j jStar header 0 + (2 * j) ^ (j ^ 2 / 2) * parentTime := by
  simp only [recursiveSelectorUnitTime, summaryUnitPathTime, Nat.add_sub_of_le hj, parentUnitOracleTime]
  ring

/-- Charging the maximum branch cost at zero parent time gives an affine
upper bound with the actual nested loop bounds as its coefficient. -/
theorem recursive_selector_step_time_affine {j jStar N cap setup factorSetup terms header parentTime : ℕ}
    (hj : jStar ≤ j) :
    recursiveSelectorStepTime j jStar N cap setup factorSetup terms header parentTime ≤
      recursiveSelectorStepTime j jStar N cap setup factorSetup terms header 0 +
        recursiveSelectorParentCalls j jStar N terms * parentTime := by
  let genuine (cost : ℕ) := factorSetup +
    verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
      (1 + (2 + selectorRowWriterTime jStar (maskLength N (2 ^ jStar)) terms
        (selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar header cost) + 2)))
  let calls := terms * 2 ^ jStar * N * (2 * j) ^ (j ^ 2 / 2) * parentTime
  let padding := 4 * maskLength N (2 ^ jStar) + 8
  have hGenuine : genuine parentTime = genuine 0 + calls := by
    dsimp only [genuine, calls]
    rw [recursive_selector_unit_time_affine hj]
    unfold selectorRowWriterTime selectorLinearTermCallTime selectorLinearFactorsTime summaryLinearRowTime
    ring
  have hBranch : max (genuine parentTime) padding ≤ max (genuine 0) padding + calls := by
    rw [hGenuine]
    exact max_le (Nat.add_le_add_right (le_max_left ..) _) ((le_max_right ..).trans (Nat.le_add_right ..))
  unfold recursiveSelectorStepTime
  change setup + nonrootTableProductTime _ N cap _ (max (genuine parentTime) padding + 2) _ ≤
    setup + nonrootTableProductTime _ N cap _ (max (genuine 0) padding + 2) _ + _
  unfold nonrootTableProductTime selectedTableProductTime selectedFactorRowsBudget
  calc
    _ ≤ setup + (14 * lagrangeWidth (j - jStar) + 7 + 4 +
      (lagrangeQueryCap (j - jStar) * (max (genuine 0) padding + calls + 2 + 13) + 8 +
        preparedSelectorProductTime N cap (lagrangeQueryCap (j - jStar)) (stageFieldDegree jStar))) := by
      gcongr
    _ = _ := by dsimp only [calls, recursiveSelectorParentCalls]; ring

/-- The fixed term scanner enumerates a subset of the cutoff polynomial's terms. -/
theorem terminal_matching_term_count_le (j : ℕ) (answer : Finset (Fin (lagrangeWidth j))) :
    terminalMatchingTermCount j answer ≤ (lagrangeTower j).terms.card := by
  unfold terminalMatchingTermCount terminalMatchingTerms
  exact (List.length_filter_le _ _).trans_eq (Finset.length_toList _)

private theorem recursive_selector_parameter_bounds {j jStar : ℕ} (hj : jStar ≤ j) :
    let calls := (2 * j) ^ (j ^ 2 / 2)
    let branch := (j - jStar) + loweringCount jStar (j - jStar)
    calls ≤ entryGeneratorCost jStar (j - jStar) ∧
      (branch + 1) * calls ≤ entryGeneratorCost jStar (j - jStar) := by
  let calls := (2 * j) ^ (j ^ 2 / 2)
  let branch := (j - jStar) + loweringCount jStar (j - jStar)
  have hCalls : calls ≤ (branch + 1) * calls := by
    simpa only [one_mul] using Nat.mul_le_mul_right calls (show 1 ≤ branch + 1 by omega)
  have hBranch : (branch + 1) * calls ≤ entryGeneratorCost jStar (j - jStar) := by
    unfold entryGeneratorCost
    rw [Nat.add_sub_of_le hj]
    change _ ≤ entryLevelsCost jStar (j - jStar) +
      (3 * branch + 1) * calls * (8 * (j + 1) + 80 + 2) + 30
    have h := Nat.mul_le_mul_right calls (show branch + 1 ≤ 3 * branch + 1 by omega)
    have h' := Nat.mul_le_mul_left ((3 * branch + 1) * calls)
      (show 1 ≤ 8 * (j + 1) + 80 + 2 by omega)
    rw [Nat.mul_one] at h'
    omega
  exact ⟨hCalls.trans hBranch, hBranch⟩

private theorem recursive_selector_product_polynomial {N cap factors degree B : ℕ} (hB : 1 ≤ B)
    (hN : N ≤ B) (hCap : cap ≤ B) (hMask : maskLength N cap ≤ B)
    (hFactors : factors ≤ B) (hDegree : degree ≤ B) :
    selectorProductTimeBound N cap factors degree ≤ 2059 * B ^ 4 := by
  have hPow : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
  calc
    _ ≤ 11 + 256 * factors * (B + 1) ^ 3 :=
      (selector_product_bounds_polynomial hN hCap hMask hDegree).2.2
    _ ≤ 11 + 256 * B * (2 * B) ^ 3 := by
      gcongr; omega
    _ = 11 + 2048 * B ^ 4 := by ring
    _ ≤ _ := by omega

/-- A common bound on the dimensions and the standalone generator cost
controls local time and the number of invocations of the parent provider. -/
theorem recursive_selector_step_time_polynomial
    {j jStar N cap setup factorSetup terms header B : ℕ} (hj : jStar ≤ j) (hB : 1 ≤ B)
    (hN : N ≤ B) (hCap : cap ≤ B) (hMask : maskLength N cap ≤ B)
    (hSmallMask : maskLength N (2 ^ jStar) ≤ B) (hFactors : 2 ^ jStar ≤ B)
    (hLimit : lagrangeQueryCap (j - jStar) + 1 ≤ B) (hWidth : lagrangeWidth j ≤ B)
    (hChildWidth : lagrangeWidth (j - jStar) ≤ B) (hCutWidth : lagrangeWidth jStar ≤ B)
    (hDegree : stageFieldDegree j ≤ B) (hCutDegree : stageFieldDegree jStar ≤ B)
    (hGen : entryGeneratorCost jStar (j - jStar) ≤ B)
    (hSetup : setup ≤ B) (hFactorSetup : factorSetup ≤ B) (hTerms : terms ≤ B) (hHeader : header ≤ B) :
    recursiveSelectorStepTime j jStar N cap setup factorSetup terms header 0 ≤ 5000 * B ^ 7 ∧
      recursiveSelectorParentCalls j jStar N terms ≤ B ^ 5 := by
  have hPow {a b : ℕ} (h : a ≤ b) : B ^ a ≤ B ^ b := pow_le_pow_right₀ hB h
  have h12 : B ≤ B ^ 2 := by simpa only [pow_one] using hPow (show 1 ≤ 2 by decide)
  have h13 : B ≤ B ^ 3 := by simpa only [pow_one] using hPow (show 1 ≤ 3 by decide)
  have h23 : B ^ 2 ≤ B ^ 3 := hPow (by decide)
  have h15 : B ≤ B ^ 5 := by simpa only [pow_one] using hPow (show 1 ≤ 5 by decide)
  have h25 : B ^ 2 ≤ B ^ 5 := hPow (by decide)
  have h45 : B ^ 4 ≤ B ^ 5 := hPow (by decide)
  have h16 : B ≤ B ^ 6 := by simpa only [pow_one] using hPow (show 1 ≤ 6 by decide)
  have h26 : B ^ 2 ≤ B ^ 6 := hPow (by decide)
  have h17 : B ≤ B ^ 7 := by simpa only [pow_one] using hPow (show 1 ≤ 7 by decide)
  have h47 : B ^ 4 ≤ B ^ 7 := hPow (by decide)
  have hLimit' : lagrangeQueryCap (j - jStar) ≤ B := (Nat.le_succ _).trans hLimit
  let calls := (2 * j) ^ (j ^ 2 / 2)
  let branch := (j - jStar) + loweringCount jStar (j - jStar)
  obtain ⟨hCalls, hBranch⟩ := recursive_selector_parameter_bounds hj
  have hCallsB : calls ≤ B := hCalls.trans hGen
  have hBranchB : (branch + 1) * calls ≤ B := hBranch.trans hGen
  have hUnit : recursiveSelectorUnitTime j jStar header 0 ≤ 123 * B ^ 3 := by
    have hInstr : entryInstructionCost j ≤ 89 * B ^ 2 := by
      unfold entryInstructionCost
      calc
        _ ≤ B * (11 * B + 14) + 64 := by gcongr
        _ = 11 * B ^ 2 + 14 * B + 64 := by ring
        _ ≤ _ := by omega
    have hOracle : parentUnitOracleTime j (header + 3 + 0) ≤ 25 * B := by
      unfold parentUnitOracleTime
      omega
    unfold recursiveSelectorUnitTime summaryUnitPathTime
    rw [Nat.add_sub_of_le hj]
    change entryGeneratorCost jStar (j - jStar) +
      ((branch + 1) * calls * entryInstructionCost j + calls * parentUnitOracleTime j (header + 3 + 0) + 7)
      + 1 ≤ _
    calc
      _ ≤ B + (B * (89 * B ^ 2) + B * (25 * B) + 7) + 1 := by gcongr
      _ = 89 * B ^ 3 + 25 * B ^ 2 + B + 8 := by ring
      _ ≤ _ := by omega
  have hTerm : selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar header 0) + 2 ≤
      2300 * B ^ 5 := by
    have hProduct := recursive_selector_product_polynomial hB hN hFactors hSmallMask hFactors hCutDegree
    unfold selectorLinearTermCallTime selectorLinearFactorsTime summaryLinearRowTime
    calc
      _ ≤ 17 + (B * (B * (123 * B ^ 3 + 6) + 6 + 13) + 7 + 2059 * B ^ 4) + 2 := by gcongr
      _ = 123 * B ^ 5 + 2059 * B ^ 4 + 6 * B ^ 2 + 19 * B + 26 := by ring
      _ ≤ _ := by omega
  have hWriter : selectorRowWriterTime jStar (maskLength N (2 ^ jStar)) terms
      (selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar header 0) + 2) ≤ 2369 * B ^ 6 := by
    unfold selectorRowWriterTime
    calc
      _ ≤ 5 * B + B * (2300 * B ^ 5 + 9 * B + 8) + (11 * B + 14) * B + 14 := by gcongr
      _ = 2300 * B ^ 6 + 20 * B ^ 2 + 27 * B + 14 := by ring
      _ ≤ _ := by omega
  have hCompletion : verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) ≤ 131 * B := by
    unfold verifiedTerminalCompletionTime regionAssignmentsTime
    omega
  have hGenuine : factorSetup + verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
      (1 + (2 + selectorRowWriterTime jStar (maskLength N (2 ^ jStar)) terms
        (selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar header 0) + 2))) ≤ 2510 * B ^ 6 := by
    omega
  have hBranch : max (factorSetup + verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
      (1 + (2 + selectorRowWriterTime jStar (maskLength N (2 ^ jStar)) terms
        (selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar header 0) + 2))))
      (4 * maskLength N (2 ^ jStar) + 8) ≤ 2510 * B ^ 6 :=
    max_le hGenuine (by omega)
  have hProduct := recursive_selector_product_polynomial hB hN hCap hMask hLimit hCutDegree
  constructor
  · unfold recursiveSelectorStepTime nonrootTableProductTime selectedTableProductTime
      selectedFactorRowsBudget preparedSelectorProductTime
    dsimp only
    calc
      _ ≤ B + (14 * B + 7 + 4 + (B * (2510 * B ^ 6 + 2 + 13) + 8 + (16 + 2059 * B ^ 4))) := by
        gcongr
      _ = 2510 * B ^ 7 + 2059 * B ^ 4 + 30 * B + 35 := by ring
      _ ≤ _ := by omega
  · unfold recursiveSelectorParentCalls
    calc
      _ ≤ B * B * B * B * B := by gcongr
      _ = _ := by ring

private theorem recursive_selector_query_cap_le_two_pow (j : ℕ) : lagrangeQueryCap j ≤ 2 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · decide
  · have h := Nat.choose_lt_two_pow j 2 hj
    unfold lagrangeQueryCap
    omega

/-- A child table provider at depth `d + 1` charges both its local execution
and its parent calls to that depth's time budget. The setup arguments and
term count may be bounded individually in the same local envelope. -/
theorem recursive_selector_step_time_le_at_depth (hcounts : Statements.lem_depir_counts)
    {J jStar r d setup factorSetup terms header : ℕ} {C : ℝ}
    (hCut : 1 ≤ jStar) (hStage : r * jStar < J) (hDepth : d + 1 < r)
    (hSetup : (setup : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * (d + 1) + 3)))
    (hFactorSetup : (factorSetup : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * (d + 1) + 3)))
    (hTerms : (terms : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * (d + 1) + 3)))
    (hHeader : (header : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * (d + 1) + 3))) :
    let j := J - d * jStar
    let N := TreeBuild.targetLength J jStar (d + 1)
    let cap := TreeBuild.selectorDegree jStar (d + 1) * lagrangeQueryCap (j - jStar)
    let M := max (max C 18) ((2 : ℝ) ^ ((jStar + 1) * r + 1))
    let budget := (2 : ℝ) ^ ((41 + 7 * M) * (J : ℝ) ^ (2 * (d + 1) + 3))
    (recursiveSelectorStepTime j jStar N cap setup factorSetup terms header 0 : ℝ) ≤ budget ∧
      (recursiveSelectorParentCalls j jStar N terms : ℝ) ≤ budget := by
  let j := J - d * jStar
  let child := j - jStar
  let N := TreeBuild.targetLength J jStar (d + 1)
  let S := TreeBuild.targetLength J jStar (d + 2)
  let cap := TreeBuild.selectorDegree jStar (d + 1) * lagrangeQueryCap child
  let gen := entryGeneratorCost jStar (j - jStar)
  let B := setup + factorSetup + terms + header + 4 * (S + 1) + gen + 2
  let A := (2 : ℝ) ^ ((jStar + 1) * r + 1)
  let M := max (max C 18) A
  let P := (J : ℝ) ^ (2 * (d + 1) + 3)
  let E := (2 : ℝ) ^ (M * P)
  have hdCut : (d + 1) * jStar < J :=
    (Nat.mul_le_mul_right _ hDepth.le).trans_lt hStage
  have hj : jStar ≤ j := by dsimp only [j]; rw [Nat.add_mul] at hdCut; omega
  have hjJ : j ≤ J := Nat.sub_le _ _
  have hJ : 1 ≤ J := by omega
  have hEqChild : child = J - (d + 1) * jStar := by
    dsimp only [child, j]
    rw [Nat.add_mul, Nat.one_mul, Nat.sub_sub]
  have hStageWidth (i : ℕ) (hi : i ≤ J) : lagrangeWidth i ≤ S := by
    have hw : lagrangeWidth i ≤ lagrangeWidth J := by
      unfold lagrangeWidth
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hi)) _
    exact hw.trans (target_length_mono J jStar (Nat.zero_le (d + 2)))
  have hTopPower : 2 ^ J ≤ S := by
    have h := hStageWidth J le_rfl
    unfold lagrangeWidth at h
    rw [pow_succ] at h
    have hPos : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    omega
  have hN : N ≤ S := target_length_mono J jStar (Nat.le_succ (d + 1))
  have hFullMask : maskLength N cap = S := by
    dsimp only [N, cap, S, TreeBuild.targetLength]
    rw [hEqChild]
  have hCutCap : 2 ^ jStar ≤ cap := by
    have hLimit : 1 ≤ lagrangeQueryCap child := Nat.le_add_right ..
    unfold cap TreeBuild.selectorDegree
    rw [ite_eq_right (by omega : d + 1 ≠ 0)]
    simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ jStar) hLimit
  have hSmallMask : maskLength N (2 ^ jStar) ≤ S := by
    rw [← hFullMask]
    unfold maskLength
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (Nat.succ_le_succ (min_le_min_left N hCutCap))
    · exact fun _ _ _ => Nat.zero_le _
  have hCap : cap ≤ S := by
    have hc := recursive_selector_query_cap_le_two_pow child
    have hExp : jStar + child ≤ J := by dsimp only [child]; omega
    calc
      cap ≤ 2 ^ jStar * 2 ^ child := Nat.mul_le_mul (TreeBuild.selectorDegree_le ..) hc
      _ = 2 ^ (jStar + child) := (pow_add ..).symm
      _ ≤ 2 ^ J := Nat.pow_le_pow_right two_pos hExp
      _ ≤ S := hTopPower
  have hLimit : lagrangeQueryCap child ≤ S :=
    (recursive_selector_query_cap_le_two_pow child).trans
      ((Nat.pow_le_pow_right two_pos ((Nat.sub_le j jStar).trans hjJ)).trans hTopPower)
  have hDegree (i : ℕ) (hi : i ≤ J) : stageFieldDegree i ≤ 4 * (S + 1) := by
    have hiS : i ≤ S := hi.trans (Nat.lt_two_pow_self.le.trans hTopPower)
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hiS)
  have hBig : 4 * (S + 1) ≤ B := by dsimp only [B]; omega
  have hSB : S ≤ B := by omega
  have hChild : child ≤ J := (Nat.sub_le j jStar).trans hjJ
  obtain ⟨hTime, hCalls⟩ := recursive_selector_step_time_polynomial
    (j := j) (jStar := jStar) (cap := cap) (N := N) (setup := setup) (factorSetup := factorSetup)
    (terms := terms) (header := header) (B := B) hj (by dsimp only [B]; omega)
    (hN.trans hSB) (hCap.trans hSB) (hFullMask.le.trans hSB) (hSmallMask.trans hSB)
    ((Nat.pow_le_pow_right two_pos (hj.trans hjJ)).trans (hTopPower.trans hSB))
    (by change lagrangeQueryCap child + 1 ≤ B; omega)
    ((hStageWidth j hjJ).trans hSB) ((hStageWidth child hChild).trans hSB)
    ((hStageWidth jStar (hj.trans hjJ)).trans hSB)
    ((hDegree j hjJ).trans hBig) ((hDegree jStar (hj.trans hjJ)).trans hBig)
    (by change gen ≤ B; dsimp only [B]; omega)
    (by dsimp only [B]; omega) (by dsimp only [B]; omega) (by dsimp only [B]; omega) (by dsimp only [B]; omega)
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hC : C ≤ M := (le_max_left C 18).trans (le_max_left ..)
  have hM18 : 18 ≤ M := (le_max_right C 18).trans (le_max_left ..)
  have hM₀ : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 18).trans hM18
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hM₀ hP₀)
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hCommon : (2 : ℝ) ^ (C * P) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hC hP₀)
  have hS : (S : ℝ) ≤ E := by
    have hCount := ((hcounts J jStar r hCut hStage).1 (d + 2) (by omega)).1
    have hLen : (S : ℝ) ≤ (depirLevelBounds J jStar (d + 2)).targetLength := by
      exact_mod_cast (TreeBuild.level_lengths_le J jStar (d + 2)).1
    have hA : (2 : ℝ) ^ ((jStar + 1) * (d + 2) + 1) ≤ A :=
      pow_le_pow_right₀ one_le_two (by gcongr; omega)
    apply hLen.trans
    apply (le_add_of_nonneg_left zero_le_one).trans
    apply (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).1
    apply hCount.trans
    rw [show 2 * (d + 2) + 1 = 2 * (d + 1) + 3 by omega]
    exact mul_le_mul_of_nonneg_right (hA.trans (le_max_right ..)) hP₀
  have hGen : (gen : ℝ) ≤ E := by
    have hg : gen ≤ 2 ^ (18 * j ^ 3) :=
      TwoServers.twoSummary_generator_cost_le (hCut.trans hj) hj
    have hgR : (gen : ℝ) ≤ (2 : ℝ) ^ (18 * j ^ 3 : ℕ) := by exact_mod_cast hg
    refine hgR.trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    push_cast
    have hjR : (j : ℝ) ≤ J := by exact_mod_cast hjJ
    have hCube : (j : ℝ) ^ 3 ≤ P := (pow_le_pow_left₀ (Nat.cast_nonneg _) hjR 3).trans
      (pow_le_pow_right₀ hJR (by omega))
    exact (mul_le_mul_of_nonneg_left hCube (by positivity)).trans
      (mul_le_mul_of_nonneg_right hM18 hP₀)
  have hBR : (B : ℝ) ≤ 16 * E := by
    dsimp only [B]
    push_cast
    linarith only [hSetup.trans hCommon, hFactorSetup.trans hCommon, hTerms.trans hCommon,
      hHeader.trans hCommon, hS, hGen, hE]
  have hBudget : 5000 * (B : ℝ) ^ 7 ≤ (2 : ℝ) ^ ((41 + 7 * M) * P) := by
    have hEPow : E ^ 7 = (2 : ℝ) ^ (7 * (M * P)) := by
      dsimp only [E]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      ring_nf
    have hFactor : 5000 * (16 : ℝ) ^ 7 ≤ (2 : ℝ) ^ (41 * P) := by
      calc
        _ ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          norm_num
          linarith only [hP]
    calc
      _ ≤ 5000 * (16 * E) ^ 7 := by gcongr
      _ = (5000 * (16 : ℝ) ^ 7) * E ^ 7 := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ (41 * P) * E ^ 7 := mul_le_mul_of_nonneg_right hFactor (pow_nonneg hE₀ _)
      _ = _ := by rw [hEPow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  change (recursiveSelectorStepTime j jStar N cap setup factorSetup terms header 0 : ℝ) ≤ _ ∧
    (recursiveSelectorParentCalls j jStar N terms : ℝ) ≤ _
  constructor
  · exact (show (recursiveSelectorStepTime j jStar N cap setup factorSetup terms header 0 : ℝ) ≤
      5000 * (B : ℝ) ^ 7 by exact_mod_cast hTime).trans hBudget
  · have hPos : 1 ≤ B := by dsimp only [B]; omega
    have hCalls' : recursiveSelectorParentCalls j jStar N terms ≤ 5000 * B ^ 7 :=
      hCalls.trans ((pow_le_pow_right₀ hPos (by decide : 5 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by decide)))
    exact (show (recursiveSelectorParentCalls j jStar N terms : ℝ) ≤ 5000 * (B : ℝ) ^ 7 by
      exact_mod_cast hCalls').trans hBudget

/-- The root budget and the local native step bounds control the table
provider at every internal depth. The supplied setup costs and matching
term counts are indexed by the child depth. -/
theorem recursive_selector_provider_time_le (hcounts : Statements.lem_depir_counts)
    {J jStar r : ℕ} {C : ℝ} (hCut : 1 ≤ jStar) (hStage : r * jStar < J)
    {time setup factorSetup terms header : ℕ → ℕ}
    (hRoot : (time 0 : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ 3))
    (hStep : ∀ d, d + 1 < r →
      let j := J - d * jStar
      let N := TreeBuild.targetLength J jStar (d + 1)
      let cap := TreeBuild.selectorDegree jStar (d + 1) * lagrangeQueryCap (j - jStar)
      time (d + 1) ≤ recursiveSelectorStepTime j jStar N cap (setup (d + 1)) (factorSetup (d + 1))
        (terms (d + 1)) (header (d + 1)) (time d))
    (hLocal : ∀ depth < r,
      let budget := (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * depth + 3))
      (setup depth : ℝ) ≤ budget ∧ (factorSetup depth : ℝ) ≤ budget ∧
        (terms depth : ℝ) ≤ budget ∧ (header depth : ℝ) ≤ budget) :
    let M := max (max C 18) ((2 : ℝ) ^ ((jStar + 1) * r + 1))
    let D := 41 + 7 * M
    ∀ depth < r, (time depth : ℝ) ≤
      (2 : ℝ) ^ (((D + 1) * ((r - 1 : ℕ) + 1 : ℝ)) * (J : ℝ) ^ (2 * depth + 3)) := by
  let M := max (max C 18) ((2 : ℝ) ^ ((jStar + 1) * r + 1))
  let D := 41 + 7 * M
  let stage (depth : ℕ) := J - (depth - 1) * jStar
  let len (depth : ℕ) := TreeBuild.targetLength J jStar depth
  let cap (depth : ℕ) := TreeBuild.selectorDegree jStar depth * lagrangeQueryCap (stage depth - jStar)
  let work (depth : ℕ) := recursiveSelectorStepTime (stage depth) jStar (len depth) (cap depth)
    (setup depth) (factorSetup depth) (terms depth) (header depth) 0
  let calls (depth : ℕ) := recursiveSelectorParentCalls (stage depth) jStar (len depth) (terms depth)
  have hCM : C ≤ M := (le_max_left C 18).trans (le_max_left ..)
  have h18M : 18 ≤ M := (le_max_right C 18).trans (le_max_left ..)
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  have hRoot' : (time 0 : ℝ) ≤ (2 : ℝ) ^ (D * (J : ℝ) ^ 3) :=
    hRoot.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (by positivity)))
  have hRec : ∀ d < r - 1, time (d + 1) ≤ work (d + 1) + calls (d + 1) * time d := by
    intro d hd
    have hChild : d + 1 < r := by omega
    have hCutDepth : (d + 1) * jStar < J :=
      (Nat.mul_le_mul_right _ hChild.le).trans_lt hStage
    have hj : jStar ≤ J - d * jStar := by rw [Nat.add_mul, Nat.one_mul] at hCutDepth; omega
    simpa only [work, calls, stage, len, cap, Nat.add_sub_cancel] using
      (hStep d hChild).trans (recursive_selector_step_time_affine hj)
  have hBounds : ∀ d < r - 1,
      (work (d + 1) : ℝ) ≤ (2 : ℝ) ^ (D * (J : ℝ) ^ (2 * (d + 1) + 3)) ∧
      (calls (d + 1) : ℝ) ≤ (2 : ℝ) ^ (D * (J : ℝ) ^ (2 * (d + 1) + 3)) := by
    intro d hd
    have hChild : d + 1 < r := by omega
    obtain ⟨hs, hf, ht, hh⟩ := hLocal (d + 1) hChild
    simpa only [work, calls, stage, len, cap, Nat.add_sub_cancel, D, M] using
      recursive_selector_step_time_le_at_depth hcounts hCut hStage hChild hs hf ht hh
  dsimp only
  intro depth hDepth
  exact selector_recursion_time_le (r := r - 1) (by omega) hD hRoot' hRec
    (fun d hd => (hBounds d hd).1) (fun d hd => (hBounds d hd).2) depth (by omega)

/-- With a fixed cutoff, the number of matching terms in any genuine factor
is uniformly bounded by a fixed coefficient in the level budget. -/
theorem terminal_matching_term_count_le_at_depth {J jStar level : ℕ}
    (hJ : 1 ≤ J) (answer : Finset (Fin (lagrangeWidth jStar))) :
    (terminalMatchingTermCount jStar answer : ℝ) ≤
      (2 : ℝ) ^ (((lagrangeTower jStar).terms.card : ℝ) * (J : ℝ) ^ (2 * level + 3)) := by
  have hTerm := terminal_matching_term_count_le jStar answer
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : (1 : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) := one_le_pow₀ hJ'
  let K := (lagrangeTower jStar).terms.card
  change (terminalMatchingTermCount jStar answer : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) * (J : ℝ) ^ (2 * level + 3))
  calc
    _ ≤ (2 : ℝ) ^ (K : ℕ) := by exact_mod_cast hTerm.trans Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_mul_of_one_le_right (Nat.cast_nonneg _) hP)

/-- The online terminal offset scan, stored read, and padding guard take a
fixed additional amount in the coefficient of the leaf time exponent. -/
theorem online_leaf_callback_time_le {J j jStar level Tprep : ℕ} (C : ℝ)
    (hJ : 1 ≤ J) (hj : j ≤ J)
    (hTime : (Tprep : ℝ) ≤ (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * level + 3))) :
    ((Tprep + (8 * truncationBlocks j jStar + 17) + 5 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((max C 1 + 5) * (J : ℝ) ^ (2 * level + 3)) := by
  let P := (J : ℝ) ^ (2 * level + 3)
  let M := max C 1
  let E := (2 : ℝ) ^ (M * P)
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hM : 1 ≤ M := le_max_right _ _
  have hMP : P ≤ M * P := le_mul_of_one_le_left hP₀ hM
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (zero_le_one.trans (hP.trans hMP))
  have hJP : (J : ℝ) ≤ P := by
    exact (pow_one (J : ℝ)).symm.le.trans
      (pow_le_pow_right₀ hJR (show 1 ≤ 2 * level + 3 by omega))
  have hBlocks : (truncationBlocks j jStar : ℝ) ≤ E := by
    unfold truncationBlocks
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have hDepth : ((j - jStar : ℕ) : ℝ) ≤ J := by exact_mod_cast (Nat.sub_le j jStar).trans hj
    exact hDepth.trans (hJP.trans hMP)
  have hPrepare : (Tprep : ℝ) ≤ E := hTime.trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (le_max_left _ _) hP₀))
  have hFactor : (32 : ℝ) ≤ (2 : ℝ) ^ (5 * P) := by
    calc
      32 = (2 : ℝ) ^ (5 : ℝ) := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hP])
  change _ ≤ (2 : ℝ) ^ ((M + 5) * P)
  calc
    _ ≤ 32 * E := by push_cast; linarith only [hBlocks, hPrepare, hE]
    _ ≤ (2 : ℝ) ^ (5 * P) * E := mul_le_mul_of_nonneg_right hFactor (zero_le_one.trans hE)
    _ = _ := by rw [add_mul, Real.rpow_add (by norm_num : 0 < (2 : ℝ))]; dsimp [E]; ring

end DesignPIR.Lib.TreeServers
