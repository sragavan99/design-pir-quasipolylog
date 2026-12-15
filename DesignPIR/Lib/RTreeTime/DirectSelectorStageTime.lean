import DesignPIR.Lib.RTreeTime.DirectFinalSummaryTime
import DesignPIR.Lib.RTreeTime.DirectSelectorStageFactor
import DesignPIR.Lib.RTreeTime.DirectSelectorStagePrepare
import DesignPIR.Lib.TreeServers.CanonicalSelectorStageBounds
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

/-! Uniform time bounds for the native selector stage recurrence. -/

namespace DesignPIR.Lib.RTreeTime

open RamKit Summaries SummariesAlt TreeBuild TreeClient TreeServers TwoServers

open private selector_query_cap_le_two_pow selectorProductStageTime
  from DesignPIR.Lib.TreeServers.SelectorProductBounds

open private stageSetupCoefficient stage_setup_time_le_slot stage_slot_exp_bound
  from DesignPIR.Lib.TreeServers.CanonicalSelectorStageBounds

open private leaf_stage_budget_const leaf_stage_budget_of_cube leaf_stage_budget_mono
  from DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime

set_option autoImplicit false

private noncomputable def selectorStageGeometryCoefficient (jStar depth : ℕ) : ℝ :=
  21 + 4 * (2 : ℝ) ^ ((jStar + 1) * depth + 1)

set_option maxHeartbeats 400000 in
/-- Widening the root selector adds at most one to the exponent coefficient. -/
theorem wide_canonical_root_selector_time_le_exp (hcounts : Legacy.Statements.lem_depir_counts)
    {n jStar maxDepth : ℕ} (hStar : 1 ≤ jStar) (hDepth : 0 < maxDepth)
    (hStage : maxDepth * jStar < firstTreeStage n) :
    (wideCanonicalRootSelectorTime n jStar : ℝ) ≤
      (2 : ℝ) ^ ((24 + 4 * (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)) * (firstTreeStage n : ℝ) ^ 3) := by
  let J := firstTreeStage n
  let A := (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)
  have hCut : jStar ≤ J := by
    simpa only [one_mul] using (Nat.mul_le_mul_right jStar (show 1 ≤ maxDepth from hDepth)).trans hStage.le
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast hStar.trans hCut
  have hP : 1 ≤ (J : ℝ) ^ 3 := one_le_pow₀ hJ
  have hRoot : (canonicalRootSelectorTime n jStar : ℝ) ≤ (2 : ℝ) ^ ((23 + 4 * A) * (J : ℝ) ^ 3) := by
    simpa only [Nat.mul_zero, Nat.zero_add] using
      canonical_root_selector_time_le_at_depth (n := n) (j := jStar) (depth := 0) hcounts hStar hStage hDepth hCut
  calc
    _ ≤ 2 * (canonicalRootSelectorTime n jStar : ℝ) := by
      exact_mod_cast wide_canonical_root_selector_time_le n jStar
    _ ≤ 2 * (2 : ℝ) ^ ((23 + 4 * A) * (J : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hRoot (by norm_num)
    _ = (2 : ℝ) ^ (1 + (23 + 4 * A) * (J : ℝ) ^ 3) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
      change 1 + (23 + 4 * A) * (J : ℝ) ^ 3 ≤ (24 + 4 * A) * (J : ℝ) ^ 3
      linarith only [hP])

/-- The native scan and product, with one separately charged call per selected row. -/
theorem direct_selector_stage_succ_time_le (hcounts : Legacy.Statements.lem_depir_counts)
    {n J jStar maxDepth d : ℕ} {prepTime rowTime : ℕ → ℕ} {Cprep Crow : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hd : d + 1 < maxDepth)
    (hPrep : (prepTime d : ℝ) ≤ (2 : ℝ) ^ (Cprep * (J : ℝ) ^ (2 * (d + 1) + 3)))
    (hRow : (rowTime d : ℝ) ≤ (2 : ℝ) ^ (Crow * (J : ℝ) ^ (2 * (d + 1) + 3))) :
    let G := 21 + 4 * (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)
    (directSelectorStageTime n J jStar prepTime rowTime (d + 1) : ℝ) ≤
      (2 : ℝ) ^ ((max (max Cprep Crow) G + G + 7) * (J : ℝ) ^ (2 * (d + 1) + 3)) := by
  let j := J - (d + 1) * jStar
  let width := lagrangeWidth j
  let limit := lagrangeQueryCap j
  let N := targetLength J jStar (d + 1)
  let cap := selectorDegree jStar (d + 1) * limit
  let S := targetLength J jStar (d + 2)
  let A := (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1)
  let G := selectorStageGeometryCoefficient jStar maxDepth
  let P := (J : ℝ) ^ (2 * (d + 1) + 3)
  let M := max (max Cprep Crow) G
  let E := (2 : ℝ) ^ (G * P)
  let F := (2 : ℝ) ^ (M * P)
  change (directSelectorStageTime n J jStar prepTime rowTime (d + 1) : ℝ) ≤
    (2 : ℝ) ^ ((M + G + 7) * P)
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hP : 1 ≤ P := one_le_pow₀ hJ
  have hG : 0 ≤ G := by dsimp only [G, selectorStageGeometryCoefficient]; positivity
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hG (zero_le_one.trans hP))
  have hMono {C D : ℝ} (hCD : C ≤ D) : (2 : ℝ) ^ (C * P) ≤ (2 : ℝ) ^ (D * P) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hCD (zero_le_one.trans hP))
  have hEF : E ≤ F := hMono (le_max_right ..)
  have hF : 1 ≤ F := hE.trans hEF
  have hPrep' : (prepTime d : ℝ) ≤ F := hPrep.trans (hMono ((le_max_left ..).trans (le_max_left ..)))
  have hRow' : (rowTime d : ℝ) ≤ F := hRow.trans (hMono ((le_max_right ..).trans (le_max_left ..)))
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hSizeCoeff : A ≤ G := by dsimp only [G, selectorStageGeometryCoefficient]; change A ≤ 21 + 4 * A; linarith
  have hS : (S : ℝ) ≤ E :=
    (canonical_leaf_target_length_stage_bound hcounts hStar hStage hd).trans (hMono hSizeCoeff)
  have hj : j ≤ J := Nat.sub_le ..
  have hTop : lagrangeWidth J ≤ S := target_length_mono J jStar (Nat.zero_le _)
  have hWidth : width ≤ S := by
    apply le_trans _ hTop
    unfold width lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hj)) _
  have hLimit : limit ≤ S := by
    apply (selector_query_cap_le_two_pow j).trans (le_trans _ hTop)
    unfold lagrangeWidth
    rw [pow_succ]
    have hPow := Nat.pow_le_pow_right two_pos hj
    have hPos : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    omega
  have hCut : jStar ≤ j := by
    have hh := (Nat.mul_le_mul_right jStar (show d + 2 ≤ maxDepth by omega)).trans_lt hStage
    rw [show d + 2 = d + 1 + 1 by omega, Nat.add_mul, Nat.one_mul] at hh
    dsimp only [j]
    omega
  have hProduct : (selectorProductTimeBound N cap (limit + 1) (stageFieldDegree jStar) : ℝ) ≤ E := by
    have hNat : selectorProductTimeBound N cap (limit + 1) (stageFieldDegree jStar) ≤
        selectorProductTimeBound N cap (limit + 1) (stageFieldDegree j) := by
      unfold selectorProductTimeBound selectorProductStageTime stageFieldDegree
      gcongr
    have hReal : (selectorProductTimeBound N cap (limit + 1) (stageFieldDegree jStar) : ℝ) ≤
        (selectorProductTimeBound N cap (limit + 1) (stageFieldDegree j) : ℝ) := by exact_mod_cast hNat
    exact hReal.trans (selector_product_time_le_at_depth hcounts hStar hStage hd le_rfl)
  have hWidth' : (width : ℝ) ≤ E := (Nat.cast_le.mpr hWidth).trans hS
  have hLimit' : (limit : ℝ) ≤ E := (Nat.cast_le.mpr hLimit).trans hS
  have hRows : (limit : ℝ) * ((rowTime d : ℝ) + 13) ≤ 14 * (E * F) := by
    calc
      _ ≤ E * (14 * F) := mul_le_mul hLimit' (by linarith only [hRow', hF]) (by positivity)
        (zero_le_one.trans hE)
      _ = _ := by ring
  have hEF₁ : E ≤ E * F := le_mul_of_one_le_right (zero_le_one.trans hE) hF
  have hEF₂ : F ≤ E * F := le_mul_of_one_le_left (zero_le_one.trans hF) hE
  have hTime : (directSelectorStageTime n J jStar prepTime rowTime (d + 1) : ℝ) ≤ 128 * (E * F) := by
    change ((prepTime d + nonrootTableProductTime width N cap limit (rowTime d) (stageFieldDegree jStar) : ℕ) : ℝ) ≤ _
    unfold nonrootTableProductTime selectedTableProductTime selectedFactorRowsBudget preparedSelectorProductTime
    push_cast
    linarith only [hPrep', hWidth', hRows, hProduct, hEF₁, hEF₂, hE]
  refine hTime.trans ?_
  calc
    128 * (E * F) = (2 : ℝ) ^ (7 + (G * P + M * P)) := by
      dsimp only [E, F]
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith only [hP])

/-- A fixed cutoff, depth bound, and local coefficients give a single provider coefficient. -/
noncomputable def directSelectorStageTimeCoefficient (jStar maxDepth : ℕ) (Cprep Cfactor : ℝ) : ℝ :=
  let G := selectorStageGeometryCoefficient jStar maxDepth
  (max (max Cprep Cfactor) G + G + 8) * maxDepth

set_option maxHeartbeats 600000 in
/-- A factor row may make repeated parent calls. Its exponential allowance is
charged against one plus the parent cost, and the coefficient grows linearly in depth. -/
theorem direct_selector_stage_time_le (hcounts : Legacy.Statements.lem_depir_counts)
    {n jStar maxDepth : ℕ} {prepTime rowTime : ℕ → ℕ} {Cprep Cfactor : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < firstTreeStage n)
    (hPrep : ∀ d, d + 1 < maxDepth → (prepTime d : ℝ) ≤
      (2 : ℝ) ^ (Cprep * (firstTreeStage n : ℝ) ^ (2 * (d + 1) + 3)))
    (hFactor : ∀ d, d + 1 < maxDepth → (rowTime d : ℝ) ≤
      (2 : ℝ) ^ (Cfactor * (firstTreeStage n : ℝ) ^ (2 * (d + 1) + 3)) *
        ((directSelectorStageTime n (firstTreeStage n) jStar prepTime rowTime d : ℝ) + 1)) :
    ∀ level < maxDepth, (directSelectorStageTime n (firstTreeStage n) jStar prepTime rowTime level : ℝ) ≤
      (2 : ℝ) ^ (directSelectorStageTimeCoefficient jStar maxDepth Cprep Cfactor *
        (firstTreeStage n : ℝ) ^ (2 * level + 3)) := by
  let J := firstTreeStage n
  let G := selectorStageGeometryCoefficient jStar maxDepth
  let M := max (max Cprep Cfactor) G
  let K := M + G + 8
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hG : 0 ≤ G := by dsimp only [G, selectorStageGeometryCoefficient]; positivity
  have hGM : G ≤ M := le_max_right ..
  have hMprep : Cprep ≤ M := (le_max_left ..).trans (le_max_left ..)
  have hMfactor : Cfactor ≤ M := (le_max_right ..).trans (le_max_left ..)
  have hK : 0 ≤ K := by dsimp only [K]; linarith only [hG, hGM]
  have hTime (level : ℕ) (hLevel : level < maxDepth) :
      (directSelectorStageTime n J jStar prepTime rowTime level : ℝ) ≤
        (2 : ℝ) ^ (K * ((level : ℝ) + 1) * (J : ℝ) ^ (2 * level + 3)) := by
    induction level with
    | zero =>
      simp only [directSelectorStageTime, Nat.cast_zero, zero_add, mul_one, mul_zero]
      apply (wide_canonical_root_selector_time_le_exp hcounts hStar hLevel hStage).trans
      apply Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hRootCoeff : 24 + 4 * (2 : ℝ) ^ ((jStar + 1) * maxDepth + 1) = G + 3 := by
        dsimp only [G, selectorStageGeometryCoefficient]
        ring
      rw [hRootCoeff]
      dsimp only [K]
      linarith only [hG, hGM]
    | succ d ih =>
      let P := (J : ℝ) ^ (2 * (d + 1) + 3)
      let D := K * ((d : ℝ) + 1)
      let R := Cfactor + D + 1
      have hD : 0 ≤ D := mul_nonneg hK (by positivity)
      have hP : 1 ≤ P := one_le_pow₀ hJ
      have hDP : 0 ≤ D * P := mul_nonneg hD (zero_le_one.trans hP)
      have hParent : (directSelectorStageTime n J jStar prepTime rowTime d : ℝ) ≤ (2 : ℝ) ^ (D * P) :=
        (ih (Nat.lt_of_succ_lt hLevel)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by omega)) hD))
      have hParent' : (directSelectorStageTime n J jStar prepTime rowTime d : ℝ) + 1 ≤
          2 * (2 : ℝ) ^ (D * P) := by
        have h := Real.one_le_rpow one_le_two hDP
        linarith only [hParent, h]
      have hRow : (rowTime d : ℝ) ≤ (2 : ℝ) ^ (R * P) := by
        calc
          _ ≤ (2 : ℝ) ^ (Cfactor * P) * (2 * (2 : ℝ) ^ (D * P)) :=
            (hFactor d hLevel).trans (mul_le_mul_of_nonneg_left hParent' (by positivity))
          _ = (2 : ℝ) ^ (Cfactor * P + (1 + D * P)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp only [R]; nlinarith only [hP])
      have hCoeff : max (max Cprep R) G ≤ M + D + 1 := by
        apply max_le (max_le ?_ ?_) ?_
        · linarith only [hMprep, hD]
        · dsimp only [R]; linarith only [hMfactor]
        · linarith only [hGM, hD]
      apply (direct_selector_stage_succ_time_le hcounts hStar hStage hLevel (hPrep d hLevel) hRow).trans
      apply Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hP))
      change max (max Cprep R) G + G + 7 ≤ K * ((↑(d + 1) : ℝ) + 1)
      calc
        _ ≤ (M + D + 1) + G + 7 := by linarith only [hCoeff]
        _ = _ := by dsimp only [D, K]; push_cast; ring
  intro level hLevel
  apply (hTime level hLevel).trans
  apply Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply mul_le_mul_of_nonneg_left _ hK
  exact_mod_cast (Nat.succ_le_of_lt hLevel)

/-- The direct prelude and term setup fit the legacy cost for one full selector setup. -/
theorem direct_selector_stage_prelude_term_time_le (J jStar d : ℕ) :
    directSelectorStagePreludeTime J jStar d +
      directSelectorFactorTermPrepareTime jStar (J - (d + 1) * jStar) ≤
        canonicalSelectorChildPrepareTime J jStar d := by
  unfold directSelectorStagePreludeTime directSelectorFactorTermPrepareTime
    canonicalSelectorChildPrepareTime canonicalNonrootRowSetupTime canonicalSelectorTermSetupTime
  rw [Nat.add_mul, Nat.one_mul, Nat.sub_sub]
  omega

/-- Fixed setup overhead fits the successor stage envelope even when both the
direct prelude and a separate canonical layout prefix are charged. -/
noncomputable def directSelectorStagePrepTimeCoefficient (jStar maxDepth extra : ℕ) : ℕ :=
  2 * stageSetupCoefficient jStar maxDepth + extra + 64

theorem direct_selector_stage_prep_time_le
    {J jStar maxDepth d prepTime extra : ℕ} (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J)
    (hd : d + 1 < maxDepth) (hPrep : prepTime ≤ 2 * canonicalSelectorChildPrepareTime J jStar d + extra) :
    (prepTime : ℝ) ≤ (2 : ℝ) ^ ((directSelectorStagePrepTimeCoefficient jStar maxDepth extra : ℝ) *
      (J : ℝ) ^ (2 * (d + 1) + 3)) := by
  let K := stageSetupCoefficient jStar maxDepth
  let S := twoSummarySlotWords J
  have hJ : 1 ≤ J := by omega
  have hS : 1 ≤ S := Nat.one_le_two_pow
  have hSetup : canonicalSelectorChildPrepareTime J jStar d ≤ K * S := stage_setup_time_le_slot hJ hStar hStage hd
  have hTime : prepTime ≤ (2 * K + extra) * S := by
    apply hPrep.trans
    rw [Nat.add_mul, Nat.mul_assoc]
    gcongr
    exact Nat.le_mul_of_pos_right extra hS
  exact (Nat.cast_le.mpr hTime).trans (stage_slot_exp_bound hJ)

/-- The legacy header allowance pays for a direct generator and the wider oracle guard. -/
private def directStageFactorBudgetHeader (j genTime : ℕ) : ℕ :=
  genTime + 4 * lagrangeWidth j + 4

private theorem direct_stage_factor_row_le_recursive_step {j jStar d N cap genTime parentCost : ℕ}
    (hj : jStar ≤ j) (hJ : 1 ≤ j) :
    directStageFactorRowTime j jStar d N genTime parentCost ≤
      recursiveSelectorStepTime j jStar N cap 0 (directStageFactorCompleteTime j jStar d + 1)
        (lagrangeTower jStar).terms.card (directStageFactorBudgetHeader j genTime) parentCost := by
  let h := directStageFactorBudgetHeader j genTime
  let directOracle := directParentUnitOracleTime j (directSelectorParentCallTime d parentCost)
  let priorOracle := parentUnitOracleTime j (h + 3 + parentCost)
  let calls := (2 * j) ^ (j ^ 2 / 2)
  have hCopy : (if d = 0 then 5 else 3) ≤ 5 := by split <;> decide
  have hOracle : directOracle + genTime ≤ priorOracle := by
    dsimp only [directOracle, priorOracle, h, directStageFactorBudgetHeader,
      directParentUnitOracleTime, directSelectorParentCallTime, parentUnitOracleTime]
    omega
  have hCalls : 0 < calls := pow_pos (Nat.mul_pos (by decide) hJ) _
  have hOracleCalls : genTime + calls * directOracle ≤ calls * priorOracle := by
    calc
      _ ≤ calls * genTime + calls * directOracle :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left genTime hCalls) _
      _ = calls * (directOracle + genTime) := by rw [Nat.mul_add, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hOracle
  have hUnit : directSelectorUnitTime j jStar genTime directOracle ≤ recursiveSelectorUnitTime j jStar h parentCost := by
    unfold directSelectorUnitTime recursiveSelectorUnitTime summaryUnitPathTime
    rw [Nat.add_sub_of_le hj]
    change genTime + (2 + (_ + calls * directOracle + 6)) ≤
      entryGeneratorCost jStar (j - jStar) + (_ + calls * priorOracle + 7) + 1
    omega
  let termCost := selectorLinearTermCallTime jStar N (recursiveSelectorUnitTime j jStar h parentCost) + 2
  have hTerm : directStageFactorTermTime j jStar d N genTime parentCost ≤ termCost := by
    unfold directStageFactorTermTime termCost selectorLinearTermCallTime selectorLinearFactorsTime summaryLinearRowTime
    gcongr
  let C := maskLength N (2 ^ jStar)
  let terms := (lagrangeTower jStar).terms.card
  let genuine := directStageFactorCompleteTime j jStar d + 1 +
    verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
    (1 + (2 + selectorRowWriterTime jStar C terms termCost))
  let row := max genuine (4 * C + 8) + 2
  have hWriter : selectorRowWriterTime jStar C terms (directStageFactorTermTime j jStar d N genTime parentCost) ≤
      selectorRowWriterTime jStar C terms termCost := by
    unfold selectorRowWriterTime
    gcongr
  have hRow : directStageFactorRowTime j jStar d N genTime parentCost ≤ row := by
    apply Nat.add_le_add_right (max_le_max ?_ le_rfl)
    change directStageFactorCompleteTime j jStar d + 4 +
      selectorRowWriterTime jStar C terms (directStageFactorTermTime j jStar d N genTime parentCost) ≤ genuine
    dsimp only [genuine]
    omega
  apply hRow.trans
  let limit := lagrangeQueryCap (j - jStar)
  have hLimit : 0 < limit := by dsimp only [limit, lagrangeQueryCap]; omega
  have hPaid : row ≤ limit * (row + 13) :=
    (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ hLimit)
  change row ≤ 0 + nonrootTableProductTime (lagrangeWidth (j - jStar)) N cap limit row (stageFieldDegree jStar)
  unfold nonrootTableProductTime selectedTableProductTime selectedFactorRowsBudget
  omega

private noncomputable def directStageFactorBudgetConstant (jStar : ℕ) : ℕ :=
  terminalTermMasksTime jStar + 128 + (lagrangeTower jStar).terms.card

private noncomputable def directStageFactorLocalCoefficient (jStar : ℕ) (Cgen : ℝ) : ℝ :=
  max 2 (max Cgen (directStageFactorBudgetConstant jStar : ℝ)) + 6

/-- A fixed coefficient pays for the local factor work and all its parent calls. -/
noncomputable def directStageFactorTimeCoefficient (jStar maxDepth : ℕ) (Cgen : ℝ) : ℝ :=
  41 + 7 * max (max (directStageFactorLocalCoefficient jStar Cgen) 18)
    ((2 : ℝ) ^ ((jStar + 1) * maxDepth + 1))

set_option maxHeartbeats 600000 in
/-- The native selected-factor time has an exponential local allowance times one plus the parent cost. -/
theorem direct_stage_factor_row_time_le (hcounts : Legacy.Statements.lem_depir_counts)
    {J jStar maxDepth d genTime parentCost : ℕ} {Cgen : ℝ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J) (hd : d + 1 < maxDepth)
    (hGen : (genTime : ℝ) ≤ (2 : ℝ) ^ (Cgen * (J : ℝ) ^ (2 * (d + 1) + 3))) :
    let j := J - d * jStar
    let N := targetLength J jStar (d + 1)
    (directStageFactorRowTime j jStar d N genTime parentCost : ℝ) ≤
      (2 : ℝ) ^ (directStageFactorTimeCoefficient jStar maxDepth Cgen * (J : ℝ) ^ (2 * (d + 1) + 3)) *
        ((parentCost : ℝ) + 1) := by
  let j := J - d * jStar
  let N := targetLength J jStar (d + 1)
  let cap := selectorDegree jStar (d + 1) * lagrangeQueryCap (j - jStar)
  let header := directStageFactorBudgetHeader j genTime
  let B := directStageFactorBudgetConstant jStar
  let setup := directStageFactorCompleteTime j jStar d + 1
  let terms := (lagrangeTower jStar).terms.card
  let P := (J : ℝ) ^ (2 * (d + 1) + 3)
  let M := max 2 (max Cgen (B : ℝ))
  let E := (2 : ℝ) ^ (M * P)
  let C := directStageFactorLocalCoefficient jStar Cgen
  let F := (2 : ℝ) ^ (directStageFactorTimeCoefficient jStar maxDepth Cgen * P)
  change (directStageFactorRowTime j jStar d N genTime parentCost : ℝ) ≤ F * ((parentCost : ℝ) + 1)
  have hJ : 1 ≤ J := by omega
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hM : (2 : ℝ) ≤ M := le_max_left ..
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg (by linarith only [hM]) (zero_le_one.trans hP))
  have hLift {a : ℕ} : (a : ℝ) ≤ 64 * E → (a : ℝ) ≤ (2 : ℝ) ^ (C * P) := by
    intro ha
    refine ha.trans ?_
    calc
      _ = (2 : ℝ) ^ (6 + M * P) := by dsimp only [E]; rw [Real.rpow_add (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by change _ ≤ (M + 6) * P; nlinarith only [hP])
  have hStageWidth : jStar ≤ j := by
    have h := (Nat.mul_le_mul_right jStar (show d + 1 ≤ maxDepth by omega)).trans_lt hStage
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp only [j]
    omega
  have hWidthN : lagrangeWidth j ≤ 2 ^ (2 * J ^ 3) := by
    have hj : j ≤ J := Nat.sub_le ..
    have hCube : J ≤ J ^ 3 := Nat.le_self_pow (by decide) J
    have hexp : j + 1 ≤ 2 * J ^ 3 := by omega
    exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos hexp)
  have hWidth : (lagrangeWidth j : ℝ) ≤ E :=
    leaf_stage_budget_mono hM (leaf_stage_budget_of_cube hJ hWidthN)
  have hCutWidth : lagrangeWidth jStar ≤ lagrangeWidth j :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hStageWidth)) _
  have hBR : (B : ℝ) ≤ E := leaf_stage_budget_mono ((le_max_right ..).trans (le_max_right ..))
    (leaf_stage_budget_const hJ)
  have hGenR : (genTime : ℝ) ≤ E := leaf_stage_budget_mono ((le_max_left ..).trans (le_max_right ..)) hGen
  have hTerms : terms ≤ B := by dsimp only [terms, B, directStageFactorBudgetConstant]; omega
  have hSetup : setup ≤ B + 34 * lagrangeWidth j := by
    cases d with
    | zero =>
      dsimp only [setup, B, directStageFactorBudgetConstant, directStageFactorCompleteTime,
        directStageFactorSetupTime, directStageFactorLiftTime]
      omega
    | succ d =>
      dsimp only [setup, B, directStageFactorBudgetConstant, directStageFactorCompleteTime,
        directStageFactorSetupTime, directStageFactorLiftTime, directNonrootCompletionTime]
      omega
  have hSetupR : (setup : ℝ) ≤ (B : ℝ) + 34 * (lagrangeWidth j : ℝ) := by exact_mod_cast hSetup
  have hHeaderR : (header : ℝ) ≤ 64 * E := by
    dsimp only [header, directStageFactorBudgetHeader]
    push_cast
    linarith only [hGenR, hWidth, hE]
  have hTR : (terms : ℝ) ≤ E := (Nat.cast_le.mpr hTerms).trans hBR
  obtain ⟨hLocal, hCalls⟩ := recursive_selector_step_time_le_at_depth (setup := 0) (factorSetup := setup)
    (terms := terms) (header := header) (C := C) hcounts hStar hStage hd
    (by push_cast; positivity) (hLift (by linarith only [hSetupR, hBR, hWidth, hE]))
    (hLift (by linarith only [hTR, hE])) (hLift hHeaderR)
  have hNat : directStageFactorRowTime j jStar d N genTime parentCost ≤
      recursiveSelectorStepTime j jStar N cap 0 setup terms header 0 +
        recursiveSelectorParentCalls j jStar N terms * parentCost :=
    (direct_stage_factor_row_le_recursive_step hStageWidth (hStar.trans hStageWidth)).trans
      (recursive_selector_step_time_affine hStageWidth)
  have hReal : (directStageFactorRowTime j jStar d N genTime parentCost : ℝ) ≤
      (recursiveSelectorStepTime j jStar N cap 0 setup terms header 0 : ℝ) +
        (recursiveSelectorParentCalls j jStar N terms : ℝ) * (parentCost : ℝ) := by exact_mod_cast hNat
  calc
    _ ≤ _ := hReal
    _ ≤ F + F * (parentCost : ℝ) := add_le_add hLocal (mul_le_mul_of_nonneg_right hCalls (by positivity))
    _ = _ := by ring

/-- The wide-root and narrow descendant generators share the same factor coefficient. -/
theorem direct_stage_factor_canonical_row_time_le (hcounts : Legacy.Statements.lem_depir_counts)
    {J jStar maxDepth d parentCost : ℕ} (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < J)
    (hd : d + 1 < maxDepth) :
    let j := J - d * jStar
    let N := targetLength J jStar (d + 1)
    (directStageFactorRowTime j jStar d N (directFinalSummaryGeneratorTime j jStar d) parentCost : ℝ) ≤
      (2 : ℝ) ^ (directStageFactorTimeCoefficient jStar maxDepth 30 * (J : ℝ) ^ (2 * (d + 1) + 3)) *
        ((parentCost : ℝ) + 1) := by
  let j := J - d * jStar
  have hj : jStar ≤ j := by
    have h := (Nat.mul_le_mul_right jStar (show d + 1 ≤ maxDepth by omega)).trans_lt hStage
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp only [j]
    omega
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hGen := direct_final_summary_generator_time_le (level := d) hStar hj (Nat.sub_le J (d * jStar))
  apply direct_stage_factor_row_time_le hcounts hStar hStage hd
  exact hGen.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by omega)) (by norm_num)))

/-- Native setup and factor allowances give one coefficient for every selector stage. -/
theorem direct_selector_native_stage_time_le (hcounts : Legacy.Statements.lem_depir_counts)
    {n jStar maxDepth extra : ℕ} {prepTime rowTime : ℕ → ℕ}
    (hStar : 1 ≤ jStar) (hStage : maxDepth * jStar < firstTreeStage n)
    (hPrep : ∀ d, d + 1 < maxDepth →
      prepTime d ≤ 2 * canonicalSelectorChildPrepareTime (firstTreeStage n) jStar d + extra)
    (hRow : ∀ d, d + 1 < maxDepth →
      let J := firstTreeStage n
      let j := J - d * jStar
      rowTime d ≤ directStageFactorRowTime j jStar d (targetLength J jStar (d + 1))
        (directFinalSummaryGeneratorTime j jStar d) (directSelectorStageTime n J jStar prepTime rowTime d)) :
    let Cprep := (directSelectorStagePrepTimeCoefficient jStar maxDepth extra : ℝ)
    let Cfactor := directStageFactorTimeCoefficient jStar maxDepth 30
    ∀ level < maxDepth, (directSelectorStageTime n (firstTreeStage n) jStar prepTime rowTime level : ℝ) ≤
      (2 : ℝ) ^ (directSelectorStageTimeCoefficient jStar maxDepth Cprep Cfactor *
        (firstTreeStage n : ℝ) ^ (2 * level + 3)) := by
  apply direct_selector_stage_time_le hcounts hStar hStage
  · exact fun d hd => direct_selector_stage_prep_time_le hStar hStage hd (hPrep d hd)
  · intro d hd
    exact (Nat.cast_le.mpr (hRow d hd)).trans (direct_stage_factor_canonical_row_time_le hcounts hStar hStage hd)

end DesignPIR.Lib.RTreeTime
