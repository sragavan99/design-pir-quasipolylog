import DesignPIR.Lib.RTreeTime.DirectOccupiedBanks
import DesignPIR.Lib.RTreeTime.DirectOccupiedSummaryTiming

/-! Assemble the occupied direct TREE callback from the retained selector. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit TreeBuild TreeMain TreeServers

open private prefixDecoder prefixHeader from DesignPIR.Lib.TreeServers.LeafPreparationPrefix

set_option autoImplicit false

/-- The direct summary uses the canonical summary window and the spare slots
following the terminal outputs. -/
theorem direct_occupied_summary_placement {maxDepth level : ℕ} (hd : level ≤ maxDepth) :
    DirectOccupiedSummaryPlacement (canonicalLeafPreparationBanks maxDepth)
      (directOccupiedSummaryBank maxDepth level hd) (directOccupiedOutputRegs maxDepth) := by
  let native := directOccupiedSummaryBank maxDepth level hd
  let outputs := directOccupiedOutputRegs maxDepth
  have hNative (k) : 397 ≤ (native k).val := by
    change 397 ≤ (directOccupiedSummaryBank maxDepth level hd k).val
    rcases direct_occupied_summary_bank_range hd k with h | h <;> omega
  have hOut (k : Fin 3) : 393 ≤ (directOccupiedMultiplierOutputs outputs k).val ∧
      (directOccupiedMultiplierOutputs outputs k).val ≤ 395 := by
    fin_cases k
    · change 393 ≤ 393 ∧ 393 ≤ 395
      decide
    · change 393 ≤ 394 ∧ 394 ≤ 395
      decide
    · change 393 ≤ 395 ∧ 395 ≤ 395
      decide
  refine ⟨direct_occupied_summary_bank_injective hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k h
    have hv : 65 + i.val = (native k).val := congrArg Fin.val h
    have := i.isLt
    have := hNative k
    omega
  · intro i k h
    have hv : 65 + (144 + i.val) = (native k).val := congrArg Fin.val h
    have := i.isLt
    have := hNative k
    omega
  · intro i k h
    have hv : 0 + i.val = (native k).val := congrArg Fin.val h
    have := i.isLt
    have := hNative k
    omega
  · intro k h
    have hv : 64 = (native k).val := congrArg Fin.val h
    have := hNative k
    omega
  · intro i k h
    have hv : (directOccupiedMultiplierOutputs outputs i).val = (native k).val := congrArg Fin.val h
    have := (hOut i).2
    have := hNative k
    omega
  · intro i k h
    have hv : (directOccupiedMultiplierOutputs outputs i).val = 65 + k.val := congrArg Fin.val h
    have := k.isLt
    have := (hOut i).1
    omega
  · intro i h
    have hv : 552 = 65 + i.val := congrArg Fin.val h
    have := i.isLt
    omega
  · intro i h
    have hv : 552 = 65 + (144 + i.val) := congrArg Fin.val h
    have := i.isLt
    omega
  · intro i h
    have hv : 552 = 0 + i.val := congrArg Fin.val h
    have := i.isLt
    omega
  · intro h
    have hv : 552 = 64 := congrArg Fin.val h
    omega
  · intro i h
    have hv : 552 = (directOccupiedMultiplierOutputs outputs i).val := congrArg Fin.val h
    have := (hOut i).2
    omega

set_option maxHeartbeats 1600000 in
/-- Use fixed selector code across database lengths and combine the exact
summary and weight times for each occupied leaf. -/
theorem direct_occupied_programs_of_selector (hcounts : Statements.lem_depir_counts)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (stages : Fin (t + 1) → DirectSelectorStages)
    (prepTime rowTime : ℕ → Fin (t + 1) → ℕ → ℕ)
    (stageTime : ℕ → Fin (t + 1) → ℕ)
    {Cprovider Cweight : ℝ}
    (hNative : ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (directSelectorStageTime n (firstTreeStage n) (leastStage t ε hε) (prepTime n b) (rowTime n b)
        (serverLeafLevel t b) : ℝ) ≤
        (2 : ℝ) ^ (Cprovider * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)))
    (hWeightTime : ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (directLeafWeightsTime (firstTreeStage n) (leastStage t ε hε) (serverLeafLevel t b) (stageTime n b) : ℝ) ≤
        (2 : ℝ) ^ (Cweight * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)))
    (hStageTime : ∀ᶠ n : ℕ in atTop, ∀ (b : Fin (t + 1)) d, d ≤ serverLeafLevel t b →
      directLeafWeightStageInstallTime (firstTreeStage n) (leastStage t ε hε) d +
        (8 + (directSelectorStageTime n (firstTreeStage n) (leastStage t ε hε) (prepTime n b) (rowTime n b) d +
          (7 * targetLength (firstTreeStage n) (leastStage t ε hε) (d + 1) + 10))) ≤ stageTime n b)
    (hPrepare : ∀ (b : Fin (t + 1)) k, serverLeafLevel t b = k + 1 → ∀ l,
      ((stages b).prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global l))
    (hRecord : ∀ b : Fin (t + 1), ((stages b).code (serverLeafLevel t b)).Preserves
      (directFinalProviderRecordReg (serverLeafLevel t b)))
    (hContinuation :
      let jStar := leastStage t ε hε
      let hStar := leastStage_pos t ε hε
      let maxDepth := Nat.clog 2 (t + 1)
      ∀ᶠ n : ℕ in atTop, 2 ≤ n → maxDepth * jStar < firstTreeStage n →
        ∀ (b : Fin (t + 1)) (W L T : ℕ), n + L ≤ 2 ^ W → DirectWideAdmission n t jStar W L T b →
        let level := serverLeafLevel t b
        let H := answerLeafScratchBase .direct W n jStar level
        let span := n / answerScratchSliceCount maxDepth
        ∀ slot mem, CanonicalAncestorScalarRowsAt (n := n) (J := firstTreeStage n) (level := level)
          Legacy.lem_tower Legacy.prop_truncation hStar H span slot mem →
        DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := span)
          (level := level) (slot := slot) (stages b) (prepTime n b) (rowTime n b)
          Legacy.lem_tower Legacy.prop_truncation hStar mem) :
    DirectOccupiedProgramsFor ht hε := by
  let depth := Nat.clog 2 (t + 1)
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  let outputs := directOccupiedOutputRegs depth
  let banks := canonicalLeafPreparationBanks depth
  let native (b : Fin (t + 1)) := directOccupiedSummaryBank depth (serverLeafLevel t b)
    (server_leaf_level_lt_clog ht b).le
  let summary b := directOccupiedSummaryCode banks (native b) outputs jStar (stages b)
  let weight b := directOccupiedWeightCode depth jStar (serverLeafLevel t b) (stages b) outputs
  let summaryTime n b := directOccupiedSummaryTime n (firstTreeStage n) jStar (serverLeafLevel t b)
    (prepTime n b) (rowTime n b)
  let weightTime n b := directLeafWeightsTime (firstTreeStage n) jStar (serverLeafLevel t b) (stageTime n b)
  apply direct_occupied_programs_of_summary_weight ht hε (directOccupiedProgramBanks depth) summary weight
    summaryTime weightTime (Csummary := directOccupiedSummaryTimeCoefficient jStar depth Cprovider) (Cweight := Cweight)
  · filter_upwards [hNative, hWeightTime, eventually_direct_occupied_summary_lookup (jStar := jStar) ht,
      DepirT.tendsto_firstTreeStage.eventually (eventually_ge_atTop (depth * jStar + 1))]
      with n hNativeN hWeightN hLookup hStage b
    have hStage' : depth * jStar < firstTreeStage n := hStage
    exact ⟨direct_occupied_summary_time_of_selector_le hcounts hStar hStage'
      (server_leaf_level_lt_clog ht b) (hLookup b) (hNativeN b), hWeightN b⟩
  · filter_upwards [eventually_direct_final_summary_bounds ht hStar,
      eventually_direct_occupied_weight_bounds hcounts ht hStar, hStageTime, hContinuation]
      with n hSummaryBounds hWeightBounds hStageN hContinue
    intro hn hTree b W L T hArith hAdm
    dsimp only
    intro a j u hj hu _
    have hb := hSummaryBounds W L T b hAdm
    have hw := hWeightBounds hn hTree b W L T hArith hAdm
    have hPlace : DirectOccupiedSummaryPlacement banks (native b) outputs :=
      direct_occupied_summary_placement (server_leaf_level_lt_clog ht b).le
    apply direct_occupied_summary_weight_callbacks_of_weight outputs (direct_occupied_weight_placement depth)
      (stages b) (prepTime n b) (rowTime n b) Legacy.lem_tower Legacy.prop_truncation hStar u hj hu _ _
      hw (summary b) (hStageN b)
      (fun i mem hRows => hContinue hn hTree b W L T hArith hAdm i.divNat.val mem hRows)
    intro i κ p x hx
    exact direct_occupied_summary_execBounded ht hn hTree hArith hAdm hb banks outputs (native b) hPlace
      (stages b) (prepTime n b) (rowTime n b) Legacy.lem_tower Legacy.prop_truncation hStar u hj hu _ _ i κ p x
      (hContinue hn hTree b W L T hArith hAdm i.divNat.val) (hPrepare b) (hRecord b) hx

end DesignPIR.Lib.RTreeTime
