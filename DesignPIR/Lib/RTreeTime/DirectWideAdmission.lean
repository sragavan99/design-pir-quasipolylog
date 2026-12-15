import DesignPIR.Lib.RTreeTime.DirectSetupBounds
import DesignPIR.Lib.RTreeTime.Shape
import DesignPIR.Lib.RTwoTime.DirectWidth
import DesignPIR.Lib.TreeServers.CanonicalSelectorStageBounds

/-! Linear address admission for direct TREE leaves with two-word root masks. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM Filter Finset RamKit RTimingFacts TreeBuild TreeServers TwoServers
open scoped BigOperators

/-- Word and address bounds for the direct leaf setup and its canonical scratch slices. -/
structure DirectWideAdmission (n t jStar W B T : ℕ) (b : Fin (t + 1)) : Prop where
  setup : DirectSetupBounds n t jStar W B T b
  room : CanonicalSelectorStageRoom n t jStar
  scratch : Fits W (answerLeafScratchBase .direct W n jStar (serverLeafLevel t b) + n)
  frontier : answerLeafScratchBase .direct W n jStar (serverLeafLevel t b) + n ≤ B
  field : stageFieldDegree (firstTreeStage n) < W
  moduli : Fits W (2 ^ (firstTreeStage n + 1))
  stageModulusPower : Fits W (2 ^ stageFieldDegree (firstTreeStage n))
  rootWidth : lagrangeWidth (firstTreeStage n) ≤ W + W
  nonrootWidth : ∀ i : ℕ, 0 < i → lagrangeWidth (firstTreeStage n - i * jStar) ≤ W
  summaryWidth : summaryLength jStar (2 ^ alphabetBits jStar (serverLeafLevel t b)) ≤ W

/-- One linear address allowance admits the direct setup, canonical slices, and word
operands for every leaf at the selected timing cutoff. -/
theorem eventually_direct_wide_admission (hcounts : Statements.lem_depir_counts)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    let jStar := leastStage t ε hε
    ∃ Kaddr Ktime n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n →
      ∀ (b : Fin (t + 1)) (W B : ℕ), Kaddr * n ≤ B → n + B ≤ 2 ^ W →
        DirectWideAdmission n t jStar W B (Ktime * n) b := by
  let jStar := leastStage t ε hε
  let r := Nat.clog 2 (t + 1)
  let fixed := ∑ i ∈ Finset.range r, summaryLength jStar (2 ^ alphabetBits jStar i)
  have hStar := (least_timing_stage t ε hε).1
  obtain ⟨Ksetup, Ktime, nSetup, hSetup⟩ := eventually_direct_setup_bounds hcounts ht hε hStar
  refine ⟨max 6 Ksetup, Ktime, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop nSetup, eventually_tree_range ht hε,
    eventually_canonical_selector_stage_room hcounts (treeConfiguration hStar.1) ht,
    RTwoTime.eventually_direct_word_widths fixed] with n hnSetup hnRange hRoom hWords
  intro hn b W B hB hAdmit
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let H := answerLeafScratchBase .direct W n jStar level
  have h6B : 6 * n ≤ B := (Nat.mul_le_mul_right n (le_max_left 6 Ksetup)).trans hB
  have hb := hSetup n hnSetup hn hnRange.2 b W B
    ((Nat.mul_le_mul_right n (le_max_right 6 Ksetup)).trans hB) hAdmit
  have hRoom' := hRoom hn hnRange.2.1
  have hQuery : packedWordCount W (targetLength J jStar (level + 1)) ≤ n :=
    (packed_word_count_le hb.width_pos _).trans hb.query_le
  have hDb := packed_word_count_le hb.width_pos n
  have hAnswer : packedWordCount W (answerLeafLength n jStar level) ≤ n :=
    (packed_word_count_le hb.width_pos _).trans hb.answer_le
  have hEnd : H + n ≤ 6 * n := by
    change 3 + packedWordCount W (targetLength J jStar (level + 1)) +
      packedWordCount W n + 1 + packedWordCount W (answerLeafLength n jStar level) + n ≤ _
    omega
  have hFrontier := hEnd.trans h6B
  have hScratch := RAddr.fits_of_address_admission hAdmit (hFrontier.trans_lt (by omega))
  have hLess : n < 2 ^ W := (show n < n + B by omega).trans_le hAdmit
  have hLog : Nat.log 2 n + 1 ≤ W := Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hLess)
  have hPow : 2 ^ J ≤ W := (stage_power_le_log_succ hn).trans hLog
  obtain ⟨_, _, hField, hFixed⟩ := hWords W B (by omega) hAdmit
  have hModulusPower : Fits W (2 ^ stageFieldDegree J) := Nat.pow_lt_pow_right Nat.one_lt_two hField
  have hModuli : Fits W (2 ^ (J + 1)) := hModulusPower.of_le
    (Nat.pow_le_pow_right two_pos (by unfold stageFieldDegree; omega))
  have hRoot : lagrangeWidth J ≤ W + W := by
    unfold lagrangeWidth
    rw [pow_succ]
    omega
  have hNonroot (i : ℕ) (hi : 0 < i) : lagrangeWidth (J - i * jStar) ≤ W := by
    have hmul : 0 < i * jStar := Nat.mul_pos hi hStar.1
    have hStage : 0 < J := by have := hnRange.2.1; omega
    have hParent : J - i * jStar + 1 ≤ J := by omega
    exact (Nat.sub_le ..).trans ((Nat.pow_le_pow_right two_pos hParent).trans hPow)
  have hSummary : summaryLength jStar (2 ^ alphabetBits jStar level) ≤ W := by
    have hLevel : level < r := server_leaf_level_lt_clog ht b
    have hTerm : summaryLength jStar (2 ^ alphabetBits jStar level) ≤ fixed :=
      Finset.single_le_sum (f := fun i => summaryLength jStar (2 ^ alphabetBits jStar i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hLevel)
    exact hTerm.trans hFixed.le
  exact ⟨hb, hRoom', hScratch, hFrontier, hField, hModuli, hModulusPower, hRoot, hNonroot, hSummary⟩

end DesignPIR.Lib.RTreeTime
