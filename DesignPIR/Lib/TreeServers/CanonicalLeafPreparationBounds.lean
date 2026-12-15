import DesignPIR.Lib.TreeServers.CanonicalLeafCallbackBanks
import DesignPIR.Lib.TreeServers.CanonicalSelectorStageBounds

/-! Numeric bounds for the shared leaf preparation and its two probe setups. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Finset Filter RamKit TreeBuild TreeMain TwoServers

set_option autoImplicit false

/-- The word width covers the common selector and each fixed leaf probe setup. -/
def canonicalLeafCallbackWidth (t jStar : ℕ) : ℕ :=
  canonicalSelectorStageWidth t jStar +
    ∑ b : Fin (t + 1), (leafPreparationWidth jStar (serverLeafLevel t b) +
      directLeafProbeSetupWidth jStar (serverLeafLevel t b))

/-- The outer callback uses exactly the packed input, answer and the common
window of scratch slices. -/
structure CanonicalLeafPreparationBounds (mode : ServerSetupMode) (n t jStar W : ℕ)
    (b : Fin (t + 1)) : Prop where
  selector : CanonicalSelectorLeafBounds mode n t jStar W b
  prefix_width : logWidth (leafPreparationWidth jStar (serverLeafLevel t b)) n ≤ W
  probe_width : logWidth (directLeafProbeSetupWidth jStar (serverLeafLevel t b)) n ≤ W
  width_pos : 0 < W
  database : Fits W n
  stored : Fits W (2 ^ storageBits (firstTreeStage n) jStar (serverLeafLevel t b))
  header : Fits W (answerLeafHeader mode W n jStar (serverLeafLevel t b))
  count : Fits W (answerLeafComponents n jStar (serverLeafLevel t b) *
    answerLeafLength n jStar (serverLeafLevel t b))
  direct_frontier : mode = .direct →
    answerLeafScratchBase mode W n jStar (serverLeafLevel t b) + n ≤ 6 * n

theorem canonical_leaf_preparation_bounds (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (_hn : 2 ≤ n) (_hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (mode : ServerSetupMode) (b : Fin (t + 1)) (W : ℕ),
      logWidth (canonicalLeafCallbackWidth t jStar) n ≤ W →
      CanonicalLeafPreparationBounds mode n t jStar W b := by
  obtain ⟨n₁, hSelect⟩ := canonical_selector_leaf_bounds htree hcounts cfg ht
  have hCommEvent := eventually_comm_le_database htree hcounts cfg ht
  obtain ⟨n₂, hComm⟩ := eventually_atTop.mp hCommEvent
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn₀ hn hJ mode b W hW
  let ℓ := serverLeafLevel t b
  have hSelectorWidth : logWidth (canonicalSelectorStageWidth t jStar) n ≤ W :=
    (logWidth_mono (Nat.le_add_right ..) le_rfl).trans hW
  obtain ⟨hn₄, _, hCut, _, hAll⟩ := hSelect n ((le_max_left ..).trans hn₀)
  have hSelector := hAll mode b W hSelectorWidth
  have hComm' := hComm n ((le_max_right ..).trans hn₀) hn hJ
  have hAns : logWidth (allLeafAnswerWidth t jStar) n ≤ W :=
    (logWidth_mono (le_max_left ..) le_rfl).trans hSelectorWidth
  obtain ⟨hPos, hDb, hCount⟩ := direct_leaf_callback_word_fits (W := W) cfg ht hn₄ hCut hJ hComm' hAns b
  have hLocal : leafPreparationWidth jStar ℓ + directLeafProbeSetupWidth jStar ℓ ≤
      canonicalLeafCallbackWidth t jStar :=
    (single_le_sum (f := fun k : Fin (t + 1) =>
      leafPreparationWidth jStar (serverLeafLevel t k) +
        directLeafProbeSetupWidth jStar (serverLeafLevel t k)) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans
      (Nat.le_add_left ..)
  have hPrefix := (logWidth_mono ((Nat.le_add_right ..).trans hLocal) le_rfl).trans hW
  have hProbe := (logWidth_mono ((Nat.le_add_left ..).trans hLocal) le_rfl).trans hW
  have hStoreWidth : logWidth (storageWidth jStar ℓ) n ≤ W :=
    (logWidth_mono ((le_max_left ..).trans (le_max_right 5 _)) le_rfl).trans hPrefix
  have hHeader : Fits W (answerLeafHeader mode W n jStar ℓ) := hSelector.scratch.of_le (by
    change answerLeafHeader mode W n jStar ℓ ≤
      answerLeafHeader mode W n jStar ℓ + 1 + packedWordCount W (answerLeafLength n jStar ℓ) + n
    omega)
  refine ⟨hSelector, hPrefix, hProbe, hPos, hDb, stored_length_fits hn hStoreWidth, hHeader, hCount, ?_⟩
  rintro rfl
  exact answer_scratch_slices_direct_end_le cfg ht hn hJ hComm' hPos b

theorem canonical_leaf_summary_end_le {mode : ServerSetupMode} {n t jStar W : ℕ} {b : Fin (t + 1)}
    (h : CanonicalLeafPreparationBounds mode n t jStar W b) {j : ℕ} (hj : j ≤ firstTreeStage n) :
    let H := answerLeafScratchBase mode W n jStar (serverLeafLevel t b)
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    H + 8 * span + truncationBlocks j jStar ≤ H + n := by
  intro H span
  have hBlocks : truncationBlocks j jStar ≤ lagrangeWidth (firstTreeStage n) := by
    unfold truncationBlocks lagrangeWidth
    rw [pow_succ]
    have hPow := Nat.pow_le_pow_right two_pos ((Nat.sub_le j jStar).trans hj)
    have hPos := Nat.two_pow_pos (firstTreeStage n)
    omega
  have hd : truncationBlocks j jStar ≤ span := hBlocks.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans
    h.selector.room.completion)
  have hSpan : 9 * span ≤ n :=
    (Nat.mul_le_mul_right span (by unfold answerScratchSliceCount; omega :
      9 ≤ answerScratchSliceCount (Nat.clog 2 (t + 1)))).trans (answer_scratch_slices_words_le ..)
  omega

/-- A common time coefficient bounds the component decoder at every leaf. -/
def canonicalLeafPrefixTimeCoefficient (t : ℕ) : ℕ :=
  ∑ b : Fin (t + 1), (10409 + componentDecodeTime (serverLeafLevel t b + 1) +
    2303 * (serverLeafLevel t b + 1))

theorem canonical_leaf_prefix_time_le {J t : ℕ} (hJ : 1 ≤ J) (b : Fin (t + 1)) :
    let level := serverLeafLevel t b
    (leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) : ℝ) ≤
      (2 : ℝ) ^ ((canonicalLeafPrefixTimeCoefficient t : ℝ) * (J : ℝ) ^ (2 * level + 3)) := by
  intro level
  refine (leaf_preparation_prefix_time_le hJ (level := level)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast single_le_sum (f := fun b : Fin (t + 1) => (10409 +
    componentDecodeTime (serverLeafLevel t b + 1) + 2303 * (serverLeafLevel t b + 1)))
    (fun _ _ => Nat.zero_le _) (mem_univ b)

theorem canonical_leaf_preparation_time_le {J level prefixTime occupied probe : ℕ} {K : ℝ}
    (hJ : 1 ≤ J) (hK : 0 ≤ K)
    (hPrefix : (prefixTime : ℝ) ≤ (2 : ℝ) ^ (K * (J : ℝ) ^ (2 * level + 3)))
    (hOccupied : (occupied : ℝ) ≤ (2 : ℝ) ^ (K * (J : ℝ) ^ (2 * level + 3)))
    (hProbe : (probe : ℝ) ≤ (2 : ℝ) ^ (K * (J : ℝ) ^ (2 * level + 3))) :
    ((prefixTime + (occupied + probe) + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K + 3) * (J : ℝ) ^ (2 * level + 3)) := by
  let P := (J : ℝ) ^ (2 * level + 3)
  let E := (2 : ℝ) ^ (K * P)
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ P := one_le_pow₀ hJR
  have hE : 1 ≤ E := Real.one_le_rpow one_le_two (mul_nonneg hK (zero_le_one.trans hP))
  have hExp : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * P) := by
    calc
      8 = (2 : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hP])
  change _ ≤ (2 : ℝ) ^ ((K + 3) * P)
  calc
    _ ≤ 8 * E := by
      push_cast
      change (prefixTime : ℝ) ≤ E at hPrefix
      change (occupied : ℝ) ≤ E at hOccupied
      change (probe : ℝ) ≤ E at hProbe
      linarith only [hPrefix, hOccupied, hProbe, hE]
    _ ≤ (2 : ℝ) ^ (3 * P) * E := mul_le_mul_of_nonneg_right hExp (zero_le_one.trans hE)
    _ = _ := by rw [add_mul, Real.rpow_add (by norm_num : 0 < (2 : ℝ))]; dsimp [E]; ring

end DesignPIR.Lib.TreeServers
