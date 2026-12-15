import DesignPIR.Lib.RTreeTime.Admission
import DesignPIR.Lib.RTreeTime.Lengths
import DesignPIR.Lib.TreeServers.CanonicalSelectorStageBounds

/-! Word and workspace bounds for an online leaf reading the common packed table. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit RTimingFacts TreeBuild TreeServers TwoServers

/-- The missing packed words in the virtual leaf input, measured relative to the common input. -/
def onlineLeafGap (W J jStar level dlen : ℕ) : ℕ :=
  packedWordCount W dlen - packedWordCount W (2 ^ storageBits J jStar level)

/-- Numeric bounds for the virtual leaf and its translation into the common array. -/
structure OnlineAdmissionBounds (n t jStar W dlen B : ℕ) (b : Fin (t + 1)) : Prop where
  selector : CanonicalSelectorLeafBounds .online n t jStar W b
  width_pos : 0 < W
  database : Fits W (2 * n)
  server : Fits W (max 2 b.val)
  total : Fits W dlen
  stored : ∀ i < (tree t).height, Fits W (2 ^ storageBits (firstTreeStage n) jStar i)
  count : Fits W (answerLeafComponents n jStar (serverLeafLevel t b) *
    answerLeafLength n jStar (serverLeafLevel t b))
  summary_width : summaryLength jStar (2 ^ alphabetBits jStar (serverLeafLevel t b)) ≤ W
  translated : Fits W (answerLeafScratchBase .online W n jStar (serverLeafLevel t b) + n +
    onlineLeafGap W (firstTreeStage n) jStar (serverLeafLevel t b) dlen)
  frontier : answerLeafScratchBase .online W n jStar (serverLeafLevel t b) + n +
    onlineLeafGap W (firstTreeStage n) jStar (serverLeafLevel t b) dlen ≤ B

/-- The prefix's per-ancestor record shift fits within the admitted word. -/
theorem OnlineAdmissionBounds.prefix_shift {n t jStar W dlen B : ℕ} {b : Fin (t + 1)}
    (hb : OnlineAdmissionBounds n t jStar W dlen B b) (k : Fin (serverLeafLevel t b + 1)) :
    Fits W (alphabetBits jStar k.val * lagrangeWidth (firstTreeStage n - k.val * jStar)) := by
  have h := (hb.selector.parent_words k.val (Nat.le_of_lt_succ k.isLt)).2
  exact ((Nat.mul_le_mul_left _ (le_max_right ..)).trans h).trans_lt Nat.lt_two_pow_self

private theorem packed_count_mono {W a b : ℕ} (hW : 0 < W) (h : a ≤ b) :
    packedWordCount W a ≤ packedWordCount W b := by
  rw [packed_word_count_eq hW, packed_word_count_eq hW]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h W) 1)

private theorem online_frontier_le {n W J jStar level dlen : ℕ} (hn : 2 ≤ n)
    (hW : 0 < W) (hStorage : 2 ^ storageBits J jStar level ≤ dlen)
    (hQuery : targetLength J jStar (level + 1) ≤ n)
    (hAnswer : outputCount J jStar (level + 1) ≤ n) (hJ : J = firstTreeStage n) :
    answerLeafScratchBase .online W n jStar level + n + onlineLeafGap W J jStar level dlen ≤
      5 * (n + dlen) := by
  subst J
  have hGap := packed_count_mono hW hStorage
  have hQ := (packed_word_count_le hW _).trans hQuery
  have hA := (packed_word_count_le hW _).trans hAnswer
  have hD := packed_word_count_le hW dlen
  change 3 + packedWordCount W (targetLength (firstTreeStage n) jStar (level + 1)) +
    packedWordCount W (2 ^ storageBits (firstTreeStage n) jStar level) + 1 +
      packedWordCount W (outputCount (firstTreeStage n) jStar (level + 1)) + n +
      (packedWordCount W dlen - packedWordCount W (2 ^ storageBits (firstTreeStage n) jStar level)) ≤ _
  omega

private theorem summary_ge_letter_width (jStar m : ℕ) :
    m * 2 ^ (jStar + 1) ≤ summaryLength jStar (2 ^ m) := by
  have hCap : 1 ≤ lagrangeQueryCap jStar := by simp [lagrangeQueryCap]
  have hLetter : m ≤ (2 ^ m) ^ lagrangeQueryCap jStar := Nat.lt_two_pow_self.le.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos m) hCap)
  have hWidth : 2 ^ (jStar + 1) ≤ (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar := by
    have he : lagrangeWidth jStar + 1 = 2 ^ (jStar + 1) := by
      unfold lagrangeWidth
      exact Nat.sub_add_cancel (Nat.two_pow_pos _)
    rw [he]
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos (jStar + 1)) hCap
  have hp : 0 < stageFieldDegree jStar := by unfold stageFieldDegree; omega
  unfold summaryLength
  rw [Nat.mul_assoc, Nat.mul_comm m]
  exact (Nat.mul_le_mul hWidth hLetter).trans (Nat.le_mul_of_pos_left _ hp)

private theorem online_parent_word_bounds {J jStar level W : ℕ}
    (hStar : 1 ≤ jStar) (hStage : (level + 1) * jStar ≤ J)
    (hStored : Fits W (2 ^ storageBits J jStar level)) :
    let j := J - level * jStar
    let m := lagrangeWidth jStar ^ level
    m < W ∧ m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W := by
  let j := J - level * jStar
  let m := lagrangeWidth jStar ^ level
  have hj : jStar ≤ j := by rw [Nat.add_mul, Nat.one_mul] at hStage; dsimp [j]; omega
  have hBits : storageBits J jStar level < W := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hStored
  have hWidth (a : ℕ) (ha : a ≤ j) : lagrangeWidth a ≤ lagrangeWidth j := by
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ ha)) _
  have hBound : m * lagrangeWidth j ≤ storageBits J jStar level := by
    unfold storageBits
    apply Nat.le_add_left_of_le
    change m * lagrangeWidth j ≤ summaryLength jStar (2 ^ m) * truncationBlocks j jStar
    calc
      _ ≤ m * 2 ^ (j + 1) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = (m * 2 ^ (jStar + 1)) * truncationBlocks j jStar := by
        unfold truncationBlocks
        rw [Nat.mul_assoc, ← pow_add, show jStar + 1 + (j - jStar) = j + 1 by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ (summary_ge_letter_width ..)
  have hjPos : 0 < lagrangeWidth j := by
    unfold lagrangeWidth
    have h := Nat.pow_le_pow_right two_pos (show 1 ≤ j + 1 by omega)
    norm_num at h
    omega
  exact ⟨((Nat.le_mul_of_pos_right _ hjPos).trans hBound).trans_lt hBits,
    by rw [max_eq_right (hWidth jStar hj)]; exact hBound.trans hBits.le⟩

private theorem online_log_width {n t jStar W B : ℕ} (hn : 4 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hB : (TREE n t jStar (by omega) ht hStar hJ).dlen ≤ B) (hW : n + B ≤ 2 ^ W) :
    logWidth 5 n ≤ W := by
  have hf := tree_storage_fits_power (by omega : 2 ≤ n) ht hStar hJ hB hW
    (show 8 ≤ stageFieldDegree jStar by unfold stageFieldDegree; omega)
  have hp : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hw : 8 * Nat.log 2 n < W := by
    have h := (Nat.pow_le_pow_left hp 8).trans_lt hf
    rw [← pow_mul, Nat.mul_comm] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have hLog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  unfold logWidth
  omega

private theorem stored_address_nat (n dlen K : ℕ) :
    storedAddressBound n dlen (K : ℝ) = K * (n + dlen) := by
  rw [storedAddressBound, ← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]

/-- A single address coefficient and threshold cover every word width admitted for the
active tree, with the packed common input physically preceding the virtual workspace. -/
theorem online_admission_for (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∃ Kaddr n₀ : ℕ, ∀ n ≥ n₀, ∀ (hn : 2 ≤ n)
      (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) (W : ℕ),
      let P := TREE n t jStar hn ht hStar hJ
      let B := storedAddressBound n P.dlen (Kaddr : ℝ)
      n + B ≤ 2 ^ W → OnlineAdmissionBounds n t jStar W P.dlen B b := by
  let r := Nat.clog 2 (t + 1)
  let cfg := treeConfiguration hStar
  have hr : 0 < r := Nat.clog_pos (by decide) (by omega)
  obtain ⟨K, hK⟩ := comm_plus_one_sq_linear hcounts ht hStar
  let Kaddr := 5 + (2 ^ jStar + 2) * K
  refine ⟨Kaddr, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 t),
    eventually_comm_le_database htree hcounts cfg ht,
    eventually_canonical_selector_stage_room hcounts cfg ht,
    eventually_level_factor_le r (canonicalSelectorTimeCoefficient jStar r) (δ := 1) one_pos]
    with n hMin hCommEvent hRoomEvent hCost
  intro hn hJ b W
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let H := answerLeafScratchBase .online W n jStar level
  let P := TREE n t jStar hn ht hStar hJ
  let B := storedAddressBound n P.dlen (Kaddr : ℝ)
  change n + B ≤ 2 ^ W → OnlineAdmissionBounds n t jStar W P.dlen B b
  intro hadmit
  have hB : B = Kaddr * (n + P.dlen) := stored_address_nat ..
  have hK₅ : 5 ≤ Kaddr := Nat.le_add_right ..
  have hBig : Kaddr * n ≤ B := by rw [hB]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hSmall (v : ℕ) (hv : v ≤ n) : v ≤ B :=
    hv.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < Kaddr)).trans hBig)
  have hDB : P.dlen ≤ B := by
    rw [hB]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have fit (v : ℕ) (hv : v ≤ B) : Fits W v :=
    RAddr.fits_of_address_admission hadmit (by omega)
  have hDbDouble : Fits W (2 * n) := fit _ ((Nat.mul_le_mul_right _ (by omega : 2 ≤ Kaddr)).trans hBig)
  have hServer : Fits W (max 2 b.val) := fit _ (hSmall _ (by
    have ht' : t ≤ n := (le_max_right ..).trans hMin
    have := b.isLt
    omega))
  have hFive : logWidth 5 n ≤ W := online_log_width ((le_max_left ..).trans hMin) ht hStar hJ hDB hadmit
  have hW : 0 < W := (Nat.mul_pos (by decide) (Nat.succ_pos (Nat.log 2 n))).trans_le hFive
  have hLevel : level < r := server_leaf_level_lt_clog ht b
  have hLeafStage : (level + 1) * jStar ≤ J :=
    (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt hLevel)).trans hJ.le
  have hDepth : (tree t).leafDepth (leaves t b) = level + 1 :=
    server_leaf_depth cfg hn ht hJ b
  have hHeight : level + 1 ≤ (tree t).height := hDepth ▸ leaf_depth_le_height (tree t) (leaves t b)
  have hStored := fun i hi => tree_dlen_fits_at_level (level := i) hn ht hStar hJ hi (fit _ hDB)
  have hRoom := hRoomEvent hn hJ
  have hC := hCommEvent hn hJ
  have hDims := level_lengths_le_comm cfg hn ht hJ hHeight
  have hBound : H + n + onlineLeafGap W J jStar level P.dlen ≤ B :=
    (online_frontier_le hn hW (storage_length_le_tree hn ht hStar hJ (by omega))
      (hDims.1.trans hC) (hDims.2.trans hC) rfl).trans (by rw [hB]; exact Nat.mul_le_mul_right _ hK₅)
  have hScratch : Fits W (H + n) := fit _ ((Nat.le_add_right _ _).trans hBound)
  have hFitJ : Fits W J := (fit _ (hSmall n le_rfl)).of_le
    ((Nat.le_succ _).trans (hRoom.moduli.trans (Nat.div_le_self ..)))
  have hArgs := fit ((2 ^ jStar + 2) * ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm + 1) ^ 2) (by
    calc
      _ ≤ (2 ^ jStar + 2) * (K * n) := Nat.mul_le_mul_left _ (hK n hn hJ)
      _ ≤ B := by rw [← Nat.mul_assoc]; exact (Nat.mul_le_mul_right n (Nat.le_add_left ..)).trans hBig)
  have hLevels (i : ℕ) (hi : i ≤ level) : LevelFits W J jStar i :=
    level_fits_of_comm_sq hn ht hStar hJ (by omega) (fit _ hDB) hArgs
  obtain ⟨hField, hLagrange⟩ := prepDecoder_width hn hFive
  have hParent (i : ℕ) (hi : i ≤ level) :=
    online_parent_word_bounds hStar ((Nat.mul_le_mul_right _ (by omega : i + 1 ≤ level + 1)).trans hLeafStage)
      (hStored i (by omega))
  have hStorage : Fits W (2 ^ storageBits J jStar level) := hStored level (by omega)
  have hRegion : n ≤ 2 ^ (summaryLength jStar (2 ^ alphabetBits jStar level) *
      truncationBlocks (J - level * jStar) jStar) := by
    have hN : n ≤ n ^ stageFieldDegree jStar := Nat.le_self_pow (by unfold stageFieldDegree; omega) _
    rw [Nat.mul_comm]
    exact hN.trans (database_power_le_tree_region hn hLeafStage)
  have hCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level) := by
    apply hStorage.of_le
    rw [storageBits, pow_add]
    exact Nat.mul_le_mul_left _ (hDims.2.trans (hC.trans hRegion))
  have hComponents : Fits W (answerLeafComponents n jStar level) := hCount.of_le
    (Nat.le_mul_of_pos_right _ (output_count_pos ..))
  have hSummaryWidth : summaryLength jStar (2 ^ alphabetBits jStar level) ≤ W := by
    have hBits : storageBits J jStar level < W :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hStorage
    unfold storageBits at hBits
    exact ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
      (Nat.le_add_left _ _)).trans hBits.le
  have hTime := canonical_selector_provider_time_le hcounts hStar hr hJ
  refine ⟨⟨hRoom, hFive, hScratch, hLevels, hFitJ, hComponents, hLagrange, hField, hParent,
    ?_, fun i hi => hTime i (hi.trans_lt hLevel), ?_⟩, hW, hDbDouble, hServer, fit _ hDB,
    hStored, hCount, hSummaryWidth, fit _ hBound, hBound⟩
  · intro d hd L
    dsimp only
    intro hL
    have hd' : d + 1 ≤ level := Nat.succ_le_of_lt hd
    have hRank := (hRoom.child (d + 1) (Nat.succ_pos _) (by omega)).1
    have hBit : Fits W (lagrangeWidth jStar ^ (d + 1)) :=
      ((hParent (d + 1) hd').1.trans_le Nat.lt_two_pow_self.le)
    exact canonical_selector_child_setup_bounds_of_room (hd'.trans hLevel.le) (by omega)
      ((Nat.mul_le_mul_right _ (hd'.trans (Nat.le_succ _))).trans hLeafStage)
      hStar hRoom.count (hRoom.component level hLevel.le H) hScratch hL hField hBit
      (fun i hi => hLevels i (hi.trans hd')) hRank hRoom.summary
  · intro i hi
    have hit := hi.trans_lt hLevel
    have hReal := (hTime i hit).trans (hCost ⟨i, hit⟩)
    rw [Real.rpow_one] at hReal
    exact fit _ (hSmall _ (by exact_mod_cast hReal))

end DesignPIR.Lib.RTreeTime
