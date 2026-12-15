import DesignPIR.Lib.RTreeTime.OnlineOccupied
import DesignPIR.Lib.RTreeTime.OnlinePrefix
import DesignPIR.Lib.TreeServers.CanonicalLeafCallbacks

/-! Prepare the native probe arguments in the canonical leaf's virtual address space. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTimingFacts TreeBuild TreeMain TreeServers TwoServers
open private canonical_online_fold_separate canonical_online_inputs_separate canonical_online_valid_separate
  from DesignPIR.Lib.TreeServers.CanonicalLeafCallbacks

/-- The existing occupied leaf prepares the terminal summaries and decoding weight. -/
noncomputable def commonOnlineLeafPrepCode {t : ℕ} (ht : 2 ≤ t) (jStar : ℕ) (b : Fin (t + 1)) :
    Code Basis.standard (canonicalLeafCallbackRegisters (Nat.clog 2 (t + 1))) :=
  let depth := Nat.clog 2 (t + 1)
  let level := serverLeafLevel t b
  let banks := canonicalLeafPreparationBanks depth
  let native := canonicalLeafOnlineBank depth
  let summary := canonicalLeafSummaryBank depth level (server_leaf_level_lt_clog ht b).le
  leafPreparationCode banks jStar level depth <|
    .seq (canonicalLeafOccupiedCode ht jStar .online b)
      (onlineLeafProbeSetupCode banks.fold native banks.component (summary 0) (summary 1) jStar level)

set_option maxHeartbeats 1200000 in
/-- The component decoder and occupied work leave the exact probe arguments above the input. -/
theorem common_online_leaf_prep_execBounded {n t jStar j W total B T : ℕ}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (treeConfiguration hStar) u)
    (query : Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)))
    (payload : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (hb : OnlineAdmissionBounds n t jStar W total B b) :
    let depth := Nat.clog 2 (t + 1)
    let level := serverLeafLevel t b
    let J := firstTreeStage n
    let H := answerLeafScratchBase .online W n jStar level
    let span := n / answerScratchSliceCount depth
    let banks := canonicalLeafPreparationBanks depth
    let native := canonicalLeafOnlineBank depth
    let input := n :: b.val :: (pack W query ++ payload)
    let summary := canonicalLeafSummaryBank depth level (server_leaf_level_lt_clog ht b).le
    let cfg := treeConfiguration hStar
    LeafOccupiedPreparation (W := W) (L := H + n) (T := T) (H := H) (span := span)
      (base := H + 8 * span) banks u Legacy.lem_tower Legacy.prop_truncation hStar hj query .online input value
      (summary 0) (summary 1) (canonicalLeafWeightReg .online depth) (canonicalLeafOccupiedCode ht jStar .online b) →
    ∀ i x, LeafScalarFrame (W := W) banks.fold .online input value i x → x.regs banks.component = i.divNat.val →
    ∃ y, ExecBounded W (H + n) (commonOnlineLeafPrepCode ht jStar b) x y
        (leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + (T + 8) + 3) ∧
      LeafScalarFrame (W := W) banks.fold .online input value i y ∧
      (y.regs (leafPreparationValidityReg banks) = 1 →
        OnlineLeafOccupied (W := W) (L := H + n) u cfg hj banks.fold native query i y ∧
          answerLeafHeader .online W n jStar level ≤ y.regs (native 11)) ∧
      (y.regs (leafPreparationValidityReg banks) ≠ 1 → onlineLeafSlot i.divNat ∉ Set.range (u.leafLayout cfg hj).componentCoord) := by
  dsimp only
  intro hCommon
  let depth := Nat.clog 2 (t + 1)
  let level := serverLeafLevel t b
  let H := answerLeafScratchBase .online W n jStar level
  let span := n / answerScratchSliceCount depth
  let banks := canonicalLeafPreparationBanks depth
  let native := canonicalLeafOnlineBank depth
  let hLevel := (server_leaf_level_lt_clog ht b).le
  let summary := canonicalLeafSummaryBank depth level hLevel
  have hDepth := server_leaf_level_lt_clog ht b
  have hStage := (Nat.mul_le_mul_right jStar (Nat.succ_le_of_lt hDepth)).trans_lt hJ
  have hStored : Fits W (2 ^ storageBits (firstTreeStage n) jStar level) := by
    apply hb.stored
    have h := leaf_depth_le_height (tree t) (leaves t b)
    rw [tree_leafDepth ht b] at h
    exact h
  have hD : truncationBlocks j jStar ≤ span := by
    have hbJ : j ≤ firstTreeStage n := u.stage_eq.trans_le (Nat.sub_le ..)
    have hPow := Nat.pow_le_pow_right two_pos ((Nat.sub_le j jStar).trans hbJ)
    have hBlk : truncationBlocks j jStar ≤ lagrangeWidth (firstTreeStage n) := by
      unfold truncationBlocks at hPow ⊢
      unfold lagrangeWidth
      rw [pow_succ]
      have hPos := Nat.two_pow_pos (firstTreeStage n)
      omega
    exact hBlk.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans hb.selector.room.completion)
  have hSummary : H + 8 * span + truncationBlocks j jStar ≤ H + n := by
    have hSpan : 9 * span ≤ n :=
      (Nat.mul_le_mul_right span (by unfold answerScratchSliceCount; omega : 9 ≤ answerScratchSliceCount depth)).trans
        (answer_scratch_slices_words_le ..)
    omega
  apply online_leaf_preparation_execBounded banks Legacy.lem_tower Legacy.prop_truncation hStar hj hu _ _
    hStage hb.width_pos hb.selector.initial_stage hb.selector.components hb.selector.initial_width hb.selector.field
    hb.prefix_shift hb.selector.room.count hb.selector.scratch le_rfl
    (hb.selector.room.component level hLevel H) hb.selector.room.moduli
  intro i origin x hx hComp hp hv κ p hSlot
  obtain ⟨a, ha, haFrame, haComp, haValid, _, haSummary, haWeight⟩ := hCommon i origin x hx hComp hp hv κ p hSlot
  obtain ⟨y, hy, hyFrame, hyOccupied, hyBase, _, hyRegs⟩ := common_leaf_probe_setup_execBounded
    u (treeConfiguration hStar) hj banks.fold native banks.component (summary 0) (summary 1)
    (canonical_leaf_online_bank_injective depth) (canonical_online_fold_separate depth)
    (canonical_online_inputs_separate hLevel) _ value query κ p haFrame hb.width_pos hStored hSlot
    haComp haSummary.base_eq haSummary.count_eq (hb.selector.scratch.of_le hSummary) hSummary haSummary.words haWeight
  refine ⟨y, ha.seq hy, hyFrame, (hyRegs _ (canonical_online_valid_separate depth)).trans haValid, hyOccupied, ?_⟩
  rw [hyBase]
  exact (show answerLeafHeader .online W n jStar level ≤ H from (Nat.le_succ _).trans (Nat.le_add_right ..)).trans
    (Nat.le_add_right H _)

end DesignPIR.Lib.RTreeTime
