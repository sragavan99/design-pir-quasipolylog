import DesignPIR.Lib.RTimingFacts.Tree
import DesignPIR.Lib.RTimingFacts.Truncation
import DesignPIR.Lib.RTimingFacts.TreeOrder

namespace DesignPIR.Lib.RTimingFacts

open Finset

theorem maskCoord_val_eq_rank {N e k : ℕ} (s : MaskCoordinate (Fin N) e k) :
    (TreeClient.maskCoord N e k s).val = timingSetRank (e * k) s.val := by
  classical
  let E := TreeClient.maskCoord N e k
  have he : ∀ x : MaskCoordinate (Fin N) e k,
      timingSetBefore x.val s.val ↔ E x < E s :=
    fun x => (TreeClient.maskCoord_lt_maskCoord_iff x s).symm
  have hc := Fintype.card_congr (E.subtypeEquiv (p := fun x => timingSetBefore x.val s.val)
    (q := fun i => i < E s) he)
  have hi : Fintype.card {i // i < E s} = (E s).val :=
    Fintype.card_fin_lt_of_le (E s).isLt.le
  rw [hi] at hc
  change (E s).val = _
  rw [← hc, timingSetRank, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, x.val.property⟩,
        x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (mem_filter.mp (mem_filter.mp x.property).1).2⟩,
        (mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem treeMaskCoord_val_eq_rank {X : Type} {N e k : ℕ} (position : X ≃ Fin N)
    (s : MaskCoordinate X e k) :
    (TreeBuild.maskCoord position e k s).val = timingMaskRank position s :=
  maskCoord_val_eq_rank (TreeBuild.renameMask position e k s)

/-- Numerical conventions attached to the current task's ordered coordinates. -/
noncomputable def taskOrder {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j) :
    TimingMaskedOrder u.Alphabet u.X u.I u.O where
  alphabetBits := (depirLevelBounds J jStar level).alphabetLog
  letter x := (u.letterCoord x).val
  regionCount := (depirLevelBounds J jStar level).componentCount
  component x := (u.componentCoord x).val
  targetLength := TreeBuild.targetLength J jStar level
  target := u.targetCoord
  outputCount := TreeBuild.outputCount J jStar level
  output := u.outputCoord

theorem taskOrder_ordersCoordinates {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j) :
    (taskOrder u).OrdersCoordinates u.queryCoord u.answerCoord := by
  constructor
  · intro s
    exact treeMaskCoord_val_eq_rank u.targetCoord s
  · intro o s
    let e := TreeBuild.selectorDegree jStar level
    let C := TreeBuild.maskCoord u.targetCoord e j
    have hl : TreeClient.maskLength (TreeBuild.targetLength J jStar level) (e * j) =
        Fintype.card (MaskCoordinate u.X e j) :=
      (Fintype.card_fin _).symm.trans (Fintype.card_congr C).symm
    change (C s).val + _ * (u.outputCoord o).val = _
    rw [treeMaskCoord_val_eq_rank, hl]
    ac_rfl

theorem root_taskOrder (n jStar : ℕ) :
    taskOrder (TreeBuild.root n jStar) = timingRootOrder (firstTreeStage n) := by
  unfold taskOrder timingRootOrder
  rfl

theorem rootTask_eq_timingRootTask (n : ℕ) :
    TreeBuild.rootTask n = timingRootTask n (firstTreeStage n) := rfl

theorem taskSummaries_usesTimingLayout {n J jStar level j : ℕ}
    (u : TreeBuild.TaskAt n J jStar level j) (hStar : 1 ≤ jStar) (hj : jStar < j) :
    (u.summaries (treeConfiguration hStar) hj).UsesTimingLayout
      (timingTruncation hStar hj).truncation.data (taskOrder u).letter := by
  let : Nonempty u.Alphabet := Fintype.card_pos_iff.mp (by have := u.alphabet_card_ge_two; omega)
  let letter := u.letterCoord.trans (finCongr u.alphabet_card.symm)
  exact summaryFamily_usesTimingLayout (timingTruncation hStar hj).truncation.valid letter
    (u.alphabet_card.symm ▸ Nat.one_le_two_pow)

theorem childComponentCoord_timingChildRegion {n J jStar level j : ℕ}
    (u : TreeBuild.TaskAt n J jStar level j) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (c : u.I × TabulationPair u.Alphabet (timingTruncation hStar hj).truncation.labels) :
    (u.childComponentCoord (treeConfiguration hStar) hj c).val =
      ((taskOrder u).child (timingTruncation hStar hj) u.queryCoord u.answerCoord).component c := by
  change _ = timingChildRegion _ _ _
  unfold timingChildRegion
  change _ + _ * _ = _
  congr 1
  exact pairAddress_timingValue (timingTruncation hStar hj) hStar
    (Summaries.pathCode_injective _ hj ((timingNodeChoice_eq ▸ (timingTruncation hStar hj).trace_nodes)))
    u.letterCoord.toEmbedding c.2

theorem child_taskOrder {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j)
    (hStar : 1 ≤ jStar) (hj : jStar < j) :
    taskOrder (u.child (treeConfiguration hStar) hj) =
      (taskOrder u).child (timingTruncation hStar hj) u.queryCoord u.answerCoord := by
  unfold taskOrder TimingMaskedOrder.child
  congr 1
  · change (depirLevelBounds J jStar (level + 1)).componentCount =
      (depirLevelBounds J jStar level).componentCount *
        tabulationPairBound j jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog)
    rw [depirLevelBounds, u.stage_eq]
  · exact funext (childComponentCoord_timingChildRegion u hStar hj)

end DesignPIR.Lib.RTimingFacts
