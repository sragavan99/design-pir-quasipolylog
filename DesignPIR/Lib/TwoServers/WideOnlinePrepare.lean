import DesignPIR.Lib.TwoServers.WideOnlineFinish
import DesignPIR.Lib.TwoServers.WideSummary

/-! # Prepare a canonical pair and evaluate the online server's stored contribution -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables

private def onlineSummaryBaseCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.const 32 (lagrangeWidth jStar + 1))) <|
  .seq (.op (.bin .mul 32 32 14)) <|
  .seq (.op (.bin .add 29 23 32)) <|
  .seq (.op (.const 33 jStar)) <|
  .seq (.op (.bin .sub 33 11 33)) <|
  .seq (.op (.bin .add 33 33 33)) (.op (.bin .add 29 29 33))

private theorem onlineSummaryBaseCode_execBounded {W L H J jStar : ℕ} {x : Data 160}
    (h11 : x.regs 11 = J) (h14 : x.regs 14 = truncationBlocks J jStar)
    (h23 : x.regs 23 = twoPrepGeometryBase H J jStar) (hf : Fits W (twoPrepGeometryEnd H J jStar)) :
    ∃ y, ExecBounded W L (onlineSummaryBaseCode jStar) x y 7 ∧ y.mem = x.mem ∧
      y.regs 29 = twoPrepGeometryEnd H J jStar ∧
      ∀ r : Fin 160, r.val < 32 → r ≠ 29 → y.regs r = x.regs r := by
  let g := twoPrepGeometryBase H J jStar
  let row := lagrangeWidth jStar + 1
  let d := truncationBlocks J jStar
  let depth := J - jStar
  let ancestry := twoPrepAncestryBase H J jStar
  have hGeo : g + row * d = ancestry := by
    dsimp [g, row, d, ancestry, twoPrepAncestryBase, emitPathGeometryWords, truncationBlocks]
    ring
  have hEnd : ancestry + (depth + depth) = twoPrepGeometryEnd H J jStar := by
    unfold twoPrepGeometryEnd
    dsimp [ancestry, depth]
    omega
  have hfitA : Fits W ancestry := hf.of_le (by rw [← hEnd]; omega)
  have hfitRows : Fits W (row * d) := hfitA.of_le (by rw [← hGeo]; omega)
  have hfitRow : Fits W row := hfitRows.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hfitCut : Fits W jStar := hfitRow.of_le (by
    dsimp [row, lagrangeWidth]
    have h := Nat.lt_two_pow_self (n := jStar + 1)
    omega)
  have hfitDepth : Fits W depth := hf.of_le (by rw [← hEnd]; omega)
  have hfitTwice : Fits W (depth + depth) := hf.of_le (by rw [← hEnd]; omega)
  have hfitA' : Fits W (g + row * d) := hGeo.symm ▸ hfitA
  have hEnd' : g + row * d + (depth + depth) = twoPrepGeometryEnd H J jStar := by rw [hGeo, hEnd]
  have hfitEnd' : Fits W (g + row * d + (depth + depth)) := hEnd'.symm ▸ hf
  have hi : ∃ y, ExecWithin W (onlineSummaryBaseCode jStar) x y 7 ∧ y.mem = x.mem ∧
      y.regs 29 = twoPrepGeometryEnd H J jStar ∧
      ∀ r : Fin 160, r.val < 32 → r ≠ 29 → y.regs r = x.regs r := by
    unfold onlineSummaryBaseCode
    wram_exec [h14, h11, h23, hfitCut, hfitDepth, hfitTwice, hfitRow, hfitRows, hfitA', hfitEnd']
    refine ⟨rfl, ?_, ?_⟩
    · change g + row * d + (depth + depth) = _
      rw [hGeo, hEnd]
    · intro r hr h29
      have hn (i : Fin 160) (hi : 32 ≤ i.val) : r ≠ i := by rintro rfl; omega
      simp [h29, hn 32 (by decide), hn 33 (by decide)]
  obtain ⟨y, hy, hyPost⟩ := hi
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by simp [onlineSummaryBaseCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy, hyPost⟩

private noncomputable def wideOnlineValidCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (onlineSummaryBaseCode jStar) <| .seq (wideSummaryCode jStar) (.op (.copy 23 29))

/-- Reject unused pair codes. The valid branch produces the array consumed by the fixed reader. -/
noncomputable def wideOnlineContributionCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (widePairRankCode jStar) <|
    .seq (.branch (.eq 4 5) (wideOnlineValidCode jStar) (.op (.copy 4 4)))
      (wideOnlineFinishCode jStar)

def wideOnlineContributionTime (J jStar genTime : ℕ) : ℕ :=
  widePairRankSteps J jStar + (wideSummaryTime J jStar genTime + 9 + wideOnlineFinishSteps J jStar)

private theorem onlineQuery_holds {W n jStar : ℕ} {x : Data 160} {b : Fin 2}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))}
    {stored : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar)}
    (hW : 0 < W) (hI : ServerInputInvariant false W n jStar
      ([n, b.val] ++ pack W q ++ pack W stored) (x.comap twoServerBank)) :
    Block.HoldsList 3 (pack W q) x.mem := by
  have hpack := Data.init_realizes_append (r := 64) [n, b.val] (pack W q) (pack W stored)
  intro i
  change (x.comap twoServerBank).mem (3 + i.val) = _
  rw [hI.readOnly]
  · exact hpack i
  · have hi : i.val < packedWordCount W (TwoClient.queryLength (firstTreeStage n)) := calc
      i.val < (pack W q).length := i.isLt
      _ = _ := by rw [RamKit.length_pack hW, ← TwoClient.query_length_eq_card]
    unfold serverOutputHeader serverPayloadBase
    omega

set_option maxHeartbeats 1800000 in
/-- A valid candidate's canonical summary certificate and a frontier for its workspace
suffice for the full online fold callback. -/
theorem wideOnlineContributionCode_spec {W L n jStar genTime : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (b : Fin 2) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (stored : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar))
    (hWidth : lagrangeWidth (firstTreeStage n) < W) (hDegree : stageFieldDegree (firstTreeStage n) < W)
    (hSummary : summaryLength jStar 2 ≤ W) (hScan : Fits W (scannedPairs (firstTreeStage n) jStar))
    (hCoord : Fits W (2 * (lagrangeWidth (firstTreeStage n) + 1) *
      TwoClient.tableLength (lagrangeWidth (firstTreeStage n)) (firstTreeStage n)))
    (hPayload : Fits W (payloadLength false n jStar))
    (hFit : Fits W (twoSummaryWorkspaceEnd (firstTreeStage n) jStar
      (twoPrepGeometryEnd (serverOutputHeader false W n jStar + 1 +
        packedWordCount W (TwoClient.answerLength (firstTreeStage n))) (firstTreeStage n) jStar)))
    (hBelow : twoSummaryWorkspaceEnd (firstTreeStage n) jStar
      (twoPrepGeometryEnd (serverOutputHeader false W n jStar + 1 +
        packedWordCount W (TwoClient.answerLength (firstTreeStage n))) (firstTreeStage n) jStar) ≤ L)
    (hGen : let J := firstTreeStage n
      let H := serverOutputHeader false W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      let base := twoPrepGeometryEnd H J jStar
      let ws := twoSummaryWorkspace J jStar base (twoPathRoot H) (twoPrepGeometryBase H J jStar + truncationBlocks J jStar)
      ∀ p : TabulationPair F2 T.labels,
        TwoSummaryGeneratorSpec W L genTime ws T.construction p.1
          (TwoSummaryGeneratorMemory ws (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val) J)) :
    WideServerContributionSpecBounded twoServerBank false W L n jStar
      (wideOnlineContributionTime (firstTreeStage n) jStar genTime) _
      ([n, b.val] ++ pack W q ++ pack W stored) (onlineContribution hjStar hJ T stored q)
      (wideOnlineContributionCode jStar) := by
  intro i x hi hx hxI hxP
  let J := firstTreeStage n
  let H := serverOutputHeader false W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
  let d := truncationBlocks J jStar
  let g := twoPrepGeometryBase H J jStar
  let base := twoPrepGeometryEnd H J jStar
  let ws := twoSummaryWorkspace J jStar base (twoPathRoot H) (g + d)
  let k : Fin (scannedPairs J jStar) := ⟨i, hi⟩
  let input := [n, b.val] ++ pack W q ++ pack W stored
  let value := onlineContribution hjStar hJ T stored q
  have hW : 0 < W := by omega
  have hField : 2 * J + 2 < W := by change stageFieldDegree J < W at hDegree; unfold stageFieldDegree at hDegree; omega
  have hBaseLe : base ≤ twoSummaryWorkspaceEnd J jStar base := by unfold twoSummaryWorkspaceEnd; omega
  have hGBase : g ≤ base := by dsimp [g, base, twoPrepGeometryEnd, twoPrepAncestryBase]; omega
  have hHG : H ≤ g := (Nat.le_succ H).trans ((Nat.le_add_right (twoPathRoot H) _).trans (Nat.le_add_right _ _))
  have hHeader : serverOutputHeader false W n jStar ≤ H := by dsimp [H]; omega
  have hBase := hFit.of_le hBaseLe
  have hCoordFrame {y : Data 160}
      (hr : ∀ r : Fin 160, r.val ≤ 22 → r.val < 3 ∨ r = 5 ∨ 10 ≤ r.val → y.regs r = x.regs r) :
      ContributionRegs i (scannedPairs J jStar) (serverOutputHeader false W n jStar + 1) (y.comap twoServerBank) :=
    ⟨(hr 0 (by decide) (by decide)).trans hx.index_eq, (hr 1 (by decide) (by decide)).trans hx.limit_eq,
      (hr 2 (by decide) (by decide)).trans hx.base_eq, (hr 5 (by decide) (by decide)).trans hx.increment_eq⟩
  have hInputFrame {y : Data 160} (hm : ∀ a < H, y.mem a = x.mem a)
      (hr : ∀ r : Fin 160, 10 ≤ r.val → r.val ≤ 22 → y.regs r = x.regs r) :
      ServerInputInvariant false W n jStar input (y.comap twoServerBank) :=
    ⟨hxI.saved.of_metadata_frame (fun r h₁ h₂ => hr (twoServerBank r) h₁ h₂),
      fun a ha => (hm a (ha.trans_le hHeader)).trans (hxI.readOnly a ha)⟩
  have hPrefixFrame {y : Data 160} (hm : ∀ a < H, y.mem a = x.mem a) :
      Block.HoldsList (serverOutputHeader false W n jStar + 1) (pack W (contributionPrefix value i)) y.mem := by
    intro j
    have hj : j.val < packedWordCount W (TwoClient.answerLength J) := calc
      j.val < (pack W (contributionPrefix value i)).length := j.isLt
      _ = _ := by rw [RamKit.length_pack hW, ← TwoClient.answer_length_eq_card]
    exact (hm _ (Nat.add_lt_add_left hj _)).trans (hxP j)
  obtain ⟨a, ha, haMem, haRegs, haData⟩ := widePairRankCode_execBounded hjStar hJ T k
    hField hWidth hScan hCoord hBase (hBaseLe.trans hBelow) hx.index_eq hxI.saved.scratch_eq
    hxI.saved.stage_eq hx.increment_eq hxI.saved.blocks_eq hxI.saved.shared_eq
  have haFrame (r : Fin 160) (hr : r.val ≤ 22) (hf : r.val < 3 ∨ r = 5 ∨ 10 ≤ r.val) : a.regs r = x.regs r := by
    apply haRegs r hr <;> rintro rfl <;> rcases hf with hf | hf | hf <;> contradiction
  have haR := hCoordFrame haFrame
  have haI := hInputFrame haMem (fun r hr hr' => haFrame r hr' (Or.inr (Or.inr hr)))
  have hStageOne : a.regs 5 = 1 := haR.increment_eq
  have hValid (p : TabulationPair F2 T.labels) (hd : WideRankedPairData H T p a) :
      ∃ y, ExecBounded W L (wideOnlineValidCode jStar) a y (wideSummaryTime J jStar genTime + 8) ∧
        (∀ z < H, y.mem z = a.mem z) ∧
        (∀ r : Fin 160, r.val ≤ 22 → y.regs r = a.regs r) ∧
        Fits W (y.regs 23 + d) ∧ y.regs 23 + d ≤ L ∧
        ∀ ν : Fin d, y.mem (y.regs 23 + ν.val) =
          (TwoBuild.bitCode ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord J u)))).val := by
    obtain ⟨z, hz, hzMem, hzBase, hzRegs⟩ := onlineSummaryBaseCode_execBounded (L := L)
      haI.saved.stage_eq haI.saved.blocks_eq hd.geometry hBase
    have hpos : z.regs 24 + TwoSummaryPositionWords J jStar ≤ base := by
      rw [hzRegs 24 (by decide) (by decide), hd.positions]
      change (g + d) + d * lagrangeWidth jStar ≤ base
      have he : base = g + (lagrangeWidth jStar + 1) * d + 2 * (J - jStar) := by
        simp only [base, twoPrepGeometryEnd, twoPrepAncestryBase, emitPathGeometryWords, truncationBlocks, g, d]
        ring
      rw [he]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (lagrangeWidth jStar) d]
      omega
    have hPosCorrect : z.regs 24 = g + d := (hzRegs 24 (by decide) (by decide)).trans hd.positions
    have hPathCorrect : z.regs 30 = twoPathRoot H := (hzRegs 30 (by decide) (by decide)).trans hd.path
    have hzData : WideRankedPairData H T p z := {
      coordinate := (hzRegs 3 (by decide) (by decide)).trans hd.coordinate
      path := hPathCorrect
      pathSpan := (hzRegs 31 (by decide) (by decide)).trans hd.pathSpan
      preorder := hzMem.symm ▸ hd.preorder
      geometry := (hzRegs 23 (by decide) (by decide)).trans hd.geometry
      positions := hPosCorrect
      geometryWords := hzMem.symm ▸ hd.geometryWords
      sharedMask := (hzRegs 26 (by decide) (by decide)).trans hd.sharedMask
      sharedWord := by rw [hzRegs 27 (by decide) (by decide), hzRegs 26 (by decide) (by decide)]; exact hd.sharedWord
      answerMask := (hzRegs 28 (by decide) (by decide)).trans hd.answerMask }
    have hQuery : 3 + (pack W q).length ≤ base := by
      have hqp : 3 + (pack W q).length = serverPayloadBase W n := by
        rw [RamKit.length_pack hW, ← TwoClient.query_length_eq_card, serverPayloadBase]
      rw [hqp]
      exact (Nat.le_add_right _ _).trans (hHeader.trans (hHG.trans hGBase))
    have hzPacked : Block.HoldsList 3 (pack W q) z.mem := by rw [hzMem]; exact onlineQuery_holds hW haI
    let path := decodedPathOfTrace (J - jStar) (T.construction.label p.1).val
    let ready := TwoSummaryGeneratorMemory ws path J
    have hTree : ws.tree + path.workspaceWords.length ≤ base := by
      rw [show ws.tree = twoPathRoot H from rfl, show path.workspaceWords.length = nodeWorkspaceWords jStar (J - jStar) from
        twoSummaryGenerator_tree_length T p.1]
      exact (twoPathRoot_workspace_le_stack hJ.le).trans ((Nat.le_add_right _ _).trans hGBase)
    have hGen' : TwoSummaryGeneratorSpec W L genTime (twoSummaryWorkspace J jStar base (z.regs 30) (z.regs 24))
        T.construction p.1 ready := by rw [hPathCorrect, hPosCorrect]; exact hGen p
    have hMemReady : ∀ mem, (∀ i < base, mem i = z.mem i) → EntryModuliAt ws.moduli J mem → ready mem := by
      intro mem hm hmMod
      refine ⟨?_, hmMod⟩
      intro j
      change mem (ws.tree + j.val) = _
      have hj : j.val < path.workspaceWords.length := j.isLt
      rw [hm _ (by omega)]
      exact hzData.preorder j
    have hStable : ∀ mem after, ready mem →
        (∀ u, OutsideWords ws.scratch ws.scratchWords u → after u = mem u) → ready after := by
      intro mem after hready hframe
      apply hready.frame (Or.inr ?_) (Or.inl ?_) hframe
      · exact hTree.trans (Nat.le_add_right _ _)
      · rfl
    have hStore : ∀ mem i v, ready mem → base ≤ i → i < base + d → Fits W v → ready (Function.update mem i v) := by
      intro mem i v hready hil hiu _
      exact hready.store (Or.inr hTree) (Or.inl (Nat.le_add_right _ _)) hil hiu
    obtain ⟨t, ht, htSummaries, htMem, htRegs⟩ := wideSummaryCode_execBounded hjStar hJ.le hWidth.le hDegree hSummary
      ((hzRegs 5 (by decide) (by decide)).trans hStageOne)
      ((hzRegs 11 (by decide) (by decide)).trans haI.saved.stage_eq)
      ((hzRegs 14 (by decide) (by decide)).trans haI.saved.blocks_eq) hzBase hzData hQuery hzPacked hpos hFit hBelow
      hGen' (by rw [hPathCorrect, hPosCorrect]; exact hMemReady)
      (by rw [hPathCorrect, hPosCorrect]; exact hStable) hStore
    have htBase : t.regs 29 = base := (htRegs 29 (by decide)).trans hzBase
    let y := t.set 23 base
    have hy : ExecBounded W L (.op (.copy 23 29) : Code Basis.standard 160) t y 1 := by
      have hc : ExecBounded W L (.op (.copy 23 29) : Code Basis.standard 160) t (t.set 23 (t.regs 29)) 1 :=
        ExecBounded.copy
      simpa only [y, htBase] using hc
    have hOutput : base + d ≤ twoSummaryWorkspaceEnd J jStar base := Nat.le_add_right _ _
    refine ⟨y, (hz.seq (ht.seq hy)).mono ?_, ?_, ?_, hFit.of_le hOutput, hOutput.trans hBelow, htSummaries⟩
    · change 7 + (wideSummaryTime J jStar genTime + 1) ≤ wideSummaryTime J jStar genTime + 8
      omega
    · intro i hi
      exact (htMem i (hi.trans_le (hHG.trans hGBase))).trans (congrFun hzMem i)
    · intro r hr
      have h23 : r ≠ 23 := by rintro rfl; omega
      exact (Data.set_regs_of_ne h23 _).trans ((htRegs r (by omega)).trans (hzRegs r (by omega) (by rintro rfl; omega)))
  have hPrep : ∃ y, ExecBounded W L (.branch (.eq 4 5) (wideOnlineValidCode jStar) (.op (.copy 4 4))) a y
      (wideSummaryTime J jStar genTime + 9) ∧ (∀ z < H, y.mem z = a.mem z) ∧
      (∀ r : Fin 160, r.val ≤ 22 → y.regs r = a.regs r) ∧ WideOnlineSummaryAt (W := W) (L := L) hjStar hJ T q k y := by
    cases hc : pairAt (canonicalPairIndex hjStar hJ T) k with
    | none =>
      rw [hc] at haData
      have hBad : ¬ (Cond.eq (4 : Fin 160) 5).Holds a := by simp [Cond.holds_eq, haData.1, hStageOne]
      have hSkip : ExecBounded W L (.op (.copy 4 4) : Code Basis.standard 160) a a 1 := by
        have h : a.set 4 (a.regs 4) = a := by ext r <;> simp [Data.set]
        simpa only [h] using (ExecBounded.copy (w := W) (L := L) (B := Basis.standard) (d := 4) (s := 4) (x := a))
      refine ⟨a, (ExecBounded.branch_neg hBad hSkip).mono (by omega), fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      unfold WideOnlineSummaryAt
      rw [hc]
      exact haData
    | some p =>
      rw [hc] at haData
      have hGood : (Cond.eq (4 : Fin 160) 5).Holds a := by rw [Cond.holds_eq, haData.1, hStageOne]
      obtain ⟨y, hy, hyMem, hyRegs, hyFit, hyBelow, hyWords⟩ := hValid p haData.2
      refine ⟨y, ExecBounded.branch_pos hGood hy, hyMem, hyRegs, ?_⟩
      unfold WideOnlineSummaryAt
      rw [hc]
      exact ⟨(hyRegs 4 (by decide)).trans haData.1, (hyRegs 3 (by decide)).trans haData.2.coordinate,
        hyFit, hyBelow, hyWords⟩
  obtain ⟨y, hy, hyMem, hyRegs, hyReady⟩ := hPrep
  have hyR := hCoordFrame (fun r hr hf => (hyRegs r hr).trans (haFrame r hr hf))
  have hyBefore (i : ℕ) (hi : i < H) := (hyMem i hi).trans (haMem i hi)
  have hyI := hInputFrame hyBefore (fun r hr hr' => (hyRegs r hr').trans (haFrame r hr' (Or.inr (Or.inr hr))))
  obtain ⟨z, hz, hzRegs, hzMem, hzCoord, hzValue⟩ := wideOnlineFinishCode_execBounded hjStar hJ T b q stored
    hW hPayload (hBase.of_le (hHeader.trans (hHG.trans hGBase)))
    (hHeader.trans (hHG.trans (hGBase.trans (hBaseLe.trans hBelow)))) k y hyR hyI hyReady
  have hzBefore (i : ℕ) (hi : i < H) := (congrFun hzMem i).trans (hyBefore i hi)
  have hzFrame (r : Fin 160) (hr : r.val ≤ 22) (hf : r.val < 3 ∨ r = 5 ∨ 10 ≤ r.val) : z.regs r = x.regs r := by
    have hf' : r.val < 4 ∨ r = 5 ∨ 10 ≤ r.val := hf.imp (fun h => by omega) id
    exact (hzRegs r hr hf').trans ((hyRegs r hr).trans (haFrame r hr hf))
  exact ⟨z, ha.seq (hy.seq hz), hCoordFrame hzFrame,
    hInputFrame hzBefore (fun r hr hr' => hzFrame r hr' (Or.inr (Or.inr hr))),
    hPrefixFrame hzBefore, hzCoord, hzValue⟩

end DesignPIR.Lib.TwoServers
