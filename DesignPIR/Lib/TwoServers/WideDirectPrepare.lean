import DesignPIR.Lib.TwoServers.WideSummary
import DesignPIR.Lib.TwoServers.WideDirectArrays
import DesignPIR.Lib.TwoServers.CanonicalWideRegion

/-! # Prepare the retained geometry, summaries and multipliers for a direct pair -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables

private noncomputable def wideDirectValidCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (wideTerminalWeightsWithEndCode jStar) <|
    .seq (wideSummaryCode jStar) (.op (.copy 24 29))

noncomputable def wideDirectPrepareCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (widePairRankCode jStar) <|
    .branch (.eq 4 5) (wideDirectValidCode jStar) (.op (.copy 4 4))

def wideDirectPrepareTime (J jStar genTime : ℕ) : ℕ :=
  widePairRankSteps J jStar +
    (wideTerminalWeightsWithEndSteps J jStar + (wideSummaryTime J jStar genTime + 1) + 2)

private theorem directQuery_holds {W n jStar : ℕ} {x : Data 160} {b : Fin 2}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))} {db : Bits n}
    (hW : 0 < W) (hI : ServerInputInvariant true W n jStar
      ([n, b.val] ++ pack W q ++ pack W db) (x.comap twoServerBank)) :
    Block.HoldsList 3 (pack W q) x.mem := by
  have hpack := Data.init_realizes_append (r := 64) [n, b.val] (pack W q) (pack W db)
  intro i
  change (x.comap twoServerBank).mem (3 + i.val) = _
  rw [hI.readOnly]
  · exact hpack i
  · have hi : i.val < (pack W q).length := i.isLt
    have heq : (pack W q).length = packedWordCount W (TwoClient.queryLength (firstTreeStage n)) := by
      rw [RamKit.length_pack hW, ← TwoClient.query_length_eq_card]
    unfold serverOutputHeader serverPayloadBase
    omega

set_option maxHeartbeats 2200000 in
theorem wideDirectPrepareCode_spec {W L n jStar genTime : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (hWidth : lagrangeWidth (firstTreeStage n) < W)
    (hDegree : stageFieldDegree (firstTreeStage n) < W)
    (hSummary : summaryLength jStar 2 ≤ W)
    (hScan : Fits W (scannedPairs (firstTreeStage n) jStar))
    (hCoord : Fits W (2 * (lagrangeWidth (firstTreeStage n) + 1) *
      TwoClient.tableLength (lagrangeWidth (firstTreeStage n)) (firstTreeStage n)))
    (hFit : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      Fits W (twoSummaryWorkspaceEnd J jStar (twoTerminalWeightsEnd H J jStar)))
    (hBelow : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      twoSummaryWorkspaceEnd J jStar (twoTerminalWeightsEnd H J jStar) ≤ L)
    (hGen : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      let base := twoTerminalWeightsEnd H J jStar
      let ws := twoSummaryWorkspace J jStar base (twoPathRoot H)
        (twoPrepGeometryBase H J jStar + truncationBlocks J jStar)
      ∀ p : TabulationPair F2 T.labels,
        TwoSummaryGeneratorSpec W L genTime ws T.construction p.1
          (TwoSummaryGeneratorMemory ws (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val) J)) :
    WideDirectPairArrayPrepareSpec twoServerBank W L (wideDirectPrepareTime (firstTreeStage n) jStar genTime)
      hjStar hJ T b db q (wideDirectPrepareCode jStar) := by
  intro k x hx hxI hxP
  let J := firstTreeStage n
  let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
  let d := truncationBlocks J jStar
  let g := twoPrepGeometryBase H J jStar
  let mod := twoTerminalModulusBase H J jStar
  let out := twoTerminalWeightsBase H J jStar
  let base := twoTerminalWeightsEnd H J jStar
  let last := twoSummaryWorkspaceEnd J jStar base
  let ws := twoSummaryWorkspace J jStar base (twoPathRoot H) (g + d)
  let input := [n, b.val] ++ pack W q ++ pack W db
  let value := directContribution hjStar hJ T db q
  change Fits W last at hFit
  change last ≤ L at hBelow
  have hW : 0 < W := by omega
  have hField : 2 * J + 2 < W := by
    change stageFieldDegree J < W at hDegree
    unfold stageFieldDegree at hDegree
    omega
  have hGeomLen : emitPathGeometryWords jStar (J - jStar) = d + d * lagrangeWidth jStar := by
    rfl
  have hGeom : g + (d + d * lagrangeWidth jStar) ≤ mod := by
    rw [← hGeomLen]
    exact Nat.le_add_right _ _
  have hBaseLe : base + d ≤ last := Nat.le_add_right _ _
  have hOutLe : out + d ≤ base := by dsimp [base, out, twoTerminalWeightsEnd, d]; omega
  have hModLe : mod ≤ out := by dsimp [out, twoTerminalWeightsBase]; omega
  have hGMod : g ≤ mod := (Nat.le_add_right _ _).trans hGeom
  have hHG : H ≤ g :=
    (Nat.le_succ H).trans ((Nat.le_add_right (twoPathRoot H) _).trans (Nat.le_add_right _ _))
  have hHMod := hHG.trans hGMod
  have hMBase := hModLe.trans ((Nat.le_add_right _ _).trans hOutLe)
  have hBL := (Nat.le_add_right base d).trans hBaseLe
  have hfBase := hFit.of_le hBL
  have hBelowBase := hBL.trans hBelow
  have hHeader : serverOutputHeader true W n jStar ≤ H := by dsimp [H]; omega
  have hTree : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ mod := by
    exact (twoPathRoot_workspace_le_stack hJ.le).trans ((Nat.le_add_right _ _).trans hGMod)
  have hFrame {y : Data 160} (hm : ∀ a < H, y.mem a = x.mem a)
      (hr : ∀ r : Fin 160, r.val ≤ 22 → r ≠ 3 → r ≠ 4 → y.regs r = x.regs r) :
      ContributionRegs k.val (scannedPairs J jStar) (serverOutputHeader true W n jStar + 1) (y.comap twoServerBank) ∧
      ServerInputInvariant true W n jStar input (y.comap twoServerBank) ∧
      Block.HoldsList (serverOutputHeader true W n jStar + 1) (pack W (contributionPrefix value k.val)) y.mem := by
    refine ⟨⟨(hr 0 (by decide) (by decide) (by decide)).trans hx.index_eq,
      (hr 1 (by decide) (by decide) (by decide)).trans hx.limit_eq,
      (hr 2 (by decide) (by decide) (by decide)).trans hx.base_eq,
      (hr 5 (by decide) (by decide) (by decide)).trans hx.increment_eq⟩, ?_, ?_⟩
    · exact ⟨hxI.saved.of_metadata_frame (fun r hlo hhi => hr (twoServerBank r) hhi
        (by intro he; have hv := congrArg Fin.val he; change r.val = 3 at hv; omega)
        (by intro he; have hv := congrArg Fin.val he; change r.val = 4 at hv; omega)),
        fun a ha => (hm a (ha.trans_le hHeader)).trans (hxI.readOnly a ha)⟩
    · intro i
      have heq : (pack W (contributionPrefix value k.val)).length =
          packedWordCount W (TwoClient.answerLength J) := by
        rw [RamKit.length_pack hW, ← TwoClient.answer_length_eq_card]
      have hi : i.val < packedWordCount W (TwoClient.answerLength J) := i.isLt.trans_le (le_of_eq heq)
      exact (hm _ (Nat.add_lt_add_left hi _)).trans (hxP i)
  obtain ⟨a, ha, haMem, haRegs, haData⟩ := widePairRankCode_execBounded hjStar hJ T k
    hField hWidth hScan hCoord (hfBase.of_le hMBase) (hMBase.trans hBelowBase)
    hx.index_eq hxI.saved.scratch_eq hxI.saved.stage_eq hx.increment_eq hxI.saved.blocks_eq hxI.saved.shared_eq
  obtain ⟨haR, haI, haP⟩ := hFrame haMem haRegs
  have haOne : a.regs 5 = 1 := haR.increment_eq
  have hTime : 1 + 2 ≤ wideTerminalWeightsWithEndSteps J jStar + (wideSummaryTime J jStar genTime + 1) + 2 := by omega
  cases hc : pairAt (canonicalPairIndex hjStar hJ T) k with
  | none =>
    rw [hc] at haData
    have hBad : ¬ (Cond.eq (4 : Fin 160) 5).Holds a := by simp [Cond.holds_eq, haData.1, haOne]
    have hSkip : ExecBounded W L (.op (.copy 4 4) : Code Basis.standard 160) a a 1 := by
      have h : a.set 4 (a.regs 4) = a := by ext r <;> simp [Data.set]
      simpa only [h] using (ExecBounded.copy (w := W) (L := L) (B := Basis.standard) (d := 4) (s := 4) (x := a))
    exact ⟨a, ha.seq ((ExecBounded.branch_neg hBad hSkip).mono hTime), haR, haI, haP, haData⟩
  | some p =>
    rw [hc] at haData
    obtain ⟨haFlag, hd⟩ := haData
    have hGood : (Cond.eq (4 : Fin 160) 5).Holds a := by rw [Cond.holds_eq, haFlag, haOne]
    let trace := (T.construction.label p.1).val
    let path := decodedPathOfTrace (J - jStar) trace
    let ready := TwoSummaryGeneratorMemory ws path J
    have hShape := geometryWorkspace_decodedPathOfTrace T.valid.1 trace (T.construction.label p.1).property
    obtain ⟨z, hz, hzOut, hzBase, hzWeights, hzMem, hzRegs⟩ := wideTerminalWeightsWithEndCode_execBounded
      T.valid.1 T.usesNodes trace hJ.le hWidth.le hDegree hfBase hBelowBase haOne haI.saved.stage_eq
      haI.saved.blocks_eq hd.geometry hd.path hd.pathSpan hd.preorder hShape
    have hPathLen : path.workspaceWords.length = nodeWorkspaceWords jStar (J - jStar) :=
      twoSummaryGenerator_tree_length T p.1
    have hzData : WideRankedPairData H T p z := {
      coordinate := (hzRegs 3 (by decide) (by decide) (by decide)).trans hd.coordinate
      path := (hzRegs 30 (by decide) (by decide) (by decide)).trans hd.path
      pathSpan := (hzRegs 31 (by decide) (by decide) (by decide)).trans hd.pathSpan
      preorder := by
        intro i
        exact (hzMem _ ((Nat.add_lt_add_left (i.isLt.trans_le (le_of_eq hPathLen)) _).trans_le hTree)).trans (hd.preorder i)
      geometry := (hzRegs 23 (by decide) (by decide) (by decide)).trans hd.geometry
      positions := (hzRegs 24 (by decide) (by decide) (by decide)).trans hd.positions
      geometryWords := by
        intro i
        have hi := i.isLt.trans_le (le_of_eq (hShape.geometry_length.trans hGeomLen))
        exact (hzMem _ ((Nat.add_lt_add_left hi _).trans_le hGeom)).trans (hd.geometryWords i)
      sharedMask := (hzRegs 26 (by decide) (by decide) (by decide)).trans hd.sharedMask
      sharedWord := by
        rw [hzRegs 27 (by decide) (by decide) (by decide), hzRegs 26 (by decide) (by decide) (by decide)]
        exact hd.sharedWord
      answerMask := (hzRegs 28 (by decide) (by decide) (by decide)).trans hd.answerMask }
    have hPos : z.regs 24 + TwoSummaryPositionWords J jStar ≤ base := by
      rw [hzData.positions]
      change g + d + d * lagrangeWidth jStar ≤ base
      omega
    have hqp : 3 + (pack W q).length = serverPayloadBase W n := by
      rw [RamKit.length_pack hW, ← TwoClient.query_length_eq_card, serverPayloadBase]
    have hQuery : 3 + (pack W q).length ≤ base := by
      rw [hqp]
      exact (Nat.le_add_right _ _).trans (hHeader.trans (hHMod.trans hMBase))
    have hzPacked : Block.HoldsList 3 (pack W q) z.mem := by
      intro i
      have hi : i.val < (pack W q).length := i.isLt
      have hqueryMod : serverPayloadBase W n ≤ mod :=
        (Nat.le_add_right _ _).trans (hHeader.trans hHMod)
      have hAddr : 3 + i.val < mod := (Nat.add_lt_add_left hi 3).trans_le (hqp.trans_le hqueryMod)
      exact (hzMem _ hAddr).trans (directQuery_holds hW haI i)
    have hGen' : TwoSummaryGeneratorSpec W L genTime (twoSummaryWorkspace J jStar base (z.regs 30) (z.regs 24))
        T.construction p.1 ready := by rw [hzData.path, hzData.positions]; exact hGen p
    have hTreeBase : ws.tree + path.workspaceWords.length ≤ base := by
      rw [show ws.tree = twoPathRoot H from rfl, hPathLen]
      exact hTree.trans hMBase
    have hMemReady : ∀ mem, (∀ i < base, mem i = z.mem i) → EntryModuliAt ws.moduli J mem → ready mem := by
      intro mem hm hMod
      refine ⟨?_, hMod⟩
      intro i
      change mem (ws.tree + i.val) = _
      have hi : i.val < path.workspaceWords.length := i.isLt
      rw [hm _ ((Nat.add_lt_add_left hi _).trans_le hTreeBase)]
      exact hzData.preorder i
    have hStable : ∀ mem after, ready mem →
        (∀ u, OutsideWords ws.scratch ws.scratchWords u → after u = mem u) → ready after := by
      intro mem after hready hframe
      apply hready.frame (Or.inr ?_) (Or.inl ?_) hframe
      · exact hTreeBase.trans (Nat.le_add_right _ _)
      · rfl
    have hStore : ∀ mem i v, ready mem → base ≤ i → i < base + d → Fits W v → ready (Function.update mem i v) := by
      intro mem i v hready hil hiu _
      exact hready.store (Or.inr hTreeBase) (Or.inl (Nat.le_add_right _ _)) hil hiu
    obtain ⟨t, ht, htSummaries, htMem, htRegs⟩ := wideSummaryCode_execBounded hjStar hJ.le hWidth.le hDegree hSummary
      ((hzRegs 5 (by decide) (by decide) (by decide)).trans haOne)
      ((hzRegs 11 (by decide) (by decide) (by decide)).trans haI.saved.stage_eq)
      ((hzRegs 14 (by decide) (by decide) (by decide)).trans haI.saved.blocks_eq) hzBase hzData hQuery hzPacked
      hPos hFit hBelow hGen' (by rw [hzData.path, hzData.positions]; exact hMemReady)
      (by rw [hzData.path, hzData.positions]; exact hStable) hStore
    have htBase : t.regs 29 = base := (htRegs 29 (by decide)).trans hzBase
    let y := t.set 24 (t.regs 29)
    have hy : ExecBounded W L (.op (.copy 24 29) : Code Basis.standard 160) t y 1 := ExecBounded.copy
    have hyRegs (r : Fin 160) (hr : r.val < 32) (h24 : r ≠ 24) : y.regs r = z.regs r :=
      (Data.set_regs_of_ne h24 _).trans (htRegs r hr)
    have hyMem (i : ℕ) (hi : i < mod) : y.mem i = a.mem i :=
      (htMem i (hi.trans_le hMBase)).trans (hzMem i hi)
    obtain ⟨hyR, hyI, hyP⟩ := hFrame (fun i hi => (hyMem i (hi.trans_le hHMod)).trans (haMem i hi))
      (fun r hr h3 h4 => (hyRegs r (by omega) (by rintro rfl; omega)).trans
        ((hzRegs r (by omega) (by rintro rfl; omega) (by rintro rfl; omega)).trans (haRegs r hr h3 h4)))
    have hyG : (y.comap twoServerBank).regs 23 = g := (hyRegs 23 (by decide) (by decide)).trans hzData.geometry
    have hyS : (y.comap twoServerBank).regs 24 = base := (Data.set_regs_self t 24 (t.regs 29)).trans htBase
    have hyO : (y.comap twoServerBank).regs 25 = out := (hyRegs 25 (by decide) (by decide)).trans hzOut
    have hyMask : (y.comap twoServerBank).regs 26 = finsetPositionMask (T.labels.path p.1).sharedPositions :=
      (hyRegs 26 (by decide) (by decide)).trans hzData.sharedMask
    have hRun := ExecBounded.branch_pos (neg := (.op (.copy 4 4))) hGood (hz.seq (ht.seq hy))
    refine ⟨y, ha.seq (hRun.mono (Nat.le_succ _)), hyR, hyI, hyP, ?_⟩
    refine ⟨(hyRegs 4 (by decide) (by decide)).trans ((hzRegs 4 (by decide) (by decide) (by decide)).trans haFlag),
      (hyRegs 3 (by decide) (by decide)).trans hzData.coordinate, ?_⟩
    have hGEnd : g + d + d * lagrangeWidth jStar ≤ last := by omega
    have hOEnd : out + d ≤ last := hOutLe.trans hBL
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · change Fits W ((y.comap twoServerBank).regs 23 + d + d * lagrangeWidth jStar)
        rw [hyG]
        exact hFit.of_le hGEnd
      · change Fits W ((y.comap twoServerBank).regs 24 + d)
        rw [hyS]
        exact hFit.of_le hBaseLe
      · change Fits W ((y.comap twoServerBank).regs 25 + d)
        rw [hyO]
        exact hFit.of_le hOEnd
      · change (y.comap twoServerBank).regs 23 + d + d * lagrangeWidth jStar ≤ L
        rw [hyG]
        exact hGEnd.trans hBelow
      · change (y.comap twoServerBank).regs 24 + d ≤ L
        rw [hyS]
        exact hBaseLe.trans hBelow
      · change (y.comap twoServerBank).regs 25 + d ≤ L
        rw [hyO]
        exact hOEnd.trans hBelow
    · obtain ⟨_, hs, _⟩ := canonicalCandidateGeometry T p.1
      rw [hyMask, ← (decodedPathOfLabel_geometry T.construction T.valid p.1).2.1]
      exact hs
    · change y.regs 27 = expandedSharedWord (y.regs 26) _ _
      rw [hyRegs 27 (by decide) (by decide), hyRegs 26 (by decide) (by decide)]
      exact hzData.sharedWord
    · intro ν u
      change t.mem ((y.comap twoServerBank).regs 23 + d + ν.val * lagrangeWidth jStar + u.val) = _
      rw [hyG]
      have hu := u.isLt
      have hv : ν.val < d := ν.isLt
      have hν := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt hv)
      rw [Nat.succ_mul] at hν
      have hAddr : g + d + ν.val * lagrangeWidth jStar + u.val < base := by omega
      rw [htMem _ hAddr]
      exact twoSummaryPositionsAt_of_geometry p.1 hzData.geometryWords ν u
    · intro ν
      change t.mem ((y.comap twoServerBank).regs 24 + ν.val) = _
      rw [hyS]
      exact htSummaries ν
    · intro ν
      change t.mem ((y.comap twoServerBank).regs 23 + ν.val) = _
      have hv : ν.val < d := ν.isLt
      have hAddr : g + ν.val < base := by omega
      rw [hyG, htMem _ hAddr]
      have hWords := hzData.geometryWords
      rw [(decodedPathOfLabel_geometry T.construction T.valid p.1).2.2] at hWords
      have hh := hWords.get ν.val (by
        simp only [List.length_append, List.length_ofFn]
        exact ν.isLt.trans_le (Nat.le_add_right _ _))
      rw [List.getElem_append_left (by simpa only [List.length_ofFn] using ν.isLt), List.getElem_ofFn,
        finsetPositionMask_eq_bitCode_setMask] at hh
      exact hh
    · refine ⟨fun ν => terminalWeightFormula (J - jStar) trace ν 1, ?_, canonicalTerminalMultiplier T p.1⟩
      intro ν
      change t.mem ((y.comap twoServerBank).regs 25 + ν.val) = _
      have hv : ν.val < d := ν.isLt
      have hAddr : out + ν.val < base := (Nat.add_lt_add_left hv out).trans_le hOutLe
      calc
        _ = t.mem (out + ν.val) := congrArg (fun addr => t.mem (addr + ν.val)) hyO
        _ = z.mem (out + ν.val) := htMem _ hAddr
        _ = _ := hzWeights ν

end DesignPIR.Lib.TwoServers
