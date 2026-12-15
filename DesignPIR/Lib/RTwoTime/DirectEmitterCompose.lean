import DesignPIR.Lib.RTwoTime.DirectArraySetup
import DesignPIR.Lib.RTwoTime.DirectTail
import DesignPIR.Lib.RTwoTime.DirectPairDecode
import DesignPIR.Lib.RTwoTime.DirectSummaryOuter
import DesignPIR.Lib.RTwoTime.DirectSummaryEval
import DesignPIR.Lib.RTwoTime.DirectSummaryScatter
import DesignPIR.Lib.RTwoTime.DirectEmitterBounds
import DesignPIR.Lib.RTwoTime.DirectTerminalArray
import DesignPIR.Lib.RTwoTime.DirectGeneratorWorkspace
import DesignPIR.Lib.TwoServers.CanonicalWideRegion
import DesignPIR.Lib.TwoServers.WideDirectPrepare
import DesignPIR.Lib.RAddr.WideDirectRoot
import DesignPIR.Lib.TwoServers.CanonicalWideDirect

/-! Assemble the direct contribution callback at linear address admission. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers RamKit RAddr Summaries SummariesAlt Tables Filter
open private directQuery_holds from DesignPIR.Lib.TwoServers.WideDirectPrepare

/-- The per-pair setup supplies the narrow match and terminal arrays for the scan.
The database, packed query and packed answer prefix are preserved. -/
def DirectMatchPrepareSpec {r n jStar : ℕ} (bank : Fin 64 → Fin r)
    (W L time : ℕ) (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2) (db : Bits n)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (prepare : Code Basis.standard r) : Prop :=
  let N := scannedPairs (firstTreeStage n) jStar
  let base := serverOutputHeader true W n jStar + 1
  let input := [n, b.val] ++ pack W q ++ pack W db
  let value := directContribution hjStar hJ T db q
  ∀ (k : Fin N) (s : Data r), ContributionRegs k.val N base (s.comap bank) →
    ServerInputInvariant true W n jStar input (s.comap bank) →
    Block.HoldsList base (pack W (contributionPrefix value k.val)) s.mem →
    ∃ x, ExecBounded W L prepare s x time ∧ ContributionRegs k.val N base (x.comap bank) ∧
      ServerInputInvariant true W n jStar input (x.comap bank) ∧
      Block.HoldsList base (pack W (contributionPrefix value k.val)) x.mem ∧
      match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs (bank 4) = 0 ∧ x.regs (bank 3) = (emptyAnswerCoord (firstTreeStage n)).val
      | some p => x.regs (bank 4) = 1 ∧
        x.regs (bank 3) =
          (TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p)).val ∧
        DirectPairMatchArrays W L T p q (x.comap bank)

/-- Attach the established argument setup and bounded scan to the wide array producer. -/
noncomputable def directMatchContributionCode {r : ℕ} (bank : Fin 64 → Fin r)
    (jStar : ℕ) (prepare : Code Basis.standard r) : Code Basis.standard r :=
  .seq prepare ((directPairContributionCode jStar directArrayFinishCode).rename bank)

set_option maxHeartbeats 1400000 in
/-- One completed array preparation gives the exact direct contribution with the
same address frontier, database, and packed answer prefix. -/
theorem directMatchContributionCode_spec {r W L n jStar time : ℕ}
    (bank : Fin 64 → Fin r) (hbank : Function.Injective bank)
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2) (db : Bits n)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (prepare : Code Basis.standard r) (hW : 0 < W) (hTable : terminalTableSize jStar ≤ W)
    (hn : Fits W n) (hfit : Fits W (serverOutputHeader true W n jStar))
    (hbelow : serverOutputHeader true W n jStar ≤ L)
    (hprep : DirectMatchPrepareSpec bank W L time hjStar hJ T b db q prepare) :
    WideServerContributionSpecBounded bank true W L n jStar
      (directPreparedCost jStar (fun _ => time + 9) n) _
      ([n, b.val] ++ pack W q ++ pack W db) (directContribution hjStar hJ T db q)
      (directMatchContributionCode bank jStar prepare) := by
  intro i s hi hs hI hp
  let k : Fin (scannedPairs (firstTreeStage n) jStar) := ⟨i, hi⟩
  let base := serverOutputHeader true W n jStar + 1
  let N := scannedPairs (firstTreeStage n) jStar
  let input := [n, b.val] ++ pack W q ++ pack W db
  let value := directContribution hjStar hJ T db q
  obtain ⟨x, he, hx, hxI, hxp, hready⟩ := hprep k s hs hI hp
  let P (z : Data 64) : Prop :=
    ContributionRegs i N base z ∧ ServerInputInvariant true W n jStar input z ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) z.mem ∧
      z.regs 3 = (value i).1.val ∧ z.regs 4 = (value i).2.val
  have hscan : ∃ z, ExecBounded W L (directPairContributionCode jStar directArrayFinishCode)
      (x.comap bank) z (9 + (directPairScanSteps jStar n (truncationBlocks (firstTreeStage n) jStar) + 2)) ∧
      P z := by
    obtain ⟨a, ha, haR, haI, haP, haCoord, haData⟩ :=
      directArrayFinishCode_match_execBounded hjStar hJ T b db q hW hfit hbelow k
        (x.comap bank) hx hxI hxp hready
    obtain ⟨z, hz, hzValue, hzMem, hzFrame⟩ :=
      directPairPreparedCode_execBounded hW hTable hn haR.increment_eq haData
    have hregs (r : Fin 64) (hlo : 10 ≤ r.val) (hhi : r.val ≤ 22) :
        z.regs r = a.regs r := hzFrame r (by omega) (by rintro rfl; omega)
    have hzR : ContributionRegs i N base z :=
      ⟨(hzFrame 0 (by decide) (by decide)).trans haR.index_eq,
        (hzFrame 1 (by decide) (by decide)).trans haR.limit_eq,
        (hzFrame 2 (by decide) (by decide)).trans haR.base_eq,
        (hzFrame 5 (by decide) (by decide)).trans haR.increment_eq⟩
    have hzI : ServerInputInvariant true W n jStar input z :=
      ⟨haI.saved.of_metadata_frame hregs, fun a ha => (congrFun hzMem a).trans (haI.readOnly a ha)⟩
    have hzP : Block.HoldsList base (pack W (contributionPrefix value i)) z.mem := by rwa [hzMem]
    exact ⟨z, ha.seq hz, hzR, hzI, hzP,
      (hzFrame 3 (by decide) (by decide)).trans haCoord, hzValue⟩
  obtain ⟨y, hy, ⟨hyR, hyI, hyp, hyCoord, hyValue⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) hbank (Q := P) hscan
  refine ⟨y, (he.seq hy).mono ?_, hyR, hyI, hyp, hyCoord, hyValue⟩
  dsimp only [directPreparedCost]
  omega

/-- Install the summary row and lower the root test to a single pair of words.
If the high shared word is nonzero, no one-word database index matches it. -/
def directMatchInstallCode : Code Basis.standard 160 :=
  .seq (.op (.copy 24 29)) <|
  .seq (.op (.const 32 0)) <|
  .branch (.eq 59 32) (.op (.copy 26 26))
    (.seq (.op (.const 26 0)) (.op (.copy 27 5)))

private theorem directMatchInstallCode_execBounded {W L n : ℕ} (x : Data 160)
    (hN : Fits W n) (hOne : x.regs 5 = 1)
    (hLowMask : Fits W (x.regs 26)) (hLowShared : Fits W (x.regs 27)) :
    ∃ y, ExecBounded W L directMatchInstallCode x y 6 ∧
      y.regs 24 = x.regs 29 ∧ y.mem = x.mem ∧
      (∀ r : Fin 160, r.val < 32 → r ≠ 24 → r ≠ 26 → r ≠ 27 → y.regs r = x.regs r) ∧
      ∀ i : Fin n, i.val &&& y.regs 26 = y.regs 27 ↔
        i.val &&& twoWordValue W (x.regs 26) (x.regs 58) =
          twoWordValue W (x.regs 27) (x.regs 59) := by
  let a := x.set 24 (x.regs 29)
  let b := a.set 32 0
  have ha : ExecBounded W L (.op (.copy 24 29) : Code Basis.standard 160) x a 1 := ExecBounded.copy
  have hb : ExecBounded W L (.op (.const 32 0) : Code Basis.standard 160) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hbReg : ∀ r : Fin 160, r.val < 32 → r ≠ 24 → b.regs r = x.regs r := by
    intro r hr h24
    have h32 : r ≠ 32 := by
      rintro rfl
      omega
    exact (Data.set_regs_of_ne h32 _).trans (Data.set_regs_of_ne h24 _)
  have hb24 : b.regs 24 = x.regs 29 :=
    (Data.set_regs_of_ne (by decide : (24 : Fin 160) ≠ 32) _).trans (Data.set_regs_self _ _ _)
  have hCond : (Cond.eq (59 : Fin 160) 32).Holds b ↔ x.regs 59 = 0 := by
    rw [Cond.holds_eq, Data.set_regs_self]
    rw [Data.set_regs_of_ne (by decide : (59 : Fin 160) ≠ 32),
      Data.set_regs_of_ne (by decide : (59 : Fin 160) ≠ 24)]
  by_cases h : x.regs 59 = 0
  · have hc : ExecBounded W L (.op (.copy 26 26) : Code Basis.standard 160) b b 1 := by
      have heq : b.set 26 (b.regs 26) = b := by ext r <;> simp [Data.set]
      simpa only [heq] using
        (ExecBounded.copy (w := W) (L := L) (B := Basis.standard) (d := 26) (s := 26) (x := b))
    refine ⟨b, (ha.seq (hb.seq (ExecBounded.branch_pos (hCond.mpr h) hc))).mono (by decide),
      hb24, rfl, fun r hr h24 _ _ => hbReg r hr h24, ?_⟩
    intro i
    rw [hbReg 26 (by decide) (by decide), hbReg 27 (by decide) (by decide),
      masked_root_record_eq_iff (hN.of_le i.isLt.le) hLowMask hLowShared, h]
    simp
  · let c := b.set 26 0
    let y := c.set 27 (c.regs 5)
    have hc : ExecBounded W L (.op (.const 26 0) : Code Basis.standard 160) b c 1 :=
      ExecBounded.const (fits_zero W)
    have hy : ExecBounded W L (.op (.copy 27 5) : Code Basis.standard 160) c y 1 :=
      ExecBounded.copy
    have hyFrame : ∀ r : Fin 160, r ≠ 26 → r ≠ 27 → y.regs r = b.regs r := by
      intro r h26 h27
      exact (Data.set_regs_of_ne h27 _).trans (Data.set_regs_of_ne h26 _)
    have hy26 : y.regs 26 = 0 :=
      (Data.set_regs_of_ne (by decide : (26 : Fin 160) ≠ 27) _).trans (Data.set_regs_self _ _ _)
    have hy27 : y.regs 27 = 1 := (Data.set_regs_self _ _ _).trans
      ((Data.set_regs_of_ne (by decide : (5 : Fin 160) ≠ 26) _).trans
        ((hbReg 5 (by decide) (by decide)).trans hOne))
    refine ⟨y, ha.seq (hb.seq (ExecBounded.branch_neg (h ∘ hCond.mp) (hc.seq hy))),
      (hyFrame 24 (by decide) (by decide)).trans hb24, rfl,
      fun r hr h24 h26 h27 => (hyFrame r h26 h27).trans (hbReg r hr h24), ?_⟩
    intro i
    rw [hy26, hy27, masked_root_record_eq_iff (hN.of_le i.isLt.le) hLowMask hLowShared]
    simp [h]


private theorem direct_pair_geometry_shift (H J jStar : ℕ) :
    directPairGeometryBase H J jStar = twoPrepGeometryBase (directTerminalShiftedHeader H J jStar) J jStar := by
  unfold directPairGeometryBase directTerminalShiftedHeader twoPrepGeometryBase twoPathEnd twoPathStack twoPathRoot
  omega

private def directEmitterSummaryWorkspace (H J jStar : ℕ) : TwoSummaryWorkspace :=
  twoSummaryWorkspace J jStar (twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar)
    (twoPathRoot H) (directPairGeometryBase H J jStar + truncationBlocks J jStar)

private abbrev directEmitterGeneratorMemory {J jStar : ℕ} (W H : ℕ)
    (T : TwoBuild.Truncation J jStar) (p : TabulationPair F2 T.labels) : (ℕ → ℕ) → Prop :=
  DirectGeneratorMemory (directEmitterSummaryWorkspace H J jStar)
    (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val) W J

/-- Place the terminal weights and summaries after the accepted pair's workspace.
Rejected candidates retain their zero contribution. -/
noncomputable def directMatchPrepareCode (jStar : ℕ) (weights : Code Basis.standard 160)
    (scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83) (eval : Code Basis.standard 83) :
    Code Basis.standard 160 :=
  .seq (directPairDecodeCode jStar) <|
  .branch (.eq 4 5)
    (.seq weights (.seq (directSummaryOuterCode jStar scatter eval) directMatchInstallCode))
    (.op (.copy 4 4))

set_option maxHeartbeats 3500000 in
/-- The direct pair setup retains the canonical terminal geometry, query summary and
weight rows, and installs the equivalent narrow test for database indices. -/
theorem directMatchPrepareCode_spec {W L n jStar evalTime : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    {terminalEval : Code Basis.standard 64} {terminalBudget : ℕ → ℕ → ℕ}
    {scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83}
    {eval : Code Basis.standard 83}
    (hW : 0 < W) (hN : Fits W n)
    (hChild : lagrangeWidth (firstTreeStage n - 1) < W)
    (hWidth : lagrangeWidth (firstTreeStage n) ≤ 2 * W)
    (hCutWidth : lagrangeWidth jStar ≤ W) (hDegree : stageFieldDegree (firstTreeStage n) < W)
    (hSummary : summaryLength jStar 2 ≤ W)
    (hScan : Fits W (scannedPairs (firstTreeStage n) jStar))
    (hRank : Fits W (2 * (lagrangeWidth (firstTreeStage n) + 1) *
      TwoClient.tableLength (lagrangeWidth (firstTreeStage n)) (firstTreeStage n)))
    (hDecodeFit : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      Fits W (directPairDecodeEnd H J jStar))
    (hDecodeBelow : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      directPairDecodeEnd H J jStar ≤ L)
    (hFit : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      Fits W (twoSummaryWorkspaceEnd J jStar (twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar)))
    (hBelow : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      twoSummaryWorkspaceEnd J jStar (twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar) ≤ L)
    (hDecode : DirectPairDecodeReady W L)
    (hWeights : DirectTerminalEvaluatorReady W L terminalEval terminalBudget)
    (hLoop : let J := firstTreeStage n
      let H := serverOutputHeader true W n jStar + 1 + packedWordCount W (TwoClient.answerLength J)
      let ws := directEmitterSummaryWorkspace H J jStar
      ∀ p : TabulationPair F2 T.labels,
        DirectSummaryScatterSpec W L ws p scatter ∧
        DirectSummaryEvalSpec W L evalTime ws T p q (directEmitterGeneratorMemory W H T p) eval) :
    DirectMatchPrepareSpec twoServerBank W L
      (directEmitterPrepareTime (firstTreeStage n) jStar
        (directTerminalWeightsWithEndSteps terminalBudget (firstTreeStage n) jStar) evalTime)
      hjStar hJ T b db q (directMatchPrepareCode jStar (directTerminalWeightsWithEndCode terminalEval jStar) scatter eval) := by
  intro k x hx hxI hxP
  let J := firstTreeStage n
  let header := serverOutputHeader true W n jStar
  let H := header + 1 + packedWordCount W (TwoClient.answerLength J)
  let N := scannedPairs J jStar
  let d := truncationBlocks J jStar
  let shifted := directTerminalShiftedHeader H J jStar
  let g := directPairGeometryBase H J jStar
  let moduli := twoTerminalModulusBase shifted J jStar
  let out := twoTerminalWeightsBase shifted J jStar
  let base := twoTerminalWeightsEnd shifted J jStar
  let last := twoSummaryWorkspaceEnd J jStar base
  let ws := directEmitterSummaryWorkspace H J jStar
  let input := [n, b.val] ++ pack W q ++ pack W db
  let value := directContribution hjStar hJ T db q
  change Fits W last at hFit
  change last ≤ L at hBelow
  have hField : 2 * J + 2 < W := by
    change stageFieldDegree J < W at hDegree
    unfold stageFieldDegree at hDegree
    omega
  have hGe : g + d + d * lagrangeWidth jStar ≤ moduli := by
    rw [show g = twoPrepGeometryBase shifted J jStar from direct_pair_geometry_shift H J jStar]
    change twoPrepGeometryBase shifted J jStar + d + d * lagrangeWidth jStar ≤
      (twoPrepGeometryBase shifted J jStar + (d + d * lagrangeWidth jStar)) + 2 * (J - jStar)
    omega
  have hHG : H ≤ g := by
    unfold g directPairGeometryBase twoPrepGeometryBase twoPathEnd twoPathStack twoPathRoot
    omega
  have hGMod : g ≤ moduli := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hGe)
  have hModBase : moduli ≤ base := by
    dsimp [base, moduli, twoTerminalWeightsEnd, twoTerminalWeightsBase]
    omega
  have hOutBase : out + d ≤ base := by
    unfold base twoTerminalWeightsEnd
    omega
  have hBaseD : base + d ≤ last := Nat.le_add_right _ _
  have hHeaderH : header ≤ H := by unfold H; omega
  have hTree : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) + rootMaskSuffixSize jStar (J - jStar) ≤ g := by
    apply Nat.add_le_add_right _ _
    exact (twoPathRoot_workspace_le_stack hJ.le).trans (Nat.le_add_right _ _)
  have hFrame {y : Data 160} (hm : ∀ a < H, y.mem a = x.mem a)
      (hr : ∀ r : Fin 160, r.val ≤ 22 → r ≠ 3 → r ≠ 4 → y.regs r = x.regs r) :
      ContributionRegs k.val N (header + 1) (y.comap twoServerBank) ∧
      ServerInputInvariant true W n jStar input (y.comap twoServerBank) ∧
      Block.HoldsList (header + 1) (pack W (contributionPrefix value k.val)) y.mem := by
    refine ⟨⟨(hr 0 (by decide) (by decide) (by decide)).trans hx.index_eq,
      (hr 1 (by decide) (by decide) (by decide)).trans hx.limit_eq,
      (hr 2 (by decide) (by decide) (by decide)).trans hx.base_eq,
      (hr 5 (by decide) (by decide) (by decide)).trans hx.increment_eq⟩, ?_, ?_⟩
    · exact ⟨hxI.saved.of_metadata_frame (fun r hlo hhi => hr (twoServerBank r) hhi
        (by intro he; have hv := congrArg Fin.val he; change r.val = 3 at hv; omega)
        (by intro he; have hv := congrArg Fin.val he; change r.val = 4 at hv; omega)),
        fun a ha => (hm a (ha.trans_le hHeaderH)).trans (hxI.readOnly a ha)⟩
    · intro i
      have heq : (pack W (contributionPrefix value k.val)).length =
          packedWordCount W (TwoClient.answerLength J) := by
        rw [length_pack hW, ← TwoClient.answer_length_eq_card]
      have hi : i.val < packedWordCount W (TwoClient.answerLength J) := i.isLt.trans_le (le_of_eq heq)
      exact (hm _ (Nat.add_lt_add_left hi _)).trans (hxP i)
  obtain ⟨a, ha, haMem, haRegs, haData⟩ := hDecode hjStar hJ T k hField hChild hWidth hScan hRank
    hDecodeFit hDecodeBelow hx.index_eq hxI.saved.scratch_eq hxI.saved.stage_eq hx.increment_eq
    hxI.saved.blocks_eq hxI.saved.shared_eq
  obtain ⟨haR, haI, haP⟩ := hFrame haMem haRegs
  have haOne : a.regs 5 = 1 := haR.increment_eq
  cases hc : pairAt (canonicalPairIndex hjStar hJ T) k with
  | none =>
    rw [hc] at haData
    have hBad : ¬ (Cond.eq (4 : Fin 160) 5).Holds a := by simp [Cond.holds_eq, haData.1, haOne]
    have hSkip : ExecBounded W L (.op (.copy 4 4) : Code Basis.standard 160) a a 1 := by
      have heq : a.set 4 (a.regs 4) = a := by ext r <;> simp [Data.set]
      simpa only [heq] using
        (ExecBounded.copy (w := W) (L := L) (B := Basis.standard) (d := 4) (s := 4) (x := a))
    refine ⟨a, (ha.seq (ExecBounded.branch_neg hBad hSkip)).mono ?_, haR, haI, haP, haData⟩
    unfold directEmitterPrepareTime
    omega
  | some p =>
    rw [hc] at haData
    obtain ⟨haFlag, hd⟩ := haData
    have hGood : (Cond.eq (4 : Fin 160) 5).Holds a := by rw [Cond.holds_eq, haFlag, haOne]
    let trace := (T.construction.label p.1).val
    let path := decodedPathOfTrace (J - jStar) trace
    have hShape : GeometryWorkspace jStar (J - jStar) path :=
      geometryWorkspace_decodedPathOfTrace T.valid.1 trace (T.construction.label p.1).property
    have hChild' : lagrangeWidth (jStar + ((J - jStar) - 1)) ≤ W := by
      rw [show jStar + ((J - jStar) - 1) = J - 1 by omega]
      exact hChild.le
    have hBaseLast : base ≤ last := (Nat.le_add_right base d).trans hBaseD
    obtain ⟨z, hz, hzOut, hzBase, hzWeights, hzMem, hzRegs⟩ :=
      directTerminalWeightsWithEndCode_execBounded_of_evaluator hWeights T.valid.1 T.usesNodes trace
        hJ.le hWidth hChild' hDegree (hFit.of_le hBaseLast) (hBaseLast.trans hBelow)
        haOne haI.saved.stage_eq haI.saved.blocks_eq
        (hd.geometry.trans (direct_pair_geometry_shift H J jStar)) hd.path hd.pathSpan hd.preorder hShape
    have hTreeLen : (wideRootWorkspaceWords W path).length =
        nodeWorkspaceWords jStar (J - jStar) + rootMaskSuffixSize jStar (J - jStar) :=
      wideRootWorkspaceWords_length hShape
    have hTreeG : twoPathRoot H + (wideRootWorkspaceWords W path).length ≤ g := by
      rw [hTreeLen, ← Nat.add_assoc]
      exact hTree
    have hTreeBase := hTreeG.trans (hGMod.trans hModBase)
    have hzTree : Block.HoldsList (twoPathRoot H) (wideRootWorkspaceWords W path) z.mem :=
      hd.preorder.frame (fun a _ ha => hzMem a (ha.trans_le (hTreeG.trans hGMod)))
    have hGeomLen : (path.geometryWords jStar).length = d + d * lagrangeWidth jStar :=
      hShape.geometry_length
    have hGeomEnd : g + (path.geometryWords jStar).length ≤ moduli := by
      rw [hGeomLen, ← Nat.add_assoc]
      exact hGe
    have hzGeom : Block.HoldsList g (path.geometryWords jStar) z.mem :=
      hd.geometryWords.frame (fun a _ ha => hzMem a (ha.trans_le hGeomEnd))
    have hz30 : z.regs 30 = twoPathRoot H := (hzRegs 30 (by decide) (by decide) (by decide)).trans hd.path
    have hz24 : z.regs 24 = g + d := (hzRegs 24 (by decide) (by decide) (by decide)).trans hd.positions
    have hzPos : TwoSummaryPositionsAt (z.regs 24) (T.labels.path p.1) z.mem := by
      rw [hz24]
      exact twoSummaryPositionsAt_of_geometry p.1 hzGeom
    have hGeomBase : g + d + d * lagrangeWidth jStar ≤ base := hGe.trans hModBase
    have hPosBelow : z.regs 24 + TwoSummaryPositionWords J jStar ≤ base := by
      rw [hz24]
      exact hGeomBase
    have hQueryHeader : 3 + (pack W q).length ≤ header := by
      rw [length_pack hW, ← TwoClient.query_length_eq_card, show header =
        serverPayloadBase W n + packedWordCount W n from rfl]
      exact Nat.le_add_right _ _
    have hQuery : 3 + (pack W q).length ≤ base :=
      hQueryHeader.trans (hHeaderH.trans (hHG.trans (hGMod.trans hModBase)))
    have hzPack : Block.HoldsList 3 (pack W q) z.mem := by
      intro i
      have hi : i.val < (pack W q).length := i.isLt
      have hlt : 3 + i.val < moduli := by omega
      exact (hzMem _ hlt).trans (directQuery_holds hW haI i)
    have hzKeep (r : Fin 160) (hr : r.val < 64) (h25 : r ≠ 25) (h29 : r ≠ 29) :
        z.regs r = a.regs r := hzRegs r hr h25 h29
    have hzMask : twoWordValue W (z.regs 26) (z.regs 58) =
        finsetPositionMask (T.labels.path p.1).sharedPositions := by
      rw [hzKeep 26 (by decide) (by decide) (by decide), hzKeep 58 (by decide) (by decide) (by decide)]
      exact hd.sharedMask
    have hzWord : twoWordValue W (z.regs 27) (z.regs 59) = wordOfBits (summarySharedBits p.2) := by
      rw [hzKeep 27 (by decide) (by decide) (by decide), hzKeep 59 (by decide) (by decide) (by decide),
        hd.sharedWord, hd.sharedMask, twoSummary_shared_word]
    have hzMaskFit : Fits W (z.regs 26) := by
      rw [hzKeep 26 (by decide) (by decide) (by decide)]
      exact hd.sharedMaskLowFits
    have hzWordFit : Fits W (z.regs 27) := by
      rw [hzKeep 27 (by decide) (by decide) (by decide)]
      exact hd.sharedWordLowFits
    have hReady (mem : ℕ → ℕ) (hm : ∀ i < base, mem i = z.mem i)
        (hmModuli : EntryModuliAt ws.moduli J mem) : directEmitterGeneratorMemory W H T p mem :=
      ⟨hzTree.frame (fun a _ ha => hm a (ha.trans_le hTreeBase)), hmModuli⟩
    have hStable (mem after : ℕ → ℕ) (h : directEmitterGeneratorMemory W H T p mem)
        (hm : ∀ i, OutsideWords ws.scratch ws.scratchWords i → after i = mem i) :
        directEmitterGeneratorMemory W H T p after := by
      apply h.frame (Or.inr (hTreeBase.trans (Nat.le_add_right base d))) (Or.inl le_rfl) hm
    have hStore (mem : ℕ → ℕ) (i v : ℕ) (h : directEmitterGeneratorMemory W H T p mem)
        (hi : base ≤ i) (hi' : i < base + d) (_ : Fits W v) :
        directEmitterGeneratorMemory W H T p (Function.update mem i v) :=
      directGeneratorMemory_store_of_workspace h hTreeBase hi hi'
    have hLoop' : let ws' := twoSummaryWorkspace J jStar base (z.regs 30) (z.regs 24)
        DirectSummaryScatterSpec W L ws' p scatter ∧
        DirectSummaryEvalSpec W L evalTime ws' T p q (directEmitterGeneratorMemory W H T p) eval ∧
        (∀ mem, (∀ a < base, mem a = z.mem a) → EntryModuliAt ws'.moduli J mem →
          directEmitterGeneratorMemory W H T p mem) ∧
        (∀ mem mem', directEmitterGeneratorMemory W H T p mem →
          (∀ a, OutsideWords ws'.scratch ws'.scratchWords a → mem' a = mem a) →
          directEmitterGeneratorMemory W H T p mem') ∧
        ∀ mem a v, directEmitterGeneratorMemory W H T p mem → base ≤ a → a < base + d →
          Fits W v → directEmitterGeneratorMemory W H T p (Function.update mem a v) := by
      dsimp only
      rw [hz30, hz24]
      exact ⟨(hLoop p).1, (hLoop p).2, hReady, hStable, hStore⟩
    obtain ⟨t, ht, htSummaries, htMem, htRegs⟩ := directSummaryOuterCode_execBounded hjStar hJ.le
      hWidth hCutWidth hDegree hSummary
      ((hzRegs 5 (by decide) (by decide) (by decide)).trans haOne)
      ((hzRegs 11 (by decide) (by decide) (by decide)).trans haI.saved.stage_eq)
      ((hzRegs 14 (by decide) (by decide) (by decide)).trans haI.saved.blocks_eq)
      hzBase hzMask hzWord hzMaskFit hzWordFit hQuery hzPack hPosBelow hzPos hFit hBelow hLoop'
    have htMaskFit : Fits W (t.regs 26) := by rwa [htRegs 26 (by decide)]
    have htWordFit : Fits W (t.regs 27) := by rwa [htRegs 27 (by decide)]
    have htOne := (htRegs 5 (by decide)).trans ((hzRegs 5 (by decide) (by decide) (by decide)).trans haOne)
    obtain ⟨y, hy, hy24, hyMem, hyRegs, hyMatch⟩ :=
      directMatchInstallCode_execBounded (L := L) t hN htOne htMaskFit htWordFit
    have hyKeep (r : Fin 160) (hr : r.val < 32) (h24 : r ≠ 24) (h26 : r ≠ 26) (h27 : r ≠ 27)
        (h25 : r ≠ 25) (h29 : r ≠ 29) : y.regs r = a.regs r :=
      (hyRegs r hr h24 h26 h27).trans ((htRegs r (Or.inl hr)).trans (hzRegs r (by omega) h25 h29))
    have hyBefore (i : ℕ) (hi : i < moduli) : y.mem i = a.mem i :=
      (congrFun hyMem i).trans ((htMem i (hi.trans_le hModBase)).trans (hzMem i hi))
    obtain ⟨hyR, hyI, hyP⟩ := hFrame
      (fun i hi => (hyBefore i (hi.trans_le (hHG.trans hGMod))).trans (haMem i hi))
      (fun r hr h3 h4 => (hyKeep r (by omega) (by rintro rfl; omega) (by rintro rfl; omega)
        (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)).trans (haRegs r hr h3 h4))
    have hyG : (y.comap twoServerBank).regs 23 = g :=
      (hyKeep 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd.geometry
    have hyS : (y.comap twoServerBank).regs 24 = base := hy24.trans ((htRegs 29 (by decide)).trans hzBase)
    have hyO : (y.comap twoServerBank).regs 25 = out :=
      (hyRegs 25 (by decide) (by decide) (by decide) (by decide)).trans ((htRegs 25 (by decide)).trans hzOut)
    have hRun := ExecBounded.branch_pos (neg := (.op (.copy 4 4))) hGood (hz.seq (ht.seq hy))
    refine ⟨y, (ha.seq hRun).mono ?_, hyR, hyI, hyP, ?_⟩
    · unfold directEmitterPrepareTime directSummaryOuterTime
      omega
    refine ⟨(hyKeep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans haFlag,
      (hyKeep 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd.coordinate, ?_⟩
    have hOutEnd : out + d ≤ last := hOutBase.trans (Nat.le_add_right _ _ |>.trans hBaseD)
    have hyFits : RecordFactorFits W L jStar (directArrayLayout n jStar (y.comap twoServerBank)) := by
      constructor
      · change Fits W ((y.comap twoServerBank).regs 23 + d + d * lagrangeWidth jStar)
        rw [hyG]
        exact hFit.of_le (hGeomBase.trans ((Nat.le_add_right _ _).trans hBaseD))
      · change Fits W ((y.comap twoServerBank).regs 24 + d)
        rw [hyS]
        exact hFit.of_le hBaseD
      · change Fits W ((y.comap twoServerBank).regs 25 + d)
        rw [hyO]
        exact hFit.of_le hOutEnd
      · change (y.comap twoServerBank).regs 23 + d + d * lagrangeWidth jStar ≤ L
        rw [hyG]
        exact (hGeomBase.trans ((Nat.le_add_right _ _).trans hBaseD)).trans hBelow
      · change (y.comap twoServerBank).regs 24 + d ≤ L
        rw [hyS]
        exact hBaseD.trans hBelow
      · change (y.comap twoServerBank).regs 25 + d ≤ L
        rw [hyO]
        exact hOutEnd.trans hBelow
    refine ⟨hyFits, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change i.val &&& y.regs 26 = y.regs 27 ↔ _
      rw [hyMatch i, htRegs 26 (by decide), htRegs 58 (by decide), htRegs 27 (by decide), htRegs 59 (by decide),
        hzKeep 26 (by decide) (by decide) (by decide), hzKeep 58 (by decide) (by decide) (by decide),
        hzKeep 27 (by decide) (by decide) (by decide), hzKeep 59 (by decide) (by decide) (by decide),
        hd.sharedWord, hd.sharedMask, ← TwoBuild.bitCode_record_val i]
      have hMask : IsPositionMask (finsetPositionMask (T.labels.path p.1).sharedPositions)
          (T.labels.path p.1).sharedPositions := by
        rw [← (decodedPathOfLabel_geometry T.construction T.valid p.1).2.1]
        exact (canonicalCandidateGeometry T p.1).2.1
      exact record_mask_eq_expanded_iff hMask p.2 (TwoBuild.record n i)
    · intro ν u
      change y.mem ((y.comap twoServerBank).regs 23 + d + ν.val * lagrangeWidth jStar + u.val) = _
      rw [hyG]
      have hu := u.isLt
      have hν := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
      rw [Nat.succ_mul] at hν
      change ν.val * lagrangeWidth jStar + lagrangeWidth jStar ≤ d * lagrangeWidth jStar at hν
      rw [hyBefore _ (by omega)]
      exact twoSummaryPositionsAt_of_geometry p.1 hd.geometryWords ν u
    · intro ν
      change y.mem ((y.comap twoServerBank).regs 24 + ν.val) = _
      rw [hyS, hyMem]
      exact htSummaries ν
    · intro ν
      change y.mem ((y.comap twoServerBank).regs 23 + ν.val) = _
      rw [hyG]
      have hv : ν.val < d := ν.isLt
      rw [hyBefore _ (by omega)]
      have hWords := hd.geometryWords
      rw [(decodedPathOfLabel_geometry T.construction T.valid p.1).2.2] at hWords
      have hh := hWords.get ν.val (by
        simp only [List.length_append, List.length_ofFn]
        exact ν.isLt.trans_le (Nat.le_add_right _ _))
      rw [List.getElem_append_left (by simpa only [List.length_ofFn] using ν.isLt), List.getElem_ofFn,
        finsetPositionMask_eq_bitCode_setMask] at hh
      exact hh
    · refine ⟨fun ν => terminalWeightFormula (J - jStar) trace ν 1, ?_, canonicalTerminalMultiplier T p.1⟩
      intro ν
      change y.mem ((y.comap twoServerBank).regs 25 + ν.val) = _
      rw [hyO, hyMem, htMem _ ((Nat.add_lt_add_left ν.isLt _).trans_le hOutBase)]
      exact hzWeights ν

/-- Space for the path instruction stream, with eight words per instruction. -/
def directEmitterStreamWords (J jStar : ℕ) : ℕ :=
  8 * (((J - jStar) + loweringCount jStar (J - jStar) + 1) * (2 * J) ^ (J ^ 2 / 2))

/-- The summary generator at the width and disjoint workspace supplied by the emitter. -/
def DirectEmitterGeneratorReady (jStar : ℕ) (gen : Code Basis.standard 64)
    (genTime : ℕ → ℕ) : Prop :=
  ∀ {W L J : ℕ}, ∀ (_hJ : jStar < J) (_hWidth : lagrangeWidth J ≤ 2 * W)
    (_hChild : lagrangeWidth (J - 1) < W) (_hBits : J + 1 < W) (_hDegree : stageFieldDegree J < W)
    (T : TwoBuild.Truncation J jStar) (p : TabulationPair F2 T.labels) (ws : TwoSummaryWorkspace),
    let path := decodedPathOfTrace (J - jStar) (T.construction.label p.1).val
    DirectGeneratorBounds W L J jStar (wideRootWorkspaceWords W path).length
      (directEmitterStreamWords J jStar) ws →
    DirectSummaryGeneratorSpec W L (genTime J) ws T.construction p.1
      (DirectGeneratorMemory ws path W J) gen

private theorem direct_child_width_bits {J W : ℕ} (hJ : 2 ≤ J)
    (hChild : lagrangeWidth (J - 1) < W) : J + 1 < W := by
  have hPow : ∀ j ≥ 2, j + 2 ≤ 2 ^ j := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ]
      have hk := ih (by omega)
      omega
  have hj : J - 1 + 1 = J := by omega
  unfold lagrangeWidth at hChild
  rw [hj] at hChild
  have := hPow J hJ
  omega

set_option maxHeartbeats 1800000 in
/-- The decoded path, terminal evaluator, and summary generator give one uniform
direct emitter, with the canonical answer and linear admitted workspace. -/
theorem directEmitterBounds_of_callbacks (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hcut : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    {terminalEval gen : Code Basis.standard 64} {terminalBudget : ℕ → ℕ → ℕ} {genTime : ℕ → ℕ}
    {Cw mw Cg mg : ℕ}
    (hDecode : ∀ W L, DirectPairDecodeReady W L)
    (hTerminal : ∀ W L, DirectTerminalEvaluatorReady W L terminalEval terminalBudget)
    (hGenerator : DirectEmitterGeneratorReady jStar gen genTime)
    (hWeightTime : ∀ J ≥ jStar, directTerminalWeightsWithEndSteps terminalBudget J jStar ≤ 2 ^ (Cw * J ^ mw))
    (hGenTime : ∀ J ≥ jStar, genTime J ≤ 2 ^ (Cg * J ^ mg)) :
    ∃ (r : ℕ) (bank : Fin 64 → Fin r) (emit : Code Basis.standard r)
      (cost : ℕ → ℕ) (K N frontier m : ℕ) (C : ℝ),
      Function.Injective bank ∧
      DirectEmitterWithinAddressBound bank hjStar emit cost K N frontier ∧
      ∀ᶠ n : ℕ in atTop, (cost n + 11 : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m) := by
  let weightTime (J : ℕ) := directTerminalWeightsWithEndSteps terminalBudget J jStar
  let evalTime (J : ℕ) := directSummaryEvalTime J jStar (genTime J)
  let prep := directMatchPrepareCode jStar (directTerminalWeightsWithEndCode terminalEval jStar)
    (directSummaryScatter jStar) (directSummaryEntryEval jStar gen)
  let cost := directPreparedCost jStar (fun n =>
    let J := firstTreeStage n
    directEmitterPrepareTime J jStar (weightTime J) (evalTime J) + 9)
  have hEvalTime : ∀ J ≥ jStar, evalTime J ≤ 2 ^ ((Cg + 23) * J ^ max 3 mg) := by
    intro J hJ
    exact directSummaryEvalTime_le_stage_pow hjStar hJ (hGenTime J hJ)
  obtain ⟨m, C, hTime⟩ := eventually_directEmitterContributionCost_bound hjStar hWeightTime hEvalTime
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_directEmitterDimensions hε hε₁ hjStar hcut)
  refine ⟨160, twoServerBank, directMatchContributionCode twoServerBank jStar prep,
    cost, 5, N, 5, m, C, twoServerBank_inj, ?_, hTime⟩
  intro n hn hJ W hW b db q
  let J := firstTreeStage n
  let L := 5 * n
  let H := directEmitterHeaderEnd W n jStar
  let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hJ
  let g := directPairGeometryBase H J jStar
  let base := twoTerminalWeightsEnd (directTerminalShiftedHeader H J jStar) J jStar
  let ws := directEmitterSummaryWorkspace H J jStar
  have hDim := hN n hn hJ W hW
  have hWchild := hDim.childWidth (J - 1) (by omega)
  have hWcut := (hDim.childWidth jStar hJ).le
  have hJ1 : 1 ≤ J := hjStar.trans hJ.le
  have hJ2 : 2 ≤ J := by omega
  have hWbits := direct_child_width_bits hJ2 hWchild
  have hAtGeo : g + truncationBlocks J jStar + TwoSummaryPositionWords J jStar ≤ directPairDecodeEnd H J jStar := by
    rw [Nat.add_assoc]
    exact Nat.le_add_right _ _
  have hBase := directPairDecodeEnd_le_terminalWeightsEnd (H := H) hJ
  have hGeom : g ≤ base := ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hAtGeo)).trans hBase
  have hHeader : 3 + (pack W q).length ≤ H := by
    rw [length_pack hDim.positive, ← TwoClient.query_length_eq_card]
    change 3 + packedWordCount W (TwoClient.queryLength J) ≤
      3 + packedWordCount W (TwoClient.queryLength J) + packedWordCount W n + 1 +
        packedWordCount W (TwoClient.answerLength J)
    omega
  have hHG : H ≤ g := by
    unfold g directPairGeometryBase twoPrepGeometryBase twoPathEnd twoPathStack twoPathRoot
    omega
  have hQuery := hHeader.trans (hHG.trans hGeom)
  have hPositions : g + truncationBlocks J jStar + TwoSummaryPositionWords J jStar ≤ base :=
    hAtGeo.trans hBase
  have hTree : twoPathRoot H + (nodeWorkspaceWords jStar (J - jStar) + rootMaskSuffixSize jStar (J - jStar)) ≤ g := by
    rw [← Nat.add_assoc]
    apply Nat.add_le_add_right _ _
    exact (twoPathRoot_workspace_le_stack hJ.le).trans (Nat.le_add_right _ _)
  have hScatter : DirectSummaryBounds W L J jStar base ws q :=
    directSummaryBounds_of_workspace q hjStar hJ.le hDim.rootWidth hWcut hDim.summaryWidth
      hQuery hPositions hDim.workspaceFits hDim.workspaceBelow
  have hEntry : DirectSummaryEvalBounds W L J jStar ws q :=
    directSummaryEvalBounds_of_workspace q hjStar hJ.le hDim.rootWidth hDim.degree
      hQuery hDim.workspaceFits hDim.workspaceBelow
  have hLoop (p : TabulationPair F2 T.labels) :
      DirectSummaryScatterSpec W L ws p (directSummaryScatter jStar) ∧
      DirectSummaryEvalSpec W L (evalTime J) ws T p q (directEmitterGeneratorMemory W H T p)
        (directSummaryEntryEval jStar gen) := by
    let path := decodedPathOfTrace (J - jStar) (T.construction.label p.1).val
    have hShape : GeometryWorkspace jStar (J - jStar) path :=
      geometryWorkspace_decodedPathOfTrace T.valid.1 _ (T.construction.label p.1).property
    have hTreeBase : twoPathRoot H + (wideRootWorkspaceWords W path).length ≤ base := by
      rw [wideRootWorkspaceWords_length hShape]
      exact hTree.trans hGeom
    have hBounds : DirectGeneratorBounds W L J jStar (wideRootWorkspaceWords W path).length
        (directEmitterStreamWords J jStar) ws :=
      directGeneratorBounds_of_workspace hjStar hJ.le hDim.degree hTreeBase
        (twoSummary_stream_budget_le_slot hJ1 hJ.le) hDim.workspaceFits hDim.workspaceBelow
    exact ⟨directSummaryScatterSpec_of_bounds p hScatter,
      directSummaryEntryEval_spec (hGenerator hJ hDim.rootWidth hWchild hWbits hDim.degree T p ws hBounds) hEntry⟩
  have hPrepare := directMatchPrepareCode_spec hjStar hJ T b db q hDim.positive hDim.databaseFits
    hWchild hDim.rootWidth hWcut hDim.degree hDim.summaryWidth hDim.scanFits hDim.rankFits
    hDim.decodeFits hDim.decodeBelow hDim.workspaceFits hDim.workspaceBelow (hDecode W L) (hTerminal W L) hLoop
  exact directMatchContributionCode_spec twoServerBank twoServerBank_inj hjStar hJ T b db q prep
    hDim.positive hDim.terminalTable hDim.databaseFits hDim.headerFits hDim.headerBelow hPrepare

end DesignPIR.Lib.RTwoTime
