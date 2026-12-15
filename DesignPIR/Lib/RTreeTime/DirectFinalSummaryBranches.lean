import DesignPIR.Lib.RTreeTime.DirectFinalCoordinateCall
import DesignPIR.Lib.RTreeTime.DirectFinalRetainedInputs

/-! Choose the checked root or descendant summary callback and initializer. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr RTwoTime Summaries SummariesAlt Tables TreeBuild TreeMain TreeServers

set_option autoImplicit false

/-- The coordinate loader and the callback have the same static preparation
input, which is preserved by changes to other registers and memory. -/
structure DirectFinalSummaryBranch {n jStar level j W L H span : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (reference : ℕ → ℕ)
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (coordinate : Data 87 → Prop) : Prop where
  frame : ∀ a b : Data 87, coordinate a → b.regs = a.regs → coordinate b
  callback :
    let J := firstTreeStage n
    let ws := directFinalSummaryWorkspace H J jStar level span
    DirectFinalSummaryCoordinateCall (W := W) (L := L) (H := H) (stride := span)
      (scratch := ws.pairs) (scratchWords := ws.scratchWords)
      (evalTime := directFinalPackedCoordinateTime n J jStar level prepTime rowTime)
      u (configuration tower trunc hStar) hj query κ p (directFinalPackedCoordinateCode stages level)
      (DirectFinalSweepReady J jStar level H span W query reference coordinate)
  load :
    let J := firstTreeStage n
    let cfg := configuration tower trunc hStar
    let ws := directFinalSummaryWorkspace H J jStar level span
    ∀ {r slot : ℕ} (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
      {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r},
    native.Injective → (∀ i k, decoder i ≠ native k) →
    DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    slot = ((u.leafLayout cfg hj).componentCoord (κ, p)).val →
    (level ≠ 0 → x.regs (directFinalSummaryPrepareBank native 56) = ws.pairs) →
    3 ≤ J → lagrangeWidth jStar ≤ W → lagrangeWidth j ≤ 2 * W →
    Fits W L → prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L →
    ∃ y, ExecBounded W L (directFinalSummaryCoordinateInitCode native decoder jStar) x y
        (if level = 0 then 27 else 23) ∧
      coordinate (y.comap (directFinalSummaryPrepareBank native)) ∧ y.mem = x.mem ∧
      ∀ k, (∀ l, directFinalSummaryPrepareBank native l ≠ k) → y.regs k = x.regs k

/-- Runtime bounds consumed by the concrete root or descendant coordinate arm. -/
structure DirectFinalSummaryBranchBounds (J jStar level j H span W L : ℕ) : Prop where
  workspace : (directFinalSummaryWorkspace H J jStar level span).Valid j jStar
    (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L
  word_pos : 0 < W
  degree : Fits W (stageFieldDegree jStar)
  cutoff : lagrangeWidth jStar ≤ W
  parent : lagrangeWidth j ≤ 2 * W
  narrow : 0 < level → lagrangeWidth j ≤ W
  lookup : Fits W (2 ^ leafTerminalSummaryLookupDepth jStar level)
  geom : let ws := directFinalSummaryWorkspace H J jStar level span
    Fits W (ws.geometry + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar)
  record : Fits W ((directFinalSummaryWorkspace H J jStar level span).pairs + lagrangeWidth j)
  alphabet : alphabetBits jStar level < W
  cutoff_payload : alphabetBits jStar level * lagrangeWidth jStar ≤ W
  separation : let ws := directFinalSummaryWorkspace H J jStar level span
    ∀ ν : Fin (truncationBlocks j jStar), DisjointWords ws.pairs (lagrangeWidth j)
      (terminalSelectorPositionBase ws.geometry j jStar ν.val) (lagrangeWidth jStar)

theorem DirectFinalSummaryBounds.branchBounds {n t jStar W L T : ℕ} {b : Fin (t + 1)}
    (ha : DirectWideAdmission n t jStar W L T b) (hb : DirectFinalSummaryBounds n t jStar W L b) :
    let J := firstTreeStage n
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount (Nat.clog 2 (t + 1))
    DirectFinalSummaryBranchBounds J jStar level (J - level * jStar) H span W L :=
  ⟨hb.workspace, ha.setup.width_pos, hb.cutoff_degree, hb.cutoff_width, hb.parent_width,
    fun h => (hb.descendant_width h).le, hb.lookup_fit, hb.geometry_fit, hb.record_fit,
    hb.alphabet_bits, hb.cutoff_payload, hb.record_disjoint⟩

open private DirectRootCoordinateStatic.frame from DesignPIR.Lib.RTreeTime.DirectFinalSummary
open private directNonrootCoordinateAt_frame from DesignPIR.Lib.RTreeTime.DirectFinalCoordinateCall

set_option maxHeartbeats 1600000 in
open Classical in
/-- Inspect the canonical task depth to assemble the correct physical summary
callback and its precise register initializer. -/
theorem direct_final_summary_branch
    {n jStar level j H span W L : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (reference : ℕ → ℕ)
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (bounds : DirectFinalSummaryBranchBounds (firstTreeStage n) jStar level j H span W L) :
    let J := firstTreeStage n
    let cfg := configuration tower trunc hStar
    let stage := certifiedStage trunc hStar hj
    let ws := directFinalSummaryWorkspace H J jStar level span
    let Y := u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
      (fun i => query (u.queryCoord i))
    3 + (pack W query).length ≤ ws.readonlyEnd →
    Block.HoldsList ws.geometry
      ((decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val).geometryWords jStar) reference →
    Fits W (packedSharedCode u.letterCoord (stage.truncation.labels.path p.1).sharedPositions p.2).val →
    DirectFinalFieldAction n J jStar level H span W L stages prepTime rowTime (cfg.stage j hj).data
      u.diamond (directFinalSummaryLetter u) p Y query reference →
    ∃ coordinate, DirectFinalSummaryBranch (W := W) (L := L) (H := H) (span := span)
      tower trunc hStar u hj κ p query reference stages prepTime rowTime coordinate := by
  dsimp only
  intro hQuery hGeometry hSharedFit hField
  let J := firstTreeStage n
  let cfg := configuration tower trunc hStar
  have hDegree : 0 < stageFieldDegree jStar := by unfold stageFieldDegree; omega
  have hOrdinal (i : Fin (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)))) :
      stageFieldDegree jStar * i.val < 2 ^ leafTerminalSummaryLookupDepth jStar level :=
    (Nat.mul_lt_mul_of_pos_left (i.isLt.trans_le (direct_final_summary_table_coord_count u).le) hDegree).trans
      (direct_final_summary_coordinate_offsets jStar level)
  cases level with
  | zero =>
    cases hu
    let ws := directFinalSummaryWorkspace H J jStar 0 span
    let stage := certifiedStage trunc hStar hj
    let coord := DirectRootCoordinateStatic p W ws.geometry
    have hLetter : directFinalSummaryLetter (root n jStar) = TwoBuild.binaryLetter := by
      ext a
      exact Fin.ext rfl
    have hField' := hField
    rw [hLetter] at hField'
    refine ⟨coord, ⟨fun a b ha hRegs => DirectRootCoordinateStatic.frame ha (fun k _ => congrFun hRegs k), ?_, ?_⟩⟩
    · have hCall := direct_final_root_coordinate_call stage.trace stage.trace_valid p (root n jStar).diamond
        stage.truncation.data _ stages prepTime rowTime query reference hQuery bounds.workspace bounds.word_pos bounds.degree
        bounds.lookup bounds.cutoff bounds.parent bounds.geom hGeometry hOrdinal hField'
      unfold DirectFinalSummaryCoordinateCall directFinalSummaryPrepareCode directFinalSummaryPrepareTime
      simp only [ite_true, directFinalSummaryTableCoord, hLetter,
        coord, ws, J, configuration, directFinalSummaryWorkspace, leafTerminalSummaryWorkspace, TaskAt.leafLayout]
      with_unfolding_all exact hCall
    · dsimp only
      intro r slot native decoder header origin x hNative hDec hx hv hSlot _ hJ hCut hParent hFit hWork
      have hDigit : (cfg.pairCoord hj (root n jStar).letterCoord p).val =
          componentPairDigit J jStar (0 + 1) slot ⟨0, Nat.succ_pos _⟩ := by
        change slot = ((root n jStar).childComponentCoord cfg hj (κ, p)).val at hSlot
        rw [hSlot]
        exact (componentPairDigit_used_last (root n jStar) cfg hj κ p).symm
      simpa only [directFinalSummaryCoordinateInitCode, ite_eq_left (show (0 : ℕ) = 0 from rfl), ite_true,
        coord, ws, directFinalSummaryWorkspace, leafTerminalSummaryWorkspace] using
        direct_root_summary_init_execBounded (directFinalSummaryPrepareBank native)
          (direct_final_summary_prepare_bank_injective hNative) (fun i k => hDec _ _)
          tower trunc hStar hj p hDigit hx hv hJ hParent hCut hFit hWork
  | succ d =>
    let level := d + 1
    let ws := directFinalSummaryWorkspace H J jStar level span
    let stage := certifiedStage trunc hStar hj
    let letter := directFinalSummaryLetter u
    let shared := (stage.truncation.labels.path p.1).sharedPositions
    let coord := DirectNonrootCoordinatePrepareAt j jStar (alphabetBits jStar level) ws.geometry ws.pairs
      (recordPositionMask shared) (packedSharedCode letter shared p.2).val
    have hWord : (packedSharedCode letter shared p.2).val = (packedSharedCode u.letterCoord shared p.2).val := by
      simp only [letter, directFinalSummaryLetter, packedSharedCode, record_code_val, Equiv.trans_apply,
        finCongr_apply, Fin.val_cast, alphabet_bits_eq]
    refine ⟨coord, ⟨fun a b ha hRegs => directNonrootCoordinateAt_frame ha (fun k _ => congrFun hRegs k), ?_, ?_⟩⟩
    · have hCall := direct_final_nonroot_coordinate_call stage.trace stage.trace_valid p u.diamond
        stage.truncation.data _ letter stages prepTime rowTime query reference hQuery bounds.workspace
        bounds.degree bounds.lookup bounds.cutoff (bounds.narrow (Nat.succ_pos d)) bounds.alphabet bounds.cutoff_payload
        (hWord.symm ▸ hSharedFit) bounds.geom bounds.record bounds.separation hGeometry hOrdinal hField
      unfold DirectFinalSummaryCoordinateCall directFinalSummaryPrepareCode directFinalSummaryPrepareTime
      simpa only [ite_eq_right (Nat.succ_ne_zero d), directFinalSummaryTableCoord, coord, letter, shared, ws,
        directFinalSummaryWorkspace, leafTerminalSummaryWorkspace, TaskAt.leafLayout, level, J, stage, configuration] using hCall
    · dsimp only
      intro r slot native decoder header origin x hNative hDec hx hv hSlot hRecord _ hCut _ hFit hWork
      have hDigit : (cfg.pairCoord hj u.letterCoord p).val = componentPairDigit J jStar (level + 1) slot (Fin.last level) := by
        change slot = (u.childComponentCoord cfg hj (κ, p)).val at hSlot
        rw [hSlot]
        exact (componentPairDigit_used_last u cfg hj κ p).symm
      obtain ⟨y, hy, hyCoord, _, _, _, hyMem, hyRegs⟩ :=
        direct_nonroot_summary_init_execBounded (directFinalSummaryPrepareBank native)
          (direct_final_summary_prepare_bank_injective hNative) (fun i k => hDec _ _)
          tower trunc hStar hj (Fin.last level) (Nat.succ_pos d) u p hDigit hx hv
          (hRecord (Nat.succ_ne_zero d)) hCut hFit hWork
      refine ⟨y, ?_, ?_, hyMem, hyRegs⟩
      · simpa only [directFinalSummaryCoordinateInitCode, ite_eq_right (Nat.succ_ne_zero d), Fin.val_last, level] using hy
      · simpa only [coord, hWord, Fin.val_last, alphabet_bits_eq, level, ws, directFinalSummaryWorkspace,
          leafTerminalSummaryWorkspace, shared, stage, configuration] using hyCoord

end DesignPIR.Lib.RTreeTime
