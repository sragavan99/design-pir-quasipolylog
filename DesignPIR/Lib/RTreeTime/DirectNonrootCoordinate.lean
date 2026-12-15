import DesignPIR.Lib.RTreeTime.DirectNonrootCompletion

/-! Prepare one nonroot terminal coordinate in the caller's record array. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeServers

open private terminalPrepareSelectBank terminalPrepareSlotBank
  from DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation

private abbrev nonrootCoordinateBank (i : Fin 20) : Fin 87 := (i.natAdd 43).castAdd 24

private abbrev nonrootCoordinateSources : Fin 9 → Fin 87 := ![56, 38, 39, 41, 42, 4, 3, 13, 16]

private abbrev nonrootCoordinateTargets (i : Fin 9) : Fin 87 := nonrootCoordinateBank (i.castAdd 11)

/-- Prepare the selected coordinate and complete its record array at the address
in register 56. Registers 1 and 13 hold the terminal ordinal and coordinate mask.
Register 67 reports whether the shared and active letters agree. -/
noncomputable def directNonrootCoordinatePrepareCode (jStar m depth : ℕ) : Code Basis.standard 87 :=
  .seq (terminalSelectorInputsCode.rename terminalPrepareSelectBank) <|
  .seq ((finalTerminalSummarySlotCode jStar m depth).rename terminalPrepareSlotBank) <|
  .seq (copyBank nonrootCoordinateSources nonrootCoordinateTargets 86) <|
  .seq (directNonrootCompletionCode.rename nonrootCoordinateBank) <|
  .seq (.op (.copy 56 43)) (.op (.copy 67 52))

/-- Time for geometry selection, coordinate lookup, completion and the result copies. -/
def directNonrootCoordinatePrepareTime (j jStar depth : ℕ) : ℕ :=
  18 * depth + directNonrootCompletionTime (lagrangeWidth j) (lagrangeWidth jStar) + 25

/-- Static geometry, destination and shared assignment inputs for a coordinate call. -/
structure DirectNonrootCoordinatePrepareAt (j jStar m geom base sharedMask sharedWord : ℕ)
    (x : Data 87) : Prop where
  geometry : x.regs 0 = geom
  terminalCount : x.regs 2 = truncationBlocks j jStar
  terminalWidth : x.regs 3 = lagrangeWidth jStar
  parentWidth : x.regs 38 = lagrangeWidth j
  letterWidth : x.regs 39 = m
  sharedMask_eq : x.regs 41 = sharedMask
  sharedWord_eq : x.regs 42 = sharedWord
  recordBase : x.regs 56 = base

/-- Decode the chosen coordinate using the retained geometry and complete it
with the shared assignment. Only the destination record array can change. -/
theorem direct_nonroot_coordinate_prepare_execBounded
    {Alphabet : Type} [Fintype Alphabet] {W L j jStar m geom base depth : ℕ}
    {labels : TruncationLabels j jStar} (letter : Alphabet ≃ Fin (2 ^ m))
    (construction : TruncationConstruction labels) (hValid : construction.Valid)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) {x : Data 87}
    (hInputs : DirectNonrootCoordinatePrepareAt j jStar m geom base
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val x)
    (hν : x.regs 1 = ν.val)
    (hGeometry : Block.HoldsList geom
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) x.mem)
    (hGeomFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hRecordFit : Fits W (base + lagrangeWidth j))
    (hRecordBound : base + lagrangeWidth j ≤ L)
    (hSep : DisjointWords base (lagrangeWidth j)
      (terminalSelectorPositionBase geom j jStar ν.val) (lagrangeWidth jStar))
    (hDegree : Fits W (stageFieldDegree jStar)) (hDepth : Fits W (2 ^ depth))
    (hWidth : lagrangeWidth jStar ≤ W) (hParent : lagrangeWidth j ≤ W)
    (hBits : m < W) (hCutBits : m * lagrangeWidth jStar ≤ W)
    (hSharedFit : Fits W (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val) :
    let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let typed := letter.trans (finCongr hCard.symm)
    let i := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed c).val
    let φ := (labels.path p.1).terminalEmbedding ν
    let active := (Function.Embedding.subtype fun t => t ∈ c.1.val).trans φ
    x.regs 17 = i → stageFieldDegree jStar * i < 2 ^ depth →
    ∃ y, ExecBounded W L (directNonrootCoordinatePrepareCode jStar m depth) x y
        (directNonrootCoordinatePrepareTime j jStar depth) ∧
      y.regs 1 = ν.val ∧ y.regs 13 = entryMask c.1.val ∧ y.regs 56 = base ∧
      (y.regs 67 ≠ 0 ↔ wordConsistent active p.2 c.2) ∧
      (y.regs 67 ≠ 0 → ∃ z : Fin (lagrangeWidth j) → Alphabet,
        (∀ i, y.mem (y.regs 56 + i.val) = (letter (z i)).val) ∧
        (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
        (fun i : c.1.val => z (φ i)) = c.2) ∧
      FrameWords x y base (lagrangeWidth j) ∧
      DirectNonrootCoordinatePrepareAt j jStar m geom base
        (recordPositionMask (labels.path p.1).sharedPositions)
        (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val y ∧
      (∀ k : Fin 87, k ≠ 4 → k ≠ 5 → (k.val < 10 ∨ 19 ≤ k.val) →
        (k.val < 43 ∨ 63 ≤ k.val) → k ≠ 67 → y.regs k = x.regs k) := by
  dsimp only
  intro hi hRange
  let row := terminalSelectorPositionBase geom j jStar ν.val
  let φ := (labels.path p.1).terminalEmbedding ν
  let shared := (labels.path p.1).sharedPositions
  let hCard : Fintype.card Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
  let dense := terminalSummaryDenseLetters (letter.trans (finCongr hCard.symm)) c
  obtain ⟨a, ha, haRow, _, haPositions, haFit, haBound, haMem, haKeep⟩ :=
    terminal_selector_inputs_execBounded construction hValid p.1 ν terminalPrepareSelectBank
      (by decide) hInputs.geometry hν hInputs.terminalCount hInputs.terminalWidth hGeometry hGeomFit hGeomBound
  obtain ⟨b, hb, ⟨hbMask, hbDense, _, hbMem⟩, hbKeep⟩ :=
    TreeMain.execBounded_rename_post (x := a) (by decide : terminalPrepareSlotBank.Injective)
      (final_terminal_summary_slot_execBounded (x := a.comap terminalPrepareSlotBank)
        letter c hDegree hDepth hWidth hCutBits ((haKeep 17 (by decide) (by decide)).trans hi) hRange)
  obtain ⟨d, hd, hdMem, hdData, hdKeep⟩ := copyBank_execBounded (B := Basis.standard)
    nonrootCoordinateSources nonrootCoordinateTargets 86 (by decide) (by decide) W L b
  have hSlotFrame (k : Fin 87) (hk : k.val < 10 ∨ 19 ≤ k.val) : b.regs k = a.regs k := by
    apply hbKeep k
    intro i he
    have hv := congrArg Fin.val he
    change 10 + i.val = k.val at hv
    have := i.isLt
    omega
  have hbStatic (k : Fin 87) (hk : k.val ∈ [0, 1, 2, 3, 38, 39, 41, 42, 56]) : b.regs k = x.regs k := by
    obtain ⟨hSlot, h4, h5⟩ :=
      (by decide : ∀ k : Fin 87, k.val ∈ [0, 1, 2, 3, 38, 39, 41, 42, 56] →
        (k.val < 10 ∨ 19 ≤ k.val) ∧ k ≠ 4 ∧ k ≠ 5) k hk
    exact (hSlotFrame k hSlot).trans (haKeep k h4 h5)
  have hbRow : b.regs 4 = row := (hSlotFrame 4 (by decide)).trans haRow
  have hCall : DirectNonrootCompletionAt W L base (lagrangeWidth j) m (recordPositionMask shared)
      (packedSharedCode letter shared p.2).val row (lagrangeWidth jStar) (entryMask c.1.val) dense φ
      (d.comap nonrootCoordinateBank) := by
    refine ⟨(hdData 0).trans ((hbStatic 56 (by decide)).trans hInputs.recordBase),
      (hdData 1).trans ((hbStatic 38 (by decide)).trans hInputs.parentWidth),
      (hdData 2).trans ((hbStatic 39 (by decide)).trans hInputs.letterWidth),
      (hdData 3).trans ((hbStatic 41 (by decide)).trans hInputs.sharedMask_eq),
      (hdData 4).trans ((hbStatic 42 (by decide)).trans hInputs.sharedWord_eq),
      (hdData 5).trans hbRow,
      (hdData 6).trans ((hbStatic 3 (by decide)).trans hInputs.terminalWidth),
      (hdData 7).trans hbMask, (hdData 8).trans hbDense, ?_, hSharedFit, ?_, ?_,
      Nat.pow_lt_pow_right (by decide) hBits, hRecordFit, haFit, hRecordBound, haBound, hSep, ?_⟩
    · exact (word_of_bits_lt _).trans_le (Nat.pow_le_pow_right two_pos hParent)
    · rw [entry_mask_eq_finset_position_mask]
      exact (finsetPositionMask_fits c.1.val).trans_le (Nat.pow_le_pow_right two_pos hWidth)
    · dsimp only [dense]
      rw [terminal_summary_dense_letters_eq_record_code letter c]
      exact (recordCode letter _).isLt.trans_le (Nat.pow_le_pow_right two_pos hCutBits)
    · intro i
      exact (congrFun (hdMem.trans hbMem) _).trans (haPositions i)
  obtain ⟨e, he, ⟨heFlag, heRecord, heFrame, heInputs⟩, heOutside⟩ :=
    TreeMain.execBounded_rename_post (x := d) (by decide : nonrootCoordinateBank.Injective)
      (direct_nonroot_completion_execBounded letter φ shared p.2 c hCall)
  let y := (e.set 56 (e.regs 43)).set 67 (e.regs 52)
  have hy : ExecBounded (B := Basis.standard) W L (.seq (.op (.copy 56 43)) (.op (.copy 67 52))) e y 2 :=
    ExecBounded.copy.seq ExecBounded.copy
  have hy56 : y.regs 56 = base := by
    have hBase : e.regs 43 = base := (heInputs 0 (by decide)).trans hCall.base_reg
    exact (Data.set_regs_of_ne (by decide) _).trans ((Data.set_regs_self ..).trans
      hBase)
  have hy67 : y.regs 67 = e.regs 52 := Data.set_regs_self ..
  have hbFrame (k : Fin 87) (hk : k.val < 43 ∨ 63 ≤ k.val) (h67 : k ≠ 67) :
      y.regs k = b.regs k := by
    have hOutside (i : Fin 20) : nonrootCoordinateBank i ≠ k := by
      intro heq
      have hv := congrArg Fin.val heq
      change 43 + i.val = k.val at hv
      have := i.isLt
      omega
    have h56 : k ≠ 56 := (hOutside 13).symm
    exact (Data.set_regs_of_ne h67 _).trans ((Data.set_regs_of_ne h56 _).trans
      ((heOutside k hOutside).trans (hdKeep k (fun i => hOutside (i.castAdd 11)))))
  have hRegs (k : Fin 87) (h4 : k ≠ 4) (h5 : k ≠ 5) (hSlot : k.val < 10 ∨ 19 ≤ k.val)
      (hOutside : k.val < 43 ∨ 63 ≤ k.val) (h67 : k ≠ 67) : y.regs k = x.regs k :=
    (hbFrame k hOutside h67).trans ((hSlotFrame k hSlot).trans (haKeep k h4 h5))
  have hStatic (k : Fin 87) (hk : k.val ∈ [0, 1, 2, 3, 38, 39, 41, 42]) : y.regs k = x.regs k := by
    have hOutside := (by decide : ∀ k : Fin 87, k.val ∈ [0, 1, 2, 3, 38, 39, 41, 42] →
      (k.val < 43 ∨ 63 ≤ k.val) ∧ k ≠ 67 ∧ k.val ∈ [0, 1, 2, 3, 38, 39, 41, 42, 56]) k hk
    exact (hbFrame k hOutside.1 hOutside.2.1).trans (hbStatic k hOutside.2.2)
  refine ⟨y, (ha.seq (hb.seq (hd.seq (he.seq hy)))).mono (by unfold directNonrootCoordinatePrepareTime; omega),
    (hStatic 1 (by decide)).trans hν, (hbFrame 13 (by decide) (by decide)).trans hbMask, hy56,
    hy67.symm ▸ heFlag, ?_, ?_, ?_, hRegs⟩
  · intro hFlag
    obtain ⟨z, hShared, hActive, hRecord⟩ := heRecord (hy67 ▸ hFlag)
    refine ⟨z, ?_, hShared, hActive⟩
    intro i
    rw [hy56]
    exact hRecord i
  · intro addr hOutside
    exact (heFrame addr hOutside).trans (congrFun (hdMem.trans (hbMem.trans haMem)) addr)
  · exact ⟨(hStatic 0 (by decide)).trans hInputs.geometry,
      (hStatic 2 (by decide)).trans hInputs.terminalCount,
      (hStatic 3 (by decide)).trans hInputs.terminalWidth,
      (hStatic 38 (by decide)).trans hInputs.parentWidth,
      (hStatic 39 (by decide)).trans hInputs.letterWidth,
      (hStatic 41 (by decide)).trans hInputs.sharedMask_eq,
      (hStatic 42 (by decide)).trans hInputs.sharedWord_eq, hy56⟩

end DesignPIR.Lib.RTreeTime
