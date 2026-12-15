import DesignPIR.Lib.TreeServers.TerminalSelectorInputs
import DesignPIR.Lib.TreeServers.NonrootTermMasks

/-! Feed one decoded terminal's geometry and answer mask to the nonroot row evaluator. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables Summaries SummariesAlt

/-- Select the runtime terminal row, pass its positions to completion and
emit the matching-term mask table consumed by the row writer. -/
noncomputable def nonrootGeometryMasksCode {r : ℕ} (jStar : ℕ)
    (geometry : Fin 6 → Fin r) (positions : Fin r) (emitter : Fin 7 → Fin r)
    (writer : Fin 56 → Fin r) : Code Basis.standard r :=
  .seq (terminalSelectorInputsCode.rename geometry) <|
  .seq (.op (.copy positions (geometry 4))) <|
  .seq (.op (.copy (emitter 0) (geometry 5))) (nonrootTermMasksCode jStar emitter writer)

open Classical in
/-- The completion position row is retained across the exact matching-mask write.
The prepared mask base, stride and count are ready for the wide term callback. -/
theorem nonroot_geometry_masks_execBounded {r W L j jStar geometryBase maskBase : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hValid : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (geometry : Fin 6 → Fin r) (positions : Fin r) (emitter : Fin 7 → Fin r)
    (writer : Fin 56 → Fin r) (stride : Fin r)
    (hGeometry : geometry.Injective) (hEmitter : emitter.Injective) (hWriter : writer.Injective)
    (hEmitterWriter : ∀ i k, writer i ≠ emitter k)
    (hPositionsMask : positions ≠ geometry 5)
    (hPositionsEmitter : ∀ k, emitter k ≠ positions) (hPositionsCount : positions ≠ writer 26)
    (hStrideEmitter : ∀ k, emitter k ≠ stride) (hStrideCount : stride ≠ writer 26)
    {x : Data r}
    (hBase : x.regs (geometry 0) = geometryBase) (hOrdinal : x.regs (geometry 1) = ν.val)
    (hCount : x.regs (geometry 2) = truncationBlocks j jStar)
    (hWidth : x.regs (geometry 3) = lagrangeWidth jStar)
    (hMem : Block.HoldsList geometryBase
      ((decodedPathOfTrace (j - jStar) (construction.label η).val).geometryWords jStar) x.mem)
    (hGeomFit : Fits W (geometryBase + truncationBlocks j jStar +
      truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBelow : geometryBase + truncationBlocks j jStar +
      truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hMaskBase : x.regs (emitter 1) = maskBase) (hStride : x.regs stride = 2 ^ jStar)
    (hMaskBaseKeep : emitter 1 ≠ geometry 4 ∧ emitter 1 ≠ geometry 5)
    (hStrideKeep : stride ≠ geometry 4 ∧ stride ≠ geometry 5 ∧ stride ≠ positions)
    (tower : Legacy.Statements.lem_tower) (hOne : Fits W 1) (hWord : lagrangeWidth jStar ≤ W) :
    let answer := (labels.path η).terminalAnswerSet ν
    let count := terminalMatchingTermCount jStar answer
    let row := terminalSelectorPositionBase geometryBase j jStar ν.val
    Fits W (maskBase + count * 2 ^ jStar) → maskBase + count * 2 ^ jStar ≤ L →
    DisjointWords maskBase (count * 2 ^ jStar) row (lagrangeWidth jStar) →
    ∃ y, ExecBounded W L (nonrootGeometryMasksCode jStar geometry positions emitter writer) x y
        (5 + (1 + (1 + (terminalTermMasksTime jStar + 1)))) ∧
      y.regs positions = row ∧ Fits W (row + lagrangeWidth jStar) ∧ row + lagrangeWidth jStar ≤ L ∧
      (∀ i : Fin (lagrangeWidth jStar), y.mem (row + i.val) = ((labels.path η).terminalEmbedding ν i).val) ∧
      y.regs (writer 26) = count ∧
      y.regs (emitter 1) = maskBase ∧ y.regs stride = 2 ^ jStar ∧
      Block.HoldsList maskBase (terminalTermMaskWords jStar answer) y.mem ∧
      FrameWords x y maskBase (count * 2 ^ jStar) ∧
      (∀ k, k ≠ geometry 4 → k ≠ geometry 5 → k ≠ positions →
        (∀ i, emitter i ≠ k) → k ≠ writer 26 → y.regs k = x.regs k) := by
  dsimp only
  intro hFit hL hSep
  obtain ⟨u, hu, huRow, huMask, huAt, huFit, huEnd, huMem, huKeep⟩ :=
    terminal_selector_inputs_execBounded construction hValid η ν geometry hGeometry
      hBase hOrdinal hCount hWidth hMem hGeomFit hGeomBelow
  let a := u.set positions (u.regs (geometry 4))
  let b := a.set (emitter 0) (a.regs (geometry 5))
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy positions (geometry 4))) u a 1 :=
    ExecBounded.copy
  have hb : ExecBounded (B := Basis.standard) W L (.op (.copy (emitter 0) (geometry 5))) a b 1 :=
    ExecBounded.copy
  have hbPos : b.regs positions = terminalSelectorPositionBase geometryBase j jStar ν.val :=
    (Data.set_regs_of_ne (hPositionsEmitter 0).symm _).trans ((Data.set_regs_self ..).trans huRow)
  have hbMask : b.regs (emitter 0) = finsetPositionMask ((labels.path η).terminalAnswerSet ν) := by
    rw [Data.set_regs_self, Data.set_regs_of_ne hPositionsMask.symm, huMask]
    exact (TreeMain.finset_position_mask_eq_record_position_mask _).symm
  have hbBase : b.regs (emitter 1) = maskBase :=
    (Data.set_regs_of_ne (hEmitter.ne (by decide : (1 : Fin 7) ≠ 0)) _).trans
      ((Data.set_regs_of_ne (hPositionsEmitter 1) _).trans
        ((huKeep _ hMaskBaseKeep.1 hMaskBaseKeep.2).trans hMaskBase))
  have hbStride : b.regs stride = 2 ^ jStar :=
    (Data.set_regs_of_ne (hStrideEmitter 0).symm _).trans
      ((Data.set_regs_of_ne hStrideKeep.2.2 _).trans ((huKeep _ hStrideKeep.1 hStrideKeep.2.1).trans hStride))
  obtain ⟨y, hy, hyMask⟩ := nonroot_term_masks_execBounded emitter writer stride hEmitter hWriter
    hEmitterWriter tower ((labels.path η).terminalAnswerSet ν) hbMask hbBase hbStride
    hStrideEmitter hStrideCount hOne hWord hFit hL
  refine ⟨y, hu.seq (ha.seq (hb.seq hy)), (hyMask.regsKeep _ hPositionsEmitter hPositionsCount).trans hbPos,
    huFit, huEnd, ?_, hyMask.count, hyMask.args.1, hyMask.args.2.1, hyMask.args.2.2, ?_, ?_⟩
  · intro i
    exact (hyMask.frame _ (outside_words_of_disjoint hSep i.isLt)).trans (huAt i)
  · intro addr haddr
    exact (hyMask.frame addr haddr).trans (congrFun huMem addr)
  · intro k h4 h5 hPos he hw
    exact (hyMask.regsKeep k he hw).trans ((Data.set_regs_of_ne (he 0).symm _).trans
      ((Data.set_regs_of_ne hPos _).trans (huKeep k h4 h5)))

end DesignPIR.Lib.TreeServers
