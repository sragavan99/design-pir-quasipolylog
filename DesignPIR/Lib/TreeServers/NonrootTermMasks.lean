import DesignPIR.Lib.SummariesAlt.TerminalTermMasks
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Prepare the fixed-stride factor mask block for the wide selector writer. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.Lib.Summaries DesignPIR.Lib.Tables RamKit

/-- Run the terminal mask emitter and copy its matching-term count into the
selector writer's count register. The emitter takes the answer mask and
output base in its slots 0 and 1. -/
noncomputable def nonrootTermMasksCode {r : ℕ} (j : ℕ)
    (emitter : Fin 7 → Fin r) (writer : Fin 56 → Fin r) : Code Basis.standard r :=
  .seq ((terminalTermMasksCode j).rename emitter) (.op (.copy (writer 26) (emitter 3)))

/-- The synchronized term enumeration, writer inputs, and memory frame after
preparing one terminal's factor-mask block. -/
structure NonrootTermMasksResult {r j : ℕ} (W L base : ℕ)
    (emitter : Fin 7 → Fin r) (writer : Fin 56 → Fin r) (stride : Fin r)
    (answer : Finset (Fin (lagrangeWidth j))) (x y : Data r) : Prop where
  count : y.regs (writer 26) = terminalMatchingTermCount j answer
  answerMask : y.regs (emitter 0) = finsetPositionMask answer
  workspaceEnd : y.regs (emitter 2) = base + terminalMatchingTermCount j answer * 2 ^ j
  args : y.regs (emitter 1) = base ∧ y.regs stride = 2 ^ j ∧
    Block.HoldsList base (terminalTermMaskWords j answer) y.mem
  endFits : Fits W (base + terminalMatchingTermCount j answer * 2 ^ j)
  endBelow : base + terminalMatchingTermCount j answer * 2 ^ j ≤ L
  writerKeep : ∀ i : Fin 56, i ≠ 26 → y.regs (writer i) = x.regs (writer i)
  regsKeep : ∀ i, (∀ k, emitter k ≠ i) → i ≠ writer 26 → y.regs i = x.regs i
  frame : FrameWords x y base (terminalMatchingTermCount j answer * 2 ^ j)

/-- Prepare the block read by the term callback. The writer count comes from
the same enumeration whose rows have stride `2 ^ j`. -/
theorem nonroot_term_masks_execBounded {r W L j base : ℕ} {x : Data r}
    (emitter : Fin 7 → Fin r) (writer : Fin 56 → Fin r) (stride : Fin r)
    (hEmitter : emitter.Injective) (hWriter : writer.Injective)
    (hBanks : ∀ i k, writer i ≠ emitter k)
    (tower : Legacy.Statements.lem_tower) (answer : Finset (Fin (lagrangeWidth j)))
    (hAnswer : x.regs (emitter 0) = finsetPositionMask answer)
    (hBase : x.regs (emitter 1) = base) (hStride : x.regs stride = 2 ^ j)
    (hStrideBank : ∀ k, emitter k ≠ stride) (hStrideCount : stride ≠ writer 26)
    (hOne : Fits W 1) (hWidth : lagrangeWidth j ≤ W)
    (hFit : Fits W (base + terminalMatchingTermCount j answer * 2 ^ j))
    (hL : base + terminalMatchingTermCount j answer * 2 ^ j ≤ L) :
    ∃ y, ExecBounded W L (nonrootTermMasksCode j emitter writer) x y (terminalTermMasksTime j + 1) ∧
      NonrootTermMasksResult W L base emitter writer stride answer x y := by
  have hLen := terminal_term_mask_words_length tower answer
  have hPow : 1 ≤ 2 ^ j := Nat.succ_le_of_lt (Nat.two_pow_pos j)
  have hCount : Fits W (terminalMatchingTermCount j answer) := by
    apply hFit.of_le
    have hCountLe : terminalMatchingTermCount j answer ≤ terminalMatchingTermCount j answer * 2 ^ j := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (terminalMatchingTermCount j answer) hPow
    exact hCountLe.trans (Nat.le_add_left ..)
  have hEmitFit : Fits W ((x.comap emitter).regs 1 + (terminalTermMaskWords j answer).length) := by
    change Fits W (x.regs (emitter 1) + (terminalTermMaskWords j answer).length)
    rwa [hBase, hLen]
  have hEmitL : (x.comap emitter).regs 1 + (terminalTermMaskWords j answer).length ≤ L := by
    change x.regs (emitter 1) + (terminalTermMaskWords j answer).length ≤ L
    rwa [hBase, hLen]
  obtain ⟨a, ha, ⟨haMask, haBase, haEnd, haCount, haBlock, haFrame⟩, haKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) hEmitter
      (terminal_term_masks_execBounded answer hAnswer hOne hWidth hCount hEmitFit hEmitL)
  let y := a.set (writer 26) (a.regs (emitter 3))
  have hy : ExecBounded (B := Basis.standard) W L
      (.op (.copy (writer 26) (emitter 3))) a y 1 := ExecBounded.copy
  have hyEmit (i : Fin 7) : y.regs (emitter i) = a.regs (emitter i) :=
    Data.set_regs_of_ne (hBanks 26 i).symm _
  have hyKeep (i : Fin r) (he : ∀ k, emitter k ≠ i) (hw : i ≠ writer 26) :
      y.regs i = x.regs i := (Data.set_regs_of_ne hw _).trans (haKeep i he)
  have haBase' : a.regs (emitter 1) = base := haBase.trans hBase
  have hyBlock : Block.HoldsList base (terminalTermMaskWords j answer) y.mem := by
    change Block.HoldsList base (terminalTermMaskWords j answer) (a.comap emitter).mem
    exact hBase ▸ haBlock
  have hyFrame : FrameWords x y base (terminalMatchingTermCount j answer * 2 ^ j) := by
    intro p hp
    apply haFrame p
    change OutsideWords (x.regs (emitter 1)) (terminalTermMaskWords j answer).length p
    rwa [hBase, hLen]
  refine ⟨y, ha.seq hy, ?_⟩
  refine ⟨(Data.set_regs_self ..).trans haCount, (hyEmit 0).trans (haMask.trans hAnswer), ?_,
    ⟨(hyEmit 1).trans haBase', (hyKeep stride hStrideBank hStrideCount).trans hStride, hyBlock⟩,
    hFit, hL, ?_, hyKeep, hyFrame⟩
  · have haEnd' : a.regs (emitter 2) = x.regs (emitter 1) + (terminalTermMaskWords j answer).length :=
      haEnd
    rw [hBase, hLen] at haEnd'
    exact (hyEmit 2).trans haEnd'
  · intro i hi
    exact hyKeep (writer i) (fun k => (hBanks i k).symm) (hWriter.ne hi)

end DesignPIR.Lib.TreeServers
