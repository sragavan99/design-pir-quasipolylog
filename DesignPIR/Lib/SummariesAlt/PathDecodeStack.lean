import DesignPIR.Lib.Summaries.StoreRegisters
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Stack for pending nodes of a preorder path scan -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- The next subtree's remaining depth and the answer mask required by its parent.
The root does not have a required answer mask. -/
structure PathDecodeFrame where
  depth : ℕ
  expectedAnswerMask : ℕ
  requireExpected : Bool

/-- A stack frame occupies three consecutive words. -/
def PathDecodeFrame.words (frame : PathDecodeFrame) : List ℕ :=
  [frame.depth, frame.expectedAnswerMask, frame.requireExpected.toNat]

def pathDecodeStackWords (frames : List PathDecodeFrame) : List ℕ :=
  frames.flatMap PathDecodeFrame.words

@[simp] theorem pathDecodeStackWords_append (frames next : List PathDecodeFrame) :
    pathDecodeStackWords (frames ++ next) = pathDecodeStackWords frames ++ pathDecodeStackWords next :=
  List.flatMap_append

@[simp] theorem pathDecodeStackWords_singleton (frame : PathDecodeFrame) :
    pathDecodeStackWords [frame] = frame.words := by
  simp [pathDecodeStackWords]

@[simp] theorem pathDecodeStackWords_length (frames : List PathDecodeFrame) :
    (pathDecodeStackWords frames).length = 3 * frames.length := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    change (frame.words ++ pathDecodeStackWords rest).length = 3 * (rest.length + 1)
    rw [List.length_append, ih]
    change 3 + 3 * rest.length = 3 * (rest.length + 1)
    omega

/-- The cursor is the exclusive end of the frames stored in bottom-to-top order. -/
structure PathDecodeStackAt (base : ℕ) (frames : List PathDecodeFrame) (x : Data 6) : Prop where
  cursor_eq : x.regs 0 = base + (pathDecodeStackWords frames).length
  holds : Block.HoldsList base (pathDecodeStackWords frames) x.mem

/-- Registers 1, 2, and 3 carry the three words of the current frame. -/
structure PathDecodeFrameRegisters (frame : PathDecodeFrame) (x : Data 6) : Prop where
  depth_eq : x.regs 1 = frame.depth
  expected_eq : x.regs 2 = frame.expectedAnswerMask
  required_eq : x.regs 3 = frame.requireExpected.toNat

/-- An empty stack has its cursor at the base and places no constraint on memory. -/
theorem pathDecodeStackAt_empty {base : ℕ} {x : Data 6} (h : x.regs 0 = base) :
    PathDecodeStackAt base [] x :=
  ⟨h, Block.holdsList_nil _ _⟩

/-- Store the frame at the exclusive end, using the constant one in register 4. -/
def pathDecodePushCode : Code Basis.standard 6 :=
  storeRegistersCode 0 4 [1, 2, 3]

/-- Pop by decrementing the exclusive cursor before each load. -/
def pathDecodePopCode : Code Basis.standard 6 :=
  .seq (.op (.bin .sub 0 0 4)) <|
  .seq (.op (.load 3 0)) <|
  .seq (.op (.bin .sub 0 0 4)) <|
  .seq (.op (.load 2 0)) <|
  .seq (.op (.bin .sub 0 0 4)) (.op (.load 1 0))

/-- Push appends an exact frame, retains the previous stack, and changes only the cursor
and the three new memory cells. -/
theorem pathDecodePushCode_exec {base W : ℕ} {frames : List PathDecodeFrame} {frame : PathDecodeFrame}
    {x : Data 6} (hone : x.regs 4 = 1) (hstack : PathDecodeStackAt base frames x)
    (hframe : PathDecodeFrameRegisters frame x) (hEnd : Fits W (x.regs 0 + 3)) :
    ∃ y, Exec W pathDecodePushCode x y 7 ∧ PathDecodeStackAt base (frames ++ [frame]) y ∧
      (∀ r, r ≠ 0 → y.regs r = x.regs r) ∧
      (∀ a, a < x.regs 0 ∨ x.regs 0 + 3 ≤ a → y.mem a = x.mem a) := by
  have hne : ∀ r ∈ ([1, 2, 3] : List (Fin 6)), r ≠ 0 := by decide
  obtain ⟨y, he, hCursor, hRegs, hNew, hMem⟩ :=
    storeRegistersCode_exec 0 4 [1, 2, 3] x (by decide) hone hne hEnd
  have hNew' : Block.HoldsList (base + (pathDecodeStackWords frames).length) frame.words y.mem := by
    simpa only [hstack.cursor_eq, List.map_cons, List.map_nil, hframe.depth_eq, hframe.expected_eq,
      hframe.required_eq, PathDecodeFrame.words] using hNew
  have hOld : Block.HoldsList base (pathDecodeStackWords frames) y.mem :=
    hstack.holds.frame fun a _ ha => hMem a (Or.inl (hstack.cursor_eq.symm ▸ ha))
  refine ⟨y, he, ⟨?_, ?_⟩, hRegs, hMem⟩
  · rw [hCursor, hstack.cursor_eq, pathDecodeStackWords_append, pathDecodeStackWords_singleton,
      List.length_append]
    change base + (pathDecodeStackWords frames).length + 3 =
      base + ((pathDecodeStackWords frames).length + 3)
    omega
  · simpa only [pathDecodeStackWords_append, pathDecodeStackWords_singleton] using hOld.append hNew'

/-- Pop restores the appended frame and moves the cursor to the exclusive end of the
remaining prefix. The routine reads the popped words without writing memory. -/
theorem pathDecodePopCode_exec {base W : ℕ} {frames : List PathDecodeFrame} {frame : PathDecodeFrame}
    {x : Data 6} (hone : x.regs 4 = 1) (hstack : PathDecodeStackAt base (frames ++ [frame]) x)
    (hEnd : Fits W (x.regs 0)) :
    ∃ y, Exec W pathDecodePopCode x y 6 ∧ PathDecodeStackAt base frames y ∧
      PathDecodeFrameRegisters frame y ∧ (∀ r : Fin 6, 4 ≤ r.val → y.regs r = x.regs r) ∧
      y.mem = x.mem := by
  let prefixWords := pathDecodeStackWords frames
  let top := base + prefixWords.length
  have hCursor : x.regs 0 = top + 3 := by
    rw [hstack.cursor_eq, pathDecodeStackWords_append, pathDecodeStackWords_singleton, List.length_append]
    change base + (prefixWords.length + 3) = base + prefixWords.length + 3
    omega
  have hBoth : Block.HoldsList base (prefixWords ++ frame.words) x.mem := by
    simpa only [prefixWords, pathDecodeStackWords_append, pathDecodeStackWords_singleton] using hstack.holds
  have hPrefix : Block.HoldsList base prefixWords x.mem := by
    simpa only [List.take_left] using hBoth.take prefixWords.length
  have hGet (i : ℕ) (hi : i < frame.words.length) : x.mem (top + i) = frame.words[i] := by
    have hall : prefixWords.length + i < (prefixWords ++ frame.words).length := by
      rw [List.length_append]
      omega
    have hh := hBoth.get (prefixWords.length + i) hall
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at hh
    simpa only [top, Nat.add_assoc, Nat.add_sub_cancel_left] using hh
  have hDepth : x.mem top = frame.depth := by
    simpa only [Nat.add_zero, PathDecodeFrame.words, List.getElem_cons_zero] using hGet 0 (by change 0 < 3; decide)
  have hMask : x.mem (top + 1) = frame.expectedAnswerMask := hGet 1 (by change 1 < 3; decide)
  have hFlag : x.mem (top + 2) = frame.requireExpected.toNat := hGet 2 (by change 2 < 3; decide)
  have h2 : Fits W (top + 2) := hEnd.of_le (by omega)
  have h1 : Fits W (top + 1) := hEnd.of_le (by omega)
  have h0 : Fits W top := hEnd.of_le (by omega)
  have hSub2 : top + 3 - 1 = top + 2 := by omega
  have hSub1 : top + 2 - 1 = top + 1 := by omega
  have hSub0 : top + 1 - 1 = top := by omega
  unfold pathDecodePopCode
  wram_exec [hone, hCursor, hSub2, hSub1, hSub0, h2, h1, h0, hDepth, hMask, hFlag]
  refine ⟨⟨rfl, hPrefix⟩, ⟨rfl, rfl, rfl⟩, ?_, rfl⟩
  intro i hi
  have hne (j : Fin 6) (hj : j.val < 4) : i ≠ j := by rintro rfl; omega
  simp (disch := exact hne _ (by decide)) only [Data.set, Function.update_of_ne]

end DesignPIR.Lib.Summaries
