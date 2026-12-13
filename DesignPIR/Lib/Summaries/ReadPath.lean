import DesignPIR.Lib.SummariesAlt.ReadNodeBounded
import DesignPIR.Lib.Summaries.PathDecodeModel
import DesignPIR.Lib.Summaries.BoundedPathStack

/-! A uniform preorder writer for packed path labels. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

private def pathNodeBank : Fin 80 → Fin 95 := Fin.castLE (by decide)

private def pathStackBank (i : Fin 6) : Fin 95 :=
  ⟨80 + i.val, by have := i.isLt; omega⟩

private theorem pathNodeBank_inj : pathNodeBank.Injective := by decide
private theorem pathStackBank_inj : pathStackBank.Injective := by decide

private def pathPush : Code Basis.standard 95 := pathDecodePushCode.rename pathStackBank
private def pathPop : Code Basis.standard 95 := pathDecodePopCode.rename pathStackBank

private def pathInitialize : Code Basis.standard 95 :=
  .seq (.op (.copy 80 86)) <|
  .seq (.op (.copy 81 88)) <|
  .seq (.op (.const 85 0)) <|
  .seq (.op (.copy 82 85)) <|
  .seq (.op (.copy 83 85)) <|
  .seq (.op (.const 84 1)) <|
  .op (.copy 94 84)

private def pathPrepareNode : Code Basis.standard 95 :=
  .seq (.op (.bin .sub 81 81 84)) <|
  .seq (.op (.bin .add 64 87 81)) <|
  .seq (.op (.copy 65 89)) <|
  .seq (.op (.copy 66 90)) <|
  .op (.copy 67 91)

private def pathLoadAccepted : Code Basis.standard 95 :=
  .seq (.op (.copy 90 59)) <|
  .seq (.op (.copy 91 60)) <|
  .seq (.op (.copy 82 56)) (.op (.copy 83 84))

private def pathAccept : Code Basis.standard 95 :=
  .seq pathLoadAccepted <| .seq pathPush <|
  .seq (.op (.copy 82 55)) pathPush

private def pathReject : Code Basis.standard 95 :=
  .seq (.op (.copy 80 86)) (.op (.copy 94 85))

private def pathCheck : Code Basis.standard 95 :=
  .branch (.eq 53 84)
    (.branch (.eq 83 85) pathAccept (.branch (.eq 82 58) pathAccept pathReject))
    pathReject

private def pathBody : Code Basis.standard 95 :=
  .seq pathPop <|
  .branch (.eq 81 85) (.op (.copy 94 94)) <|
    .seq pathPrepareNode (.seq (readNodeCode.rename pathNodeBank) pathCheck)

/-- Decode a packed path label into preorder workspace. Inputs 86–91 are the
stack base, terminal stage, path depth, packed base, initial bit cursor,
and workspace cursor. The acceptance flag is 94. The advanced cursors on
success are 90 and 91. Each pending frame uses three words. -/
def readPathCode : Code Basis.standard 95 :=
  .seq pathInitialize <| .seq pathPush <| .loop (.lt 86 80) pathBody

/-- Charge a nonterminal for one node decode and two new worklist entries. -/
def readPathSubtreeBudget (jStar : ℕ) : ℕ → ℕ
  | 0 => 10
  | depth + 1 => readNodeBudget (jStar + depth) + 40 + 2 * readPathSubtreeBudget jStar depth

/-- Includes the root push and final loop test. -/
def readPathBudget (jStar depth : ℕ) : ℕ := readPathSubtreeBudget jStar depth + 16

/-- Exclusive end of the whole preorder workspace. -/
def readPathWorkspaceEnd (jStar depth : ℕ) (x : Data 95) : ℕ :=
  x.regs 91 + nodeWorkspaceWords jStar depth

/-- Exclusive end of a sufficient worklist allocation. -/
def readPathStackEnd (depth : ℕ) (x : Data 95) : ℕ :=
  x.regs 86 + 3 * pathDecodeTaskCount depth

/-- The three regions used by the decoder are disjoint and fit below the frontier. -/
structure ReadPathInput (W L jStar depth : ℕ) (x : Data 95) : Prop where
  stage : x.regs 87 = jStar
  depth_eq : x.regs 88 = depth
  field_width : 2 * (jStar + depth) + 2 < W
  position_width : lagrangeWidth (jStar + depth) < W
  bit_end_fit : Fits W (x.regs 90 + traceCodeLength jStar depth)
  workspace_end_fit : Fits W (readPathWorkspaceEnd jStar depth x)
  stack_end_fit : Fits W (readPathStackEnd depth x)
  workspace_end_bound : readPathWorkspaceEnd jStar depth x ≤ L
  stack_end_bound : readPathStackEnd depth x ≤ L
  workspace_stack_disjoint : readPathWorkspaceEnd jStar depth x ≤ x.regs 86 ∨
    readPathStackEnd depth x ≤ x.regs 91
  packed_fits : ∀ i < traceCodeLength jStar depth,
    Fits W (x.regs 89 + (x.regs 90 + i) / W) ∧
      Fits W (x.mem (x.regs 89 + (x.regs 90 + i) / W)) ∧
      x.regs 89 + (x.regs 90 + i) / W < L
  packed_workspace_disjoint : ∀ i < traceCodeLength jStar depth,
    x.regs 89 + (x.regs 90 + i) / W < x.regs 91 ∨
      readPathWorkspaceEnd jStar depth x ≤ x.regs 89 + (x.regs 90 + i) / W
  packed_stack_disjoint : ∀ i < traceCodeLength jStar depth,
    x.regs 89 + (x.regs 90 + i) / W < x.regs 86 ∨
      readPathStackEnd depth x ≤ x.regs 89 + (x.regs 90 + i) / W

/-- The logical read from the packed path input. -/
def pathReader (W : ℕ) (x : Data 95) : TraceFieldReader :=
  fun p c => readField W (x.regs 89) p c x.mem

/-- Complete result of the preorder workspace writer, including its memory frame. -/
structure ReadPathResult (W jStar depth : ℕ) (x y : Data 95) : Prop where
  valid : y.regs 94 = (decodePath (pathReader W x) jStar depth (x.regs 90) none).isSome.toNat
  decoded : ∀ path, decodePath (pathReader W x) jStar depth (x.regs 90) none = some path →
    y.regs 90 = x.regs 90 + traceCodeLength jStar depth ∧
    y.regs 91 = readPathWorkspaceEnd jStar depth x ∧ Block.HoldsList (x.regs 91) path.workspaceWords y.mem
  outside : ∀ a, (a < x.regs 91 ∨ readPathWorkspaceEnd jStar depth x ≤ a) →
    (a < x.regs 86 ∨ readPathStackEnd depth x ≤ a) → y.mem a = x.mem a

/-- Bounded implementation contract for a single decoder node. -/
def ReadPathNodeReady (W L : ℕ) : Prop :=
  ∀ j (x : Data 80), ReadNodeInput W j x →
    (∀ i < stageCodeLength (j + 1), x.regs 65 + (x.regs 66 + i) / W < L) →
    x.regs 67 + (9 + 5 * j) ≤ L →
    ∃ y, ExecBounded W L readNodeCode x y (readNodeBudget j) ∧ ReadNodeResult W j x y

private theorem pathInitialize_exec {W L : ℕ} (x : Data 95) (hW : 0 < W) :
    ∃ y, ExecBounded W L pathInitialize x y 7 ∧
      y.regs 80 = x.regs 86 ∧ y.regs 81 = x.regs 88 ∧
      y.regs 82 = 0 ∧ y.regs 83 = 0 ∧ y.regs 84 = 1 ∧ y.regs 85 = 0 ∧ y.regs 94 = 1 ∧
      y.mem = x.mem := by
  have hf := fits_one hW.ne'
  obtain ⟨y, hy, hrest⟩ :
      ∃ y, Exec W pathInitialize x y 7 ∧
        y.regs 80 = x.regs 86 ∧ y.regs 81 = x.regs 88 ∧
        y.regs 82 = 0 ∧ y.regs 83 = 0 ∧ y.regs 84 = 1 ∧ y.regs 85 = 0 ∧ y.regs 94 = 1 ∧
        y.mem = x.mem := by
    unfold pathInitialize
    wram_exec [hf]
    wram_simp
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hrest⟩

private theorem pathPrepareNode_exec {W L jStar depth : ℕ} (x : Data 95)
    (hj : x.regs 87 = jStar) (hd : x.regs 81 = depth + 1) (hone : x.regs 84 = 1)
    (hfits : Fits W (jStar + depth)) :
    ∃ y, ExecBounded W L pathPrepareNode x y 5 ∧
      y.regs 81 = depth ∧ y.regs 64 = jStar + depth ∧ y.regs 65 = x.regs 89 ∧
      y.regs 66 = x.regs 90 ∧ y.regs 67 = x.regs 91 ∧ y.mem = x.mem := by
  have hf := hfits.of_le (Nat.le_add_left depth jStar)
  obtain ⟨y, hy, hrest⟩ :
      ∃ y, Exec W pathPrepareNode x y 5 ∧
        y.regs 81 = depth ∧ y.regs 64 = jStar + depth ∧ y.regs 65 = x.regs 89 ∧
        y.regs 66 = x.regs 90 ∧ y.regs 67 = x.regs 91 ∧ y.mem = x.mem := by
    unfold pathPrepareNode
    wram_exec [hj, hd, hone, Nat.add_sub_cancel, hf, hfits]
    wram_simp [hj, hd, hone]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hrest⟩

private theorem pathPush_exec {W L base : ℕ} {frames : List PathDecodeFrame}
    {frame : PathDecodeFrame} {x : Data 95} (hone : x.regs 84 = 1)
    (hs : PathDecodeStackAt base frames (x.comap pathStackBank))
    (hf : PathDecodeFrameRegisters frame (x.comap pathStackBank))
    (hfit : Fits W (x.regs 80 + 3)) (hL : x.regs 80 + 3 ≤ L) :
    ∃ y, ExecBounded W L pathPush x y 7 ∧
      PathDecodeStackAt base (frames ++ [frame]) (y.comap pathStackBank) ∧
      (∀ i : Fin 6, i ≠ 0 → y.regs (pathStackBank i) = x.regs (pathStackBank i)) ∧
      (∀ a, a < x.regs 80 ∨ x.regs 80 + 3 ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y, hy, ⟨hStack, hRegs, hMem⟩, _⟩ := TreeMain.execBounded_rename_post pathStackBank_inj
    (pathDecodePushCode_execBounded hone hs hf hfit hL)
  exact ⟨y, hy, hStack, hRegs, hMem⟩

private theorem pathPop_exec {W L base : ℕ} {frames : List PathDecodeFrame}
    {frame : PathDecodeFrame} {x : Data 95} (hone : x.regs 84 = 1)
    (hs : PathDecodeStackAt base (frames ++ [frame]) (x.comap pathStackBank))
    (hfit : Fits W (x.regs 80)) (hL : x.regs 80 ≤ L) :
    ∃ y, ExecBounded W L pathPop x y 6 ∧ PathDecodeStackAt base frames (y.comap pathStackBank) ∧
      PathDecodeFrameRegisters frame (y.comap pathStackBank) ∧ y.regs 84 = x.regs 84 ∧
      y.regs 85 = x.regs 85 ∧ y.mem = x.mem := by
  obtain ⟨y, hy, ⟨hStack, hFrame, hRegs, hMem⟩, _⟩ := TreeMain.execBounded_rename_post pathStackBank_inj
    (pathDecodePopCode_execBounded hone hs hfit hL)
  exact ⟨y, hy, hStack, hFrame, hRegs 4 (by decide), hRegs 5 (by decide), hMem⟩

private theorem pathAccept_exec {W L base depth : ℕ} {frames : List PathDecodeFrame} {x : Data 95}
    (hone : x.regs 84 = 1) (hdepth : x.regs 81 = depth)
    (hs : PathDecodeStackAt base frames (x.comap pathStackBank))
    (hfit : Fits W (x.regs 80 + 6)) (hL : x.regs 80 + 6 ≤ L) :
    ∃ y, ExecBounded W L pathAccept x y 19 ∧
      PathDecodeStackAt base (frames ++ [⟨depth, x.regs 56, true⟩, ⟨depth, x.regs 55, true⟩])
        (y.comap pathStackBank) ∧
      y.regs 90 = x.regs 59 ∧ y.regs 91 = x.regs 60 ∧ y.regs 84 = 1 ∧
      (∀ a, a < x.regs 80 ∨ x.regs 80 + 6 ≤ a → y.mem a = x.mem a) := by
  let a := (((x.set 90 (x.regs 59)).set 91 (x.regs 60)).set 82 (x.regs 56)).set 83 1
  have hae : Exec W pathLoadAccepted x a 4 := by
    unfold pathLoadAccepted
    wram_exec [hone]
  have ha : ExecBounded W L pathLoadAccepted x a 4 :=
    ExecBounded.of_execWithin_regOnly (by decide) hae.within
  have has : PathDecodeStackAt base frames (a.comap pathStackBank) :=
    ⟨by simpa [Data.comap, pathStackBank, a] using hs.cursor_eq, hs.holds⟩
  have haf : PathDecodeFrameRegisters ⟨depth, x.regs 56, true⟩ (a.comap pathStackBank) :=
    ⟨by simpa [Data.comap, pathStackBank, a] using hdepth, by simp [Data.comap, pathStackBank, a],
      by simp [Data.comap, pathStackBank, a]⟩
  have haEnd : a.regs 80 = x.regs 80 := by simp [a]
  obtain ⟨b, hb, hbs, hbr, hbm⟩ := pathPush_exec (L := L)
    (by simpa [a] using hone) has haf
    (by rw [haEnd]; exact hfit.of_le (by omega)) (by rw [haEnd]; omega)
  let c := b.set 82 (b.regs 55)
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy 82 55)) b c 1 := ExecBounded.copy
  have hcEnd : c.regs 80 = x.regs 80 + 3 := by
    change b.regs 80 = x.regs 80 + 3
    have h₁ := hbs.cursor_eq
    have h₀ := hs.cursor_eq
    change b.regs 80 = _ at h₁
    change x.regs 80 = _ at h₀
    rw [pathDecodeStackWords_length, List.length_append, List.length_singleton] at h₁
    rw [pathDecodeStackWords_length] at h₀
    omega
  have hcs : PathDecodeStackAt base (frames ++ [⟨depth, x.regs 56, true⟩]) (c.comap pathStackBank) :=
    ⟨by simpa [Data.comap, pathStackBank, c] using hbs.cursor_eq, hbs.holds⟩
  have hcf : PathDecodeFrameRegisters ⟨depth, x.regs 55, true⟩ (c.comap pathStackBank) := by
    have h81 : b.regs 81 = a.regs 81 := hbr 1 (by decide)
    have h83 : b.regs 83 = a.regs 83 := hbr 3 (by decide)
    exact ⟨by change b.regs 81 = depth; rw [h81]; exact hdepth,
      by change b.regs 55 = x.regs 55; rw [hb.regs_eq (by decide)]; rfl,
      by change b.regs 83 = 1; rw [h83]; rfl⟩
  have h84 : b.regs 84 = a.regs 84 := hbr 4 (by decide)
  obtain ⟨y, hy, hys, hyr, hym⟩ := pathPush_exec (L := L)
    (by change b.regs 84 = 1; rw [h84]; exact hone) hcs hcf
    (by rw [hcEnd]; exact hfit) (by rw [hcEnd]; omega)
  have hsame : c.mem = b.mem := rfl
  refine ⟨y, ?_, by simpa only [List.append_assoc, List.singleton_append] using hys, ?_, ?_, ?_, ?_⟩
  · exact ha.seq (hb.seq (hc.seq hy))
  · rw [hy.regs_eq (by decide), hc.regs_eq (by decide), hb.regs_eq (by decide)]
    rfl
  · rw [hy.regs_eq (by decide), hc.regs_eq (by decide), hb.regs_eq (by decide)]
    rfl
  · change y.regs (pathStackBank 4) = 1
    rw [hyr 4 (by decide)]
    change b.regs 84 = 1
    rw [h84]
    exact hone
  · intro p hp
    rw [hym p (by rw [hcEnd]; omega), hsame, hbm p (by rw [haEnd]; omega)]
    rfl

private theorem pathReject_exec {W L : ℕ} (x : Data 95) (hzero : x.regs 85 = 0) :
    ∃ y, ExecBounded W L pathReject x y 2 ∧
      y.regs 80 = x.regs 86 ∧ y.regs 94 = 0 ∧ y.mem = x.mem := by
  let a := x.set 80 (x.regs 86)
  let y := a.set 94 (a.regs 85)
  exact ⟨y, ExecBounded.copy.seq ExecBounded.copy, rfl, hzero, rfl⟩

private abbrev PathWork := Option (List PathDecodeFrame × List ℕ)

private def pathWorkBudget (jStar : ℕ) : PathWork → ℕ
  | none => 0
  | some (frames, _) => pendingTotal (readPathSubtreeBudget jStar) frames

private def pathMemoryFrame (jStar depth : ℕ) (x y : Data 95) : Prop :=
  ∀ a, (a < x.regs 91 ∨ readPathWorkspaceEnd jStar depth x ≤ a) →
    (a < x.regs 86 ∨ readPathStackEnd depth x ≤ a) → y.mem a = x.mem a

private structure PathProgress (W jStar depth : ℕ) (x : Data 95)
    (frames : List PathDecodeFrame) (written : List ℕ) (y : Data 95) : Prop where
  stack : PathDecodeStackAt (x.regs 86) frames.reverse (y.comap pathStackBank)
  flag : y.regs 94 = 1
  depths : ∀ f ∈ frames, f.depth ≤ depth
  tasks : pendingTotal pathDecodeTaskCount frames ≤ pathDecodeTaskCount depth
  bit_start : x.regs 90 ≤ y.regs 90
  bit_remaining : y.regs 90 + pendingTotal (traceCodeLength jStar) frames =
    x.regs 90 + traceCodeLength jStar depth
  word_cursor : y.regs 91 = x.regs 91 + written.length
  word_remaining : y.regs 91 + pendingTotal (nodeWorkspaceWords jStar) frames =
    readPathWorkspaceEnd jStar depth x
  holds : Block.HoldsList (x.regs 91) written y.mem
  parse : (decodePendingWords (pathReader W x) jStar frames (y.regs 90)).map (written ++ ·) =
    (decodePath (pathReader W x) jStar depth (x.regs 90) none).map DecodedPath.workspaceWords

private structure PathInvariant (W jStar depth : ℕ) (x : Data 95)
    (s : PathWork) (y : Data 95) : Prop where
  stack_base : y.regs 86 = x.regs 86
  stage : y.regs 87 = jStar
  packed : y.regs 89 = x.regs 89
  one : y.regs 84 = 1
  zero : y.regs 85 = 0
  memory : pathMemoryFrame jStar depth x y
  state : match s with
    | some (frames, written) => PathProgress W jStar depth x frames written y
    | none => y.regs 80 = x.regs 86 ∧ y.regs 94 = 0 ∧
        decodePath (pathReader W x) jStar depth (x.regs 90) none = none

private theorem pathInvariant_step {W jStar depth L T : ℕ} {x y z : Data 95} {s s' : PathWork}
    (p : PathInvariant W jStar depth x s y) (hz : ExecBounded W L pathBody y z T)
    (hone : z.regs 84 = 1) (hmem : ∀ a, (a < x.regs 91 ∨ readPathWorkspaceEnd jStar depth x ≤ a) →
      (a < x.regs 86 ∨ readPathStackEnd depth x ≤ a) → z.mem a = y.mem a)
    (hs : match s' with
      | some (frames, written) => PathProgress W jStar depth x frames written z
      | none => z.regs 80 = x.regs 86 ∧ z.regs 94 = 0 ∧
          decodePath (pathReader W x) jStar depth (x.regs 90) none = none) :
    PathInvariant W jStar depth x s' z :=
  ⟨(hz.regs_eq (by decide)).trans p.stack_base, (hz.regs_eq (by decide)).trans p.stage,
    (hz.regs_eq (by decide)).trans p.packed, hone, (hz.regs_eq (by decide)).trans p.zero,
    fun a hw hs => (hmem a hw hs).trans (p.memory a hw hs), hs⟩

private theorem path_width_le {a b : ℕ} (h : a ≤ b) : lagrangeWidth a ≤ lagrangeWidth b := by
  unfold lagrangeWidth
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) 1

private theorem pathBody_exec {W L jStar depth : ℕ} {x : Data 95}
    (call : ReadPathInput W L jStar depth x) (node : ReadPathNodeReady W L)
    (s : PathWork) (z : Data 95) (inv : PathInvariant W jStar depth x s z)
    (hloop : (Cond.lt (86 : Fin 95) 80).Holds z) :
    ∃ s' y T, ExecBounded W L pathBody z y T ∧ PathInvariant W jStar depth x s' y ∧
      T + 2 + pathWorkBudget jStar s' ≤ pathWorkBudget jStar s := by
  cases s with
  | none =>
    change z.regs 86 < z.regs 80 at hloop
    exact False.elim (by rw [inv.stack_base, inv.state.1] at hloop; omega)
  | some s =>
    obtain ⟨frames, written⟩ := s
    have prog : PathProgress W jStar depth x frames written z := inv.state
    cases frames with
    | nil =>
      have hcur : z.regs 80 = x.regs 86 := prog.stack.cursor_eq.trans (Nat.add_zero _)
      change z.regs 86 < z.regs 80 at hloop
      exact False.elim (by rw [inv.stack_base, hcur] at hloop; omega)
    | cons frame later =>
      obtain ⟨d, mask, required⟩ := frame
      have hCur : z.regs 80 ≤ readPathStackEnd depth x := by
        have hcur := prog.stack.cursor_eq
        change z.regs 80 = _ at hcur
        rw [hcur, pathDecodeStackWords_length, List.length_reverse, readPathStackEnd]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((length_le_pendingTaskCount _).trans prog.tasks)) _
      have hs : PathDecodeStackAt (x.regs 86) (later.reverse ++ [⟨d, mask, required⟩]) (z.comap pathStackBank) := by
        simpa only [List.reverse_cons] using prog.stack
      obtain ⟨a, ha, has, haf, ha84, ha85, ham⟩ := pathPop_exec (L := L) inv.one hs
        (call.stack_end_fit.of_le hCur) (hCur.trans call.stack_end_bound)
      have ha81 : a.regs 81 = d := haf.depth_eq
      have ha90 : a.regs 90 = z.regs 90 := ha.regs_eq (by decide)
      have ha91 : a.regs 91 = z.regs 91 := ha.regs_eq (by decide)
      cases d with
      | zero =>
        have ht : (Cond.eq (81 : Fin 95) 85).Holds a := by simp [ha81, ha85, inv.zero]
        let y := a.set 94 (a.regs 94)
        have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 94 94)) a y 1 := ExecBounded.copy
        have hy' : ExecBounded W L pathBody z y 8 := ha.seq (hy.branch_pos ht)
        have hparse := prog.parse
        rw [decodePendingWords_terminal] at hparse
        have hp : PathProgress W jStar depth x later written y := by
          refine ⟨⟨has.cursor_eq, has.holds⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact (show a.regs 94 = z.regs 94 from ha.regs_eq (by decide)).trans prog.flag
          · exact fun f hf => prog.depths f (List.mem_cons_of_mem _ hf)
          · have h := prog.tasks
            simp only [pendingTotal_cons, pathDecodeTaskCount] at h
            omega
          · exact ha90.symm ▸ prog.bit_start
          · simpa only [y, Data.set_regs, Function.update_of_ne (by decide : (90 : Fin 95) ≠ 94),
              ha90, pendingTotal_cons, traceCodeLength, zero_add] using prog.bit_remaining
          · exact ha91.trans prog.word_cursor
          · simpa only [y, Data.set_regs, Function.update_of_ne (by decide : (91 : Fin 95) ≠ 94),
              ha91, pendingTotal_cons, nodeWorkspaceWords, zero_add] using prog.word_remaining
          · simpa only [y, Data.set_mem, ham] using prog.holds
          · simpa only [y, Data.set_regs, Function.update_of_ne (by decide : (90 : Fin 95) ≠ 94),
              ha90] using hparse
        refine ⟨some (later, written), y, 8, hy',
          pathInvariant_step inv hy' (ha84.trans inv.one) (fun p _ _ => congrFun ham p) hp, ?_⟩
        simp [pathWorkBudget, readPathSubtreeBudget]
      | succ d =>
        let j := jStar + d
        let nodeBits := stageCodeLength (j + 1)
        let nodeWords := 9 + 5 * j
        have hd : d + 1 ≤ depth := prog.depths ⟨d + 1, mask, required⟩ (by simp)
        have hfield : 2 * j + 4 < W := by have := call.field_width; dsimp [j]; omega
        have hpos : lagrangeWidth (j + 1) < W :=
          (path_width_le (show j + 1 ≤ jStar + depth by dsimp [j]; omega)).trans_lt call.position_width
        have hnf : Fits W j :=
          Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
        have hnn : ¬(Cond.eq (81 : Fin 95) 85).Holds a := by simp [ha81, ha85, inv.zero]
        have hal : a.regs 87 = jStar := (ha.regs_eq (by decide)).trans inv.stage
        obtain ⟨b, hb, hb81, hb64, hb65, hb66, hb67, hbm⟩ :=
          pathPrepareNode_exec (L := L) a hal ha81 (ha84.trans inv.one) hnf
        have hb65' : b.regs 65 = x.regs 89 := hb65.trans ((ha.regs_eq (by decide)).trans inv.packed)
        have hb66' := hb66.trans ha90
        have hb67' := hb67.trans ha91
        have hbmem : b.mem = z.mem := hbm.trans ham
        have hbit := prog.bit_remaining
        have hwrd := prog.word_remaining
        simp only [pendingTotal_cons, traceCodeLength, nodeWorkspaceWords] at hbit hwrd
        change z.regs 90 + (nodeBits + 2 * traceCodeLength jStar d +
          pendingTotal (traceCodeLength jStar) later) = _ at hbit
        change z.regs 91 + (nodeWords + 2 * nodeWorkspaceWords jStar d +
          pendingTotal (nodeWorkspaceWords jStar) later) = _ at hwrd
        have hwordStart : x.regs 91 ≤ z.regs 91 := by rw [prog.word_cursor]; omega
        have hwordEnd : z.regs 91 + nodeWords ≤ readPathWorkspaceEnd jStar depth x := by omega
        have hoffset (q : ℕ) (hq : q < nodeBits) :
            ∃ i < traceCodeLength jStar depth, z.regs 90 + q = x.regs 90 + i := by
          refine ⟨z.regs 90 + q - x.regs 90, ?_, ?_⟩ <;>
            have := prog.bit_start <;> omega
        have hread (q : ℕ) (hq : q < nodeBits) :
            ∃ i < traceCodeLength jStar depth,
              b.regs 65 + (b.regs 66 + q) / W = x.regs 89 + (x.regs 90 + i) / W := by
          obtain ⟨i, hi, h⟩ := hoffset q hq
          exact ⟨i, hi, by rw [hb65', hb66', h]⟩
        have hpacked (i : ℕ) (hi : i < traceCodeLength jStar depth) :
            b.mem (x.regs 89 + (x.regs 90 + i) / W) = x.mem (x.regs 89 + (x.regs 90 + i) / W) := by
          rw [hbmem]
          exact inv.memory _ (call.packed_workspace_disjoint i hi) (call.packed_stack_disjoint i hi)
        have hInput : ReadNodeInput W j (b.comap pathNodeBank) := by
          refine ⟨hb64, hfield, hpos, ?_, ?_, ?_, ?_⟩
          · change Fits W (b.regs 66 + nodeBits)
            rw [hb66']
            exact call.bit_end_fit.of_le (by omega)
          · change Fits W (b.regs 67 + nodeWords)
            rw [hb67']
            exact call.workspace_end_fit.of_le hwordEnd
          · intro q hq
            change Fits W (b.regs 65 + (b.regs 66 + q) / W) ∧
              Fits W (b.mem (b.regs 65 + (b.regs 66 + q) / W))
            obtain ⟨i, hi, h⟩ := hread q hq
            rw [h, hpacked i hi]
            exact ⟨(call.packed_fits i hi).1, (call.packed_fits i hi).2.1⟩
          · intro q hq
            change b.regs 65 + (b.regs 66 + q) / W < b.regs 67 ∨
              b.regs 67 + nodeWords ≤ b.regs 65 + (b.regs 66 + q) / W
            obtain ⟨i, hi, h⟩ := hread q hq
            rw [h, hb67']
            have := call.packed_workspace_disjoint i hi
            omega
        have hDomain (q : ℕ) (hq : q < nodeBits) :
            (b.comap pathNodeBank).regs 65 + ((b.comap pathNodeBank).regs 66 + q) / W < L := by
          change b.regs 65 + (b.regs 66 + q) / W < L
          obtain ⟨i, hi, h⟩ := hread q hq
          rw [h]
          exact (call.packed_fits i hi).2.2
        have hBound : (b.comap pathNodeBank).regs 67 + (9 + 5 * j) ≤ L := by
          change b.regs 67 + nodeWords ≤ L
          rw [hb67']
          exact hwordEnd.trans call.workspace_end_bound
        obtain ⟨c, hc, hr, hcr⟩ := TreeMain.execBounded_rename_post pathNodeBank_inj
          (node j (b.comap pathNodeBank) hInput hDomain hBound)
        have hmodel : decodeNode (nodeReader W (b.comap pathNodeBank)) j ((b.comap pathNodeBank).regs 66) =
            decodeNode (pathReader W x) j (z.regs 90) := by
          change decodeNode (fun p w => readField W (b.regs 65) p w b.mem) j (b.regs 66) = _
          rw [hb65', hb66']
          apply decodeNode_congr_mem
          intro q hq
          obtain ⟨i, hi, he⟩ := hoffset q hq
          rw [he]
          exact hpacked i hi
        have hc84 : c.regs 84 = 1 := by
          rw [hcr 84 (by decide), hb.regs_eq (by decide), ha84, inv.one]
        have hc85 : c.regs 85 = 0 := by
          rw [hcr 85 (by decide), hb.regs_eq (by decide), ha85, inv.zero]
        have hc86 : c.regs 86 = x.regs 86 := by
          rw [hcr 86 (by decide), hb.regs_eq (by decide), ha.regs_eq (by decide), inv.stack_base]
        have hc94 : c.regs 94 = 1 := by
          rw [hcr 94 (by decide), hb.regs_eq (by decide), ha.regs_eq (by decide), prog.flag]
        have hcMem (p : ℕ) (hp : p < z.regs 91 ∨ z.regs 91 + nodeWords ≤ p) : c.mem p = z.mem p := by
          rw [← hb67'] at hp
          exact (hr.outside p hp).trans (congrFun hbmem p)
        have hreject (hparse : decodePendingWords (pathReader W x) jStar
            (⟨d + 1, mask, required⟩ :: later) (z.regs 90) = none)
            (hcheck : ∀ y, ExecBounded W L pathReject c y 2 → ExecBounded W L pathCheck c y 8) :
            ∃ s' y T, ExecBounded W L pathBody z y T ∧ PathInvariant W jStar depth x s' y ∧
              T + 2 + pathWorkBudget jStar s' ≤ pathWorkBudget jStar
                (some (⟨d + 1, mask, required⟩ :: later, written)) := by
          obtain ⟨y, hy, hy80, hy94, hym⟩ := pathReject_exec (W := W) (L := L) c hc85
          have hbody : ExecBounded W L pathBody z y (readNodeBudget j + 21) :=
            (ha.seq ((hb.seq (hc.seq (hcheck y hy))).branch_neg hnn)).mono (by omega)
          have hnone : decodePath (pathReader W x) jStar depth (x.regs 90) none = none := by
            have hp := prog.parse
            rw [hparse] at hp
            cases h : decodePath (pathReader W x) jStar depth (x.regs 90) none <;> simp_all
          refine ⟨none, y, _, hbody,
            pathInvariant_step inv hbody ((hy.regs_eq (by decide)).trans hc84) ?_
              ⟨hy80.trans hc86, hy94, hnone⟩, ?_⟩
          · intro p hp _
            rw [hym, hcMem p (by omega)]
          · simp only [pathWorkBudget, pendingTotal_cons, readPathSubtreeBudget, add_zero]
            dsimp only [j]
            omega
        cases hrow : decodeNode (pathReader W x) j (z.regs 90) with
        | none =>
          have hflag : c.regs 53 = 0 := by
            have h := hr.valid
            rw [hmodel, hrow] at h
            exact h
          have hf : ¬(Cond.eq (53 : Fin 95) 84).Holds c := by simp [hflag, hc84]
          exact hreject (decodePendingWords_reject hrow) (fun _ hy => (hy.branch_neg hf).mono (by omega))
        | some row =>
          have haccept : (Cond.eq (53 : Fin 95) 84).Holds c := by
            have h := hr.valid
            rw [hmodel, hrow] at h
            change c.regs 53 = 1 at h
            simp [h, hc84]
          obtain ⟨_, hc55, hc56, _, hc58, hc59, hc60, hcWords⟩ := hr.decoded row (hmodel.trans hrow)
          change c.regs 55 = row.leftAnswer at hc55
          change c.regs 56 = row.rightAnswer at hc56
          change c.regs 58 = row.finalAnswer at hc58
          change c.regs 59 = b.regs 66 + nodeBits at hc59
          change c.regs 60 = b.regs 67 + nodeWords at hc60
          change Block.HoldsList (b.regs 67) row.words c.mem at hcWords
          rw [hb66'] at hc59
          rw [hb67'] at hc60 hcWords
          have hc82 : c.regs 82 = mask :=
            (hcr 82 (by decide)).trans ((hb.regs_eq (by decide)).trans haf.expected_eq)
          have hc83 : c.regs 83 = required.toNat :=
            (hcr 83 (by decide)).trans ((hb.regs_eq (by decide)).trans haf.required_eq)
          by_cases hm : required = true → mask = row.finalAnswer
          · let next : List PathDecodeFrame := ⟨d, row.leftAnswer, true⟩ :: ⟨d, row.rightAnswer, true⟩ :: later
            have hcnt : pendingTotal pathDecodeTaskCount next ≤ pathDecodeTaskCount depth := by
              have h := prog.tasks
              simp only [next, pendingTotal_cons, pathDecodeTaskCount] at h ⊢
              omega
            have hc80 : c.regs 80 = x.regs 86 + 3 * later.length := by
              have h := has.cursor_eq
              change a.regs 80 = _ at h
              rw [hcr 80 (by decide), hb.regs_eq (by decide), h, pathDecodeStackWords_length, List.length_reverse]
            have hcStack : PathDecodeStackAt (x.regs 86) later.reverse (c.comap pathStackBank) := by
              refine ⟨?_, has.holds.frame fun p hp hq => ?_⟩
              · change c.regs 80 = _
                rw [hc80, pathDecodeStackWords_length, List.length_reverse]
              · rw [pathDecodeStackWords_length, List.length_reverse] at hq
                have hbnd : p < readPathStackEnd depth x := by
                  have hl := (length_le_pendingTaskCount next).trans hcnt
                  simp only [next, List.length_cons] at hl
                  unfold readPathStackEnd
                  omega
                exact (hcMem p (by have := call.workspace_stack_disjoint; omega)).trans (congrFun ham p).symm
            have hpushEnd : c.regs 80 + 6 ≤ readPathStackEnd depth x := by
              have hl := (length_le_pendingTaskCount next).trans hcnt
              simp only [next, List.length_cons] at hl
              rw [hc80, readPathStackEnd]
              omega
            have hc81 : c.regs 81 = d := (hcr 81 (by decide)).trans hb81
            obtain ⟨y, hy, hyStack, hy90, hy91, hy84, hyMem⟩ :=
              pathAccept_exec (L := L) hc84 hc81 hcStack (call.stack_end_fit.of_le hpushEnd)
                (hpushEnd.trans call.stack_end_bound)
            have hyes : ExecBounded W L pathCheck c y 23 := by
              cases required with
              | false =>
                have htest : (Cond.eq (83 : Fin 95) 85).Holds c := by simp [hc83, hc85]
                exact ((hy.branch_pos htest).branch_pos haccept).mono (by omega)
              | true =>
                have htest : ¬(Cond.eq (83 : Fin 95) 85).Holds c := by simp [hc83, hc85]
                have hmask : (Cond.eq (82 : Fin 95) 58).Holds c := by simp [hc82, hc58, hm rfl]
                exact (((hy.branch_pos hmask).branch_neg htest).branch_pos haccept).mono (by omega)
            have hbody : ExecBounded W L pathBody z y (readNodeBudget j + 36) :=
              (ha.seq ((hb.seq (hc.seq hyes)).branch_neg hnn)).mono (by omega)
            rw [hc59] at hy90
            rw [hc60] at hy91
            have hyNode (p : ℕ) (hp : x.regs 91 ≤ p) (hq : p < readPathWorkspaceEnd jStar depth x) :
                y.mem p = c.mem p := by
              apply hyMem
              rw [hc80]
              have hdj := call.workspace_stack_disjoint
              have hend := hpushEnd
              rw [hc80] at hend
              omega
            have hrowLen : row.words.length = nodeWords := decodeNode_length_words hrow
            have hprev : Block.HoldsList (x.regs 91) written y.mem :=
              prog.holds.frame fun p hp hq => by
                rw [← prog.word_cursor] at hq
                rw [hyNode p hp (by omega), hcMem p (Or.inl hq)]
            have hnext : Block.HoldsList (z.regs 91) row.words y.mem :=
              hcWords.frame fun p hp hq => hyNode p (by omega) (by rw [hrowLen] at hq; omega)
            have hyProgress : PathProgress W jStar depth x next (written ++ row.words) y := by
              refine ⟨?_, (hy.regs_eq (by decide)).trans hc94, ?_, hcnt, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simpa only [next, List.reverse_cons, List.append_assoc, List.singleton_append, hc55, hc56] using hyStack
              · intro f hf
                simp only [next, List.mem_cons] at hf
                rcases hf with rfl | rfl | hf
                · exact Nat.le_of_succ_le hd
                · exact Nat.le_of_succ_le hd
                · exact prog.depths _ (List.mem_cons_of_mem _ hf)
              · rw [hy90]
                exact prog.bit_start.trans (Nat.le_add_right _ _)
              · rw [hy90]
                simp only [next, pendingTotal_cons]
                omega
              · rw [hy91, List.length_append, hrowLen, prog.word_cursor]
                omega
              · rw [hy91]
                simp only [next, pendingTotal_cons]
                omega
              · rw [prog.word_cursor] at hnext
                exact hprev.append hnext
              · have h := prog.parse
                rw [decodePendingWords_node hrow hm] at h
                simpa only [hy90, next, Option.map_map, Function.comp_def, List.append_assoc] using h
            refine ⟨some (next, written ++ row.words), y, _, hbody,
              pathInvariant_step inv hbody hy84 ?_ hyProgress, ?_⟩
            · intro p hw hs
              rw [hyMem p (by rw [hc80]; omega), hcMem p (by omega)]
            · simp only [pathWorkBudget, next, pendingTotal_cons, readPathSubtreeBudget]
              dsimp only [j]
              omega
          · have hrequired : required = true := by
              cases required <;> simp_all
            have hneq : mask ≠ row.finalAnswer := fun e => hm (fun _ => e)
            have hreq : ¬(Cond.eq (83 : Fin 95) 85).Holds c := by simp [hc83, hc85, hrequired]
            have hmask : ¬(Cond.eq (82 : Fin 95) 58).Holds c := by simpa [hc82, hc58] using hneq
            have hparse : decodePendingWords (pathReader W x) jStar
                (⟨d + 1, mask, required⟩ :: later) (z.regs 90) = none := by
              rw [hrequired]
              exact decodePendingWords_mismatch hrow hneq
            exact hreject hparse (fun _ hy => (((hy.branch_neg hmask).branch_neg hreq).branch_pos haccept).mono (by omega))

private theorem pathLoop_exec {W L jStar depth : ℕ} {x z : Data 95} (call : ReadPathInput W L jStar depth x)
    (node : ReadPathNodeReady W L) {s : PathWork} (hs : PathInvariant W jStar depth x s z) :
    ∃ s' y, ExecBounded W L (.loop (.lt 86 80) pathBody) z y (pathWorkBudget jStar s + 2) ∧
      PathInvariant W jStar depth x s' y ∧ ¬(Cond.lt (86 : Fin 95) 80).Holds y := by
  induction heq : pathWorkBudget jStar s using Nat.strong_induction_on generalizing s z with
  | ind n ih =>
    by_cases hc : (Cond.lt (86 : Fin 95) 80).Holds z
    · obtain ⟨next, a, T, ha, hp, hpay⟩ := pathBody_exec call node s z hs hc
      obtain ⟨s', y, hy, hi, hstop⟩ := ih (pathWorkBudget jStar next) (by omega) hp rfl
      exact ⟨s', y, (ExecBounded.loop_iter hc ha hy).mono (by omega), hi, hstop⟩
    · exact ⟨s, z, (ExecBounded.loop_exit hc).mono (by omega), hs, hc⟩

/-- The uniform writer fills the exact preorder workspace on every accepted input
and preserves memory outside the workspace and worklist. -/
theorem readPathCode_execBounded_of_node {W L jStar depth : ℕ} (x : Data 95)
    (call : ReadPathInput W L jStar depth x) (node : ReadPathNodeReady W L) :
    ∃ y, ExecBounded W L readPathCode x y (readPathBudget jStar depth) ∧
      ReadPathResult W jStar depth x y := by
  have hW : 0 < W := by have := call.field_width; omega
  let root : PathDecodeFrame := ⟨depth, 0, false⟩
  obtain ⟨a, ha, ha80, ha81, ha82, ha83, ha84, ha85, ha94, ham⟩ := pathInitialize_exec (L := L) x hW
  have haStack : PathDecodeStackAt (x.regs 86) [] (a.comap pathStackBank) :=
    pathDecodeStackAt_empty ha80
  have haFrame : PathDecodeFrameRegisters root (a.comap pathStackBank) :=
    ⟨ha81.trans call.depth_eq, ha82, ha83⟩
  have haEnd : a.regs 80 + 3 ≤ readPathStackEnd depth x := by
    rw [ha80, readPathStackEnd]
    have := pathDecodeTaskCount_pos depth
    omega
  obtain ⟨b, hb, hbStack, hbRegs, hbm⟩ := pathPush_exec (L := L) ha84 haStack haFrame
    (call.stack_end_fit.of_le haEnd) (haEnd.trans call.stack_end_bound)
  have hb90 : b.regs 90 = x.regs 90 := (hb.regs_eq (by decide)).trans (ha.regs_eq (by decide))
  have hb91 : b.regs 91 = x.regs 91 := (hb.regs_eq (by decide)).trans (ha.regs_eq (by decide))
  have hstart : PathInvariant W jStar depth x (some ([root], [])) b := by
    refine ⟨(hb.regs_eq (by decide)).trans (ha.regs_eq (by decide)),
      (hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans call.stage),
      (hb.regs_eq (by decide)).trans (ha.regs_eq (by decide)),
      (hbRegs 4 (by decide)).trans ha84, (hbRegs 5 (by decide)).trans ha85, ?_, ?_⟩
    · intro p _ hp
      rw [hbm p (by omega), ham]
    · refine ⟨by simpa only [List.nil_append, List.reverse_singleton] using hbStack,
        (hb.regs_eq (by decide)).trans ha94, ?_, by simp [root], hb90.ge, ?_, by simp [hb91],
        ?_, Block.holdsList_nil _ _, ?_⟩
      · intro f hf
        exact (congrArg PathDecodeFrame.depth (List.mem_singleton.mp hf)).le
      · simp [hb90, root]
      · simp [hb91, root, readPathWorkspaceEnd]
      · cases h : decodePath (pathReader W x) jStar depth (x.regs 90) none <;>
          simp [decodePendingWords, hb90, root, PathDecodeFrame.expected, h]
  obtain ⟨s, y, hy, hfinal, hstop⟩ := pathLoop_exec call node hstart
  have htime : pathWorkBudget jStar (some ([root], [])) = readPathSubtreeBudget jStar depth := by
    simp [pathWorkBudget, root]
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by rw [htime, readPathBudget]; omega), ?_⟩
  cases s with
  | none =>
    obtain ⟨_, hf, hp⟩ := hfinal.state
    exact ⟨by simpa [hp] using hf, fun path h => by rw [hp] at h; contradiction, hfinal.memory⟩
  | some work =>
    obtain ⟨frames, written⟩ := work
    have hs : PathProgress W jStar depth x frames written y := hfinal.state
    have hempty : frames = [] := by
      cases frames with
      | nil => rfl
      | cons first rest =>
        have h := hs.stack.cursor_eq
        change y.regs 80 = _ at h
        rw [pathDecodeStackWords_length, List.length_reverse, List.length_cons] at h
        simp only [Cond.holds_lt, hfinal.stack_base] at hstop
        omega
    subst frames
    have hparse := hs.parse
    simp only [decodePendingWords_nil, Option.map_some, List.append_nil] at hparse
    have h90 : y.regs 90 = x.regs 90 + traceCodeLength jStar depth := by
      simpa only [pendingTotal_nil, Nat.add_zero] using hs.bit_remaining
    have h91 : y.regs 91 = readPathWorkspaceEnd jStar depth x := by
      simpa only [pendingTotal_nil, Nat.add_zero] using hs.word_remaining
    have hvalid : (decodePath (pathReader W x) jStar depth (x.regs 90) none).isSome = true := by
      cases h : decodePath (pathReader W x) jStar depth (x.regs 90) none
      · simp [h] at hparse
      · rfl
    refine ⟨by simpa [hvalid] using hs.flag, ?_, hfinal.memory⟩
    intro path h
    rw [h, Option.map_some, Option.some.injEq] at hparse
    exact ⟨h90, h91, hparse ▸ hs.holds⟩

/-- The checked path writer with the native packed-node decoder. -/
theorem readPathCode_execBounded {W L jStar depth : ℕ} (x : Data 95)
    (call : ReadPathInput W L jStar depth x) :
    ∃ y, ExecBounded W L readPathCode x y (readPathBudget jStar depth) ∧
      ReadPathResult W jStar depth x y :=
  readPathCode_execBounded_of_node x call (fun _ data input reads writes =>
    readNodeCode_execBounded data input reads writes)

end DesignPIR.Lib.Summaries
