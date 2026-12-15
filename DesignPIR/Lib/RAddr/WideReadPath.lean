import DesignPIR.Lib.RAddr.WideReadRoot
import DesignPIR.Lib.Summaries.PathDecodeBounds

/-! A packed preorder decoder with a two-word representation at the root. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries DesignPIR.WordRAM RamKit

/-- Bounded implementation contract of the wide root. -/
def WidePathRootReady (W L : ℕ) (code : Code Basis.standard 80) (budget : ℕ → ℕ) : Prop :=
  ∀ j (x : Data 80), WideReadRootInput W L j x →
    ∃ y, ExecBounded W L code x y (budget j) ∧ WideReadRootResult W j x y

/-- Exclusive end of the low workspace followed by the root's high-word suffix. -/
def wideReadPathWorkspaceEnd (jStar depth : ℕ) (x : Data 95) : ℕ :=
  readPathWorkspaceEnd jStar depth x + rootMaskSuffixSize jStar depth

/-- The decoder keeps the narrow path inputs in registers 86–91 and takes the
high suffix base in register 92. The stack is reused across the two children. -/
structure WideReadPathInput (W L jStar depth : ℕ) (x : Data 95) : Prop where
  stage : x.regs 87 = jStar
  depth_eq : x.regs 88 = depth
  field_width : 2 * (jStar + depth) + 2 < W
  child_width : ∀ d, depth = d + 1 → lagrangeWidth (jStar + d) < W
  suffix_base : x.regs 92 = readPathWorkspaceEnd jStar depth x
  bit_end_fit : Fits W (x.regs 90 + traceCodeLength jStar depth)
  workspace_end_fit : Fits W (wideReadPathWorkspaceEnd jStar depth x)
  stack_end_fit : Fits W (readPathStackEnd depth x)
  workspace_end_bound : wideReadPathWorkspaceEnd jStar depth x ≤ L
  stack_end_bound : readPathStackEnd depth x ≤ L
  workspace_stack_disjoint : wideReadPathWorkspaceEnd jStar depth x ≤ x.regs 86 ∨
    readPathStackEnd depth x ≤ x.regs 91
  packed_fits : ∀ i < traceCodeLength jStar depth,
    Fits W (x.regs 89 + (x.regs 90 + i) / W) ∧
      Fits W (x.mem (x.regs 89 + (x.regs 90 + i) / W)) ∧
      x.regs 89 + (x.regs 90 + i) / W < L
  packed_workspace_disjoint : ∀ i < traceCodeLength jStar depth,
    x.regs 89 + (x.regs 90 + i) / W < x.regs 91 ∨
      wideReadPathWorkspaceEnd jStar depth x ≤ x.regs 89 + (x.regs 90 + i) / W
  packed_stack_disjoint : ∀ i < traceCodeLength jStar depth,
    x.regs 89 + (x.regs 90 + i) / W < x.regs 86 ∨
      readPathStackEnd depth x ≤ x.regs 89 + (x.regs 90 + i) / W

/-- Exact accepted trace and preservation outside arithmetic workspace and stack. -/
structure WideReadPathResult (W jStar depth : ℕ) (x y : Data 95) : Prop where
  valid : y.regs 94 = (decodePath (pathReader W x) jStar depth (x.regs 90) none).isSome.toNat
  decoded : ∀ path, decodePath (pathReader W x) jStar depth (x.regs 90) none = some path →
    y.regs 90 = x.regs 90 + traceCodeLength jStar depth ∧
    y.regs 91 = readPathWorkspaceEnd jStar depth x ∧
    Block.HoldsList (x.regs 91) (wideRootWorkspaceWords W path) y.mem
  outside : ∀ a, (a < x.regs 91 ∨ wideReadPathWorkspaceEnd jStar depth x ≤ a) →
    (a < x.regs 86 ∨ readPathStackEnd depth x ≤ a) → y.mem a = x.mem a

private def widePathRootBank : Fin 80 → Fin 95 := Fin.castLE (by decide)
private theorem widePathRootBank_inj : widePathRootBank.Injective := by decide

private def widePathRootPrepare : Code Basis.standard 95 :=
  .seq (.op (.const 84 1)) <|
  .seq (.op (.bin .sub 88 88 84)) <|
  .seq (.op (.bin .add 64 87 88)) <|
  .seq (.op (.copy 65 89)) <|
  .seq (.op (.copy 66 90)) <|
  .seq (.op (.copy 67 91)) <|
  .seq (.op (.copy 68 92)) <|
  .op (.copy 92 91)

private def widePathRootAdvance : Code Basis.standard 95 :=
  .seq (.op (.copy 90 59)) (.op (.copy 91 60))

private def widePathIdle : Code Basis.standard 95 := .op (.copy 94 94)
private def widePathReject : Code Basis.standard 95 := .op (.const 94 0)

private def widePathLoad (base dest : Fin 95) (offset : ℕ) : Code Basis.standard 95 :=
  .seq (.op (.const 0 offset)) <|
  .seq (.op (.bin .add 1 base 0)) <|
  .op (.load dest 1)

/-- Compare the child's first final-mask word with the parent's child-mask word. -/
private def widePathChildCheck (side : Bool) : Code Basis.standard 95 :=
  .seq (widePathLoad 92 2 (if side then 3 else 2)) <|
  .seq (widePathLoad 93 3 4) <|
  .branch (.eq 2 3) widePathIdle widePathReject

private def widePathChild (side : Bool) : Code Basis.standard 95 :=
  .seq (.op (.copy 93 91)) <|
  .seq readPathCode <|
  .seq (.op (.const 84 1)) <|
  .branch (.eq 94 84) (widePathChildCheck side) widePathIdle

private def widePathChildren : Code Basis.standard 95 :=
  .seq (widePathChild false) <|
  .branch (.eq 94 84) (widePathChild true) widePathIdle

private def widePathAfterRoot : Code Basis.standard 95 :=
  .branch (.eq 53 84)
    (.seq widePathRootAdvance (.branch (.eq 88 85) (.op (.copy 94 84)) widePathChildren))
    widePathReject

/-- Decode the root with wide masks, then use the word-sized path parser on
each nonterminal child. The validity flag and advanced cursors are 94, 90 and 91. -/
def wideReadPathCode (root : Code Basis.standard 80) : Code Basis.standard 95 :=
  .seq (.op (.const 85 0)) <|
  .branch (.eq 88 85) (.op (.const 94 1))
    (.seq widePathRootPrepare (.seq (root.rename widePathRootBank) widePathAfterRoot))

/-- Time for the wide root, two narrow subtrees, and their bounded mask checks. -/
def wideReadPathBudget (rootBudget : ℕ → ℕ) (jStar : ℕ) : ℕ → ℕ
  | 0 => 3
  | d + 1 => rootBudget (jStar + d) + 2 * readPathBudget jStar d + 48

private theorem workspaceWords_node (row : DecodedNode) (left right : DecodedPath) :
    (.node row left right : DecodedPath).workspaceWords =
      row.words ++ (left.workspaceWords ++ right.workspaceWords) := by
  simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append]

private theorem decodePath_congr_mem {W base jStar depth start : ℕ} {a b : ℕ → ℕ}
    {expected : Option ℕ}
    (h : ∀ i < traceCodeLength jStar depth,
      a (base + (start + i) / W) = b (base + (start + i) / W)) :
    decodePath (fun p c => readField W base p c a) jStar depth start expected =
      decodePath (fun p c => readField W base p c b) jStar depth start expected := by
  induction depth generalizing start expected with
  | zero => rfl
  | succ d ih =>
    let left := start + stageCodeLength (jStar + d + 1)
    let right := left + traceCodeLength jStar d
    have hn : decodeNode (fun p c => readField W base p c a) (jStar + d) start =
        decodeNode (fun p c => readField W base p c b) (jStar + d) start :=
      decodeNode_congr_mem fun i hi => h i (by simp only [traceCodeLength]; omega)
    have hl (m : ℕ) : decodePath (fun p c => readField W base p c a) jStar d left (some m) =
        decodePath (fun p c => readField W base p c b) jStar d left (some m) := by
      apply ih
      intro i hi
      simpa only [left, Nat.add_assoc] using h (stageCodeLength (jStar + d + 1) + i)
        (by simp only [traceCodeLength]; omega)
    have hr (m : ℕ) : decodePath (fun p c => readField W base p c a) jStar d right (some m) =
        decodePath (fun p c => readField W base p c b) jStar d right (some m) := by
      apply ih
      intro i hi
      simpa only [right, left, Nat.add_assoc] using
        h (stageCodeLength (jStar + d + 1) + traceCodeLength jStar d + i)
          (by simp only [traceCodeLength]; omega)
    simp only [decodePath, hn, ← show left = start + stageCodeLength (jStar + d + 1) from rfl,
      ← show right = left + traceCodeLength jStar d from rfl, hl, hr]

private theorem decodePath_expected {read : TraceFieldReader} {jStar d start mask : ℕ} :
    decodePath read jStar (d + 1) start (some mask) =
      (decodePath read jStar (d + 1) start none).bind (fun path =>
        if mask = path.answerMask then some path else none) := by
  let left := start + stageCodeLength (jStar + d + 1)
  let right := left + traceCodeLength jStar d
  let children (row : DecodedNode) :=
    (decodePath read jStar d left (some row.leftAnswer)).bind (fun l =>
      (decodePath read jStar d right (some row.rightAnswer)).bind (fun r => some (DecodedPath.node row l r)))
  change (decodeNode read (jStar + d) start).bind (fun row =>
    if (mask == row.finalAnswer) = true then children row else none) =
      ((decodeNode read (jStar + d) start).bind children).bind (fun path =>
        if mask = path.answerMask then some path else none)
  cases hn : decodeNode read (jStar + d) start with
  | none => rfl
  | some row =>
    rw [Option.bind_some, Option.bind_some]
    cases hl : decodePath read jStar d left (some row.leftAnswer) with
    | none => simp [children, hl]
    | some l =>
      cases hr : decodePath read jStar d right (some row.rightAnswer) with
      | none => simp [children, hl, hr]
      | some r => by_cases hm : mask = row.finalAnswer <;> simp [children, hl, hr, DecodedPath.answerMask, hm]

private theorem pathWorkspace_final_at {jStar d base : ℕ} {path : DecodedPath} {mem : ℕ → ℕ}
    (shape : GeometryWorkspace jStar (d + 1) path)
    (h : Block.HoldsList base path.workspaceWords mem) :
    mem (base + 4) = path.answerMask := by
  cases path with
  | terminal _ => exact False.elim shape
  | node row left right =>
    rw [workspaceWords_node] at h
    have hrow := (Block.holdsList_append_iff.mp h).1
    have hi : 4 < row.words.length := by rw [DecodedNode.length_words]; omega
    simpa [DecodedNode.words, DecodedPath.answerMask] using hrow.get 4 hi

private theorem pathCodeLength_pos (jStar d : ℕ) :
    0 < traceCodeLength jStar (d + 1) := by
  rw [traceCodeLength, nodeCodeLength_eq_fields]
  unfold nodePrefixBits
  omega

private theorem decodePath_workspaceWords_mod {W L jStar depth : ℕ} {x : Data 95}
    (call : ReadPathInput W L jStar depth x) {path : DecodedPath}
    (hpath : decodePath (pathReader W x) jStar depth (x.regs 90) none = some path) :
    path.workspaceWords.map (· % 2 ^ W) = path.workspaceWords := by
  cases depth with
  | zero =>
    change some (.terminal 0) = some path at hpath
    cases hpath
    rfl
  | succ d =>
    let z : Data 95 := ⟨fun r => x.regs r % 2 ^ W, fun p => x.mem p % 2 ^ W⟩
    have hzBounded : z.Bounded W := ⟨fun _ => Nat.mod_lt _ (Nat.two_pow_pos W),
      fun _ => Nat.mod_lt _ (Nat.two_pow_pos W)⟩
    have hzReg (r : Fin 95) (h : Fits W (x.regs r)) : z.regs r = x.regs r :=
      Nat.mod_eq_of_lt h
    have hfStage : Fits W (jStar + d + 1) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by have := call.field_width; omega))
    have h86 := hzReg 86 (call.stack_end_fit.of_le (by unfold readPathStackEnd; omega))
    have h87 := hzReg 87 (call.stage ▸ hfStage.of_le (by omega))
    have h88 := hzReg 88 (call.depth_eq ▸ hfStage.of_le (by omega))
    have hinput := (call.packed_fits 0 (pathCodeLength_pos jStar d)).1
    have h89 := hzReg 89 (hinput.of_le (Nat.le_add_right _ _))
    have h90 := hzReg 90 (call.bit_end_fit.of_le (by omega))
    have h91 := hzReg 91 (call.workspace_end_fit.of_le (by unfold readPathWorkspaceEnd; omega))
    have hzMem (i : ℕ) (hi : i < traceCodeLength jStar (d + 1)) :
        z.mem (x.regs 89 + (x.regs 90 + i) / W) = x.mem (x.regs 89 + (x.regs 90 + i) / W) :=
      Nat.mod_eq_of_lt (call.packed_fits i hi).2.1
    have hzCall : ReadPathInput W L jStar (d + 1) z := by
      refine ⟨h87.trans call.stage, h88.trans call.depth_eq, call.field_width, call.position_width,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [h90] using call.bit_end_fit
      · simpa only [readPathWorkspaceEnd, h91] using call.workspace_end_fit
      · simpa only [readPathStackEnd, h86] using call.stack_end_fit
      · simpa only [readPathWorkspaceEnd, h91] using call.workspace_end_bound
      · simpa only [readPathStackEnd, h86] using call.stack_end_bound
      · simpa only [readPathStackEnd, readPathWorkspaceEnd, h86, h91] using call.workspace_stack_disjoint
      · intro i hi
        simpa only [h89, h90, hzMem i hi] using call.packed_fits i hi
      · simpa only [readPathWorkspaceEnd, h89, h90, h91] using call.packed_workspace_disjoint
      · simpa only [readPathStackEnd, h86, h89, h90] using call.packed_stack_disjoint
    have hzPath : decodePath (pathReader W z) jStar (d + 1) (z.regs 90) none = some path := by
      change decodePath (fun p c => readField W (z.regs 89) p c z.mem) jStar (d + 1) (z.regs 90) none = _
      rw [h89, h90, decodePath_congr_mem hzMem]
      exact hpath
    obtain ⟨y, hy, hyResult⟩ := readPathCode_execBounded z hzCall
    have hyWords := (hyResult.decoded path hzPath).2.2
    have hyBounded := (hy.bounded hzBounded).2
    conv_rhs => rw [← List.map_id path.workspaceWords]
    apply List.map_congr_left
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact Nat.mod_eq_of_lt (hyWords.get i hi ▸ hyBounded _)

private theorem widePathIdle_exec {W L : ℕ} (x : Data 95) :
    ExecBounded W L widePathIdle x x 1 := by
  have he : ExecBounded (B := Basis.standard) W L (.op (.copy 94 94)) x (x.set 94 (x.regs 94)) 1 :=
    ExecBounded.copy
  have h : x.set 94 (x.regs 94) = x := by
    cases x
    simp [Data.set, Function.update_eq_self]
  rwa [h] at he

private theorem widePathLoad_exec {W L offset : ℕ} {x : Data 95} {base dest : Fin 95}
    (hbase : base ≠ 0) (hf : Fits W (x.regs base + offset)) (hb : x.regs base + offset < L) :
    ∃ y, ExecBounded W L (widePathLoad base dest offset) x y 3 ∧
      y.regs dest = x.mem (x.regs base + offset) ∧ y.mem = x.mem := by
  let a := x.set 0 offset
  let b := a.set 1 (x.regs base + offset)
  let y := b.set dest (x.mem (x.regs base + offset))
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 0 offset)) x a 1 :=
    ExecBounded.const (hf.of_le (Nat.le_add_left _ _))
  have haddr : a.regs base + a.regs 0 = x.regs base + offset := by
    simp [a, Data.set_regs, hbase]
  have he : ExecBounded (B := Basis.standard) W L (.op (.bin .add 1 base 0)) a b 1 := by
    have h := ExecBounded.bin (L := L) (x := a)
      (d := 1) (i := base) (j := 0) (f := .add) (by simpa only [BinOp.eval, haddr] using hf)
    simpa only [BinOp.eval, haddr, b] using h
  have hl : ExecBounded (B := Basis.standard) W L (.op (.load dest 1)) b y 1 := by
    have h : b.regs 1 = x.regs base + offset := by simp [b]
    simpa only [h, b, a, Data.set_mem, y] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (d := dest) (a := 1) (x := b)
        (h.symm ▸ hb))
  exact ⟨y, ha.seq (he.seq hl), by simp [y], rfl⟩

private theorem widePathChildCheck_exec {W L : ℕ} {x : Data 95} {side : Bool}
    (hflag : x.regs 94 = 1) (hRootFit : Fits W (x.regs 92 + (if side then 3 else 2)))
    (hRootBound : x.regs 92 + (if side then 3 else 2) < L)
    (hChildFit : Fits W (x.regs 93 + 4)) (hChildBound : x.regs 93 + 4 < L) :
    ∃ y, ExecBounded W L (widePathChildCheck side) x y 10 ∧
      y.regs 94 = (if x.mem (x.regs 92 + (if side then 3 else 2)) =
        x.mem (x.regs 93 + 4) then 1 else 0) ∧ y.mem = x.mem := by
  obtain ⟨a, ha, ha2, hMem⟩ := widePathLoad_exec (base := 92) (dest := 2)
    (by decide) hRootFit hRootBound
  have ha93 : a.regs 93 = x.regs 93 := ha.regs_eq (by cases side <;> decide)
  obtain ⟨b, hb, hb3, hbMem⟩ := widePathLoad_exec (base := 93) (dest := 3)
    (by decide) (ha93.symm ▸ hChildFit) (ha93.symm ▸ hChildBound)
  have hb2 : b.regs 2 = x.mem (x.regs 92 + (if side then 3 else 2)) :=
    (hb.regs_eq (by decide)).trans ha2
  rw [ha93, hMem] at hb3
  have hb94 : b.regs 94 = 1 := (hb.regs_eq (by decide)).trans
    ((ha.regs_eq (by cases side <;> decide)).trans hflag)
  by_cases hEq : x.mem (x.regs 92 + (if side then 3 else 2)) = x.mem (x.regs 93 + 4)
  · have htest : (Cond.eq (2 : Fin 95) 3).Holds b := by simpa [Cond.holds_eq, hb2, hb3]
    exact ⟨b, (ha.seq (hb.seq ((widePathIdle_exec b).branch_pos htest))).mono (by decide),
      by simpa only [hEq, ite_true] using hb94, hbMem.trans hMem⟩
  · have htest : ¬(Cond.eq (2 : Fin 95) 3).Holds b := by simpa [Cond.holds_eq, hb2, hb3]
    let y := b.set 94 0
    have hy : ExecBounded W L widePathReject b y 1 := ExecBounded.const (fits_zero W)
    exact ⟨y, (ha.seq (hb.seq (hy.branch_neg htest))).mono (by decide),
      by simp [y, hEq], hbMem.trans hMem⟩

private structure WidePathChildResult (W jStar d mask : ℕ) (x y : Data 95) : Prop where
  valid : y.regs 94 = (decodePath (pathReader W x) jStar d (x.regs 90) (some mask)).isSome.toNat
  decoded : ∀ path, decodePath (pathReader W x) jStar d (x.regs 90) (some mask) = some path →
    y.regs 90 = x.regs 90 + traceCodeLength jStar d ∧
    y.regs 91 = readPathWorkspaceEnd jStar d x ∧
    Block.HoldsList (x.regs 91) (path.workspaceWords.map (· % 2 ^ W)) y.mem
  one : y.regs 84 = 1
  outside : ∀ a, (a < x.regs 91 ∨ readPathWorkspaceEnd jStar d x ≤ a) →
    (a < x.regs 86 ∨ readPathStackEnd d x ≤ a) → y.mem a = x.mem a

private theorem widePathChild_exec {W L jStar d mask : ℕ} {x : Data 95} {side : Bool}
    (call : ReadPathInput W L jStar (d + 1) x)
    (hParentBefore : x.regs 92 + (if side then 3 else 2) < x.regs 91)
    (hParentStack : x.regs 92 + (if side then 3 else 2) < x.regs 86 ∨
      readPathStackEnd (d + 1) x ≤ x.regs 92 + (if side then 3 else 2))
    (hParent : x.mem (x.regs 92 + (if side then 3 else 2)) = mask) :
    ∃ y, ExecBounded W L (widePathChild side) x y (readPathBudget jStar (d + 1) + 14) ∧
      WidePathChildResult W jStar (d + 1) mask x y := by
  let a := x.set 93 (x.regs 91)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy 93 91)) x a 1 := ExecBounded.copy
  have haCall : ReadPathInput W L jStar (d + 1) a := by
    exact ⟨call.stage, call.depth_eq, call.field_width, call.position_width, call.bit_end_fit,
      call.workspace_end_fit, call.stack_end_fit, call.workspace_end_bound, call.stack_end_bound,
      call.workspace_stack_disjoint, call.packed_fits, call.packed_workspace_disjoint,
      call.packed_stack_disjoint⟩
  obtain ⟨b, hb, hResult⟩ := readPathCode_execBounded a haCall
  let c := b.set 84 1
  have hW : 0 < W := by have := call.field_width; omega
  have hc : ExecBounded (B := Basis.standard) W L (.op (.const 84 1)) b c 1 :=
    ExecBounded.const (fits_one hW.ne')
  have h94 : c.regs 94 = (decodePath (pathReader W x) jStar (d + 1) (x.regs 90) none).isSome.toNat := by
    exact hResult.valid
  have hcFrame (p : ℕ) (hw : p < x.regs 91 ∨ readPathWorkspaceEnd jStar (d + 1) x ≤ p)
      (hs : p < x.regs 86 ∨ readPathStackEnd (d + 1) x ≤ p) : c.mem p = x.mem p :=
    hResult.outside p hw hs
  have hc84 : c.regs 84 = 1 := by simp [c]
  have hdecode := @decodePath_expected (pathReader W x) jStar d (x.regs 90) mask
  cases hp : decodePath (pathReader W x) jStar (d + 1) (x.regs 90) none with
  | none =>
    have hn : ¬(Cond.eq (94 : Fin 95) 84).Holds c := by simp [Cond.holds_eq, h94, hc84, hp]
    have hy : ExecBounded W L (.branch (.eq 94 84) (widePathChildCheck side) widePathIdle) c c 3 :=
      (widePathIdle_exec c).branch_neg hn
    refine ⟨c, (ha.seq (hb.seq (hc.seq hy))).mono (by omega), ⟨?_, ?_, hc84, hcFrame⟩⟩
    · simpa only [hdecode, hp, Option.bind_none] using h94
    · simp [hdecode, hp]
  | some path =>
    have hpass : (Cond.eq (94 : Fin 95) 84).Holds c := by simp [Cond.holds_eq, h94, hc84, hp]
    have hpA : decodePath (pathReader W a) jStar (d + 1) (a.regs 90) none = some path := hp
    obtain ⟨hb90, hb91, hbList⟩ := hResult.decoded path hpA
    have hshape : GeometryWorkspace jStar (d + 1) path :=
      (decodePath_geometryWorkspace (by exact Nat.two_pow_pos _) hp).1
    have hFrom : c.regs 93 = x.regs 91 := by
      change b.regs 93 = _
      rw [hb.regs_eq (by decide)]
      simp [a]
    have hRoot : c.regs 92 = x.regs 92 := hb.regs_eq (by decide)
    have hChildAddr : x.regs 91 + 4 < readPathWorkspaceEnd jStar (d + 1) x := by
      simp only [readPathWorkspaceEnd, nodeWorkspaceWords]
      omega
    have hcRoot : c.mem (c.regs 92 + (if side then 3 else 2)) = mask := by
      rw [hRoot, hcFrame _ (Or.inl hParentBefore) hParentStack, hParent]
    have hcFinal : c.mem (c.regs 93 + 4) = path.answerMask := by
      rw [hFrom]
      exact pathWorkspace_final_at hshape hbList
    obtain ⟨y, hy, hvalid, hyMem⟩ := widePathChildCheck_exec (L := L) (side := side) ((Cond.holds_eq.mp hpass).trans hc84)
      (by rw [hRoot]; exact call.workspace_end_fit.of_le (by unfold readPathWorkspaceEnd; omega))
      (by rw [hRoot]; have := call.workspace_end_bound; unfold readPathWorkspaceEnd at this; omega)
      (by rw [hFrom]; exact call.workspace_end_fit.of_le hChildAddr.le)
      (by rw [hFrom]; exact hChildAddr.trans_le call.workspace_end_bound)
    rw [hcRoot, hcFinal] at hvalid
    have h84 := (hy.regs_eq (by cases side <;> decide)).trans hc84
    refine ⟨y, (ha.seq (hb.seq (hc.seq (hy.branch_pos hpass)))).mono (by omega),
      ⟨?_, ?_, h84, fun p hw hs => (congrFun hyMem p).trans (hcFrame p hw hs)⟩⟩
    · rw [hdecode, hp, Option.bind_some, hvalid]
      split <;> rfl
    · intro subtree hs
      rw [hdecode, hp, Option.bind_some] at hs
      by_cases hm : mask = path.answerMask
      · have hsame : subtree = path := by simpa only [hm, ite_true, Option.some.injEq] using hs.symm
        subst subtree
        refine ⟨(hy.regs_eq (by cases side <;> decide)).trans hb90,
          (hy.regs_eq (by cases side <;> decide)).trans hb91, ?_⟩
        rw [decodePath_workspaceWords_mod call hp, hyMem]
        exact hbList
      · simp [hm] at hs

private abbrev WidePathOutside (jStar depth : ℕ) (x y : Data 95) : Prop :=
  ∀ a, (a < x.regs 91 ∨ wideReadPathWorkspaceEnd jStar depth x ≤ a) →
    (a < x.regs 86 ∨ readPathStackEnd depth x ≤ a) → y.mem a = x.mem a

private theorem widePathPacked_eq {W L jStar depth : ℕ} {x y : Data 95}
    (call : WideReadPathInput W L jStar depth x) (frame : WidePathOutside jStar depth x y)
    (i : ℕ) (hi : i < traceCodeLength jStar depth) :
    y.mem (x.regs 89 + (x.regs 90 + i) / W) = x.mem (x.regs 89 + (x.regs 90 + i) / W) :=
  frame _ (call.packed_workspace_disjoint i hi) (call.packed_stack_disjoint i hi)

private theorem widePathChildInput {W L jStar d bitOff wordOff : ℕ} {x y : Data 95}
    (call : WideReadPathInput W L jStar (d + 1) x) (frame : WidePathOutside jStar (d + 1) x y)
    (hy86 : y.regs 86 = x.regs 86) (hy87 : y.regs 87 = jStar) (hy88 : y.regs 88 = d)
    (hy89 : y.regs 89 = x.regs 89) (hy90 : y.regs 90 = x.regs 90 + bitOff)
    (hy91 : y.regs 91 = x.regs 91 + wordOff)
    (hbits : bitOff + traceCodeLength jStar d ≤ traceCodeLength jStar (d + 1))
    (hwords : wordOff + nodeWorkspaceWords jStar d ≤ nodeWorkspaceWords jStar (d + 1)) :
    ReadPathInput W L jStar d y ∧
      ∀ mask, decodePath (pathReader W y) jStar d (y.regs 90) (some mask) =
        decodePath (pathReader W x) jStar d (x.regs 90 + bitOff) (some mask) := by
  have hLowEnd : readPathWorkspaceEnd jStar d y ≤ wideReadPathWorkspaceEnd jStar (d + 1) x := by
    unfold wideReadPathWorkspaceEnd readPathWorkspaceEnd
    omega
  have hStackEnd : readPathStackEnd d y ≤ readPathStackEnd (d + 1) x := by
    simp only [readPathStackEnd, hy86, pathDecodeTaskCount]
    omega
  have hAddr (i : ℕ) : y.regs 89 + (y.regs 90 + i) / W =
      x.regs 89 + (x.regs 90 + (bitOff + i)) / W := by
    rw [hy89, hy90, Nat.add_assoc]
  have hOffset (i : ℕ) (hi : i < traceCodeLength jStar d) :
      bitOff + i < traceCodeLength jStar (d + 1) := by omega
  refine ⟨⟨hy87, hy88, by have := call.field_width; omega, call.child_width d rfl,
    ?_, call.workspace_end_fit.of_le hLowEnd, call.stack_end_fit.of_le hStackEnd,
    hLowEnd.trans call.workspace_end_bound, hStackEnd.trans call.stack_end_bound, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact call.bit_end_fit.of_le (by omega)
  · have := call.workspace_stack_disjoint
    omega
  · intro i hi
    rw [hAddr, widePathPacked_eq call frame _ (hOffset i hi)]
    exact call.packed_fits _ (hOffset i hi)
  · intro i hi
    rw [hAddr]
    have := call.packed_workspace_disjoint _ (hOffset i hi)
    omega
  · intro i hi
    rw [hAddr]
    have := call.packed_stack_disjoint _ (hOffset i hi)
    omega
  · intro mask
    change decodePath (fun p c => readField W (y.regs 89) p c y.mem) jStar d (y.regs 90) _ =
      decodePath (fun p c => readField W (x.regs 89) p c x.mem) jStar d _ _
    rw [hy89, hy90]
    exact decodePath_congr_mem fun i hi => by
      rw [Nat.add_assoc]
      exact widePathPacked_eq call frame _ (hOffset i hi)

private theorem widePathChildFrame {W jStar d mask : ℕ} {x a b : Data 95}
    (prior : WidePathOutside jStar (d + 1) x a)
    (child : WidePathChildResult W jStar d mask a b)
    (ha86 : a.regs 86 = x.regs 86) (ha91 : x.regs 91 ≤ a.regs 91)
    (hEnd : readPathWorkspaceEnd jStar d a ≤ wideReadPathWorkspaceEnd jStar (d + 1) x) :
    WidePathOutside jStar (d + 1) x b := by
  have hStackEnd : readPathStackEnd d a ≤ readPathStackEnd (d + 1) x := by
    simp only [readPathStackEnd, ha86, pathDecodeTaskCount]
    omega
  intro p hw hs
  exact (child.outside p (by omega) (by omega)).trans (prior p hw hs)

private theorem decodeNode_child_lt {W j base start : ℕ} {m : ℕ → ℕ} {row : DecodedNode}
    (h : decodeNode (fun p c => readField W base p c m) j start = some row) :
    row.leftAnswer < 2 ^ lagrangeWidth j ∧ row.rightAnswer < 2 ^ lagrangeWidth j := by
  let read := fun p c => readField W base p c m
  change decodeNode read j start = some row at h
  rw [decodeNode_eq_parts] at h
  cases hf : decodeNodePrefix read j start with
  | none => simp [hf] at h
  | some front =>
    cases hl : decodeLoweringRows read j (start + nodePrefixBits j) 0 j front.liftedAnswer with
    | none => simp [hf, hl] at h
    | some result =>
      obtain ⟨rows, answer⟩ := result
      cases ht : decodeNodeSuffix read j (start + nodePrefixBits j + nodeLoweringBits j) with
      | none => simp [hf, ht] at h
      | some tail =>
        simp [hf, hl, ht] at h
        subst row
        rw [decodeNodePrefix_readChildState] at hf
        split at hf
        · cases hf
          exact ⟨readChildState_mask_lt .., readChildState_mask_lt ..⟩
        · contradiction

private theorem widePathRootPrepare_exec {W L jStar d : ℕ} {x : Data 95}
    (call : WideReadPathInput W L jStar (d + 1) x) :
    ∃ y, ExecBounded W L widePathRootPrepare x y 8 ∧
      y.regs 88 = d ∧ y.regs 84 = 1 ∧ y.regs 92 = x.regs 91 ∧
      y.regs 64 = jStar + d ∧ y.regs 65 = x.regs 89 ∧ y.regs 66 = x.regs 90 ∧
      y.regs 67 = x.regs 91 ∧ y.regs 68 = readPathWorkspaceEnd jStar (d + 1) x ∧ y.mem = x.mem := by
  have hW : 0 < W := by have := call.field_width; omega
  have hf : Fits W (jStar + d) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by have := call.field_width; omega))
  have hd : Fits W d := hf.of_le (Nat.le_add_left _ _)
  have hon := fits_one hW.ne'
  have h88 := call.depth_eq
  have h87 := call.stage
  have h92 := call.suffix_base
  obtain ⟨y, hy, hrest⟩ :
      ∃ y, Exec W widePathRootPrepare x y 8 ∧
        y.regs 88 = d ∧ y.regs 84 = 1 ∧ y.regs 92 = x.regs 91 ∧
        y.regs 64 = jStar + d ∧ y.regs 65 = x.regs 89 ∧ y.regs 66 = x.regs 90 ∧
        y.regs 67 = x.regs 91 ∧ y.regs 68 = readPathWorkspaceEnd jStar (d + 1) x ∧ y.mem = x.mem := by
    unfold widePathRootPrepare
    wram_exec [h88, h87, Nat.add_sub_cancel, hd, hf, hon]
    wram_simp [h88, h87, h92]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hrest⟩

private structure WidePathDescendants (W jStar d bitOff wordOff : ℕ)
    (x y : Data 95) (row : DecodedNode) : Prop where
  stack : y.regs 86 = x.regs 86
  stage : y.regs 87 = jStar
  depth : y.regs 88 = d
  packed : y.regs 89 = x.regs 89
  bit : y.regs 90 = x.regs 90 + bitOff
  word : y.regs 91 = x.regs 91 + wordOff
  root_base : y.regs 92 = x.regs 91
  one : y.regs 84 = 1
  root_words : Block.HoldsList (x.regs 91) (row.words.map (· % 2 ^ W)) y.mem
  root_suffix : Block.HoldsList (readPathWorkspaceEnd jStar (d + 1) x) (rootNodeHighWords W row) y.mem
  frame : WidePathOutside jStar (d + 1) x y

private def widePathChildParse (side : Bool) (W jStar d bitOff : ℕ) (x : Data 95)
    (row : DecodedNode) : Option DecodedPath :=
  decodePath (pathReader W x) jStar d (x.regs 90 + bitOff)
    (some (if side then row.rightAnswer else row.leftAnswer))

private theorem widePathChildStep {W L jStar d bitOff wordOff : ℕ} {x a : Data 95}
    {row : DecodedNode} (side : Bool)
    (call : WideReadPathInput W L jStar ((d + 1) + 1) x)
    (state : WidePathDescendants W jStar (d + 1) bitOff wordOff x a row)
    (hNode : decodeNode (pathReader W x) (jStar + (d + 1)) (x.regs 90) = some row)
    (hbits : bitOff + traceCodeLength jStar (d + 1) ≤ traceCodeLength jStar ((d + 1) + 1))
    (hwords : wordOff + nodeWorkspaceWords jStar (d + 1) ≤ nodeWorkspaceWords jStar ((d + 1) + 1))
    (hfrom : row.words.length ≤ wordOff) :
    ∃ y, ExecBounded W L (widePathChild side) a y (readPathBudget jStar (d + 1) + 14) ∧
      y.regs 94 = (widePathChildParse side W jStar (d + 1) bitOff x row).isSome.toNat ∧
      y.regs 84 = 1 ∧ WidePathOutside jStar ((d + 1) + 1) x y ∧
      (∀ p, (p < a.regs 91 ∨ readPathWorkspaceEnd jStar (d + 1) a ≤ p) →
        (p < x.regs 86 ∨ readPathStackEnd ((d + 1) + 1) x ≤ p) → y.mem p = a.mem p) ∧
      (∀ child, widePathChildParse side W jStar (d + 1) bitOff x row = some child →
        WidePathDescendants W jStar (d + 1) (bitOff + traceCodeLength jStar (d + 1))
          (wordOff + nodeWorkspaceWords jStar (d + 1)) x y row ∧
        Block.HoldsList (x.regs 91 + wordOff) (child.workspaceWords.map (· % 2 ^ W)) y.mem) := by
  let slot := if side then 3 else 2
  let mask := if side then row.rightAnswer else row.leftAnswer
  obtain ⟨hChildCall, hParse⟩ := widePathChildInput call state.frame
    state.stack state.stage state.depth state.packed state.bit state.word hbits hwords
  have hlow : readPathWorkspaceEnd jStar (d + 1) a ≤ readPathWorkspaceEnd jStar ((d + 1) + 1) x := by
    simp only [readPathWorkspaceEnd, state.word]
    omega
  have hhigh : readPathWorkspaceEnd jStar ((d + 1) + 1) x ≤
      wideReadPathWorkspaceEnd jStar ((d + 1) + 1) x := Nat.le_add_right _ _
  have hStack : readPathStackEnd (d + 1) a ≤ readPathStackEnd ((d + 1) + 1) x := by
    simp only [readPathStackEnd, state.stack, pathDecodeTaskCount]
    omega
  have hAvoidStack (p : ℕ) (hp : x.regs 91 ≤ p)
      (hend : p < wideReadPathWorkspaceEnd jStar ((d + 1) + 1) x) :
      p < x.regs 86 ∨ readPathStackEnd ((d + 1) + 1) x ≤ p := by
    have := call.workspace_stack_disjoint
    omega
  have hNodeLen := decodeNode_length_words hNode
  have hSlot : slot < row.words.length := by cases side <;> simp [slot, hNodeLen] <;> omega
  have hSlotBase : a.regs 92 + slot < a.regs 91 := by rw [state.root_base, state.word]; omega
  have hSlotStack : a.regs 92 + slot < a.regs 86 ∨ readPathStackEnd (d + 1) a ≤ a.regs 92 + slot := by
    rw [state.root_base, state.stack]
    have := hAvoidStack (x.regs 91 + slot) (Nat.le_add_right _ _)
      (by unfold wideReadPathWorkspaceEnd readPathWorkspaceEnd nodeWorkspaceWords; omega)
    omega
  have hFit := decodeNode_child_lt hNode
  have hPow := Nat.pow_le_pow_right two_pos (call.child_width (d + 1) rfl).le
  have hLeftFit := hFit.1.trans_le hPow
  have hRightFit := hFit.2.trans_le hPow
  have hSlotValue : a.mem (a.regs 92 + slot) = mask := by
    rw [state.root_base]
    have h := state.root_words.get slot (by simpa using hSlot)
    cases side with
    | false => simpa [slot, mask, DecodedNode.words, Nat.mod_eq_of_lt hLeftFit] using h
    | true => simpa [slot, mask, DecodedNode.words, Nat.mod_eq_of_lt hRightFit] using h
  obtain ⟨y, hy, result⟩ := widePathChild_exec (side := side) hChildCall hSlotBase hSlotStack hSlotValue
  have hyFrame := widePathChildFrame state.frame result state.stack (by rw [state.word]; omega)
    (hlow.trans hhigh)
  have hyLocal (p : ℕ) (hw : p < a.regs 91 ∨ readPathWorkspaceEnd jStar (d + 1) a ≤ p)
      (hs : p < x.regs 86 ∨ readPathStackEnd ((d + 1) + 1) x ≤ p) : y.mem p = a.mem p :=
    result.outside p hw (by rw [state.stack]; omega)
  have hSuffixLen : (rootNodeHighWords W row).length = rootMaskSuffixSize jStar ((d + 1) + 1) := by
    rw [rootNodeHighWords_eq W row (.terminal 0) (.terminal 0), rootMaskSuffixWords_length_node]
    rw [DecodedNode.length_words] at hNodeLen
    simp only [rootMaskSuffixSize]
    omega
  refine ⟨y, hy, ?_, result.one, hyFrame, hyLocal, ?_⟩
  · rw [result.valid, hParse]
    rfl
  · intro child hc
    have hc' : decodePath (pathReader W a) jStar (d + 1) (a.regs 90) (some mask) = some child := by
      rw [hParse]
      exact hc
    obtain ⟨hy90, hy91, hyWords⟩ := result.decoded child hc'
    refine ⟨⟨(hy.regs_eq (by cases side <;> decide)).trans state.stack,
      (hy.regs_eq (by cases side <;> decide)).trans state.stage,
      (hy.regs_eq (by cases side <;> decide)).trans state.depth,
      (hy.regs_eq (by cases side <;> decide)).trans state.packed,
      by rw [hy90, state.bit, Nat.add_assoc],
      by rw [hy91, readPathWorkspaceEnd, state.word, Nat.add_assoc],
      (hy.regs_eq (by cases side <;> decide)).trans state.root_base,
      result.one, ?_, ?_, hyFrame⟩, state.word ▸ hyWords⟩
    · apply state.root_words.frame
      intro p hp he
      rw [List.length_map] at he
      have hWord := state.word
      have hEnd : a.regs 91 ≤ readPathWorkspaceEnd jStar (d + 1) a := Nat.le_add_right _ _
      exact hyLocal p (Or.inl (by omega)) (hAvoidStack p hp (by omega))
    · apply state.root_suffix.frame
      intro p hp he
      exact hyLocal p (Or.inr (hlow.trans hp))
        (hAvoidStack p (by unfold readPathWorkspaceEnd at hp; omega)
          (by rwa [hSuffixLen] at he))

private theorem widePathWorkspace_parts {W jStar d : ℕ} {x y : Data 95}
    {row : DecodedNode} {left right : DecodedPath}
    (hNode : decodeNode (pathReader W x) (jStar + d) (x.regs 90) = some row)
    (hLeft : left.workspaceWords.length = nodeWorkspaceWords jStar d)
    (hRight : right.workspaceWords.length = nodeWorkspaceWords jStar d)
    (hRoot : Block.HoldsList (x.regs 91) (row.words.map (· % 2 ^ W)) y.mem)
    (hLeftWords : Block.HoldsList (x.regs 91 + (9 + 5 * (jStar + d)))
      (left.workspaceWords.map (· % 2 ^ W)) y.mem)
    (hRightWords : Block.HoldsList (x.regs 91 + (9 + 5 * (jStar + d) + nodeWorkspaceWords jStar d))
      (right.workspaceWords.map (· % 2 ^ W)) y.mem)
    (hSuffix : Block.HoldsList (readPathWorkspaceEnd jStar (d + 1) x) (rootNodeHighWords W row) y.mem) :
    Block.HoldsList (x.regs 91) (wideRootWorkspaceWords W (.node row left right)) y.mem := by
  have hLen := decodeNode_length_words hNode
  rw [wideRootWorkspaceWords, workspaceWords_node, List.map_append, List.map_append,
    ← rootNodeHighWords_eq W row left right, Block.holdsList_append_iff]
  constructor
  · rw [Block.holdsList_append_iff, List.length_map, hLen]
    refine ⟨hRoot, hLeftWords.append ?_⟩
    simpa only [List.length_map, hLeft, Nat.add_assoc] using hRightWords
  · simpa only [List.length_append, List.length_map, hLen, hLeft, hRight, readPathWorkspaceEnd,
      nodeWorkspaceWords, two_mul, Nat.add_assoc] using hSuffix

private theorem widePathRootParse_eq {W jStar d : ℕ} {x : Data 95} {row : DecodedNode}
    (hNode : decodeNode (pathReader W x) (jStar + d) (x.regs 90) = some row) :
    decodePath (pathReader W x) jStar (d + 1) (x.regs 90) none =
      (widePathChildParse false W jStar d (stageCodeLength (jStar + d + 1)) x row).bind
        (fun l => (widePathChildParse true W jStar d
          (stageCodeLength (jStar + d + 1) + traceCodeLength jStar d) x row).map (.node row l)) := by
  let left := x.regs 90 + stageCodeLength (jStar + d + 1)
  let right := x.regs 90 + (stageCodeLength (jStar + d + 1) + traceCodeLength jStar d)
  change (decodeNode (pathReader W x) (jStar + d) (x.regs 90)).bind (fun r =>
    (decodePath (pathReader W x) jStar d left (some r.leftAnswer)).bind (fun l =>
      (decodePath (pathReader W x) jStar d (left + traceCodeLength jStar d)
        (some r.rightAnswer)).bind (fun p => some (DecodedPath.node r l p)))) =
    (decodePath (pathReader W x) jStar d left (some row.leftAnswer)).bind (fun l =>
      (decodePath (pathReader W x) jStar d right (some row.rightAnswer)).map (.node row l))
  rw [hNode, Option.bind_some]
  have hstart : left + traceCodeLength jStar d = right := Nat.add_assoc _ _ _
  rw [hstart]
  congr 1
  funext l
  cases decodePath (pathReader W x) jStar d right (some row.rightAnswer) <;> rfl

private theorem widePathChildren_exec {W L jStar d : ℕ} {x a : Data 95} {row : DecodedNode}
    (call : WideReadPathInput W L jStar ((d + 1) + 1) x)
    (hNode : decodeNode (pathReader W x) (jStar + (d + 1)) (x.regs 90) = some row)
    (state : WidePathDescendants W jStar (d + 1) (stageCodeLength (jStar + (d + 1) + 1))
      (9 + 5 * (jStar + (d + 1))) x a row) :
    ∃ y, ExecBounded W L widePathChildren a y (2 * readPathBudget jStar (d + 1) + 30) ∧
      WideReadPathResult W jStar ((d + 1) + 1) x y := by
  let bits := stageCodeLength (jStar + (d + 1) + 1)
  let words := 9 + 5 * (jStar + (d + 1))
  let childBits := traceCodeLength jStar (d + 1)
  let childWords := nodeWorkspaceWords jStar (d + 1)
  have hLen := decodeNode_length_words hNode
  have hTotalBits : traceCodeLength jStar ((d + 1) + 1) = bits + 2 * childBits := rfl
  have hTotalWords : nodeWorkspaceWords jStar ((d + 1) + 1) = words + 2 * childWords := rfl
  obtain ⟨b, hb, hbValid, hbOne, hbFrame, _, hbDecoded⟩ := widePathChildStep false
    call state hNode (by change bits + childBits ≤ _; omega)
    (by change words + childWords ≤ _; omega) hLen.le
  have hParse := widePathRootParse_eq hNode
  cases hl : widePathChildParse false W jStar (d + 1) bits x row with
  | none =>
    have hflag : b.regs 94 = 0 := by rw [hbValid, hl]; rfl
    have htry : ¬(Cond.eq (94 : Fin 95) 84).Holds b := by simp [Cond.holds_eq, hflag, hbOne]
    have he : ExecBounded W L
        (.branch (.eq 94 84) (widePathChild true) widePathIdle) b b 3 :=
      (widePathIdle_exec b).branch_neg htry
    have hp : decodePath (pathReader W x) jStar ((d + 1) + 1) (x.regs 90) none = none := by
      rw [hParse, hl]
      rfl
    refine ⟨b, (hb.seq he).mono (by omega), ⟨by simpa [hp] using hflag, ?_, hbFrame⟩⟩
    intro p h
    rw [hp] at h
    cases h
  | some left =>
    have hflag : b.regs 94 = 1 := by rw [hbValid, hl]; rfl
    have htry : (Cond.eq (94 : Fin 95) 84).Holds b := by simp [Cond.holds_eq, hflag, hbOne]
    obtain ⟨hbState, hbWords⟩ := hbDecoded left hl
    obtain ⟨y, hy, hyValid, _, hyFrame, hyLocal, hyDecoded⟩ := widePathChildStep true
      call hbState hNode (by change bits + childBits + childBits ≤ _; omega)
      (by change words + childWords + childWords ≤ _; omega)
      (by change row.words.length ≤ words + childWords; omega)
    have hp : decodePath (pathReader W x) jStar ((d + 1) + 1) (x.regs 90) none =
        (widePathChildParse true W jStar (d + 1) (bits + childBits) x row).map (.node row left) := by
      rw [hParse, hl]
      rfl
    refine ⟨y, (hb.seq (hy.branch_pos htry)).mono (by omega), ⟨?_, ?_, hyFrame⟩⟩
    · rw [hyValid, hp]
      cases widePathChildParse true W jStar (d + 1) (bits + childBits) x row <;> rfl
    · intro path hd
      rw [hp] at hd
      cases hr : widePathChildParse true W jStar (d + 1) (bits + childBits) x row with
      | none => simp [hr] at hd
      | some right =>
        rw [hr, Option.map_some, Option.some.injEq] at hd
        subst path
        obtain ⟨hyState, hyWords⟩ := hyDecoded right hr
        have hChild := decodeNode_child_lt hNode
        have hlLen : left.workspaceWords.length = childWords :=
          (decodePath_geometryWorkspace (expected := some row.leftAnswer) hChild.1 hl).1.length_words
        have hrLen : right.workspaceWords.length = childWords :=
          (decodePath_geometryWorkspace (expected := some row.rightAnswer) hChild.2 hr).1.length_words
        have hLeftWords : Block.HoldsList (x.regs 91 + words) (left.workspaceWords.map (· % 2 ^ W)) y.mem := by
          apply hbWords.frame
          intro p hp hEnd
          rw [List.length_map, hlLen] at hEnd
          have hBefore : p < b.regs 91 := by
            have he : b.regs 91 = x.regs 91 + (words + childWords) := hbState.word
            omega
          have hBound : p < wideReadPathWorkspaceEnd jStar ((d + 1) + 1) x := by
            unfold wideReadPathWorkspaceEnd readPathWorkspaceEnd
            omega
          have := call.workspace_stack_disjoint
          exact hyLocal p (Or.inl hBefore) (by omega)
        refine ⟨?_, ?_, widePathWorkspace_parts hNode hlLen hrLen hyState.root_words
          hLeftWords hyWords hyState.root_suffix⟩
        · have hy90 : y.regs 90 = x.regs 90 + (bits + childBits + childBits) := hyState.bit
          omega
        · have hy91 : y.regs 91 = x.regs 91 + (words + childWords + childWords) := hyState.word
          unfold readPathWorkspaceEnd
          omega

/-- The wide-root path decoder validates the same packed trace as the narrow
decoder. The result includes both the original preorder region and the appended
high-word suffix, and the execution touches only addresses below `L`. -/
theorem wideReadPathCode_execBounded_of_root {W L jStar depth : ℕ}
    {root : Code Basis.standard 80} {rootBudget : ℕ → ℕ} (x : Data 95)
    (call : WideReadPathInput W L jStar depth x) (ready : WidePathRootReady W L root rootBudget) :
    ∃ y, ExecBounded W L (wideReadPathCode root) x y (wideReadPathBudget rootBudget jStar depth) ∧
      WideReadPathResult W jStar depth x y := by
  have hW : 0 < W := by have := call.field_width; omega
  let a := x.set 85 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 85 0)) x a 1 :=
    ExecBounded.const (fits_zero W)
  cases depth with
  | zero =>
    have htest : (Cond.eq (88 : Fin 95) 85).Holds a := by
      simpa [a, Cond.holds_eq] using call.depth_eq
    let y := a.set 94 1
    have hy : ExecBounded (B := Basis.standard) W L (.op (.const 94 1)) a y 1 :=
      ExecBounded.const (fits_one hW.ne')
    refine ⟨y, ha.seq (hy.branch_pos htest), ⟨rfl, ?_, fun _ _ _ => rfl⟩⟩
    intro p hp
    change some (DecodedPath.terminal 0) = some p at hp
    cases hp
    exact ⟨rfl, rfl, Block.holdsList_nil _ _⟩
  | succ d =>
    let j := jStar + d
    let bits := stageCodeLength (j + 1)
    let words := 9 + 5 * j
    have haCall : WideReadPathInput W L jStar (d + 1) a :=
      ⟨call.stage, call.depth_eq, call.field_width, call.child_width, call.suffix_base,
        call.bit_end_fit, call.workspace_end_fit, call.stack_end_fit, call.workspace_end_bound,
        call.stack_end_bound, call.workspace_stack_disjoint, call.packed_fits,
        call.packed_workspace_disjoint, call.packed_stack_disjoint⟩
    have hnonzero : ¬(Cond.eq (88 : Fin 95) 85).Holds a := by
      simp [a, Cond.holds_eq, call.depth_eq]
    obtain ⟨b, hb, hb88, hb84, hb92, hb64, hb65, hb66, hb67, hb68, hbMem⟩ :=
      widePathRootPrepare_exec haCall
    change b.regs 65 = x.regs 89 at hb65
    change b.regs 66 = x.regs 90 at hb66
    change b.regs 67 = x.regs 91 at hb67
    change b.regs 68 = readPathWorkspaceEnd jStar (d + 1) x at hb68
    change b.mem = x.mem at hbMem
    have hBits : bits ≤ traceCodeLength jStar (d + 1) := by
      change bits ≤ bits + 2 * traceCodeLength jStar d
      omega
    have hLowEnd : x.regs 91 + words ≤ readPathWorkspaceEnd jStar (d + 1) x := by
      change x.regs 91 + words ≤ x.regs 91 + (words + 2 * nodeWorkspaceWords jStar d)
      omega
    have hWideEnd : readPathWorkspaceEnd jStar (d + 1) x + (2 + 3 * j) =
        wideReadPathWorkspaceEnd jStar (d + 1) x := rfl
    have hLowWide : x.regs 91 + words ≤ wideReadPathWorkspaceEnd jStar (d + 1) x := by omega
    have hRootInput : WideReadRootInput W L j (b.comap widePathRootBank) := by
      refine ⟨hb64, by have := call.field_width; dsimp only [j]; omega, call.child_width d rfl,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change Fits W (b.regs 66 + bits)
        rw [hb66]
        exact call.bit_end_fit.of_le (by omega)
      · change Fits W (b.regs 67 + words)
        rw [hb67]
        exact call.workspace_end_fit.of_le hLowWide
      · change Fits W (b.regs 68 + (2 + 3 * j))
        rw [hb68, hWideEnd]
        exact call.workspace_end_fit
      · change b.regs 67 + words ≤ L
        rw [hb67]
        exact hLowWide.trans call.workspace_end_bound
      · change b.regs 68 + (2 + 3 * j) ≤ L
        rw [hb68, hWideEnd]
        exact call.workspace_end_bound
      · change b.regs 67 + words ≤ b.regs 68
        rwa [hb67, hb68]
      · intro i hi
        change Fits W (b.regs 65 + (b.regs 66 + i) / W) ∧
          Fits W (b.mem (b.regs 65 + (b.regs 66 + i) / W))
        rw [hb65, hb66, hbMem]
        have h := call.packed_fits i (hi.trans_le hBits)
        exact ⟨h.1, h.2.1⟩
      · intro i hi
        change b.regs 65 + (b.regs 66 + i) / W < L
        rw [hb65, hb66]
        exact (call.packed_fits i (hi.trans_le hBits)).2.2
      · intro i hi
        change (b.regs 65 + (b.regs 66 + i) / W < b.regs 67 ∨
            b.regs 67 + words ≤ b.regs 65 + (b.regs 66 + i) / W) ∧
          (b.regs 65 + (b.regs 66 + i) / W < b.regs 68 ∨
            b.regs 68 + (2 + 3 * j) ≤ b.regs 65 + (b.regs 66 + i) / W)
        rw [hb65, hb66, hb67, hb68, hWideEnd]
        have := call.packed_workspace_disjoint i (hi.trans_le hBits)
        constructor <;> omega
    obtain ⟨c, hc, result, hcRegs⟩ := TreeMain.execBounded_rename_post widePathRootBank_inj
      (ready j (b.comap widePathRootBank) hRootInput)
    have hcFrame : WidePathOutside jStar (d + 1) x c := by
      intro p hSpace _
      have hBefore : x.regs 91 ≤ readPathWorkspaceEnd jStar (d + 1) x := Nat.le_add_right _ _
      have he : c.mem p = b.mem p := result.outside p
        (by change p < b.regs 67 ∨ b.regs 67 + words ≤ p; rw [hb67]; omega)
        (by change p < b.regs 68 ∨ b.regs 68 + (2 + 3 * j) ≤ p; rw [hb68, hWideEnd]; omega)
      exact he.trans (congrFun hbMem p)
    have hModel : decodeNode (nodeReader W (b.comap widePathRootBank)) j
        ((b.comap widePathRootBank).regs 66) = decodeNode (pathReader W x) j (x.regs 90) := by
      change decodeNode (fun p c => readField W (b.regs 65) p c b.mem) j (b.regs 66) = _
      rw [hb65, hb66, hbMem]
      rfl
    have hc53 : c.regs 53 = (decodeNode (pathReader W x) j (x.regs 90)).isSome.toNat :=
      result.valid.trans (congrArg (fun p => p.isSome.toNat) hModel)
    have hc84 : c.regs 84 = 1 := (hcRegs 84 (by decide)).trans hb84
    have hc85 : c.regs 85 = 0 :=
      (hcRegs 85 (by decide)).trans (hb.regs_eq (by decide))
    have hc88 : c.regs 88 = d := (hcRegs 88 (by decide)).trans hb88
    have hc92 : c.regs 92 = x.regs 91 := (hcRegs 92 (by decide)).trans hb92
    have finish {y : Data 95} {T : ℕ} (h : ExecBounded W L widePathAfterRoot c y T)
        (ht : T ≤ 2 * readPathBudget jStar d + 35) :
        ExecBounded W L (wideReadPathCode root) x y (wideReadPathBudget rootBudget jStar (d + 1)) := by
      have he : ExecBounded W L (wideReadPathCode root) x y (1 + (8 + (rootBudget j + T) + 2)) :=
        ha.seq ((hb.seq (hc.seq h)).branch_neg hnonzero)
      exact he.mono (by change _ ≤ rootBudget j + 2 * readPathBudget jStar d + 48; omega)
    cases hNode : decodeNode (pathReader W x) j (x.regs 90) with
    | none =>
      have hbad : ¬(Cond.eq (53 : Fin 95) 84).Holds c := by simp [Cond.holds_eq, hc53, hc84, hNode]
      let y := c.set 94 0
      have hy : ExecBounded W L widePathReject c y 1 := ExecBounded.const (fits_zero W)
      have hp : decodePath (pathReader W x) jStar (d + 1) (x.regs 90) none = none := by
        have hn : decodeNode (pathReader W x) (jStar + d) (x.regs 90) = none := hNode
        simp [decodePath, hn]
      refine ⟨y, finish (hy.branch_neg hbad) (by omega), ⟨by simp [y, hp], ?_, hcFrame⟩⟩
      intro p h
      rw [hp] at h
      cases h
    | some row =>
      have hgood : (Cond.eq (53 : Fin 95) 84).Holds c := by simp [Cond.holds_eq, hc53, hc84, hNode]
      obtain ⟨_, _, _, _, _, h59, h60, hWords, hSuffix⟩ := result.decoded row (hModel.trans hNode)
      have hc59 : c.regs 59 = x.regs 90 + bits :=
        h59.trans (congrArg (· + bits) hb66)
      have hc60 : c.regs 60 = x.regs 91 + words :=
        h60.trans (congrArg (· + words) hb67)
      change Block.HoldsList (b.regs 67) _ c.mem at hWords
      change Block.HoldsList (b.regs 68) _ c.mem at hSuffix
      rw [hb67] at hWords
      rw [hb68] at hSuffix
      let z := (c.set 90 (c.regs 59)).set 91 (c.regs 60)
      have hz : ExecBounded W L widePathRootAdvance c z 2 := ExecBounded.copy.seq ExecBounded.copy
      have hz88 : z.regs 88 = d := hc88
      have hz84 : z.regs 84 = 1 := hc84
      have hz85 : z.regs 85 = 0 := hc85
      have hz90 : z.regs 90 = x.regs 90 + bits := hc59
      have hz91 : z.regs 91 = x.regs 91 + words := hc60
      have hState : WidePathDescendants W jStar d bits words x z row := by
        refine ⟨?_, ?_, hz88, ?_, hz90, hz91, hc92, hz84, hWords, hSuffix, hcFrame⟩
        · exact (hcRegs 86 (by decide)).trans (hb.regs_eq (by decide))
        · exact (hcRegs 87 (by decide)).trans ((hb.regs_eq (by decide)).trans call.stage)
        · exact (hcRegs 89 (by decide)).trans (hb.regs_eq (by decide))
      cases d with
      | zero =>
        have htest : (Cond.eq (88 : Fin 95) 85).Holds z := by simp [Cond.holds_eq, hz88, hz85]
        let y := z.set 94 (z.regs 84)
        have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 94 84)) z y 1 :=
          ExecBounded.copy
        let l := DecodedPath.terminal row.leftAnswer
        let r := DecodedPath.terminal row.rightAnswer
        have hp : decodePath (pathReader W x) jStar 1 (x.regs 90) none = some (.node row l r) :=
          (widePathRootParse_eq hNode).trans rfl
        have hy94 : y.regs 94 = 1 := hz84
        have hy90 : y.regs 90 = x.regs 90 + stageCodeLength (jStar + 1) := hz90
        have hy91 : y.regs 91 = x.regs 91 + (9 + 5 * jStar) := hz91
        refine ⟨y, finish ((hz.seq (hy.branch_pos htest)).branch_pos hgood) (by omega),
          ⟨by simpa [hp] using hy94, ?_, hcFrame⟩⟩
        intro p h
        rw [hp, Option.some.injEq] at h
        subst p
        exact ⟨by simpa only [traceCodeLength, Nat.mul_zero, Nat.add_zero] using hy90,
          by simpa only [readPathWorkspaceEnd, nodeWorkspaceWords, Nat.mul_zero, Nat.add_zero] using hy91,
          widePathWorkspace_parts hNode (left := l) (right := r) rfl rfl hWords
            (Block.holdsList_nil _ _) (Block.holdsList_nil _ _) hSuffix⟩
      | succ d =>
        have htest : ¬(Cond.eq (88 : Fin 95) 85).Holds z := by simp [Cond.holds_eq, hz88, hz85]
        obtain ⟨y, hy, hyResult⟩ := widePathChildren_exec call hNode hState
        exact ⟨y, finish ((hz.seq (hy.branch_neg htest)).branch_pos hgood) (by omega), hyResult⟩

/-- Decode using the checked two-word root and word-sized descendant parsers. -/
def readWidePathCode : Code Basis.standard 95 :=
  wideReadPathCode readWideRootCode

/-- A word-length-independent execution allowance for the concrete parser. -/
def wideReadPathTime : ℕ → ℕ → ℕ :=
  wideReadPathBudget wideReadRootTime

theorem readWidePathCode_bounded {W L jStar depth : ℕ} (x : Data 95)
    (call : WideReadPathInput W L jStar depth x) :
    ∃ y, ExecBounded W L readWidePathCode x y (wideReadPathTime jStar depth) ∧
      WideReadPathResult W jStar depth x y :=
  wideReadPathCode_execBounded_of_root x call (fun _ data input => readWideRootCode_bounded data input)

private theorem wideReadRootTime_le (j : ℕ) :
    wideReadRootTime j ≤ 450 * (j + 1) ^ 2 * (lagrangeWidth (j + 1) + 1) := by
  let width := lagrangeWidth (j + 1)
  have hFixed : 112 * j ^ 2 + 336 * j + 376 ≤ 450 * (j + 1) ^ 2 := by nlinarith
  have hWidth : 38 * j ≤ 450 * (j + 1) ^ 2 := by nlinarith
  calc
    wideReadRootTime j = (112 * j ^ 2 + 336 * j + 376) + (38 * j) * width := by
      unfold wideReadRootTime wideReadRootBudget wideReadNodePrefixTime wideReadLoweringRowsTime
        wideReadLoweringTime width
      ring
    _ ≤ 450 * (j + 1) ^ 2 + (450 * (j + 1) ^ 2) * width :=
      Nat.add_le_add hFixed (Nat.mul_le_mul_right width hWidth)
    _ = _ := by dsimp [width]; ring

/-- The concrete time allowance is polynomial in the top stage times its design width. -/
theorem wideReadPathTime_le (jStar depth : ℕ) :
    wideReadPathTime jStar depth ≤
      (depth + 2) * (500 * (jStar + depth + 1) ^ 2 * (lagrangeWidth (jStar + depth) + 1)) := by
  cases depth with
  | zero =>
    have hDegree : 1 ≤ (jStar + 0 + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hWidth : 1 ≤ lagrangeWidth (jStar + 0) + 1 := by omega
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 500 hDegree) hWidth
    have hTime : wideReadPathTime jStar 0 = 3 := rfl
    omega
  | succ d =>
    let j := jStar + d
    let rank := (j + 2) ^ 2
    let width := lagrangeWidth (j + 1) + 1
    have hWidth : 2 * (lagrangeWidth j + 1) = width := by
      simp only [width, lagrangeWidth_successor]
      omega
    have hRank : (j + 1) ^ 2 ≤ rank := Nat.pow_le_pow_left (by omega) 2
    have hTerm : 450 * (j + 1) ^ 2 * width ≤ 450 * rank * width :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRank)
    have hRoot := (wideReadRootTime_le j).trans hTerm
    have hDesc : 2 * readPathBudget jStar d ≤ (d + 2) * (450 * rank * width) := by
      calc
        2 * readPathBudget jStar d ≤ 2 * ((d + 2) * (450 * (j + 1) ^ 2 * (lagrangeWidth j + 1))) :=
          Nat.mul_le_mul_left 2 (readPathBudget_le jStar d)
        _ = (d + 2) * (450 * (j + 1) ^ 2 * width) := by rw [← hWidth]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hTerm
    have hExtra : 48 ≤ (d + 3) * (50 * rank * width) := by
      have hRankPos : 1 ≤ rank := Nat.one_le_pow _ _ (by omega)
      have hWidthPos : 1 ≤ width := by dsimp [width]; omega
      have hSmall := Nat.mul_le_mul (Nat.mul_le_mul_left 50 hRankPos) hWidthPos
      exact (show 48 ≤ 1 * (50 * 1 * 1) by decide).trans (Nat.mul_le_mul (by omega) hSmall)
    change wideReadRootTime j + 2 * readPathBudget jStar d + 48 ≤ (d + 3) * (500 * rank * width)
    calc
      _ ≤ 450 * rank * width + (d + 2) * (450 * rank * width) + (d + 3) * (50 * rank * width) :=
        Nat.add_le_add (Nat.add_le_add hRoot hDesc) hExtra
      _ = _ := by ring

/-- On a packed fixed-length slice, the validity flag recognizes canonical
labels and acceptance writes the corresponding frozen trace in the wide workspace. -/
theorem WideReadPathResult.packedCandidate {W j jStar : ℕ} {x y : Data 95}
    {labels : TruncationLabels j jStar} (result : WideReadPathResult W jStar (j - jStar) x y)
    (construction : TruncationConstruction labels) (hvalid : construction.Valid)
    (hnodes : construction.UsesNodes canonicalNodeChoice) (hj : jStar < j)
    (hW : 0 < W) (prev code rest : List Bool) (hstart : x.regs 90 = prev.length)
    (hlen : code.length = pathCodeLength j jStar)
    (hpack : Block.HoldsList (x.regs 89) (pack W (bitsOfList (prev ++ code ++ rest))) x.mem) :
    (y.regs 94 = 1 ↔ ∃ η : Fin labels.count, code = pathCode construction η) ∧
      ∀ η : Fin labels.count, code = pathCode construction η →
        Block.HoldsList (x.regs 91)
          (wideRootWorkspaceWords W (decodedPathOfTrace (j - jStar) (construction.label η).val)) y.mem := by
  have hchar (path : DecodedPath) :
      decodePath (pathReader W x) jStar (j - jStar) (x.regs 90) none = some path ↔
        ∃ η : Fin labels.count, code = pathCode construction η ∧
          path = decodedPathOfTrace (j - jStar) (construction.label η).val := by
    change decodePath (fun p c => readField W (x.regs 89) p c x.mem) jStar
      (j - jStar) (x.regs 90) none = some path ↔ _
    rw [hstart]
    exact decodePath_packed_candidate construction hvalid hnodes hj hW prev code rest hlen hpack path
  have hparse (η : Fin labels.count) (h : code = pathCode construction η) :
      decodePath (pathReader W x) jStar (j - jStar) (x.regs 90) none =
        some (decodedPathOfTrace (j - jStar) (construction.label η).val) :=
    (hchar _).2 ⟨η, h, rfl⟩
  refine ⟨?_, fun η h => (result.decoded _ (hparse η h)).2.2⟩
  constructor
  · intro hflag
    have h := result.valid
    rw [hflag] at h
    cases hp : decodePath (pathReader W x) jStar (j - jStar) (x.regs 90) none with
    | none => simp [hp] at h
    | some path =>
      obtain ⟨η, h, _⟩ := (hchar path).1 hp
      exact ⟨η, h⟩
  · rintro ⟨η, h⟩
    rw [result.valid, hparse η h]
    rfl

end DesignPIR.Lib.RAddr
