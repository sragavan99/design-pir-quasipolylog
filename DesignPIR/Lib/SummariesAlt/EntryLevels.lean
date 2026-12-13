import DesignPIR.Lib.Summaries.TraceWorkspace
import DesignPIR.Lib.Summaries.CyclePosition
import DesignPIR.Lib.RamKit.FieldBasis
import DesignPIR.Lib.Tables.TabulateLoops
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Branch descriptors for the entry stream generator -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM Summaries RamKit

/-- One six-word descriptor used by the entry stream generator. -/
structure EntryLevel where
  tag : ℕ
  argA : ℕ
  argB : ℕ
  degree : ℕ
  modulus : ℕ
  point : ℕ

/-- The fixed descriptor layout. -/
def EntryLevel.words (l : EntryLevel) : List ℕ :=
  [l.tag, l.argA, l.argB, l.degree, l.modulus, l.point]

@[simp] theorem EntryLevel.length_words (l : EntryLevel) : l.words.length = 6 := rfl

/-- A lowering is skipped for a keep row. Otherwise it operates at the source stage. -/
noncomputable def entryLoweringLevel (j : ℕ) (r : DecodedLowering) : EntryLevel :=
  if r.keep then ⟨0, 0, 0, stageFieldDegree (j + 1), stageModulus (j + 1), 0⟩
  else ⟨2, r.current, r.subset, stageFieldDegree (j + 1), stageModulus (j + 1), r.node⟩

/-- A child descriptor carries the parent width, the chosen rotation, and the child field. -/
noncomputable def entryChildLevel (j : ℕ) (r : DecodedNode) (right : Bool) : EntryLevel :=
  ⟨1, lagrangeWidth (j + 1), cyclePosition (lagrangeWidth j) r.pivot right.toNat 0,
    stageFieldDegree j, stageModulus j, if right then r.rightPoint else r.leftPoint⟩

/-- Selected branch descriptors, from the terminal's parent towards the root. -/
noncomputable def entryBranchLevels (bottom : ℕ) :
    (depth : ℕ) → DecodedPath → Fin (2 ^ depth) → List EntryLevel
  | 0, _, _ => []
  | depth + 1, .node r l rr, ν =>
    let branch := splitTerminalIndex depth ν
    entryBranchLevels bottom depth (if branch.1 then rr else l) branch.2 ++
      entryChildLevel (bottom + depth) r branch.1 :: r.lowerings.map (entryLoweringLevel (bottom + depth))
  | _ + 1, .terminal _, _ => []

/-- The stage schedule and pivot widths in a decoded preorder tree. -/
def EntryPathShape (bottom : ℕ) : ℕ → DecodedPath → Prop
  | 0, .terminal _ => True
  | depth + 1, .node r l rr =>
    r.lowerings.length = bottom + depth ∧ r.pivot < lagrangeWidth (bottom + depth + 1) ∧
      EntryPathShape bottom depth l ∧ EntryPathShape bottom depth rr
  | _, _ => False

/-- Number of descriptors along the path to a terminal. -/
def entryLevelCount (bottom : ℕ) : ℕ → ℕ
  | 0 => 0
  | depth + 1 => entryLevelCount bottom depth + (bottom + depth + 1)

theorem entry_level_count_closed (bottom depth : ℕ) :
    entryLevelCount bottom depth = depth * (bottom + depth + bottom + 1) / 2 := by
  have h (d : ℕ) :
      2 * entryLevelCount bottom d = d * (bottom + d + bottom + 1) := by
    induction d with
    | zero => simp [entryLevelCount]
    | succ d ih =>
      rw [entryLevelCount, Nat.mul_add, ih]
      ring
  apply Eq.symm
  apply Nat.div_eq_of_eq_mul_right (by decide : 0 < 2)
  exact (h depth).symm

theorem entry_branch_levels_length {b d : ℕ} {t : DecodedPath} (h : EntryPathShape b d t)
    (ν : Fin (2 ^ d)) : (entryBranchLevels b d t ν).length = entryLevelCount b d := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | terminal _ => exact False.elim h
    | node r l rr =>
      obtain ⟨hrow, _, hl, hr⟩ := h
      rw [entryBranchLevels, List.length_append, List.length_cons, List.length_map, hrow,
        entryLevelCount]
      have hc : EntryPathShape b d (if (splitTerminalIndex d ν).1 then rr else l) := by
        split <;> assumption
      rw [ih hc]

@[simp] theorem entry_levels_words_length (ls : List EntryLevel) :
    (ls.flatMap EntryLevel.words).length = 6 * ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.flatMap_cons, List.length_append, EntryLevel.length_words,
      ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

namespace EntryLevelReg

abbrev bottom : Fin 50 := 0
abbrev top : Fin 50 := 1
abbrev ordinal : Fin 50 := 2
abbrev treeBase : Fin 50 := 4
abbrev modulusBase : Fin 50 := 5
abbrev levelBase : Fin 50 := 6
abbrev levelEnd : Fin 50 := 10
abbrev level : Fin 50 := 12
abbrev tag : Fin 50 := 18
abbrev argA : Fin 50 := 19
abbrev argB : Fin 50 := 20
abbrev degree : Fin 50 := 21
abbrev modulus : Fin 50 := 22
abbrev point : Fin 50 := 23
abbrev addr : Fin 50 := 24
abbrev tmp : Fin 50 := 25
abbrev one : Fin 50 := 27
abbrev zero : Fin 50 := 28
abbrev two : Fin 50 := 29
abbrev four : Fin 50 := 30
abbrev five : Fin 50 := 31
abbrev six : Fin 50 := 32
abbrev seven : Fin 50 := 33
abbrev stage : Fin 50 := 36
abbrev node : Fin 50 := 37
abbrev counter : Fin 50 := 38
abbrev side : Fin 50 := 39
abbrev remainder : Fin 50 := 40
abbrev width : Fin 50 := 41
abbrev aux : Fin 50 := 42

end EntryLevelReg

open EntryLevelReg

private def writeEntryLevel : Code Basis.standard 50 :=
  ram[
    addr ← level; *addr ← tag; addr ← addr + one; *addr ← argA;
    addr ← addr + one; *addr ← argB; addr ← addr + one; *addr ← degree;
    addr ← addr + one; *addr ← modulus; addr ← addr + one; *addr ← point
  ]

private def entryLoweringLocate : Code Basis.standard 50 :=
  ram[
    counter ← counter - one; addr ← five * counter; addr ← node + addr;
    tmp ← #9; addr ← addr + tmp; tag ← *addr
  ]

private def entryLoweringActive : Code Basis.standard 50 :=
  ram[
    tag ← two; addr ← addr + one; argA ← *addr;
    addr ← addr + two; argB ← *addr; addr ← addr + one; point ← *addr
  ]

private def entryLoweringSkip : Code Basis.standard 50 :=
  ram[tag ← zero; argA ← zero; argB ← zero; point ← zero]

private def entryLoweringRead : Code Basis.standard 50 :=
  .seq entryLoweringLocate (.branch (.eq tag zero) entryLoweringActive entryLoweringSkip)

private def entryLevelRetreat : Code Basis.standard 50 :=
  .op (.bin .sub level level six)

private def prepareEntryLowering : Code Basis.standard 50 :=
  .seq entryLoweringRead (.seq entryLevelRetreat writeEntryLevel)

private def entryChildSizeBody : Code Basis.standard 50 :=
  ram[
    aux ← aux * two; tmp ← counter * five; aux ← aux + tmp;
    tmp ← #9; aux ← aux + tmp; counter ← counter + one
  ]

private def entryChildSizeSetup : Code Basis.standard 50 :=
  ram[counter ← bottom; aux ← zero]

private def entryChildWorkspaceSize : Code Basis.standard 50 :=
  .seq entryChildSizeSetup (.loop (.lt counter stage) entryChildSizeBody)

private def entryStageSetup : Code Basis.standard 50 :=
  ram[
    stage ← stage - one;
    tmp ← stage + one; addr ← modulusBase + tmp; modulus ← *addr;
    tmp ← tmp + one; degree ← four * tmp;
    counter ← stage
  ]

private def entryChildSelect : Code Basis.standard 50 :=
  ram[
    tmp ← stage - bottom; width ← one <<< tmp;
    side ← remainder / width; remainder ← remainder % width;
    addr ← node + seven; addr ← addr + side; point ← *addr
  ]

private def entryChildGeometry : Code Basis.standard 50 :=
  ram[
    addr ← node + one; argB ← *addr; argB ← argB + one;
    tmp ← stage + one; width ← one <<< tmp; width ← width - one;
    tmp ← side * width; argB ← argB + tmp;
    argA ← width + width; argA ← argA + one; argB ← argB % argA
  ]

private def entryChildField : Code Basis.standard 50 :=
  ram[
    addr ← modulusBase + stage; modulus ← *addr;
    tmp ← stage + one; degree ← four * tmp; tag ← one
  ]

private def entryAdvanceLeft : Code Basis.standard 50 :=
  ram[tmp ← stage * five; node ← node + tmp; tmp ← #9; node ← node + tmp]

private def entryAdvanceRight : Code Basis.standard 50 :=
  .seq entryChildWorkspaceSize (.op (.bin .add node node aux))

private def entryAdvanceNode : Code Basis.standard 50 :=
  .seq entryAdvanceLeft (.branch (.eq side one) entryAdvanceRight (.op (.copy node node)))

private def prepareEntryStage : Code Basis.standard 50 :=
  .seq entryStageSetup <|
  .seq (.loop (.lt zero counter) prepareEntryLowering) <|
  .seq entryChildSelect <|
  .seq entryChildGeometry <|
  .seq entryChildField <|
  .seq entryLevelRetreat <|
  .seq writeEntryLevel entryAdvanceNode

private def entryLevelsSetup : Code Basis.standard 50 :=
  ram[
    tmp ← top - bottom; aux ← top + bottom; aux ← aux + one;
    tmp ← tmp * aux; tmp ← tmp / two; tmp ← tmp * six;
    levelEnd ← levelBase + tmp; level ← levelEnd;
    stage ← top; node ← treeBase; remainder ← ordinal
  ]

/-- Read the chosen preorder branch and write its six-word descriptors deepest first.
Registers 0, 1 and 2 supply bottom stage, top stage and terminal ordinal. Registers 4, 5
and 6 give the decoded tree, stage modulus and output bases. Registers 27–33 contain
1, 0, 2, 4, 5, 6 and 7. Register 10 returns the end of the descriptor block. -/
def entryLevelsCode : Code Basis.standard 50 :=
  .seq entryLevelsSetup (.loop (.lt bottom stage) prepareEntryStage)

private theorem entry_path_shape_words {b d : ℕ} {t : DecodedPath} (h : EntryPathShape b d t) :
    t.workspaceWords.length = nodeWorkspaceWords b d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | terminal _ => rfl
    | node _ _ _ => exact False.elim h
  | succ d ih =>
    cases t with
    | terminal _ => exact False.elim h
    | node r l rr =>
      obtain ⟨hrow, _, hl, hr⟩ := h
      have he : (DecodedPath.node r l rr).workspaceWords =
          r.words ++ l.workspaceWords ++ rr.workspaceWords := by
        simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append, List.append_assoc]
      rw [he, List.length_append, List.length_append, DecodedNode.length_words, hrow, ih hl,
        ih hr, nodeWorkspaceWords]
      omega

theorem entry_path_shape_of_trace {b : ℕ} (d : ℕ)
    {stages : TruncationStages b d} (trace : TruncationTrace b d stages) :
    EntryPathShape b d (decodedPathOfTrace d trace) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, l, rr⟩ := trace
    refine ⟨decodedNodeOfTrace_lowering_count stage ρ, ?_, ih l, ih rr⟩
    unfold decodedNodeOfTrace
    obtain ⟨β, i, lp, rp⟩ := stage.childTrace.label ρ
    exact Fin.isLt _

private structure EntryLevelRegisters (x : Data 50) (l : EntryLevel) : Prop where
  htag : x.regs tag = l.tag
  hA : x.regs argA = l.argA
  hB : x.regs argB = l.argB
  hdegree : x.regs degree = l.degree
  hmodulus : x.regs modulus = l.modulus
  hpoint : x.regs point = l.point

private theorem entryBinAccess (op : BinOp) (d a b : Fin 50) (L : ℕ) (x : Data 50) :
    (Op.bin op d a b).BoundedAccess L x := trivial

private theorem entryLevelConstAccess (r : Fin 50) (v L : ℕ) (x : Data 50) :
    (Op.const (B := Basis.standard) r v).BoundedAccess L x := trivial

private theorem entryLevelCopyAccess (d r : Fin 50) (L : ℕ) (x : Data 50) :
    (Op.copy (B := Basis.standard) d r).BoundedAccess L x := trivial

private theorem entryLevelLoadAccess (d r : Fin 50) (L : ℕ) (x : Data 50) :
    (Op.load (B := Basis.standard) d r).BoundedAccess L x ↔ x.regs r < L := Iff.rfl

private theorem entryLevelStoreAccess (r v : Fin 50) (L : ℕ) (x : Data 50) :
    (Op.store (B := Basis.standard) r v).BoundedAccess L x ↔ x.regs r < L := Iff.rfl

private theorem entryLevelSomeTail {x : Data 50} {P : Data 50 → Prop} :
    (∀ y, some x = some y → P y) ↔ P x := by
  refine ⟨fun h => h x rfl, ?_⟩
  rintro h y eq
  exact Option.some.inj eq ▸ h

private theorem entryLevelPutTail {W v : ℕ} {x : Data 50} {d : Fin 50} {P : Data 50 → Prop} :
    (∀ y, Data.put W x d v = some y → P y) ↔ (Fits W v → P (x.set d v)) := by
  simp only [Data.put_eq_some]
  refine ⟨fun h hv => h _ ⟨hv, rfl⟩, ?_⟩
  rintro h _ ⟨hv, rfl⟩
  exact h hv

/-- Address checks for a straight-line sequence of descriptor instructions. -/
private def entryLevelAccessOK (W L : ℕ) : Code Basis.standard 50 → Data 50 → Prop
  | .op o, x => o.BoundedAccess L x
  | .seq (.op o) rest, x =>
      o.BoundedAccess L x ∧ ∀ y, o.eval W x = some y → entryLevelAccessOK W L rest y
  | _, _ => False

private theorem entryLevelAccessOK.exact {W L n : ℕ} {c : Code Basis.standard 50} {x y : Data 50}
    (he : Exec W c x y n) (haddr : entryLevelAccessOK W L c x) :
    ExecBoundedExact W L c x y n := by
  induction he with
  | op eq => exact .op haddr eq
  | seq hpre hpost _ ih =>
    cases hpre with
    | op eq => exact .seq (.op haddr.1 eq) (ih (haddr.2 _ eq))
    | seq => exact False.elim haddr
    | branch_pos => exact False.elim haddr
    | branch_neg => exact False.elim haddr
    | loop_exit => exact False.elim haddr
    | loop_iter => exact False.elim haddr
  | branch_pos => exact False.elim haddr
  | branch_neg => exact False.elim haddr
  | loop_exit => exact False.elim haddr
  | loop_iter => exact False.elim haddr

private theorem entryLevelAccessOK.within {W L n : ℕ} {c : Code Basis.standard 50} {x y : Data 50}
    (he : ExecWithin W c x y n) (haddr : entryLevelAccessOK W L c x) : ExecBounded W L c x y n := by
  obtain ⟨m, hm, he⟩ := he
  exact ⟨m, hm, entryLevelAccessOK.exact he haddr⟩

private theorem write_entry_level_exec {W L base : ℕ} (x : Data 50) (l : EntryLevel)
    (hs : EntryLevelRegisters x l) (hbase : x.regs level = base) (hone : x.regs one = 1)
    (hf : Fits W (base + 6)) (hbelow : base + 6 ≤ L) (hword : ∀ v ∈ l.words, Fits W v) :
    ∃ y, ExecBounded W L writeEntryLevel x y 12 ∧
      Block.HoldsList base l.words y.mem ∧ Tables.FrameWords x y base 6 := by
  have hfit (i : ℕ) (hi : i ≤ 6) : Fits W (base + i) :=
    hf.of_le (Nat.add_le_add_left hi _)
  let p := (((((x.write base l.tag).write (base + 1) l.argA).write (base + 2) l.argB).write
    (base + 3) l.degree).write (base + 4) l.modulus).write (base + 5) l.point
  let y := p.set addr (base + 5)
  have he : ExecBounded W L writeEntryLevel x y 12 := by
    have h0 := hfit 0 (by decide)
    have h1 := hfit 1 (by decide)
    have h2 := hfit 2 (by decide)
    have h3 := hfit 3 (by decide)
    have h4 := hfit 4 (by decide)
    have h5 := hfit 5 (by decide)
    have ht := hword l.tag (by simp [EntryLevel.words])
    have ha := hword l.argA (by simp [EntryLevel.words])
    have hb := hword l.argB (by simp [EntryLevel.words])
    have hd := hword l.degree (by simp [EntryLevel.words])
    have hm := hword l.modulus (by simp [EntryLevel.words])
    have hp := hword l.point (by simp [EntryLevel.words])
    apply entryLevelAccessOK.within
    · unfold writeEntryLevel
      wram_exec [hbase, hone, hs.htag, hs.hA, hs.hB, hs.hdegree, hs.hmodulus, hs.hpoint,
        h0, h1, h2, h3, h4, h5, ht, ha, hb, hd, hm, hp]
      ext r
      · fin_cases r <;> rfl
      · rfl
    · unfold writeEntryLevel
      wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
        entryLevelLoadAccess, entryLevelStoreAccess, entryLevelSomeTail, imp_true_iff, Op.eval_copy, Op.eval_store, Op.eval_bin, BinOp.eval,
        entryLevelPutTail, Data.put_of_fits, hbase, hone, hs.htag, hs.hA, hs.hB, hs.hdegree, hs.hmodulus, hs.hpoint,
        h0, h1, h2, h3, h4, h5]; omega
  refine ⟨y, he, ?_, ?_⟩
  · intro i
    change y.mem (base + i.val) = l.words[i]
    fin_cases i <;>
      simp [y, p, Data.set, Data.write, EntryLevel.words]
  · intro a ha
    have hn (i : ℕ) (hi : i < 6) : a ≠ base + i := by
      unfold Tables.OutsideWords at ha
      omega
    have hn0 : a ≠ base := by simpa only [Nat.add_zero] using hn 0 (by decide)
    simp only [y, p, Data.set, Data.write, Function.update_of_ne hn0,
      Function.update_of_ne (hn 1 (by decide)), Function.update_of_ne (hn 2 (by decide)),
      Function.update_of_ne (hn 3 (by decide)), Function.update_of_ne (hn 4 (by decide)),
      Function.update_of_ne (hn 5 (by decide))]

private theorem node_workspace_words_mono (b : ℕ) : Monotone (nodeWorkspaceWords b) :=
  monotone_nat_of_le_succ fun d => by rw [nodeWorkspaceWords]; omega

/-- The constants in registers 27–33, initialized by the entry generator. -/
structure EntryLevelConstants (x : Data 50) : Prop where
  hOne : x.regs one = 1
  hZero : x.regs zero = 0
  hTwo : x.regs two = 2
  hFour : x.regs four = 4
  hFive : x.regs five = 5
  hSix : x.regs six = 6
  hSeven : x.regs seven = 7

private structure ChildSizeState (b d : ℕ) (mem : ℕ → ℕ) (i : ℕ) (x : Data 50) : Prop where
  stop : x.regs stage = b + d
  result : x.regs aux = nodeWorkspaceWords b (i - b)
  lower : b ≤ i
  constants : EntryLevelConstants x
  memory : x.mem = mem

private theorem entry_child_size_body_exec {W b d : ℕ} {mem : ℕ → ℕ} {x : Data 50}
    (hsf : Fits W (b + d)) (hfit : Fits W (nodeWorkspaceWords b d))
    (h9 : Fits W 9) (hi : x.regs counter < b + d)
    (hx : ChildSizeState b d mem (x.regs counter) x) :
    ∃ y, ExecWithin W entryChildSizeBody x y 6 ∧
      ChildSizeState b d mem (x.regs counter + 1) y ∧
      y.regs counter = x.regs counter + 1 := by
  let i := x.regs counter
  let a := nodeWorkspaceWords b (i - b)
  let a' := nodeWorkspaceWords b (i + 1 - b)
  have hb : (i + 1 - b) = (i - b) + 1 := by have := hx.lower; omega
  have hbi : b + (i - b) = i := Nat.add_sub_of_le hx.lower
  have ha : a' = 9 + 5 * i + 2 * a := by dsimp only [a', a]; rw [hb, nodeWorkspaceWords, hbi]
  have haf : Fits W a' :=
    hfit.of_le (node_workspace_words_mono b (show i + 1 - b ≤ d by omega))
  have hf0 : Fits W (a * 2) := haf.of_le (by omega)
  have hf1 : Fits W (i * 5) := haf.of_le (by omega)
  have hf2 : Fits W (a * 2 + i * 5) := haf.of_le (by omega)
  have hf3 : Fits W (i + 1) := hsf.of_le hi
  have hval : a * 2 + i * 5 + 9 = a' := by omega
  let y := ((x.set aux a').set tmp 9).set counter (i + 1)
  refine ⟨y, ?_, ⟨hx.stop, rfl, by have := hx.lower; omega,
    ⟨hx.constants.hOne, hx.constants.hZero, hx.constants.hTwo, hx.constants.hFour, hx.constants.hFive,
      hx.constants.hSix, hx.constants.hSeven⟩, hx.memory⟩, rfl⟩
  have hresult : x.regs aux = a := hx.result
  have hi' : x.regs counter = i := rfl
  unfold entryChildSizeBody
  wram_exec [hresult, hi', hx.constants.hOne, hx.constants.hTwo, hx.constants.hFive,
    hval, h9, haf, hf0, hf1, hf2, hf3]
  ext r
  · fin_cases r <;> rfl
  · rfl

private theorem entry_child_workspace_size_exec {W b d : ℕ} (x : Data 50)
    (hb : x.regs bottom = b) (hs : x.regs stage = b + d) (hc : EntryLevelConstants x)
    (hsf : Fits W (b + d)) (hfit : Fits W (nodeWorkspaceWords b d)) (h9 : Fits W 9) :
    ∃ y, ExecWithin W entryChildWorkspaceSize x y (8 * d + 4) ∧
      y.regs aux = nodeWorkspaceWords b d ∧ y.mem = x.mem := by
  let z := (x.set counter b).set aux 0
  have hz : ExecWithin W entryChildSizeSetup x z 2 := by
    unfold entryChildSizeSetup
    wram_exec [hb, hc.hZero]
  have hP : ChildSizeState b d x.mem (z.regs counter) z := by
    refine ⟨hs, ?_, Nat.le_refl b, ⟨hc.hOne, hc.hZero, hc.hTwo, hc.hFour, hc.hFive, hc.hSix, hc.hSeven⟩, rfl⟩
    change 0 = nodeWorkspaceWords b (b - b)
    rw [Nat.sub_self, nodeWorkspaceWords]
  obtain ⟨y, hy, hf, _⟩ :=
    ExecWithin.loop_count (index := counter) (limit := stage) (N := b + d) (T := 6)
      (ChildSizeState b d x.mem) (fun _ h => h.stop)
      (fun _ h hi => entry_child_size_body_exec hsf hfit h9 hi h) (x := z)
      (Nat.le_add_right _ _) hP
  have hr : y.regs aux = nodeWorkspaceWords b d := by simpa only [Nat.add_sub_cancel_left] using hf.result
  exact ⟨y, (hz.seq hy).mono (by change 2 + ((b + d - b) * (6 + 2) + 2) ≤ _; omega), hr, hf.memory⟩

private theorem entry_lowering_read_exec {W L j i nodeBase : ℕ} (x : Data 50)
    (r : DecodedLowering) (hc : EntryLevelConstants x)
    (hn : x.regs node = nodeBase) (hi : x.regs counter = i + 1)
    (hm : Block.HoldsList (nodeBase + 5 * i + 9) r.words x.mem)
    (hf : Fits W (nodeBase + 5 * (i + 1) + 9))
    (hbelow : nodeBase + 5 * (i + 1) + 9 ≤ L)
    (hdeg : x.regs degree = stageFieldDegree (j + 1))
    (hmod : x.regs modulus = stageModulus (j + 1)) :
    ∃ y, ExecBounded W L entryLoweringRead x y 14 ∧
      y.regs counter = i ∧ EntryLevelRegisters y (entryLoweringLevel j r) ∧ y.mem = x.mem := by
  let s := nodeBase + 5 * i + 9
  have hfit (k : ℕ) (hk : k ≤ 4) : Fits W (s + k) := hf.of_le (by dsimp only [s]; omega)
  have h0 : x.mem s = r.keep.toNat := by
    simpa [s, DecodedLowering.words] using hm.get 0 (by simp)
  have h1 : x.mem (s + 1) = r.current := hm.get 1 (by simp)
  have h3 : x.mem (s + 3) = r.subset := hm.get 3 (by simp)
  have h4 : x.mem (s + 4) = r.node := hm.get 4 (by simp)
  have hiF : Fits W i := hf.of_le (by omega)
  have hmF : Fits W (5 * i) := hf.of_le (by omega)
  have hnF : Fits W (nodeBase + 5 * i) := hf.of_le (by omega)
  have h9 : Fits W 9 := hf.of_le (by omega)
  have hsF : Fits W s := hf.of_le (by dsimp only [s]; omega)
  let a := (((x.set counter i).set addr s).set tmp 9).set tag r.keep.toNat
  have ha : ExecBounded W L entryLoweringLocate x a 6 := by
    have hsub : i + 1 - 1 = i := Nat.add_sub_cancel _ _
    have hs' : nodeBase + 5 * i + 9 = s := rfl
    apply entryLevelAccessOK.within
    · unfold entryLoweringLocate
      wram_exec [hc.hOne, hc.hFive, hi, hn, h0, hiF, hmF, hnF, h9, hsF, hsub, hs']
      ext z
      · fin_cases z <;> rfl
      · rfl
    · unfold entryLoweringLocate
      wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
        entryLevelLoadAccess, entryLevelStoreAccess, entryLevelSomeTail, imp_true_iff, Op.eval_const, Op.eval_load, Op.eval_bin, BinOp.eval,
        entryLevelPutTail, Data.put_of_fits, hc.hOne, hc.hFive, hi, hn, h0, hiF, hmF, hnF, h9, hsF, hsub, hs']
      omega
  have htest : (Cond.eq tag zero).Holds a ↔ r.keep = false := by
    change r.keep.toNat = x.regs zero ↔ _
    rw [hc.hZero]
    cases r.keep <;> decide
  cases hr : r.keep with
  | false =>
    let y := ((((a.set tag 2).set addr (s + 4)).set argA r.current).set argB r.subset).set point r.node
    have hy : ExecBounded W L entryLoweringActive a y 7 := by
      have hone : a.regs one = 1 := hc.hOne
      have htwo : a.regs two = 2 := hc.hTwo
      have haddr : a.regs addr = s := rfl
      have h1F := hfit 1 (by decide)
      have h3F := hfit 3 (by decide)
      have h4F := hfit 4 (by decide)
      have ha1 : a.mem (s + 1) = r.current := h1
      have ha3 : a.mem (s + 3) = r.subset := h3
      have ha4 : a.mem (s + 4) = r.node := h4
      apply entryLevelAccessOK.within
      · unfold entryLoweringActive
        wram_exec [hone, htwo, haddr, h1F, h3F, h4F, ha1, ha3, ha4]
        ext z
        · fin_cases z <;> rfl
        · rfl
      · unfold entryLoweringActive
        wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
        entryLevelLoadAccess, entryLevelStoreAccess, entryLevelSomeTail, imp_true_iff, Op.eval_copy, Op.eval_load, Op.eval_bin, BinOp.eval,
          entryLevelPutTail, Data.put_of_fits, hone, htwo, haddr, h1F, h3F, h4F, ha1, ha3, ha4, Nat.add_assoc]
        omega
    refine ⟨y, ha.seq (ExecBounded.branch_pos (htest.mpr hr) hy), rfl, ?_, rfl⟩
    have hlo : entryLoweringLevel j r =
        ⟨2, r.current, r.subset, stageFieldDegree (j + 1), stageModulus (j + 1), r.node⟩ := by
      simp only [entryLoweringLevel, hr, Bool.false_eq_true, ite_false]
    rw [hlo]
    exact ⟨rfl, rfl, rfl, hdeg, hmod, rfl⟩
  | true =>
    let y := (((a.set tag 0).set argA 0).set argB 0).set point 0
    have hy : ExecBounded W L entryLoweringSkip a y 4 := by
      have hzero : a.regs zero = 0 := hc.hZero
      apply ExecBounded.of_execWithin_regOnly (by decide)
      unfold entryLoweringSkip
      wram_exec [hzero]
    have hn : ¬(Cond.eq tag zero).Holds a := fun h => by simp [hr] at htest; exact htest h
    refine ⟨y, (ha.seq (ExecBounded.branch_neg hn hy)).mono (by decide), rfl, ?_, rfl⟩
    have hlo : entryLoweringLevel j r =
        ⟨0, 0, 0, stageFieldDegree (j + 1), stageModulus (j + 1), 0⟩ := by
      simp [entryLoweringLevel, hr]
    rw [hlo]
    exact ⟨rfl, rfl, rfl, hdeg, hmod, rfl⟩

private theorem entry_lowering_step_exec {W L j i nodeBase dest : ℕ} (x : Data 50)
    (r : DecodedLowering) (hc : EntryLevelConstants x)
    (hn : x.regs node = nodeBase) (hi : x.regs counter = i + 1)
    (hl : x.regs level = dest + 6)
    (hm : Block.HoldsList (nodeBase + 5 * i + 9) r.words x.mem)
    (hf : Fits W (nodeBase + 5 * (i + 1) + 9)) (hd : Fits W (dest + 6))
    (hrowBelow : nodeBase + 5 * (i + 1) + 9 ≤ L) (hdBelow : dest + 6 ≤ L)
    (hdeg : x.regs degree = stageFieldDegree (j + 1))
    (hmod : x.regs modulus = stageModulus (j + 1))
    (hfit : ∀ v ∈ (entryLoweringLevel j r).words, Fits W v) :
    ∃ y, ExecBounded W L prepareEntryLowering x y 27 ∧ y.regs counter = i ∧ y.regs level = dest ∧
      Block.HoldsList dest (entryLoweringLevel j r).words y.mem ∧ Tables.FrameWords x y dest 6 := by
  obtain ⟨a, ha, hai, har, ham⟩ := entry_lowering_read_exec x r hc hn hi hm hf hrowBelow hdeg hmod
  have hal : a.regs level = dest + 6 := (ha.regs_eq (by decide)).trans hl
  have has : a.regs six = 6 := (ha.regs_eq (by decide)).trans hc.hSix
  have hone : a.regs one = 1 := (ha.regs_eq (by decide)).trans hc.hOne
  let b := a.set level dest
  have hb : ExecBounded W L entryLevelRetreat a b 1 := by
    have hdf : Fits W dest := hd.of_le (Nat.le_add_right _ _)
    apply ExecBounded.of_execWithin_regOnly (by decide)
    unfold entryLevelRetreat
    wram_exec [hal, has, hdf, Nat.add_sub_cancel]
  have hbr : EntryLevelRegisters b (entryLoweringLevel j r) :=
    ⟨har.htag, har.hA, har.hB, har.hdegree, har.hmodulus, har.hpoint⟩
  obtain ⟨y, hy, hyword, hyframe⟩ := write_entry_level_exec b _ hbr rfl hone hd hdBelow hfit
  refine ⟨y, ha.seq (hb.seq hy), (hy.regs_eq (by decide)).trans hai, hy.regs_eq (by decide),
    hyword, ?_⟩
  intro address haddr
  exact (hyframe address haddr).trans (congrFun ham address)

private noncomputable def entryLoweringWords (j : ℕ) (rs : List DecodedLowering) : List ℕ :=
  rs.flatMap fun r => (entryLoweringLevel j r).words

private theorem entry_lowering_words_length (j : ℕ) (rs : List DecodedLowering) :
    (entryLoweringWords j rs).length = 6 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [entryLoweringWords, List.flatMap_cons, List.length_append, EntryLevel.length_words,
      show (rs.flatMap fun r => (entryLoweringLevel j r).words).length = _ from ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem decoded_lowering_words_length (rs : List DecodedLowering) :
    (rs.flatMap DecodedLowering.words).length = 5 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, DecodedLowering.length_words, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem held_decoded_lowering {mem : ℕ → ℕ} {base : ℕ}
    (rs : List DecodedLowering) (i : ℕ) (hi : i < rs.length)
    (h : Block.HoldsList base (rs.flatMap DecodedLowering.words) mem) :
    Block.HoldsList (base + 5 * i) rs[i].words mem := by
  induction rs generalizing base i with
  | nil => simp at hi
  | cons r rs ih =>
    rw [List.flatMap_cons, Block.holdsList_append_iff] at h
    cases i with
    | zero => simpa only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] using h.1
    | succ i =>
      rw [List.getElem_cons_succ, Nat.mul_succ, show base + (5 * i + 5) = (base + 5) + 5 * i by omega]
      exact ih i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi) h.2

private theorem holds_list_of_disjoint_frame {r base len source : ℕ} {xs : List ℕ} {x y : Data r}
    (hx : Block.HoldsList source xs x.mem) (hf : Tables.FrameWords x y base len)
    (hs : Tables.DisjointWords base len source xs.length) : Block.HoldsList source xs y.mem := by
  apply hx.frame
  intro a ha henda
  apply hf
  unfold Tables.DisjointWords at hs
  unfold Tables.OutsideWords
  omega

private theorem entry_lowering_loop_exec {W L j nodeBase dest : ℕ} (x : Data 50)
    (rows : List DecodedLowering) (n : ℕ) (hn : n ≤ rows.length) (hc : EntryLevelConstants x)
    (hnode : x.regs node = nodeBase) (hi : x.regs counter = n) (hl : x.regs level = dest + 6 * n)
    (hm : Block.HoldsList (nodeBase + 9) (rows.flatMap DecodedLowering.words) x.mem)
    (hs : Tables.DisjointWords dest (6 * n) (nodeBase + 9) (5 * rows.length))
    (hf : Fits W (nodeBase + 9 + 5 * rows.length)) (hd : Fits W (dest + 6 * n))
    (hsrcBelow : nodeBase + 9 + 5 * rows.length ≤ L) (hdBelow : dest + 6 * n ≤ L)
    (hdeg : x.regs degree = stageFieldDegree (j + 1)) (hmod : x.regs modulus = stageModulus (j + 1))
    (hfit : ∀ r ∈ rows, ∀ v ∈ (entryLoweringLevel j r).words, Fits W v) :
    ∃ y, ExecBounded W L (.loop (.lt zero counter) prepareEntryLowering) x y (29 * n + 2) ∧
      y.regs level = dest ∧ Block.HoldsList dest (entryLoweringWords j (rows.take n)) y.mem ∧
      Tables.FrameWords x y dest (6 * n) := by
  induction n generalizing x with
  | zero =>
    have hstop : ¬(Cond.lt zero counter).Holds x := by rw [Cond.holds_lt, hc.hZero, hi]; omega
    exact ⟨x, ExecBounded.loop_exit hstop, by simpa using hl,
      by simp only [List.take_zero, entryLoweringWords, List.flatMap_nil]; exact Block.holdsList_nil dest x.mem,
      fun _ _ => rfl⟩
  | succ n ih =>
    let d := dest + 6 * n
    have hn' : n < rows.length := hn
    let r := rows[n]
    have hr : Block.HoldsList (nodeBase + 5 * n + 9) r.words x.mem := by
      rw [show nodeBase + 5 * n + 9 = (nodeBase + 9) + 5 * n by omega]
      exact held_decoded_lowering rows n hn' hm
    have hcnd : (Cond.lt zero counter).Holds x := by rw [Cond.holds_lt, hc.hZero, hi]; omega
    have hf' : Fits W (nodeBase + 5 * (n + 1) + 9) := hf.of_le (by omega)
    have hdl : d + 6 = dest + 6 * (n + 1) := by dsimp only [d]; omega
    obtain ⟨a, ha, hai, hal, hrow, haframe⟩ :=
      entry_lowering_step_exec (L := L) x r hc hnode hi (by rwa [hdl]) hr hf' (by rwa [hdl]) (by omega) (by rwa [hdl])
        hdeg hmod (hfit r (List.getElem_mem ..))
    have hca : EntryLevelConstants a :=
      ⟨(ha.regs_eq (by decide)).trans hc.hOne, (ha.regs_eq (by decide)).trans hc.hZero,
        (ha.regs_eq (by decide)).trans hc.hTwo, (ha.regs_eq (by decide)).trans hc.hFour,
        (ha.regs_eq (by decide)).trans hc.hFive, (ha.regs_eq (by decide)).trans hc.hSix,
        (ha.regs_eq (by decide)).trans hc.hSeven⟩
    have hma : Block.HoldsList (nodeBase + 9) (rows.flatMap DecodedLowering.words) a.mem := by
      apply holds_list_of_disjoint_frame hm haframe
      rw [decoded_lowering_words_length]
      unfold Tables.DisjointWords at hs ⊢
      dsimp only [d]
      omega
    have hsa : Tables.DisjointWords dest (6 * n) (nodeBase + 9) (5 * rows.length) := by
      unfold Tables.DisjointWords at hs ⊢
      omega
    obtain ⟨y, hy, hyl, hprefix, hyframe⟩ := ih a hn'.le hca
      ((ha.regs_eq (by decide)).trans hnode) hai hal hma hsa (hd.of_le (by omega)) (by omega)
      ((ha.regs_eq (by decide)).trans hdeg) ((ha.regs_eq (by decide)).trans hmod)
    have hrow' : Block.HoldsList d (entryLoweringLevel j r).words y.mem := by
      apply holds_list_of_disjoint_frame hrow hyframe
      exact Or.inl (le_refl _)
    have hwhole : Block.HoldsList dest (entryLoweringWords j (rows.take (n + 1))) y.mem := by
      rw [List.take_succ_eq_append_getElem hn', entryLoweringWords, List.flatMap_append]
      have hd' : dest + (entryLoweringWords j (rows.take n)).length = d := by
        rw [entry_lowering_words_length, List.length_take, Nat.min_eq_left hn'.le]
      have hh := hprefix.append (hd'.symm ▸ hrow')
      simpa only [entryLoweringWords, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hh
    refine ⟨y, (ExecBounded.loop_iter hcnd ha hy).mono (by omega), hyl, hwhole, ?_⟩
    exact Tables.frame_words_trans
      (Tables.frame_words_of_subrange haframe (Nat.le_add_right _ _) (by omega))
      (Tables.frame_words_of_subrange hyframe le_rfl (by omega))

private theorem split_terminal_index_div_mod (d : ℕ) (ν : Fin (2 ^ (d + 1))) :
    (splitTerminalIndex d ν).1.toNat = ν.val / 2 ^ d ∧
      (splitTerminalIndex d ν).2.val = ν.val % 2 ^ d := by
  let t := 2 ^ d
  let i : Fin (t + t) := Fin.cast (by simp [t, pow_succ]; omega) ν
  let read : Fin (t + t) → Bool × Fin t :=
    Fin.addCases (motive := fun _ => Bool × Fin t) (fun k => (false, k)) (fun k => (true, k))
  change (read i).1.toNat = ν.val / t ∧ (read i).2.val = ν.val % t
  have hi : i.val = ν.val := rfl
  by_cases h : ν.val < t
  · let l : Fin t := ⟨ν.val, h⟩
    have hil : i = Fin.castAdd t l := Fin.ext hi
    rw [hil]
    simp only [read, Fin.addCases_left, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    exact ⟨rfl, rfl⟩
  · have ht : 0 < t := Nat.two_pow_pos _
    have hs : t ≤ ν.val := Nat.le_of_not_gt h
    have hν : ν.val < t + t := hi ▸ i.isLt
    let r : Fin t := ⟨ν.val - t, by omega⟩
    have hir : i = Fin.natAdd t r := Fin.ext (by simp [hi, r]; omega)
    have hq₁ : 1 ≤ ν.val / t := Nat.div_pos hs ht
    have hq₂ : ν.val / t < 2 := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    have hq : ν.val / t = 1 := by omega
    have hmod : ν.val - t = ν.val % t := by
      have he := Nat.div_add_mod ν.val t
      rw [hq, mul_one] at he
      omega
    rw [hir]
    simp only [read, Fin.addCases_right, hq, Bool.toNat_true]
    exact ⟨True.intro, hmod⟩

private theorem lagrange_width_parent (j : ℕ) :
    lagrangeWidth j + lagrangeWidth j + 1 = lagrangeWidth (j + 1) := by
  unfold lagrangeWidth
  rw [show 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 from pow_succ 2 (j + 1)]
  have := Nat.two_pow_pos (j + 1)
  omega

private theorem entry_stage_setup_exec {W L j modBase : ℕ} (x : Data 50) (hc : EntryLevelConstants x)
    (hj : x.regs stage = j + 1) (hb : x.regs modulusBase = modBase)
    (hm : x.mem (modBase + (j + 1)) = stageModulus (j + 1))
    (hf : Fits W (modBase + j + 1)) (hs : Fits W (4 * (j + 2))) (hbelow : modBase + (j + 1) < L) :
    ∃ y, ExecBounded W L entryStageSetup x y 7 ∧
      y.regs stage = j ∧ y.regs counter = j ∧ y.regs degree = stageFieldDegree (j + 1) ∧
      y.regs modulus = stageModulus (j + 1) ∧ y.mem = x.mem := by
  have h0 : Fits W j := hs.of_le (by omega)
  have h1 : Fits W (j + 1) := hs.of_le (by omega)
  have h2 : Fits W (j + 2) := hs.of_le (by omega)
  have hdeg : stageFieldDegree (j + 1) = 4 * (j + 2) := rfl
  let y := (((((x.set stage j).set tmp (j + 2)).set addr (modBase + (j + 1))).set modulus
    (stageModulus (j + 1))).set degree (stageFieldDegree (j + 1))).set counter j
  refine ⟨y, ?_, rfl, rfl, rfl, rfl, rfl⟩
  apply entryLevelAccessOK.within
  · unfold entryStageSetup
    wram_exec [hc.hOne, hc.hFour, hj, hb, hm, h0, h1, h2, hf, hs, hdeg, Nat.add_sub_cancel]
    ext r
    · fin_cases r <;> rfl
    · rfl
  · unfold entryStageSetup
    wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
        entryLevelLoadAccess, entryLevelStoreAccess, entryLevelSomeTail, imp_true_iff, Op.eval_copy, Op.eval_load, Op.eval_bin, BinOp.eval,
      entryLevelPutTail, Data.put_of_fits, hc.hOne, hc.hFour, hj, hb, hm, h0, h1, h2, hf, hs, hdeg, Nat.add_sub_cancel, Nat.add_assoc]; omega


private theorem entry_child_select_exec {W L b d nodeBase : ℕ} (x : Data 50) (r : DecodedNode)
    (ν : Fin (2 ^ (d + 1))) (hc : EntryLevelConstants x)
    (hstage : x.regs stage = b + d) (hbottom : x.regs bottom = b)
    (hrem : x.regs remainder = ν.val) (hn : x.regs node = nodeBase)
    (hm : Block.HoldsList nodeBase r.words x.mem)
    (haddr : Fits W (nodeBase + 9)) (hcount : Fits W (2 ^ (d + 1))) (hbelow : nodeBase + 9 ≤ L) :
    let branch := splitTerminalIndex d ν
    ∃ y, ExecBounded W L entryChildSelect x y 7 ∧
      y.regs side = branch.1.toNat ∧ y.regs remainder = branch.2.val ∧
      y.regs point = (if branch.1 then r.rightPoint else r.leftPoint) ∧ y.mem = x.mem := by
  let branch := splitTerminalIndex d ν
  let dir := branch.1.toNat
  let half := 2 ^ d
  let p := if branch.1 then r.rightPoint else r.leftPoint
  have hdir : dir ≤ 1 := by dsimp only [dir]; cases branch.1 <;> decide
  have hread : x.mem (nodeBase + 7 + dir) = p := by
    dsimp only [dir, p]
    cases h : branch.1
    · simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false] using
        (show x.mem (nodeBase + 7) = r.leftPoint from hm.get 7 (by rw [DecodedNode.length_words]; omega))
    · simpa only [Bool.toNat_true, ite_true] using
        (show x.mem (nodeBase + 8) = r.rightPoint from hm.get 8 (by rw [DecodedNode.length_words]; omega))
  have hfD : Fits W d := hcount.of_le <|
    (Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
  have hfHalf : Fits W half := hcount.of_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
  have hfDir : Fits W dir := haddr.of_le (by omega)
  have hfRem : Fits W branch.2.val := branch.2.isLt.trans hfHalf
  have hfAddr₁ : Fits W (nodeBase + 7) := haddr.of_le (by omega)
  have hfAddr₂ : Fits W (nodeBase + 7 + dir) := haddr.of_le (by omega)
  have hs : b + d - b = d := Nat.add_sub_cancel_left _ _
  have hp : 1 <<< d = half := by rw [Nat.shiftLeft_eq, one_mul]
  obtain ⟨hdiv, hmod⟩ := split_terminal_index_div_mod d ν
  have hdiv' : ν.val / half = dir := hdiv.symm
  have hmod' : ν.val % half = branch.2.val := hmod.symm
  let y := (((((x.set tmp d).set width half).set side dir).set remainder branch.2.val).set
    addr (nodeBase + 7 + dir)).set point p
  refine ⟨y, ?_, rfl, rfl, rfl, rfl⟩
  apply entryLevelAccessOK.within
  · unfold entryChildSelect
    wram_exec [hc.hOne, hc.hSeven, hstage, hbottom, hrem, hn, hread, hfD, hfHalf,
      hfDir, hfRem, hfAddr₁, hfAddr₂, hs, hp, hdiv', hmod']
    ext reg
    · fin_cases reg <;> rfl
    · rfl
  · unfold entryChildSelect
    wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
        entryLevelLoadAccess, entryLevelStoreAccess, entryLevelSomeTail, imp_true_iff, Op.eval_copy, Op.eval_load, Op.eval_bin, BinOp.eval,
      entryLevelPutTail, Data.put_of_fits, hc.hOne, hc.hSeven, hstage, hbottom, hrem, hn, hread, hfD, hfHalf, hfDir, hfRem, hfAddr₁, hfAddr₂, hs, hp, hdiv', hmod']; omega


private theorem entry_child_geometry_exec {W L j nodeBase : ℕ} (x : Data 50) (r : DecodedNode)
    (right : Bool) (hc : EntryLevelConstants x) (hstage : x.regs stage = j)
    (hside : x.regs side = right.toNat) (hn : x.regs node = nodeBase)
    (hread : x.mem (nodeBase + 1) = r.pivot) (hpivot : r.pivot < lagrangeWidth (j + 1))
    (haddr : Fits W (nodeBase + 9)) (hs : Fits W (4 * (j + 2)))
    (hgeom : Fits W (3 * 2 ^ (j + 2))) (hbelow : nodeBase + 9 ≤ L) :
    ∃ y, ExecBounded W L entryChildGeometry x y 11 ∧
      y.regs argA = lagrangeWidth (j + 1) ∧
      y.regs argB = cyclePosition (lagrangeWidth j) r.pivot right.toNat 0 ∧
      y.mem = x.mem := by
  let w := lagrangeWidth j
  let top := 2 ^ (j + 1)
  let dir := right.toNat
  let parent := lagrangeWidth (j + 1)
  let turn := cyclePosition w r.pivot dir 0
  have hdir : dir ≤ 1 := by cases right <;> decide
  have hmul : dir * w ≤ w := by simpa using Nat.mul_le_mul_right w hdir
  have hpw : top ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right two_pos (by omega)
  have hw : w ≤ 2 ^ (j + 2) := (Nat.sub_le _ _).trans hpw
  have hparent : parent ≤ 2 ^ (j + 2) := Nat.sub_le _ _
  have hpa : w + w + 1 = parent := lagrange_width_parent j
  have hAddr : Fits W (nodeBase + 1) := haddr.of_le (by omega)
  have h1 : Fits W (j + 1) := hs.of_le (by omega)
  have h2 : Fits W (r.pivot + 1) := hgeom.of_le (by omega)
  have h3 : Fits W top := hgeom.of_le (by omega)
  have h4 : Fits W w := hgeom.of_le (by omega)
  have h5 : Fits W (dir * w) := hgeom.of_le (by omega)
  have h6 : Fits W (r.pivot + 1 + dir * w) := hgeom.of_le (by omega)
  have h7 : Fits W (w + w) := hgeom.of_le (by omega)
  have h8 : Fits W parent := hgeom.of_le (by omega)
  have h9 : Fits W turn := h8.of_le (by
    unfold turn cyclePosition
    exact (Nat.mod_lt _ (by omega : 0 < 2 * w + 1)).le.trans
      (show 2 * w + 1 ≤ parent by omega))
  have hshift : 1 <<< (j + 1) = top := by rw [Nat.shiftLeft_eq, one_mul]
  have hsub : top - 1 = w := rfl
  have hturn : (r.pivot + 1 + dir * w) % parent = turn := by
    unfold turn cyclePosition
    congr 1 <;> omega
  let y := ((((x.set addr (nodeBase + 1)).set argB turn).set tmp (dir * w)).set width w).set argA parent
  refine ⟨y, ?_, rfl, rfl, rfl⟩
  have hs' : x.regs side = dir := hside
  apply entryLevelAccessOK.within
  · unfold entryChildGeometry
    wram_exec [hc.hOne, hstage, hs', hn, hread, hAddr, hparent, hshift, hsub, hturn, hpa,
      h1, h2, h3, h4, h5, h6, h7, h8, h9]
    ext reg
    · fin_cases reg <;> rfl
    · rfl
  · unfold entryChildGeometry
    wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
        entryLevelLoadAccess, entryLevelStoreAccess, entryLevelSomeTail, imp_true_iff, Op.eval_copy, Op.eval_load, Op.eval_bin, BinOp.eval,
      entryLevelPutTail, Data.put_of_fits, hc.hOne, hstage, hs', hn, hread, hAddr, hparent, hshift, hsub, hturn, hpa, h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega


private theorem entry_child_field_exec {W L j modBase : ℕ} (x : Data 50) (r : DecodedNode)
    (right : Bool) (hc : EntryLevelConstants x) (hstage : x.regs stage = j)
    (hb : x.regs modulusBase = modBase) (hm : x.mem (modBase + j) = stageModulus j)
    (ha : x.regs argA = lagrangeWidth (j + 1))
    (harg : x.regs argB = cyclePosition (lagrangeWidth j) r.pivot right.toNat 0)
    (hp : x.regs point = (if right then r.rightPoint else r.leftPoint))
    (haddr : Fits W (modBase + j)) (hs : Fits W (4 * (j + 2))) (hbelow : modBase + j < L) :
    ∃ y, ExecBounded W L entryChildField x y 5 ∧
      EntryLevelRegisters y (entryChildLevel j r right) ∧ y.mem = x.mem := by
  have hf₁ : Fits W (j + 1) := hs.of_le (by omega)
  have hf₂ : Fits W (4 * (j + 1)) := hs.of_le (by omega)
  let y := ((((x.set addr (modBase + j)).set modulus (stageModulus j)).set tmp (j + 1)).set
    degree (stageFieldDegree j)).set tag 1
  refine ⟨y, ?_, ⟨rfl, ha, harg, rfl, rfl, hp⟩, rfl⟩
  apply entryLevelAccessOK.within
  · unfold entryChildField
    wram_exec [hc.hOne, hc.hFour, hstage, hb, hm, haddr, hf₁, hf₂]
    rfl
  · unfold entryChildField
    wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
        entryLevelLoadAccess, entryLevelStoreAccess, entryLevelSomeTail, imp_true_iff, Op.eval_copy, Op.eval_load, Op.eval_bin, BinOp.eval,
      entryLevelPutTail, Data.put_of_fits, hc.hOne, hc.hFour, hstage, hb, hm, haddr, hf₁, hf₂]; omega


private theorem EntryLevelConstants.after {W T : ℕ} {c : Code Basis.standard 50} {x y : Data 50}
    (hc : EntryLevelConstants x) (he : ExecWithin W c x y T)
    (hf : c.Preserves one ∧ c.Preserves zero ∧ c.Preserves two ∧ c.Preserves four ∧
      c.Preserves five ∧ c.Preserves six ∧ c.Preserves seven) : EntryLevelConstants y := by
  obtain ⟨h1, h0, h2, h4, h5, h6, h7⟩ := hf
  exact ⟨(he.regs_eq h1).trans hc.hOne, (he.regs_eq h0).trans hc.hZero,
    (he.regs_eq h2).trans hc.hTwo, (he.regs_eq h4).trans hc.hFour,
    (he.regs_eq h5).trans hc.hFive, (he.regs_eq h6).trans hc.hSix, (he.regs_eq h7).trans hc.hSeven⟩

private theorem entry_advance_node_exec {W b d nodeBase : ℕ} (x : Data 50) (right : Bool)
    (hc : EntryLevelConstants x) (hstage : x.regs stage = b + d) (hbottom : x.regs bottom = b)
    (hside : x.regs side = right.toNat) (hn : x.regs node = nodeBase)
    (hs : Fits W (b + d)) (haddr : Fits W (nodeBase + nodeWorkspaceWords b (d + 1))) :
    ∃ y, ExecWithin W entryAdvanceNode x y (8 * d + 10) ∧
      y.regs node = nodeBase + (9 + 5 * (b + d)) + (if right then nodeWorkspaceWords b d else 0) ∧
      y.mem = x.mem := by
  let j := b + d
  let subSize := nodeWorkspaceWords b d
  let leftBase := nodeBase + (9 + 5 * j)
  have hwhole : nodeBase + nodeWorkspaceWords b (d + 1) = leftBase + 2 * subSize := by
    rw [nodeWorkspaceWords]
    omega
  rw [hwhole] at haddr
  have hf₁ : Fits W (5 * j) := haddr.of_le (by dsimp only [leftBase]; omega)
  have hf₂ : Fits W (nodeBase + 5 * j) := haddr.of_le (by dsimp only [leftBase]; omega)
  have hf₃ : Fits W leftBase := haddr.of_le (by omega)
  have h9 : Fits W 9 := haddr.of_le (by dsimp only [leftBase]; omega)
  have hsum : nodeBase + 5 * j + 9 = leftBase := by dsimp only [leftBase]; omega
  let a := (x.set tmp 9).set node leftBase
  have ha : ExecWithin W entryAdvanceLeft x a 4 := by
    have hj : x.regs stage = j := hstage
    have hmul : j * 5 = 5 * j := Nat.mul_comm _ _
    unfold entryAdvanceLeft
    wram_exec [hc.hFive, hj, hn, hmul, hf₁, hf₂, hf₃, h9, hsum]
    ext r
    · fin_cases r <;> rfl
    · rfl
  have hcond : (Cond.eq side one).Holds a ↔ right = true := by
    change x.regs side = x.regs one ↔ _
    rw [hside, hc.hOne]
    cases right <;> decide
  cases hr : right with
  | false =>
    let y := a.set node leftBase
    have hy : ExecWithin (B := Basis.standard) W (.op (.copy node node)) a y 1 := ExecWithin.copy
    have hn' : ¬ (Cond.eq side one).Holds a := fun h => by simpa [hr] using hcond.mp h
    refine ⟨y, (ha.seq (ExecWithin.branch_neg hn' hy)).mono (by omega), ?_, rfl⟩
    simp [y, leftBase, j, Data.set]
  | true =>
    have hfSub : Fits W subSize := haddr.of_le (by omega)
    have hsumF : Fits W (leftBase + subSize) := haddr.of_le (by omega)
    obtain ⟨t, ht, haux, htm⟩ := entry_child_workspace_size_exec a hbottom hstage
      (hc.after ha (by decide)) hs hfSub h9
    have htn : t.regs node = leftBase := ht.regs_eq (by decide)
    let y := t.set node (leftBase + subSize)
    have hy : ExecWithin W (.op (.bin .add node node aux)) t y 1 := by
      wram_exec [htn, haux, hsumF]
    refine ⟨y, (ha.seq (ExecWithin.branch_pos (hcond.mpr hr) (ht.seq hy))).mono (by omega),
      ?_, htm⟩
    simp [y, leftBase, subSize, j, Data.set]

/-- Arithmetic bounds for extracting descriptors at stages up to `top`. Address bounds for
the actual workspace blocks are supplied separately. -/
structure EntryLevelsFit (W top : ℕ) : Prop where
  scalar : Fits W (12 * (top + 1) ^ 2 + 32)
  geometry : Fits W (3 * 2 ^ (top + 1))
  modulus : ∀ j ≤ top, Fits W (stageModulus j)

private theorem EntryLevelsFit.mono {W a b : ℕ} (h : EntryLevelsFit W b) (hab : a ≤ b) :
    EntryLevelsFit W a where
  scalar := h.scalar.of_le (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) _)) _)
  geometry := h.geometry.of_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hab)))
  modulus j hj := h.modulus j (hj.trans hab)

private theorem entry_lowering_level_fits {W j : ℕ} (hnum : EntryLevelsFit W (j + 1))
    (r : DecodedLowering) (hread : ∀ v ∈ r.words, Fits W v) :
    ∀ v ∈ (entryLoweringLevel j r).words, Fits W v := by
  have hf0 : Fits W 0 := Nat.two_pow_pos W
  have hf2 : Fits W 2 := hnum.scalar.of_le (by omega)
  have hfDegree : Fits W (stageFieldDegree (j + 1)) := hnum.scalar.of_le (by
    unfold stageFieldDegree
    nlinarith only [Nat.zero_le j])
  have hfMod : Fits W (stageModulus (j + 1)) := hnum.modulus _ le_rfl
  have hfCur := hread r.current (by simp [DecodedLowering.words])
  have hfSub := hread r.subset (by simp [DecodedLowering.words])
  have hfNode := hread r.node (by simp [DecodedLowering.words])
  cases hr : r.keep <;> simp [entryLoweringLevel, hr, EntryLevel.words, hf0, hf2, hfDegree,
    hfMod, hfCur, hfSub, hfNode]

private theorem entry_child_level_fits {W j : ℕ} (hnum : EntryLevelsFit W (j + 1))
    (r : DecodedNode) (right : Bool)
    (hread : ∀ v ∈ r.words, Fits W v) : ∀ v ∈ (entryChildLevel j r right).words, Fits W v := by
  have hf1 : Fits W 1 := hnum.scalar.of_le (by omega)
  have hw : lagrangeWidth (j + 1) ≤ 2 ^ (j + 2) := Nat.sub_le _ _
  have hfWidth : Fits W (lagrangeWidth (j + 1)) := hnum.geometry.of_le (hw.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hfRot : Fits W (cyclePosition (lagrangeWidth j) r.pivot right.toNat 0) := by
    apply hfWidth.of_le
    unfold cyclePosition
    have hh := lagrange_width_parent j
    exact (Nat.mod_lt _ (by omega : 0 < 2 * lagrangeWidth j + 1)).le.trans (by omega)
  have hfDegree : Fits W (stageFieldDegree j) := hnum.scalar.of_le (by
    unfold stageFieldDegree
    nlinarith only [Nat.zero_le j])
  have hfMod : Fits W (stageModulus j) := hnum.modulus _ (Nat.le_succ _)
  have hfLeft := hread r.leftPoint (by simp [DecodedNode.words])
  have hfRight := hread r.rightPoint (by simp [DecodedNode.words])
  have hfPoint : Fits W (if right then r.rightPoint else r.leftPoint) := by
    cases right <;> assumption
  simp [entryChildLevel, EntryLevel.words, hf1, hfWidth, hfRot, hfDegree, hfMod, hfPoint]

/-- The stage modulus table is indexed from stage zero. -/
def EntryModuliAt (base top : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ j ≤ top, mem (base + j) = stageModulus j

private noncomputable def entryStageWords (j : ℕ) (r : DecodedNode) (right : Bool) : List ℕ :=
  (entryChildLevel j r right).words ++ entryLoweringWords j r.lowerings

private theorem entry_stage_exec {W L b d nodeBase modBase dest : ℕ} (x : Data 50)
    (r : DecodedNode) (ν : Fin (2 ^ (d + 1)))
    (hshape : r.lowerings.length = b + d)
    (hpivot : r.pivot < lagrangeWidth (b + d + 1))
    (hc : EntryLevelConstants x) (hbottom : x.regs bottom = b)
    (hstage : x.regs stage = b + d + 1) (hrem : x.regs remainder = ν.val)
    (hnode : x.regs node = nodeBase) (hmodBase : x.regs modulusBase = modBase)
    (hlevel : x.regs level = dest + 6 * (b + d + 1))
    (hrow : Block.HoldsList nodeBase r.words x.mem)
    (hmod : EntryModuliAt modBase (b + d + 1) x.mem)
    (hrowFit : ∀ v ∈ r.words, Fits W v)
    (hnum : EntryLevelsFit W (b + d + 1))
    (haddr : Fits W (nodeBase + nodeWorkspaceWords b (d + 1)))
    (hmodAddr : Fits W (modBase + b + d + 1))
    (hdest : Fits W (dest + 6 * (b + d + 1)))
    (htBelow : nodeBase + nodeWorkspaceWords b (d + 1) ≤ L)
    (hmBelow : modBase + b + d + 2 ≤ L) (hdBelow : dest + 6 * (b + d + 1) ≤ L)
    (hsepRow : Tables.DisjointWords dest (6 * (b + d + 1)) nodeBase r.words.length)
    (hsepMod : Tables.DisjointWords dest (6 * (b + d + 1)) modBase (b + d + 2)) :
    let branch := splitTerminalIndex d ν
    ∃ y, ExecBounded W L prepareEntryStage x y (29 * (b + d) + 8 * d + 55) ∧
      y.regs stage = b + d ∧ y.regs remainder = branch.2.val ∧
      y.regs node = nodeBase + (9 + 5 * (b + d)) +
        (if branch.1 then nodeWorkspaceWords b d else 0) ∧ y.regs level = dest ∧
      Block.HoldsList dest (entryStageWords (b + d) r branch.1) y.mem ∧
      Tables.FrameWords x y dest (6 * (b + d + 1)) := by
  let j := b + d
  let branch := splitTerminalIndex d ν
  have hscalar : Fits W (4 * (j + 2)) := hnum.scalar.of_le (by
    change 4 * (j + 2) ≤ 12 * (j + 2) ^ 2 + 32
    nlinarith only [Nat.zero_le j])
  have hstageFit : Fits W j := hscalar.of_le (by omega)
  have hcount : Fits W (2 ^ (d + 1)) := hnum.geometry.of_le (by
    apply (Nat.pow_le_pow_right two_pos (show d + 1 ≤ b + d + 1 + 1 by omega)).trans
    exact Nat.le_mul_of_pos_left _ (by decide))
  have hmodAddr' : Fits W (modBase + j + 1) := by
    have he : modBase + j + 1 = modBase + b + d + 1 := by dsimp only [j]; omega
    rwa [he]
  obtain ⟨a, ha, hastage, hai, hadeg, hamod, ham⟩ := entry_stage_setup_exec (L := L) x hc hstage hmodBase
    (hmod (j + 1) le_rfl) hmodAddr' hscalar (by omega)
  have haConst := hc.after ha.toExecWithin (by decide)
  have haNode : a.regs node = nodeBase := (ha.regs_eq (by decide)).trans hnode
  have haLevel : a.regs level = (dest + 6) + 6 * j := by
    rw [ha.regs_eq (by decide), hlevel]
    omega
  let head := [r.precedingStage, r.pivot, r.leftAnswer, r.rightAnswer, r.finalAnswer,
    r.liftedAnswer, r.basisIndex, r.leftPoint, r.rightPoint]
  have hrowEq : r.words = head ++ r.lowerings.flatMap DecodedLowering.words := rfl
  have hrowa : Block.HoldsList nodeBase r.words a.mem := ham.symm ▸ hrow
  have hlower : Block.HoldsList (nodeBase + 9) (r.lowerings.flatMap DecodedLowering.words) a.mem := by
    rw [hrowEq] at hrowa
    exact (Block.holdsList_append_iff.mp hrowa).2
  have hrowLen : r.words.length = 9 + 5 * j := by rw [DecodedNode.length_words, hshape]
  have hsepLower :
      Tables.DisjointWords (dest + 6) (6 * j) (nodeBase + 9) (5 * r.lowerings.length) := by
    unfold Tables.DisjointWords at hsepRow ⊢
    rw [hrowLen] at hsepRow
    rw [hshape]
    omega
  have hsource : Fits W (nodeBase + 9 + 5 * r.lowerings.length) := haddr.of_le (by
    rw [hshape, nodeWorkspaceWords]
    omega)
  have hdestLo : Fits W ((dest + 6) + 6 * j) := hdest.of_le (by omega)
  have hloFit (row : DecodedLowering) (hr : row ∈ r.lowerings) :
      ∀ v ∈ (entryLoweringLevel j row).words, Fits W v := by
    apply entry_lowering_level_fits hnum
    intro v hv
    apply hrowFit
    rw [hrowEq]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨row, hr, hv⟩)
  obtain ⟨s, hs, hsLevel, hsLower, hsFrame⟩ := entry_lowering_loop_exec (L := L) a r.lowerings j hshape.ge
    haConst haNode hai haLevel hlower hsepLower hsource hdestLo
    (by rw [hshape]; rw [nodeWorkspaceWords] at htBelow; omega) (by omega) hadeg hamod hloFit
  have hsc := haConst.after hs.toExecWithin (by decide)
  have hsStage : s.regs stage = j := (hs.regs_eq (by decide)).trans hastage
  have hsRem : s.regs remainder = ν.val := (hs.regs_eq (by decide)).trans
    ((ha.regs_eq (by decide)).trans hrem)
  have hsBottom : s.regs bottom = b := (hs.regs_eq (by decide)).trans
    ((ha.regs_eq (by decide)).trans hbottom)
  have hsNode : s.regs node = nodeBase := (hs.regs_eq (by decide)).trans haNode
  have hsRow : Block.HoldsList nodeBase r.words s.mem := by
    apply holds_list_of_disjoint_frame hrowa hsFrame
    unfold Tables.DisjointWords at hsepRow ⊢
    omega
  have hsMod : s.mem (modBase + j) = stageModulus j := by
    rw [hsFrame (modBase + j) ?_, ham, hmod j (by omega : j ≤ b + d + 1)]
    unfold Tables.DisjointWords at hsepMod
    unfold Tables.OutsideWords
    omega
  have hnodeHead : Fits W (nodeBase + 9) := hsource.of_le (by omega)
  obtain ⟨t, ht, htSide, htRem, htPoint, htm⟩ := entry_child_select_exec (L := L) s r ν hsc hsStage
    hsBottom hsRem hsNode hsRow hnodeHead hcount (by rw [nodeWorkspaceWords] at htBelow; omega)
  have htc := hsc.after ht.toExecWithin (by decide)
  have htStage : t.regs stage = j := (ht.regs_eq (by decide)).trans hsStage
  have htNode : t.regs node = nodeBase := (ht.regs_eq (by decide)).trans hsNode
  have htPivot : t.mem (nodeBase + 1) = r.pivot := by
    rw [htm]
    exact hsRow.get 1 (by rw [DecodedNode.length_words]; omega)
  obtain ⟨u, hu, huA, huB, hum⟩ := entry_child_geometry_exec (L := L) t r branch.1 htc htStage htSide htNode
    htPivot hpivot hnodeHead hscalar hnum.geometry (by rw [nodeWorkspaceWords] at htBelow; omega)
  have huc := htc.after hu.toExecWithin (by decide)
  have huStage : u.regs stage = j := (hu.regs_eq (by decide)).trans htStage
  have huBase : u.regs modulusBase = modBase := (hu.regs_eq (by decide)).trans
    ((ht.regs_eq (by decide)).trans ((hs.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hmodBase)))
  have huMod : u.mem (modBase + j) = stageModulus j := by rw [hum, htm, hsMod]
  obtain ⟨v, hv, hvArgs, hvm⟩ := entry_child_field_exec (L := L) u r branch.1 huc huStage huBase huMod
    huA huB ((hu.regs_eq (by decide)).trans htPoint) (hmodAddr'.of_le (by omega)) hscalar (by omega)
  have hvConst := huc.after hv.toExecWithin (by decide)
  have hvLevel : v.regs level = dest + 6 := (hv.regs_eq (by decide)).trans
    ((hu.regs_eq (by decide)).trans ((ht.regs_eq (by decide)).trans hsLevel))
  let g := v.set level dest
  have hg : ExecBounded W L entryLevelRetreat v g 1 := by
    have hdf : Fits W dest := hdest.of_le (Nat.le_add_right _ _)
    apply ExecBounded.of_execWithin_regOnly (by decide)
    unfold entryLevelRetreat
    wram_exec [hvLevel, hvConst.hSix, hdf, Nat.add_sub_cancel]
  have hgArgs : EntryLevelRegisters g (entryChildLevel j r branch.1) :=
    ⟨hvArgs.htag, hvArgs.hA, hvArgs.hB, hvArgs.hdegree, hvArgs.hmodulus, hvArgs.hpoint⟩
  have hd' : Fits W (dest + 6) := hdest.of_le (by omega)
  obtain ⟨p, hp, hpWord, hpFrame⟩ := write_entry_level_exec (L := L) (base := dest) g _ hgArgs rfl hvConst.hOne hd' (by omega)
    (entry_child_level_fits hnum r branch.1 hrowFit)
  have hmid := ht.seq (hu.seq (hv.seq (hg.seq hp)))
  have hpConst := hsc.after hmid.toExecWithin (by decide)
  have hpStage : p.regs stage = j := (hmid.regs_eq (by decide)).trans hsStage
  have hpBottom : p.regs bottom = b := (hmid.regs_eq (by decide)).trans hsBottom
  have hpNode : p.regs node = nodeBase := (hmid.regs_eq (by decide)).trans hsNode
  have hpSide : p.regs side = branch.1.toNat :=
    ((hu.seq (hv.seq (hg.seq hp))).regs_eq (by decide)).trans htSide
  have hpRem : p.regs remainder = branch.2.val :=
    ((hu.seq (hv.seq (hg.seq hp))).regs_eq (by decide)).trans htRem
  obtain ⟨y, hy, hyNode, hyMem⟩ :=
    entry_advance_node_exec p branch.1 hpConst hpStage hpBottom hpSide hpNode hstageFit haddr
  have hy : ExecBounded W L entryAdvanceNode p y _ := ExecBounded.of_execWithin_regOnly (by decide) hy
  have he : ExecBounded W L prepareEntryStage x y (29 * j + 8 * d + 55) :=
    (ha.seq (hs.seq (ht.seq (hu.seq (hv.seq (hg.seq (hp.seq hy))))))).mono (by omega)
  have hpLevel : p.regs level = dest := hp.regs_eq (by decide)
  have hpLower : Block.HoldsList (dest + 6) (entryLoweringWords j r.lowerings) p.mem := by
    rw [List.take_of_length_le hshape.le] at hsLower
    have hgLower : Block.HoldsList (dest + 6) (entryLoweringWords j r.lowerings) g.mem :=
      (hvm.trans (hum.trans htm)).symm ▸ hsLower
    exact holds_list_of_disjoint_frame hgLower hpFrame (Or.inl le_rfl)
  have hyWords : Block.HoldsList dest (entryStageWords j r branch.1) y.mem := by
    rw [hyMem]
    exact hpWord.append hpLower
  refine ⟨y, he, (hy.regs_eq (by decide)).trans hpStage, (hy.regs_eq (by decide)).trans hpRem,
    hyNode, (hy.regs_eq (by decide)).trans hpLevel, hyWords, ?_⟩
  intro addr hout
  have hOutside₁ : Tables.OutsideWords dest 6 addr := by
    unfold Tables.OutsideWords at hout ⊢
    omega
  have hOutside₂ : Tables.OutsideWords (dest + 6) (6 * j) addr := by
    unfold Tables.OutsideWords at hout ⊢
    omega
  rw [hyMem, hpFrame addr hOutside₁]
  exact (congrFun (hvm.trans (hum.trans htm)) addr).trans
    ((hsFrame addr hOutside₂).trans (congrFun ham addr))

private def entryLevelsLoopCost (b depth : ℕ) : ℕ :=
  (40 * (b + depth + 1) + 60) * depth + 2

private theorem entry_levels_loop_exec {W L b d tree modBase dest : ℕ} (x : Data 50)
    (path : DecodedPath) (ν : Fin (2 ^ d)) (hshape : EntryPathShape b d path)
    (hnum : EntryLevelsFit W (b + d)) (hc : EntryLevelConstants x)
    (hb : x.regs bottom = b) (hs : x.regs stage = b + d) (hr : x.regs remainder = ν.val)
    (ht : x.regs node = tree) (hm : x.regs modulusBase = modBase)
    (hl : x.regs level = dest + 6 * entryLevelCount b d)
    (hpath : Block.HoldsList tree path.workspaceWords x.mem)
    (hmod : EntryModuliAt modBase (b + d) x.mem)
    (hvalues : ∀ v ∈ path.workspaceWords, Fits W v)
    (htf : Fits W (tree + nodeWorkspaceWords b d))
    (hmf : Fits W (modBase + b + d)) (hdf : Fits W (dest + 6 * entryLevelCount b d))
    (htBelow : tree + nodeWorkspaceWords b d ≤ L) (hmBelow : modBase + b + d + 1 ≤ L)
    (hdBelow : dest + 6 * entryLevelCount b d ≤ L)
    (hsepT : Tables.DisjointWords dest (6 * entryLevelCount b d) tree (nodeWorkspaceWords b d))
    (hsepM : Tables.DisjointWords dest (6 * entryLevelCount b d) modBase (b + d + 1)) :
    ∃ y, ExecBounded W L (.loop (.lt bottom stage) prepareEntryStage) x y (entryLevelsLoopCost b d) ∧
      y.regs level = dest ∧
      Block.HoldsList dest ((entryBranchLevels b d path ν).flatMap EntryLevel.words) y.mem ∧
      Tables.FrameWords x y dest (6 * entryLevelCount b d) := by
  induction d generalizing x path tree with
  | zero =>
    have hstop : ¬(Cond.lt bottom stage).Holds x := by
      rw [Cond.holds_lt, hb, hs, Nat.add_zero]
      exact lt_irrefl _
    exact ⟨x, ExecBounded.loop_exit hstop, by simpa [entryLevelCount] using hl,
      Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | succ d ih =>
    cases path with
    | terminal _ => exact False.elim hshape
    | node row left right =>
      obtain ⟨hrow, hpivot, hleft, hright⟩ := hshape
      let j := b + d
      let branch := splitTerminalIndex d ν
      let child := if branch.1 then right else left
      let nRow := 9 + 5 * j
      let nChild := nodeWorkspaceWords b d
      let childBase := tree + nRow + (if branch.1 then nChild else 0)
      let stageBase := dest + 6 * entryLevelCount b d
      have htreeLen : nodeWorkspaceWords b (d + 1) = nRow + 2 * nChild := rfl
      have hrowLen : row.words.length = nRow := by rw [DecodedNode.length_words, hrow]
      have hwhole : (DecodedPath.node row left right).workspaceWords =
          row.words ++ left.workspaceWords ++ right.workspaceWords := by
        simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append, List.append_assoc]
      have hnode := hpath
      rw [hwhole] at hnode
      have hsplit := Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp hnode).1
      have hhead : Block.HoldsList tree row.words x.mem := hsplit.1
      have hleftLen : left.workspaceWords.length = nChild := entry_path_shape_words hleft
      have hrightLen : right.workspaceWords.length = nChild := entry_path_shape_words hright
      have hcShape : EntryPathShape b d child := by dsimp only [child]; split <;> assumption
      have hcLen : child.workspaceWords.length = nChild := entry_path_shape_words hcShape
      have hcBase : tree ≤ childBase := by dsimp only [childBase]; omega
      have hcEnd : childBase + nChild ≤ tree + nodeWorkspaceWords b (d + 1) := by
        rw [htreeLen]
        dsimp only [childBase]
        split <;> omega
      have hcHeld : Block.HoldsList childBase child.workspaceWords x.mem := by
        by_cases hb : branch.1
        · have hh := (Block.holdsList_append_iff.mp hnode).2
          rw [List.length_append, hrowLen, hleftLen] at hh
          simpa only [child, childBase, ite_eq_left hb, Nat.add_assoc] using hh
        · simpa only [child, childBase, ite_eq_right hb, Nat.add_zero, hrowLen] using hsplit.2
      have hcFits : ∀ v ∈ child.workspaceWords, Fits W v := by
        intro v hv
        apply hvalues
        rw [hwhole]
        by_cases hb : branch.1
        · exact List.mem_append_right _ (by simpa only [child, ite_eq_left hb] using hv)
        · exact List.mem_append_left _ (List.mem_append_right _
            (by simpa only [child, ite_eq_right hb] using hv))
      have hrowFits : ∀ v ∈ row.words, Fits W v := by
        intro v hv
        apply hvalues
        rw [hwhole]
        exact List.mem_append_left _ (List.mem_append_left _ hv)
      have hdestEnd : stageBase + 6 * (j + 1) = dest + 6 * entryLevelCount b (d + 1) := by
        simp only [stageBase, entryLevelCount, Nat.mul_add, Nat.add_assoc, j]
      have hdestBase : dest ≤ stageBase := Nat.le_add_right _ _
      have hstageSepT : Tables.DisjointWords stageBase (6 * (j + 1)) tree row.words.length := by
        unfold Tables.DisjointWords at hsepT ⊢
        rw [hrowLen]
        rw [htreeLen] at hsepT
        omega
      have hstageSepM : Tables.DisjointWords stageBase (6 * (j + 1)) modBase (j + 2) := by
        unfold Tables.DisjointWords at hsepM ⊢
        omega
      have hrun : (Cond.lt bottom stage).Holds x := by
        rw [Cond.holds_lt, hb, hs]
        omega
      obtain ⟨a, ha, haStage, haRem, haNode, haLevel, haWords, haFrame⟩ :=
        entry_stage_exec (L := L) x row ν hrow hpivot hc hb hs hr ht hm (by rw [hdestEnd]; exact hl)
          hhead hmod hrowFits hnum htf hmf (by rwa [hdestEnd]) htBelow (by omega) (by rwa [hdestEnd]) hstageSepT hstageSepM
      have haChild : Block.HoldsList childBase child.workspaceWords a.mem := by
        apply holds_list_of_disjoint_frame hcHeld haFrame
        rw [hcLen]
        unfold Tables.DisjointWords at hsepT ⊢
        omega
      have haMod : EntryModuliAt modBase j a.mem := by
        intro k hk
        rw [haFrame (modBase + k) ?_, hmod k (by omega)]
        unfold Tables.OutsideWords
        unfold Tables.DisjointWords at hstageSepM
        omega
      have hchildSepT : Tables.DisjointWords dest (6 * entryLevelCount b d) childBase nChild := by
        unfold Tables.DisjointWords at hsepT ⊢
        dsimp only [stageBase] at hdestBase
        omega
      have hchildSepM : Tables.DisjointWords dest (6 * entryLevelCount b d) modBase (j + 1) := by
        unfold Tables.DisjointWords at hsepM ⊢
        dsimp only [stageBase] at hdestBase
        omega
      obtain ⟨y, hy, hyLevel, hyWords, hyFrame⟩ := ih a child branch.2 hcShape
        (hnum.mono (by omega)) (hc.after ha.toExecWithin (by decide)) ((ha.regs_eq (by decide)).trans hb)
        haStage haRem haNode ((ha.regs_eq (by decide)).trans hm) haLevel haChild haMod hcFits
        (htf.of_le hcEnd) (hmf.of_le (by omega)) (hdf.of_le (by omega)) (hcEnd.trans htBelow) (by omega) (by omega) hchildSepT hchildSepM
      have hstageWords : Block.HoldsList stageBase (entryStageWords j row branch.1) y.mem :=
        holds_list_of_disjoint_frame haWords hyFrame (Or.inl le_rfl)
      have hd' : dest + ((entryBranchLevels b d child branch.2).flatMap EntryLevel.words).length =
          stageBase := by rw [entry_levels_words_length, entry_branch_levels_length hcShape]
      have hall : Block.HoldsList dest
          ((entryBranchLevels b (d + 1) (.node row left right) ν).flatMap EntryLevel.words) y.mem := by
        have hh := hyWords.append (hd'.symm ▸ hstageWords)
        simpa only [entryBranchLevels, List.flatMap_append, List.flatMap_cons, List.flatMap_map,
          entryStageWords, entryLoweringWords, Function.comp_def, branch, child, j] using hh
      have hcost : 29 * j + 8 * d + 55 + entryLevelsLoopCost b d + 2 ≤
          entryLevelsLoopCost b (d + 1) := by
        unfold entryLevelsLoopCost
        rw [Nat.mul_succ (40 * (b + (d + 1) + 1) + 60) d]
        have hmul := Nat.mul_le_mul_right d (show 40 * (b + d + 1) + 60 ≤
          40 * (b + (d + 1) + 1) + 60 by omega)
        dsimp only [j]
        omega
      refine ⟨y, (ExecBounded.loop_iter hrun ha hy).mono hcost, hyLevel, hall, ?_⟩
      exact Tables.frame_words_trans
        (Tables.frame_words_of_subrange haFrame hdestBase hdestEnd.le)
        (Tables.frame_words_of_subrange hyFrame le_rfl (by omega))

/-- Polynomial time for the descriptor scan, including setup and the last loop test. -/
def entryLevelsCost (bottom depth : ℕ) : ℕ :=
  11 + entryLevelsLoopCost bottom depth

private theorem entry_levels_setup_exec {W b d tree dest code : ℕ} (x : Data 50)
    (hc : EntryLevelConstants x) (hn : EntryLevelsFit W (b + d))
    (hb : x.regs bottom = b) (ht : x.regs top = b + d) (htree : x.regs treeBase = tree)
    (hl : x.regs levelBase = dest) (ho : x.regs ordinal = code)
    (hf : Fits W (dest + 6 * entryLevelCount b d)) :
    ∃ y, ExecWithin W entryLevelsSetup x y 11 ∧
      y.regs levelEnd = dest + 6 * entryLevelCount b d ∧
      y.regs level = dest + 6 * entryLevelCount b d ∧
      y.regs stage = b + d ∧ y.regs node = tree ∧ y.regs remainder = code ∧ y.mem = x.mem := by
  let s := b + d + b + 1
  let prod := d * s
  let n := entryLevelCount b d
  let words := 6 * n
  let e := dest + words
  have hmul : prod ≤ 2 * (b + d + 1) ^ 2 := calc
    _ ≤ (b + d + 1) * (2 * (b + d + 1)) :=
      Nat.mul_le_mul (by omega) (by dsimp only [s]; omega)
    _ = _ := by ring
  have hf0 : Fits W d := hn.scalar.of_le (by nlinarith only [Nat.zero_le b, Nat.zero_le d])
  have hf1 : Fits W (b + d + b) := hn.scalar.of_le (by
    nlinarith only [Nat.zero_le b, Nat.zero_le d])
  have hf2 : Fits W s := hn.scalar.of_le (by
    dsimp only [s]
    nlinarith only [Nat.zero_le b, Nat.zero_le d])
  have hf3 : Fits W prod := hn.scalar.of_le (hmul.trans (by omega))
  have hdiv : prod / 2 = n := (entry_level_count_closed b d).symm
  have hf4 : Fits W n := hf3.of_le (hdiv ▸ Nat.div_le_self prod 2)
  have hf5 : Fits W words := hf.of_le (by omega)
  have hsub : b + d - b = d := Nat.add_sub_cancel_left _ _
  let y := ((((((((((x.set tmp d).set aux (b + d + b)).set aux s).set tmp prod).set tmp n).set
    tmp words).set levelEnd e).set level e).set stage (b + d)).set node tree).set remainder code
  refine ⟨y, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ha : b + d + b + 1 = s := rfl
  have hp : d * s = prod := rfl
  have hwords : n * 6 = words := Nat.mul_comm _ _
  unfold entryLevelsSetup
  wram_exec [ht, hb, hl, htree, ho, hc.hOne, hc.hTwo, hc.hSix, hsub, ha, hp, hwords,
    hf0, hf1, hf2, hf3, hf4, hf5, hf, hdiv]

/-- Extract the selected branch descriptors below the exclusive address frontier. The tree,
stage modulus table, and descriptor array fit within the supplied endpoints. -/
theorem entry_levels_code_execBounded {W L b d tree modBase dest : ℕ} (x : Data 50)
    (path : DecodedPath) (ν : Fin (2 ^ d)) (hshape : EntryPathShape b d path)
    (hnum : EntryLevelsFit W (b + d)) (hc : EntryLevelConstants x)
    (hb : x.regs 0 = b) (ht : x.regs 1 = b + d) (ho : x.regs 2 = ν.val)
    (htree : x.regs 4 = tree) (hmodBase : x.regs 5 = modBase) (hl : x.regs 6 = dest)
    (hpath : Block.HoldsList tree path.workspaceWords x.mem)
    (hmod : EntryModuliAt modBase (b + d) x.mem)
    (hvalues : ∀ v ∈ path.workspaceWords, Fits W v)
    (htf : Fits W (tree + nodeWorkspaceWords b d))
    (hmf : Fits W (modBase + b + d)) (hdf : Fits W (dest + 6 * entryLevelCount b d))
    (htBelow : tree + nodeWorkspaceWords b d ≤ L) (hmBelow : modBase + b + d + 1 ≤ L)
    (hdBelow : dest + 6 * entryLevelCount b d ≤ L)
    (hsepT : Tables.DisjointWords dest (6 * entryLevelCount b d) tree (nodeWorkspaceWords b d))
    (hsepM : Tables.DisjointWords dest (6 * entryLevelCount b d) modBase (b + d + 1)) :
    ∃ y, ExecBounded W L entryLevelsCode x y (entryLevelsCost b d) ∧
      y.regs 10 = dest + 6 * entryLevelCount b d ∧ y.regs 12 = dest ∧
      Block.HoldsList dest ((entryBranchLevels b d path ν).flatMap EntryLevel.words) y.mem ∧
      Tables.FrameWords x y dest (6 * entryLevelCount b d) ∧
      (∀ i : Fin 50, i.val < 10 ∨ (27 ≤ i.val ∧ i.val ≤ 34) → y.regs i = x.regs i) := by
  obtain ⟨a, ha, haEnd, haLevel, haStage, haNode, haRem, haMem⟩ :=
    entry_levels_setup_exec x hc hnum hb ht htree hl ho hdf
  obtain ⟨y, hy, hyLevel, hyWords, hyFrame⟩ := entry_levels_loop_exec a path ν hshape hnum
    (hc.after ha (by decide)) ((ha.regs_eq (by decide)).trans hb) haStage haRem haNode
    ((ha.regs_eq (by decide)).trans hmodBase) haLevel (haMem.symm ▸ hpath) (haMem.symm ▸ hmod)
    hvalues htf hmf hdf htBelow hmBelow hdBelow hsepT hsepM
  have he : ExecBounded W L entryLevelsCode x y (entryLevelsCost b d) := (ExecBounded.of_execWithin_regOnly (by decide) ha).seq hy
  refine ⟨y, he, (hy.regs_eq (by decide)).trans haEnd, hyLevel, hyWords, ?_, ?_⟩
  · intro p hp
    exact (hyFrame p hp).trans (congrFun haMem p)
  · have hpreserve : ∀ i : Fin 50,
        i.val < 10 ∨ (27 ≤ i.val ∧ i.val ≤ 34) → entryLevelsCode.Preserves i := by decide
    intro i hi
    exact he.regs_eq (hpreserve i hi)

/-- Extract the selected branch descriptors, preserving inputs and memory outside the
descriptor array. -/
theorem entry_levels_code_exec {W b d tree modBase dest : ℕ} (x : Data 50)
    (path : DecodedPath) (ν : Fin (2 ^ d)) (hshape : EntryPathShape b d path)
    (hnum : EntryLevelsFit W (b + d)) (hc : EntryLevelConstants x)
    (hb : x.regs 0 = b) (ht : x.regs 1 = b + d) (ho : x.regs 2 = ν.val)
    (htree : x.regs 4 = tree) (hmodBase : x.regs 5 = modBase) (hl : x.regs 6 = dest)
    (hpath : Block.HoldsList tree path.workspaceWords x.mem)
    (hmod : EntryModuliAt modBase (b + d) x.mem)
    (hvalues : ∀ v ∈ path.workspaceWords, Fits W v)
    (htf : Fits W (tree + nodeWorkspaceWords b d))
    (hmf : Fits W (modBase + b + d)) (hdf : Fits W (dest + 6 * entryLevelCount b d))
    (hsepT : Tables.DisjointWords dest (6 * entryLevelCount b d) tree (nodeWorkspaceWords b d))
    (hsepM : Tables.DisjointWords dest (6 * entryLevelCount b d) modBase (b + d + 1)) :
    ∃ y, ExecWithin W entryLevelsCode x y (entryLevelsCost b d) ∧
      y.regs 10 = dest + 6 * entryLevelCount b d ∧ y.regs 12 = dest ∧
      Block.HoldsList dest ((entryBranchLevels b d path ν).flatMap EntryLevel.words) y.mem ∧
      Tables.FrameWords x y dest (6 * entryLevelCount b d) ∧
      (∀ i : Fin 50, i.val < 10 ∨ (27 ≤ i.val ∧ i.val ≤ 34) → y.regs i = x.regs i) := by
  let L := tree + nodeWorkspaceWords b d + (modBase + b + d + 1) + (dest + 6 * entryLevelCount b d)
  obtain ⟨y, hy, hpost⟩ := entry_levels_code_execBounded (L := L) x path ν hshape hnum hc
    hb ht ho htree hmodBase hl hpath hmod hvalues htf hmf hdf
    (by dsimp [L]; omega) (by dsimp [L]; omega) (by dsimp [L]; omega) hsepT hsepM
  exact ⟨y, hy.toExecWithin, hpost⟩

theorem entry_levels_cost_eq (bottom depth : ℕ) :
    entryLevelsCost bottom depth = (40 * (bottom + depth + 1) + 60) * depth + 13 := by
  unfold entryLevelsCost entryLevelsLoopCost
  omega

private theorem entry_mask_word_fits {W w : ℕ} (hw : w ≤ W) (S : Finset (Fin w)) :
    Fits W (finsetPositionMask S) := by
  have h (xs : List (Fin w)) (acc : ℕ) (ha : Fits W acc) :
      Fits W (xs.foldl (fun mask i => mask ||| (1 <<< i.val)) acc) := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons p ps ih =>
      rw [List.foldl_cons]
      apply ih
      apply Nat.or_lt_two_pow ha
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) (p.isLt.trans_le hw)
  simpa only [finsetPositionMask, positionMask, List.foldl_map] using h S.sort 0 (Nat.two_pow_pos W)

private theorem entry_stage_width_mono : Monotone lagrangeWidth :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ h)) _

private theorem entry_stage_degree_mono : Monotone stageFieldDegree :=
  fun _ _ h => Nat.mul_le_mul_left 4 (Nat.succ_le_succ h)

private theorem entry_decoded_lowering_fits {W j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j)
    (hw : lagrangeWidth (j + 1) ≤ W) (hd : stageFieldDegree (j + 1) ≤ W) :
    ∀ v ∈ (decodedLoweringOfTrace trace k).words, Fits W v := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 : Fits W 1 := (show 1 ≤ W by unfold stageFieldDegree at hd; omega).trans_lt Nat.lt_two_pow_self
  have hc := entry_mask_word_fits hw (trace.current k.castSucc)
  have hn := entry_mask_word_fits hw (trace.current k.succ)
  cases h : trace.choice k with
  | none =>
    simp only [decodedLoweringOfTrace, h, DecodedLowering.words, List.forall_mem_cons]
    exact ⟨h1, hc, hn, h0, h0, fun _ hv => False.elim (List.not_mem_nil hv)⟩
  | some p =>
    obtain ⟨S, x⟩ := p
    have hx : Fits W (nodeIndex (j + 1) x.val) :=
      (stage_word_lt _ _).trans_le (Nat.pow_le_pow_right two_pos hd)
    simp only [decodedLoweringOfTrace, h, DecodedLowering.words, List.forall_mem_cons]
    exact ⟨h0, hc, hn, entry_mask_word_fits hw S, hx, fun _ hv => False.elim (List.not_mem_nil hv)⟩

private theorem entry_decoded_node_fits {W j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count)
    (hw : lagrangeWidth (j + 1) ≤ W) (hd : stageFieldDegree (j + 1) ≤ W) :
    ∀ v ∈ (decodedNodeOfTrace stage ρ).words, Fits W v := by
  rcases hs : stage.childTrace.label ρ with ⟨β, i, lp, rp⟩
  let trace := (stage.expansionTrace.label β).val
  have hw' := (entry_stage_width_mono (Nat.le_succ j)).trans hw
  have hd' := (entry_stage_degree_mono (Nat.le_succ j)).trans hd
  unfold decodedNodeOfTrace
  rw [hs]
  change ∀ v ∈ (⟨j, trace.pivot.val, finsetPositionMask (trace.childAnswerSet false),
    finsetPositionMask (trace.childAnswerSet true), finsetPositionMask (trace.current (Fin.last j)),
    finsetPositionMask (trace.current 0), i.val, nodeIndex j lp.val, nodeIndex j rp.val,
    List.ofFn (decodedLoweringOfTrace trace)⟩ : DecodedNode).words, Fits W v
  simp only [DecodedNode.words, List.forall_mem_append, List.forall_mem_cons]
  have hp : Fits W trace.pivot.val := (trace.pivot.isLt.le.trans hw).trans_lt Nat.lt_two_pow_self
  have hi : Fits W i.val := (i.isLt.le.trans hd).trans_lt Nat.lt_two_pow_self
  have hl : Fits W (nodeIndex j lp.val) :=
    (stage_word_lt _ _).trans_le (Nat.pow_le_pow_right two_pos hd')
  have hr : Fits W (nodeIndex j rp.val) :=
    (stage_word_lt _ _).trans_le (Nat.pow_le_pow_right two_pos hd')
  have hj : Fits W j := (show j ≤ W by unfold stageFieldDegree at hd; omega).trans_lt Nat.lt_two_pow_self
  refine ⟨⟨hj, hp, entry_mask_word_fits hw' _, entry_mask_word_fits hw' _, entry_mask_word_fits hw _,
      entry_mask_word_fits hw _, hi, hl, hr, fun _ hv => False.elim (List.not_mem_nil hv)⟩, ?_⟩
  intro v hv
  obtain ⟨r, hrow, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hrow
  exact entry_decoded_lowering_fits trace k hw hd v hv

/-- Every canonical workspace word fits once the root mask and field-coordinate lengths fit. -/
theorem entry_decoded_path_words_fit {W b : ℕ} (d : ℕ)
    {stages : TruncationStages b d} (trace : TruncationTrace b d stages)
    (hw : lagrangeWidth (b + d) ≤ W) (hd : stageFieldDegree (b + d) ≤ W) :
    ∀ v ∈ (decodedPathOfTrace d trace).workspaceWords, Fits W v := by
  induction d with
  | zero =>
    intro v hv
    exact False.elim (List.not_mem_nil (a := v) hv)
  | succ d ih =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, l, r⟩ := trace
    have hwl : lagrangeWidth (b + d) ≤ W := (entry_stage_width_mono (Nat.le_succ _)).trans hw
    have hdl : stageFieldDegree (b + d) ≤ W := (entry_stage_degree_mono (Nat.le_succ _)).trans hd
    simp only [decodedPathOfTrace, DecodedPath.workspaceWords, DecodedPath.preorderRows,
      List.flatMap_cons, List.flatMap_append, List.forall_mem_append]
    exact ⟨⟨entry_decoded_node_fits stage ρ hw hd, ih l hwl hdl⟩, ih r hwl hdl⟩

end DesignPIR.Lib.SummariesAlt
