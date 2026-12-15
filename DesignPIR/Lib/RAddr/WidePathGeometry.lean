import DesignPIR.Lib.RAddr.WideReadPath
import DesignPIR.Lib.RAddr.WideLoweringStores
import DesignPIR.Lib.RAddr.WideLiftMasks
import DesignPIR.Lib.SummariesAlt.EntryLevels

/-! Emit terminal positions and the two root masks from the split preorder workspace. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries

/-- Reuse the child geometry buffer and ancestry scratch for the two subtrees. -/
def widePathGeometryWorkWords (jStar depth : ℕ) : ℕ :=
  emitPathGeometryWords jStar (depth - 1) + 2 * (depth - 1)

/-- Allowances for emitting each child and writing the parent positions. -/
def widePathGeometryTime (jStar depth : ℕ) : ℕ :=
  let child := depth - 1
  let terminals := 2 ^ child
  200 + 2 * (emitPathGeometryBudget jStar child + 8 * terminals +
    23 * (terminals * lagrangeWidth jStar))

/-- The preorder, output, and scratch intervals are disjoint. Positive depth gives
one wide root followed by two word-sized subtrees. -/
structure WidePathGeometryCall (W L jStar depth : ℕ) (path : DecodedPath) (x : Data 64) : Prop where
  stage : x.regs 51 = jStar
  depth_eq : x.regs 52 = depth
  source_count : x.regs 53 = nodeWorkspaceWords jStar depth
  depth_pos : 0 < depth
  shape : GeometryWorkspace jStar depth path
  child_words : match path with
    | .terminal _ => False
    | .node _ left right => ∀ v ∈ left.workspaceWords ++ right.workspaceWords, Fits W v
  root_pivot : match path with
    | .terminal _ => False
    | .node row _ _ => row.liftedAnswer.testBit row.pivot = true
  source : Block.HoldsList (x.regs 48) (wideRootWorkspaceWords W path) x.mem
  word_width : 4 ≤ W
  child_width : lagrangeWidth (jStar + (depth - 1)) < W
  source_fit : Fits W (x.regs 48 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth)
  geometry_fit : Fits W (x.regs 49 + emitPathGeometryWords jStar depth)
  work_fit : Fits W (x.regs 50 + widePathGeometryWorkWords jStar depth)
  source_bound : x.regs 48 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ L
  geometry_bound : x.regs 49 + emitPathGeometryWords jStar depth ≤ L
  work_bound : x.regs 50 + widePathGeometryWorkWords jStar depth ≤ L
  source_geometry : x.regs 48 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ x.regs 49 ∨
    x.regs 49 + emitPathGeometryWords jStar depth ≤ x.regs 48
  source_work : x.regs 48 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ x.regs 50 ∨
    x.regs 50 + widePathGeometryWorkWords jStar depth ≤ x.regs 48
  geometry_work : x.regs 49 + emitPathGeometryWords jStar depth ≤ x.regs 50 ∨
    x.regs 50 + widePathGeometryWorkWords jStar depth ≤ x.regs 49

/-- The original geometry is emitted with the answer and shared masks split into
physical words. The six caller registers are preserved. -/
structure WidePathGeometryResult (W jStar depth : ℕ) (path : DecodedPath) (x y : Data 64) : Prop where
  answer_low : y.regs 54 = path.answerMask % 2 ^ W
  answer_high : y.regs 55 = path.answerMask / 2 ^ W
  shared_low : y.regs 56 = path.sharedMask % 2 ^ W
  shared_high : y.regs 57 = path.sharedMask / 2 ^ W
  words : Block.HoldsList (x.regs 49) (path.geometryWords jStar) y.mem
  inputs : ∀ r : Fin 64, 48 ≤ r.val → r.val ≤ 53 → y.regs r = x.regs r
  outside : ∀ a,
    (a < x.regs 49 ∨ x.regs 49 + emitPathGeometryWords jStar depth ≤ a) →
    (a < x.regs 50 ∨ x.regs 50 + widePathGeometryWorkWords jStar depth ≤ a) → y.mem a = x.mem a

private def wideGeometryRead (base dst : Fin 64) (off : ℕ) : Code Basis.standard 64 :=
  .seq (.op (.const dst off)) <|
  .seq (.op (.bin .add dst base dst)) (.op (.load dst dst))

private def wideGeometrySetup : Code Basis.standard 64 :=
  .seq (.op (.const 32 1)) <|
  .seq (.op (.const 33 0)) <|
  .seq (.op (.bin .sub 34 52 32)) <|
  .seq (.op (.bin .add 35 51 34)) <|
  .seq (.op (.const 44 5)) <|
  .seq (.op (.bin .mul 44 44 35)) <|
  .seq (.op (.const 47 9)) <|
  .seq (.op (.bin .add 44 44 47)) <|
  .seq (.op (.bin .sub 35 53 44)) <|
  .seq (.op (.bin .shiftRight 35 35 32)) <|
  .seq (.op (.bin .add 44 48 44)) <|
  .seq (.op (.bin .add 47 44 35)) <|
  .seq (.op (.bin .add 36 51 34)) <|
  .seq (.op (.bin .add 36 36 32)) <|
  .seq (.op (.bin .shiftLeft 36 32 36)) <|
  .seq (.op (.bin .sub 36 36 32)) <|
  .seq (.op (.bin .shiftLeft 38 32 34)) <|
  .seq (.op (.bin .add 39 51 32)) <|
  .seq (.op (.bin .shiftLeft 39 32 39)) <|
  .seq (.op (.bin .sub 39 39 32)) <|
  .seq (.op (.bin .mul 40 38 39)) <|
  .seq (.op (.bin .add 41 50 38)) <|
  .seq (.op (.bin .add 43 41 40)) <|
  .seq (.op (.bin .add 42 38 38)) <|
  .seq (.op (.bin .add 42 49 42)) <|
  .op (.bin .add 63 48 53)

private def wideGeometryHeader : Code Basis.standard 64 :=
  .seq (wideGeometryRead 48 37 1) <|
  .seq (wideGeometryRead 48 54 4) <|
  .seq (wideGeometryRead 48 45 5) <|
  .seq (wideGeometryRead 63 55 0) (wideGeometryRead 63 46 1)

private def wideGeometryChildBank : Fin 32 → Fin 64 := Fin.castLE (by decide)

private def wideGeometryChildSetup (right : Bool) : Code Basis.standard 64 :=
  .seq (.op (.copy 0 (if right then 47 else 44))) <|
  .seq (.op (.copy 1 50)) <|
  .seq (.op (.copy 2 43)) <|
  .seq (.op (.copy 3 51)) <|
  .seq (.op (.copy 4 34)) (.op (.copy 7 35))

private def wideGeometryLeafPosition : Code Basis.standard 64 :=
  .seq (.op (.bin .add 9 41 10)) <|
  .seq (.op (.store 9 10)) <|
  .op (.bin .add 10 10 32)

private def wideGeometryLeafSetup (right : Bool) : Code Basis.standard 64 :=
  .seq (wideGeometryRead 48 5 (if right then 3 else 2)) <|
  .seq (.op (.store 50 5)) <|
  .seq (.op (.copy 6 33)) (.op (.copy 10 33))

private def wideGeometryLeaf (right : Bool) : Code Basis.standard 64 :=
  .seq (wideGeometryLeafSetup right) (.loop (.lt 10 39) wideGeometryLeafPosition)

private def wideGeometryChild (right : Bool) : Code Basis.standard 64 :=
  .branch (.eq 34 33) (wideGeometryLeaf right)
    (.seq (wideGeometryChildSetup right) (emitPathGeometryCode.rename wideGeometryChildBank))

private def wideGeometryCopyAnswer : Code Basis.standard 64 :=
  .seq (.seq (.op (.bin .add 9 50 10)) (.op (.load 11 9))) <|
  .seq (.op (.bin .add 9 12 10)) <|
  .seq (.op (.store 9 11)) <|
  .op (.bin .add 10 10 32)

private def wideGeometryCycleBank : Fin 6 → Fin 64 :=
  ![11, 36, 37, 60, 13, 14]

private def wideGeometryCopyPosition : Code Basis.standard 64 :=
  .seq (.seq (.op (.bin .add 9 41 10)) (.op (.load 13 9))) <|
  .seq (cyclePositionCode.rename wideGeometryCycleBank) <|
  .seq (.op (.bin .add 9 12 10)) <|
  .seq (.op (.store 9 11)) (.op (.bin .add 10 10 32))

private def wideGeometryAnswerSetup (right : Bool) : Code Basis.standard 64 :=
  .seq (.op (.const 60 right.toNat)) <|
  .seq (.op (.bin .mul 12 38 60)) <|
  .seq (.op (.bin .add 12 49 12)) (.op (.copy 10 33))

private def wideGeometryPositionSetup : Code Basis.standard 64 :=
  .seq (.op (.bin .mul 12 40 60)) <|
  .seq (.op (.bin .add 12 42 12)) (.op (.copy 10 33))

private def wideGeometryScatter (right : Bool) : Code Basis.standard 64 :=
  .seq (wideGeometryAnswerSetup right) <|
  .seq (.loop (.lt 10 38) wideGeometryCopyAnswer) <|
  .seq wideGeometryPositionSetup (.loop (.lt 10 40) wideGeometryCopyPosition)

private def wideGeometryPairBank : Fin 17 → Fin 64 :=
  ![56, 57, 36, 37, 58, 59, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private def wideGeometryShared : Code Basis.standard 64 :=
  .seq (wideLiftMasksCode.rename wideGeometryPairBank) <|
  .seq (.op (.bin .or 56 56 45)) (.op (.bin .or 57 57 46))

private def wideGeometryVisit (right : Bool) : Code Basis.standard 64 :=
  .seq (wideGeometryChild right) <|
  .seq (.op (.copy (if right then 59 else 58) 6)) (wideGeometryScatter right)

/-- The input bases are r48–r50, followed by terminal stage, depth, and low
preorder word count in r51–r53. Root answer and shared masks return in r54–r57. -/
def emitWidePathGeometryCode : Code Basis.standard 64 :=
  .seq wideGeometrySetup <|
  .seq wideGeometryHeader <|
  .seq (wideGeometryVisit false) <|
  .seq (wideGeometryVisit true) wideGeometryShared

/-- Interface consumed by the direct servers. -/
def WidePathGeometryReady (W L : ℕ) : Prop :=
  ∀ (jStar depth : ℕ) (path : DecodedPath) (x : Data 64),
    WidePathGeometryCall W L jStar depth path x →
      ∃ y, ExecBounded W L emitWidePathGeometryCode x y (widePathGeometryTime jStar depth) ∧
        WidePathGeometryResult W jStar depth path x y

open private decodedNodeOfTrace_pivot decodedNodeOfTrace_liftedAnswer positionFinset_mask_membership
  from DesignPIR.Lib.SummariesAlt.TraceGeometryAgreement

/-- The canonical parser's two child workspaces fit word by word, and the lifted
root mask contains its pivot. -/
theorem widePathGeometryTraceRoot {W jStar d : ℕ}
    {stages : TruncationStages jStar (d + 1)}
    (hvalid : TruncationStages.Valid (d + 1) stages)
    (trace : TruncationTrace jStar (d + 1) stages)
    (hwidth : lagrangeWidth (jStar + d) ≤ W)
    (hfield : stageFieldDegree (jStar + d) ≤ W) :
    let path := decodedPathOfTrace (d + 1) trace
    (match path with
      | .terminal _ => False
      | .node _ l r => ∀ v ∈ l.workspaceWords ++ r.workspaceWords, Fits W v) ∧
    (match path with
      | .terminal _ => False
      | .node row _ _ => row.liftedAnswer.testBit row.pivot = true) := by
  rcases stages with ⟨stage, earlier⟩
  rcases trace with ⟨ρ, left, right⟩
  dsimp only [decodedPathOfTrace]
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact SummariesAlt.entry_decoded_path_words_fit d left hwidth hfield v hv
    · exact SummariesAlt.entry_decoded_path_words_fit d right hwidth hfield v hv
  · rw [decodedNodeOfTrace_pivot stage hvalid.2.1 hvalid.2.2.1 ρ,
      decodedNodeOfTrace_liftedAnswer stage hvalid.2.1 hvalid.2.2.1 ρ,
      positionFinset_mask_membership]
    exact ⟨_, by simp [StageExpansionData.liftedAnswerSet, lagrangeLiftedAnswerSet], rfl⟩

private theorem terminalAnswers_length {jStar d : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar d path) : path.terminalAnswers.length = 2 ^ d := by
  induction d generalizing path with
  | zero =>
    cases path with
    | terminal _ => rfl
    | node _ _ _ => exact False.elim h
  | succ d ih =>
    cases path with
    | terminal _ => exact False.elim h
    | node row left right =>
      obtain ⟨_, _, _, _, _, _, hl, hr⟩ := h
      simp [DecodedPath.terminalAnswers, ih hl, ih hr, pow_succ, Nat.mul_two]

private theorem terminalPositions_length {jStar d : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar d path) :
    (path.terminalPositions jStar).flatten.length = 2 ^ d * lagrangeWidth jStar := by
  have he := h.geometry_length
  rw [DecodedPath.geometryWords, List.length_append, terminalAnswers_length h,
    emitPathGeometryWords] at he
  omega

private theorem flatten_map_map (f : ℕ → ℕ) (rows : List (List ℕ)) :
    (rows.map (List.map f)).flatten = rows.flatten.map f := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private theorem rootGeometryWords (jStar : ℕ) (row : DecodedNode) (l r : DecodedPath) :
    (DecodedPath.node row l r).geometryWords jStar =
      (l.terminalAnswers ++ r.terminalAnswers) ++
        (((l.terminalPositions jStar).flatten.map
          (cyclePosition (lagrangeWidth row.precedingStage) row.pivot 0)) ++
          ((r.terminalPositions jStar).flatten.map
            (cyclePosition (lagrangeWidth row.precedingStage) row.pivot 1))) := by
  simp only [DecodedPath.geometryWords, DecodedPath.terminalAnswers, DecodedPath.terminalPositions,
    List.flatten_append, flatten_map_map]

private theorem terminalPositions_lt {jStar d : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar d path) :
    ∀ p ∈ (path.terminalPositions jStar).flatten, p < lagrangeWidth (jStar + d) := by
  intro p hp
  cases d with
  | zero =>
    cases path with
    | terminal _ =>
      simpa [DecodedPath.terminalPositions] using hp
    | node _ _ _ => exact False.elim h
  | succ d =>
    cases path with
    | terminal _ => exact False.elim h
    | node row left right =>
      obtain ⟨hs, _, _, _, _, _, _, _⟩ := h
      simp only [DecodedPath.terminalPositions, List.flatten_append, flatten_map_map,
        List.mem_append, List.mem_map] at hp
      rw [show jStar + (d + 1) = jStar + d + 1 by omega, lagrangeWidth_successor]
      rcases hp with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;>
        exact hs ▸ Nat.mod_lt _ (by omega)

private theorem sharedPositions_lt {jStar d : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar d path) :
    ∀ p ∈ path.sharedPositions, p < lagrangeWidth (jStar + d) := by
  intro p hp
  cases d with
  | zero =>
    cases path with
    | terminal _ => simp [DecodedPath.sharedPositions] at hp
    | node _ _ _ => exact False.elim h
  | succ d =>
    cases path with
    | terminal _ => exact False.elim h
    | node row left right =>
      obtain ⟨hs, _, _, _, _, _, _, _⟩ := h
      rw [show jStar + (d + 1) = jStar + d + 1 by omega]
      simp only [DecodedPath.sharedPositions, hs, List.mem_append, List.mem_filter, List.mem_range,
        List.mem_map] at hp
      rcases hp with (h | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩
      · exact h.1
      all_goals
        rw [lagrangeWidth_successor]
        exact Nat.mod_lt _ (by omega : 0 < 2 * lagrangeWidth (jStar + d) + 1)

private theorem mask_filter_range {width mask : ℕ} (h : mask < 2 ^ width) :
    positionMask ((List.range width).filter mask.testBit) = mask := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [positionMask_testBit, decide_eq_true_eq, List.mem_filter, List.mem_range]
  by_cases hp : p < width
  · simp [hp]
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
    simp [hp]

private theorem rootSharedMask {jStar d : ℕ} {row : DecodedNode} {l r : DecodedPath}
    (h : GeometryWorkspace jStar (d + 1) (.node row l r))
    (hpivot : row.liftedAnswer.testBit row.pivot = true) :
    liftedPositionMask (lagrangeWidth (jStar + d)) row.pivot l.sharedMask r.sharedMask |||
      row.liftedAnswer = (DecodedPath.node row l r).sharedMask := by
  obtain ⟨hs, _, _, hlift, _, _, hl, hr⟩ := h
  rw [DecodedPath.sharedMask, DecodedPath.sharedMask,
    liftedPositionMask_eq _ _ _ _ (sharedPositions_lt hl) (sharedPositions_lt hr)]
  simp only [List.cons_append, positionMask_cons]

  have hmodel : (DecodedPath.node row l r).sharedMask =
      row.liftedAnswer |||
        positionMask (l.sharedPositions.map (cyclePosition (lagrangeWidth (jStar + d)) row.pivot 0) ++
          r.sharedPositions.map (cyclePosition (lagrangeWidth (jStar + d)) row.pivot 1)) := by
    rw [DecodedPath.sharedMask, DecodedPath.sharedPositions, hs]
    simp only [positionMask_append, mask_filter_range hlift, Nat.or_assoc]
  rw [hmodel]
  apply Nat.eq_of_testBit_eq
  intro a
  simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases ha : row.pivot = a
  · subst a
    simp [hpivot]
  · simp [ha, Bool.or_comm]

private theorem wideGeometryRead_exec {W L : ℕ} (x : Data 64)
    (base dst : Fin 64) (off : ℕ) (hne : base ≠ dst)
    (hf : Fits W (x.regs base + off)) (hL : x.regs base + off < L) :
    ∃ y, ExecBounded W L (wideGeometryRead base dst off) x y 3 ∧
      y.regs dst = x.mem (x.regs base + off) ∧ y.mem = x.mem := by
  let a := x.set dst off
  let b := a.set dst (x.regs base + off)
  let y := b.set dst (x.mem (x.regs base + off))
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const dst off)) x a 1 :=
    ExecBounded.const (hf.of_le (by omega))
  have haBase : a.regs base = x.regs base := Data.set_regs_of_ne hne off
  have haOffset : a.regs dst = off := Data.set_regs_self _ _ _
  have hb : ExecBounded W L (.op (.bin .add dst base dst)) a b 1 := by
    have hfit : Fits W (BinOp.eval .add (a.regs base) (a.regs dst)) := by
      simpa only [BinOp.eval, haBase, haOffset] using hf
    simpa only [b, haBase, haOffset, BinOp.eval] using
      (ExecBounded.bin (L := L) (x := a) (f := .add) (d := dst) (i := base) (j := dst) hfit)
  have hbAddr : b.regs dst = x.regs base + off := Data.set_regs_self _ _ _
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load dst dst)) b y 1 := by
    simpa only [y, hbAddr, b, a, Data.set_mem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (a := dst) (d := dst) (show b.regs dst < L by rwa [hbAddr]))
  exact ⟨y, ha.seq (hb.seq hy), Data.set_regs_self _ _ _, rfl⟩

private theorem wideGeometryAddLoad_exec {W L : ℕ} (x : Data 64)
    (base index addr dest : Fin 64) {p : ℕ} (hp : x.regs base + x.regs index = p)
    (hf : Fits W p) (hL : p < L) :
    ∃ y, ExecBounded W L (.seq (.op (.bin .add addr base index)) (.op (.load dest addr))) x y 2 ∧
      y.regs dest = x.mem p ∧ y.mem = x.mem := by
  let a := x.set addr p
  let y := a.set dest (x.mem p)
  have ha : ExecBounded W L (.op (.bin .add addr base index)) x a 1 := by
    have hfit : Fits W (BinOp.eval .add (x.regs base) (x.regs index)) := by simpa [BinOp.eval, hp] using hf
    simpa only [a, BinOp.eval, hp] using
      (ExecBounded.bin (L := L) (x := x) (f := .add) (d := addr) (i := base) (j := index) hfit)
  have haAddr : a.regs addr = p := Data.set_regs_self _ _ _
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load dest addr)) a y 1 := by
    simpa only [y, a, haAddr, Data.set_mem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := a) (a := addr) (d := dest) (show a.regs addr < L by rwa [haAddr]))
  exact ⟨y, ha.seq hy, Data.set_regs_self _ _ _, rfl⟩

private theorem wideGeometryStoreStep_exec {W L : ℕ} (x : Data 64)
    (base addr value : Fin 64) (hne : addr ≠ value) (hi : addr ≠ 10) (ho : addr ≠ 32)
    {p n v : ℕ} (hp : x.regs base + x.regs 10 = p) (hn : x.regs 10 = n)
    (hv : x.regs value = v) (hone : x.regs 32 = 1)
    (hf : Fits W p) (hL : p < L) (hnext : Fits W (n + 1)) :
    ∃ y, ExecBounded W L
      (.seq (.op (.bin .add addr base 10)) (.seq (.op (.store addr value)) (.op (.bin .add 10 10 32))))
      x y 3 ∧ y.regs 10 = n + 1 ∧ y.mem = Function.update x.mem p v := by
  let a := x.set addr p
  let b := a.write p v
  let y := b.set 10 (n + 1)
  have ha : ExecBounded W L (.op (.bin .add addr base 10)) x a 1 := by
    have hfit : Fits W (BinOp.eval .add (x.regs base) (x.regs 10)) := by simpa [BinOp.eval, hp] using hf
    simpa only [a, BinOp.eval, hp] using
      (ExecBounded.bin (L := L) (x := x) (f := .add) (d := addr) (i := base) (j := 10) hfit)
  have haAddr : a.regs addr = p := Data.set_regs_self _ _ _
  have haValue : a.regs value = v := (Data.set_regs_of_ne hne.symm p).trans hv
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store addr value)) a b 1 := by
    simpa only [b, haAddr, haValue] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := a) (a := addr) (s := value) (show a.regs addr < L by rwa [haAddr]))
  have hbIndex : b.regs 10 = n := (Data.set_regs_of_ne hi.symm p).trans hn
  have hbOne : b.regs 32 = 1 := (Data.set_regs_of_ne ho.symm p).trans hone
  have hy : ExecBounded W L (.op (.bin .add 10 10 32)) b y 1 := by
    have hfit : Fits W (BinOp.eval .add (b.regs 10) (b.regs 32)) := by
      simpa [BinOp.eval, hbIndex, hbOne] using hnext
    simpa only [y, BinOp.eval, hbIndex, hbOne] using
      (ExecBounded.bin (L := L) (x := b) (f := .add) (d := 10) (i := 10) (j := 32) hfit)
  exact ⟨y, ha.seq (hb.seq hy), Data.set_regs_self _ _ _, rfl⟩

private theorem wideGeometryLoop {W L n t base : ℕ} {limit : Fin 64}
    (body : Code Basis.standard 64) (x : Data 64) (valid : Data 64 → Prop) (output : ℕ → ℕ)
    (h0 : x.regs 10 = 0) (hx : valid x) (hcount : ∀ a, valid a → a.regs limit = n)
    (hstep : ∀ a i, valid a → a.regs 10 = i → i < n →
      (∀ p, p < base ∨ base + i ≤ p → a.mem p = x.mem p) →
      ∃ b, ExecBounded W L body a b t ∧ valid b ∧ b.regs 10 = i + 1 ∧
        b.mem = Function.update a.mem (base + i) (output i)) :
    ∃ y, ExecBounded W L (.loop (.lt 10 limit) body) x y (n * (t + 2) + 2) ∧
      valid y ∧ (∀ i < n, y.mem (base + i) = output i) ∧
      (∀ p, p < base ∨ base + n ≤ p → y.mem p = x.mem p) := by
  let P (i : ℕ) (a : Data 64) := valid a ∧
    (∀ k < i, a.mem (base + k) = output k) ∧
    (∀ p, p < base ∨ base + i ≤ p → a.mem p = x.mem p)
  have hinit : P (x.regs 10) x := by
    rw [h0]
    exact ⟨hx, fun _ h => by omega, fun _ _ => rfl⟩
  have hbody (a : Data 64) (ha : P (a.regs 10) a) (hi : a.regs 10 < n) :
      ∃ b, ExecBounded W L body a b t ∧ P (a.regs 10 + 1) b ∧
        b.regs 10 = a.regs 10 + 1 := by
    obtain ⟨b, hb, hbValid, hbi, hbm⟩ := hstep a _ ha.1 rfl hi ha.2.2
    refine ⟨b, hb, ⟨hbValid, ?_, ?_⟩, hbi⟩
    · intro k hk
      by_cases he : k = a.regs 10
      · simp [hbm, he]
      · rw [hbm, Function.update_of_ne (by omega)]
        exact ha.2.1 k (by omega)
    · intro p hp
      rw [hbm, Function.update_of_ne (by omega), ha.2.2 _ (by omega)]
  obtain ⟨y, hy, hpost, _⟩ := TreeMain.execBounded_loop_count P
    (fun _ ha => hcount _ ha.1) hbody (by omega) hinit
  exact ⟨y, by simpa only [h0, Nat.sub_zero] using hy, hpost⟩

private theorem wideGeometryLeafPositions_exec {W L base width : ℕ} (x : Data 64)
    (hbase : x.regs 41 = base) (hwidth : x.regs 39 = width) (h0 : x.regs 10 = 0)
    (h1 : x.regs 32 = 1) (hfit : Fits W (base + width)) (hbound : base + width ≤ L) :
    ∃ y, ExecBounded W L (.loop (.lt 10 39) wideGeometryLeafPosition) x y (width * 5 + 2) ∧
      Block.HoldsList base (List.range width) y.mem ∧
      (∀ p, p < base ∨ base + width ≤ p → y.mem p = x.mem p) := by
  let valid (a : Data 64) := a.regs 41 = base ∧ a.regs 39 = width ∧ a.regs 32 = 1
  obtain ⟨y, hy, _, hvals, hf⟩ :=
    wideGeometryLoop (W := W) (L := L) (base := base) (limit := 39) wideGeometryLeafPosition x valid id
      h0 ⟨hbase, hwidth, h1⟩ (fun _ h => h.2.1) (t := 3) (by
        intro a i ha hai hi _
        obtain ⟨b, hb, hbi, hbm⟩ := wideGeometryStoreStep_exec (L := L) a 41 9 10 (by decide) (by decide)
          (by decide) (p := base + i) (by rw [ha.1, hai]) hai hai ha.2.2 (hfit.of_le (by omega))
          (by omega) (hfit.of_le (by omega))
        change ExecBounded W L wideGeometryLeafPosition a b 3 at hb
        exact ⟨b, hb, ⟨(hb.regs_eq (by decide)).trans ha.1,
          (hb.regs_eq (by decide)).trans ha.2.1, (hb.regs_eq (by decide)).trans ha.2.2⟩, hbi, hbm⟩)
  refine ⟨y, hy, ?_, hf⟩
  intro i
  have hi : i.val < width := by simpa using i.isLt
  change y.mem (base + i.val) = (List.range width)[i.val]
  simpa only [List.getElem_range, id_eq] using hvals i.val hi

private theorem wideGeometryCopyAnswer_exec {W L src dst : ℕ} (x : Data 64) (words : List ℕ)
    (hsrc : x.regs 50 = src) (hdst : x.regs 12 = dst) (hcount : x.regs 38 = words.length)
    (h1 : x.regs 32 = 1) (h0 : x.regs 10 = 0) (hwords : Block.HoldsList src words x.mem)
    (hs : Fits W (src + words.length)) (hd : Fits W (dst + words.length))
    (hsL : src + words.length ≤ L) (hdL : dst + words.length ≤ L)
    (hsep : src + words.length ≤ dst ∨ dst + words.length ≤ src) :
    ∃ y, ExecBounded W L (.loop (.lt 10 38) wideGeometryCopyAnswer) x y (7 * words.length + 2) ∧
      Block.HoldsList dst words y.mem ∧
      (∀ p, p < dst ∨ dst + words.length ≤ p → y.mem p = x.mem p) := by
  let valid (a : Data 64) := a.regs 50 = src ∧ a.regs 12 = dst ∧
    a.regs 38 = words.length ∧ a.regs 32 = 1
  let val (i : ℕ) := words[i]?.getD 0
  obtain ⟨y, hy, _, hvals, hf⟩ :=
    wideGeometryLoop (W := W) (L := L) (base := dst) (limit := 38) wideGeometryCopyAnswer x valid val
      h0 ⟨hsrc, hdst, hcount, h1⟩ (fun _ h => h.2.2.1) (t := 5) (by
        intro a i ⟨haSrc, haDst, haCount, haOne⟩ hai hi ham
        have haMem : a.mem (src + i) = val i := by
          rw [ham (src + i) (by omega)]
          simpa only [val, List.getElem?_eq_getElem hi, Option.getD_some] using hwords.get i hi
        obtain ⟨b, hb, hbValue, hbm⟩ := wideGeometryAddLoad_exec (L := L) a 50 10 9 11
          (p := src + i) (by rw [haSrc, hai]) (hs.of_le (by omega)) (by omega)
        obtain ⟨c, hc, hci, hcm⟩ := wideGeometryStoreStep_exec (L := L) b 12 9 11 (by decide) (by decide)
          (by decide) (p := dst + i) (n := i) (v := val i)
          (by rw [hb.regs_eq (reg := 12) (by decide), hb.regs_eq (reg := 10) (by decide), haDst, hai])
          ((hb.regs_eq (by decide)).trans hai) (hbValue.trans haMem)
          ((hb.regs_eq (by decide)).trans haOne) (hd.of_le (by omega)) (by omega)
          (hd.of_le (by omega))
        have hex : ExecBounded W L wideGeometryCopyAnswer a c 5 := by
          exact hb.seq hc
        refine ⟨c, hex, ⟨(hex.regs_eq (by decide)).trans haSrc, (hex.regs_eq (by decide)).trans haDst,
          (hex.regs_eq (by decide)).trans haCount, (hex.regs_eq (by decide)).trans haOne⟩, hci, ?_⟩
        rwa [hbm] at hcm)
  refine ⟨y, hy.mono (by omega), ?_, hf⟩
  intro i
  change y.mem (dst + i.val) = words[i.val]
  simpa only [val, List.getElem?_eq_getElem i.isLt, Option.getD_some] using hvals i.val i.isLt

private theorem wideGeometryCopyPosition_exec {W L src dst width pivot : ℕ} (x : Data 64)
    (right : Bool) (words : List ℕ)
    (hsrc : x.regs 41 = src) (hdst : x.regs 12 = dst) (hcount : x.regs 40 = words.length)
    (hwidth : x.regs 36 = width) (hpivot : x.regs 37 = pivot) (hside : x.regs 60 = right.toNat)
    (h1 : x.regs 32 = 1) (h0 : x.regs 10 = 0) (hwords : Block.HoldsList src words x.mem)
    (hs : Fits W (src + words.length)) (hd : Fits W (dst + words.length))
    (hsL : src + words.length ≤ L) (hdL : dst + words.length ≤ L)
    (hsep : src + words.length ≤ dst ∨ dst + words.length ≤ src)
    (hmod : Fits W (2 * width + 1))
    (hsum : ∀ p ∈ words, Fits W (pivot + right.toNat * width + p + 1)) :
    ∃ y, ExecBounded W L (.loop (.lt 10 40) wideGeometryCopyPosition) x y (15 * words.length + 2) ∧
      Block.HoldsList dst (words.map (cyclePosition width pivot right.toNat)) y.mem ∧
      (∀ p, p < dst ∨ dst + words.length ≤ p → y.mem p = x.mem p) := by
  let valid (a : Data 64) := a.regs 41 = src ∧ a.regs 12 = dst ∧ a.regs 40 = words.length ∧
    a.regs 36 = width ∧ a.regs 37 = pivot ∧ a.regs 60 = right.toNat ∧ a.regs 32 = 1
  let val (i : ℕ) := words[i]?.getD 0
  let out (i : ℕ) := cyclePosition width pivot right.toNat (val i)
  obtain ⟨y, hy, _, hvals, hf⟩ :=
    wideGeometryLoop (W := W) (L := L) (base := dst) (limit := 40) wideGeometryCopyPosition x valid out
      h0 ⟨hsrc, hdst, hcount, hwidth, hpivot, hside, h1⟩ (fun _ h => h.2.2.1) (t := 13) (by
        intro a i ⟨haSrc, haDst, haCount, haWidth, haPivot, haSide, haOne⟩ hai hi ham
        have haMem : a.mem (src + i) = val i := by
          rw [ham (src + i) (by omega)]
          simpa only [val, List.getElem?_eq_getElem hi, Option.getD_some] using hwords.get i hi
        have hiMem : val i ∈ words := by
          simpa only [val, List.getElem?_eq_getElem hi, Option.getD_some] using List.getElem_mem hi
        obtain ⟨b, hb, hbValue, hbm⟩ := wideGeometryAddLoad_exec (L := L) a 41 10 9 13
          (p := src + i) (by rw [haSrc, hai]) (hs.of_le (by omega)) (by omega)
        have hbValue' := hbValue.trans haMem
        have hbWidth : b.regs 36 = width := (hb.regs_eq (by decide)).trans haWidth
        have hbPivot : b.regs 37 = pivot := (hb.regs_eq (by decide)).trans haPivot
        have hbSide : b.regs 60 = right.toNat := (hb.regs_eq (by decide)).trans haSide
        obtain ⟨c, hc, ⟨hc11, _, _, _, _, hcm⟩, _⟩ := ExecWithin.rename_post
          (by decide : wideGeometryCycleBank.Injective)
          (show ∃ c, ExecWithin W cyclePositionCode (b.comap wideGeometryCycleBank) c 8 ∧ _ from by
            obtain ⟨c, hc, hpost⟩ := cyclePositionCode_exec (b.comap wideGeometryCycleBank)
              (by change Fits W (b.regs 37 + b.regs 60 * b.regs 36 + b.regs 13 + 1)
                  rw [hbPivot, hbSide, hbWidth, hbValue']
                  exact hsum (val i) hiMem)
              (by change Fits W (2 * b.regs 36 + 1); rwa [hbWidth])
            exact ⟨c, hc.within, hpost⟩)
        change c.regs 11 = cyclePosition (b.regs 36) (b.regs 37) (b.regs 60) (b.regs 13) at hc11
        rw [hbWidth, hbPivot, hbSide, hbValue'] at hc11
        change c.mem = b.mem at hcm
        have hcBound : ExecBounded W L (cyclePositionCode.rename wideGeometryCycleBank) b c 8 :=
          ExecBounded.of_execWithin_regOnly (by decide) hc
        have hcDst : c.regs 12 = dst := (hc.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans haDst)
        have hcIndex : c.regs 10 = i := (hc.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans hai)
        have hcOne : c.regs 32 = 1 := (hc.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans haOne)
        obtain ⟨e, he, hei, hem⟩ := wideGeometryStoreStep_exec (L := L) c 12 9 11 (by decide) (by decide)
          (by decide) (p := dst + i) (n := i) (v := out i) (by rw [hcDst, hcIndex]) hcIndex hc11 hcOne
          (hd.of_le (by omega)) (by omega) (hd.of_le (by omega))
        have hex : ExecBounded W L wideGeometryCopyPosition a e 13 := by
          exact hb.seq (hcBound.seq he)
        refine ⟨e, hex, ⟨(hex.regs_eq (by decide)).trans haSrc, (hex.regs_eq (by decide)).trans haDst,
          (hex.regs_eq (by decide)).trans haCount, (hex.regs_eq (by decide)).trans haWidth,
          (hex.regs_eq (by decide)).trans haPivot, (hex.regs_eq (by decide)).trans haSide,
          (hex.regs_eq (by decide)).trans haOne⟩, hei, ?_⟩
        rwa [hcm, hbm] at hem)
  refine ⟨y, hy.mono (by omega), ?_, hf⟩
  intro i
  have hi : i.val < words.length := by simpa using i.isLt
  change y.mem (dst + i.val) = (words.map (cyclePosition width pivot right.toNat))[i.val]
  simpa only [out, val, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map] using
    hvals i.val hi

private theorem wideGeometryWords_succ (jStar d : ℕ) :
    emitPathGeometryWords jStar (d + 1) = 2 * 2 ^ d + 2 * (2 ^ d * lagrangeWidth jStar) := by
  simp only [emitPathGeometryWords, pow_succ]
  ring

private theorem lagrangeWidth_index_le (j : ℕ) : j + 1 ≤ lagrangeWidth j := by
  unfold lagrangeWidth
  have h : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
  omega

private theorem wideGeometryCycleFits {W width : ℕ} (hW : 4 ≤ W) (hwidth : width < W) :
    Fits W (4 * width + 1) := by
  have hPow (w : ℕ) (hw : 4 ≤ w) : 4 * w ≤ 2 ^ w := by
    induction w with
    | zero => omega
    | succ w ih =>
      by_cases h : 4 ≤ w
      · have he := ih h
        rw [pow_succ]
        omega
      · have he : w = 3 := by omega
        subst w
        decide
  exact (show 4 * width + 1 < 4 * W by omega).trans_le (hPow W hW)

private structure WideGeometryRegs (jStar d : ℕ) (x a : Data 64) : Prop where
  one : a.regs 32 = 1
  zero : a.regs 33 = 0
  depth : a.regs 34 = d
  childWords : a.regs 35 = nodeWorkspaceWords jStar d
  width : a.regs 36 = lagrangeWidth (jStar + d)
  terminals : a.regs 38 = 2 ^ d
  leafWidth : a.regs 39 = lagrangeWidth jStar
  positions : a.regs 40 = 2 ^ d * lagrangeWidth jStar
  workPositions : a.regs 41 = x.regs 50 + 2 ^ d
  outPositions : a.regs 42 = x.regs 49 + 2 * 2 ^ d
  ancestry : a.regs 43 = x.regs 50 + emitPathGeometryWords jStar d
  left : a.regs 44 = x.regs 48 + (9 + 5 * (jStar + d))
  right : a.regs 47 = x.regs 48 + (9 + 5 * (jStar + d)) + nodeWorkspaceWords jStar d
  source : a.regs 48 = x.regs 48
  geometry : a.regs 49 = x.regs 49
  work : a.regs 50 = x.regs 50
  stage : a.regs 51 = jStar
  suffix : a.regs 63 = x.regs 48 + nodeWorkspaceWords jStar (d + 1)

private theorem WideGeometryRegs.transport {jStar d : ℕ} {x a b : Data 64}
    (h : WideGeometryRegs jStar d x a)
    (keep : ∀ r ∈ ([32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 63] :
      List (Fin 64)), b.regs r = a.regs r) : WideGeometryRegs jStar d x b := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  constructor <;> rwa [keep _ (by decide)]

set_option maxHeartbeats 1300000 in
private theorem wideGeometrySetup_exec {W L jStar d : ℕ} {path : DecodedPath} (x : Data 64)
    (call : WidePathGeometryCall W L jStar (d + 1) path x) :
    ∃ a, ExecBounded W L wideGeometrySetup x a 26 ∧ WideGeometryRegs jStar d x a ∧
      a.mem = x.mem := by
  let j := jStar + d
  let n := 2 ^ d
  let width := lagrangeWidth j
  let leaf := lagrangeWidth jStar
  let positions := n * leaf
  let header := 9 + 5 * j
  let words := nodeWorkspaceWords jStar d
  have hSource : Fits W (x.regs 48 + (header + 2 * words)) :=
    call.source_fit.of_le (by dsimp [header, words, j, nodeWorkspaceWords]; omega)
  have hHeader : Fits W header := hSource.of_le (by omega)
  have hLeft : Fits W (x.regs 48 + header) := hSource.of_le (by omega)
  have hRight : Fits W (x.regs 48 + header + words) := hSource.of_le (by omega)
  have hSuffix : Fits W (x.regs 48 + nodeWorkspaceWords jStar (d + 1)) := hSource
  have hResidual : Fits W (2 * words) := hSource.of_le (by omega)
  have hWords : Fits W words := hSource.of_le (by omega)
  have hRegSub : x.regs 53 - (5 * j + 9) = 2 * words := by
    rw [call.source_count]
    dsimp [nodeWorkspaceWords, words, j]
    omega
  have hHalf : (2 * words) >>> 1 = words := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hRegSubCount : nodeWorkspaceWords jStar (d + 1) - (5 * (jStar + d) + 9) = 2 * words := by
    simpa only [call.source_count] using hRegSub
  have hCountSub : (nodeWorkspaceWords jStar (d + 1) - (5 * (jStar + d) + 9)) >>> 1 = nodeWorkspaceWords jStar d := by
    rw [← call.source_count]
    change (x.regs 53 - (5 * j + 9)) >>> 1 = words
    rw [hRegSub, hHalf]
  have hWidthW : width < W := by simpa [width, j] using call.child_width
  have hjW : j + 1 < W := (lagrangeWidth_index_le j).trans_lt hWidthW
  have hWpow : Fits W (2 ^ (j + 1)) := Nat.pow_lt_pow_right (by decide) hjW
  have hLeafpow : Fits W (2 ^ (jStar + 1)) := hWpow.of_le
    (Nat.pow_le_pow_right two_pos (by dsimp [j]; omega))
  have hN : Fits W n := hWpow.of_le (Nat.pow_le_pow_right two_pos (by dsimp [j]; omega))
  have hJ : Fits W (j + 1) := hjW.trans Nat.lt_two_pow_self
  have hwidthFit : Fits W width := hWidthW.trans Nat.lt_two_pow_self
  have hLeaf : Fits W leaf := hLeafpow.of_le (Nat.sub_le _ _)
  have hGeo : Fits W (x.regs 49 + (2 * n + 2 * positions)) := by
    simpa only [wideGeometryWords_succ, n, positions, leaf] using call.geometry_fit
  have hWork : Fits W (x.regs 50 + (n + positions)) :=
    call.work_fit.of_le (by
      simp only [widePathGeometryWorkWords, Nat.succ_sub_one, emitPathGeometryWords, n, positions, leaf]
      omega)
  have hf1 : Fits W 1 := hHeader.of_le (by dsimp [header]; omega)
  have hf5 : Fits W 5 := hHeader.of_le (by dsimp [header]; omega)
  have hf9 : Fits W 9 := hHeader.of_le (by dsimp [header]; omega)
  have hd : Fits W d := hJ.of_le (by dsimp [j]; omega)
  have hj : Fits W j := hJ.of_le (by omega)
  have hjStar : Fits W (jStar + 1) := hJ.of_le (by dsimp [j]; omega)
  have hMul : Fits W (5 * j) := hHeader.of_le (by dsimp [header]; omega)
  have hHeader' : Fits W (5 * j + 9) := by simpa only [header, Nat.add_comm 9] using hHeader
  have hLeft' : Fits W (x.regs 48 + (5 * j + 9)) := by simpa only [header, Nat.add_comm 9] using hLeft
  have hRight' : Fits W (x.regs 48 + (5 * j + 9) + words) := by simpa only [header, Nat.add_comm 9] using hRight
  have hPos : Fits W positions := hWork.of_le ((Nat.le_add_left positions n).trans (Nat.le_add_left _ _))
  have hWorkPos : Fits W (x.regs 50 + n) := hWork.of_le (Nat.add_le_add_left (Nat.le_add_right n positions) _)
  have hWorkEnd : Fits W (x.regs 50 + n + positions) := by simpa only [Nat.add_assoc] using hWork
  have hOutN : Fits W (n + n) := hGeo.of_le (by omega)
  have hOutPos : Fits W (x.regs 49 + (n + n)) := hGeo.of_le (by omega)
  have hWidth : 2 ^ (j + 1) - 1 = width := rfl
  have hLeafWidth : 2 ^ (jStar + 1) - 1 = leaf := rfl
  have hShift (k : ℕ) : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hd' : d + 1 - 1 = d := by omega
  obtain ⟨a, ha, haRegs, ham⟩ : ∃ a, Exec W wideGeometrySetup x a 26 ∧
      WideGeometryRegs jStar d x a ∧ a.mem = x.mem := by
    unfold wideGeometrySetup
    wram_exec [call.depth_eq, call.stage, call.source_count, hd', hRegSub, hRegSubCount, hCountSub, hHalf, hShift,
      j, n, hWidth, hLeafWidth, hf1, hf5, hf9, hd, hj, hjStar, hJ, hMul, hHeader', hLeft',
      hRight', hResidual, hWords, hWpow, hLeafpow, hN, hLeaf, hwidthFit, hPos, hWorkPos,
      hWorkEnd, hOutN, hOutPos, hSuffix, header, words, positions]
    refine ⟨?_, rfl⟩
    constructor <;>
      wram_simp [call.depth_eq, call.stage, call.source_count, hd', hShift, hCountSub,
        j, n, hWidth, hLeafWidth, width, leaf, header, words, positions, emitPathGeometryWords, two_mul,
        Nat.add_assoc, Nat.add_comm 9]
  exact ⟨a, ExecBounded.of_execWithin_regOnly (by decide) ha.within, haRegs, ham⟩

private theorem wideGeometryHeader_exec {W L jStar d : ℕ} {path : DecodedPath} {x a : Data 64}
    (call : WidePathGeometryCall W L jStar (d + 1) path x) (h : WideGeometryRegs jStar d x a) :
    ∃ b, ExecBounded W L wideGeometryHeader a b 15 ∧
      b.regs 37 = a.mem (x.regs 48 + 1) ∧ b.regs 54 = a.mem (x.regs 48 + 4) ∧
      b.regs 45 = a.mem (x.regs 48 + 5) ∧
      b.regs 55 = a.mem (x.regs 48 + nodeWorkspaceWords jStar (d + 1)) ∧
      b.regs 46 = a.mem (x.regs 48 + nodeWorkspaceWords jStar (d + 1) + 1) ∧ b.mem = a.mem := by
  let endSource := x.regs 48 + nodeWorkspaceWords jStar (d + 1) + rootMaskSuffixSize jStar (d + 1)
  have hFit (p : ℕ) (hp : p < endSource) : Fits W p := call.source_fit.of_le hp.le
  have hLimit (p : ℕ) (hp : p < endSource) : p < L := hp.trans_le call.source_bound
  have hlow (k : ℕ) (hk : k ≤ 5) : x.regs 48 + k < endSource := by
    dsimp [endSource, nodeWorkspaceWords, rootMaskSuffixSize]
    omega
  have hhigh (k : ℕ) (hk : k ≤ 1) : x.regs 48 + nodeWorkspaceWords jStar (d + 1) + k < endSource := by
    dsimp [endSource, rootMaskSuffixSize]
    omega
  obtain ⟨b, hb, hb37, hbm⟩ := wideGeometryRead_exec (L := L) a 48 37 1 (by decide)
    (by rw [h.source]; exact hFit _ (hlow 1 (by decide))) (by rw [h.source]; exact hLimit _ (hlow 1 (by decide)))
  rw [h.source] at hb37
  have hb48 := (hb.regs_eq (by decide)).trans h.source
  obtain ⟨c, hc, hc54, hcm⟩ := wideGeometryRead_exec (L := L) b 48 54 4 (by decide)
    (by rw [hb48]; exact hFit _ (hlow 4 (by decide))) (by rw [hb48]; exact hLimit _ (hlow 4 (by decide)))
  rw [hb48, hbm] at hc54
  have hc48 := (hc.regs_eq (by decide)).trans hb48
  obtain ⟨e, he, he45, hem⟩ := wideGeometryRead_exec (L := L) c 48 45 5 (by decide)
    (by rw [hc48]; exact hFit _ (hlow 5 (by decide))) (by rw [hc48]; exact hLimit _ (hlow 5 (by decide)))
  rw [hc48, hcm, hbm] at he45
  have he63 := ((hc.seq he).regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans h.suffix)
  obtain ⟨f, hf, hf55, hfm⟩ := wideGeometryRead_exec (L := L) e 63 55 0 (by decide)
    (by rw [he63]; exact hFit _ (hhigh 0 (by decide))) (by rw [he63]; exact hLimit _ (hhigh 0 (by decide)))
  rw [he63, Nat.add_zero, hem, hcm, hbm] at hf55
  have hf63 := (hf.regs_eq (by decide)).trans he63
  obtain ⟨g, hg, hg46, hgm⟩ := wideGeometryRead_exec (L := L) f 63 46 1 (by decide)
    (by rw [hf63]; exact hFit _ (hhigh 1 (by decide))) (by rw [hf63]; exact hLimit _ (hhigh 1 (by decide)))
  rw [hf63, hfm, hem, hcm, hbm] at hg46
  exact ⟨g, hb.seq (hc.seq (he.seq (hf.seq hg))),
    ((hc.seq (he.seq (hf.seq hg))).regs_eq (by decide)).trans hb37,
    ((he.seq (hf.seq hg)).regs_eq (by decide)).trans hc54,
    ((hf.seq hg).regs_eq (by decide)).trans he45,
    (hg.regs_eq (by decide)).trans hf55, hg46, hgm.trans (hfm.trans (hem.trans (hcm.trans hbm)))⟩

private theorem wideGeometryChildSetup_exec {W L : ℕ} (a : Data 64) (right : Bool) :
    ∃ b, ExecBounded W L (wideGeometryChildSetup right) a b 6 ∧
      b.regs 0 = a.regs (if right then 47 else 44) ∧ b.regs 1 = a.regs 50 ∧
      b.regs 2 = a.regs 43 ∧ b.regs 3 = a.regs 51 ∧ b.regs 4 = a.regs 34 ∧
      b.regs 7 = a.regs 35 ∧ b.mem = a.mem := by
  have he : ∃ b, Exec W (wideGeometryChildSetup right) a b 6 ∧
      b.regs 0 = a.regs (if right then 47 else 44) ∧ b.regs 1 = a.regs 50 ∧
      b.regs 2 = a.regs 43 ∧ b.regs 3 = a.regs 51 ∧ b.regs 4 = a.regs 34 ∧
      b.regs 7 = a.regs 35 ∧ b.mem = a.mem := by
    cases right <;> unfold wideGeometryChildSetup <;> wram_exec <;> wram_simp
  obtain ⟨b, hb, hpost⟩ := he
  exact ⟨b, ExecBounded.of_execWithin_regOnly (by cases right <;> decide) hb.within, hpost⟩

private theorem wideGeometryChild_exec {W L jStar d : ℕ} {path child : DecodedPath}
    {x a : Data 64} (call : WidePathGeometryCall W L jStar (d + 1) path x)
    (h : WideGeometryRegs jStar d x a) (right : Bool) (hcShape : GeometryWorkspace jStar d child)
    (hsource : Block.HoldsList (a.regs (if right then 47 else 44)) child.workspaceWords a.mem)
    (hLeaf : a.mem (x.regs 48 + (if right then 3 else 2)) = child.answerMask) :
    ∃ b, ExecBounded W L (wideGeometryChild right) a b
        (emitPathGeometryBudget jStar d + 5 * lagrangeWidth jStar + 12) ∧
      b.regs 6 = child.sharedMask ∧ Block.HoldsList (x.regs 50) (child.geometryWords jStar) b.mem ∧
      ∀ p, p < x.regs 50 ∨ x.regs 50 + widePathGeometryWorkWords jStar (d + 1) ≤ p →
        b.mem p = a.mem p := by
  let src := a.regs (if right then (47 : Fin 64) else 44)
  let work := x.regs 50
  let workspaceEnd := x.regs 48 + nodeWorkspaceWords jStar (d + 1) + rootMaskSuffixSize jStar (d + 1)
  let workEnd := work + widePathGeometryWorkWords jStar (d + 1)
  let anc := work + emitPathGeometryWords jStar d
  have hAncEnd : anc + 2 * d = workEnd := by
    dsimp only [anc, workEnd, widePathGeometryWorkWords]
    rw [Nat.succ_sub_one, Nat.add_assoc]
  have hSrcLow : x.regs 48 ≤ src := by
    cases right with
    | false => simp [src, h.left]
    | true =>
      simpa [src, h.right] using
        (Nat.le_add_right (x.regs 48) (9 + 5 * (jStar + d))).trans (Nat.le_add_right _ (nodeWorkspaceWords jStar d))
  have hSrcHigh : src + nodeWorkspaceWords jStar d ≤ workspaceEnd := by
    cases right <;> simp only [src, Bool.false_eq_true, ↓reduceIte, h.left, h.right] <;>
      dsimp [workspaceEnd, nodeWorkspaceWords, rootMaskSuffixSize] <;> omega
  by_cases hd : d = 0
  · subst d
    have hCond : (Cond.eq (34 : Fin 64) 33).Holds a := by simp [Cond.holds_eq, h.depth, h.zero]
    cases child with
    | node _ _ _ => exact False.elim hcShape
    | terminal answer =>
      have hOff (off : ℕ) (hoff : off ≤ 3) : x.regs 48 + off < workspaceEnd := by
        dsimp [workspaceEnd, nodeWorkspaceWords, rootMaskSuffixSize, src]
        omega
      let off := if right then 3 else 2
      have hoff := hOff off (by dsimp [off]; split <;> omega)
      obtain ⟨b, hb, hb5, hbm⟩ := wideGeometryRead_exec (L := L) a 48 5 off (by decide)
        (by rw [h.source]; exact call.source_fit.of_le hoff.le)
        (by rw [h.source]; exact hoff.trans_le call.source_bound)
      have hb5' : b.regs 5 = answer := by rw [hb5, h.source, hLeaf]; rfl
      have hb50 : b.regs 50 = work := (hb.regs_eq (by cases right <;> decide)).trans h.work
      have hWorkL : work < L := by
        have := call.work_bound
        dsimp [work, widePathGeometryWorkWords, emitPathGeometryWords] at *
        omega
      let c := b.write work answer
      have hc : ExecBounded (B := Basis.standard) W L (.op (.store 50 5)) b c 1 := by
        simpa only [c, hb50, hb5'] using
          (ExecBounded.store (B := Basis.standard) (x := b) (a := 50) (s := 5)
            (show b.regs 50 < L by rwa [hb50]) (w := W))
      let e := c.set 6 0
      have he : ExecBounded (B := Basis.standard) W L (.op (.copy 6 33)) c e 1 := by
        have hc33 := ((hb.seq hc).regs_eq (by cases right <;> decide)).trans h.zero
        simpa only [e, hc33] using
          (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := c) (d := 6) (s := 33))
      let f := e.set 10 0
      have hf : ExecBounded (B := Basis.standard) W L (.op (.copy 10 33)) e f 1 := by
        have he33 := ((hb.seq (hc.seq he)).regs_eq (by cases right <;> decide)).trans h.zero
        simpa only [f, he33] using
          (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := e) (d := 10) (s := 33))
      have hExec : ExecBounded W L (wideGeometryLeafSetup right) a f 6 :=
        hb.seq (hc.seq (he.seq hf))
      have hFit : Fits W (work + 1 + lagrangeWidth jStar) := by
        simpa [work, widePathGeometryWorkWords, emitPathGeometryWords, Nat.add_assoc] using call.work_fit
      have hBound : work + 1 + lagrangeWidth jStar ≤ L := by
        simpa [work, widePathGeometryWorkWords, emitPathGeometryWords, Nat.add_assoc] using call.work_bound
      obtain ⟨g, hg, hgWords, hgf⟩ := wideGeometryLeafPositions_exec (L := L) f
        (base := work + 1) (width := lagrangeWidth jStar)
        ((hExec.regs_eq (by cases right <;> decide)).trans (by simpa [work] using h.workPositions))
        ((hExec.regs_eq (by cases right <;> decide)).trans h.leafWidth) (Data.set_regs_self _ _ _)
        ((hExec.regs_eq (by cases right <;> decide)).trans h.one) hFit hBound
      have hgAnswer : Block.HoldsList work [answer] g.mem := by
        intro i
        have hi : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
        change g.mem (work + i.val) = [answer][i.val]
        rw [hgf _ (Or.inl (by omega))]
        simp [f, e, c, Data.write_mem]
      have hgFrame (p : ℕ) (hp : p < work ∨ workEnd ≤ p) : g.mem p = a.mem p := by
        have hp' : p < work + 1 ∨ work + 1 + lagrangeWidth jStar ≤ p := by
          dsimp [workEnd, widePathGeometryWorkWords, emitPathGeometryWords, work] at *
          omega
        rw [hgf _ hp']
        simpa [f, e, c, Data.write_mem, Function.update_of_ne (show p ≠ work by
          dsimp [workEnd, widePathGeometryWorkWords, emitPathGeometryWords] at hp; omega)] using congrFun hbm p
      have hgShared : g.regs 6 = (DecodedPath.terminal answer).sharedMask := by
        rw [hg.regs_eq (by decide)]
        rfl
      refine ⟨g, ((hExec.seq hg).branch_pos hCond).mono (by unfold emitPathGeometryBudget; simp; omega), hgShared, ?_, hgFrame⟩
      simpa only [DecodedPath.geometryWords, DecodedPath.terminalPositions, DecodedPath.terminalAnswers,
        List.flatten_cons, List.flatten_nil, List.append_nil] using hgAnswer.append hgWords
  · have hCond : ¬ (Cond.eq (34 : Fin 64) 33).Holds a := by simp [Cond.holds_eq, h.depth, h.zero, hd]
    obtain ⟨b, hb, hb0, hb1, hb2, hb3, hb4, hb7, hbm⟩ := wideGeometryChildSetup_exec (W := W) (L := L) a right
    rw [h.work] at hb1
    rw [h.ancestry] at hb2
    rw [h.stage] at hb3
    rw [h.depth] at hb4
    rw [h.childWords] at hb7
    have hbCall : EmitPathGeometryCall W L jStar d child (b.comap wideGeometryChildBank) := by
      refine ⟨hb3, hb4, hb7, by omega, hcShape, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change Block.HoldsList (b.regs 0) child.workspaceWords b.mem
        rwa [hb0, hbm]
      · simpa using call.child_width
      · change Fits W (b.regs 0 + nodeWorkspaceWords jStar d)
        rw [hb0]
        exact call.source_fit.of_le hSrcHigh
      · change Fits W (b.regs 1 + emitPathGeometryWords jStar d)
        rw [hb1]
        exact call.work_fit.of_le (show anc ≤ workEnd by omega)
      · change Fits W (b.regs 2 + 2 * d)
        rw [hb2]
        exact hAncEnd.symm ▸ call.work_fit
      · change b.regs 0 + nodeWorkspaceWords jStar d ≤ L
        rw [hb0]
        exact hSrcHigh.trans call.source_bound
      · change b.regs 1 + emitPathGeometryWords jStar d ≤ L
        rw [hb1]
        exact (show anc ≤ workEnd by omega).trans call.work_bound
      · change b.regs 2 + 2 * d ≤ L
        rw [hb2]
        exact hAncEnd.symm ▸ call.work_bound
      · change b.regs 0 + nodeWorkspaceWords jStar d ≤ b.regs 2 ∨ b.regs 2 + 2 * d ≤ b.regs 0
        rw [hb0, hb2]
        have h : workspaceEnd ≤ work ∨ workEnd ≤ x.regs 48 := call.source_work
        exact h.imp (fun h => by omega) (fun h => by omega)
      · change b.regs 0 + nodeWorkspaceWords jStar d ≤ b.regs 1 ∨ b.regs 1 + emitPathGeometryWords jStar d ≤ b.regs 0
        rw [hb0, hb1]
        have h : workspaceEnd ≤ work ∨ workEnd ≤ x.regs 48 := call.source_work
        exact h.imp (fun h => by omega) (fun h => by omega)
      · change b.regs 1 + emitPathGeometryWords jStar d ≤ b.regs 2 ∨
          b.regs 2 + 2 * d ≤ b.regs 1
        rw [hb1, hb2]
        exact Or.inl le_rfl
    obtain ⟨c, hc, ⟨_, hc6, hcWords, hcf⟩, _⟩ := TreeMain.execBounded_rename_post
      (by decide : wideGeometryChildBank.Injective) (emitPathGeometryCode_execBounded hbCall)
    change c.regs 6 = child.sharedMask at hc6
    change Block.HoldsList (b.regs 1) (child.geometryWords jStar) c.mem at hcWords
    change ∀ p, (p < b.regs 1 ∨ b.regs 1 + emitPathGeometryWords jStar d ≤ p) →
      (p < b.regs 2 ∨ b.regs 2 + 2 * d ≤ p) → c.mem p = b.mem p at hcf
    rw [hb1, hb2] at hcf
    rw [hb1] at hcWords
    refine ⟨c, ((hb.seq hc).branch_neg hCond).mono (by omega), hc6, hcWords, ?_⟩
    intro p hp
    rw [hcf p (by omega) (by omega), hbm]

private def wideGeometryAnswersAt (base d : ℕ) (right : Bool) : ℕ :=
  base + 2 ^ d * right.toNat

private def wideGeometryPositionsAt (base jStar d : ℕ) (right : Bool) : ℕ :=
  base + 2 * 2 ^ d + (2 ^ d * lagrangeWidth jStar) * right.toNat

set_option maxHeartbeats 1300000 in
private theorem wideGeometryScatter_exec {W L jStar d pivot : ℕ} {path child : DecodedPath}
    {x a : Data 64} (call : WidePathGeometryCall W L jStar (d + 1) path x)
    (h : WideGeometryRegs jStar d x a) (right : Bool)
    (hpivot : a.regs 37 = pivot) (hp : pivot < 2 * lagrangeWidth (jStar + d) + 1)
    (hcShape : GeometryWorkspace jStar d child)
    (hsource : Block.HoldsList (x.regs 50) (child.geometryWords jStar) a.mem) :
    ∃ b, ExecBounded W L (wideGeometryScatter right)
        a b (7 * 2 ^ d + 15 * (2 ^ d * lagrangeWidth jStar) + 11) ∧
      Block.HoldsList (wideGeometryAnswersAt (x.regs 49) d right) child.terminalAnswers b.mem ∧
      Block.HoldsList (wideGeometryPositionsAt (x.regs 49) jStar d right)
        ((child.terminalPositions jStar).flatten.map
          (cyclePosition (lagrangeWidth (jStar + d)) pivot right.toNat)) b.mem ∧
      ∀ p, (p < wideGeometryAnswersAt (x.regs 49) d right ∨
          wideGeometryAnswersAt (x.regs 49) d right + 2 ^ d ≤ p) →
        (p < wideGeometryPositionsAt (x.regs 49) jStar d right ∨
          wideGeometryPositionsAt (x.regs 49) jStar d right + 2 ^ d * lagrangeWidth jStar ≤ p) →
        b.mem p = a.mem p := by
  let n := 2 ^ d
  let m := n * lagrangeWidth jStar
  let dst := x.regs 49
  let work := x.regs 50
  let ans := wideGeometryAnswersAt dst d right
  let pos := wideGeometryPositionsAt dst jStar d right
  let geoEnd := dst + emitPathGeometryWords jStar (d + 1)
  let workEnd := work + widePathGeometryWorkWords jStar (d + 1)
  let words := (child.terminalPositions jStar).flatten
  have hA : child.terminalAnswers.length = n := terminalAnswers_length hcShape
  have hP : words.length = m := terminalPositions_length hcShape
  have hNS : n * right.toNat ≤ n := by cases right <;> simp
  have hMS : m * right.toNat ≤ m := by cases right <;> simp
  have hAnsStart : dst ≤ ans := Nat.le_add_right _ _
  have hPosStart : dst ≤ pos := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hAnsPos : ans + n ≤ pos := by
    change dst + n * right.toNat + n ≤ dst + 2 * n + m * right.toNat
    omega
  have hPosEnd : pos + m ≤ geoEnd := by
    rw [show geoEnd = dst + (2 * n + 2 * m) by simp [geoEnd, wideGeometryWords_succ, n, m]]
    change dst + 2 * n + m * right.toNat + m ≤ dst + (2 * n + 2 * m)
    omega
  have hWorkSpace : work + n + m ≤ workEnd := by
    simp only [workEnd, widePathGeometryWorkWords, Nat.succ_sub_one, emitPathGeometryWords, n, m]
    omega
  have hSep : geoEnd ≤ work ∨ workEnd ≤ dst := call.geometry_work
  have hGeoFit : Fits W geoEnd := call.geometry_fit
  have hWorkFit : Fits W workEnd := call.work_fit
  have hGeoBound : geoEnd ≤ L := call.geometry_bound
  have hWorkBound : workEnd ≤ L := call.work_bound
  have hAnsFit : Fits W (ans + n) := hGeoFit.of_le (by omega)
  have hPosFit : Fits W (pos + m) := hGeoFit.of_le hPosEnd
  have hSide : Fits W right.toNat := by
    apply (show Fits W W from Nat.lt_two_pow_self).of_le
    have := call.word_width
    cases right <;> simp
    omega
  have hAnsOff : Fits W (n * right.toNat) := hAnsFit.of_le (by dsimp [ans, wideGeometryAnswersAt, n] at *; omega)
  have hPosOff : Fits W (m * right.toNat) := hPosFit.of_le (by dsimp [pos, wideGeometryPositionsAt, m, n] at *; omega)
  have hAns : Fits W (dst + n * right.toNat) := hAnsFit.of_le (Nat.le_add_right _ _)
  have hPos : Fits W (dst + 2 * n + m * right.toNat) := hPosFit.of_le (Nat.le_add_right _ _)
  obtain ⟨hl, hr⟩ := Block.holdsList_append_iff.mp (show
      Block.HoldsList work (child.terminalAnswers ++ words) a.mem from hsource)
  rw [hA] at hr
  obtain ⟨b, hb, hb12, hb60, hb10, hbm⟩ : ∃ b,
      Exec W (wideGeometryAnswerSetup right) a b 4 ∧ b.regs 12 = ans ∧
      b.regs 60 = right.toNat ∧ b.regs 10 = 0 ∧ b.mem = a.mem := by
    unfold wideGeometryAnswerSetup
    wram_exec [h.terminals, h.geometry, h.zero, n, dst, hSide, hAnsOff, hAns]
    wram_simp [h.terminals, h.geometry, h.zero, wideGeometryAnswersAt, ans, n, dst]
  obtain ⟨c, hc, hcWords, hcf⟩ := wideGeometryCopyAnswer_exec (L := L) b child.terminalAnswers
    ((hb.regs_eq (by cases right <;> decide)).trans h.work) hb12
    ((hb.regs_eq (by cases right <;> decide)).trans (h.terminals.trans hA.symm))
    ((hb.regs_eq (by cases right <;> decide)).trans h.one) hb10 (by rwa [hbm])
    (by rw [hA]; exact hWorkFit.of_le (by omega)) (by rwa [hA])
    (by rw [hA]; omega) (by rw [hA]; omega) (by rw [hA]; omega)
  have hc60 := (hc.regs_eq (by decide)).trans hb60
  rw [hA] at hcf
  have hcH : WideGeometryRegs jStar d x c := h.transport fun i hi =>
    ((hb.within.seq hc.toExecWithin).regs_eq (by
      have hKeep : ∀ r ∈ ([32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 63] :
        List (Fin 64)), (Code.seq (wideGeometryAnswerSetup right)
          (.loop (.lt 10 38) wideGeometryCopyAnswer)).Preserves r := by cases right <;> decide
      exact hKeep i hi))
  obtain ⟨e, he, he12, he10, hem⟩ : ∃ e,
      Exec W wideGeometryPositionSetup c e 3 ∧ e.regs 12 = pos ∧ e.regs 10 = 0 ∧ e.mem = c.mem := by
    unfold wideGeometryPositionSetup
    wram_exec [hcH.positions, hc60, hcH.zero, hcH.outPositions, m, n, dst, hPosOff, hPos]
    wram_simp [hcH.positions, hc60, hcH.zero, hcH.outPositions, wideGeometryPositionsAt, pos, m, n, dst]
  have heWords : Block.HoldsList (work + n) words e.mem :=
    hr.frame fun p hp hq => by
      rw [hP] at hq
      rw [hem, hcf p (by omega), hbm]
  have hWidth : lagrangeWidth (jStar + d) < W := by simpa using call.child_width
  have hCycleFit := wideGeometryCycleFits call.word_width hWidth
  obtain ⟨f, hf, hfWords, hff⟩ := wideGeometryCopyPosition_exec (L := L) e right words
    ((he.regs_eq (by decide)).trans hcH.workPositions) he12
    ((he.regs_eq (by decide)).trans (hcH.positions.trans hP.symm))
    ((he.regs_eq (by decide)).trans hcH.width)
    ((he.regs_eq (by decide)).trans ((hc.regs_eq (by decide)).trans ((hb.regs_eq (by cases right <;> decide)).trans hpivot)))
    ((he.regs_eq (by decide)).trans hc60)
    ((he.regs_eq (by decide)).trans hcH.one) he10 heWords
    (by rw [hP]; exact hWorkFit.of_le (by omega)) (by rwa [hP])
    (by rw [hP]; omega) (by rw [hP]; omega) (by rw [hP]; omega)
    (hCycleFit.of_le (by omega))
    (by
      intro p hp'
      have hv := terminalPositions_lt hcShape p hp'
      have hs : right.toNat * lagrangeWidth (jStar + d) ≤ lagrangeWidth (jStar + d) := by cases right <;> simp
      exact hCycleFit.of_le (by omega))
  rw [hP] at hff
  have hbBound : ExecBounded W L (wideGeometryAnswerSetup right) a b 4 :=
    ExecBounded.of_execWithin_regOnly (by cases right <;> decide) hb.within
  have heBound : ExecBounded W L wideGeometryPositionSetup c e 3 :=
    ExecBounded.of_execWithin_regOnly (by decide) he.within
  refine ⟨f, (hbBound.seq (hc.seq (heBound.seq hf))).mono (by
      rw [hA, hP]
      change 4 + (7 * n + 2 + (3 + (15 * m + 2))) ≤ 7 * n + 15 * m + 11
      omega),
    hcWords.frame (fun p _ hp => by
      rw [hA] at hp
      change p < ans + n at hp
      rw [hff p (Or.inl (show p < pos by omega)), hem]),
    hfWords, ?_⟩
  intro p h1 h2
  rw [hff p h2, hem, hcf p h1, hbm]

private theorem wideGeometryVisit_exec {W L jStar d pivot : ℕ} {path child : DecodedPath}
    {x a : Data 64} (call : WidePathGeometryCall W L jStar (d + 1) path x)
    (h : WideGeometryRegs jStar d x a) (right : Bool)
    (hpivot : a.regs 37 = pivot) (hp : pivot < 2 * lagrangeWidth (jStar + d) + 1)
    (hcShape : GeometryWorkspace jStar d child)
    (hsource : Block.HoldsList (a.regs (if right then 47 else 44)) child.workspaceWords a.mem)
    (hLeaf : a.mem (x.regs 48 + (if right then 3 else 2)) = child.answerMask) :
    ∃ b, ExecBounded W L (wideGeometryVisit right)
        a b (emitPathGeometryBudget jStar d + 5 * lagrangeWidth jStar +
          7 * 2 ^ d + 15 * (2 ^ d * lagrangeWidth jStar) + 24) ∧
      b.regs (if right then 59 else 58) = child.sharedMask ∧
      Block.HoldsList (wideGeometryAnswersAt (x.regs 49) d right) child.terminalAnswers b.mem ∧
      Block.HoldsList (wideGeometryPositionsAt (x.regs 49) jStar d right)
        ((child.terminalPositions jStar).flatten.map
          (cyclePosition (lagrangeWidth (jStar + d)) pivot right.toNat)) b.mem ∧
      ∀ p, (p < wideGeometryAnswersAt (x.regs 49) d right ∨
          wideGeometryAnswersAt (x.regs 49) d right + 2 ^ d ≤ p) →
        (p < wideGeometryPositionsAt (x.regs 49) jStar d right ∨
          wideGeometryPositionsAt (x.regs 49) jStar d right + 2 ^ d * lagrangeWidth jStar ≤ p) →
        (p < x.regs 50 ∨ x.regs 50 + widePathGeometryWorkWords jStar (d + 1) ≤ p) →
        b.mem p = a.mem p := by
  obtain ⟨b, hb, hb6, hWords, hbf⟩ := wideGeometryChild_exec call h right hcShape hsource hLeaf
  let dest : Fin 64 := if right then 59 else 58
  let c := b.set dest (b.regs 6)
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy dest 6)) b c 1 := ExecBounded.copy
  have hcMem : c.mem = b.mem := rfl
  have hRegs : WideGeometryRegs jStar d x c := h.transport fun r hr => (hb.seq hc).regs_eq (by
    have hkeep : ∀ k ∈ ([32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 63] :
        List (Fin 64)), (Code.seq (wideGeometryChild right) (.op (.copy dest 6))).Preserves k := by
      cases right <;> dsimp [dest] <;> decide
    exact hkeep r hr)
  have hcPivot := ((hb.seq hc).regs_eq (reg := 37) (by cases right <;> dsimp [dest] <;> decide)).trans hpivot
  obtain ⟨e, he, heA, heP, hef⟩ := wideGeometryScatter_exec call hRegs right hcPivot hp hcShape
    (by rwa [hcMem])
  refine ⟨e, (hb.seq (hc.seq he)).mono (by omega), ?_, heA, heP, ?_⟩
  · rw [show e.regs dest = c.regs dest from he.regs_eq (by cases right <;> dsimp [dest] <;> decide)]
    exact (Data.set_regs_self _ _ _).trans hb6
  · intro p hp1 hp2 hp3
    rw [hef p hp1 hp2, hcMem, hbf p hp3]

open private geometryWorkspaceWords_node from DesignPIR.Lib.SummariesAlt.EmitPathGeometry

private theorem wideGeometrySource_parts {W L jStar d : ℕ} {row : DecodedNode} {l r : DecodedPath}
    {x : Data 64} (call : WidePathGeometryCall W L jStar (d + 1) (.node row l r) x) :
    Block.HoldsList (x.regs 48) (row.words.map (· % 2 ^ W)) x.mem ∧
    Block.HoldsList (x.regs 48 + (9 + 5 * (jStar + d))) l.workspaceWords x.mem ∧
    Block.HoldsList (x.regs 48 + (9 + 5 * (jStar + d)) + nodeWorkspaceWords jStar d)
      r.workspaceWords x.mem ∧
    Block.HoldsList (x.regs 48 + nodeWorkspaceWords jStar (d + 1))
      (rootMaskSuffixWords W (.node row l r)) x.mem := by
  obtain ⟨_, hrows, _, _, _, _, hl, _⟩ := call.shape
  have hlowLen := call.shape.length_words
  have h := call.source
  unfold wideRootWorkspaceWords at h
  obtain ⟨hm, hhigh⟩ := Block.holdsList_append_iff.mp h
  rw [List.length_map, hlowLen] at hhigh
  rw [geometryWorkspaceWords_node, List.map_append] at hm
  obtain ⟨hhead, htail⟩ := Block.holdsList_append_iff.mp hm
  rw [List.length_map, DecodedNode.length_words, hrows, List.map_append] at htail
  obtain ⟨hleft, hright⟩ := Block.holdsList_append_iff.mp htail
  have hmLeft : l.workspaceWords.map (· % 2 ^ W) = l.workspaceWords := by
    calc
      _ = l.workspaceWords.map id := List.map_congr_left fun v hv =>
        Nat.mod_eq_of_lt (call.child_words _ (List.mem_append_left _ hv))
      _ = _ := List.map_id _
  have hmRight : r.workspaceWords.map (· % 2 ^ W) = r.workspaceWords := by
    calc
      _ = r.workspaceWords.map id := List.map_congr_left fun v hv =>
        Nat.mod_eq_of_lt (call.child_words _ (List.mem_append_right _ hv))
      _ = _ := List.map_id _
  rw [hmLeft] at hleft
  rw [List.length_map, hl.length_words, hmRight] at hright
  exact ⟨hhead, hleft, hright, hhigh⟩

private theorem wideGeometryChildAnswer_lt {W L jStar d : ℕ}
    {row : DecodedNode} {l r : DecodedPath} {x : Data 64}
    (call : WidePathGeometryCall W L jStar (d + 1) (.node row l r) x) :
    Fits W row.leftAnswer ∧ Fits W row.rightAnswer := by
  obtain ⟨_, _, _, _, hl, hr, hlShape, hrShape⟩ := call.shape
  have hW : lagrangeWidth (jStar + d) ≤ W := by have := call.child_width; simpa using this.le
  rw [hl, hr]
  cases d with
  | zero =>
    cases l with
    | node _ _ _ => exact False.elim hlShape
    | terminal a =>
      cases r with
      | node _ _ _ => exact False.elim hrShape
      | terminal b =>
        exact ⟨hlShape.trans_le (Nat.pow_le_pow_right two_pos hW),
          hrShape.trans_le (Nat.pow_le_pow_right two_pos hW)⟩
  | succ d =>
    cases l with
    | terminal _ => exact False.elim hlShape
    | node lrow ll lr =>
      cases r with
      | terminal _ => exact False.elim hrShape
      | node rrow rl rr =>
        change Fits W lrow.finalAnswer ∧ Fits W rrow.finalAnswer
        refine ⟨call.child_words _ (List.mem_append_left _ ?_), call.child_words _ (List.mem_append_right _ ?_)⟩
        · rw [geometryWorkspaceWords_node]
          exact List.mem_append_left _ (by simp [DecodedNode.words])
        · rw [geometryWorkspaceWords_node]
          exact List.mem_append_left _ (by simp [DecodedNode.words])

open private twoWordValue_or from DesignPIR.Lib.RAddr.WideLiftMasks

private theorem wideGeometryShared_exec {W L jStar d : ℕ} {row : DecodedNode} {l r : DecodedPath}
    (a : Data 64) (shape : GeometryWorkspace jStar (d + 1) (.node row l r))
    (hW : 4 ≤ W) (hwidth : lagrangeWidth (jStar + d) < W)
    (hw : a.regs 36 = lagrangeWidth (jStar + d)) (hp : a.regs 37 = row.pivot)
    (hleft : a.regs 58 = l.sharedMask) (hright : a.regs 59 = r.sharedMask)
    (hlo : a.regs 45 = row.liftedAnswer % 2 ^ W) (hhi : a.regs 46 = row.liftedAnswer / 2 ^ W)
    (hpivot : row.liftedAnswer.testBit row.pivot = true) :
    ∃ b, ExecBounded W L wideGeometryShared a b 42 ∧
      b.regs 56 = (DecodedPath.node row l r).sharedMask % 2 ^ W ∧
      b.regs 57 = (DecodedPath.node row l r).sharedMask / 2 ^ W ∧ b.mem = a.mem := by
  have hRootShared := rootSharedMask shape hpivot
  obtain ⟨_, _, hpivotBound, hlift, _, _, hl, hr⟩ := shape
  have hmod : Fits W (2 * lagrangeWidth (jStar + d) + 1) :=
    (wideGeometryCycleFits hW hwidth).of_le (by omega)
  have hpair : 2 * lagrangeWidth (jStar + d) + 1 ≤ 2 * W := by omega
  have hChildLeft : l.sharedMask < 2 ^ lagrangeWidth (jStar + d) :=
    positionMask_lt (sharedPositions_lt hl)
  have hChildRight : r.sharedMask < 2 ^ lagrangeWidth (jStar + d) :=
    positionMask_lt (sharedPositions_lt hr)
  obtain ⟨b, hb, ⟨hbLo, hbHi, hbModel, _, _, _, _, hbm⟩, hbf⟩ :=
    ExecWithin.rename_post (by decide : wideGeometryPairBank.Injective)
      (wideLiftMasksCode_exec (a.comap wideGeometryPairBank)
        (by change Fits W (2 * a.regs 36 + 1); rwa [hw])
        (by change 2 * a.regs 36 + 1 ≤ 2 * W; rwa [hw])
        (by change a.regs 37 < 2 * a.regs 36 + 1; rw [hp, hw, ← lagrangeWidth_successor]; exact hpivotBound)
        (by change a.regs 58 < 2 ^ a.regs 36; rwa [hw, hleft])
        (by change a.regs 59 < 2 ^ a.regs 36; rwa [hw, hright]))
  change Fits W (b.regs 56) at hbLo
  change Fits W (b.regs 57) at hbHi
  change b.mem = a.mem at hbm
  change twoWordValue W (b.regs 56) (b.regs 57) =
    liftedPositionMask (a.regs 36) (a.regs 37) (a.regs 58) (a.regs 59) at hbModel
  rw [hw, hp, hleft, hright] at hbModel
  have hb45 := (hbf 45 (by decide)).trans hlo
  have hb46 := (hbf 46 (by decide)).trans hhi
  have hLiftFit : row.liftedAnswer < 2 ^ (2 * W) := by
    apply hlift.trans_le (Nat.pow_le_pow_right two_pos ?_)
    rw [lagrangeWidth_successor]
    exact hpair
  have hLowFits : Fits W (b.regs 56 ||| b.regs 45) :=
    Nat.or_lt_two_pow hbLo (hb45.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos W))
  have hHighFits : Fits W (b.regs 57 ||| b.regs 46) := by
    apply Nat.or_lt_two_pow hbHi
    rw [hb46, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W), ← pow_add, ← two_mul]
    exact hLiftFit
  have hModel : twoWordValue W (b.regs 56 ||| b.regs 45) (b.regs 57 ||| b.regs 46) =
      (DecodedPath.node row l r).sharedMask := by
    rw [twoWordValue_or, hbModel, hb45, hb46, twoWordValue_split, hRootShared]
  obtain ⟨c, hc, hc56, hc57, hcm⟩ : ∃ c,
      Exec W (.seq (.op (.bin .or 56 56 45)) (.op (.bin .or 57 57 46))) b c 2 ∧
        c.regs 56 = b.regs 56 ||| b.regs 45 ∧ c.regs 57 = b.regs 57 ||| b.regs 46 ∧ c.mem = b.mem := by
    wram_exec [hLowFits, hHighFits]
    wram_simp
  have hcb : ExecBounded W L (.seq (.op (.bin .or 56 56 45)) (.op (.bin .or 57 57 46))) b c 2 :=
    ExecBounded.of_execWithin_regOnly (by decide) hc.within
  have hbb : ExecBounded W L (wideLiftMasksCode.rename wideGeometryPairBank) a b 40 :=
    ExecBounded.of_execWithin_regOnly (by decide) hb
  rw [← hc56, ← hc57] at hModel
  have hcFit : Fits W (c.regs 56) := hc56.symm ▸ hLowFits
  exact ⟨c, hbb.seq hcb, (twoWordValue_low hcFit).symm.trans (congrArg (· % 2 ^ W) hModel),
    (twoWordValue_high hcFit).symm.trans (congrArg (· / 2 ^ W) hModel), hcm.trans hbm⟩

private theorem wideGeometryAnswerInterval (base jStar d : ℕ) (right : Bool) :
    base ≤ wideGeometryAnswersAt base d right ∧
      wideGeometryAnswersAt base d right + 2 ^ d ≤ base + emitPathGeometryWords jStar (d + 1) := by
  cases right <;> rw [wideGeometryWords_succ] <;> simp [wideGeometryAnswersAt] <;> omega

private theorem wideGeometryPositionInterval (base jStar d : ℕ) (right : Bool) :
    base ≤ wideGeometryPositionsAt base jStar d right ∧
      wideGeometryPositionsAt base jStar d right + 2 ^ d * lagrangeWidth jStar ≤
        base + emitPathGeometryWords jStar (d + 1) := by
  cases right <;> rw [wideGeometryWords_succ] <;> simp [wideGeometryPositionsAt] <;> omega

set_option maxHeartbeats 1600000 in
private theorem emitWidePathGeometryNode_bounded {W L jStar d : ℕ} {row : DecodedNode} {l r : DecodedPath}
    (x : Data 64) (call : WidePathGeometryCall W L jStar (d + 1) (.node row l r) x) :
    ∃ y, ExecBounded W L emitWidePathGeometryCode x y (widePathGeometryTime jStar (d + 1)) ∧
      WidePathGeometryResult W jStar (d + 1) (.node row l r) x y := by
  let n := 2 ^ d
  let m := n * lagrangeWidth jStar
  let src := x.regs 48
  let srcEnd := src + nodeWorkspaceWords jStar (d + 1) + rootMaskSuffixSize jStar (d + 1)
  let dst := x.regs 49
  let dstEnd := dst + emitPathGeometryWords jStar (d + 1)
  let work := x.regs 50
  let workEnd := work + widePathGeometryWorkWords jStar (d + 1)
  let leftSrc := src + (9 + 5 * (jStar + d))
  let rightSrc := leftSrc + nodeWorkspaceWords jStar d
  let loPos := dst + 2 * n
  let hdrEnd := src + nodeWorkspaceWords jStar (d + 1)
  let lifted (s : Bool) := cyclePosition (lagrangeWidth (jStar + d)) row.pivot s.toNat
  obtain ⟨hstage, _, hpivotBound, _, hlMask, hrMask, hlShape, hrShape⟩ := call.shape
  obtain ⟨hHead, hLeft, hRight, hHigh⟩ := wideGeometrySource_parts call
  obtain ⟨hLeftFit, hRightFit⟩ := wideGeometryChildAnswer_lt call
  have hWidth : lagrangeWidth (jStar + d) < W := by simpa using call.child_width
  have hPivot : row.pivot < 2 * lagrangeWidth (jStar + d) + 1 := by rwa [← lagrangeWidth_successor]
  have hPivotFit : Fits W row.pivot :=
    (wideGeometryCycleFits call.word_width hWidth).of_le (by omega)
  have hPivotWord : x.mem (src + 1) = row.pivot := by
    simpa [DecodedNode.words, src, Nat.mod_eq_of_lt hPivotFit] using hHead.get 1 (by simp [DecodedNode.words])
  have hLeftWord : x.mem (src + 2) = l.answerMask := by
    have hWord : x.mem (src + 2) = row.leftAnswer % 2 ^ W :=
      hHead.get 2 (by simp [DecodedNode.words])
    rwa [Nat.mod_eq_of_lt hLeftFit, hlMask] at hWord
  have hRightWord : x.mem (src + 3) = r.answerMask := by
    have hWord : x.mem (src + 3) = row.rightAnswer % 2 ^ W :=
      hHead.get 3 (by simp [DecodedNode.words])
    rwa [Nat.mod_eq_of_lt hRightFit, hrMask] at hWord
  have hAnswerLo : x.mem (src + 4) = row.finalAnswer % 2 ^ W := by
    simpa [DecodedNode.words, src] using hHead.get 4 (by simp [DecodedNode.words])
  have hLiftLo : x.mem (src + 5) = row.liftedAnswer % 2 ^ W := by
    simpa [DecodedNode.words, src] using hHead.get 5 (by simp [DecodedNode.words])
  have hAnswerHi : x.mem hdrEnd = row.finalAnswer / 2 ^ W := by
    simpa [rootMaskSuffixWords, hdrEnd, src] using hHigh.get 0 (by simp [rootMaskSuffixWords])
  have hLiftHi : x.mem (hdrEnd + 1) = row.liftedAnswer / 2 ^ W := by
    simpa [rootMaskSuffixWords, hdrEnd, src] using hHigh.get 1 (by simp [rootMaskSuffixWords])
  have hDstEnd : dstEnd = loPos + 2 * m := by
    dsimp only [dstEnd, loPos, n, m]
    rw [wideGeometryWords_succ]
    omega
  have hDstAway (p : ℕ) (hp : p < dst ∨ dstEnd ≤ p) (right : Bool) :
      (p < wideGeometryAnswersAt dst d right ∨ wideGeometryAnswersAt dst d right + n ≤ p) ∧
      (p < wideGeometryPositionsAt dst jStar d right ∨ wideGeometryPositionsAt dst jStar d right + m ≤ p) := by
    obtain ⟨ha, ha'⟩ := wideGeometryAnswerInterval dst jStar d right
    obtain ⟨hb, hb'⟩ := wideGeometryPositionInterval dst jStar d right
    exact ⟨hp.imp (fun h => h.trans_le ha) (fun h => ha'.trans h),
      hp.imp (fun h => h.trans_le hb) (fun h => hb'.trans h)⟩
  obtain ⟨a, ha, haReg, ham⟩ := wideGeometrySetup_exec x call
  obtain ⟨b, hb, hb37, hb54, hb45, hb55, hb46, hbm⟩ := wideGeometryHeader_exec call haReg
  rw [ham, hPivotWord] at hb37
  rw [ham, hAnswerLo] at hb54
  rw [ham, hLiftLo] at hb45
  rw [ham, hAnswerHi] at hb55
  rw [ham, hLiftHi] at hb46
  have hbMem : b.mem = x.mem := hbm.trans ham
  have hbReg := haReg.transport fun i hi => hb.regs_eq (by
    have hkeep : ∀ k ∈ ([32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 63] :
      List (Fin 64)), wideGeometryHeader.Preserves k := by decide
    exact hkeep _ hi)
  obtain ⟨c, hc, hc58, hLA, hLP, hcf⟩ := wideGeometryVisit_exec call hbReg false hb37 hPivot hlShape
    (by simpa only [Bool.false_eq_true, ↓reduceIte, hbReg.left, hbMem] using hLeft)
    (by simpa only [Bool.false_eq_true, ↓reduceIte, hbMem] using hLeftWord)
  have hcReg := hbReg.transport fun i hi => hc.regs_eq (by
    have hkeep : ∀ k ∈ ([32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 63] :
      List (Fin 64)), (wideGeometryVisit false).Preserves k := by decide
    exact hkeep _ hi)
  have cSource (p : ℕ) (hp : src ≤ p) (hp' : p < srcEnd) : c.mem p = x.mem p := by
    have hg : srcEnd ≤ dst ∨ dstEnd ≤ src := call.source_geometry
    have hw : srcEnd ≤ work ∨ workEnd ≤ src := call.source_work
    obtain ⟨h1, h2⟩ := hDstAway p (by omega) false
    rw [hcf p h1 h2 (by omega), hbMem]
  have cRight : Block.HoldsList rightSrc r.workspaceWords c.mem :=
    hRight.frame fun p hp hp' => cSource p (by change rightSrc ≤ p at hp; dsimp [rightSrc, leftSrc] at hp; omega) (by
      rw [hrShape.length_words] at hp'
      dsimp [srcEnd, rightSrc, leftSrc, nodeWorkspaceWords, rootMaskSuffixSize] at *
      omega)
  have hrWord : c.mem (src + 3) = r.answerMask := by
    rw [cSource _ (by omega) (by dsimp [srcEnd, nodeWorkspaceWords, rootMaskSuffixSize]; omega), hRightWord]
  have hcPivot := (hc.regs_eq (by decide)).trans hb37
  obtain ⟨e, he, he59, hRA, hRP, hef⟩ := wideGeometryVisit_exec call hcReg true hcPivot hPivot hrShape
    (by simpa only [↓reduceIte, hcReg.right] using cRight)
    (by simpa using hrWord)
  obtain ⟨y, hy, hy56, hy57, hym⟩ := wideGeometryShared_exec (L := L) e call.shape call.word_width hWidth
    ((he.regs_eq (by decide)).trans hcReg.width)
    ((he.regs_eq (by decide)).trans hcPivot)
    ((he.regs_eq (by decide)).trans hc58) he59
    (((hc.seq he).regs_eq (by decide)).trans hb45)
    (((hc.seq he).regs_eq (by decide)).trans hb46) call.root_pivot
  have hExec : ExecBounded W L emitWidePathGeometryCode x y (widePathGeometryTime jStar (d + 1)) := by
    refine (ha.seq (hb.seq (hc.seq (he.seq hy)))).mono ?_
    simp only [widePathGeometryTime, Nat.succ_sub_one]
    have hw : lagrangeWidth jStar ≤ m :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
    change 26 + (15 + ((emitPathGeometryBudget jStar d + 5 * lagrangeWidth jStar + 7 * n + 15 * m + 24) +
      ((emitPathGeometryBudget jStar d + 5 * lagrangeWidth jStar + 7 * n + 15 * m + 24) + 42))) ≤
        200 + 2 * (emitPathGeometryBudget jStar d + 8 * n + 23 * m)
    omega
  have hInput : ∀ k ∈ ([48, 49, 50, 51, 52, 53] : List (Fin 64)), emitWidePathGeometryCode.Preserves k :=
    by decide
  have hKeep (k : Fin 64) (h₁ : 48 ≤ k.val) (h₂ : k.val ≤ 53) : y.regs k = x.regs k := by
    apply hExec.regs_eq
    apply hInput
    have h : k.val = 48 ∨ k.val = 49 ∨ k.val = 50 ∨ k.val = 51 ∨ k.val = 52 ∨ k.val = 53 := by omega
    rcases h with h | h | h | h | h | h
    · simp [show k = 48 from Fin.ext h]
    · simp [show k = 49 from Fin.ext h]
    · simp [show k = 50 from Fin.ext h]
    · simp [show k = 51 from Fin.ext h]
    · simp [show k = 52 from Fin.ext h]
    · simp [show k = 53 from Fin.ext h]
  have hLA' : Block.HoldsList dst l.terminalAnswers y.mem :=
    (show Block.HoldsList dst l.terminalAnswers c.mem by
      simpa only [wideGeometryAnswersAt, Bool.toNat_false, mul_zero, Nat.add_zero] using hLA).frame
      fun p hp hq => by
        rw [terminalAnswers_length hlShape] at hq
        change p < dst + n at hq
        have hWork : dstEnd ≤ work ∨ workEnd ≤ dst := call.geometry_work
        rw [hym, hef p (Or.inl (by simpa [wideGeometryAnswersAt, dst, n] using hq))
          (Or.inl (by simp only [wideGeometryPositionsAt, Bool.toNat_true, mul_one]; change p < loPos + m; dsimp [loPos]; omega))
          (by omega)]
  have hLP' : Block.HoldsList loPos (((l.terminalPositions jStar).flatten).map (lifted false)) y.mem :=
    (show Block.HoldsList loPos (((l.terminalPositions jStar).flatten).map (lifted false)) c.mem by
      simpa only [wideGeometryPositionsAt, loPos, dst, n, lifted, Bool.toNat_false, mul_zero, Nat.add_zero] using hLP).frame
      fun p hp hq => by
        rw [List.length_map, terminalPositions_length hlShape] at hq
        change p < loPos + m at hq
        have hWork : dstEnd ≤ work ∨ workEnd ≤ dst := call.geometry_work
        have hpDst : dst + 2 * n ≤ p := hp
        rw [hym, hef p (Or.inr (by simpa [wideGeometryAnswersAt, dst, n, two_mul, Nat.add_assoc] using hpDst))
          (Or.inl (by simpa [wideGeometryPositionsAt, loPos, dst, n, m] using hq)) (by omega)]
  have hRA' : Block.HoldsList (dst + n) r.terminalAnswers y.mem := by
    rw [hym]
    simpa [wideGeometryAnswersAt, dst, n] using hRA
  have hRP' : Block.HoldsList (loPos + m) (((r.terminalPositions jStar).flatten).map (lifted true)) y.mem := by
    rw [hym]
    simpa [wideGeometryPositionsAt, loPos, dst, n, m, lifted] using hRP
  have hAnsAll : Block.HoldsList dst (l.terminalAnswers ++ r.terminalAnswers) y.mem :=
    hLA'.append (by rwa [terminalAnswers_length hlShape])
  have hPosAll : Block.HoldsList loPos
      (((l.terminalPositions jStar).flatten).map (lifted false) ++
        ((r.terminalPositions jStar).flatten).map (lifted true)) y.mem :=
    hLP'.append (by rwa [List.length_map, terminalPositions_length hlShape])
  refine ⟨y, hExec, ?_⟩
  refine {
    answer_low := ((hc.seq (he.seq hy)).regs_eq (by decide)).trans hb54
    answer_high := ((hc.seq (he.seq hy)).regs_eq (by decide)).trans hb55
    shared_low := hy56
    shared_high := hy57
    inputs := hKeep
    words := ?_
    outside := ?_ }
  · rw [rootGeometryWords, hstage]
    apply hAnsAll.append
    rw [List.length_append, terminalAnswers_length hlShape, terminalAnswers_length hrShape]
    simpa [loPos, lifted, n, two_mul, Nat.add_assoc] using hPosAll
  · intro p hOut hWork
    obtain ⟨h1, h2⟩ := hDstAway p hOut false
    obtain ⟨h3, h4⟩ := hDstAway p hOut true
    rw [hym, hef p h3 h4 hWork, hcf p h1 h2 hWork, hbMem]

/-- Emit the unchanged geometry and return the two-word root answer and shared masks
within the stated time and address allowances. -/
theorem emitWidePathGeometryCode_bounded {W L jStar depth : ℕ} {path : DecodedPath}
    (x : Data 64) (call : WidePathGeometryCall W L jStar depth path x) :
    ∃ y, ExecBounded W L emitWidePathGeometryCode x y (widePathGeometryTime jStar depth) ∧
      WidePathGeometryResult W jStar depth path x y := by
  cases depth with
  | zero => exact False.elim (Nat.lt_irrefl _ call.depth_pos)
  | succ d =>
    cases path with
    | terminal _ => exact False.elim call.shape
    | node _ _ _ => exact emitWidePathGeometryNode_bounded x call

/-- The concrete wide geometry emitter satisfies the direct-server callback. -/
theorem widePathGeometryReady (W L : ℕ) : WidePathGeometryReady W L :=
  fun _ _ _ x call => emitWidePathGeometryCode_bounded x call

end DesignPIR.Lib.RAddr
