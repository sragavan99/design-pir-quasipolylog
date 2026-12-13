import DesignPIR.Lib.SummariesAlt.TraceGeometryAgreement
import DesignPIR.Lib.Summaries.LiftMasks
import DesignPIR.Lib.Summaries.ReadNodePrefix
import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.ListArray

/-! Emit the terminal-major geometry from a checked preorder workspace. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

private def geometryInitializeRegs : Code Basis.standard 32 :=
  .seq (.op (.const 19 1)) <|
  .seq (.op (.const 20 0)) <|
  .seq (.op (Op.bin .shiftLeft 8 19 4)) <|
  .seq (.op (Op.bin .add 9 3 19)) <|
  .seq (.op (Op.bin .shiftLeft 9 19 9)) <|
  .seq (.op (Op.bin .mul 21 8 9)) <|
  .seq (.op (Op.bin .sub 21 21 19)) <|
  .seq (.op (Op.bin .sub 9 9 19)) <|
  .seq (.op (.const 25 4)) <|
  .seq (.op (Op.bin .add 25 0 25)) <|
  .seq (.op (.copy 6 20)) (.op (.copy 10 20))

private def geometryInitialize : Code Basis.standard 32 :=
  .seq geometryInitializeRegs (.op (.load 5 25))

private def geometryBeginTerminal : Code Basis.standard 32 :=
  .seq (.op (.copy 11 0)) <|
  .seq (.op (.copy 12 7)) <|
  .seq (.op (.copy 13 8)) <|
  .seq (.op (.copy 14 10)) <|
  .seq (.op (.copy 15 21)) <|
  .seq (.op (.copy 16 2)) <|
  .seq (.op (Op.bin .mul 17 10 9)) <|
  .seq (.op (Op.bin .add 17 17 8)) (.op (Op.bin .add 17 1 17))

private def geometryChooseChildRegs : Code Basis.standard 32 :=
  .seq (.op (Op.bin .shiftRight 13 13 19)) <|
  .seq (.op (Op.bin .shiftRight 18 15 19)) <|
  .seq (.op (.const 26 5)) <|
  .seq (.op (Op.bin .mul 25 25 26)) <|
  .seq (.op (.const 26 9)) <|
  .seq (.op (Op.bin .add 25 25 26)) <|
  .seq (.op (Op.bin .sub 12 12 25)) <|
  .seq (.op (Op.bin .shiftRight 12 12 19)) <|
  .seq (.op (Op.bin .add 31 11 25)) <|
  .branch (.lt 14 13) (.op (.copy 22 20))
    (.seq (.op (.copy 22 19)) <|
     .seq (.op (Op.bin .sub 14 14 13)) (.op (Op.bin .add 31 31 12)))

private def geometryChooseChild : Code Basis.standard 32 :=
  .seq (.op (.load 25 11)) geometryChooseChildRegs

private def geometryReadAt (dst offset : Fin 32) : Code Basis.standard 32 :=
  .seq (.op (Op.bin .add offset 11 offset)) (.op (.load dst offset))

private def geometryReadHeader (dst : Fin 32) (offset : ℕ) : Code Basis.standard 32 :=
  .seq (.op (.const 25 offset)) (geometryReadAt dst 25)

private def geometryStoreAncestry (src : Fin 32) : Code Basis.standard 32 :=
  .seq (.op (.store 16 src)) (.op (Op.bin .add 16 16 19))

private def geometryComputeShift : Code Basis.standard 32 :=
  .seq (.op (Op.bin .mul 25 22 18)) <|
  .seq (.op (Op.bin .add 23 23 25)) <|
  .seq (.op (Op.bin .add 23 23 19)) (.op (Op.bin .mod 23 23 15))

private def geometrySaveShift : Code Basis.standard 32 :=
  .seq (geometryReadHeader 23 1) <|
  .seq geometryComputeShift (geometryStoreAncestry 23)

private def geometrySaveLifted : Code Basis.standard 32 :=
  .seq (geometryReadHeader 24 5) (geometryStoreAncestry 24)

private def geometryChildAnswerOffset : Code Basis.standard 32 :=
  .seq (.op (.const 25 2)) (.op (Op.bin .add 25 25 22))

private def geometryAdvanceChild : Code Basis.standard 32 :=
  .seq geometryChildAnswerOffset <|
  .seq (geometryReadAt 30 25) <|
  .seq (.op (.copy 15 18)) (.op (.copy 11 31))

private def geometryDescend : Code Basis.standard 32 :=
  .seq geometryChooseChild <|
  .seq geometrySaveShift <|
  .seq geometrySaveLifted geometryAdvanceChild

private def geometryWriteAnswer : Code Basis.standard 32 :=
  .seq (.op (Op.bin .add 25 1 10)) <|
  .seq (.op (.store 25 30)) (.op (.copy 28 20))

private def geometryWritePosition : Code Basis.standard 32 :=
  .seq (.op (Op.bin .add 25 17 28)) <|
  .seq (.op (.store 25 28)) (.op (Op.bin .add 28 28 19))

private def geometryWiden : Code Basis.standard 32 :=
  .seq (.op (Op.bin .add 15 15 15)) (.op (Op.bin .add 15 15 19))

private def geometryPop : Code Basis.standard 32 :=
  .seq (.op (Op.bin .sub 16 16 19)) <|
  .seq (.op (.load 24 16)) <|
  .seq (.op (Op.bin .sub 16 16 19)) <|
  .seq (.op (.load 23 16)) geometryWiden

private def geometryRotateBank : Fin 7 → Fin 32 := ![22, 15, 27, 23, 25, 29, 30]

private theorem geometryRotateBank_injective : geometryRotateBank.Injective := by decide

private def geometryMapPosition : Code Basis.standard 32 :=
  .seq (.op (Op.bin .add 25 17 28)) <|
  .seq (.op (.load 26 25)) <|
  .seq (.op (Op.bin .add 26 26 23)) <|
  .seq (.op (Op.bin .mod 26 26 15)) <|
  .seq (.op (.store 25 26)) (.op (Op.bin .add 28 28 19))

private def geometryAscend : Code Basis.standard 32 :=
  .seq geometryPop <|
  .seq (rotateMaskCode.rename geometryRotateBank) <|
  .seq (.op (Op.bin .or 27 24 22)) <|
  .seq (.op (.copy 28 20)) (.loop (.lt 28 9) geometryMapPosition)

private def geometryFinishTerminal : Code Basis.standard 32 :=
  .seq (.op (Op.bin .or 6 6 27)) (.op (Op.bin .add 10 10 19))

private def geometryTerminal : Code Basis.standard 32 :=
  .seq geometryBeginTerminal <|
  .seq (.loop (.lt 19 13) geometryDescend) <|
  .seq geometryWriteAnswer <|
  .seq (.loop (.lt 28 9) geometryWritePosition) <|
  .seq (.op (.copy 27 20)) <|
  .seq (.loop (.lt 2 16) geometryAscend) geometryFinishTerminal

/-- Registers `0`, `1`, and `2` contain the decoded preorder, geometry, and ancestry
bases. Registers `3`, `4`, and `7` contain the terminal stage, positive depth, and
preorder word count. On completion, registers `5` and `6` hold the root answer and shared
masks. The geometry starts with the terminal answer masks, followed by the terminal
position rows. Two scratch words per ancestor hold the rotation and lifted mask. -/
def emitPathGeometryCode : Code Basis.standard 32 :=
  .seq geometryInitialize (.loop (.lt 10 8) geometryTerminal)

/-- Geometry word count includes the terminal answer-mask prefix. -/
def emitPathGeometryWords (jStar depth : ℕ) : ℕ :=
  2 ^ depth + 2 ^ depth * lagrangeWidth jStar

/-- Each branch visits its ancestors once in each direction. Each return step updates one
row of terminal positions, whose length depends only on the terminal stage. -/
def emitPathGeometryBudget (jStar depth : ℕ) : ℕ :=
  let width := lagrangeWidth jStar
  15 + 2 ^ depth * (24 + 5 * width + depth * (58 + 8 * width))

private structure GeometryAncestor where
  precedingWidth : ℕ
  pivot : ℕ
  right : Bool
  lifted : ℕ

private def GeometryAncestor.width (a : GeometryAncestor) : ℕ := 2 * a.precedingWidth + 1

private def GeometryAncestor.shift (a : GeometryAncestor) : ℕ :=
  (a.pivot + a.right.toNat * a.precedingWidth + 1) % a.width

private def GeometryAncestor.embed (a : GeometryAncestor) (p : ℕ) : ℕ :=
  (p + a.shift) % a.width

private def GeometryAncestor.liftedPositions (a : GeometryAncestor) : List ℕ :=
  (List.range a.width).filter a.lifted.testBit

private theorem GeometryAncestor.embed_eq (a : GeometryAncestor) :
    a.embed = cyclePosition a.precedingWidth a.pivot a.right.toNat := by
  funext p
  simp only [GeometryAncestor.embed, GeometryAncestor.shift, GeometryAncestor.width, Nat.add_mod_mod,
    cyclePosition]
  congr 1
  omega

private def DecodeAncestor (row : DecodedNode) (side : Bool) : GeometryAncestor :=
  ⟨lagrangeWidth row.precedingStage, row.pivot, side, row.liftedAnswer⟩

private structure GeometryBranch where
  answer : ℕ
  ancestors : List GeometryAncestor

private def GeometryBranch.prepend (a : GeometryAncestor) (b : GeometryBranch) : GeometryBranch :=
  { b with ancestors := a :: b.ancestors }

private def GeometryBranch.embed (b : GeometryBranch) (p : ℕ) : ℕ :=
  b.ancestors.foldr (fun a q => a.embed q) p

private def GeometryBranch.sharedPositions (b : GeometryBranch) : List ℕ :=
  b.ancestors.foldr (fun a ps => a.liftedPositions ++ ps.map a.embed) []

private def geometryBranches : DecodedPath → List GeometryBranch
  | .terminal answer => [⟨answer, []⟩]
  | .node row l r =>
    (geometryBranches l).map (GeometryBranch.prepend (DecodeAncestor row false)) ++
    (geometryBranches r).map (GeometryBranch.prepend (DecodeAncestor row true))

private theorem geometryBranches_nonempty (path : DecodedPath) : geometryBranches path ≠ [] := by
  induction path with
  | terminal => simp [geometryBranches]
  | node row left right ihl ihr => simp [geometryBranches, ihl]

private theorem geometryBranches_answers (path : DecodedPath) :
    (geometryBranches path).map GeometryBranch.answer = path.terminalAnswers := by
  induction path with
  | terminal => rfl
  | node row left right ihl ihr =>
    simp [geometryBranches, DecodedPath.terminalAnswers, List.map_append, List.map_map,
      Function.comp_def, GeometryBranch.prepend, ihl, ihr]

private theorem geometryBranches_positions (jStar : ℕ) (path : DecodedPath) :
    (geometryBranches path).map (fun b => (List.range (lagrangeWidth jStar)).map b.embed) =
      path.terminalPositions jStar := by
  induction path with
  | terminal =>
    change [List.map id (List.range (lagrangeWidth jStar))] = [List.range (lagrangeWidth jStar)]
    rw [List.map_id]
  | node row left right ihl ihr =>
    rw [DecodedPath.terminalPositions, ← ihl, ← ihr]
    simp only [geometryBranches, List.map_append, List.map_map]
    congr 1 <;> apply List.map_congr_left <;> intro b _ <;>
      simp [Function.comp_def, GeometryBranch.embed, GeometryBranch.prepend,
        GeometryAncestor.embed_eq, DecodeAncestor]

private theorem mem_geometryBranches_prepend {branches : List GeometryBranch} (h : branches ≠ [])
    (a : GeometryAncestor) (p : ℕ) :
    p ∈ (branches.map (GeometryBranch.prepend a)).flatMap GeometryBranch.sharedPositions ↔
      p ∈ a.liftedPositions ∨
        p ∈ (branches.flatMap GeometryBranch.sharedPositions).map a.embed := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hp⟩
    change p ∈ a.liftedPositions ++ b.sharedPositions.map a.embed at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl hp
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      exact Or.inr ⟨p', ⟨b, hb, hp'⟩, rfl⟩
  · rintro (hp | ⟨p', ⟨b, hb, hp'⟩, rfl⟩)
    · cases branches with
      | nil => contradiction
      | cons b more =>
        exact ⟨b.prepend a, ⟨b, by simp, rfl⟩, List.mem_append_left _ hp⟩
    · exact ⟨b.prepend a, ⟨b, hb, rfl⟩, List.mem_append_right _ (List.mem_map.mpr ⟨p', hp', rfl⟩)⟩

private theorem mem_geometryBranches_shared (path : DecodedPath) (p : ℕ) :
    p ∈ (geometryBranches path).flatMap GeometryBranch.sharedPositions ↔ p ∈ path.sharedPositions := by
  induction path generalizing p with
  | terminal => simp [geometryBranches, GeometryBranch.sharedPositions, DecodedPath.sharedPositions]
  | node row left right ihl ihr =>
    simp only [geometryBranches, List.flatMap_append, List.mem_append, DecodedPath.sharedPositions,
      mem_geometryBranches_prepend (geometryBranches_nonempty left),
      mem_geometryBranches_prepend (geometryBranches_nonempty right), GeometryAncestor.liftedPositions,
      GeometryAncestor.width, DecodeAncestor, lagrangeWidth_successor, GeometryAncestor.embed_eq,
      Bool.toNat_false, Bool.toNat_true, List.mem_map, ihl, ihr]
    exact ⟨fun h => h.elim Or.inl (fun h => h.elim (Or.inl ∘ Or.inl) Or.inr),
      fun h => h.elim Or.inl (Or.inr ∘ Or.inr)⟩

private theorem positionMask_maskPositions {width mask : ℕ} (h : mask < 2 ^ width) :
    positionMask ((List.range width).filter mask.testBit) = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [positionMask_testBit]
  by_cases hi : i < width
  · simp [List.mem_filter, List.mem_range, hi]
  · have hm : mask.testBit i = false :=
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    simp [List.mem_filter, List.mem_range, hi, hm]

private def GeometryBranch.sharedMask (b : GeometryBranch) : ℕ :=
  b.ancestors.foldr (fun a acc => a.lifted ||| rotateMask a.width acc a.shift) 0

private def geometryAncestorsFit (w : ℕ) : List GeometryAncestor → Prop
  | [] => True
  | a :: more => a.width = w ∧ a.lifted < 2 ^ w ∧ geometryAncestorsFit a.precedingWidth more

private def geometryLeafWidth : List GeometryAncestor → ℕ → ℕ
  | [], root => root
  | a :: as, _ => geometryLeafWidth as a.precedingWidth

private theorem geometryLeafWidth_snoc (as : List GeometryAncestor) (a : GeometryAncestor) (w : ℕ) :
    geometryLeafWidth (as ++ [a]) w = a.precedingWidth := by
  induction as generalizing w with
  | nil => rfl
  | cons b more ih => exact ih b.precedingWidth

private theorem geometryAncestorsFit_snoc {as : List GeometryAncestor} {a : GeometryAncestor} {w : ℕ}
    (h : geometryAncestorsFit w (as ++ [a])) :
    geometryAncestorsFit w as ∧ geometryLeafWidth as w = a.width ∧ a.lifted < 2 ^ a.width := by
  induction as generalizing w with
  | nil =>
    have ha : a.width = w := h.1
    exact ⟨trivial, ha.symm, ha ▸ h.2.1⟩
  | cons b more ih =>
    obtain ⟨hw, hb, h⟩ := h
    obtain ⟨hm, he, ha⟩ := ih h
    exact ⟨⟨hw, hb, hm⟩, he, ha⟩

private theorem geometryBranch_shared_eq (as : List GeometryAncestor) (w : ℕ)
    (h : geometryAncestorsFit w as) :
    GeometryBranch.sharedMask ⟨0, as⟩ = positionMask (GeometryBranch.sharedPositions ⟨0, as⟩) ∧
      ∀ p ∈ GeometryBranch.sharedPositions ⟨0, as⟩, p < w := by
  induction as generalizing w with
  | nil => simp [GeometryBranch.sharedPositions, GeometryBranch.sharedMask, positionMask]
  | cons a as ih =>
    obtain ⟨rfl, hlift, hf⟩ := h
    obtain ⟨ihEq, ihBound⟩ := ih a.precedingWidth hf
    change a.lifted ||| rotateMask a.width (GeometryBranch.sharedMask ⟨0, as⟩) a.shift =
      positionMask (a.liftedPositions ++ (GeometryBranch.sharedPositions ⟨0, as⟩).map a.embed) ∧ _
    have hwidth : 0 < a.width := by simp [GeometryAncestor.width]
    have hshift : a.shift < a.width := Nat.mod_lt _ hwidth
    constructor
    · rw [ihEq, positionMask_append, rotateMask_positionMask _ hshift
        (fun p hp => by have hb := ihBound p hp; simp [GeometryAncestor.width]; omega)]
      rw [GeometryAncestor.liftedPositions, positionMask_maskPositions hlift]
      rfl
    · change ∀ p ∈ a.liftedPositions ++ (GeometryBranch.sharedPositions ⟨0, as⟩).map a.embed, p < a.width
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_range.mp (List.mem_filter.mp hp).1
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        exact Nat.mod_lt _ hwidth

private theorem or_foldr_positionMask (lists : List (List ℕ)) :
    (lists.map positionMask).foldr (· ||| ·) 0 = positionMask lists.flatten := by
  induction lists with
  | nil => rfl
  | cons l more ih => simp [ih, positionMask_append]

private theorem geometryBranches_sharedMask (path : DecodedPath) (w : ℕ)
    (hfit : ∀ b ∈ geometryBranches path, geometryAncestorsFit w b.ancestors) :
    ((geometryBranches path).map GeometryBranch.sharedMask).foldr (· ||| ·) 0 = path.sharedMask := by
  have hmap : (geometryBranches path).map GeometryBranch.sharedMask =
      ((geometryBranches path).map GeometryBranch.sharedPositions).map positionMask := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b hb
    exact (geometryBranch_shared_eq b.ancestors w (hfit b hb)).1
  rw [hmap, or_foldr_positionMask, DecodedPath.sharedMask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [positionMask_testBit, positionMask_testBit]
  apply decide_eq_decide.mpr
  simpa [List.flatMap] using mem_geometryBranches_shared path i

/-- The shape and field bounds needed by the geometry emitter. -/
def GeometryWorkspace (jStar : ℕ) : ℕ → DecodedPath → Prop
  | 0, .terminal a => a < 2 ^ lagrangeWidth jStar
  | depth + 1, .node row left right =>
    row.precedingStage = jStar + depth ∧ row.lowerings.length = jStar + depth ∧
    row.pivot < lagrangeWidth (jStar + depth + 1) ∧
    row.liftedAnswer < 2 ^ lagrangeWidth (jStar + depth + 1) ∧
    row.leftAnswer = left.answerMask ∧ row.rightAnswer = right.answerMask ∧
    GeometryWorkspace jStar depth left ∧ GeometryWorkspace jStar depth right
  | _, _ => False

private theorem geometryWorkspaceWords_node (row : DecodedNode) (left right : DecodedPath) :
    (DecodedPath.node row left right).workspaceWords =
      row.words ++ (left.workspaceWords ++ right.workspaceWords) := by
  simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append]

/-- Every subtree at the same depth occupies the same number of workspace words. -/
theorem GeometryWorkspace.length_words {jStar depth : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) : path.workspaceWords.length = nodeWorkspaceWords jStar depth := by
  induction depth generalizing path with
  | zero => cases path with
    | terminal => rfl
    | node _ _ _ => exact False.elim h
  | succ depth ih => cases path with
    | terminal => exact False.elim h
    | node row left right =>
      obtain ⟨_, hrow, _, _, _, _, hl, hr⟩ := h
      rw [geometryWorkspaceWords_node, List.length_append, List.length_append, DecodedNode.length_words,
        hrow, ih hl, ih hr, nodeWorkspaceWords, two_mul]

private theorem GeometryWorkspace.branches {jStar depth : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) :
    (geometryBranches path).length = 2 ^ depth ∧
      ∀ b ∈ geometryBranches path, b.answer < 2 ^ lagrangeWidth jStar ∧
        b.ancestors.length = depth ∧ geometryAncestorsFit (lagrangeWidth (jStar + depth)) b.ancestors ∧
        geometryLeafWidth b.ancestors (lagrangeWidth (jStar + depth)) = lagrangeWidth jStar := by
  induction depth generalizing path with
  | zero => cases path with
    | terminal a =>
      simp [geometryBranches, geometryAncestorsFit, geometryLeafWidth]
      exact h
    | node => exact False.elim h
  | succ depth ih => cases path with
    | terminal => exact False.elim h
    | node row left right =>
      obtain ⟨hs, _, _, hlift, _, _, hl, hr⟩ := h
      obtain ⟨hlLen, hlB⟩ := ih hl
      obtain ⟨hrLen, hrB⟩ := ih hr
      constructor
      · simp only [geometryBranches, List.length_append, List.length_map, hlLen, hrLen, pow_succ]
        omega
      · intro b hb
        have hwidth : ∀ side, (DecodeAncestor row side).width = lagrangeWidth (jStar + depth + 1) := by
          intro side
          simp [DecodeAncestor, GeometryAncestor.width, hs, lagrangeWidth_successor]
        simp only [geometryBranches, List.mem_append, List.mem_map] at hb
        rcases hb with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · obtain ⟨hbA, hbLen, hbFit, hbW⟩ := hlB b hb
          exact ⟨hbA, congrArg Nat.succ hbLen, ⟨hwidth false, hlift,
            by simpa only [DecodeAncestor, hs] using hbFit⟩,
            by simpa only [GeometryBranch.prepend, geometryLeafWidth, DecodeAncestor, hs] using hbW⟩
        · obtain ⟨hbA, hbLen, hbFit, hbW⟩ := hrB b hb
          exact ⟨hbA, congrArg Nat.succ hbLen, ⟨hwidth true, hlift,
            by simpa only [DecodeAncestor, hs] using hbFit⟩,
            by simpa only [GeometryBranch.prepend, geometryLeafWidth, DecodeAncestor, hs] using hbW⟩

theorem GeometryWorkspace.geometry_length {jStar depth : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) : (path.geometryWords jStar).length =
      emitPathGeometryWords jStar depth := by
  have hlen₁ : path.terminalAnswers.length = 2 ^ depth := by
    rw [← geometryBranches_answers, List.length_map, h.branches.1]
  rw [DecodedPath.geometryWords, List.length_append, hlen₁, ← geometryBranches_positions]
  simp only [emitPathGeometryWords]
  congr 1
  rw [← h.branches.1]
  induction geometryBranches path with
  | nil => simp
  | cons b more ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- The exact packed decoder's canonical tree satisfies all emitter preconditions on its fields. -/
theorem geometryWorkspace_decodedPathOfTrace {jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages)
    (ht : TruncationTrace.Valid depth trace) : GeometryWorkspace jStar depth (decodedPathOfTrace depth trace) := by
  induction depth with
  | zero => exact finsetPositionMask_fits _
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    have hleft := decodedNodeOfTrace_childAnswer stage hvalid.2.1 hvalid.2.2.1 ρ false
    have hright := decodedNodeOfTrace_childAnswer stage hvalid.2.1 hvalid.2.2.1 ρ true
    have hp : (decodedNodeOfTrace stage ρ).pivot < lagrangeWidth (jStar + depth + 1) := by
      unfold decodedNodeOfTrace
      rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
      exact (stage.expansionTrace.label β).val.pivot.isLt
    have hlift : (decodedNodeOfTrace stage ρ).liftedAnswer < 2 ^ lagrangeWidth (jStar + depth + 1) := by
      unfold decodedNodeOfTrace
      rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
      exact finsetPositionMask_fits _
    refine ⟨decodedNodeOfTrace_stage stage ρ, decodedNodeOfTrace_lowering_count stage ρ,
      hp, hlift, ?_, ?_, ih hvalid.2.2.2 left ht.2.2.1, ih hvalid.2.2.2 right ht.2.2.2⟩
    · simpa only [decodedPathOfTrace_answer hvalid.2.2.2 left, ht.1] using (show (decodedNodeOfTrace stage ρ).leftAnswer = _ from hleft)
    · simpa only [decodedPathOfTrace_answer hvalid.2.2.2 right, ht.2.1] using (show (decodedNodeOfTrace stage ρ).rightAnswer = _ from hright)

private theorem lagrangeWidth_add_one_geometry (jStar depth : ℕ) :
    lagrangeWidth (jStar + depth) + 1 = 2 ^ depth * (lagrangeWidth jStar + 1) := by
  have h₀ := Nat.two_pow_pos (jStar + depth + 1)
  have h₁ := Nat.two_pow_pos (jStar + 1)
  unfold lagrangeWidth
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (jStar + depth + 1)),
    Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (jStar + 1)),
    show jStar + depth + 1 = depth + (jStar + 1) by omega, pow_add]

/-- The geometry block uses one word per root position, plus one. -/
theorem emitPathGeometryWords_eq (jStar depth : ℕ) :
    emitPathGeometryWords jStar depth = lagrangeWidth (jStar + depth) + 1 := by
  rw [lagrangeWidth_add_one_geometry]
  simp [emitPathGeometryWords, Nat.mul_add, Nat.add_comm]

/-- Express the preorder workspace word count using the number of terminals. -/
theorem nodeWorkspaceWords_add (jStar depth : ℕ) :
    nodeWorkspaceWords jStar depth + (14 + 5 * (jStar + depth)) = 2 ^ depth * (14 + 5 * jStar) := by
  induction depth with
  | zero => simp [nodeWorkspaceWords]
  | succ depth ih =>
    rw [nodeWorkspaceWords, pow_succ, Nat.mul_comm (2 ^ depth) 2, Nat.mul_assoc, ← ih]
    omega

/-- Each terminal contributes at most `14 + 5*jStar` words to the preorder footprint. -/
theorem nodeWorkspaceWords_le (jStar depth : ℕ) :
    nodeWorkspaceWords jStar depth ≤ 2 ^ depth * (14 + 5 * jStar) := by
  have h := nodeWorkspaceWords_add jStar depth
  omega

private theorem lagrangeWidth_lt_word_geometry {W j : ℕ} (h : lagrangeWidth j < W) :
    Fits W (lagrangeWidth j + 1) :=
  (show lagrangeWidth j + 1 < 2 ^ (lagrangeWidth j + 1) from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right two_pos h)

private theorem geometryInitialize_exec {W L jStar depth : ℕ} (x : Data 32)
    (h3 : x.regs 3 = jStar) (h4 : x.regs 4 = depth)
    (hwidth : lagrangeWidth (jStar + depth) < W)
    (hread : x.regs 0 + 4 < L) (haddr : Fits W (x.regs 0 + 4)) :
    ∃ y, ExecBounded W L geometryInitialize x y 13 ∧
      y.regs 5 = x.mem (x.regs 0 + 4) ∧ y.regs 6 = 0 ∧ y.regs 8 = 2 ^ depth ∧
      y.regs 9 = lagrangeWidth jStar ∧ y.regs 10 = 0 ∧
      y.regs 19 = 1 ∧ y.regs 20 = 0 ∧ y.regs 21 = lagrangeWidth (jStar + depth) ∧
      y.mem = x.mem := by
  let d := 2 ^ depth
  let w := lagrangeWidth jStar
  let top := lagrangeWidth (jStar + depth)
  have htop : Fits W (top + 1) := lagrangeWidth_lt_word_geometry hwidth
  have heq : 2 ^ depth * (w + 1) = top + 1 := (lagrangeWidth_add_one_geometry ..).symm
  have hexp : 2 ^ (jStar + 1) = w + 1 := by
    dsimp only [w, lagrangeWidth]
    have := Nat.two_pow_pos (jStar + 1)
    omega
  have hd : Fits W d := htop.of_le (by rw [← heq]; exact Nat.le_mul_of_pos_right _ (by omega))
  have hw : Fits W (w + 1) := htop.of_le (by rw [← heq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hJ := hw.of_le (show jStar + 1 ≤ w + 1 by rw [← hexp]; exact Nat.lt_two_pow_self.le)
  have h1 := htop.of_le (show 1 ≤ top + 1 by omega)
  have h0 : Fits W 0 := Nat.two_pow_pos _
  have h4' := haddr.of_le (show 4 ≤ x.regs 0 + 4 by omega)
  have hu := htop.of_le (Nat.le_succ top)
  have hs := hw.of_le (Nat.le_succ w)
  obtain ⟨a, ha, h6, h8, h9, h10, h19, h20, h21, h25, hm⟩ :
      ∃ a, ExecWithin W geometryInitializeRegs x a 12 ∧
        a.regs 6 = 0 ∧ a.regs 8 = d ∧ a.regs 9 = w ∧ a.regs 10 = 0 ∧
        a.regs 19 = 1 ∧ a.regs 20 = 0 ∧ a.regs 21 = top ∧
        a.regs 25 = x.regs 0 + 4 ∧ a.mem = x.mem := by
    unfold geometryInitializeRegs
    wram_exec [h3, h4, Nat.shiftLeft_eq, one_mul, hexp, heq]
    wram_simp [h3, h4, Nat.shiftLeft_eq, one_mul, hexp, heq, d]
  let y := a.set 5 (a.mem (a.regs 25))
  have hb : ExecBounded W L (.op (.load 5 25) : Code Basis.standard 32) a y 1 :=
    ExecBounded.load (by rwa [h25])
  refine ⟨y, (ExecBounded.of_execWithin_regOnly (by decide) ha).seq hb, ?_⟩
  wram_simp [y, h6, h8, h9, h10, h19, h20, h21, h25, hm, d, w, top]

private theorem geometryWritePosition_exec {W L base i : ℕ} (x : Data 32)
    (hbase : x.regs 17 = base) (hi : x.regs 28 = i) (hone : x.regs 19 = 1)
    (haddr : Fits W (base + i)) (hbound : base + i < L) (hnext : Fits W (i + 1)) :
    ∃ y, ExecBounded W L geometryWritePosition x y 3 ∧ y.regs 28 = i + 1 ∧
      y.mem = Function.update x.mem (base + i) i := by
  let a := x.set 25 (base + i)
  let b := a.write (base + i) i
  let y := b.set 28 (i + 1)
  have ha : ExecBounded W L (.op (Op.bin .add 25 17 28) : Code Basis.standard 32) x a 1 := by
    have hf : Fits W (BinOp.add.eval (x.regs 17) (x.regs 28)) := by
      simpa only [BinOp.eval, hbase, hi] using haddr
    simpa only [a, BinOp.eval, hbase, hi] using
      (ExecBounded.bin (L := L) (x := x) (f := .add) (d := 25) (i := 17) (j := 28) hf)
  have hb : ExecBounded W L (.op (.store 25 28) : Code Basis.standard 32) a b 1 := by
    have hab : a.regs 25 < L := by wram_simp [a, hbound]
    simpa [a, b, Data.set_regs, hi] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := a) (a := 25) (s := 28) hab)
  have hbi : b.regs 28 = i := by wram_simp [a, b, hi]
  have hb1 : b.regs 19 = 1 := by wram_simp [a, b, hone]
  have hc : ExecBounded W L (.op (Op.bin .add 28 28 19) : Code Basis.standard 32) b y 1 := by
    have hf : Fits W (BinOp.add.eval (b.regs 28) (b.regs 19)) := by
      simpa only [BinOp.eval, hbi, hb1] using hnext
    simpa only [y, BinOp.eval, hbi, hb1] using
      (ExecBounded.bin (L := L) (x := b) (f := .add) (d := 28) (i := 28) (j := 19) hf)
  exact ⟨y, ha.seq (hb.seq hc), Data.set_regs_self _ _ _, rfl⟩

private structure GeometryRowPrefix (initial : Data 32) (base width i : ℕ) (value : ℕ → ℕ)
    (x : Data 32) : Prop where
  cursor : x.regs 28 = i
  baseReg : x.regs 17 = base
  widthReg : x.regs 9 = width
  one : x.regs 19 = 1
  values : ∀ p < i, x.mem (base + p) = value p
  frame : ∀ a, a < base ∨ base + i ≤ a → x.mem a = initial.mem a

private theorem geometryRowPrefix_write {initial x y : Data 32} {base width i : ℕ}
    {value : ℕ → ℕ} {W L cost : ℕ} {step : Code Basis.standard 32}
    (h : GeometryRowPrefix initial base width i value x)
    (he : ExecBounded W L step x y cost) (hbase : step.Preserves 17)
    (hwidth : step.Preserves 9) (hone : step.Preserves 19)
    (hcursor : y.regs 28 = i + 1)
    (hmem : y.mem = Function.update x.mem (base + i) (value i)) :
    GeometryRowPrefix initial base width (i + 1) value y := by
  refine ⟨hcursor, (he.regs_eq hbase).trans h.baseReg, (he.regs_eq hwidth).trans h.widthReg,
    (he.regs_eq hone).trans h.one, ?_, ?_⟩
  · intro p hp
    rw [hmem]
    by_cases heq : p = i
    · simp [heq]
    · rw [Function.update_of_ne (by omega), h.values p (by omega)]
  · intro a ha
    rw [hmem, Function.update_of_ne (by omega), h.frame a (by omega)]

private theorem geometryWritePositions_exec {W L base width : ℕ} (x : Data 32)
    (hbase : x.regs 17 = base) (h0 : x.regs 28 = 0) (hw : x.regs 9 = width)
    (hone : x.regs 19 = 1) (hfits : Fits W (base + width)) (hbound : base + width ≤ L) :
    ∃ y, ExecBounded W L (.loop (.lt 28 9) geometryWritePosition) x y (5 * width + 2) ∧
      GeometryRowPrefix x base width width id y := by
  let I (n : ℕ) (_ : Unit) (a : Data 32) :=
    n ≤ width ∧ GeometryRowPrefix x base width (width - n) id a
  have hI : I width () x := by
    refine ⟨le_rfl, ?_⟩
    simpa only [Nat.sub_self] using
      (show GeometryRowPrefix x base width 0 id x from ⟨h0, hbase, hw, hone,
        fun _ hp => by omega, fun _ _ => rfl⟩)
  obtain ⟨y, hy, hout⟩ := ExecBounded.loop_invariant_state_additive
    (L := L) (cond := .lt 28 9) (code := geometryWritePosition) (C := 0) (D := 3)
    I id (fun _ => 0)
    (by intro _ a ha; simp [Cond.holds_lt, ha.2.cursor, ha.2.widthReg])
    (by
      intro n _ a ha
      let i := width - (n + 1)
      have hn : n + 1 ≤ width := ha.1
      have hi : i < width := by dsimp [i]; omega
      have haI : GeometryRowPrefix x base width i id a := ha.2
      refine ⟨by simpa [Cond.holds_lt, haI.cursor, haI.widthReg] using hi, ?_⟩
      obtain ⟨b, hb, hbi, hbm⟩ := geometryWritePosition_exec (W := W) (L := L) a haI.baseReg haI.cursor haI.one
        (hfits.of_le (by omega)) (by omega) (hfits.of_le (by omega))
      refine ⟨b, by simpa using hb, by
        refine ⟨by omega, ?_⟩
        have hs : i + 1 = width - n := by dsimp [i]; omega
        rw [← hs]
        exact geometryRowPrefix_write haI hb (by decide) (by decide) (by decide) hbi hbm⟩)
    (s := ()) hI
  exact ⟨y, by simpa using hy, by simpa only [Nat.sub_zero] using hout.2⟩

private theorem geometryMapPosition_exec {W L base i shift width v : ℕ} (x : Data 32)
    (hbase : x.regs 17 = base) (hi : x.regs 28 = i) (hone : x.regs 19 = 1)
    (hshift : x.regs 23 = shift) (hwidth : x.regs 15 = width)
    (hmem : x.mem (base + i) = v) (haddr : Fits W (base + i)) (hbound : base + i < L)
    (hadd : Fits W (v + shift)) (hnext : Fits W (i + 1)) :
    ∃ y, ExecBounded W L geometryMapPosition x y 6 ∧ y.regs 28 = i + 1 ∧
      y.mem = Function.update x.mem (base + i) ((v + shift) % width) := by
  let addr := base + i
  let a := x.set 25 addr
  let b := a.set 26 v
  let c := b.set 26 (v + shift)
  let value := (v + shift) % width
  let d := c.set 26 value
  let e := d.write addr value
  let y := e.set 28 (i + 1)
  have ha : ExecBounded W L (.op (Op.bin .add 25 17 28) : Code Basis.standard 32) x a 1 := by
    have hf : Fits W (BinOp.add.eval (x.regs 17) (x.regs 28)) := by
      simpa only [BinOp.eval, hbase, hi] using haddr
    simpa only [a, addr, BinOp.eval, hbase, hi] using
      (ExecBounded.bin (L := L) (x := x) (f := .add) (d := 25) (i := 17) (j := 28) hf)
  have hb : ExecBounded W L (.op (.load 26 25) : Code Basis.standard 32) a b 1 := by
    have hab : a.regs 25 < L := by wram_simp [a, addr, hbound]
    simpa [a, b, addr, Data.set_regs, hmem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := a) (a := 25) (d := 26) hab)
  have hbv : b.regs 26 = v := Data.set_regs_self _ _ _
  have hbs : b.regs 23 = shift := by wram_simp [b, a, hshift]
  have hc : ExecBounded W L (.op (Op.bin .add 26 26 23) : Code Basis.standard 32) b c 1 := by
    have hf : Fits W (BinOp.add.eval (b.regs 26) (b.regs 23)) := by
      simpa only [BinOp.eval, hbv, hbs] using hadd
    simpa only [c, BinOp.eval, hbv, hbs] using
      (ExecBounded.bin (L := L) (x := b) (f := .add) (d := 26) (i := 26) (j := 23) hf)
  have hcv : c.regs 26 = v + shift := Data.set_regs_self _ _ _
  have hcw : c.regs 15 = width := by wram_simp [c, b, a, hwidth]
  have hval := hadd.of_le (Nat.mod_le (v + shift) width)
  have hd : ExecBounded W L (.op (Op.bin .mod 26 26 15) : Code Basis.standard 32) c d 1 := by
    have hf : Fits W (BinOp.mod.eval (c.regs 26) (c.regs 15)) := by
      simpa only [BinOp.eval, hcv, hcw] using hval
    simpa only [d, value, BinOp.eval, hcv, hcw] using
      (ExecBounded.bin (L := L) (x := c) (f := .mod) (d := 26) (i := 26) (j := 15) hf)
  have hda : d.regs 25 = addr := by wram_simp [d, c, b, a]
  have hdv : d.regs 26 = value := Data.set_regs_self _ _ _
  have he : ExecBounded W L (.op (.store 25 26) : Code Basis.standard 32) d e 1 := by
    simpa only [e, hda, hdv] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := d) (a := 25) (s := 26) (hda ▸ hbound))
  have hei : e.regs 28 = i := by wram_simp [e, d, c, b, a, hi]
  have he1 : e.regs 19 = 1 := by wram_simp [e, d, c, b, a, hone]
  have hy : ExecBounded W L (.op (Op.bin .add 28 28 19) : Code Basis.standard 32) e y 1 := by
    have hf : Fits W (BinOp.add.eval (e.regs 28) (e.regs 19)) := by
      simpa only [BinOp.eval, hei, he1] using hnext
    simpa only [y, BinOp.eval, hei, he1] using
      (ExecBounded.bin (L := L) (x := e) (f := .add) (d := 28) (i := 28) (j := 19) hf)
  exact ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq hy)))), Data.set_regs_self _ _ _, rfl⟩

private theorem geometryMapPositions_exec {W L base count shift width : ℕ} (x : Data 32)
    (values : ℕ → ℕ) (hbase : x.regs 17 = base) (h0 : x.regs 28 = 0)
    (hcount : x.regs 9 = count) (hone : x.regs 19 = 1) (hshift : x.regs 23 = shift)
    (hwidth : x.regs 15 = width) (hmem : ∀ i < count, x.mem (base + i) = values i)
    (hfits : Fits W (base + count)) (hbound : base + count ≤ L)
    (hadd : ∀ i < count, Fits W (values i + shift)) :
    ∃ y, ExecBounded W L (.loop (.lt 28 9) geometryMapPosition) x y (8 * count + 2) ∧
      GeometryRowPrefix x base count count (fun i => (values i + shift) % width) y := by
  let output (i : ℕ) := (values i + shift) % width
  let I (n : ℕ) (_ : Unit) (a : Data 32) := n ≤ count ∧
    GeometryRowPrefix x base count (count - n) output a ∧ a.regs 23 = shift ∧ a.regs 15 = width
  have hI : I count () x := by
    refine ⟨le_rfl, ?_, hshift, hwidth⟩
    simpa only [Nat.sub_self] using
      (show GeometryRowPrefix x base count 0 output x from ⟨h0, hbase, hcount, hone,
        fun _ hp => by omega, fun _ _ => rfl⟩)
  obtain ⟨y, hy, hout⟩ := ExecBounded.loop_invariant_state_additive
    (L := L) (cond := .lt 28 9) (code := geometryMapPosition) (C := 0) (D := 6)
    I id (fun _ => 0)
    (by intro _ a ha; simp [Cond.holds_lt, ha.2.1.cursor, ha.2.1.widthReg])
    (by
      intro n _ a ha
      let i := count - (n + 1)
      have hn : n + 1 ≤ count := ha.1
      have hi : i < count := by dsimp [i]; omega
      obtain ⟨haI, haS, haW⟩ := ha.2
      change GeometryRowPrefix x base count i output a at haI
      refine ⟨by simpa [Cond.holds_lt, haI.cursor, haI.widthReg] using hi, ?_⟩
      have ham : a.mem (base + i) = values i := (haI.frame _ (Or.inr le_rfl)).trans (hmem i hi)
      obtain ⟨b, hb, hbi, hbm⟩ := geometryMapPosition_exec (W := W) (L := L) a haI.baseReg haI.cursor haI.one haS haW ham
        (hfits.of_le (by omega)) (by omega) (hadd i hi) (hfits.of_le (by omega))
      refine ⟨b, by simpa using hb, ?_⟩
      refine ⟨by omega, ?_, (hb.regs_eq (by decide)).trans haS, (hb.regs_eq (by decide)).trans haW⟩
      have hs : i + 1 = count - n := by dsimp [i]; omega
      rw [← hs]
      exact geometryRowPrefix_write haI hb (by decide) (by decide) (by decide) hbi hbm)
    (s := ()) hI
  exact ⟨y, by simpa using hy, by simpa only [Nat.sub_zero] using hout.2.1⟩

private theorem geometryChooseChild_exec {W L jStar depth base index : ℕ} (x : Data 32)
    (h11 : x.regs 11 = base) (h12 : x.regs 12 = nodeWorkspaceWords jStar (depth + 1))
    (h13 : x.regs 13 = 2 ^ (depth + 1)) (h14 : x.regs 14 = index)
    (h15 : x.regs 15 = lagrangeWidth (jStar + depth + 1))
    (h19 : x.regs 19 = 1) (h20 : x.regs 20 = 0)
    (hstage : x.mem base = jStar + depth) (hi : index < 2 ^ (depth + 1))
    (hfit : Fits W (base + nodeWorkspaceWords jStar (depth + 1)))
    (hcount : Fits W (2 ^ (depth + 1))) (hwidth : Fits W (lagrangeWidth (jStar + depth + 1)))
    (hfront : base + nodeWorkspaceWords jStar (depth + 1) ≤ L) :
    let half := 2 ^ depth
    let side := decide (half ≤ index)
    ∃ y, ExecBounded W L geometryChooseChild x y 15 ∧
      y.regs 12 = nodeWorkspaceWords jStar depth ∧ y.regs 13 = half ∧
      y.regs 14 = (if side then index - half else index) ∧
      y.regs 18 = lagrangeWidth (jStar + depth) ∧ y.regs 22 = side.toNat ∧
      y.regs 31 = base + (9 + 5 * (jStar + depth)) + (if side then nodeWorkspaceWords jStar depth else 0) ∧
      y.mem = x.mem := by
  dsimp only
  let rowSize := 9 + 5 * (jStar + depth)
  let childSize := nodeWorkspaceWords jStar depth
  let half := 2 ^ depth
  let childWidth := lagrangeWidth (jStar + depth)
  have hsize : nodeWorkspaceWords jStar (depth + 1) = rowSize + 2 * childSize := rfl
  have hlarge : Fits W (base + rowSize + 2 * childSize) := by
    simpa only [hsize, Nat.add_assoc] using hfit
  have hfront' : base + rowSize + 2 * childSize ≤ L := by
    simpa only [hsize, Nat.add_assoc] using hfront
  have h9 := hlarge.of_le (show 9 ≤ base + rowSize + 2 * childSize by dsimp [rowSize]; omega)
  have h5 := h9.of_le (show 5 ≤ 9 by decide)
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 := h9.of_le (show 1 ≤ 9 by decide)
  have hcountEq : 2 ^ (depth + 1) = 2 * half := by rw [pow_succ]; dsimp [half]; omega
  have hhi : index < 2 * half := hcountEq ▸ hi
  have hhalf := hcount.of_le (show half ≤ 2 ^ (depth + 1) by rw [hcountEq]; omega)
  have hwidthEq : lagrangeWidth (jStar + depth + 1) = 2 * childWidth + 1 := lagrangeWidth_successor _
  have hw := hwidth.of_le (show childWidth ≤ lagrangeWidth (jStar + depth + 1) by rw [hwidthEq]; omega)
  have hmul := hlarge.of_le (show 5 * (jStar + depth) ≤ base + rowSize + 2 * childSize by dsimp [rowSize]; omega)
  have hrow := hlarge.of_le (show 5 * (jStar + depth) + 9 ≤ base + rowSize + 2 * childSize by dsimp [rowSize]; omega)
  have hchild₂ := hlarge.of_le (show 2 * childSize ≤ base + rowSize + 2 * childSize by omega)
  have hchild := hlarge.of_le (show childSize ≤ base + rowSize + 2 * childSize by omega)
  have hleft := hlarge.of_le (show base + rowSize ≤ base + rowSize + 2 * childSize by omega)
  have hright := hlarge.of_le (show base + rowSize + childSize ≤ base + rowSize + 2 * childSize by omega)
  have hsub := hcount.of_le (show index - half ≤ 2 ^ (depth + 1) by omega)
  have hq₁ : (2 * childSize) / 2 = childSize := by omega
  have hq₂ : (2 * childWidth + 1) / 2 = childWidth := by omega
  have hq₃ : (2 * half) / 2 = half := by omega
  have hsubRow : rowSize + 2 * childSize - (5 * (jStar + depth) + 9) = 2 * childSize := by
    dsimp only [rowSize]; omega
  have hleft' : base + (5 * (jStar + depth) + 9) = base + rowSize := by dsimp only [rowSize]; omega
  let a := x.set 25 (jStar + depth)
  have ha : ExecBounded W L (.op (.load 25 11) : Code Basis.standard 32) x a 1 := by
    have haddr : x.regs 11 < L := by rw [h11]; dsimp only [rowSize] at hfront'; omega
    simpa only [a, h11, hstage] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := x) (d := 25) (a := 11) haddr)
  have ha11 : a.regs 11 = base := by wram_simp [a, h11]
  have ha12 : a.regs 12 = rowSize + 2 * childSize := by wram_simp [a, h12, hsize]
  have ha13 : a.regs 13 = 2 * half := by wram_simp [a, h13, hcountEq]
  have ha14 : a.regs 14 = index := by wram_simp [a, h14]
  have ha15 : a.regs 15 = 2 * childWidth + 1 := by wram_simp [a, h15, hwidthEq]
  have ha19 : a.regs 19 = 1 := by wram_simp [a, h19]
  have ha20 : a.regs 20 = 0 := by wram_simp [a, h20]
  have ha25 : a.regs 25 = jStar + depth := Data.set_regs_self _ _ _
  obtain ⟨b, hb, hb12, hb13, hb14, hb18, hb22, hb31, hbm⟩ :
      ∃ b, ExecWithin W geometryChooseChildRegs a b 14 ∧
        b.regs 12 = childSize ∧ b.regs 13 = half ∧
        b.regs 14 = (if decide (half ≤ index) then index - half else index) ∧
        b.regs 18 = childWidth ∧ b.regs 22 = (decide (half ≤ index)).toNat ∧
        b.regs 31 = base + rowSize + (if decide (half ≤ index) then childSize else 0) ∧
        b.mem = a.mem := by
    by_cases h : index < half
    · have h' : ¬ half ≤ index := by omega
      unfold geometryChooseChildRegs
      wram_exec [ha11, ha12, ha13, ha14, ha15, ha19, ha20, ha25, Nat.shiftRight_eq_div_pow,
        hq₁, hq₂, hq₃, hsubRow, hleft', h]
      wram_simp [h', ha11, ha12, ha13, ha14, ha15, ha19, ha20, ha25, Nat.shiftRight_eq_div_pow,
        hq₁, hq₂, hq₃, hsubRow, hleft', Bool.toNat_false, Nat.add_zero]
      simp [Nat.mul_comm (jStar + depth) 5, hsubRow, hq₁, hleft']
    · have h' : half ≤ index := by omega
      unfold geometryChooseChildRegs
      wram_exec [ha11, ha12, ha13, ha14, ha15, ha19, ha20, ha25, Nat.shiftRight_eq_div_pow,
        hq₁, hq₂, hq₃, hsubRow, hleft', h]
      wram_simp [h', ha11, ha12, ha13, ha14, ha15, ha19, ha20, ha25, Nat.shiftRight_eq_div_pow,
        hq₁, hq₂, hq₃, hsubRow, hleft', Bool.toNat_true]
      simp [Nat.mul_comm (jStar + depth) 5, hsubRow, hq₁, hleft']
  exact ⟨b, ha.seq (ExecBounded.of_execWithin_regOnly (by decide) hb),
    hb12, hb13, hb14, hb18, hb22, hb31, hbm⟩

private theorem geometryReadAt_exec {W L : ℕ} (x : Data 32) (dst offset : Fin 32)
    (hfit : Fits W (x.regs 11 + x.regs offset)) (hbound : x.regs 11 + x.regs offset < L) :
    ∃ y, ExecBounded W L (geometryReadAt dst offset) x y 2 ∧
      y.regs dst = x.mem (x.regs 11 + x.regs offset) ∧ y.mem = x.mem := by
  let addr := x.regs 11 + x.regs offset
  let a := x.set offset addr
  let y := a.set dst (x.mem addr)
  have ha : ExecBounded W L (.op (Op.bin .add offset 11 offset) : Code Basis.standard 32) x a 1 :=
    ExecBounded.bin hfit
  have hb : ExecBounded W L (.op (.load dst offset) : Code Basis.standard 32) a y 1 := by
    have hab : a.regs offset < L := by simp only [a, Data.set_regs_self]; exact hbound
    simpa only [y, a, Data.set_regs_self, Data.set_mem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := a) (d := dst) (a := offset) hab)
  exact ⟨y, ha.seq hb, Data.set_regs_self _ _ _, rfl⟩

private theorem geometryReadHeader_exec {W L n : ℕ} (x : Data 32) (dst : Fin 32)
    (hfit : Fits W (x.regs 11 + n)) (hbound : x.regs 11 + n < L) :
    ∃ y, ExecBounded W L (geometryReadHeader dst n) x y 3 ∧
      y.regs dst = x.mem (x.regs 11 + n) ∧ y.mem = x.mem := by
  let a := x.set 25 n
  have ha : ExecBounded W L (.op (.const 25 n) : Code Basis.standard 32) x a 1 :=
    ExecBounded.const (hfit.of_le (by omega))
  have hea : a.regs 11 + a.regs 25 = x.regs 11 + n := by wram_simp [a]
  obtain ⟨b, hb, hbout, hbm⟩ := geometryReadAt_exec a dst 25 (hea ▸ hfit) (hea ▸ hbound)
  exact ⟨b, ha.seq hb, by simpa only [hea, a, Data.set_mem] using hbout, hbm⟩

private theorem geometryStoreAncestry_exec {W L : ℕ} (x : Data 32) (src : Fin 32)
    (hone : x.regs 19 = 1) (hfit : Fits W (x.regs 16 + 1)) (hbound : x.regs 16 < L) :
    ∃ y, ExecBounded W L (geometryStoreAncestry src) x y 2 ∧ y.regs 16 = x.regs 16 + 1 ∧
      y.mem = Function.update x.mem (x.regs 16) (x.regs src) := by
  let a := x.write (x.regs 16) (x.regs src)
  let y := a.set 16 (x.regs 16 + 1)
  have ha : ExecBounded W L (.op (.store 16 src) : Code Basis.standard 32) x a 1 :=
    ExecBounded.store hbound
  have hb : ExecBounded W L (.op (Op.bin .add 16 16 19) : Code Basis.standard 32) a y 1 := by
    have he : BinOp.add.eval (a.regs 16) (a.regs 19) = x.regs 16 + 1 := by
      simp only [a, Data.write_regs, BinOp.eval, hone]
    simpa only [y, he] using
      (ExecBounded.bin (L := L) (x := a) (f := .add) (d := 16) (i := 16) (j := 19) (he ▸ hfit))
  exact ⟨y, ha.seq hb, Data.set_regs_self _ _ _, rfl⟩

private theorem geometryComputeShift_exec {W L : ℕ} (x : Data 32)
    (h19 : x.regs 19 = 1) (hfit : Fits W (x.regs 23 + x.regs 22 * x.regs 18 + 1)) :
    ∃ y, ExecBounded W L geometryComputeShift x y 4 ∧
      y.regs 23 = (x.regs 23 + x.regs 22 * x.regs 18 + 1) % x.regs 15 ∧ y.mem = x.mem := by
  let add := x.regs 23 + x.regs 22 * x.regs 18 + 1
  have hmul := hfit.of_le (show x.regs 22 * x.regs 18 ≤ add by dsimp [add]; omega)
  have hadd := hfit.of_le (show x.regs 23 + x.regs 22 * x.regs 18 ≤ add by dsimp [add]; omega)
  have hmod := hfit.of_le (Nat.mod_le add (x.regs 15))
  obtain ⟨a, ha, ha23, ham⟩ : ∃ a, ExecWithin W geometryComputeShift x a 4 ∧
      a.regs 23 = add % x.regs 15 ∧ a.mem = x.mem := by
    unfold geometryComputeShift
    wram_exec [h19, add]
    wram_simp [h19, add]
  exact ⟨a, ExecBounded.of_execWithin_regOnly (by decide) ha, ha23, ham⟩

private theorem geometrySaveShift_exec {W L : ℕ} (x : Data 32) (a : GeometryAncestor)
    (hm : x.mem (x.regs 11 + 1) = a.pivot) (h22 : x.regs 22 = a.right.toNat)
    (h18 : x.regs 18 = a.precedingWidth) (h15 : x.regs 15 = a.width) (h19 : x.regs 19 = 1)
    (hread : Fits W (x.regs 11 + 1)) (hreadBound : x.regs 11 + 1 < L)
    (hwrite : Fits W (x.regs 16 + 1)) (hwriteBound : x.regs 16 < L)
    (hshift : Fits W (a.pivot + a.right.toNat * a.precedingWidth + 1)) :
    ∃ y, ExecBounded W L geometrySaveShift x y 9 ∧ y.regs 16 = x.regs 16 + 1 ∧
      y.mem = Function.update x.mem (x.regs 16) a.shift := by
  obtain ⟨u, hu, hu23, hum⟩ := geometryReadHeader_exec x 23 hread hreadBound
  have hu19 := (hu.regs_eq (show (geometryReadHeader 23 1).Preserves 19 by decide)).trans h19
  have hu22 := (hu.regs_eq (show (geometryReadHeader 23 1).Preserves 22 by decide)).trans h22
  have hu18 := (hu.regs_eq (show (geometryReadHeader 23 1).Preserves 18 by decide)).trans h18
  have hu15 := (hu.regs_eq (show (geometryReadHeader 23 1).Preserves 15 by decide)).trans h15
  rw [hm] at hu23
  obtain ⟨v, hv, hv23, hvm⟩ := geometryComputeShift_exec (L := L) u hu19
    (by rwa [hu23, hu22, hu18])
  have hvShift : v.regs 23 = a.shift := by simpa [GeometryAncestor.shift, hu23, hu22, hu18, hu15] using hv23
  have hv16 := (hv.regs_eq (show geometryComputeShift.Preserves 16 by decide)).trans
    (hu.regs_eq (show (geometryReadHeader 23 1).Preserves 16 by decide))
  have hv19 := (hv.regs_eq (show geometryComputeShift.Preserves 19 by decide)).trans hu19
  obtain ⟨y, hy, hy16, hym⟩ := geometryStoreAncestry_exec v 23 hv19 (by rwa [hv16]) (by rwa [hv16])
  exact ⟨y, hu.seq (hv.seq hy), by simpa only [hv16] using hy16,
    by simpa only [hvm, hum, hv16, hvShift] using hym⟩

private theorem geometrySaveLifted_exec {W L : ℕ} (x : Data 32) (a : GeometryAncestor)
    (hm : x.mem (x.regs 11 + 5) = a.lifted) (h19 : x.regs 19 = 1)
    (hread : Fits W (x.regs 11 + 5)) (hreadBound : x.regs 11 + 5 < L)
    (hwrite : Fits W (x.regs 16 + 1)) (hwriteBound : x.regs 16 < L) :
    ∃ y, ExecBounded W L geometrySaveLifted x y 5 ∧ y.regs 16 = x.regs 16 + 1 ∧
      y.mem = Function.update x.mem (x.regs 16) a.lifted := by
  obtain ⟨u, hu, hu24, hum⟩ := geometryReadHeader_exec x 24 hread hreadBound
  have hu19 := (hu.regs_eq (show (geometryReadHeader 24 5).Preserves 19 by decide)).trans h19
  have hu16 := hu.regs_eq (show (geometryReadHeader 24 5).Preserves 16 by decide)
  obtain ⟨y, hy, hy16, hym⟩ := geometryStoreAncestry_exec u 24 hu19 (by rwa [hu16]) (by rwa [hu16])
  exact ⟨y, hu.seq hy, by simpa only [hu16] using hy16, by simpa only [hum, hu16, hu24, hm] using hym⟩

private theorem geometryAdvanceChild_exec {W L : ℕ} (x : Data 32)
    (hfit : Fits W (x.regs 11 + (2 + x.regs 22))) (hbound : x.regs 11 + (2 + x.regs 22) < L) :
    ∃ y, ExecBounded W L geometryAdvanceChild x y 6 ∧
      y.regs 11 = x.regs 31 ∧ y.regs 15 = x.regs 18 ∧
      y.regs 30 = x.mem (x.regs 11 + (2 + x.regs 22)) ∧ y.mem = x.mem := by
  have hn := hfit.of_le (show 2 ≤ x.regs 11 + (2 + x.regs 22) by omega)
  have ho := hfit.of_le (show 2 + x.regs 22 ≤ x.regs 11 + (2 + x.regs 22) by omega)
  obtain ⟨a, ha, ha25, ham⟩ : ∃ a, ExecWithin W geometryChildAnswerOffset x a 2 ∧
      a.regs 25 = 2 + x.regs 22 ∧ a.mem = x.mem := by
    unfold geometryChildAnswerOffset
    wram_exec [hn, ho]
    wram_simp
  have ha11 := ha.regs_eq (show geometryChildAnswerOffset.Preserves 11 by decide)
  obtain ⟨b, hb, hb30, hbm⟩ := geometryReadAt_exec a 30 25
    (by rwa [ha11, ha25]) (by rwa [ha11, ha25])
  have hb18 := (hb.regs_eq (show (geometryReadAt 30 25).Preserves 18 by decide)).trans
    (ha.regs_eq (show geometryChildAnswerOffset.Preserves 18 by decide))
  have hb31 := (hb.regs_eq (show (geometryReadAt 30 25).Preserves 31 by decide)).trans
    (ha.regs_eq (show geometryChildAnswerOffset.Preserves 31 by decide))
  let c := b.set 15 (b.regs 18)
  let y := c.set 11 (c.regs 31)
  have hc : ExecBounded W L (.op (.copy 15 18) : Code Basis.standard 32) b c 1 := ExecBounded.copy
  have hy : ExecBounded W L (.op (.copy 11 31) : Code Basis.standard 32) c y 1 := ExecBounded.copy
  refine ⟨y, (ExecBounded.of_execWithin_regOnly (by decide) ha).seq (hb.seq (hc.seq hy)), ?_⟩
  wram_simp [y, c, hb18, hb31, hb30, ha11, ha25, ham, hbm]

private theorem geometryDoubleFits {W n : ℕ} (h : n < W) : Fits W (2 * n + 1) := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have h2n : 2 * n + 1 < 2 ^ (n + 1) := by
    rw [pow_succ]
    omega
  exact h2n.trans_le (Nat.pow_le_pow_right two_pos h)

private theorem geometryWidth_mono : Monotone lagrangeWidth := by
  intro a b hab
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega)) _

private structure GeometryDescentRegs (jStar depth base cursor index : ℕ) (x : Data 32) : Prop where
  addr : x.regs 11 = base
  words : x.regs 12 = nodeWorkspaceWords jStar depth
  blocks : x.regs 13 = 2 ^ depth
  terminal : x.regs 14 = index
  width : x.regs 15 = lagrangeWidth (jStar + depth)
  ancestry : x.regs 16 = cursor
  one : x.regs 19 = 1
  zero : x.regs 20 = 0

private theorem geometryDescend_exec {W L jStar depth base cursor index : ℕ} (x : Data 32)
    (hreg : GeometryDescentRegs jStar (depth + 1) base cursor index x)
    (row : DecodedNode) (hstage : row.precedingStage = jStar + depth)
    (hpivot : row.pivot < lagrangeWidth (jStar + depth + 1))
    (hrow : Block.HoldsList base row.words x.mem)
    (hi : index < 2 ^ (depth + 1))
    (hsource : Fits W (base + nodeWorkspaceWords jStar (depth + 1)))
    (hsourceBound : base + nodeWorkspaceWords jStar (depth + 1) ≤ L)
    (hscratch : Fits W (cursor + 2)) (hscratchBound : cursor + 2 ≤ L)
    (hprotect : ∀ p, p < 9 → base + p ≠ cursor ∧ base + p ≠ cursor + 1)
    (hwidth : lagrangeWidth (jStar + depth + 1) < W) :
    let side := decide (2 ^ depth ≤ index)
    let a := DecodeAncestor row side
    let child := base + (9 + 5 * (jStar + depth)) + (if side then nodeWorkspaceWords jStar depth else 0)
    let subIndex := if side then index - 2 ^ depth else index
    ∃ y, ExecBounded W L geometryDescend x y 35 ∧
      GeometryDescentRegs jStar depth child (cursor + 2) subIndex y ∧
      y.regs 30 = (if side then row.rightAnswer else row.leftAnswer) ∧
      y.mem = Function.update (Function.update x.mem cursor a.shift) (cursor + 1) a.lifted := by
  dsimp only
  let side := decide (2 ^ depth ≤ index)
  let ancestor := DecodeAncestor row side
  let width := lagrangeWidth (jStar + depth + 1)
  let subWidth := lagrangeWidth (jStar + depth)
  let child := base + (9 + 5 * (jStar + depth)) + (if side then nodeWorkspaceWords jStar depth else 0)
  have hdim : width = 2 * subWidth + 1 := lagrangeWidth_successor _
  have hcountEq := lagrangeWidth_add_one_geometry jStar (depth + 1)
  rw [show jStar + (depth + 1) = jStar + depth + 1 by omega] at hcountEq
  have hcount : Fits W (2 ^ (depth + 1)) :=
    (lagrangeWidth_lt_word_geometry hwidth).of_le (by rw [hcountEq]; exact Nat.le_mul_of_pos_right _ (by omega))
  have hwidthFit : Fits W width := (lagrangeWidth_lt_word_geometry hwidth).of_le (Nat.le_succ _)
  have hheader (p : ℕ) (hp : p < 9) :
      Fits W (base + p) ∧ base + p < L ∧ p < row.words.length := by
    have hs : 9 ≤ nodeWorkspaceWords jStar (depth + 1) := by simp only [nodeWorkspaceWords]; omega
    exact ⟨hsource.of_le (by omega), by omega, by rw [DecodedNode.length_words]; omega⟩
  have hmem0 : x.mem base = jStar + depth := by
    simpa [DecodedNode.words, hstage] using hrow.get 0 (hheader 0 (by decide)).2.2
  have hmem1 : x.mem (base + 1) = row.pivot := by
    simpa [DecodedNode.words] using hrow.get 1 (hheader 1 (by decide)).2.2
  have hmem5 : x.mem (base + 5) = row.liftedAnswer := by
    simpa [DecodedNode.words] using hrow.get 5 (hheader 5 (by decide)).2.2
  have hpSide : side.toNat ≤ 1 := by cases side <;> decide
  have hpos : 2 + side.toNat < 9 := by omega
  have hmemSide : x.mem (base + (2 + side.toNat)) = (if side then row.rightAnswer else row.leftAnswer) := by
    cases side
    · simpa [DecodedNode.words] using hrow.get 2 (hheader 2 (by decide)).2.2
    · simpa [DecodedNode.words] using hrow.get 3 (hheader 3 (by decide)).2.2
  have hAncestorWidth : ancestor.width = width := by
    simp [ancestor, DecodeAncestor, GeometryAncestor.width, hstage, hdim, subWidth]
  have hAncestorShift : Fits W (ancestor.pivot + ancestor.right.toNat * ancestor.precedingWidth + 1) := by
    apply (geometryDoubleFits hwidth).of_le
    change row.pivot + side.toNat * lagrangeWidth row.precedingStage + 1 ≤ 2 * width + 1
    have hm : side.toNat * lagrangeWidth row.precedingStage ≤ subWidth := by
      rw [hstage]
      simpa [subWidth] using Nat.mul_le_mul_right (lagrangeWidth (jStar + depth)) hpSide
    omega
  obtain ⟨a, ha, ha12, ha13, ha14, ha18, ha22, ha31, ham⟩ := geometryChooseChild_exec x
    hreg.addr hreg.words hreg.blocks hreg.terminal hreg.width hreg.one hreg.zero hmem0 hi
    hsource hcount hwidthFit hsourceBound
  have ha11 := (ha.regs_eq (show geometryChooseChild.Preserves 11 by decide)).trans hreg.addr
  have ha15 := (ha.regs_eq (show geometryChooseChild.Preserves 15 by decide)).trans hreg.width
  have ha16 := (ha.regs_eq (show geometryChooseChild.Preserves 16 by decide)).trans hreg.ancestry
  have ha19 := (ha.regs_eq (show geometryChooseChild.Preserves 19 by decide)).trans hreg.one
  obtain ⟨b, hb, hb16, hbm⟩ := geometrySaveShift_exec a ancestor (by rwa [ha11, ham]) ha22
    (by simpa [ancestor, DecodeAncestor, hstage] using ha18) (ha15.trans hAncestorWidth.symm) ha19
    (ha11 ▸ (hheader 1 (by decide)).1) (ha11 ▸ (hheader 1 (by decide)).2.1)
    (by rw [ha16]; exact hscratch.of_le (by omega)) (by rw [ha16]; omega) hAncestorShift
  have hb11 := (hb.regs_eq (show geometrySaveShift.Preserves 11 by decide)).trans ha11
  have hb16' : b.regs 16 = cursor + 1 := hb16.trans (congrArg (· + 1) ha16)
  have hb19 := (hb.regs_eq (show geometrySaveShift.Preserves 19 by decide)).trans ha19
  obtain ⟨c, hc, hc16, hcm⟩ := geometrySaveLifted_exec b ancestor
    (by
      rw [hb11, hbm, ha16, ham, Function.update_of_ne (hprotect 5 (by decide)).1]
      exact hmem5) hb19
    (hb11 ▸ (hheader 5 (by decide)).1) (hb11 ▸ (hheader 5 (by decide)).2.1)
    (by rwa [hb16', Nat.add_assoc]) (by rw [hb16']; omega)
  have hc11 := (hc.regs_eq (show geometrySaveLifted.Preserves 11 by decide)).trans hb11
  have hc22 := (hc.regs_eq (show geometrySaveLifted.Preserves 22 by decide)).trans
    ((hb.regs_eq (show geometrySaveShift.Preserves 22 by decide)).trans ha22)
  obtain ⟨y, hy, hy11, hy15, hy30, hym⟩ := geometryAdvanceChild_exec c
    (by rw [hc11, hc22]; exact (hheader _ hpos).1) (by rw [hc11, hc22]; exact (hheader _ hpos).2.1)
  have he : ExecBounded W L geometryDescend x y 35 := ha.seq (hb.seq (hc.seq hy))
  refine ⟨y, he, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (he.regs_eq (by decide)).trans hreg.one,
      (he.regs_eq (by decide)).trans hreg.zero⟩
    · exact hy11.trans ((hc.regs_eq (show geometrySaveLifted.Preserves 31 by decide)).trans
        ((hb.regs_eq (show geometrySaveShift.Preserves 31 by decide)).trans ha31))
    · exact (hy.regs_eq (by decide)).trans ((hc.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans ha12))
    · exact (hy.regs_eq (by decide)).trans ((hc.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans ha13))
    · exact (hy.regs_eq (by decide)).trans ((hc.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans ha14))
    · exact hy15.trans ((hc.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans ha18))
    · simpa only [hb16', Nat.add_assoc] using (hy.regs_eq (show geometryAdvanceChild.Preserves 16 by decide)).trans hc16
  · rw [hy30, hc11, hc22, hcm, hb16', hbm, ha16, ham,
      Function.update_of_ne (hprotect _ hpos).2, Function.update_of_ne (hprotect _ hpos).1]
    exact hmemSide
  · rw [hym, hcm, hb16', hbm, ha16, ham]

private def geometryBranchAt (path : DecodedPath) (i : ℕ) : GeometryBranch :=
  ((geometryBranches path)[i]?).getD ⟨0, []⟩

private theorem geometryBranchAt_node {jStar depth i : ℕ} {row : DecodedNode} {left right : DecodedPath}
    (hl : GeometryWorkspace jStar depth left) (hr : GeometryWorkspace jStar depth right)
    (hi : i < 2 ^ (depth + 1)) :
    let side := decide (2 ^ depth ≤ i)
    geometryBranchAt (.node row left right) i =
      (geometryBranchAt (if side then right else left) (if side then i - 2 ^ depth else i)).prepend
        (DecodeAncestor row side) := by
  dsimp only
  have hlen := hl.branches.1
  have hrlen := hr.branches.1
  have hi' : i < 2 ^ depth * 2 := by rwa [← pow_succ]
  by_cases h : i < 2 ^ depth
  · have hn : ¬ 2 ^ depth ≤ i := by omega
    simp only [geometryBranchAt, geometryBranches, hn, decide_false, Bool.false_eq_true, ite_false]
    rw [List.getElem?_append_left (by simpa [hlen] using h), List.getElem?_map,
      List.getElem?_eq_getElem (by simpa [hlen] using h)]
    rfl
  · have hn : 2 ^ depth ≤ i := by omega
    have hd : i - 2 ^ depth < 2 ^ depth := by omega
    simp only [geometryBranchAt, geometryBranches, hn, decide_true, ite_true]
    rw [List.getElem?_append_right (by simpa [hlen] using hn), List.length_map, hlen,
      List.getElem?_map, List.getElem?_eq_getElem (by simpa [hrlen] using hd)]
    rfl

private def ancestryWords (ancestors : List GeometryAncestor) : List ℕ :=
  ancestors.flatMap fun a => [a.shift, a.lifted]

private theorem ancestryWords_length (ancestors : List GeometryAncestor) :
    (ancestryWords ancestors).length = 2 * ancestors.length := by
  induction ancestors with
  | nil => rfl
  | cons a more ih =>
    change ([a.shift, a.lifted] ++ ancestryWords more).length = 2 * (more.length + 1)
    simp [ih, Nat.mul_add, Nat.add_comm]
    omega

private def GeometryFrame (start count : ℕ) (before after : ℕ → ℕ) : Prop :=
  ∀ p, p < start ∨ start + count ≤ p → after p = before p

private theorem geometryDescendLoop_exec {W L jStar depth base cursor index : ℕ} {path : DecodedPath}
    (x : Data 32) (hshape : GeometryWorkspace jStar depth path)
    (hreg : GeometryDescentRegs jStar depth base cursor index x)
    (hreads : Block.HoldsList base path.workspaceWords x.mem) (hi : index < 2 ^ depth)
    (hzero : depth = 0 → x.regs 30 = path.answerMask)
    (hsource : Fits W (base + nodeWorkspaceWords jStar depth))
    (hsourceBound : base + nodeWorkspaceWords jStar depth ≤ L)
    (hscratch : Fits W (cursor + 2 * depth)) (hscratchBound : cursor + 2 * depth ≤ L)
    (hprotect : ∀ p, base ≤ p → p < base + nodeWorkspaceWords jStar depth →
      p < cursor ∨ cursor + 2 * depth ≤ p)
    (hwidth : lagrangeWidth (jStar + depth) < W) :
    let branch := geometryBranchAt path index
    ∃ y, ExecBounded W L (.loop (.lt 19 13) geometryDescend) x y (37 * depth + 2) ∧
      y.regs 16 = cursor + 2 * depth ∧ y.regs 15 = lagrangeWidth jStar ∧ y.regs 30 = branch.answer ∧
      Block.HoldsList cursor (ancestryWords branch.ancestors) y.mem ∧
      GeometryFrame cursor (2 * depth) x.mem y.mem := by
  induction depth generalizing base cursor index path x with
  | zero =>
    cases path with
    | terminal answer =>
      have hindex : index = 0 := by simpa using hi
      have hn : ¬ (Cond.lt 19 13 : Cond 32).Holds x := by simp [Cond.holds_lt, hreg.one, hreg.blocks]
      have hbranch : geometryBranchAt (.terminal answer) index = ⟨answer, []⟩ := by
        simp [geometryBranchAt, geometryBranches, hindex]
      exact ⟨x, ExecBounded.loop_exit hn, by simpa using hreg.ancestry, by simpa using hreg.width,
        by rw [hbranch]; exact hzero rfl, by rw [hbranch]; exact Block.holdsList_nil _ _, fun _ _ => rfl⟩
    | node => exact False.elim hshape
  | succ depth ih =>
    cases path with
    | terminal => exact False.elim hshape
    | node row left right =>
      obtain ⟨hstage, hrows, hpivot, _, hleft, hright, hl, hr⟩ := hshape
      let half := 2 ^ depth
      let side := decide (half ≤ index)
      let branch := DecodeAncestor row side
      let subPath := if side then right else left
      let subIndex := if side then index - half else index
      let rsize := 9 + 5 * (jStar + depth)
      let size := nodeWorkspaceWords jStar depth
      let child := base + rsize + (if side then size else 0)
      have hnodeSize : nodeWorkspaceWords jStar (depth + 1) = rsize + 2 * size := rfl
      have hrowSize : row.words.length = rsize := by rw [DecodedNode.length_words, hrows]
      have hchildSize : subPath.workspaceWords.length = size := by
        cases he : side
        · simpa only [subPath, he, Bool.false_eq_true, ite_false] using hl.length_words
        · simpa only [subPath, he, ite_true] using hr.length_words
      have hleftSize : left.workspaceWords.length = size := hl.length_words
      have hshape' : GeometryWorkspace jStar depth subPath := by
        cases he : side
        · simpa only [subPath, he, Bool.false_eq_true, ite_false] using hl
        · simpa only [subPath, he, ite_true] using hr
      have hindex' : subIndex < half := by
        have hh : index < half * 2 := by rw [← pow_succ]; exact hi
        by_cases h : index < half
        · have hn : ¬ half ≤ index := by omega
          simp [subIndex, side, hn, h]
        · have hn : half ≤ index := by omega
          simp [subIndex, side, hn]
          omega
      have hchoose : child + size ≤ base + nodeWorkspaceWords jStar (depth + 1) := by
        rw [hnodeSize]
        dsimp only [child]
        split <;> omega
      have hbase : base ≤ child := by dsimp only [child]; omega
      have hframe (p : ℕ) (hp : p < 9) : base + p ≠ cursor ∧ base + p ≠ cursor + 1 := by
        have hh := hprotect (base + p) (by omega) (by rw [hnodeSize]; dsimp [rsize]; omega)
        omega
      have hrowMemAnd := (Block.holdsList_append_iff.mp (geometryWorkspaceWords_node row left right ▸ hreads))
      have hsMem := Block.holdsList_append_iff.mp hrowMemAnd.2
      have hsubMem : Block.HoldsList child subPath.workspaceWords x.mem := by
        cases he : side
        · simpa only [subPath, child, he, Bool.false_eq_true, ite_false, hrowSize, Nat.add_zero] using hsMem.1
        · simpa only [subPath, child, he, ite_true, hrowSize, hleftSize] using hsMem.2
      obtain ⟨a, ha, haRegs, haAnswer, haMem⟩ := geometryDescend_exec x hreg row hstage hpivot hrowMemAnd.1
        hi hsource hsourceBound (hscratch.of_le (by omega)) (by omega) hframe hwidth
      have haSubMem : Block.HoldsList child subPath.workspaceWords a.mem := by
        refine hsubMem.frame ?_
        intro p hp hp'
        have hpos := hprotect p (hbase.trans hp) (by rw [hchildSize] at hp'; exact hp'.trans_le hchoose)
        rw [haMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have haSubAnswer : a.regs 30 = subPath.answerMask := by
        rw [haAnswer]
        change (if side then row.rightAnswer else row.leftAnswer) = subPath.answerMask
        cases he : side
        · simpa only [subPath, he, Bool.false_eq_true, ite_false] using hleft
        · simpa only [subPath, he, ite_true] using hright
      have hsubFit : lagrangeWidth (jStar + depth) < W :=
        (geometryWidth_mono (by omega : jStar + depth ≤ jStar + (depth + 1))).trans_lt hwidth
      have haReg : GeometryDescentRegs jStar depth child (cursor + 2) subIndex a := haRegs
      obtain ⟨y, hy, hy16, hy15, hy30, hyWords, hyFrame⟩ := ih a hshape' haReg haSubMem hindex'
        (fun _ => haSubAnswer) (hsource.of_le hchoose) (hchoose.trans hsourceBound)
        (by convert hscratch using 1; omega) (by omega)
        (fun p hp hp' => by have := hprotect p (hbase.trans hp) (hp'.trans_le hchoose); omega) hsubFit
      have hsucc : (Cond.lt 19 13 : Cond 32).Holds x := by
        rw [Cond.holds_lt, hreg.one, hreg.blocks, pow_succ]
        have := Nat.two_pow_pos depth
        omega
      have hmodel := geometryBranchAt_node (row := row) hl hr hi
      change geometryBranchAt (DecodedPath.node row left right) index =
        (geometryBranchAt subPath subIndex).prepend branch at hmodel
      rw [hmodel]
      refine ⟨y, (ExecBounded.loop_iter hsucc ha hy).mono (by omega), by omega, hy15, hy30, ?_, ?_⟩
      · rw [GeometryBranch.prepend, ancestryWords, List.flatMap_cons, ← ancestryWords, Block.holdsList_append_iff]
        refine ⟨?_, hyWords⟩
        rw [Block.holdsList_cons_iff, Block.holdsList_cons_iff]
        refine ⟨?_, ?_, Block.holdsList_nil _ _⟩
        · rw [hyFrame _ (Or.inl (by omega)), haMem, Function.update_of_ne (by omega), Function.update_self]
        · rw [hyFrame _ (Or.inl (by omega)), haMem, Function.update_self]
      · intro p hp
        rw [hyFrame _ (by omega), haMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem geometryPop_exec {W L cursor : ℕ} (x : Data 32) (a : GeometryAncestor)
    (hcur : x.regs 16 = cursor + 2) (hone : x.regs 19 = 1) (hw : x.regs 15 = a.precedingWidth)
    (h47 : x.mem cursor = a.shift) (h48 : x.mem (cursor + 1) = a.lifted)
    (hbound : cursor + 2 ≤ L) (hfit : Fits W (cursor + 2)) (hwidth : Fits W a.width) :
    ∃ y, ExecBounded W L geometryPop x y 6 ∧
      y.regs 16 = cursor ∧ y.regs 23 = a.shift ∧ y.regs 24 = a.lifted ∧ y.regs 15 = a.width ∧
      y.mem = x.mem := by
  let b := x.set 16 (cursor + 1)
  let c := b.set 24 a.lifted
  let d := c.set 16 cursor
  let e := d.set 23 a.shift
  have hsub₁ : BinOp.sub.eval (x.regs 16) (x.regs 19) = cursor + 1 := by
    rw [BinOp.eval, hcur, hone]; omega
  have hb : ExecBounded W L (.op (Op.bin .sub 16 16 19) : Code Basis.standard 32) x b 1 := by
    simpa only [b, hsub₁] using
      (ExecBounded.bin (L := L) (x := x) (f := .sub) (d := 16) (i := 16) (j := 19)
        (hsub₁ ▸ hfit.of_le (show cursor + 1 ≤ cursor + 2 by omega)))
  have hb16 : b.regs 16 = cursor + 1 := Data.set_regs_self _ _ _
  have hc : ExecBounded W L (.op (.load 24 16) : Code Basis.standard 32) b c 1 := by
    have h := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := b) (d := 24) (a := 16)
      (by rw [hb16]; omega)
    simpa only [b, c, hb16, Data.set_mem, h48] using h
  have hc16 : c.regs 16 = cursor + 1 := by wram_simp [c, b]
  have hc19 : c.regs 19 = 1 := by wram_simp [c, b, hone]
  have hsub₂ : BinOp.sub.eval (c.regs 16) (c.regs 19) = cursor := by
    rw [BinOp.eval, hc16, hc19]; omega
  have hd : ExecBounded W L (.op (Op.bin .sub 16 16 19) : Code Basis.standard 32) c d 1 := by
    simpa only [d, hsub₂] using
      (ExecBounded.bin (L := L) (x := c) (f := .sub) (d := 16) (i := 16) (j := 19)
        (hsub₂ ▸ hfit.of_le (show cursor ≤ cursor + 2 by omega)))
  have hd16 : d.regs 16 = cursor := Data.set_regs_self _ _ _
  have he : ExecBounded W L (.op (.load 23 16) : Code Basis.standard 32) d e 1 := by
    have h := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := d) (d := 23) (a := 16)
        (by rw [hd16]; omega)
    simpa only [b, c, d, e, hd16, Data.set_mem, h47] using h
  have he15 : e.regs 15 = a.precedingWidth := by wram_simp [e, d, c, b, hw]
  have he19 : e.regs 19 = 1 := by wram_simp [e, d, c, b, hone]
  have hsum : a.precedingWidth + a.precedingWidth + 1 = a.width := by simp [GeometryAncestor.width, two_mul]
  have hsumFit : Fits W (a.precedingWidth + a.precedingWidth + 1) := hsum ▸ hwidth
  have hsum' := hsumFit.of_le (show a.precedingWidth + a.precedingWidth ≤
    a.precedingWidth + a.precedingWidth + 1 by omega)
  obtain ⟨y, hy, hy15, hym⟩ : ∃ y, ExecWithin W geometryWiden e y 2 ∧ y.regs 15 = a.width ∧ y.mem = e.mem := by
    unfold geometryWiden
    wram_exec [he15, he19, hsum]
    wram_simp
  have h := hb.seq (hc.seq (hd.seq (he.seq (ExecBounded.of_execWithin_regOnly (by decide) hy))))
  refine ⟨y, h, ?_, ?_, ?_, hy15, hym⟩
  · have he16 : e.regs 16 = cursor := by wram_simp [e, d]
    exact (hy.regs_eq (by decide)).trans he16
  · exact (hy.regs_eq (by decide)).trans (Data.set_regs_self _ _ _)
  · have he24 : e.regs 24 = a.lifted := by wram_simp [e, d, c]
    exact (hy.regs_eq (by decide)).trans he24

private theorem geometryAscend_exec {W L rowBase count cursor : ℕ} (x : Data 32)
    (a : GeometryAncestor) (mapping : ℕ → ℕ) (mask : ℕ)
    (hcur : x.regs 16 = cursor + 2) (hr : x.regs 17 = rowBase) (hn : x.regs 9 = count)
    (hone : x.regs 19 = 1) (hzero : x.regs 20 = 0) (hw : x.regs 15 = a.precedingWidth)
    (hm : x.regs 27 = mask) (hmFit : mask < 2 ^ a.precedingWidth)
    (hwidth : a.width < W) (hlift : a.lifted < 2 ^ a.width)
    (hanc₀ : x.mem cursor = a.shift) (hanc₁ : x.mem (cursor + 1) = a.lifted)
    (hbound : cursor + 2 ≤ L) (hfit : Fits W (cursor + 2))
    (hrBound : rowBase + count ≤ L) (hrFit : Fits W (rowBase + count))
    (hvalues : ∀ p < count, x.mem (rowBase + p) = mapping p)
    (hvFit : ∀ p < count, mapping p < a.precedingWidth) :
    ∃ y, ExecBounded W L geometryAscend x y (17 + 8 * count) ∧
      y.regs 16 = cursor ∧ y.regs 15 = a.width ∧ y.regs 27 = a.lifted ||| rotateMask a.width mask a.shift ∧
      (∀ p < count, y.mem (rowBase + p) = a.embed (mapping p)) ∧
      GeometryFrame rowBase count x.mem y.mem := by
  have hwidthFit : Fits W a.width := (geometryDoubleFits hwidth).of_le (by omega)
  obtain ⟨b, hb, hb16, hb23, hb24, hb15, hbm⟩ := geometryPop_exec x a hcur hone hw hanc₀ hanc₁ hbound hfit hwidthFit
  have hwidthPos : 0 < a.width := by simp [GeometryAncestor.width]
  have hshift : a.shift < a.width := Nat.mod_lt _ hwidthPos
  have hsize : a.precedingWidth ≤ a.width := by simp [GeometryAncestor.width]; omega
  have hfull : mask < 2 ^ a.width := hmFit.trans_le (Nat.pow_le_pow_right two_pos hsize)
  have hrot : rotateMask a.width mask a.shift < 2 ^ a.width := rotateMask_lt hfull hshift.le
  have hb27 := (hb.regs_eq (show geometryPop.Preserves 27 by decide)).trans hm
  obtain ⟨c, hc, hcpost, hcframe⟩ := Exec.rename_post geometryRotateBank_injective
    (rotateMaskCode_exec (b.comap geometryRotateBank)
      (by change b.regs 15 < W; rwa [hb15])
      (by change b.regs 27 < 2 ^ b.regs 15; rwa [hb27, hb15])
      (by change b.regs 23 ≤ b.regs 15; rw [hb23, hb15]; exact hshift.le))
  obtain ⟨hc22, hc15, _, hc23, hcm⟩ := hcpost
  change c.regs 22 = rotateMask (b.regs 15) (b.regs 27) (b.regs 23) at hc22
  change c.regs 15 = b.regs 15 at hc15
  change c.regs 23 = b.regs 23 at hc23
  change c.mem = b.mem at hcm
  have hc24 := (hcframe 24 (by decide)).trans hb24
  have hc20 := (hcframe 20 (by decide)).trans ((hb.regs_eq (show geometryPop.Preserves 20 by decide)).trans hzero)
  let result := a.lifted ||| rotateMask a.width mask a.shift
  have hresult : Fits W result := (Nat.or_lt_two_pow hlift hrot).trans_le (Nat.pow_le_pow_right two_pos hwidth.le)
  let d := c.set 27 result
  let e := d.set 28 0
  have hd : ExecBounded W L (.op (Op.bin .or 27 24 22) : Code Basis.standard 32) c d 1 := by
    have hf : BinOp.or.eval (c.regs 24) (c.regs 22) = result := by
      rw [BinOp.eval, hc24, hc22, hb15, hb27, hb23]
    simpa only [d, hf] using
      (ExecBounded.bin (L := L) (x := c) (f := .or) (d := 27) (i := 24) (j := 22) (hf ▸ hresult))
  have he : ExecBounded W L (.op (.copy 28 20) : Code Basis.standard 32) d e 1 := by
    have h : d.regs 20 = 0 := by wram_simp [d, hc20]
    simpa only [e, h] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := d) (d := 28) (s := 20))
  have hcB : ExecBounded W L (rotateMaskCode.rename geometryRotateBank) b c 7 := by
    exact ExecBounded.of_execWithin_regOnly (by decide) hc.within
  have hpre := hb.seq (hcB.seq (hd.seq he))
  have hr' := (hpre.regs_eq (reg := 17) (by decide)).trans hr
  have hn' := (hpre.regs_eq (reg := 9) (by decide)).trans hn
  have ho' := (hpre.regs_eq (reg := 19) (by decide)).trans hone
  have hs' : e.regs 23 = a.shift := by wram_simp [e, d, hc23, hb23]
  have hw' : e.regs 15 = a.width := by wram_simp [e, d, hc15, hb15]
  have hm' : e.mem = x.mem := by wram_simp [e, d, hcm, hbm]
  obtain ⟨y, hy, hrow⟩ := geometryMapPositions_exec e mapping hr' (Data.set_regs_self _ _ _)
    hn' ho' hs' hw' (by rwa [hm']) hrFit hrBound
    (fun p hp => (geometryDoubleFits hwidth).of_le (by have := hvFit p hp; omega))
  have hcost : ExecBounded W L geometryAscend x y (17 + 8 * count) :=
    (hb.seq (hcB.seq (hd.seq (he.seq hy)))).mono (by omega)
  refine ⟨y, hcost, ?_, ?_, ?_, hrow.values, ?_⟩
  · have he16 : e.regs 16 = cursor := by wram_simp [e, d, hcframe 16 (by decide), hb16]
    exact (hy.regs_eq (by decide)).trans he16
  · exact (hy.regs_eq (by decide)).trans hw'
  · have he27 : e.regs 27 = result := by wram_simp [e, d]
    exact (hy.regs_eq (by decide)).trans he27
  · intro p hp
    rw [hrow.frame p hp, hm']

private theorem geometryLeafWidth_le {as : List GeometryAncestor} {w : ℕ}
    (h : geometryAncestorsFit w as) : geometryLeafWidth as w ≤ w := by
  induction as generalizing w with
  | nil => exact le_rfl
  | cons a more ih =>
    obtain ⟨rfl, _, hmore⟩ := h
    exact (ih hmore).trans (by simp [GeometryAncestor.width]; omega)

private theorem geometryAscendLoop_exec {W L scratch rowBase count top : ℕ} (x : Data 32)
    (ancestors : List GeometryAncestor) (mapping : ℕ → ℕ) (mask : ℕ)
    (hfit : geometryAncestorsFit top ancestors) (hwidth : top < W)
    (hcur : x.regs 16 = scratch + 2 * ancestors.length) (hs : x.regs 2 = scratch)
    (hr : x.regs 17 = rowBase) (hn : x.regs 9 = count)
    (hone : x.regs 19 = 1) (hzero : x.regs 20 = 0) (hw : x.regs 15 = geometryLeafWidth ancestors top)
    (hm : x.regs 27 = mask) (hmFit : mask < 2 ^ geometryLeafWidth ancestors top)
    (hanc : Block.HoldsList scratch (ancestryWords ancestors) x.mem)
    (hbound : scratch + 2 * ancestors.length ≤ L) (haddr : Fits W (scratch + 2 * ancestors.length))
    (hrBound : rowBase + count ≤ L) (hrFit : Fits W (rowBase + count))
    (hdisj : ∀ p, scratch ≤ p → p < scratch + 2 * ancestors.length → p < rowBase ∨ rowBase + count ≤ p)
    (hvalues : ∀ p < count, x.mem (rowBase + p) = mapping p)
    (hvFit : ∀ p < count, mapping p < geometryLeafWidth ancestors top) :
    ∃ y, ExecBounded W L (.loop (.lt 2 16) geometryAscend) x y ((19 + 8 * count) * ancestors.length + 2) ∧
      y.regs 16 = scratch ∧ y.regs 15 = top ∧
      y.regs 27 = ancestors.foldr (fun a m => a.lifted ||| rotateMask a.width m a.shift) mask ∧
      (∀ p < count, y.mem (rowBase + p) = ancestors.foldr (fun a q => a.embed q) (mapping p)) ∧
      GeometryFrame rowBase count x.mem y.mem := by
  induction ancestors using List.reverseRecOn generalizing x mapping mask with
  | nil =>
    have hc : ¬ (Cond.lt 2 16 : Cond 32).Holds x := by simp [Cond.holds_lt, hs, hcur]
    exact ⟨x, ExecBounded.loop_exit hc, by simpa using hcur, hw, hm, hvalues, fun _ _ => rfl⟩
  | append_singleton more a ih =>
    obtain ⟨hmore, hlink, hlift⟩ := geometryAncestorsFit_snoc hfit
    have hAncestorTop := hlink ▸ geometryLeafWidth_le hmore
    have hAncestorW := hAncestorTop.trans_lt hwidth
    let cursor := scratch + 2 * more.length
    have heCur : scratch + 2 * (more ++ [a]).length = cursor + 2 := by simp [cursor, Nat.mul_add, Nat.add_assoc]
    have hw' : x.regs 15 = a.precedingWidth := by rwa [geometryLeafWidth_snoc] at hw
    have hmFit' : mask < 2 ^ a.precedingWidth := by rwa [geometryLeafWidth_snoc] at hmFit
    have hvFit' : ∀ p < count, mapping p < a.precedingWidth := by simpa only [geometryLeafWidth_snoc] using hvFit
    have hanc' : Block.HoldsList scratch (ancestryWords more ++ [a.shift, a.lifted]) x.mem := by
      simpa only [ancestryWords, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hanc
    obtain ⟨hanc₀, hanc₁⟩ := Block.holdsList_append_iff.mp hanc'
    have hshiftMem : x.mem cursor = a.shift := by
      simpa [cursor, ancestryWords_length] using hanc₁.get 0 (by simp)
    have hliftMem : x.mem (cursor + 1) = a.lifted := by
      simpa [cursor, ancestryWords_length] using hanc₁.get 1 (by simp)
    obtain ⟨b, hb, hb16, hb15, hbMask, hbRow, hbFrame⟩ := geometryAscend_exec x a mapping mask
      (hcur.trans heCur) hr hn hone hzero hw' hm hmFit' hAncestorW hlift hshiftMem hliftMem
      (heCur ▸ hbound) (heCur ▸ haddr) hrBound hrFit hvalues hvFit'
    have hbAnc : Block.HoldsList scratch (ancestryWords more) b.mem := by
      refine hanc₀.frame ?_
      intro p hp hp'
      rw [ancestryWords_length] at hp'
      exact hbFrame p (hdisj p hp (by rw [heCur]; dsimp only [cursor]; omega))
    let nextMask := a.lifted ||| rotateMask a.width mask a.shift
    have hwidthPos : 0 < a.width := by simp [GeometryAncestor.width]
    have hshift : a.shift ≤ a.width := (Nat.mod_lt _ hwidthPos).le
    have hm' : mask < 2 ^ a.width := hmFit'.trans_le
      (Nat.pow_le_pow_right two_pos (by simp [GeometryAncestor.width]; omega))
    have hnMask : nextMask < 2 ^ geometryLeafWidth more top := by
      rw [hlink]
      exact Nat.or_lt_two_pow hlift (rotateMask_lt hm' hshift)
    obtain ⟨y, hy, hy16, hy15, hyMask, hyRow, hyFrame⟩ := ih b (a.embed ∘ mapping) nextMask hmore
      hb16 ((hb.regs_eq (by decide)).trans hs) ((hb.regs_eq (by decide)).trans hr)
      ((hb.regs_eq (by decide)).trans hn) ((hb.regs_eq (by decide)).trans hone)
      ((hb.regs_eq (by decide)).trans hzero) (hb15.trans hlink.symm) hbMask hnMask
      hbAnc (by rw [heCur] at hbound; dsimp only [cursor] at hbound; omega)
      (haddr.of_le (by simp [List.length_append]))
      (fun p hp hp' => hdisj p hp (by rw [heCur]; dsimp only [cursor]; omega))
      hbRow (fun p _ => by rw [hlink]; exact Nat.mod_lt _ hwidthPos)
    have hloop : (Cond.lt 2 16 : Cond 32).Holds x := by
      rw [Cond.holds_lt, hs, hcur, heCur]
      dsimp only [cursor]
      omega
    refine ⟨y, (ExecBounded.loop_iter hloop hb hy).mono ?_, hy16, hy15, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
      omega
    · simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil, nextMask] using hyMask
    · intro p hp
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil, Function.comp_apply] using hyRow p hp
    · intro p hp
      exact (hyFrame p hp).trans (hbFrame p hp)

/-- The preorder, geometry, and ancestry blocks are pairwise disjoint. All accessed addresses
are below `L`, and all block ends fit in a word of width `W`. -/
structure EmitPathGeometryCall (W L jStar depth : ℕ) (path : DecodedPath) (x : Data 32) : Prop where
  stageReg : x.regs 3 = jStar
  depthReg : x.regs 4 = depth
  sourceCount : x.regs 7 = nodeWorkspaceWords jStar depth
  depthPos : 0 < depth
  shape : GeometryWorkspace jStar depth path
  sourceWords : Block.HoldsList (x.regs 0) path.workspaceWords x.mem
  width : lagrangeWidth (jStar + depth) < W
  sourceFits : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth)
  geomFits : Fits W (x.regs 1 + emitPathGeometryWords jStar depth)
  ancestryFits : Fits W (x.regs 2 + 2 * depth)
  sourceBound : x.regs 0 + nodeWorkspaceWords jStar depth ≤ L
  geomBound : x.regs 1 + emitPathGeometryWords jStar depth ≤ L
  ancestryBound : x.regs 2 + 2 * depth ≤ L
  sourceAncestry : x.regs 0 + nodeWorkspaceWords jStar depth ≤ x.regs 2 ∨ x.regs 2 + 2 * depth ≤ x.regs 0
  sourceGeometry : x.regs 0 + nodeWorkspaceWords jStar depth ≤ x.regs 1 ∨
    x.regs 1 + emitPathGeometryWords jStar depth ≤ x.regs 0
  geomAncestry : x.regs 1 + emitPathGeometryWords jStar depth ≤ x.regs 2 ∨
    x.regs 2 + 2 * depth ≤ x.regs 1

private structure GeometryLoopRegs (jStar depth index : ℕ) (x : Data 32) : Prop where
  blocks : x.regs 8 = 2 ^ depth
  leafWidth : x.regs 9 = lagrangeWidth jStar
  indexReg : x.regs 10 = index
  one : x.regs 19 = 1
  zero : x.regs 20 = 0
  rootWidth : x.regs 21 = lagrangeWidth (jStar + depth)

private def geometryPositionRow (g jStar depth i : ℕ) : ℕ :=
  g + 2 ^ depth + i * lagrangeWidth jStar

private theorem geometryPositionRow_end {g jStar depth i : ℕ} (hi : i < 2 ^ depth) :
    geometryPositionRow g jStar depth i + lagrangeWidth jStar ≤ g + emitPathGeometryWords jStar depth := by
  have h := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  simp only [geometryPositionRow, emitPathGeometryWords]
  omega

private theorem geometryBeginTerminal_exec {W L jStar depth index : ℕ} (x : Data 32)
    (h : GeometryLoopRegs jStar depth index x) (hcount : x.regs 7 = nodeWorkspaceWords jStar depth)
    (hi : index < 2 ^ depth) (hfit : Fits W (x.regs 1 + emitPathGeometryWords jStar depth)) :
    ∃ y, ExecBounded W L geometryBeginTerminal x y 9 ∧
      GeometryDescentRegs jStar depth (x.regs 0) (x.regs 2) index y ∧
      y.regs 17 = geometryPositionRow (x.regs 1) jStar depth index ∧ y.mem = x.mem := by
  let prod := index * lagrangeWidth jStar
  have hrow := hfit.of_le ((Nat.le_add_right ..).trans (geometryPositionRow_end hi))
  have hprod := hrow.of_le (show prod ≤ geometryPositionRow (x.regs 1) jStar depth index by
    dsimp only [prod, geometryPositionRow]; omega)
  have hsum := hrow.of_le (show prod + 2 ^ depth ≤ geometryPositionRow (x.regs 1) jStar depth index by
    dsimp only [prod, geometryPositionRow]; omega)
  have heq : x.regs 1 + (prod + 2 ^ depth) = geometryPositionRow (x.regs 1) jStar depth index := by
    dsimp only [prod, geometryPositionRow]; omega
  obtain ⟨a, ha, hpost⟩ : ∃ a, ExecWithin W geometryBeginTerminal x a 9 ∧
      GeometryDescentRegs jStar depth (x.regs 0) (x.regs 2) index a ∧
      a.regs 17 = geometryPositionRow (x.regs 1) jStar depth index ∧ a.mem = x.mem := by
    unfold geometryBeginTerminal
    wram_exec [h.blocks, h.leafWidth, h.indexReg, h.rootWidth, prod, heq]
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> wram_simp [hcount, h.blocks, h.leafWidth, h.indexReg, h.one, h.zero, h.rootWidth]
    · wram_simp [h.blocks, h.leafWidth, h.indexReg, prod, heq]
    · rfl
  exact ⟨a, ExecBounded.of_execWithin_regOnly (by decide) ha, hpost⟩

private theorem geometryWriteAnswer_exec {W L : ℕ} (x : Data 32)
    (hfit : Fits W (x.regs 1 + x.regs 10)) (hbound : x.regs 1 + x.regs 10 < L) (hzero : x.regs 20 = 0) :
    ∃ y, ExecBounded W L geometryWriteAnswer x y 3 ∧ y.regs 28 = 0 ∧
      y.mem = Function.update x.mem (x.regs 1 + x.regs 10) (x.regs 30) := by
  let addr := x.regs 1 + x.regs 10
  let a := x.set 25 addr
  let b := a.write addr (x.regs 30)
  let y := b.set 28 0
  have ha : ExecBounded W L (.op (Op.bin .add 25 1 10) : Code Basis.standard 32) x a 1 :=
    ExecBounded.bin hfit
  have hb : ExecBounded W L (.op (.store 25 30) : Code Basis.standard 32) a b 1 := by
    have hf : a.regs 25 < L := by simpa only [a, Data.set_regs_self] using hbound
    simpa [a, b, Data.set_regs] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := a) (a := 25) (s := 30) hf)
  have hb20 : b.regs 20 = 0 := by wram_simp [b, a, hzero]
  have hy : ExecBounded W L (.op (.copy 28 20) : Code Basis.standard 32) b y 1 := by
    simpa only [y, hb20] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := b) (d := 28) (s := 20))
  exact ⟨y, ha.seq (hb.seq hy), Data.set_regs_self _ _ _, rfl⟩

private theorem geometryFinishTerminal_exec {W L : ℕ} (x : Data 32)
    (hmask : Fits W (x.regs 6 ||| x.regs 27)) (hi : Fits W (x.regs 10 + 1)) (hone : x.regs 19 = 1) :
    ∃ y, ExecBounded W L geometryFinishTerminal x y 2 ∧
      y.regs 6 = x.regs 6 ||| x.regs 27 ∧ y.regs 10 = x.regs 10 + 1 ∧ y.mem = x.mem := by
  obtain ⟨a, ha, hpost⟩ : ∃ a, ExecWithin W geometryFinishTerminal x a 2 ∧
      a.regs 6 = x.regs 6 ||| x.regs 27 ∧ a.regs 10 = x.regs 10 + 1 ∧ a.mem = x.mem := by
    unfold geometryFinishTerminal
    wram_exec [hone]
    wram_simp
  exact ⟨a, ExecBounded.of_execWithin_regOnly (by decide) ha, hpost⟩

private theorem geometryBranchAt_mem {jStar depth i : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) (hi : i < 2 ^ depth) :
    geometryBranchAt path i ∈ geometryBranches path := by
  unfold geometryBranchAt
  rw [List.getElem?_eq_getElem (h.branches.1 ▸ hi), Option.getD_some]
  exact List.getElem_mem _

private theorem geometryBranchMask_fits {jStar depth : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) {b : GeometryBranch} (hb : b ∈ geometryBranches path) :
    b.sharedMask < 2 ^ lagrangeWidth (jStar + depth) := by
  obtain ⟨heq, hbound⟩ := geometryBranch_shared_eq b.ancestors _ (h.branches.2 b hb).2.2.1
  change b.sharedMask = positionMask b.sharedPositions at heq
  rw [heq]
  exact positionMask_lt hbound

private theorem geometryTerminal_exec {W L jStar depth index : ℕ} {path : DecodedPath} {x : Data 32}
    (call : EmitPathGeometryCall W L jStar depth path x) (hreg : GeometryLoopRegs jStar depth index x)
    (hi : index < 2 ^ depth) (hmFit : Fits W (x.regs 6)) :
    let branch := geometryBranchAt path index
    let ansAddr := x.regs 1 + index
    let rowBase := geometryPositionRow (x.regs 1) jStar depth index
    let count := lagrangeWidth jStar
    ∃ y, ExecBounded W L geometryTerminal x y (22 + 5 * count + depth * (58 + 8 * count)) ∧
      y.regs 10 = index + 1 ∧ y.regs 6 = x.regs 6 ||| branch.sharedMask ∧ Fits W (y.regs 6) ∧
      y.mem ansAddr = branch.answer ∧ (∀ p < count, y.mem (rowBase + p) = branch.embed p) ∧
      (∀ p, p ≠ ansAddr → (p < rowBase ∨ rowBase + count ≤ p) →
        (p < x.regs 2 ∨ x.regs 2 + 2 * depth ≤ p) → y.mem p = x.mem p) := by
  dsimp only
  let branch := geometryBranchAt path index
  let ansAddr := x.regs 1 + index
  let rowBase := geometryPositionRow (x.regs 1) jStar depth index
  let count := lagrangeWidth jStar
  let sourceEnd := x.regs 0 + nodeWorkspaceWords jStar depth
  let geomEnd := x.regs 1 + emitPathGeometryWords jStar depth
  let ancEnd := x.regs 2 + 2 * depth
  have hrowEnd : rowBase + count ≤ geomEnd := geometryPositionRow_end hi
  have hansRow : ansAddr < rowBase := by dsimp only [ansAddr, rowBase, geometryPositionRow]; omega
  have hansEnd : ansAddr < geomEnd := by omega
  have hsrc (p : ℕ) (hp : x.regs 0 ≤ p) (hp' : p < sourceEnd) : p < x.regs 2 ∨ ancEnd ≤ p := by
    have h := call.sourceAncestry
    dsimp only [sourceEnd, ancEnd] at *
    omega
  have hStackNotGeom (p : ℕ) (hp : x.regs 2 ≤ p) (hp' : p < ancEnd) : p < x.regs 1 ∨ geomEnd ≤ p := by
    have h := call.geomAncestry
    dsimp only [geomEnd, ancEnd] at *
    omega
  have hrowBase : x.regs 1 ≤ rowBase := by dsimp only [rowBase, geometryPositionRow]; omega
  have hancestry := call.shape.branches.2 branch (geometryBranchAt_mem call.shape hi)
  obtain ⟨_, hbranchLen, hbranchFit, hbranchWidth⟩ := hancestry
  obtain ⟨a, ha, haRegs, ha17, haMem⟩ := geometryBeginTerminal_exec (W := W) (L := L) x hreg call.sourceCount hi call.geomFits
  obtain ⟨b, hb, hb16, hb15, hb30, hbAnc, hbFrame⟩ := geometryDescendLoop_exec (W := W) (L := L) a
    call.shape haRegs (by rw [haMem]; exact call.sourceWords) hi (fun hz => False.elim (by have := call.depthPos; omega))
    call.sourceFits call.sourceBound call.ancestryFits call.ancestryBound hsrc call.width
  have hab := ha.seq hb
  have hbAddr : b.regs 1 + b.regs 10 = ansAddr := by
    rw [hab.regs_eq (reg := 1) (by decide), hab.regs_eq (reg := 10) (by decide), hreg.indexReg]
  have hbZero := (hab.regs_eq (reg := 20) (by decide)).trans hreg.zero
  obtain ⟨c, hc, hc28, hcMem⟩ := geometryWriteAnswer_exec (W := W) (L := L) b
    (hbAddr ▸ call.geomFits.of_le hansEnd.le) (hbAddr ▸ hansEnd.trans_le call.geomBound) hbZero
  have habc := hab.seq hc
  have hc17 : c.regs 17 = rowBase := (hc.regs_eq (by decide)).trans
    ((hb.regs_eq (by decide)).trans ha17)
  have hcWidth := (habc.regs_eq (reg := 9) (by decide)).trans hreg.leafWidth
  have hcOne := (habc.regs_eq (reg := 19) (by decide)).trans hreg.one
  obtain ⟨d, hd, hdRow⟩ := geometryWritePositions_exec (W := W) (L := L) c hc17 hc28 hcWidth hcOne
    (call.geomFits.of_le hrowEnd) (hrowEnd.trans call.geomBound)
  let e := d.set 27 (d.regs 20)
  have he : ExecBounded W L (.op (.copy 27 20) : Code Basis.standard 32) d e 1 := ExecBounded.copy
  have hpre := habc.seq (hd.seq he)
  have he16 : e.regs 16 = x.regs 2 + 2 * branch.ancestors.length := by
    rw [hbranchLen]
    exact ((hd.seq he).regs_eq (by decide)).trans ((hc.regs_eq (by decide)).trans hb16)
  have he2 : e.regs 2 = x.regs 2 := hpre.regs_eq (by decide)
  have he17 : e.regs 17 = rowBase := (he.regs_eq (by decide)).trans hdRow.baseReg
  have he9 : e.regs 9 = count := (hpre.regs_eq (by decide)).trans hreg.leafWidth
  have he19 : e.regs 19 = 1 := (hpre.regs_eq (by decide)).trans hreg.one
  have he20 : e.regs 20 = 0 := (hpre.regs_eq (by decide)).trans hreg.zero
  have he15 : e.regs 15 = geometryLeafWidth branch.ancestors (lagrangeWidth (jStar + depth)) := by
    rw [hbranchWidth]
    exact ((hd.seq he).regs_eq (by decide)).trans ((hc.regs_eq (by decide)).trans hb15)
  have he27 : e.regs 27 = 0 := (Data.set_regs_self ..).trans ((hd.regs_eq (reg := 20) (by decide)).trans
    ((habc.regs_eq (reg := 20) (by decide)).trans hreg.zero))
  have heAnc : Block.HoldsList (x.regs 2) (ancestryWords branch.ancestors) e.mem := by
    refine hbAnc.frame ?_
    intro p hp hp'
    rw [ancestryWords_length, hbranchLen] at hp'
    have hout := hStackNotGeom p hp hp'
    change d.mem p = b.mem p
    rw [hdRow.frame p (by omega), hcMem, hbAddr, Function.update_of_ne (by dsimp only [ansAddr] at *; omega)]
  have heRow : ∀ p < count, e.mem (rowBase + p) = id p := hdRow.values
  obtain ⟨f, hf, _, _, hfMask, hfRow, hfFrame⟩ := geometryAscendLoop_exec (W := W) (L := L) e
    branch.ancestors id 0 hbranchFit call.width he16 he2 he17 he9 he19 he20 he15 he27 (Nat.two_pow_pos _)
    heAnc (by rw [hbranchLen]; exact call.ancestryBound) (by rw [hbranchLen]; exact call.ancestryFits)
    (hrowEnd.trans call.geomBound) (call.geomFits.of_le hrowEnd)
    (fun p hp hp' => by rw [hbranchLen] at hp'; have := hStackNotGeom p hp hp'; omega)
    heRow (fun p hp => by rwa [hbranchWidth])
  have hfMask' : f.regs 27 = branch.sharedMask := hfMask
  have hbranchMaskFit : Fits W branch.sharedMask :=
    (geometryBranchMask_fits call.shape (geometryBranchAt_mem call.shape hi)).trans_le
      (Nat.pow_le_pow_right two_pos call.width.le)
  have hpre' := hpre.seq hf
  have hf6 : f.regs 6 = x.regs 6 := hpre'.regs_eq (by decide)
  have hf10 : f.regs 10 = index := (hpre'.regs_eq (by decide)).trans hreg.indexReg
  have hmaskFit : Fits W (f.regs 6 ||| f.regs 27) := by
    rw [hf6, hfMask']
    exact Nat.or_lt_two_pow hmFit hbranchMaskFit
  have hindexFit : Fits W (index + 1) := call.geomFits.of_le (by
    dsimp only [geomEnd, emitPathGeometryWords] at *; omega)
  obtain ⟨y, hy, hy6, hy10, hyMem⟩ := geometryFinishTerminal_exec (W := W) (L := L) f hmaskFit
    (hf10 ▸ hindexFit) ((hpre'.regs_eq (by decide)).trans hreg.one)
  have hrun : ExecBounded W L geometryTerminal x y (22 + 5 * count + depth * (58 + 8 * count)) := by
    have hexe := ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq hy)))))
    rw [hbranchLen] at hexe
    exact hexe.mono (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm (8 * count) depth]; omega)
  refine ⟨y, hrun, by rwa [hf10] at hy10, by rwa [hf6, hfMask'] at hy6,
    by rw [hy6]; exact hmaskFit, ?_, ?_, ?_⟩
  · rw [hyMem, hfFrame ansAddr (Or.inl hansRow)]
    change d.mem ansAddr = branch.answer
    rw [hdRow.frame ansAddr (Or.inl hansRow), hcMem, hbAddr, Function.update_self]
    exact hb30
  · intro p hp
    rw [hyMem]
    exact hfRow p hp
  · intro p hp hrow hstack
    rw [hyMem, hfFrame p hrow]
    change d.mem p = x.mem p
    rw [hdRow.frame p hrow, hcMem, hbAddr, Function.update_of_ne hp, hbFrame p hstack, haMem]

/-- Geometry emission preserves each memory word outside its output and ancestry blocks. -/
def EmitPathGeometryFrame (jStar depth : ℕ) (before after : Data 32) : Prop :=
  ∀ p, (p < before.regs 1 ∨ before.regs 1 + emitPathGeometryWords jStar depth ≤ p) →
    (p < before.regs 2 ∨ before.regs 2 + 2 * depth ≤ p) → after.mem p = before.mem p

private def geometryStaticRegisters : List (Fin 32) := [0, 1, 2, 3, 4, 7]

private theorem geometryStaticRegisters_preserves {reg : Fin 32} (h : reg ∈ geometryStaticRegisters) :
    geometryInitialize.Preserves reg ∧ geometryTerminal.Preserves reg := by
  simp only [geometryStaticRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem EmitPathGeometryCall.frame {W L jStar depth : ℕ} {x y : Data 32} {path : DecodedPath}
    (call : EmitPathGeometryCall W L jStar depth path x)
    (hr : ∀ r ∈ geometryStaticRegisters, y.regs r = x.regs r)
    (hm : EmitPathGeometryFrame jStar depth x y) : EmitPathGeometryCall W L jStar depth path y := by
  have h0 := hr 0 (by decide)
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have h3 := hr 3 (by decide)
  have h4 := hr 4 (by decide)
  have h7 := hr 7 (by decide)
  have hmem : Block.HoldsList (x.regs 0) path.workspaceWords y.mem := by
    refine call.sourceWords.frame ?_
    intro p hp hp'
    have hg := call.sourceGeometry
    have hs := call.sourceAncestry
    rw [call.shape.length_words] at hp'
    exact hm p (by omega) (by omega)
  exact ⟨h3.trans call.stageReg, h4.trans call.depthReg, h7.trans call.sourceCount,
    call.depthPos, call.shape, h0 ▸ hmem, call.width, h0 ▸ call.sourceFits, h1 ▸ call.geomFits,
    h2 ▸ call.ancestryFits, h0 ▸ call.sourceBound, h1 ▸ call.geomBound, h2 ▸ call.ancestryBound,
    by rw [h0, h2]; exact call.sourceAncestry, by rw [h0, h1]; exact call.sourceGeometry,
    by rw [h1, h2]; exact call.geomAncestry⟩

private def geometryMaskPrefix (path : DecodedPath) (i : ℕ) : ℕ :=
  (((geometryBranches path).take i).map GeometryBranch.sharedMask).foldl (· ||| ·) 0

private theorem geometryMaskPrefix_succ {jStar depth i : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) (hi : i < 2 ^ depth) :
    geometryMaskPrefix path (i + 1) = geometryMaskPrefix path i ||| (geometryBranchAt path i).sharedMask := by
  have hi' : i < (geometryBranches path).length := h.branches.1 ▸ hi
  simp only [geometryMaskPrefix, geometryBranchAt, List.take_succ_eq_append_getElem hi',
    List.getElem?_eq_getElem hi', Option.getD_some, List.map_append, List.map_cons, List.map_nil,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_or_eq_or_foldr (xs : List ℕ) (m : ℕ) :
    xs.foldl (· ||| ·) m = m ||| xs.foldr (· ||| ·) 0 := by
  induction xs generalizing m with
  | nil => simp
  | cons v more ih => simp [ih, Nat.or_assoc]

private theorem geometryMaskPrefix_full {jStar depth : ℕ} {path : DecodedPath}
    (h : GeometryWorkspace jStar depth path) : geometryMaskPrefix path (2 ^ depth) = path.sharedMask := by
  rw [geometryMaskPrefix, ← h.branches.1, List.take_length, foldl_or_eq_or_foldr, Nat.zero_or]
  exact geometryBranches_sharedMask path (lagrangeWidth (jStar + depth)) (fun b hb => (h.branches.2 b hb).2.2.1)

private theorem holdsList_geometryPositionRows {mem : ℕ → ℕ} {base count : ℕ}
    (branches : List GeometryBranch)
    (h : ∀ i (hi : i < branches.length) p, p < count →
      mem (base + i * count + p) = branches[i].embed p) :
    Block.HoldsList base (branches.flatMap fun b => (List.range count).map b.embed) mem := by
  induction branches generalizing base with
  | nil => exact Block.holdsList_nil _ _
  | cons b more ih =>
    rw [List.flatMap_cons, Block.holdsList_append_iff]
    constructor
    · intro p
      have hp : p.val < count := by simpa using p.isLt
      change mem (base + p.val) = ((List.range count).map b.embed)[p.val]
      rw [List.getElem_map, List.getElem_range]
      have hm := h 0 (by simp) p.val hp
      change mem (base + 0 * count + p.val) = b.embed p.val at hm
      simpa only [zero_mul, Nat.add_zero] using hm
    · rw [List.length_map, List.length_range]
      apply ih
      intro i hi p hp
      have heq : base + count + i * count + p = base + (i + 1) * count + p := by rw [Nat.succ_mul]; omega
      rw [heq]
      exact h (i + 1) (by simpa using hi) p hp

private theorem holdsList_geometryWords {jStar depth g : ℕ} {path : DecodedPath} {mem : ℕ → ℕ}
    (shape : GeometryWorkspace jStar depth path)
    (ha : ∀ i, i < 2 ^ depth → mem (g + i) = (geometryBranchAt path i).answer)
    (hp : ∀ i, i < 2 ^ depth → ∀ p < lagrangeWidth jStar,
      mem (geometryPositionRow g jStar depth i + p) = (geometryBranchAt path i).embed p) :
    Block.HoldsList g (path.geometryWords jStar) mem := by
  rw [DecodedPath.geometryWords, ← geometryBranches_answers, ← geometryBranches_positions, Block.holdsList_append_iff]
  constructor
  · intro i
    have hi : i.val < (geometryBranches path).length := by simpa using i.isLt
    have hm := ha i.val (shape.branches.1 ▸ hi)
    change mem (g + i.val) = ((geometryBranches path).map GeometryBranch.answer)[i.val]
    simpa only [geometryBranchAt, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map] using hm
  · rw [List.length_map, shape.branches.1]
    change Block.HoldsList (g + 2 ^ depth) ((geometryBranches path).flatMap
      fun b => (List.range (lagrangeWidth jStar)).map b.embed) mem
    apply holdsList_geometryPositionRows
    intro i hi p hp'
    have hm := hp i (shape.branches.1 ▸ hi) p hp'
    simpa only [geometryPositionRow, geometryBranchAt, List.getElem?_eq_getElem hi, Option.getD_some] using hm

private structure GeometryLoopState (W jStar depth index : ℕ) (path : DecodedPath) (initial x : Data 32) : Prop where
  regs : GeometryLoopRegs jStar depth index x
  staticRegs : ∀ r ∈ geometryStaticRegisters, x.regs r = initial.regs r
  rootAnswer : x.regs 5 = path.answerMask
  shared : x.regs 6 = geometryMaskPrefix path index
  sharedFits : Fits W (x.regs 6)
  answers : ∀ i < index, x.mem (initial.regs 1 + i) = (geometryBranchAt path i).answer
  positions : ∀ i < index, ∀ p < lagrangeWidth jStar,
    x.mem (geometryPositionRow (initial.regs 1) jStar depth i + p) = (geometryBranchAt path i).embed p
  frame : EmitPathGeometryFrame jStar depth initial x

private theorem geometryLoopState_step {W L jStar depth index : ℕ} {path : DecodedPath} {initial x : Data 32}
    (call : EmitPathGeometryCall W L jStar depth path initial)
    (state : GeometryLoopState W jStar depth index path initial x) (hi : index < 2 ^ depth) :
    ∃ y, ExecBounded W L geometryTerminal x y
      (22 + 5 * lagrangeWidth jStar + depth * (58 + 8 * lagrangeWidth jStar)) ∧
      GeometryLoopState W jStar depth (index + 1) path initial y := by
  let g := initial.regs 1
  let s := initial.regs 2
  let row (i : ℕ) := geometryPositionRow g jStar depth i
  let w := lagrangeWidth jStar
  have h1 : x.regs 1 = g := state.staticRegs 1 (by decide)
  have h2 : x.regs 2 = s := state.staticRegs 2 (by decide)
  have hcall := call.frame state.staticRegs state.frame
  obtain ⟨y, hy, hy10, hy6, hyFit, hyAns, hyRow, hyMem⟩ := geometryTerminal_exec hcall state.regs hi state.sharedFits
  simp only [h1, h2] at hyAns hyRow hyMem
  change ∀ p, p ≠ g + index → (p < row index ∨ row index + w ≤ p) →
    (p < s ∨ s + 2 * depth ≤ p) → y.mem p = x.mem p at hyMem
  have hrowEnd : row index + w ≤ g + emitPathGeometryWords jStar depth := geometryPositionRow_end hi
  have hgAnc : g + emitPathGeometryWords jStar depth ≤ s ∨ s + 2 * depth ≤ g := call.geomAncestry
  have hBefore (i : ℕ) (hi' : i < index) : row i + w ≤ row index := by
    have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi')
    rw [Nat.succ_mul] at h
    dsimp only [row, geometryPositionRow, w] at h ⊢
    omega
  have hge (i : ℕ) : g + 2 ^ depth ≤ row i := by dsimp only [row, geometryPositionRow]; omega
  have hAnsBefore : g + index < row index := by have := hge index; omega
  have hAncOutside (p : ℕ) (hp : g ≤ p) (hp' : p < g + emitPathGeometryWords jStar depth) :
      p < s ∨ s + 2 * depth ≤ p := by omega
  refine ⟨y, hy, ?_, ?_, ?_, ?_, hyFit, ?_, ?_, ?_⟩
  · exact ⟨(hy.regs_eq (by decide)).trans state.regs.blocks, (hy.regs_eq (by decide)).trans state.regs.leafWidth,
      hy10, (hy.regs_eq (by decide)).trans state.regs.one, (hy.regs_eq (by decide)).trans state.regs.zero,
      (hy.regs_eq (by decide)).trans state.regs.rootWidth⟩
  · intro r hr
    exact (hy.regs_eq (geometryStaticRegisters_preserves hr).2).trans (state.staticRegs r hr)
  · exact (hy.regs_eq (by decide)).trans state.rootAnswer
  · rw [hy6, state.shared, geometryMaskPrefix_succ call.shape hi]
  · intro i hi'
    by_cases eq : i = index
    · simpa only [eq] using hyAns
    · have hlt : i < index := by omega
      have hgEnd : g + i < g + emitPathGeometryWords jStar depth := by
        dsimp only [emitPathGeometryWords]; omega
      rw [hyMem _ (by omega) (Or.inl (by omega)) (hAncOutside _ (by omega) hgEnd), state.answers i hlt]
  · intro i hi' p hp
    by_cases eq : i = index
    · simpa only [eq] using hyRow p hp
    · have hlt : i < index := by omega
      have hrow' := hBefore i hlt
      have hlow := hge i
      change y.mem (row i + p) = _
      rw [hyMem _ (by omega) (Or.inl (by omega)) (hAncOutside _ (by omega) (by omega)), state.positions i hlt p hp]
  · intro p hg hs
    have hg' : p < g ∨ g + emitPathGeometryWords jStar depth ≤ p := hg
    have hgAns : g + index < g + emitPathGeometryWords jStar depth := by
      dsimp only [emitPathGeometryWords]; omega
    rw [hyMem p (by omega) (by have := hge index; omega) hs, state.frame p hg hs]

private theorem geometryRootAnswer {W L jStar depth : ℕ} {path : DecodedPath} {x : Data 32}
    (call : EmitPathGeometryCall W L jStar depth path x) : x.mem (x.regs 0 + 4) = path.answerMask := by
  cases depth with
  | zero => exact False.elim (Nat.not_lt_zero _ call.depthPos)
  | succ depth =>
    cases path with
    | terminal a => exact False.elim call.shape
    | node row left right =>
      have hroot := (Block.holdsList_append_iff.mp (geometryWorkspaceWords_node row left right ▸ call.sourceWords)).1
      have h4 : 4 < row.words.length := by rw [DecodedNode.length_words]; omega
      simpa [DecodedNode.words, DecodedPath.answerMask] using hroot.get 4 h4

/-- Emit the exact decoded geometry using only the three reserved blocks. The row of terminal
positions begins at `x.regs 1 + 2 ^ depth`, directly after the terminal answer masks. -/
theorem emitPathGeometryCode_execBounded {W L jStar depth : ℕ} {path : DecodedPath} {x : Data 32}
    (call : EmitPathGeometryCall W L jStar depth path x) :
    ∃ y, ExecBounded W L emitPathGeometryCode x y (emitPathGeometryBudget jStar depth) ∧
      y.regs 5 = path.answerMask ∧ y.regs 6 = path.sharedMask ∧
      Block.HoldsList (x.regs 1) (path.geometryWords jStar) y.mem ∧
      EmitPathGeometryFrame jStar depth x y := by
  let d := 2 ^ depth
  let w := lagrangeWidth jStar
  let cost := 22 + 5 * w + depth * (58 + 8 * w)
  have hs : 4 < nodeWorkspaceWords jStar depth := by
    cases depth with
    | zero => have := call.depthPos; omega
    | succ n => simp only [nodeWorkspaceWords]; omega
  obtain ⟨a, ha, ha5, ha6, ha8, ha9, ha10, ha19, ha20, ha21, haMem⟩ := geometryInitialize_exec (W := W) (L := L) x
    call.stageReg call.depthReg call.width (by have := call.sourceBound; omega)
    (call.sourceFits.of_le (by omega))
  have state : GeometryLoopState W jStar depth 0 path x a := by
    refine ⟨⟨ha8, ha9, ha10, ha19, ha20, ha21⟩, ?_, ha5.trans (geometryRootAnswer call),
      ha6, ha6 ▸ Nat.two_pow_pos W, ?_, ?_, ?_⟩
    · intro r hr
      exact ha.regs_eq (geometryStaticRegisters_preserves hr).1
    · intro i hi
      omega
    · intro i hi
      omega
    · intro p _ _
      rw [haMem]
  let I (n : ℕ) (_ : Unit) (b : Data 32) := n ≤ d ∧ GeometryLoopState W jStar depth (d - n) path x b
  have hI : I d () a := ⟨le_rfl, by simpa only [Nat.sub_self] using state⟩
  obtain ⟨y, hy, hyEnd⟩ := ExecBounded.loop_invariant_state_additive
    (L := L) (cond := .lt 10 8) (code := geometryTerminal) (C := 0) (D := cost)
    I id (fun _ => 0)
    (by
      intro _ b hb
      simp [Cond.holds_lt, hb.2.regs.indexReg, hb.2.regs.blocks, d])
    (by
      intro n _ b hb
      have hn := hb.1
      let i := d - (n + 1)
      have hi : i < d := by dsimp only [i]; omega
      have hstate : GeometryLoopState W jStar depth i path x b := hb.2
      refine ⟨by rw [Cond.holds_lt, hstate.regs.indexReg, hstate.regs.blocks]; exact hi, ?_⟩
      obtain ⟨c, hc, hcState⟩ := geometryLoopState_step call hstate hi
      have he : i + 1 = d - n := by dsimp only [i]; omega
      refine ⟨c, by simpa only [Nat.zero_mul, Nat.zero_add, cost, w] using hc, ⟨by omega, ?_⟩⟩
      simpa only [← he] using hcState)
    (s := ()) hI
  have hfinal : GeometryLoopState W jStar depth d path x y := by simpa only [Nat.sub_zero] using hyEnd.2
  have hcost : ExecBounded W L emitPathGeometryCode x y (emitPathGeometryBudget jStar depth) := by
    refine (ha.seq hy).mono ?_
    have heq : cost + 2 = 24 + 5 * w + depth * (58 + 8 * w) := by dsimp only [cost]; omega
    simp only [emitPathGeometryBudget, Nat.zero_mul, Nat.zero_add, heq, d, w]
    rw [Nat.mul_comm _ (2 ^ depth)]
    omega
  refine ⟨y, hcost, hfinal.rootAnswer, hfinal.shared.trans (geometryMaskPrefix_full call.shape), ?_, hfinal.frame⟩
  exact holdsList_geometryWords call.shape hfinal.answers hfinal.positions

end DesignPIR.Lib.Summaries
