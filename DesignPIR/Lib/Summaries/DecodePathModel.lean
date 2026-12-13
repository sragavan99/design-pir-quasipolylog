import DesignPIR.Lib.Summaries.TraceCode
import DesignPIR.Lib.Summaries.NodeChoice
import DesignPIR.Lib.Summaries.CyclePosition
import DesignPIR.Lib.Summaries.ChildSlots
import DesignPIR.Lib.Summaries.DepositMask

/-! Logical-length parser and geometry for the packed preorder trace. -/

namespace DesignPIR.Lib.Summaries

open RamKit

/-- A read of a little-endian field, parameterized by a bit offset and a width. -/
abbrev TraceFieldReader := ℕ → ℕ → ℕ

/-- Convert a zero-based position list to the membership mask in the ambient positions. -/
def positionMask (positions : List ℕ) : ℕ := positions.foldl (fun mask p => mask ||| (1 <<< p)) 0

/-- One lowering row in the arithmetic workspace, with uncompressed masks. -/
structure DecodedLowering where
  keep : Bool
  current : ℕ
  next : ℕ
  subset : ℕ
  node : ℕ

/-- The nine header fields and subsequent lowering rows of a decoded nonterminal node. -/
structure DecodedNode where
  precedingStage : ℕ
  pivot : ℕ
  leftAnswer : ℕ
  rightAnswer : ℕ
  finalAnswer : ℕ
  liftedAnswer : ℕ
  basisIndex : ℕ
  leftPoint : ℕ
  rightPoint : ℕ
  lowerings : List DecodedLowering

/-- One lowering field has one keep bit, two compact masks, and a node index. -/
def decodeLoweringRow (read : TraceFieldReader) (j step start current : ℕ) : Option DecodedLowering :=
  let small := 2 * j + 1
  let nextIndicator := read (start + 1) small
  let subsetIndicator := read (start + 1 + small) small
  let node := read (start + 1 + 2 * small) (2 * j + 3)
  let ℓ := 2 * (j + 1) - 1 - step
  let width := lagrangeWidth (j + 1)
  let (next, count) := depositMask current nextIndicator width
  if read start 1 = 1 then
    if count < ℓ ∧ nextIndicator = 0 ∧ subsetIndicator = 0 ∧ node = 0 then
      some ⟨true, current, current, 0, 0⟩
    else none
  else
    let (subset, _) := depositMask current subsetIndicator width
    if count = ℓ ∧ nextIndicator >>> count = 0 ∧ subsetIndicator >>> count = 0 ∧
        next ≠ current ∧ subset &&& next = subset ∧ node < loweringNodeCount (j + 1) ℓ then
      some ⟨false, current, next, subset, node⟩
    else none

def decodeLoweringRows (read : TraceFieldReader) (j start : ℕ) :
    (step left current : ℕ) → Option (List DecodedLowering × ℕ)
  | _, 0, current => some ([], current)
  | step, left + 1, current => do
    let row ← decodeLoweringRow read j step (start + step * (6 * (j + 1))) current
    let (later, last) ← decodeLoweringRows read j start (step + 1) left row.next
    return (row :: later, last)

/-- Read and validate a stage label at `start`. All loops use the logical stage parameter
and the preceding and current design widths. -/
def decodeNode (read : TraceFieldReader) (j start : ℕ) : Option DecodedNode := do
  let pivot := read start (j + 2)
  if pivot ≥ lagrangeWidth (j + 1) then none else do
    let leftStart := start + (j + 2)
    let leftFields := List.ofFn fun i : Fin j => read (leftStart + i.val * (j + 1)) (j + 1)
    let left ← decodeChildSlots (lagrangeWidth j) leftFields
    let rightStart := leftStart + j * (j + 1)
    let rightFields := List.ofFn fun i : Fin j => read (rightStart + i.val * (j + 1)) (j + 1)
    let right ← decodeChildSlots (lagrangeWidth j) rightFields
    let w := lagrangeWidth j
    let lifted := positionMask (pivot :: (left.map (cyclePosition w pivot 0)) ++
      (right.map (cyclePosition w pivot 1)))
    let lowerStart := rightStart + j * (j + 1)
    let (lowerings, answer) ← decodeLoweringRows read j lowerStart 0 j lifted
    let basisStart := lowerStart + j * (6 * (j + 1))
    let i := read basisStart (j + 4)
    let leftPoint := read (basisStart + (j + 4)) (2 * j + 4)
    let rightPoint := read (basisStart + (j + 4) + (2 * j + 4)) (2 * j + 4)
    if i < stageFieldDegree (j + 1) ∧ leftPoint < childNodeCount j ∧ rightPoint < childNodeCount j then
      return ⟨j, pivot, positionMask left, positionMask right, answer, lifted, i, leftPoint, rightPoint, lowerings⟩
    else none

/-- The five consecutive words written for an arithmetic lowering row. -/
def DecodedLowering.words (row : DecodedLowering) : List ℕ :=
  [row.keep.toNat, row.current, row.next, row.subset, row.node]

@[simp] theorem DecodedLowering.length_words (row : DecodedLowering) :
    row.words.length = 5 := rfl

/-- The nine header words, followed by the lowering rows in scheduled order. -/
def DecodedNode.words (row : DecodedNode) : List ℕ :=
  [row.precedingStage, row.pivot, row.leftAnswer, row.rightAnswer, row.finalAnswer,
    row.liftedAnswer, row.basisIndex, row.leftPoint, row.rightPoint] ++
    row.lowerings.flatMap DecodedLowering.words

@[simp] theorem DecodedNode.length_words (row : DecodedNode) :
    row.words.length = 9 + 5 * row.lowerings.length := by
  simp only [words, List.length_append, List.length_cons, List.length_nil]
  congr 1
  induction row.lowerings with
  | nil => rfl
  | cons row more ih => simp [List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm]

/-- The exact preorder workspace size at a given depth. A terminal uses no words. -/
def nodeWorkspaceWords (jStar : ℕ) : ℕ → ℕ
  | 0 => 0
  | depth + 1 => 9 + 5 * (jStar + depth) + 2 * nodeWorkspaceWords jStar depth

/-- A decoded tree stores the answer mask at a terminal and a parsed arithmetic row at each
nonterminal. Traversal is in preorder. -/
inductive DecodedPath where
  | terminal (answer : ℕ)
  | node (header : DecodedNode) (left right : DecodedPath)

/-- A child must produce exactly the answer mask the parent named. A root has no expected mask. -/
def decodePath (read : TraceFieldReader) (jStar : ℕ) :
    (depth start : ℕ) → Option ℕ → Option DecodedPath
  | 0, _, expected => some (.terminal (expected.getD 0))
  | depth + 1, start, expected => do
    let j := jStar + depth
    let row ← decodeNode read j start
    if expected.all (· == row.finalAnswer) then do
      let leftStart := start + stageCodeLength (j + 1)
      let rightStart := leftStart + traceCodeLength jStar depth
      let left ← decodePath read jStar depth leftStart (some row.leftAnswer)
      let right ← decodePath read jStar depth rightStart (some row.rightAnswer)
      return .node row left right
    else none

/-- The arithmetic rows as written to workspace, in preorder. -/
def DecodedPath.preorderRows : DecodedPath → List DecodedNode
  | .terminal _ => []
  | .node row left right => row :: left.preorderRows ++ right.preorderRows

/-- Arithmetic scratch after successful decoding. Right subtree rows immediately follow
the left subtree rows. -/
def DecodedPath.workspaceWords (path : DecodedPath) : List ℕ :=
  path.preorderRows.flatMap DecodedNode.words

/-- Each decoded terminal contributes its answer mask, in left-before-right order. -/
def DecodedPath.terminalAnswers : DecodedPath → List ℕ
  | .terminal answer => [answer]
  | .node _ left right => left.terminalAnswers ++ right.terminalAnswers

/-- The row of top-stage embeddings for every terminal, in the same order as the answer masks. -/
def DecodedPath.terminalPositions (jStar : ℕ) : DecodedPath → List (List ℕ)
  | .terminal _ => [List.range (lagrangeWidth jStar)]
  | .node row left right =>
    let w := lagrangeWidth row.precedingStage
    (left.terminalPositions jStar).map (List.map (cyclePosition w row.pivot 0)) ++
      (right.terminalPositions jStar).map (List.map (cyclePosition w row.pivot 1))

/-- The lifted answer sets are carried to the root in the same cycle blocks as terminals. -/
def DecodedPath.sharedPositions : DecodedPath → List ℕ
  | .terminal _ => []
  | .node row left right =>
    let w := lagrangeWidth row.precedingStage
    ((List.range (lagrangeWidth (row.precedingStage + 1))).filter fun p => row.liftedAnswer.testBit p) ++
      left.sharedPositions.map (cyclePosition w row.pivot 0) ++
      right.sharedPositions.map (cyclePosition w row.pivot 1)

/-- The geometry region consists of answer masks followed by terminal-major position rows. -/
def DecodedPath.geometryWords (jStar : ℕ) (path : DecodedPath) : List ℕ :=
  path.terminalAnswers ++ (path.terminalPositions jStar).flatten

end DesignPIR.Lib.Summaries
