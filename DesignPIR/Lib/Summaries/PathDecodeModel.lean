import DesignPIR.Lib.Summaries.NodeParts
import DesignPIR.Lib.SummariesAlt.PathDecodeStack

/-! Mathematical worklist for preorder traversal of a packed label. -/

namespace DesignPIR.Lib.Summaries

/-- Changing words outside the node label does not change the result of decoding it. -/
theorem decodeNode_congr_mem {W base start j : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i < stageCodeLength (j + 1),
      a (base + (start + i) / W) = b (base + (start + i) / W)) :
    decodeNode (fun p c => readField W base p c a) j start =
      decodeNode (fun p c => readField W base p c b) j start := by
  rw [nodeCodeLength_eq_fields] at h
  have hfield (offset width : ℕ)
      (hwidth : offset + width ≤ nodePrefixBits j + nodeLoweringBits j + nodeSuffixBits j) :
      readField W base (start + offset) width a = readField W base (start + offset) width b := by
    apply readField_congr_mem
    intro i hi
    rw [Nat.add_assoc]
    exact h _ (by omega)
  have hprefix : decodeNodePrefix (fun p c => readField W base p c a) j start =
      decodeNodePrefix (fun p c => readField W base p c b) j start := by
    have hp := hfield 0 (j + 2) (by unfold nodePrefixBits; omega)
    have hs (i : Fin j) : i.val * (j + 1) + (j + 1) ≤ j * (j + 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    have hl : (List.ofFn fun i : Fin j => readField W base
        (start + (j + 2) + i.val * (j + 1)) (j + 1) a) =
        (List.ofFn fun i : Fin j => readField W base
          (start + (j + 2) + i.val * (j + 1)) (j + 1) b) := by
      apply congrArg List.ofFn
      funext i
      simpa only [Nat.add_assoc] using hfield (j + 2 + i.val * (j + 1)) (j + 1)
        (by have := hs i; unfold nodePrefixBits; omega)
    have hr : (List.ofFn fun i : Fin j => readField W base
        (start + (j + 2) + j * (j + 1) + i.val * (j + 1)) (j + 1) a) =
        (List.ofFn fun i : Fin j => readField W base
          (start + (j + 2) + j * (j + 1) + i.val * (j + 1)) (j + 1) b) := by
      apply congrArg List.ofFn
      funext i
      simpa only [Nat.add_assoc] using hfield (j + 2 + j * (j + 1) + i.val * (j + 1)) (j + 1)
        (by have := hs i; unfold nodePrefixBits; omega)
    simp only [Nat.add_zero] at hp
    simp only [decodeNodePrefix]
    rw [hp, hl, hr]
  have hrows (step left current : ℕ) (hcount : step + left ≤ j) :
      decodeLoweringRows (fun p c => readField W base p c a) j (start + nodePrefixBits j) step left current =
        decodeLoweringRows (fun p c => readField W base p c b) j (start + nodePrefixBits j) step left current := by
    induction left generalizing step current with
    | zero => rfl
    | succ left ih =>
      have hstep : step + 1 ≤ j := by omega
      have hmul := Nat.mul_le_mul_right (6 * (j + 1)) hstep
      rw [Nat.succ_mul] at hmul
      have heq : decodeLoweringRow (fun p c => readField W base p c a) j step
          (start + nodePrefixBits j + step * (6 * (j + 1))) current =
          decodeLoweringRow (fun p c => readField W base p c b) j step
            (start + nodePrefixBits j + step * (6 * (j + 1))) current := by
        apply decodeLoweringRow_congr_mem
        intro i hi
        simpa only [Nat.add_assoc] using h (nodePrefixBits j + step * (6 * (j + 1)) + i)
          (by unfold nodeLoweringBits; omega)
      simp only [decodeLoweringRows, heq]
      congr 1
      funext row
      rw [ih _ _ (by omega)]
  have hsuffix : decodeNodeSuffix (fun p c => readField W base p c a) j
      (start + nodePrefixBits j + nodeLoweringBits j) =
      decodeNodeSuffix (fun p c => readField W base p c b) j
        (start + nodePrefixBits j + nodeLoweringBits j) := by
    apply decodeNodeSuffix_congr_mem
    intro i hi
    simpa only [Nat.add_assoc] using h (nodePrefixBits j + nodeLoweringBits j + i) (by omega)
  rw [decodeNode_eq_parts, decodeNode_eq_parts, hprefix, hsuffix]
  congr 1
  funext front
  rw [hrows 0 j front.liftedAnswer (by omega)]

/-- The decoded node has one lowering row per scheduled step. -/
theorem decodeNode_length_words {read : TraceFieldReader} {j start : ℕ} {row : DecodedNode}
    (h : decodeNode read j start = some row) : row.words.length = 9 + 5 * j := by
  rw [decodeNode_eq_parts] at h
  cases hf : decodeNodePrefix read j start with
  | none => simp [hf] at h
  | some front =>
    cases hl : decodeLoweringRows read j (start + nodePrefixBits j) 0 j front.liftedAnswer with
    | none => simp [hf, hl] at h
    | some rows =>
      obtain ⟨rows, answer⟩ := rows
      cases ht : decodeNodeSuffix read j (start + nodePrefixBits j + nodeLoweringBits j) with
      | none => simp [hf, ht] at h
      | some tail =>
        simp [hf, hl, ht] at h
        subst row
        rw [DecodedNode.length_words, length_decodeLoweringRows hl]

/-- A root has no expected mask, while a child must match its parent's mask. -/
def PathDecodeFrame.expected (frame : PathDecodeFrame) : Option ℕ :=
  if frame.requireExpected then some frame.expectedAnswerMask else none

/-- The pending subtrees use a single bit cursor and emit consecutive workspace words.
The head of the list is the next subtree. -/
def decodePendingWords (read : TraceFieldReader) (jStar : ℕ) :
    List PathDecodeFrame → ℕ → Option (List ℕ)
  | [], _ => some []
  | frame :: later, start => do
    let path ← decodePath read jStar frame.depth start frame.expected
    let words ← decodePendingWords read jStar later (start + traceCodeLength jStar frame.depth)
    return path.workspaceWords ++ words

@[simp] theorem decodePendingWords_nil (read : TraceFieldReader) (jStar start : ℕ) :
    decodePendingWords read jStar [] start = some [] := rfl

theorem decodePendingWords_terminal (read : TraceFieldReader) (jStar start mask : ℕ)
    (required : Bool) (later : List PathDecodeFrame) :
    decodePendingWords read jStar (⟨0, mask, required⟩ :: later) start =
      decodePendingWords read jStar later start := by
  simp [decodePendingWords, traceCodeLength, decodePath, DecodedPath.workspaceWords, DecodedPath.preorderRows]

theorem decodePendingWords_reject {read : TraceFieldReader} {jStar depth start mask : ℕ}
    {required : Bool} {later : List PathDecodeFrame}
    (h : decodeNode read (jStar + depth) start = none) :
    decodePendingWords read jStar (⟨depth + 1, mask, required⟩ :: later) start = none := by
  simp [decodePendingWords, decodePath, h]

theorem decodePendingWords_mismatch {read : TraceFieldReader} {jStar depth start mask : ℕ}
    {later : List PathDecodeFrame} {row : DecodedNode}
    (h : decodeNode read (jStar + depth) start = some row) (hm : mask ≠ row.finalAnswer) :
    decodePendingWords read jStar (⟨depth + 1, mask, true⟩ :: later) start = none := by
  simp [decodePendingWords, decodePath, PathDecodeFrame.expected, h, hm]

/-- The next decoded node contributes its words immediately. Its two children become
the first two pending tasks, with the left child visited first. -/
theorem decodePendingWords_node {read : TraceFieldReader} {jStar depth start mask : ℕ}
    {required : Bool} {later : List PathDecodeFrame} {row : DecodedNode}
    (h : decodeNode read (jStar + depth) start = some row)
    (hm : required = true → mask = row.finalAnswer) :
    decodePendingWords read jStar (⟨depth + 1, mask, required⟩ :: later) start =
      (decodePendingWords read jStar (⟨depth, row.leftAnswer, true⟩ ::
        ⟨depth, row.rightAnswer, true⟩ :: later) (start + stageCodeLength (jStar + depth + 1))).map
        (row.words ++ ·) := by
  have ha : (if required = true then some mask else none).all (· == row.finalAnswer) = true := by
    cases required <;> simp [hm]
  simp only [decodePendingWords, decodePath, h, PathDecodeFrame.expected, ↓reduceIte]
  let leftStart := start + stageCodeLength (jStar + depth + 1)
  let rightStart := leftStart + traceCodeLength jStar depth
  have hs : start + traceCodeLength jStar (depth + 1) = rightStart + traceCodeLength jStar depth := by
    dsimp [rightStart, leftStart, traceCodeLength]
    omega
  rw [hs]
  cases hl : decodePath read jStar depth leftStart (some row.leftAnswer) with
  | none => simp [leftStart] at hl; simp [hl]
  | some left =>
    cases hr : decodePath read jStar depth rightStart (some row.rightAnswer) with
    | none => simp [rightStart, leftStart] at hl hr; simp [hl, hr]
    | some right =>
      simp [rightStart, leftStart] at hl hr
      simp [hl, hr, rightStart, leftStart, DecodedPath.workspaceWords]
      rw [ite_eq_left ha]
      simp [DecodedPath.preorderRows, List.flatMap_append, Option.bind_assoc, List.append_assoc]

/-- Add the remaining lengths or budgets over pending subtrees. -/
def pendingTotal (weight : ℕ → ℕ) (frames : List PathDecodeFrame) : ℕ :=
  (frames.map (fun frame => weight frame.depth)).sum

@[simp] theorem pendingTotal_nil (weight : ℕ → ℕ) : pendingTotal weight [] = 0 := rfl

@[simp] theorem pendingTotal_cons (weight : ℕ → ℕ) (frame : PathDecodeFrame)
    (frames : List PathDecodeFrame) :
    pendingTotal weight (frame :: frames) = weight frame.depth + pendingTotal weight frames := rfl

/-- The total number of nodes in a full binary subtree, including terminals. -/
def pathDecodeTaskCount : ℕ → ℕ
  | 0 => 1
  | depth + 1 => 1 + 2 * pathDecodeTaskCount depth

theorem pathDecodeTaskCount_eq (depth : ℕ) : pathDecodeTaskCount depth = 2 ^ (depth + 1) - 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [pathDecodeTaskCount, ih, pow_succ]
    have := Nat.two_pow_pos (depth + 1)
    omega

theorem pathDecodeTaskCount_pos (depth : ℕ) : 0 < pathDecodeTaskCount depth := by
  cases depth <;> simp [pathDecodeTaskCount]

theorem length_le_pendingTaskCount (frames : List PathDecodeFrame) :
    frames.length ≤ pendingTotal pathDecodeTaskCount frames := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    simp only [List.length_cons, pendingTotal_cons]
    have := pathDecodeTaskCount_pos frame.depth
    omega

end DesignPIR.Lib.Summaries
