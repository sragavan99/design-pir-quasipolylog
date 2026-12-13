import DesignPIR.Lib.Summaries.DecodePathModel

/-! Canonical arithmetic words obtained from the frozen truncation traces. -/

namespace DesignPIR.Lib.Summaries

/-- The membership mask of a frozen position set. -/
def finsetPositionMask {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  positionMask ((s.sort (· ≤ ·)).map Fin.val)

/-- The arithmetic row for a frozen lowering choice. -/
noncomputable def decodedLoweringOfTrace {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) : DecodedLowering :=
  let current := finsetPositionMask (trace.current k.castSucc)
  let next := finsetPositionMask (trace.current k.succ)
  match trace.choice k with
  | none => ⟨true, current, next, 0, 0⟩
  | some (subset, node) =>
    ⟨false, current, next, finsetPositionMask subset, nodeIndex (j + 1) node.val⟩

/-- The nine arithmetic header fields and lowering rows of a frozen child label. -/
noncomputable def decodedNodeOfTrace {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) : DecodedNode :=
  let (β, i, leftPoint, rightPoint) := stage.childTrace.label ρ
  let trace := (stage.expansionTrace.label β).val
  ⟨j, trace.pivot.val, finsetPositionMask (trace.childAnswerSet false),
    finsetPositionMask (trace.childAnswerSet true), finsetPositionMask (trace.current (Fin.last j)),
    finsetPositionMask (trace.current 0), i.val, nodeIndex j leftPoint.val, nodeIndex j rightPoint.val,
    List.ofFn (decodedLoweringOfTrace trace)⟩

@[simp] theorem decodedNodeOfTrace_stage {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) : (decodedNodeOfTrace stage ρ).precedingStage = j := by
  unfold decodedNodeOfTrace
  rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
  rfl

@[simp] theorem decodedNodeOfTrace_lowering_count {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) : (decodedNodeOfTrace stage ρ).lowerings.length = j := by
  unfold decodedNodeOfTrace
  rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
  exact List.length_ofFn

/-- The decoded tree associated to the same frozen trace that determines the geometry,
entry maps, and functionals. -/
noncomputable def decodedPathOfTrace {jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages → DecodedPath
  | 0, _, answer => .terminal (finsetPositionMask answer)
  | depth + 1, (stage, _), (ρ, left, right) =>
    .node (decodedNodeOfTrace stage ρ) (decodedPathOfTrace depth left) (decodedPathOfTrace depth right)

/-- The root answer mask, including the terminal convention. -/
def DecodedPath.answerMask : DecodedPath → ℕ
  | .terminal answer => answer
  | .node header _ _ => header.finalAnswer

/-- The root shared position mask. -/
def DecodedPath.sharedMask (path : DecodedPath) : ℕ :=
  positionMask path.sharedPositions

/-- The frozen stage label and the numeric header name the same answer set. -/
theorem decodedNodeOfTrace_answer {j : ℕ} (stage : TruncationStage j)
    (hexp : stage.expansionTrace.Valid) (hchild : stage.childTrace.Valid)
    (ρ : Fin stage.childLabels.count) :
    (decodedNodeOfTrace stage ρ).finalAnswer =
      finsetPositionMask (stage.expansion.answerSet (stage.childLabels.parent ρ)) := by
  rw [hchild.2 ρ, (hexp.2 (stage.childTrace.label ρ).1).2.2.1]
  unfold decodedNodeOfTrace
  rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
  rfl

/-- The frozen trace and the numeric path name the same root answer set. -/
theorem decodedPathOfTrace_answer {jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages) :
    (decodedPathOfTrace depth trace).answerMask = finsetPositionMask (TruncationTrace.answerSet depth trace) := by
  cases depth with
  | zero => rfl
  | succ depth =>
    rcases stages with ⟨stage, prev⟩
    rcases trace with ⟨ρ, l, r⟩
    exact decodedNodeOfTrace_answer stage hvalid.2.1 hvalid.2.2.1 ρ

end DesignPIR.Lib.Summaries
