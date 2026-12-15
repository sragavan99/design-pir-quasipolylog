import DesignPIR.Defs.Truncation
import DesignPIR.Defs.TowerWithGenerators

/-! # Truncation through chosen stage and lowering bases -/

namespace DesignPIR

open Finset

/-- The node count, locality of the coordinate maps, and the formula for the coefficients
after step `ℓ` of stage `j` (`lem:lowering-interp`). This generalizes
`LoweringInterpolationData.Valid` to the chosen field bases. -/
structure LoweringInterpolationData.ValidWith {j : ℕ} (data : LoweringInterpolationData j)
    (choices : LagrangeFieldChoices) (ℓ : ℕ) : Prop where
  nodes_card : data.nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1)
  nodes_card_le : data.nodes.card ≤ 4 * j * 2 ^ j
  bound_le : 4 * j * 2 ^ j ≤ 2 ^ (2 * j + 1)
  coordinate_support : ∀ a : Finset (Fin (lagrangeWidth j)), a.card = ℓ →
    ∀ b ⊂ a, ∀ s ⊆ b, ∀ (x : data.nodes) u,
      EntryVector.DependsOn (fun y => data.entryMap a s x y u)
        (insert u (a.image fun p => insert p u))
  expansion : ∀ b : Finset (Fin (lagrangeWidth j)), b.card < ℓ → ∀ y,
    let steps := loweringPrefix j ℓ
    let before := lagrangeStagePolynomialWith choices j steps
    let after := lagrangeStagePolynomialWith choices j (steps + 1)
    after.evalAnswerCoefficient b y = before.evalAnswerCoefficient b y +
      ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * before.evalAnswerCoefficient a (data.entryMap a s x y)

open Classical in
/-- On the applicable indices, the weight is `a^π_x S_s(x)` and the map evaluates the
invariant rows at the node, using the increasing order of `a` (`lem:lowering-interp`).
This generalizes `LoweringInterpolationData.FollowsFormula` to the chosen field bases. -/
def LoweringInterpolationData.FollowsFormulaWith {j : ℕ} (data : LoweringInterpolationData j)
    (choices : LagrangeFieldChoices) (ℓ : ℕ) : Prop :=
  ∀ (a : Finset (Fin (lagrangeWidth j))) (_ : a.card = ℓ) (ha : 0 < a.card),
    ∀ b ⊂ a, ∀ s ⊆ b, ∀ x : data.nodes,
      let B := choices.lowering a.card
      let α : GaloisField 2 a.card := ∑ p : a, if (p : Fin (lagrangeWidth j)) ∈ s then 0
        else loweringBasisWith a ha B p
      data.weight a s x = interpolationWeight B.val.gen (loweringProjectionWith a ha B)
        data.nodes x * evaluatePowerBasis (B.orderedBasis ha) (x : StageField j)
          (α ^ (2 ^ a.card - 1 - 2 ^ j)) ∧
      ∀ y u, data.entryMap a s x y u = ∑ i : Fin a.card,
        let p : Fin (lagrangeWidth j) := a.orderIsoOfFin rfl i
        (x : StageField j) ^ i.val * (y (insert p u) + if p ∈ s then y u else 0)

/-- The label count, answer-set bounds, entry support, and two-factor expansion of each
coefficient at stage `j + 1` (`lem:stage-expansion`). This generalizes
`StageExpansionData.Valid` to the chosen field bases. -/
structure StageExpansionData.ValidWith {j : ℕ} (data : StageExpansionData j)
    (choices : LagrangeFieldChoices) : Prop where
  count_le : data.count ≤ 2 ^ ((j + 2) + 8 * (j + 1) * j)
  child_answer_card_le : ∀ β c, (data.childAnswerSet β c).card ≤ j
  answer_card_le : ∀ β, (data.answerSet β).card ≤ j + 1
  answer_subset : ∀ β, data.answerSet β ⊆ data.liftedAnswerSet β
  coordinate_support : ∀ β u,
    EntryVector.DependsOn (fun y => data.entryMap β y u)
      (extendedEntryIndices u (data.liftedAnswerSet β))
  expansion : ∀ b y, (lagrangeTowerWith choices (j + 1)).evalAnswerCoefficient b y =
    ∑ β ∈ univ.filter (fun β => data.answerSet β = b),
      data.weight β *
        (lagrangeTowerWith choices j).evalAnswerCoefficient (data.childAnswerSet β false)
          ((data.entryMap β y).pullback (lagrangeChildMap j (data.pivot β) false)) *
        (lagrangeTowerWith choices j).evalAnswerCoefficient (data.childAnswerSet β true)
          ((data.entryMap β y).pullback (lagrangeChildMap j (data.pivot β) true))

/-- The chosen nodes have the required sizes at the scheduled lowerings of stage
`j + 1` in `lem:stage-expansion`. -/
def NodeChoice.ValidStageLowerings (ξ : NodeChoice) (j : ℕ) : Prop :=
  ∀ k : Fin j,
    let ℓ := 2 * (j + 1) - 1 - k.val
    (ξ.lowering (j + 1) ℓ).card = 1 + (2 ^ (j + 1) + 1) * (ℓ - 1)

/-- The chosen nodes have the required sizes at every lowering and two-children step
between stages `j` and `jStar` in `prop:truncation`. -/
def NodeChoice.ValidTruncation (ξ : NodeChoice) (j jStar : ℕ) : Prop :=
  ∀ i, jStar ≤ i → i < j → ξ.ValidStageLowerings i ∧
    (ξ.child i).card = 1 + 2 ^ i * (stageFieldDegree (i + 1) - 1)

/-- The stage data come from the recorded traces. The weights multiply, and in the
composition of entry maps the last scheduled map is applied first (`lem:stage-expansion`).
This generalizes `StageExpansionTrace.Valid` to the chosen field bases. -/
def StageExpansionTrace.ValidWith {j : ℕ} {data : StageExpansionData j}
    (construction : StageExpansionTrace data) (choices : LagrangeFieldChoices) : Prop :=
  (∀ k : Fin j, let ℓ := 2 * (j + 1) - 1 - k.val
    (construction.lowerings k).ValidWith choices ℓ ∧
      (construction.lowerings k).FollowsFormulaWith choices ℓ) ∧
  ∀ β,
    let trace := (construction.label β).val
    data.pivot β = trace.pivot ∧ data.childAnswerSet β = trace.childAnswerSet ∧
    data.answerSet β = trace.current (Fin.last j) ∧
    data.weight β = (∏ k : Fin j, match trace.choice k with
      | none => 1
      | some (s, x) => (construction.lowerings k).weight (trace.current k.castSucc) s x) ∧
    data.entryMap β = (List.ofFn fun k : Fin j => match trace.choice k with
      | none => LinearMap.id
      | some (s, x) => (construction.lowerings k).entryMap (trace.current k.castSucc) s x).foldl
        (fun acc map => acc.comp map) LinearMap.id

/-- The label bound, support in the two copies of the preceding stage, and the expansion
obtained after applying the top functional (`lem:two-children`). This generalizes
`TwoChildrenData.Valid` to the chosen field bases. -/
structure TwoChildrenData.ValidWith {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (data : TwoChildrenData labels)
    (choices : LagrangeFieldChoices) (ψ : StageField (j + 1) →ₗ[F2] F2) : Prop where
  count_le : labels.count ≤ 2 ^ (40 * (j + 1) ^ 2)
  coordinate_support : ∀ ρ c u,
    let β := labels.parent ρ
    EntryVector.DependsOn (fun y => data.entryMap ρ c y u)
      (extendedEntryIndices (u.image (lagrangeChildMap j (stage.pivot β) c))
        (stage.liftedAnswerSet β))
  expansion : ∀ b y, ψ ((lagrangeTowerWith choices (j + 1)).evalAnswerCoefficient b y) =
    ∑ ρ ∈ univ.filter (fun ρ => stage.answerSet (labels.parent ρ) = b),
      data.functional ρ false ((lagrangeTowerWith choices j).evalAnswerCoefficient
        (stage.childAnswerSet (labels.parent ρ) false) (data.entryMap ρ false y)) *
      data.functional ρ true ((lagrangeTowerWith choices j).evalAnswerCoefficient
        (stage.childAnswerSet (labels.parent ρ) true) (data.entryMap ρ true y))

/-- The child map pulls back the stage map to the selected cycle block and evaluates each
coordinate polynomial at the selected node (`lem:two-children`). This generalizes
`TwoChildrenTrace.childEntries` to the chosen field bases. -/
noncomputable def TwoChildrenTrace.childEntriesWith {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels)
    (choices : LagrangeFieldChoices) (ρ : Fin labels.count)
    (right : Bool) (y : StageEntries (j + 1)) : StageEntries j :=
  let (_, _, leftNode, rightNode) := trace.label ρ
  let β := labels.parent ρ
  let x : StageField j := if right then rightNode.val else leftNode.val
  fun u => evaluatePowerBasis (choices.stageBasis (j + 1)) x
    (stage.entryMap β y (u.image (lagrangeChildMap j (stage.pivot β) right)))

open Classical in
/-- The left child interpolates the chosen coordinate functional. The right child
interpolates `ψ` after multiplication by the stage weight and corresponding basis power.
The resulting weight multiplies the input before the preceding stage's projection
(`lem:two-children`). This generalizes
`TwoChildrenTrace.childFunctional` to the chosen field bases. -/
noncomputable def TwoChildrenTrace.childFunctionalWith {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels)
    (choices : LagrangeFieldChoices) (ρ : Fin labels.count)
    (right : Bool) (ψ : StageField (j + 1) →ₗ[F2] F2) : StageField j →ₗ[F2] F2 :=
  let (_, i, leftNode, rightNode) := trace.label ρ
  let β := labels.parent ρ
  let θ := (choices.stage (j + 1)).val.gen
  let χ := if right then ψ.comp (LinearMap.mulLeft F2 (stage.weight β * θ ^ i.val))
    else (choices.stageBasis (j + 1)).coord i
  let x := if right then rightNode else leftNode
  (choices.stageProjection j).comp (LinearMap.mulLeft F2 (interpolationWeight θ χ trace.nodes x))

/-- The maps and functionals in the coefficient identity are those evaluated at the
nodes and basis index of the child label (`lem:two-children`). This generalizes
`TwoChildrenTrace.MatchesData` to the chosen field bases. -/
def TwoChildrenTrace.MatchesDataWith {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels)
    (choices : LagrangeFieldChoices) (data : TwoChildrenData labels)
    (ψ : StageField (j + 1) →ₗ[F2] F2) : Prop :=
  ∀ ρ c, data.functional ρ c = trace.childFunctionalWith choices ρ c ψ ∧
    ∀ y, data.entryMap ρ c y = trace.childEntriesWith choices ρ c y

/-- The position constraints, coordinate support, and all-entry-vectors expansion for
`prop:truncation`, including the specialization to binary entry vectors under `π_j`.
This generalizes `TruncationData.Valid` to the chosen field bases. -/
structure TruncationData.ValidWith {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (data : TruncationData labels) (choices : LagrangeFieldChoices)
    (ψ : StageField j →ₗ[F2] F2) : Prop where
  labels_valid : labels.Valid
  coordinate_support : ∀ η ν u,
    let path := labels.path η
    EntryVector.DependsOn (fun y => data.entryMap η ν y u)
      (extendedEntryIndices (u.image (path.terminalEmbedding ν)) path.sharedPositions)
  expansion : ∀ b y, ψ ((lagrangeTowerWith choices j).evalAnswerCoefficient b y) =
    ∑ η ∈ univ.filter (fun η => (labels.path η).answerSet = b),
      ∏ ν : Fin (truncationBlocks j jStar),
        data.functional η ν ((lagrangeTowerWith choices jStar).evalAnswerCoefficient
          ((labels.path η).terminalAnswerSet ν) (data.entryMap η ν y))
  projection_on_binary : ψ = choices.stageProjection j →
    ∀ b (y : EntryVector F2 (Fin (lagrangeWidth j))),
      ψ ((lagrangeTowerWith choices j).evalAnswerCoefficient b y.ofBinary) =
        (lagrangeTowerWith choices j).answerCoefficient b y

/-- Each stage uses a valid coefficient expansion with its specified stage and child
traces (`prop:truncation`). This generalizes
`TruncationStages.Valid` to the chosen field bases. -/
def TruncationStages.ValidWith {jStar : ℕ} (choices : LagrangeFieldChoices) :
    (depth : ℕ) → TruncationStages jStar depth → Prop
  | 0, _ => True
  | depth + 1, (stage, earlier) => stage.expansion.ValidWith choices ∧
    stage.expansionTrace.ValidWith choices ∧ stage.childTrace.Valid ∧
    TruncationStages.ValidWith choices depth earlier

/-- Compose the changes of functional and entry vector down to the selected terminal
block (`prop:truncation`). This generalizes
`TruncationTrace.terminalFactors` to the chosen field bases. -/
noncomputable def TruncationTrace.terminalFactorsWith {jStar : ℕ} (choices : LagrangeFieldChoices) :
    (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages → Fin (2 ^ depth) →
    ((StageField (jStar + depth) →ₗ[F2] F2) → (StageField jStar →ₗ[F2] F2)) ×
      (StageEntries (jStar + depth) → StageEntries jStar)
  | 0, _, _, _ => (id, id)
  | depth + 1, (stage, _), (ρ, left, right), ν =>
    let (second, childIndex) := splitTerminalIndex depth ν
    let child := if second then right else left
    let (functional, entryMap) := TruncationTrace.terminalFactorsWith choices depth child childIndex
    (functional ∘ stage.childTrace.childFunctionalWith choices ρ second,
      entryMap ∘ stage.childTrace.childEntriesWith choices ρ second)

/-- A numbering of the terminal blocks of each trace in `prop:truncation`. Each block
is assigned a unique position in the list of recorded terminal blocks. The identity
uses the order of “Running times”. -/
abbrev TruncationBlockOrder (j jStar : ℕ) :=
  (stages : TruncationStages jStar (j - jStar)) →
    TruncationTrace jStar (j - jStar) stages → Equiv.Perm (Fin (truncationBlocks j jStar))

/-- The paths use the geometry of the recorded traces and the common construction at
each stage, numbering the terminal blocks in the chosen order (`prop:truncation`). This
generalizes `TruncationConstruction.Valid` to the chosen bases and block order. -/
def TruncationConstruction.ValidWith {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (choices : LagrangeFieldChoices)
    (order : TruncationBlockOrder j jStar) : Prop :=
  TruncationStages.ValidWith choices (j - jStar) construction.stages ∧
  ∀ η,
    let trace := (construction.label η).val
    let path := labels.path η
    let renamePosition := Fin.cast (congrArg lagrangeWidth construction.stage_eq)
    path.answerSet = (TruncationTrace.answerSet (j - jStar) trace).image renamePosition ∧
    path.sharedPositions = (TruncationTrace.sharedPositions (j - jStar) trace).image renamePosition ∧
    ∀ ν,
      let (a, φ) := TruncationTrace.terminalGeometry (j - jStar) trace (order construction.stages trace ν)
      path.terminalAnswerSet ν = a ∧ ∀ p, path.terminalEmbedding ν p = renamePosition (φ p)

/-- The terminal factors in the truncation identity are the composed maps and functionals
of these same paths in the chosen block order (`prop:truncation`). This generalizes
`TruncationConstruction.MatchesData` to the chosen bases and block order. -/
def TruncationConstruction.MatchesDataWith {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (choices : LagrangeFieldChoices)
    (data : TruncationData labels) (ψ : StageField j →ₗ[F2] F2)
    (order : TruncationBlockOrder j jStar) : Prop :=
  let start := cast (congrArg (fun k => StageField k →ₗ[F2] F2) construction.stage_eq.symm) ψ
  ∀ η ν,
    let trace := (construction.label η).val
    let (functional, entryMap) := TruncationTrace.terminalFactorsWith choices (j - jStar)
      trace (order construction.stages trace ν)
    data.functional η ν = functional start ∧
    ∀ y : StageEntries j, data.entryMap η ν y =
      entryMap (cast (congrArg StageEntries construction.stage_eq.symm) y)

end DesignPIR
