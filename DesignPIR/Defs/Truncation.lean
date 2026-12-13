import DesignPIR.Defs.Tower

/-! # Entry vectors, stage expansions and truncation (“Doubly-efficient PIR”) -/

namespace DesignPIR

open Finset

/-- An entry vector has a coordinate for every subset of the position set
(`lem:lowering-interp`, `prop:truncation`). -/
abbrev EntryVector (R X : Type*) := Finset X → R

namespace EntryVector

/-- The binary entry vector viewed over the field of the top stage (`prop:truncation`). -/
def ofBinary {R X : Type*} [CommSemiring R] [Algebra F2 R]
    (y : EntryVector F2 X) : EntryVector R X :=
  fun u => algebraMap F2 R (y u)

/-- The entry vector `y ∘ φ` read on a copy of the position set (`lem:stage-expansion`). -/
def pullback {R X Z : Type*} [DecidableEq X] (y : EntryVector R X) (φ : Z → X) :
    EntryVector R Z := fun u => y (u.image φ)

/-- The coordinate map is determined by the entries at the indicated coordinates
(`lem:two-children`, `prop:truncation`). -/
def DependsOn {R S X : Type*} (coordinate : EntryVector R X → S)
    (indices : Finset (Finset X)) : Prop :=
  ∀ y z, (∀ u ∈ indices, y u = z u) → coordinate y = coordinate z

end EntryVector

/-- The coordinates `u ∪ v` with `v ⊆ a`, as used in `lem:stage-expansion`,
`lem:two-children` and `prop:truncation`. -/
def extendedEntryIndices {X : Type*} [DecidableEq X] (u a : Finset X) : Finset (Finset X) :=
  a.powerset.image fun v => u ∪ v

/-- Evaluate the multilinear polynomial `f_a` represented by the terms of `F` whose answer
set is `a` (`lem:lowering-interp`). Each occurrence of an entry in a term contributes one
factor in the coefficient field. -/
def MLPoly.evalAnswerCoefficient {X R : Type} [Fintype X] [DecidableEq X] [CommSemiring R]
    (F : MLPoly X) (a : Finset X) (y : EntryVector R X) : R :=
  ∑ m ∈ F.terms.filter (fun m => m.1 = a), ∏ u ∈ m.2, y u

/-- The weight `a^ψ_x` of the Lagrange basis polynomial for node `x`
(`lem:interp-functional`). -/
noncomputable def interpolationWeight {K E : Type*} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] [DecidableEq E] (θ : K) (ψ : K →ₗ[F2] F2) (nodes : Finset E)
    (x : nodes) : E :=
  ∑ i ∈ range nodes.card,
    algebraMap F2 E (ψ (θ ^ i)) * (Lagrange.basis nodes id (x : E)).coeff i

/-- The polynomial `ψ_* g`, obtained by applying `ψ` to each coefficient
(`lem:interp-functional`). -/
noncomputable def applyCoefficientFunctional {K σ : Type*} [Field K] [Algebra F2 K]
    (ψ : K →ₗ[F2] F2) (g : MvPolynomial σ K) : MvPolynomial σ F2 :=
  g.coeff.sum fun exponent coefficient => MvPolynomial.monomial exponent (ψ coefficient)

/-- The first `2j−1−ℓ` lowerings have been completed immediately before step `ℓ`
(`lem:lowering-interp`). -/
def loweringPrefix (j ℓ : ℕ) : ℕ := 2 * j - 1 - ℓ

/-- Read the coefficients of `c` in the ordered power basis and evaluate their polynomial
at `x` (`lem:lowering-interp`, `lem:two-children`). -/
noncomputable def evaluatePowerBasis {K E : Type*} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] {m : ℕ} (basis : Module.Basis (Fin m) F2 K)
    (x : E) (c : K) : E :=
  ∑ i : Fin m, algebraMap F2 E (basis.coord i c) * x ^ i.val

/-- Entry vectors over the field and positions of one stage (`lem:lowering-interp`). -/
abbrev StageEntries (j : ℕ) := EntryVector (StageField j) (Fin (lagrangeWidth j))

/-- The interpolation nodes at a lowering step, and the weights and maps indexed by an
answer set, a subset of the new answer set, and a node (`lem:lowering-interp`). -/
structure LoweringInterpolationData (j : ℕ) where
  nodes : Finset (StageField j)
  weight : Finset (Fin (lagrangeWidth j)) → Finset (Fin (lagrangeWidth j)) →
    nodes → StageField j
  entryMap : Finset (Fin (lagrangeWidth j)) → Finset (Fin (lagrangeWidth j)) → nodes →
    EntryVector (StageField j) (Fin (lagrangeWidth j)) →ₗ[StageField j]
      EntryVector (StageField j) (Fin (lagrangeWidth j))

/-- The node count, locality of the coordinate maps, and the formula for the coefficients
after step `ℓ` of stage `j` (`lem:lowering-interp`). -/
structure LoweringInterpolationData.Valid {j : ℕ} (data : LoweringInterpolationData j)
    (ℓ : ℕ) : Prop where
  nodes_card : data.nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1)
  nodes_card_le : data.nodes.card ≤ 4 * j * 2 ^ j
  bound_le : 4 * j * 2 ^ j ≤ 2 ^ (2 * j + 1)
  coordinate_support : ∀ a : Finset (Fin (lagrangeWidth j)), a.card = ℓ →
    ∀ b ⊂ a, ∀ s ⊆ b, ∀ (x : data.nodes) u,
      EntryVector.DependsOn (fun y => data.entryMap a s x y u)
        (insert u (a.image fun p => insert p u))
  expansion : ∀ b : Finset (Fin (lagrangeWidth j)), b.card < ℓ → ∀ y,
    let steps := loweringPrefix j ℓ
    let before := lagrangeStagePolynomial j steps
    let after := lagrangeStagePolynomial j (steps + 1)
    after.evalAnswerCoefficient b y = before.evalAnswerCoefficient b y +
      ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * before.evalAnswerCoefficient a (data.entryMap a s x y)

open Classical in
/-- On the applicable indices, the weight is `a^π_x S_s(x)` and the map evaluates the
invariant rows at the node, using the increasing order of `a` (`lem:lowering-interp`). -/
def LoweringInterpolationData.FollowsFormula {j : ℕ} (data : LoweringInterpolationData j)
    (ℓ : ℕ) : Prop :=
  ∀ (a : Finset (Fin (lagrangeWidth j))) (_ : a.card = ℓ) (ha : 0 < a.card),
    ∀ b ⊂ a, ∀ s ⊆ b, ∀ x : data.nodes,
      let α : GaloisField 2 a.card := ∑ p : a, if (p : Fin (lagrangeWidth j)) ∈ s then 0
        else loweringBasis a ha p
      data.weight a s x = interpolationWeight (loweringGenerator a) (loweringProjection a ha)
        data.nodes x * evaluatePowerBasis (galoisBasis a.card ha) (x : StageField j)
          (α ^ (2 ^ a.card - 1 - 2 ^ j)) ∧
      ∀ y u, data.entryMap a s x y u = ∑ i : Fin a.card,
        let p : Fin (lagrangeWidth j) := a.orderIsoOfFin rfl i
        (x : StageField j) ^ i.val * (y (insert p u) + if p ∈ s then y u else 0)

/-- The copies `φ_p` and `φ_{p+w}` of the preceding stage in the cycle lift, indexed by
`false` and `true`, respectively (`lem:stage-expansion`). -/
def lagrangeChildMap (j : ℕ) (p : Fin (lagrangeWidth (j + 1))) (right : Bool) :
    Fin (lagrangeWidth j) → Fin (lagrangeWidth (j + 1)) :=
  let φ := lagrangeLiftPosition j
  let pivot := φ.symm p
  fun r => φ (blockMap (lagrangeWidth j) (if right then cycAdd pivot (lagrangeWidth j) else pivot) r)

/-- The pivot and the images of the two child answer sets in the cycle lift
(`lem:stage-expansion`). -/
def lagrangeLiftedAnswerSet (j : ℕ) (p : Fin (lagrangeWidth (j + 1)))
    (children : Bool → Finset (Fin (lagrangeWidth j))) : Finset (Fin (lagrangeWidth (j + 1))) :=
  insert p ((children false).image (lagrangeChildMap j p false) ∪
    (children true).image (lagrangeChildMap j p true))

/-- A choice of interpolation nodes for every stage: `lowering j ℓ` is the set `Ξ_ℓ ⊆ E_j` of
lowering step `ℓ` of stage `j` (`lem:lowering-interp`), and `child j` is the set `Ξ' ⊆ E_j` of the
two-children step that moves the factors of stage `j + 1` to stage `j` (`lem:two-children`).
The paper's results hold for every choice of the right sizes, and the subsection "Running
times" fixes computable ones (its Conventions). -/
structure NodeChoice where
  lowering : (j ℓ : ℕ) → Finset (StageField j)
  child : (j : ℕ) → Finset (StageField j)

/-- The node sets have the sizes of `lem:lowering-interp` and `lem:two-children`:
`|Ξ_ℓ| = 1 + (2^j + 1)(ℓ - 1)` for `j ≥ 2` and `j + 1 ≤ ℓ ≤ 2j - 1`, and
`|Ξ'| = 1 + 2^j (m_{j+1} - 1)` for `j ≥ 1`. -/
def NodeChoice.Valid (ξ : NodeChoice) : Prop :=
  (∀ j ℓ : ℕ, 2 ≤ j → j + 1 ≤ ℓ → ℓ ≤ 2 * j - 1 →
    (ξ.lowering j ℓ).card = 1 + (2 ^ j + 1) * (ℓ - 1)) ∧
  ∀ j : ℕ, 1 ≤ j → (ξ.child j).card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1)

/-- Stage-expansion labels for stage `j + 1` with a pivot, the two child answer sets,
the resulting answer set, a weight and a linear map for each label (`lem:stage-expansion`). -/
structure StageExpansionData (j : ℕ) where
  count : ℕ
  pivot : Fin count → Fin (lagrangeWidth (j + 1))
  childAnswerSet : Fin count → Bool → Finset (Fin (lagrangeWidth j))
  answerSet : Fin count → Finset (Fin (lagrangeWidth (j + 1)))
  weight : Fin count → StageField (j + 1)
  entryMap : Fin count →
    EntryVector (StageField (j + 1)) (Fin (lagrangeWidth (j + 1))) →ₗ[StageField (j + 1)]
      EntryVector (StageField (j + 1)) (Fin (lagrangeWidth (j + 1)))

/-- The lifted answer set `a_β` consists of the pivot and the two images of the
child answer sets (`lem:stage-expansion`). -/
def StageExpansionData.liftedAnswerSet {j : ℕ} (data : StageExpansionData j) (β : Fin data.count) :
    Finset (Fin (lagrangeWidth (j + 1))) :=
  lagrangeLiftedAnswerSet j (data.pivot β) (data.childAnswerSet β)

/-- The label count, answer-set bounds, entry support, and two-factor expansion of each
coefficient at stage `j + 1` (`lem:stage-expansion`). -/
structure StageExpansionData.Valid {j : ℕ} (data : StageExpansionData j) : Prop where
  count_le : data.count ≤ 2 ^ ((j + 2) + 8 * (j + 1) * j)
  child_answer_card_le : ∀ β c, (data.childAnswerSet β c).card ≤ j
  answer_card_le : ∀ β, (data.answerSet β).card ≤ j + 1
  answer_subset : ∀ β, data.answerSet β ⊆ data.liftedAnswerSet β
  coordinate_support : ∀ β u,
    EntryVector.DependsOn (fun y => data.entryMap β y u)
      (extendedEntryIndices u (data.liftedAnswerSet β))
  expansion : ∀ b y, (lagrangeTower (j + 1)).evalAnswerCoefficient b y =
    ∑ β ∈ univ.filter (fun β => data.answerSet β = b),
      data.weight β *
        (lagrangeTower j).evalAnswerCoefficient (data.childAnswerSet β false)
          ((data.entryMap β y).pullback (lagrangeChildMap j (data.pivot β) false)) *
        (lagrangeTower j).evalAnswerCoefficient (data.childAnswerSet β true)
          ((data.entryMap β y).pullback (lagrangeChildMap j (data.pivot β) true))

/-- The pivot, child answer sets, and the successive current answer sets of one stage label.
A lowering choice records `s` and the interpolation node, with the new set at the next
prefix. `none` is a keep choice (`lem:stage-expansion`). -/
structure StageLoweringTrace (j : ℕ) (lowerings : Fin j → LoweringInterpolationData (j + 1)) where
  pivot : Fin (lagrangeWidth (j + 1))
  childAnswerSet : Bool → Finset (Fin (lagrangeWidth j))
  current : Fin (j + 1) → Finset (Fin (lagrangeWidth (j + 1)))
  choice : (k : Fin j) → Option (Finset (Fin (lagrangeWidth (j + 1))) × (lowerings k).nodes)

/-- Start at the lifted answer set. At step `ℓ`, keep a set of size below `ℓ`, or lower a
set of size `ℓ` to a proper subset containing `s` (`lem:stage-expansion`). -/
def StageLoweringTrace.Valid {j : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) : Prop :=
  (∀ c, (trace.childAnswerSet c).card ≤ j) ∧
  trace.current 0 = lagrangeLiftedAnswerSet j trace.pivot trace.childAnswerSet ∧
  ∀ k : Fin j,
    let ℓ := 2 * (j + 1) - 1 - k.val
    let a := trace.current k.castSucc
    let b := trace.current k.succ
    match trace.choice k with
    | none => a.card < ℓ ∧ b = a
    | some (s, _) => a.card = ℓ ∧ b ⊂ a ∧ s ⊆ b

/-- The interpolation data at each scheduled step and the indexing of all valid traces by
stage labels (`lem:stage-expansion`). -/
structure StageExpansionTrace {j : ℕ} (data : StageExpansionData j) where
  lowerings : Fin j → LoweringInterpolationData (j + 1)
  label : Fin data.count ≃ {t : StageLoweringTrace j lowerings // t.Valid}

/-- The stage data come from the recorded traces. The weights multiply, and in the
composition of entry maps the last scheduled map is applied first (`lem:stage-expansion`). -/
def StageExpansionTrace.Valid {j : ℕ} {data : StageExpansionData j}
    (construction : StageExpansionTrace data) : Prop :=
  (∀ k : Fin j, let ℓ := 2 * (j + 1) - 1 - k.val
    (construction.lowerings k).Valid ℓ ∧ (construction.lowerings k).FollowsFormula ℓ) ∧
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

/-- The stage's interpolation data use the chosen node sets: step `k` is lowering step
`ℓ = 2(j + 1) - 1 - k` of stage `j + 1` (`lem:stage-expansion`). -/
def StageExpansionTrace.UsesNodes {j : ℕ} {data : StageExpansionData j}
    (construction : StageExpansionTrace data) (ξ : NodeChoice) : Prop :=
  ∀ k : Fin j, (construction.lowerings k).nodes = ξ.lowering (j + 1) (2 * (j + 1) - 1 - k.val)

/-- The label set and its map `ρ ↦ β_ρ`, fixed independently of the functional in
`lem:two-children`. -/
structure TwoChildrenLabels {j : ℕ} (stage : StageExpansionData j) where
  count : ℕ
  parent : Fin count → Fin stage.count

/-- Each label gives one functional and one map to the preceding entry field for each of its
two children (`lem:two-children`). -/
structure TwoChildrenData {j : ℕ} {stage : StageExpansionData j}
    (labels : TwoChildrenLabels stage) where
  functional : Fin labels.count → Bool → StageField j →ₗ[F2] F2
  entryMap : Fin labels.count → Bool →
    EntryVector (StageField (j + 1)) (Fin (lagrangeWidth (j + 1))) →ₗ[F2]
      EntryVector (StageField j) (Fin (lagrangeWidth j))

/-- The label bound, support in the two copies of the preceding stage, and the expansion
obtained after applying the top functional (`lem:two-children`). -/
structure TwoChildrenData.Valid {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (data : TwoChildrenData labels)
    (ψ : StageField (j + 1) →ₗ[F2] F2) : Prop where
  count_le : labels.count ≤ 2 ^ (40 * (j + 1) ^ 2)
  coordinate_support : ∀ ρ c u,
    let β := labels.parent ρ
    EntryVector.DependsOn (fun y => data.entryMap ρ c y u)
      (extendedEntryIndices (u.image (lagrangeChildMap j (stage.pivot β) c))
        (stage.liftedAnswerSet β))
  expansion : ∀ b y, ψ ((lagrangeTower (j + 1)).evalAnswerCoefficient b y) =
    ∑ ρ ∈ univ.filter (fun ρ => stage.answerSet (labels.parent ρ) = b),
      data.functional ρ false ((lagrangeTower j).evalAnswerCoefficient
        (stage.childAnswerSet (labels.parent ρ) false) (data.entryMap ρ false y)) *
      data.functional ρ true ((lagrangeTower j).evalAnswerCoefficient
        (stage.childAnswerSet (labels.parent ρ) true) (data.entryMap ρ true y))

/-- Index the child labels by the parent label, a power-basis index, and one interpolation
node per child (`lem:two-children`). -/
structure TwoChildrenTrace {j : ℕ} {stage : StageExpansionData j}
    (labels : TwoChildrenLabels stage) where
  nodes : Finset (StageField j)
  label : Fin labels.count ≃ Fin stage.count × Fin (stageFieldDegree (j + 1)) × nodes × nodes

/-- The child interpolation node count and the projection to the recorded parent label
(`lem:two-children`). -/
def TwoChildrenTrace.Valid {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels) : Prop :=
  trace.nodes.card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) ∧
  ∀ ρ, labels.parent ρ = (trace.label ρ).1

/-- The child map pulls back the stage map to the selected cycle block and evaluates each
coordinate polynomial at the selected node (`lem:two-children`). -/
noncomputable def TwoChildrenTrace.childEntries {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels) (ρ : Fin labels.count)
    (right : Bool) (y : StageEntries (j + 1)) : StageEntries j :=
  let (_, _, leftNode, rightNode) := trace.label ρ
  let β := labels.parent ρ
  let x : StageField j := if right then rightNode.val else leftNode.val
  fun u => evaluatePowerBasis (stageFieldBasis (j + 1)) x
    (stage.entryMap β y (u.image (lagrangeChildMap j (stage.pivot β) right)))

open Classical in
/-- The left child interpolates the chosen coordinate functional. The right child
interpolates `ψ` after multiplication by the stage weight and corresponding basis power.
The resulting weight multiplies the input before the preceding stage's projection
(`lem:two-children`). -/
noncomputable def TwoChildrenTrace.childFunctional {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels) (ρ : Fin labels.count)
    (right : Bool) (ψ : StageField (j + 1) →ₗ[F2] F2) : StageField j →ₗ[F2] F2 :=
  let (_, i, leftNode, rightNode) := trace.label ρ
  let β := labels.parent ρ
  let θ := stageFieldGenerator (j + 1)
  let χ := if right then ψ.comp (LinearMap.mulLeft F2 (stage.weight β * θ ^ i.val))
    else (stageFieldBasis (j + 1)).coord i
  let x := if right then rightNode else leftNode
  (stageProjection j).comp (LinearMap.mulLeft F2 (interpolationWeight θ χ trace.nodes x))

/-- The maps and functionals in the coefficient identity are those evaluated at the
nodes and basis index of the child label (`lem:two-children`). -/
def TwoChildrenTrace.MatchesData {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels)
    (data : TwoChildrenData labels) (ψ : StageField (j + 1) →ₗ[F2] F2) : Prop :=
  ∀ ρ c, data.functional ρ c = trace.childFunctional ρ c ψ ∧
    ∀ y, data.entryMap ρ c y = trace.childEntries ρ c y

/-- The number `d = 2^(j - j_*)` of terminal blocks at truncation stage `j_*`
(`prop:truncation`). -/
def truncationBlocks (j jStar : ℕ) : ℕ := 2 ^ (j - jStar)

/-- The bound `c_tr` per terminal block in the exponent of the path-label count
(`prop:truncation`). -/
def truncationConstant (jStar : ℕ) : ℕ := 40 * (jStar ^ 2 + 4 * jStar + 6)

/-- The answer set, position set `v_η`, terminal-block bijections onto their images, and
terminal answer sets of a path label (`prop:truncation`). -/
structure TruncationPath (j jStar : ℕ) where
  answerSet : Finset (Fin (lagrangeWidth j))
  sharedPositions : Finset (Fin (lagrangeWidth j))
  terminalEmbedding : Fin (truncationBlocks j jStar) →
    Fin (lagrangeWidth jStar) ↪ Fin (lagrangeWidth j)
  terminalAnswerSet : Fin (truncationBlocks j jStar) → Finset (Fin (lagrangeWidth jStar))

/-- The terminal block `B_{η,ν}`, the image of the position map `φ_{η,ν}`
(`prop:truncation`). -/
def TruncationPath.terminalBlock {j jStar : ℕ} (path : TruncationPath j jStar)
    (ν : Fin (truncationBlocks j jStar)) : Finset (Fin (lagrangeWidth j)) :=
  univ.map (path.terminalEmbedding ν)

/-- The answer and shared sets have the stated sizes and inclusion. The pairwise disjoint
terminal blocks and the shared set cover the positions (`prop:truncation`). -/
structure TruncationPath.Valid {j jStar : ℕ} (path : TruncationPath j jStar) : Prop where
  answer_card_le : path.answerSet.card ≤ j
  answer_subset : path.answerSet ⊆ path.sharedPositions
  shared_card_le : path.sharedPositions.card ≤ (2 * jStar + 3) * truncationBlocks j jStar
  disjoint : ∀ ν ν', ν ≠ ν' → Disjoint (path.terminalBlock ν) (path.terminalBlock ν')
  cover : path.sharedPositions ∪ univ.biUnion path.terminalBlock = univ

/-- The finite path-label set and its position data, fixed independently of the top
functional (`prop:truncation`). -/
structure TruncationLabels (j jStar : ℕ) where
  count : ℕ
  path : Fin count → TruncationPath j jStar

/-- The path-label count and the conditions on every path's position data
(`prop:truncation`). -/
structure TruncationLabels.Valid {j jStar : ℕ} (labels : TruncationLabels j jStar) : Prop where
  count_le : labels.count ≤ 2 ^ (truncationConstant jStar * truncationBlocks j jStar)
  path_valid : ∀ η, (labels.path η).Valid

/-- The functional and map to the terminal stage for each path label and terminal block
(`prop:truncation`). -/
structure TruncationData {j jStar : ℕ} (labels : TruncationLabels j jStar) where
  functional : Fin labels.count → Fin (truncationBlocks j jStar) → StageField jStar →ₗ[F2] F2
  entryMap : Fin labels.count → Fin (truncationBlocks j jStar) →
    EntryVector (StageField j) (Fin (lagrangeWidth j)) →ₗ[F2]
      EntryVector (StageField jStar) (Fin (lagrangeWidth jStar))

/-- The position constraints, coordinate support, and all-entry-vectors expansion for
`prop:truncation`, including the specialization to binary entry vectors under `π_j`. -/
structure TruncationData.Valid {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (data : TruncationData labels) (ψ : StageField j →ₗ[F2] F2) : Prop where
  labels_valid : labels.Valid
  coordinate_support : ∀ η ν u,
    let path := labels.path η
    EntryVector.DependsOn (fun y => data.entryMap η ν y u)
      (extendedEntryIndices (u.image (path.terminalEmbedding ν)) path.sharedPositions)
  expansion : ∀ b y, ψ ((lagrangeTower j).evalAnswerCoefficient b y) =
    ∑ η ∈ univ.filter (fun η => (labels.path η).answerSet = b),
      ∏ ν : Fin (truncationBlocks j jStar),
        data.functional η ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path η).terminalAnswerSet ν) (data.entryMap η ν y))
  projection_on_binary : ψ = stageProjection j → ∀ b (y : EntryVector F2 (Fin (lagrangeWidth j))),
    ψ ((lagrangeTower j).evalAnswerCoefficient b y.ofBinary) = (lagrangeTower j).answerCoefficient b y

/-- The stage and child label families used at one level of the recursion
(`prop:truncation`). -/
structure TruncationStage (j : ℕ) where
  expansion : StageExpansionData j
  expansionTrace : StageExpansionTrace expansion
  childLabels : TwoChildrenLabels expansion
  childTrace : TwoChildrenTrace childLabels

/-- The common stage data from `jStar + depth` down to `jStar + 1` (`prop:truncation`). -/
def TruncationStages (jStar : ℕ) : ℕ → Type
  | 0 => Unit
  | depth + 1 => TruncationStage (jStar + depth) × TruncationStages jStar depth

/-- Each stage uses a valid coefficient expansion with its specified stage and child
traces (`prop:truncation`). -/
def TruncationStages.Valid {jStar : ℕ} : (depth : ℕ) → TruncationStages jStar depth → Prop
  | 0, _ => True
  | depth + 1, (stage, earlier) => stage.expansion.Valid ∧ stage.expansionTrace.Valid ∧
    stage.childTrace.Valid ∧ TruncationStages.Valid depth earlier

/-- Each stage uses the chosen node sets, in its lowering steps and in its two-children step
(`prop:truncation`). -/
def TruncationStages.UsesNodes {jStar : ℕ} (ξ : NodeChoice) :
    (depth : ℕ) → TruncationStages jStar depth → Prop
  | 0, _ => True
  | depth + 1, (stage, earlier) => stage.expansionTrace.UsesNodes ξ ∧
    stage.childTrace.nodes = ξ.child (jStar + depth) ∧ TruncationStages.UsesNodes ξ depth earlier

/-- A path trace is a child label and two earlier traces. At the terminal stage it records
only an answer set (`prop:truncation`). -/
def TruncationTrace (jStar : ℕ) : (depth : ℕ) → TruncationStages jStar depth → Type
  | 0, _ => Finset (Fin (lagrangeWidth jStar))
  | depth + 1, (stage, earlier) => Fin stage.childLabels.count ×
    TruncationTrace jStar depth earlier × TruncationTrace jStar depth earlier

/-- The answer set of the top child label, or the terminal answer set at depth zero
(`prop:truncation`). -/
def TruncationTrace.answerSet {jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages →
    Finset (Fin (lagrangeWidth (jStar + depth)))
  | 0, _, a => a
  | _depth + 1, (stage, _), (ρ, _, _) => stage.expansion.answerSet (stage.childLabels.parent ρ)

/-- The top labels of both subpaths have the answer sets required by their parent
(`prop:truncation`). -/
def TruncationTrace.Valid {jStar : ℕ} : (depth : ℕ) → {stages : TruncationStages jStar depth} →
    TruncationTrace jStar depth stages → Prop
  | 0, _, _ => True
  | depth + 1, (stage, _), (ρ, left, right) =>
    let β := stage.childLabels.parent ρ
    TruncationTrace.answerSet depth left = stage.expansion.childAnswerSet β false ∧
    TruncationTrace.answerSet depth right = stage.expansion.childAnswerSet β true ∧
    TruncationTrace.Valid depth left ∧ TruncationTrace.Valid depth right

/-- The set `v_η` consists of the lifted answer set and the images of the two subpaths'
shared sets (`prop:truncation`). -/
def TruncationTrace.sharedPositions {jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages →
    Finset (Fin (lagrangeWidth (jStar + depth)))
  | 0, _, _ => ∅
  | depth + 1, (stage, _), (ρ, left, right) =>
    let β := stage.childLabels.parent ρ
    let p := stage.expansion.pivot β
    stage.expansion.liftedAnswerSet β ∪
      (TruncationTrace.sharedPositions depth left).image (lagrangeChildMap (jStar + depth) p false) ∪
      (TruncationTrace.sharedPositions depth right).image (lagrangeChildMap (jStar + depth) p true)

/-- Interpret a terminal index in the two successive lists of terminal blocks. The left
list comes first (`prop:truncation`). -/
def splitTerminalIndex (depth : ℕ) (ν : Fin (2 ^ (depth + 1))) : Bool × Fin (2 ^ depth) :=
  Fin.addCases (fun i => (false, i)) (fun i => (true, i))
    (Fin.cast (by rw [pow_succ]; omega) ν)

/-- Read the terminal answer set and compose the position map along the chosen branch
(`prop:truncation`). -/
def TruncationTrace.terminalGeometry {jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages → Fin (2 ^ depth) →
    Finset (Fin (lagrangeWidth jStar)) × (Fin (lagrangeWidth jStar) →
      Fin (lagrangeWidth (jStar + depth)))
  | 0, _, a, _ => (a, id)
  | depth + 1, (stage, _), (ρ, left, right), ν =>
    let (second, childIndex) := splitTerminalIndex depth ν
    let child := if second then right else left
    let (a, φ) := TruncationTrace.terminalGeometry depth child childIndex
    let p := stage.expansion.pivot (stage.childLabels.parent ρ)
    (a, lagrangeChildMap (jStar + depth) p second ∘ φ)

/-- Compose the changes of functional and entry vector down to the selected terminal
block (`prop:truncation`). -/
noncomputable def TruncationTrace.terminalFactors {jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages → Fin (2 ^ depth) →
    ((StageField (jStar + depth) →ₗ[F2] F2) → (StageField jStar →ₗ[F2] F2)) ×
      (StageEntries (jStar + depth) → StageEntries jStar)
  | 0, _, _, _ => (id, id)
  | depth + 1, (stage, _), (ρ, left, right), ν =>
    let (second, childIndex) := splitTerminalIndex depth ν
    let child := if second then right else left
    let (functional, entryMap) := TruncationTrace.terminalFactors depth child childIndex
    (functional ∘ stage.childTrace.childFunctional ρ second,
      entryMap ∘ stage.childTrace.childEntries ρ second)

/-- The path labels index exactly the valid binary traces through the common stages
(`prop:truncation`). -/
structure TruncationConstruction {j jStar : ℕ} (labels : TruncationLabels j jStar) where
  stage_eq : jStar + (j - jStar) = j
  stages : TruncationStages jStar (j - jStar)
  label : Fin labels.count ≃
    {t : TruncationTrace jStar (j - jStar) stages // TruncationTrace.Valid (j - jStar) t}

/-- The paths use the geometry of the recorded traces and the common construction at
each stage (`prop:truncation`). -/
def TruncationConstruction.Valid {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) : Prop :=
  TruncationStages.Valid (j - jStar) construction.stages ∧
  ∀ η,
    let trace := (construction.label η).val
    let path := labels.path η
    let renamePosition := Fin.cast (congrArg lagrangeWidth construction.stage_eq)
    path.answerSet = (TruncationTrace.answerSet (j - jStar) trace).image renamePosition ∧
    path.sharedPositions = (TruncationTrace.sharedPositions (j - jStar) trace).image renamePosition ∧
    ∀ ν,
      let (a, φ) := TruncationTrace.terminalGeometry (j - jStar) trace ν
      path.terminalAnswerSet ν = a ∧ ∀ p, path.terminalEmbedding ν p = renamePosition (φ p)

/-- The construction's stages use the chosen node sets (`prop:truncation`). -/
def TruncationConstruction.UsesNodes {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (ξ : NodeChoice) : Prop :=
  TruncationStages.UsesNodes ξ (j - jStar) construction.stages

/-- The terminal factors in the truncation identity are the composed maps and functionals
of these same paths (`prop:truncation`). -/
def TruncationConstruction.MatchesData {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (data : TruncationData labels)
    (ψ : StageField j →ₗ[F2] F2) : Prop :=
  let start := cast (congrArg (fun k => StageField k →ₗ[F2] F2) construction.stage_eq.symm) ψ
  ∀ η ν,
    let trace := (construction.label η).val
    let (functional, entryMap) := TruncationTrace.terminalFactors (j - jStar) trace ν
    data.functional η ν = functional start ∧
    ∀ y : StageEntries j, data.entryMap η ν y =
      entryMap (cast (congrArg StageEntries construction.stage_eq.symm) y)

/-- A truncation witness whose labels and factors come from the interpolation and
cycle-lift recursion (`prop:truncation`). -/
def TruncationData.HasConstruction {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (data : TruncationData labels) (ψ : StageField j →ₗ[F2] F2) : Prop :=
  ∃ construction : TruncationConstruction labels, construction.Valid ∧ construction.MatchesData data ψ

end DesignPIR
