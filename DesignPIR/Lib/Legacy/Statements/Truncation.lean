import DesignPIR.Defs.Truncation

/-! # Interpolation and truncation statements from “Doubly-efficient PIR” -/

/-!
Earlier forms of some statements, kept with their proofs so that later proofs can reuse
them. The current statements are in `DesignPIR/Statements/`.
-/

namespace DesignPIR.Legacy.Statements

open Classical in
/-- `lem:interp-functional`. For a polynomial of degree less than the node count in `X`,
applying `ψ` to its coefficients after substituting `θ` for `X` gives the weighted sum of
its evaluations at the nodes. The equality is of polynomials in the remaining variables
over the interpolation field. Each field has its own `F₂`-algebra structure. -/
def lem_interp_functional : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra F2 K] [Algebra F2 E],
    ∀ (θ : K) (ψ : K →ₗ[F2] F2) (nodes : Finset E) (σ : Type)
      (g : Polynomial (MvPolynomial σ F2)),
      g.degree < (nodes.card : WithBot ℕ) →
      MvPolynomial.map (algebraMap F2 E) (applyCoefficientFunctional ψ
        (g.eval₂ (MvPolynomial.map (algebraMap F2 K)) (MvPolynomial.C θ))) =
      ∑ x : nodes, MvPolynomial.C (σ := σ) (interpolationWeight θ ψ nodes x) *
        g.eval₂ (MvPolynomial.map (algebraMap F2 E)) (MvPolynomial.C (x : E))

/-- `lem:lowering-interp`. For every set of interpolation nodes of the given size, a lowering
step has interpolation data on exactly these nodes, common to all resulting answer sets below
`ℓ`, with the given coordinate support. The interpolation formulas identify the weights and
maps. The paper's proof works for any such set ("let `Ξ_ℓ` be any set"), and the subsection
"Running times" fixes one. The second part says the same of every data on a node set of this
size that follows the formulas, so data computed from a fixed node set are valid as they stand. -/
def lem_lowering_interp : Prop :=
  ∀ (j ℓ : ℕ), 2 ≤ j → j + 1 ≤ ℓ → ℓ ≤ 2 * j - 1 →
    (∀ nodes : Finset (StageField j), nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1) →
      ∃ data : LoweringInterpolationData j,
        data.nodes = nodes ∧ data.Valid ℓ ∧ data.FollowsFormula ℓ) ∧
    ∀ data : LoweringInterpolationData j, data.nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1) →
      data.FollowsFormula ℓ → data.Valid ℓ

/-- `lem:stage-expansion`. For every valid choice of interpolation nodes, every stage after
the seed has a bounded family of labels expressing each coefficient through products of two
coefficients of the preceding stage. The stage labels index the valid traces through the
lowering steps, whose interpolation data use the chosen nodes. The second part says that
every stage data recorded by a valid trace are valid, whatever the order of the stage labels
and whatever node sets of the right sizes the lowering steps use. -/
def lem_stage_expansion : Prop :=
  (∀ ξ : NodeChoice, ξ.Valid → ∀ j : ℕ, ∃ data : StageExpansionData j, data.Valid ∧
    ∃ trace : StageExpansionTrace data, trace.Valid ∧ trace.UsesNodes ξ) ∧
  ∀ (j : ℕ) (data : StageExpansionData j) (trace : StageExpansionTrace data),
    trace.Valid → data.Valid

/-- `lem:two-children`. Starting at stage two, for every set of child nodes of the given size,
the label family can be fixed independently of the top functional, and the two factors of each
summand can be evaluated over the preceding stage's field after applying the child maps and
functionals determined by the basis index and two nodes of the label, taken from exactly this
set. The second part says that, for every valid stage expansion (including one that does not
come from lowering traces), every valid trace, whatever the order of its labels and its node set
of the right size, gives, for every functional, valid data matching it (`MatchesData`). -/
def lem_two_children : Prop :=
  ∀ (j : ℕ), 1 ≤ j →
    (∀ nodes : Finset (StageField j),
      nodes.card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) →
      ∀ stage : StageExpansionData j, stage.Valid →
      ∃ (labels : TwoChildrenLabels stage) (trace : TwoChildrenTrace labels),
        trace.nodes = nodes ∧ trace.Valid ∧
        ∀ ψ : StageField (j + 1) →ₗ[F2] F2,
          ∃ data : TwoChildrenData labels, data.Valid ψ ∧ trace.MatchesData data ψ) ∧
    ∀ stage : StageExpansionData j, stage.Valid →
      ∀ (labels : TwoChildrenLabels stage) (trace : TwoChildrenTrace labels), trace.Valid →
        ∀ (ψ : StageField (j + 1) →ₗ[F2] F2) (data : TwoChildrenData labels),
          trace.MatchesData data ψ → data.Valid ψ

/-- `prop:truncation`. For every valid choice of interpolation nodes, between stages `j` and
`jStar`, a bounded path-label family with disjoint terminal blocks works for every top
functional. The labels and factors come from the binary recursion on the chosen nodes, and
its coefficient expansion evaluates the original binary coefficient when the functional is
`π_j`. The second part says that every valid construction, whatever the orders of its stage,
child and path labels and whatever node sets of the right sizes its stages use, gives valid
data for every functional. -/
def prop_truncation : Prop :=
  (∀ ξ : NodeChoice, ξ.Valid → ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
    ∃ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
      construction.Valid ∧ construction.UsesNodes ξ ∧ ∀ ψ : StageField j →ₗ[F2] F2,
        ∃ data : TruncationData labels, data.Valid ψ ∧ construction.MatchesData data ψ) ∧
  ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
    ∀ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
      construction.Valid → ∀ (ψ : StageField j →ₗ[F2] F2) (data : TruncationData labels),
        construction.MatchesData data ψ → data.Valid ψ

end DesignPIR.Legacy.Statements
