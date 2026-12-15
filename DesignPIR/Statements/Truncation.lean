import DesignPIR.Defs.Truncation
import DesignPIR.Defs.TruncationWithGenerators

/-! # Interpolation and truncation statements from “Doubly-efficient PIR” -/

namespace DesignPIR.Statements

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

/-- `lem:lowering-interp`. For every choice of generators, there are interpolation
data using the specified number of nodes. The same weights and maps work for all
resulting answer sets of size below `ℓ`. The proof works for any node set of the
required size. Every such data following the weight and map formulas satisfy the
coefficient identity and coordinate support conditions. -/
def lem_lowering_interp : Prop :=
  ∀ (choices : LagrangeFieldChoices) (j ℓ : ℕ), 2 ≤ j → j + 1 ≤ ℓ → ℓ ≤ 2 * j - 1 →
    (∃ data : LoweringInterpolationData j, data.ValidWith choices ℓ ∧ data.FollowsFormulaWith choices ℓ) ∧
    (∀ nodes : Finset (StageField j), nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1) →
      ∃ data : LoweringInterpolationData j,
        data.nodes = nodes ∧ data.ValidWith choices ℓ ∧ data.FollowsFormulaWith choices ℓ) ∧
    ∀ data : LoweringInterpolationData j, data.nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1) →
      data.FollowsFormulaWith choices ℓ → data.ValidWith choices ℓ

/-- `lem:stage-expansion`. For every choice of generators, every stage after the seed
has a bounded family of labels expressing each coefficient through products of two
coefficients of the preceding stage. The labels index the valid traces through the
scheduled lowerings. The interpolation data can use any node sets of the required
sizes for those steps. Every valid trace gives valid stage data. -/
def lem_stage_expansion : Prop :=
  ∀ (choices : LagrangeFieldChoices) (j : ℕ),
    (∃ (data : StageExpansionData j) (trace : StageExpansionTrace data),
      data.ValidWith choices ∧ trace.ValidWith choices) ∧
    (∀ ξ : NodeChoice, ξ.ValidStageLowerings j →
      ∃ (data : StageExpansionData j) (trace : StageExpansionTrace data),
        data.ValidWith choices ∧ trace.ValidWith choices ∧ trace.UsesNodes ξ) ∧
    ∀ (data : StageExpansionData j) (trace : StageExpansionTrace data),
      trace.ValidWith choices → data.ValidWith choices

/-- `lem:two-children`. For every choice of generators and valid expansion at stage two
or later, a label family exists independently of the top functional. The construction
can use any supplied child node set of the required size. Each factor is evaluated over
the preceding stage's field using the maps and functionals from the label's basis index
and two nodes. Every valid trace gives valid data matching it for every top functional. -/
def lem_two_children : Prop :=
  ∀ (choices : LagrangeFieldChoices) (j : ℕ), 1 ≤ j →
    (∀ stage : StageExpansionData j, stage.ValidWith choices →
      ∃ (labels : TwoChildrenLabels stage) (trace : TwoChildrenTrace labels),
        trace.Valid ∧ ∀ ψ : StageField (j + 1) →ₗ[F2] F2,
          ∃ data : TwoChildrenData labels,
            data.ValidWith choices ψ ∧ trace.MatchesDataWith choices data ψ) ∧
    (∀ nodes : Finset (StageField j),
      nodes.card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) →
      ∀ stage : StageExpansionData j, stage.ValidWith choices →
      ∃ (labels : TwoChildrenLabels stage) (trace : TwoChildrenTrace labels),
        trace.nodes = nodes ∧ trace.Valid ∧
        ∀ ψ : StageField (j + 1) →ₗ[F2] F2,
          ∃ data : TwoChildrenData labels,
            data.ValidWith choices ψ ∧ trace.MatchesDataWith choices data ψ) ∧
    ∀ stage : StageExpansionData j, stage.ValidWith choices →
      ∀ (labels : TwoChildrenLabels stage) (trace : TwoChildrenTrace labels), trace.Valid →
        ∀ (ψ : StageField (j + 1) →ₗ[F2] F2) (data : TwoChildrenData labels),
          trace.MatchesDataWith choices data ψ → data.ValidWith choices ψ

/-- `prop:truncation`. For every choice of generators and terminal-block numbering,
a bounded family of path labels between stages `j` and `jStar` has disjoint terminal
blocks and works for every top functional. The labels and factors come from a binary
recursion using any supplied node sets of the required sizes between those stages.
The expansion evaluates the original binary coefficient at the functional `π_j`.
Every valid construction gives valid data for each functional, with any order of
the stage, child and path labels. -/
def prop_truncation : Prop :=
  ∀ (choices : LagrangeFieldChoices) (j jStar : ℕ), 1 ≤ jStar → jStar < j →
    ∀ order : TruncationBlockOrder j jStar,
      (∃ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
        construction.ValidWith choices order ∧ ∀ ψ : StageField j →ₗ[F2] F2,
          ∃ data : TruncationData labels,
            data.ValidWith choices ψ ∧ construction.MatchesDataWith choices data ψ order) ∧
      (∀ ξ : NodeChoice, ξ.ValidTruncation j jStar →
        ∃ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
          construction.ValidWith choices order ∧ construction.UsesNodes ξ ∧
          ∀ ψ : StageField j →ₗ[F2] F2, ∃ data : TruncationData labels,
            data.ValidWith choices ψ ∧ construction.MatchesDataWith choices data ψ order) ∧
      ∀ (labels : TruncationLabels j jStar) (construction : TruncationConstruction labels),
        construction.ValidWith choices order → ∀ (ψ : StageField j →ₗ[F2] F2) (data : TruncationData labels),
          construction.MatchesDataWith choices data ψ order → data.ValidWith choices ψ

end DesignPIR.Statements
