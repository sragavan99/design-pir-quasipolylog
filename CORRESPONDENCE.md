# Paper ↔ Lean correspondence

Every paper label `kind:name-with-dashes` is the Lean name `kind_name_with_dashes`:
`DesignPIR.Statements.<name>` is the statement (a `Prop`) and `DesignPIR.<name>` its proof.
[`STATUS.md`](STATUS.md) lists the status of every label.

This file lists, label by label, where the Lean statement reads the paper in a way a reader
should confirm. "Exact" means no reading choice beyond notation.

## Definitions (`DesignPIR/Defs/`)

| Paper | Lean | Notes |
|---|---|---|
| `def:pir` | `Scheme`, `Scheme.Correct`, `Scheme.TPrivate`, `Scheme.comm`, `Scheme.LinearAnswers`, `Scheme.LinearReconstruction`, `pirTask`, `PIRScheme` (`Schemes.lean`) | Databases, targets and values need not be finite in Lean (for PIR they are). The seed is uniform on a finite nonempty type. One query length and one answer length per server, fixed by the scheme. **Privacy** is written as "every value of the coalition's queries comes from equally many seeds for every target"; `Sanity/Schemes.lean` proves this is equality of the joint distributions under the uniform measure (`tPrivate_iff_lawOf`). "Linear" in the paper is `LinearAnswers ∧ LinearReconstruction`. Linear reconstruction holds for all strings, not only answers that occur, as in the paper. |
| `lem:boolean-cube` | `cubeMono`, `cubeCoeff`, `cubeDeg` (`Designs.lean`) | `x^R`, `c_R = ∑_{R' ⊆ R} g(1_{R'})` and `deg g = max{|R| : c_R ≠ 0}` for `g : {0,1}^S → V`. `deg 0 = -∞` is `⊥` in `WithBot ℕ`. Affine maps `{0,1}^{S'} → {0,1}^S` in part (2) are Mathlib's `AffineMap` over `𝔽₂`. |
| `def:design` | `MLPoly`, `MLPoly.terms`, `querySets`, `answerSets`, `HasQueryCap`, `HasAnswerCap`, `HasTableDegree`, `shift`, `diff`, `IsDesign` (`Designs.lean`) | An element of `𝓡_X` **is** a function `{0,1}^X × {0,1}^{2^X} → 𝔽₂`, as the paper allows via `lem:boolean-cube`. Its terms are read off by the coefficient formula of `lem:boolean-cube`. A term `λ^a y^S` is the pair `(a, S)`. Positions `[w]` are `Fin w = {0, …, w−1}`. Covering terms and the coefficients `f_a` are not defined (not needed on the headline chain). |
| §4.2 `cost_q` | `cost` | Exact. |
| `lem:diff-basic`(2) renaming | `rename` | Defined for any map, used only for injective ones. |
| §4.3 cycle lift | `CyclePos`, `cycAdd`, `blockMap`, `blockCopy`, `lift` | Positions of `F↑` are `Fin (2w+1)` with arithmetic mod `2w+1`. `φ_p(r) = p + r` for `r ∈ [w]` becomes `p + r + 1` for `r ∈ Fin w`. |
| `def:row-poly` | `IsRowPoly`, `translate`, `entryDeg`, `wt` (`RowPoly.lean`) | Ordinary polynomials (`MvPolynomial (Fin D) 𝔽₂`), exponents not reduced. `deg` is `totalDegree`. |
| `def:slope` | `RowPolySlope` | The paper's standing assumptions `A ≥ 1, c₀ ≥ 0` are not part of the predicate; every statement that uses it assumes them explicitly. `log` is `Real.logb 2`. |
| §5 `γ_A` | `gamma` | Exact. |
| §5.4 setup | `SchedParams`, `SchedSetup`, `schedJ₀`, `B`, `M`, `T`, `ρ`, `φ`, `ψ` (`Schedule.lean`) | `ψ(b) = max{φ(b), T}` is the step of a final pass. |
| `def:schedule` | `passCount`, `midCap`, `liftCap`, `ν`, `νStar`, `capEnd`, `NGe`, `stagePasses`, `stageCap` | A `while` loop is "the least `k` with `f^[k](b) ≤ S`" (`passCount`, via `sInf`, which is `0` if no such `k` exists). That every loop ends is asserted by `lem:pass-count`(1), as in the paper, so this convention is never relied on silently. `capEnd j` is `b_j`. |
| `lem:sched-degree`'s `d̄` | `dbar`, `dbarEnd` | `dbar j k` is `d̄` in stage `j` after the lift and `k` passes; growth `8(b − b')` per pass, with natural-number subtraction (exact because every pass lowers `b`). |
| §5.4 `rot` | `rotateSet`, `rotClass`, `rot` | Only for `w ≥ 1` positions (`Fin (m+1)`), since positions are read mod `w`. |

## Statements (`DesignPIR/Statements/`)

| Paper | Lean | Notes |
|---|---|---|
| `lem:boolean-cube` | `lem_boolean_cube` | Full: the representation of every `g : {0,1}^S → V` (`V` a vector space over `𝔽₂`) with the coefficient formula, uniqueness, (1) and (2). A third conjunct states the case `𝓡_X` in the two-argument form of `MLPoly` (`F` is the sum of its terms, and a sum of distinct monomials has exactly those terms), which is the first part for `S = X ⊔ 2^X`, `V = 𝔽₂`; designs use that form. Stated in full because the proofs of `thm:row-poly` and `prop:lowering` use (1), (2), the vector-valued version and uniqueness. |
| `lem:diff-basic` | `lem_diff_basic` | (1) exact. (2) stated for injective maps (this covers the paper's bijections and its inclusion `X ⊆ X''`): `Δ` commutes with renaming; renaming maps the terms of `F` bijectively onto their renamed copies (so it preserves caps, entries per term and covering terms); and "design iff design" for bijections. **Partial**: the "in particular" of (1) (deleting the terms without entries leaves a design with the same query sets and caps) is not stated; it follows from (1) and `lem_boolean_cube`. |
| `thm:design-to-pir` | `thm_design_to_pir` | **Partial**: only the "In particular" PIR case. Parts (1) and (2), about general product tasks and the explicit scheme, are not stated. Lengths are exactly `cost_2(𝒰*)` and `cost_2(𝒜*)` per server, as in the paper. |
| `lem:seed-design` | `lem_seed_design` | Exact (`y_X` is `fun _ y => y univ`), plus its only term `(∅, {X})`, from the paper's proof; `lem:schedule-designs` uses it for `rot(y_X) = 1`. |
| `lem:cycle-lift` | `lem_cycle_lift` | Exact. |
| `thm:row-poly` | `thm_row_poly` | Exact. |
| `prop:lowering` | `prop_lowering` | The term `τ = λ^a y_{u_1} ⋯ y_{u_D}` is given by `a` and an injective `u : Fin D → Finset X` (a term's entries are distinct). `G ∈ 𝓡_X`. |
| `lem:pass` | `lem_pass` | Assumes `1 ≤ A` and `0 ≤ c₀` (from `def:slope`; the proof uses `A ≥ 1`). "The query cap exceeds that of `F` by at most one" is stated for every query cap `k` of `F`. |
| `lem:cost-cap` | `lem_cost_cap` | Exact. |
| `lem:cap-steps` | `lem_cap_steps` | Exact, under the §5.4 setup. |
| `lem:pass-count` | `lem_pass_count` | (1) is split into: every loop ends; every pass `stageCap j k → stageCap j (k+1)`, `k < stagePasses j`, satisfies the three inequalities; `b_j ≤ B` for `j < J` (including `b_0 = 0`); `b_J ≤ T`. (2) and (3) exact. |
| `lem:sched-degree` | `lem_sched_degree` | "Throughout stage `j`" is: after the lift and after each pass of stage `j` (`k ≤ stagePasses j`). |
| `lem:rotation` | `lem_rotation` | `w ≥ 1`. In (2) the positions `p` range over all of `[w]`, as in the paper. |
| `lem:schedule-designs` | `lem_schedule_designs` | Positions `Fin (2^{J+1} − 1)`. Assumes the §5.4 setup and `RowPolySlope A c₀`. |
| `prop:general-schedule` | `prop_general_schedule` | `O(log log n · log log log n)` is `∃ f, f =O[atTop] (fun n => log log n · log log log n)`, chosen after `A, c₀` (so its constant depends only on them), with the bound for every `n ≥ 2`. |
| `thm:main-design` | `thm_main_design` | As `prop_general_schedule` with `A = 24`. |
| `thm:main` | `thm_main` | `γ_24/2 < 8.144`, and: `∃ f, f =o[atTop] (log log n)²` with, for every `n ≥ 2`, a 2-server PIR scheme that is correct, 1-private, linear, with `F₂`-linear reconstruction and `log C ≤ (γ_24/2)(log log n)² + f(n)`. **Additive reading of `o(1)`**: read multiplicatively, the bound would force `log C ≤ 0` at `n = 2`, since `log log 2 = 0`, which no scheme meets. "One round" is built into `Scheme`. |
