# Paper ↔ Lean correspondence

Results and sections are cited by their numbers in
[`paper/design-pir-quasipolylog.pdf`](paper/design-pir-quasipolylog.pdf), with the page in the
Paper column. Lean names follow the rule in the [README](README.md#names): the statement of a
result is `DesignPIR.Statements.<name>` (a `Prop`) and its proof is `DesignPIR.<name>`.
[`STATUS.md`](STATUS.md) lists the status of every result.

This file lists, result by result, where the Lean statement reads the paper in a way a reader
should confirm. "Exact" means no reading choice beyond notation.

## Definitions (`DesignPIR/Defs/`)

| Paper | Lean | Notes |
|---|---|---|
| Definition 3.3 (p. 18) | `Scheme`, `Scheme.Correct`, `Scheme.TPrivate`, `Scheme.comm`, `Scheme.LinearAnswers`, `Scheme.LinearReconstruction`, `pirTask`, `PIRScheme` (`Schemes.lean`) | Databases, targets and values need not be finite in Lean (for PIR they are). The seed is uniform on a finite nonempty type. One query length and one answer length per server, fixed by the scheme. **Privacy** is written as "every value of the coalition's queries comes from equally many seeds for every target"; `Sanity/Schemes.lean` proves this is equality of the joint distributions under the uniform measure (`tPrivate_iff_lawOf`). "Linear" in the paper is `LinearAnswers ∧ LinearReconstruction`. Linear reconstruction holds for all strings, not only answers that occur, as in the paper. |
| Lemma 3.1 (p. 17) | `cubeMono`, `cubeCoeff`, `cubeDeg` (`Designs.lean`) | `x^R`, `c_R = ∑_{R' ⊆ R} g(1_{R'})` and `deg g = max{|R| : c_R ≠ 0}` for `g : {0,1}^S → V`. `deg 0 = -∞` is `⊥` in `WithBot ℕ`. Affine maps `{0,1}^{S'} → {0,1}^S` in part (2) are Mathlib's `AffineMap` over `𝔽₂`. |
| Definition 4.1 (p. 22) | `MLPoly`, `MLPoly.terms`, `querySets`, `answerSets`, `HasQueryCap`, `HasAnswerCap`, `HasTableDegree`, `shift`, `diff`, `IsDesign` (`Designs.lean`) | An element of `𝓡_X` **is** a function `{0,1}^X × {0,1}^{2^X} → 𝔽₂`, as the paper allows via Lemma 3.1. Its terms are read off by the coefficient formula of Lemma 3.1. A term `λ^a y^S` is the pair `(a, S)`. Positions `[w]` are `Fin w = {0, …, w−1}`. Covering terms and the coefficients `f_a` are not defined (not needed in the proof of Theorem 5.1). |
| Section 4.2 (p. 24): `cost_q` | `cost` | Exact. |
| Lemma 4.2(2) (p. 22): renaming | `rename` | Defined for any map, used only for injective ones. |
| Section 4.3 (p. 26): the cycle lift | `CyclePos`, `cycAdd`, `blockMap`, `blockCopy`, `lift` | Positions of `F↑` are `Fin (2w+1)` with arithmetic mod `2w+1`. `φ_p(r) = p + r` for `r ∈ [w]` becomes `p + r + 1` for `r ∈ Fin w`. |
| Definition 5.2 (p. 33) | `IsRowPoly`, `translate`, `entryDeg`, `wt` (`RowPoly.lean`) | Ordinary polynomials (`MvPolynomial (Fin D) 𝔽₂`), exponents not reduced. `deg` is `totalDegree`. |
| Definition 5.4 (p. 33) | `RowPolySlope` | The paper's standing assumptions `A ≥ 1, c₀ ≥ 0` are not part of the predicate; every statement that uses it assumes them explicitly. `log` is `Real.logb 2`. |
| Section 5 (p. 32): `γ_A` | `gamma` | Exact. |
| Section 5.5 (p. 38): the setup | `SchedParams`, `SchedSetup`, `schedJ₀`, `B`, `M`, `T`, `ρ`, `φ`, `ψ` (`Schedule.lean`) | `ψ(b) = max{φ(b), T}` is the step of a final pass. |
| Definition 5.15 (p. 39) | `passCount`, `midCap`, `liftCap`, `ν`, `νStar`, `capEnd`, `NGe`, `stagePasses`, `stageCap` | A `while` loop is "the least `k` with `f^[k](b) ≤ S`" (`passCount`, via `sInf`, which is `0` if no such `k` exists). That every loop ends is asserted by Lemma 5.17(1), as in the paper, so this convention is never relied on silently. `capEnd j` is `b_j`. |
| Lemma 5.18 (p. 40): `d̄` | `dbar`, `dbarEnd` | `dbar j k` is `d̄` in stage `j` after the lift and `k` passes; growth `8(b − b')` per pass, with natural-number subtraction (exact because every pass lowers `b`). |
| Section 5.5 (p. 38): `rot` | `rotateSet`, `rotClass`, `rot` | Only for `w ≥ 1` positions (`Fin (m+1)`), since positions are read mod `w`. |

## Statements (`DesignPIR/Statements/`)

| Paper | Lean | Notes |
|---|---|---|
| Lemma 3.1 (p. 17) | `lem_boolean_cube` | Full: the representation of every `g : {0,1}^S → V` (`V` a vector space over `𝔽₂`) with the coefficient formula, uniqueness, (1) and (2). A third conjunct states the case `𝓡_X` in the two-argument form of `MLPoly` (`F` is the sum of its terms, and a sum of distinct monomials has exactly those terms), which is the first part for `S = X ⊔ 2^X`, `V = 𝔽₂`; designs use that form. Stated in full because the proofs of Theorem 5.3 and Proposition 5.7 use (1), (2), the vector-valued version and uniqueness. |
| Lemma 4.2 (p. 22) | `lem_diff_basic` | (1) exact. (2) stated for injective maps (this covers the paper's bijections and its inclusion `X ⊆ X''`): `Δ` commutes with renaming; renaming maps the terms of `F` bijectively onto their renamed copies (so it preserves caps, entries per term and covering terms); and "design iff design" for bijections. **Partial**: the "in particular" of (1) (deleting the terms without entries leaves a design with the same query sets and caps) is not stated; it follows from (1) and `lem_boolean_cube`. |
| Theorem 4.5 (p. 25) | `thm_design_to_pir` | **Partial**: only the "In particular" PIR case. Parts (1) and (2), about general product tasks and the explicit scheme, are not stated. Lengths are exactly `cost_2(𝒰*)` and `cost_2(𝒜*)` per server, as in the paper. |
| Lemma 4.6 (p. 26) | `lem_seed_design` | Exact (`y_X` is `fun _ y => y univ`), plus its only term `(∅, {X})`, from the paper's proof; Lemma 5.20 uses it for `rot(y_X) = 1`. |
| Lemma 4.7 (p. 26) | `lem_cycle_lift` | Exact. |
| Theorem 5.3 (p. 33) | `thm_row_poly` | Exact. |
| Proposition 5.7 (p. 35) | `prop_lowering` | The term `τ = λ^a y_{u_1} ⋯ y_{u_D}` is given by `a` and an injective `u : Fin D → Finset X` (a term's entries are distinct). `G ∈ 𝓡_X`. |
| Lemma 5.10 (p. 37) | `lem_pass` | Assumes `1 ≤ A` and `0 ≤ c₀` (from Definition 5.4; the proof uses `A ≥ 1`). "The query cap exceeds that of `F` by at most one" is stated for every query cap `k` of `F`. |
| Lemma 5.12 (p. 38) | `lem_cost_cap` | Exact. |
| Lemma 5.16 (p. 39) | `lem_cap_steps` | Exact, under the setup of Section 5.5. |
| Lemma 5.17 (p. 39) | `lem_pass_count` | (1) is split into: every loop ends; every pass `stageCap j k → stageCap j (k+1)`, `k < stagePasses j`, satisfies the three inequalities; `b_j ≤ B` for `j < J` (including `b_0 = 0`); `b_J ≤ T`. (2) and (3) exact. |
| Lemma 5.18 (p. 40) | `lem_sched_degree` | "Throughout stage `j`" is: after the lift and after each pass of stage `j` (`k ≤ stagePasses j`). |
| Lemma 5.19 (p. 41) | `lem_rotation` | `w ≥ 1`. In (2) the positions `p` range over all of `[w]`, as in the paper. |
| Lemma 5.20 (p. 41) | `lem_schedule_designs` | Positions `Fin (2^{J+1} − 1)`. Assumes the setup of Section 5.5 and `RowPolySlope A c₀`. |
| Proposition 5.21 (p. 41) | `prop_general_schedule` | `O(log log n · log log log n)` is `∃ f, f =O[atTop] (fun n => log log n · log log log n)`, chosen after `A, c₀` (so its constant depends only on them). The paper states the bound for all sufficiently large `n`; Lean states it for every `n ≥ 2`, which is stronger (the function `f` absorbs the finitely many small `n`). |
| Theorem 5.22 (p. 42) | `thm_main_design` | As `prop_general_schedule` with `A = 24`. |
| Theorem 5.1 (p. 33) | `thm_main` | `γ_24/2 < 8.144`, and: `∃ f, f =o[atTop] (log log n)²` with, for every `n ≥ 2`, a 2-server PIR scheme that is correct, 1-private, linear, with `F₂`-linear reconstruction and `log C ≤ (γ_24/2)(log log n)² + f(n)`. The paper states this for all sufficiently large `n`, with `(γ_24/2 + o(1))(log log n)²`; Lean states it for every `n ≥ 2` with the additive `o((log log n)²)`, which is stronger and implies the paper's form. (A bound at every `n ≥ 2` needs the additive form: read multiplicatively at `n = 2`, it would force `log C ≤ 0`, since `log log 2 = 0`.) "One round" is built into `Scheme`. |
