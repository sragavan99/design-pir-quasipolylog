import DesignPIR.Defs.Schedule

/-!
# Statements of “Two-server PIR” used in the proof of `thm:main`

`thm:main ← thm:main-design + thm:design-to-pir`;
`thm:main-design ← prop:general-schedule + thm:row-poly`;
`prop:general-schedule ← lem:cost-cap, lem:pass-count, lem:schedule-designs`;
`lem:schedule-designs ← def:schedule, lem:seed-design, lem:cycle-lift, lem:pass, lem:rotation,
lem:pass-count, lem:sched-degree`; `lem:pass ← prop:lowering, lem:diff-basic`;
`lem:pass-count ← lem:cap-steps`; `lem:sched-degree ← lem:pass-count`;
`lem:rotation ← lem:cycle-lift`; `lem:cycle-lift ← lem:diff-basic`;
`thm:row-poly, prop:lowering ← lem:boolean-cube`; and every label about designs may use
`lem:boolean-cube` (a polynomial is the sum of its terms).

## Asymptotic forms

The paper's `O(·)` and `o(1)` are read in the standard way, as functions of `n` with the stated
behaviour as `n → ∞`, chosen once for all `n`:

* `log C ≤ (γ/2 + o(1)) (log log n)^2` is
  `∃ f, f =o[atTop] (log log n)^2 ∧ ∀ n ≥ 2, … log C ≤ γ/2 · (log log n)^2 + f n`;
* `… + O(log log n · log log log n)` is
  `∃ f, f =O[atTop] (log log n · log log log n) ∧ ∀ n ≥ 2, … ≤ … + f n`.

`f` is free at finitely many `n`, so these forms say nothing beyond the asymptotics, as in the
paper. At `n = 2` the multiplicative reading of `o(1)` would force `log C ≤ 0`, since
`log log 2 = 0`; the additive reading is what the paper means.
-/

namespace DesignPIR.Statements

open Finset Filter Asymptotics

/-- `thm:row-poly`: for all integers `h, D ≥ 1` there is a row polynomial of gap `h` in `D`
variables with degree at most `2^{24h} D^3` and entry degree at most `D + 8h`. -/
def thm_row_poly : Prop :=
  ∀ h D : ℕ, 1 ≤ h → 1 ≤ D → ∃ P : MvPolynomial (Fin D) F2,
    IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ (24 * h) * D ^ 3 ∧ entryDeg P ≤ D + 8 * h

/-- `prop:lowering`: let `τ = λ^a y_{u_1} ⋯ y_{u_D}` be a term with `D ≥ 1` entries (so the `u_i`
are distinct) and an answer set of size `r ≥ 1`, let `1 ≤ h ≤ r`, and let `P` be a row polynomial
of gap `h` in `D` variables with `deg P ≤ 2^r - 1` and entry degree `E`. Then there is a
polynomial `G` with `ΔG = Δτ` such that every term of `G` (1) has an answer set contained in `a`,
with at most `r - h` positions; (2) has query sets of the form `u_i` or `u_i ∪ {p}`, with
`i ∈ [D]` and `p ∈ a`; (3) has at most `max{D, E}` entries. -/
def prop_lowering : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (D : ℕ) (a : Finset X) (u : Fin D → Finset X)
    (h : ℕ) (P : MvPolynomial (Fin D) F2),
    1 ≤ D → Function.Injective u → 1 ≤ a.card → 1 ≤ h → h ≤ a.card →
    IsRowPoly h P → P.totalDegree ≤ 2 ^ a.card - 1 →
    ∃ G : MLPoly X,
      diff G = diff (monomial a (univ.image u)) ∧
      ∀ m ∈ G.terms,
        (m.1 ⊆ a ∧ m.1.card ≤ a.card - h) ∧
        (∀ v ∈ m.2, ∃ i, v = u i ∨ ∃ p ∈ a, v = insert p (u i)) ∧
        m.2.card ≤ max D (entryDeg P)

/-- `lem:pass`: suppose row polynomials of slope `A` with constant `c₀` exist (`def:slope` takes
`A ≥ 1` and `c₀ ≥ 0`; the proof uses `A ≥ 1`). Let `F` be a design
on `w` positions with answer cap `b` and table degree at most `d ≥ 1`, and let `0 ≤ b' < b` with
`A(b - b') + 3 log d + c₀ < b`. Then there is a design `F'` on the same positions with answer cap
`b'` and table degree at most `d + 8(b - b')`, each of whose query sets is a query set `u` of `F`
or `u ∪ {p}` for a position `p`. In particular, the query cap of `F'` exceeds that of `F` by at
most one. -/
def lem_pass : Prop :=
  ∀ (A c₀ : ℝ), 1 ≤ A → 0 ≤ c₀ → RowPolySlope A c₀ →
  ∀ (X : Type) [Fintype X] [DecidableEq X] (F : MLPoly X) (b d b' : ℕ),
    IsDesign F → F.HasAnswerCap b → F.HasTableDegree d → 1 ≤ d → b' < b →
    A * ((b : ℝ) - b') + 3 * Real.logb 2 d + c₀ < b →
    ∃ F' : MLPoly X, IsDesign F' ∧ F'.HasAnswerCap b' ∧ F'.HasTableDegree (d + 8 * (b - b')) ∧
      (∀ v ∈ F'.querySets, ∃ u ∈ F.querySets, v = u ∨ ∃ p, v = insert p u) ∧
      ∀ k, F.HasQueryCap k → F'.HasQueryCap (k + 1)

/-- `lem:cost-cap`: if every set in a family `𝒮` of subsets of `[w]` has at most `T` elements,
then `cost_2(𝒮) ≤ (1 + 2w)^T`. -/
def lem_cost_cap : Prop :=
  ∀ (w T : ℕ) (S : Finset (Finset (Fin w))), (∀ s ∈ S, s.card ≤ T) →
    cost 2 S ≤ (1 + 2 * w) ^ T

/-- `lem:cap-steps` (setup of “A schedule for any slope”): for every integer `b > M`, `ρb < φ(b) < b` and
`φ(b) - M ≤ ρ(b - M)`; moreover every integer `b' ≥ φ(b)` satisfies `A(b - b') + M - A < b`. -/
def lem_cap_steps : Prop :=
  ∀ S : SchedParams, SchedSetup S → ∀ b : ℕ, S.M < b →
    S.ρ * b < S.φ b ∧ S.φ b < b ∧ (S.φ b : ℝ) - S.M ≤ S.ρ * ((b : ℝ) - S.M) ∧
    ∀ b' : ℕ, S.φ b ≤ b' → S.A * ((b : ℝ) - b') + S.M - S.A < b

/-- `lem:pass-count` (setup of “A schedule for any slope”). (1) Every pass goes from an answer cap `b > M` to an answer
cap `b'` with `0 ≤ b' < b` and `A(b - b') + M - A < b`; the schedule is well defined (every loop
ends because its condition fails); `b_j ≤ B` for `j < J`, and `b_J ≤ T`. (2)
`N_{≥ j} < γ (J - j + 14)` for every `j ∈ [J]`. (3) `ν_* < 2γ log J + 1`. -/
def lem_pass_count : Prop :=
  ∀ S : SchedParams, SchedSetup S →
    -- (1) well defined: each loop reaches its stopping condition
    (∀ j ∈ Icc 1 S.J, ∃ k, S.φ^[k] (S.liftCap j) ≤ S.B) ∧
    (∃ k, S.ψ^[k] (S.midCap S.J) ≤ S.T) ∧
    -- (1) every pass, intermediate or final
    (∀ j ∈ Icc 1 S.J, ∀ k < S.stagePasses j,
      let b := S.stageCap j k
      let b' := S.stageCap j (k + 1)
      S.M < b ∧ b' < b ∧ S.A * ((b : ℝ) - b') + S.M - S.A < b) ∧
    -- (1) the caps at the ends of the stages
    (∀ j < S.J, S.capEnd j ≤ S.B) ∧ S.capEnd S.J ≤ S.T ∧
    -- (2)
    (∀ j ∈ Icc 1 S.J, (S.NGe j : ℝ) < gamma S.A * ((S.J : ℝ) - j + 14)) ∧
    -- (3)
    (S.νStar : ℝ) < 2 * gamma S.A * Real.logb 2 S.J + 1

/-- `lem:sched-degree` (setup of “A schedule for any slope”): `d̄ < 33 · 2^j` throughout stage `j`, for every `j ∈ [J]`;
in particular `3 log d̄ + c₀ < M - A` throughout. "Throughout stage `j`" is after its lift and
after each of its passes. -/
def lem_sched_degree : Prop :=
  ∀ S : SchedParams, SchedSetup S → ∀ j ∈ Icc 1 S.J, ∀ k ≤ S.stagePasses j,
    S.dbar j k < 33 * 2 ^ j ∧ 3 * Real.logb 2 (S.dbar j k) + S.c₀ < S.M - S.A

/-- `lem:rotation`: let `F` be a design on `w` positions with query cap `k`. (1)
`rot(F↑) ≤ max{1, k} · rot(F)`. (2) If `F'` is a design on `[w]` each of whose query sets is a
query set `u` of `F` or `u ∪ {p}` with `p ∈ [w]`, then `rot(F') ≤ (w + 1) rot(F)`. Positions are
`Fin (m + 1)`, so `w = m + 1 ≥ 1`. -/
def lem_rotation : Prop :=
  ∀ (m : ℕ) (F : MLPoly (Fin (m + 1))) (k : ℕ), IsDesign F → F.HasQueryCap k →
    rot (lift F) ≤ max 1 k * rot F ∧
    ∀ F' : MLPoly (Fin (m + 1)), IsDesign F' →
      (∀ v ∈ F'.querySets, ∃ u ∈ F.querySets, v = u ∨ ∃ p, v = insert p u) →
      rot F' ≤ (m + 1 + 1) * rot F

/-- `lem:schedule-designs` (setup of “A schedule for any slope”): there is a design `G` on `w_J = 2^{J+1} - 1` positions
with answer cap `T` and query cap at most `k := 1 + N_{≥1} + ν_*` such that
`log rot(G) ≤ J log k + ∑_{j=1}^J (j + 1) ν_j + (J + 1) ν_*`. Here `2^{J+1} - 1 = m + 1` with
`m = 2^{J+1} - 2`. -/
def lem_schedule_designs : Prop :=
  ∀ S : SchedParams, SchedSetup S → RowPolySlope S.A S.c₀ →
    let k := 1 + S.NGe 1 + S.νStar
    ∃ G : MLPoly (Fin (2 ^ (S.J + 1) - 2 + 1)),
      IsDesign G ∧ G.HasAnswerCap S.T ∧ G.HasQueryCap k ∧
      Real.logb 2 (rot G) ≤
        S.J * Real.logb 2 k + ∑ j ∈ Icc 1 S.J, ((j : ℝ) + 1) * S.ν j + ((S.J : ℝ) + 1) * S.νStar

/-- `prop:general-schedule`: let `A ≥ 10` and `c₀ ≥ 0` be reals such that row polynomials of slope
`A` with constant `c₀` exist. For every `n ≥ 2` there is a design `G` on `w ≥ log n` positions with
`log(cost_2(𝒰(G)) + cost_2(𝒜(G))) ≤ (γ_A/2)(log log n)^2 + O(log log n · log log log n)`, the
constant in `O(·)` depending only on `A` and `c₀`. -/
def prop_general_schedule : Prop :=
  ∀ A c₀ : ℝ, 10 ≤ A → 0 ≤ c₀ → RowPolySlope A c₀ →
    ∃ f : ℕ → ℝ, f =O[atTop] (fun n => loglog n * Real.logb 2 (loglog n)) ∧
      ∀ n : ℕ, 2 ≤ n → ∃ w : ℕ, Real.logb 2 n ≤ w ∧ ∃ G : MLPoly (Fin w), IsDesign G ∧
        Real.logb 2 (cost 2 G.querySets + cost 2 G.answerSets) ≤
          gamma A / 2 * loglog n ^ 2 + f n

/-- `thm:main-design`: for every `n ≥ 2` there is a design `G` on `w ≥ log n` positions with
`log(cost_2(𝒰(G)) + cost_2(𝒜(G))) ≤ (γ_24/2)(log log n)^2 + O(log log n · log log log n)`. -/
def thm_main_design : Prop :=
  ∃ f : ℕ → ℝ, f =O[atTop] (fun n => loglog n * Real.logb 2 (loglog n)) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ w : ℕ, Real.logb 2 n ≤ w ∧ ∃ G : MLPoly (Fin w), IsDesign G ∧
      Real.logb 2 (cost 2 G.querySets + cost 2 G.answerSets) ≤
        gamma 24 / 2 * loglog n ^ 2 + f n

/-- `thm:main`: for every `n ≥ 2` there is a one-round two-server PIR scheme for `n`-bit
databases, perfectly private against each server and always correct, whose total communication
`C` satisfies `log C ≤ (γ_24/2 + o(1))(log log n)^2`, where
`γ_24/2 = 1/(2 log(24/23)) < 8.144`. Each answer is `F_2`-linear in the database, and the client
recovers `DB_i` as an `F_2`-linear function of the two answers. -/
def thm_main : Prop :=
  gamma 24 / 2 < 8.144 ∧
  ∃ f : ℕ → ℝ, f =o[atTop] (fun n => loglog n ^ 2) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ P : PIRScheme n 2,
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.LinearReconstruction ∧
      Real.logb 2 P.comm ≤ gamma 24 / 2 * loglog n ^ 2 + f n

end DesignPIR.Statements
