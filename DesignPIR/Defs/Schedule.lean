import DesignPIR.Defs.Designs
import DesignPIR.Defs.RowPoly

/-!
# The schedule of “A schedule for any slope” (`def:schedule`) and counting up to rotation

## The setup of “A schedule for any slope”

`A ≥ 10` and `c₀ ≥ 0` are reals, `ρ = 1 - 1/A`, `γ = γ_A`, the top stage `J` is an integer with
`J ≥ J₀ = ⌈A + c₀⌉ + 17`, and

`B = J^2`, `M = 3J + c₀ + A + 16`, `T = ⌈M⌉`, `φ(b) = ⌊b - (b - M)/A⌋`.

The hypotheses on `A`, `c₀` and `J` are not part of the definitions below; the statements that
need them assume them (`SchedSetup`).

## The schedule

`def:schedule` runs `while` loops. A loop "while `b > S`, replace `b` by `f(b)`" from `b` makes
`k` passes, where `k` is the least number with `f^[k](b) ≤ S` (`passCount`). The paper's claim
that the schedule is well defined (`lem:pass-count`(1)) is the claim that such a `k` exists. If it
did not, `sInf ∅ = 0` would make `passCount` zero; the statements of `lem:pass-count` assert
existence, so this convention is never silently relied on.
-/

namespace DesignPIR

open Finset

/-- The parameters of “A schedule for any slope”: the slope `A`, the constant `c₀` and the top stage `J`. -/
structure SchedParams where
  A : ℝ
  c₀ : ℝ
  J : ℕ

/-- `J₀ = ⌈A + c₀⌉ + 17`. -/
noncomputable def schedJ₀ (A c₀ : ℝ) : ℕ :=
  ⌈A + c₀⌉₊ + 17

/-- The setup of “A schedule for any slope”: `A ≥ 10`, `c₀ ≥ 0`, and `J ≥ J₀`. -/
def SchedSetup (S : SchedParams) : Prop :=
  10 ≤ S.A ∧ 0 ≤ S.c₀ ∧ schedJ₀ S.A S.c₀ ≤ S.J

namespace SchedParams

variable (S : SchedParams)

/-- `B = J^2`, the answer cap during the construction. -/
def B : ℕ := S.J ^ 2

/-- `M = 3J + c₀ + A + 16`. -/
def M : ℝ := 3 * S.J + S.c₀ + S.A + 16

/-- `T = ⌈M⌉`, the final answer cap. -/
noncomputable def T : ℕ := ⌈S.M⌉₊

/-- `ρ = 1 - 1/A`. -/
noncomputable def ρ : ℝ := 1 - 1 / S.A

/-- `φ(b) = ⌊b - (b - M)/A⌋`, the answer cap after a pass from answer cap `b`. -/
noncomputable def φ (b : ℕ) : ℕ := ⌊(b : ℝ) - ((b : ℝ) - S.M) / S.A⌋₊

/-- The step of a final pass: `b ↦ max{φ(b), T}`. -/
noncomputable def ψ (b : ℕ) : ℕ := max (S.φ b) S.T

end SchedParams

/-- The number of passes of the loop "while `b > S`, replace `b` by `f(b)`", started at `b`: the
least `k` with `f^[k](b) ≤ S`. -/
noncomputable def passCount (f : ℕ → ℕ) (S b : ℕ) : ℕ :=
  sInf {k | f^[k] b ≤ S}

namespace SchedParams

variable (S : SchedParams)

/-- The answer cap at the end of the intermediate passes of stage `j`, for `0 ≤ j ≤ J`
(`0` at `j = 0`). For `j < J` this is `b_j`. -/
noncomputable def midCap : ℕ → ℕ
  | 0 => 0
  | j + 1 => S.φ^[passCount S.φ S.B (2 * midCap j + 1)] (2 * midCap j + 1)

/-- The answer cap right after the lift of stage `j ≥ 1`: `2 b_{j-1} + 1`. -/
noncomputable def liftCap (j : ℕ) : ℕ := 2 * S.midCap (j - 1) + 1

/-- `ν_j`, the number of intermediate passes of stage `j ≥ 1`. -/
noncomputable def ν (j : ℕ) : ℕ := passCount S.φ S.B (S.liftCap j)

/-- `ν_*`, the number of final passes (stage `J`). -/
noncomputable def νStar : ℕ := passCount S.ψ S.T (S.midCap S.J)

/-- `b_j`, the answer cap at the end of stage `j`, for `0 ≤ j ≤ J`. -/
noncomputable def capEnd (j : ℕ) : ℕ :=
  if j = S.J then S.ψ^[S.νStar] (S.midCap S.J) else S.midCap j

/-- `N_{≥ j} = ν_j + ν_{j+1} + ⋯ + ν_J`. -/
noncomputable def NGe (j : ℕ) : ℕ := ∑ i ∈ Icc j S.J, S.ν i

/-- The number of passes of stage `j`: `ν_j`, plus `ν_*` at `j = J`. -/
noncomputable def stagePasses (j : ℕ) : ℕ := S.ν j + if j = S.J then S.νStar else 0

/-- The answer cap in stage `j ≥ 1` after its lift and its first `k` passes
(`k ≤ stagePasses j`): intermediate passes first, then, at `j = J`, final passes. -/
noncomputable def stageCap (j k : ℕ) : ℕ :=
  if k ≤ S.ν j then S.φ^[k] (S.liftCap j) else S.ψ^[k - S.ν j] (S.midCap j)

/-- `lem:sched-degree`: the number `d̄`, which starts at `1`, doubles at each lift and grows by
`8(b - b')` at each pass from `b` to `b'`. `dbar j k` is its value in stage `j ≥ 1` after the lift
and the first `k` passes of the stage; `dbarEnd j` is its value at the end of stage `j` (`1` at
`j = 0`). The growth of a pass is written with natural-number subtraction; every pass has
`b' < b` (`lem:pass-count`(1)), so it is exact. -/
noncomputable def dbarEnd : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * dbarEnd j +
      ∑ i ∈ range (S.stagePasses (j + 1)), 8 * (S.stageCap (j + 1) i - S.stageCap (j + 1) (i + 1))

/-- `d̄` in stage `j ≥ 1` after its lift and its first `k` passes. -/
noncomputable def dbar (j k : ℕ) : ℕ :=
  2 * S.dbarEnd (j - 1) + ∑ i ∈ range k, 8 * (S.stageCap j i - S.stageCap j (i + 1))

end SchedParams

/-! ### Rotation classes (“A schedule for any slope”, before `lem:rotation`) -/

/-- The rotation `s + c = {x + c : x ∈ s}` of a set of positions of `[w]`, read modulo `w`. Only
positive `w` occurs, written `w = m + 1`. -/
def rotateSet {m : ℕ} (s : Finset (Fin (m + 1))) (c : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  s.image (· + c)

/-- The rotation class of `s`: the set of its rotations. -/
def rotClass {m : ℕ} (s : Finset (Fin (m + 1))) : Finset (Finset (Fin (m + 1))) :=
  univ.image (rotateSet s)

/-- `rot(F)`, the number of rotation classes that contain a query set of `F`. -/
def rot {m : ℕ} (F : MLPoly (Fin (m + 1))) : ℕ :=
  (F.querySets.image rotClass).card

end DesignPIR
