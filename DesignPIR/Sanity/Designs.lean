import DesignPIR.Defs.Schedule

/-!
# Sanity checks for designs (`Defs/Designs.lean`) and rotation classes (`Defs/Schedule.lean`)

Small cases checked by evaluation, so that the reviewer can see that the function representation
of `𝓡_X` reads off terms, query sets and answer sets as the paper does.
-/

namespace DesignPIR.Sanity

open DesignPIR Finset

set_option maxRecDepth 100000

/-- Designs on small position sets can be checked by evaluation. -/
local instance {X : Type} [Fintype X] [DecidableEq X] (F : MLPoly X) : Decidable (IsDesign F) :=
  inferInstanceAs (Decidable (diff F = _))

/-- The terms of a single monomial are that monomial: `λ_0 y_{1}` on two positions. -/
example : (monomial ({0} : Finset (Fin 2)) {{1}}).terms = {({0}, {{1}})} := by
  decide

/-- The terms of a sum of two monomials: `λ_0 y_{1} + y_{0,1}` on two positions. -/
example : MLPoly.terms (X := Fin 2) (fun l y => monomial {0} {{1}} l y + monomial ∅ {univ} l y) =
    {({0}, {{1}}), (∅, {univ})} := by
  decide

/-- Products reduce exponents: `λ_0 · λ_0 = λ_0` and `y_u · y_u = y_u` (`def:design`). -/
example : MLPoly.terms (X := Fin 2) (fun l y => monomial {0} {{1}} l y * monomial {0} {{1}} l y) =
    {({0}, {{1}})} := by
  decide

/-- `y_X` on two positions (`lem:seed-design`) is a design, with query sets `{X}` and answer sets
`{∅}`. -/
example : IsDesign (fun _ y => y univ : MLPoly (Fin 2)) := by
  decide

example : MLPoly.querySets (X := Fin 2) (fun _ y => y univ) = {univ} := by
  decide

example : MLPoly.answerSets (X := Fin 2) (fun _ y => y univ) = {∅} := by
  decide

/-- `y_{0}` on two positions is not a design: `Δ y_{0} = λ_0 ≠ λ_0 λ_1`. -/
example : ¬ IsDesign (fun _ y => y {0} : MLPoly (Fin 2)) := by
  decide

/-- The zero polynomial is never a design: `Δ 0 = 0 ≠ λ^X`. -/
theorem not_isDesign_zero (X : Type) [Fintype X] [DecidableEq X] :
    ¬ IsDesign (fun _ _ => 0 : MLPoly X) := by
  intro h
  have := congrFun (congrFun h fun _ => 1) fun _ => 0
  simp [diff] at this

/-- `cost_2` of the family `{∅, {0}, {0,1}}`: `1 + 2 + 4`. -/
example : cost 2 ({∅, {0}, univ} : Finset (Finset (Fin 2))) = 7 := by
  decide

/-- Blocks of the cycle lift wrap around: for `w = 2` (five positions), the block after pivot `3`
is `{4, 0}`, and the second copy for the pivot `3` is anchored at `3 + 2 = 0` and occupies
`{1, 2}`. -/
example : (blockMap 2 3 0, blockMap 2 3 1) = (4, 0) := by
  decide

example : (cycAdd (3 : CyclePos 2) 2, blockMap 2 (cycAdd 3 2) 0, blockMap 2 (cycAdd 3 2) 1) =
    (0, 1, 2) := by
  decide

/-- The cycle lift of `y_X` on one position, at a point: `F↑ = λ_0 y_1 y_2 + λ_1 y_2 y_0 + λ_2 y_0 y_1`
(positions `0, 1, 2`), which at `λ = (1, 1, 0)` and `y_u = 1` exactly for `u ∈ {{1}, {2}}` is
`1`. -/
example : lift (fun _ y => y univ : MLPoly (Fin 1)) ![1, 1, 0]
    (fun u => if u = {1} ∨ u = {2} then 1 else 0) = 1 := by
  decide

/-- The cycle lift of `y_X` on one position is a design on three positions
(`lem:cycle-lift`). -/
example : IsDesign (lift (fun _ y => y univ : MLPoly (Fin 1))) := by
  decide

/-- Renaming moves terms (`lem:diff-basic`(2)): the copy of `y_{0}` on the block of pivot `0` for
`w = 1` is the monomial `y_{1}`, as a function on all `2^3 · 2^8` points. (That the terms of a
monomial are read off as that monomial alone is checked on two positions at the top of this file;
computing the full term set here needs about 6 GB in the kernel.) -/
example : blockCopy (0 : CyclePos 1) (fun _ y => y univ : MLPoly (Fin 1)) = fun _ y => y {1} := by
  decide

/-- Entries `y_∅` merge in a product: the lift of `λ_0 y_∅` on one position is
`∑_p λ_p λ_{p+1} λ_{p+2} y_∅ y_∅ = λ^X y_∅` (three equal terms, `y_∅² = y_∅`), with one entry, not
two. This is why the entry count in `lem:cycle-lift` assumes `∅ ∉ 𝒰(F)`. -/
example : (lift (fun l y => l 0 * y ∅ : MLPoly (Fin 1))).coeff univ {∅} = 1 ∧
    (lift (fun l y => l 0 * y ∅ : MLPoly (Fin 1))).coeff univ ∅ = 0 := by
  decide

/-! ### Polynomials on the Boolean cube (`lem:boolean-cube`) -/

/-- `deg 0 = ⊥` (`-∞`). -/
example : cubeDeg (fun _ : Fin 2 → F2 => (0 : F2)) = ⊥ := by
  simp [cubeDeg, cubeCoeff]

/-- `x_0 x_1 + x_0` has coefficients `1` at `{0}` and `{0,1}` only, so degree `2`. -/
example : cubeCoeff (fun x : Fin 2 → F2 => x 0 * x 1 + x 0) {1} = 0 := by
  decide

example : cubeDeg (fun x : Fin 2 → F2 => x 0 * x 1 + x 0) = 2 := by
  have h : (univ.filter fun R : Finset (Fin 2) =>
      cubeCoeff (fun x : Fin 2 → F2 => x 0 * x 1 + x 0) R ≠ 0) = {{0}, univ} := by
    decide
  unfold cubeDeg
  convert congrArg (fun T : Finset (Finset (Fin 2)) => T.sup fun R => (R.card : WithBot ℕ)) h
  decide

/-- `∑_x x^S = 1` on two coordinates (`lem:boolean-cube`(1)). -/
example : ∑ x : Fin 2 → F2, cubeMono univ x = 1 := by
  decide

/-- Rotation classes on three positions: `{0}`, `{1}`, `{2}` form one class, and `{0,1}`,
`{1,2}`, `{2,0}` another. `rot` counts the classes met by the query sets; for the family
`{{0}, {1}, {0,1}}` that is `2`. -/
example : rotClass ({0} : Finset (Fin 3)) = {{0}, {1}, {2}} := by
  decide

example : rotClass ({0, 1} : Finset (Fin 3)) = {{0, 1}, {1, 2}, {2, 0}} := by
  decide

example : (({{0}, {1}, {0, 1}} : Finset (Finset (Fin 3))).image rotClass).card = 2 := by
  decide

/-- `rot` of `y_X` on two positions: one class. -/
example : rot (fun _ y => y univ : MLPoly (Fin 2)) = 1 := by
  decide

end DesignPIR.Sanity
