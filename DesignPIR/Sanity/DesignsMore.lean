import DesignPIR.Defs.DesignsMore

/-! # Examples for the further definitions of designs, lifting and lowering -/

namespace DesignPIR.Sanity

open Finset

/-- The answer and query sets cover both positions exactly when their union does. -/
example : IsCovering ({0} : Finset (Fin 2)) {{1}} ∧
    ¬ IsCovering ({0} : Finset (Fin 2)) {{0}} := by
  unfold IsCovering
  decide

/-- Filtering by the presence of an entry keeps `y_{0}`. The filter that keeps
entry-free terms instead gives zero. -/
example :
    let F : MLPoly (Fin 1) := monomial ∅ {{0}}
    F.sumTerms (fun m => m.2.Nonempty) 0 1 = 1 ∧
      F.sumTerms (fun m => m.2 = ∅) 0 1 = 0 := by
  dsimp only
  have h : (monomial (∅ : Finset (Fin 1)) {{0}}).terms = {(∅, {{0}})} := by decide
  simp [MLPoly.sumTerms, h, monomial, Finset.filter_singleton]

/-- For `λ_0 y_{0}`, only the answer set `{0}` has a nonzero coefficient at `y = 1`. -/
example :
    let F : MLPoly (Fin 1) := monomial {0} {{0}}
    F.answerCoefficient {0} 1 = 1 ∧ F.answerCoefficient ∅ 1 = 0 := by
  decide

/-- `F = y_{0} + λ_0 y_∅ + λ_0 y_{0}` on one position is a design (`ΔF = λ_0 + λ_0 + λ_0^2`).
Its coefficients are `f_∅(y) = y_{0}` and `f_{0}(y) = y_∅ + y_{0}`, so at the all-ones table
they are `1` and `0`, while `F(1_{0}, y) = 1` there. It fails if `answerCoefficient` evaluated
`F` at the indicator of the answer set instead of extracting the coefficient (that gives `1`
at `{0}`). The other coefficient examples here use `λ_0 y_{0}` or `y_{0}`, where the two agree. -/
example :
    let F : MLPoly (Fin 1) := monomial ∅ {{0}} + monomial {0} {∅} + monomial {0} {{0}}
    IsDesign F ∧ F.answerCoefficient ∅ 1 = 1 ∧ F.answerCoefficient {0} 1 = 0 ∧
      F (ind {0}) 1 = 1 := by
  dsimp only
  unfold IsDesign
  decide

/-- A record reads its own letter in the table and reads zero outside the dictionary. -/
example :
    let Y := selectorVector (S := {(univ : Finset (Fin 1))})
      (fun _ (γ : Bool) => if γ then 1 else 0)
    tableRead Y (fun _ => true) univ = 1 ∧
      tableRead Y (fun _ => false) univ = 0 ∧ tableRead Y (fun _ => true) ∅ = 0 := by
  decide

/-- The answer coordinate for the word `true` receives the nonzero record;
the coordinate for the word `false` is zero. -/
example :
    let F : MLPoly (Fin 1) := monomial univ {univ}
    let ξ : (Fin 1 → Bool) → F2 := fun z => if z 0 then 1 else 0
    let U : Finset (Finset (Fin 1)) := {univ}
    let Y : TableCoordinate Bool U → F2 := 1
    designAnswer (A := U) F ξ Y ⟨⟨univ, by simp [U]⟩, fun _ => true⟩ = 1 ∧
      designAnswer (A := U) F ξ Y ⟨⟨univ, by simp [U]⟩, fun _ => false⟩ = 0 := by
  decide

/-- The point-selector case of the shift identity on one position and two records. -/
example :
    let F : MLPoly (Fin 1) := fun _ y => y univ
    let ξ : (Fin 1 → Bool) → F2 := fun z => if z 0 then 1 else 0
    let U : Finset (Finset (Fin 1)) := {univ}
    let A : Finset (Finset (Fin 1)) := {∅}
    let τ := pointSelectors (fun _ : Fin 1 => true)
    dotProduct (designAnswer (A := A) F ξ (selectorVector (S := U) τ) +
      designAnswer (A := A) F ξ (U := U) 0) (selectorVector (S := A) τ) = 1 := by
  decide

/-- With zero lifts the seed reads the table entry indexed by all its positions: it gives `1`
at the indicator table of the full set and `0` at the indicator table of `∅`. It fails if the
zero-fold renaming sent the full set elsewhere (e.g. to `∅`) or the lift returned a constant. -/
example :
    let G : MLPoly (Fin 1) := iteratedLift (fun _ y => y (univ : Finset (Fin 1))) 0
    G 0 (fun v => if v = univ then 1 else 0) = 1 ∧ G 0 (fun v => if v = ∅ then 1 else 0) = 0 := by
  decide

/-- For one lift of the one-position seed, a surviving summand needs both entries
from its two disjoint blocks. -/
example :
    let G : MLPoly (Fin 3) := iteratedLift (fun _ y => y (univ : Finset (Fin 1))) 1
    G ![1, 1, 0] (fun v => if v = {1} ∨ v = {2} then 1 else 0) = 1 ∧
      G ![1, 1, 0] (fun v => if v = {1} then 1 else 0) = 0 := by
  decide

/-- A row with `g = 1` may add one answer position, but cannot add a position outside
the answer set. -/
example : {0, 1} ∈ loweringRow ({0} : Finset (Fin 3)) {1} 1 ∧
    {0, 2} ∉ loweringRow ({0} : Finset (Fin 3)) {1} 1 := by
  decide

/-- The first stages satisfy the recurrence and the stated degree bound. -/
example : stageTableDegree 0 = 1 ∧ stageTableDegree 1 = 514 ∧
    stageTableDegree 2 = 2052 ∧ stageTableDegree 2 < 2 ^ (2 + 11) := by
  decide

end DesignPIR.Sanity
