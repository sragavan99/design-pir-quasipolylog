import DesignPIR.Defs.Schemes

/-!
# Row polynomials (`def:row-poly`, `def:slope`) and the constants of “Two-server PIR”

Row polynomials are polynomials in the ordinary sense: exponents are not reduced (`Z^2 ≠ Z`),
so they are `MvPolynomial (Fin D) F2`, not functions on the cube.
-/

namespace DesignPIR

open MvPolynomial

/-- The binary weight `wt(e)`: the number of ones in the binary expansion of `e`. -/
def wt (e : ℕ) : ℕ :=
  (Nat.digits 2 e).sum

/-- The translate `P(Z + b) = P(Z_1 + b_1, …, Z_D + b_D)`. -/
noncomputable def translate {D : ℕ} (P : MvPolynomial (Fin D) F2) (b : Fin D → F2) :
    MvPolynomial (Fin D) F2 :=
  aeval (fun i => X i + C (b i)) P

/-- `def:row-poly`: `P` is a row polynomial of gap `h` if for every `b ∈ {0,1}^D` the translate
`P(Z + b)` has constant term `b_1 ⋯ b_D` and contains no monomial `Z^β` with
`0 < wt(|β|) < h`, where `|β| = β_1 + ⋯ + β_D` is the total degree of the monomial. -/
def IsRowPoly {D : ℕ} (h : ℕ) (P : MvPolynomial (Fin D) F2) : Prop :=
  ∀ b : Fin D → F2,
    (translate P b).coeff 0 = ∏ i, b i ∧
    ∀ β ∈ (translate P b).support, ¬ (0 < wt (∑ i, β i) ∧ wt (∑ i, β i) < h)

/-- `def:row-poly`: the entry degree of `P`, the largest value of `wt(β_1) + ⋯ + wt(β_D)` over the
monomials `Z^β` of `P` (`0` for `P = 0`). -/
noncomputable def entryDeg {D : ℕ} (P : MvPolynomial (Fin D) F2) : ℕ :=
  P.support.sup fun β => ∑ i, wt (β i)

/-- `def:slope`: row polynomials of slope `A` with constant `c₀` exist if for all integers
`h, D ≥ 1` there is a row polynomial `P` of gap `h` in `D` variables with
`log deg P ≤ A h + 3 log D + c₀` and entry degree at most `D + 8h`. Here `deg` is the total
degree and `log` is `log₂`. -/
def RowPolySlope (A c₀ : ℝ) : Prop :=
  ∀ h D : ℕ, 1 ≤ h → 1 ≤ D → ∃ P : MvPolynomial (Fin D) F2,
    IsRowPoly h P ∧
    Real.logb 2 P.totalDegree ≤ A * h + 3 * Real.logb 2 D + c₀ ∧
    entryDeg P ≤ D + 8 * h

/-- `log log n`, logarithms to base `2`. -/
noncomputable def loglog (n : ℕ) : ℝ :=
  Real.logb 2 (Real.logb 2 n)

/-- `γ_A = 1 / log(A / (A - 1))`, logarithm to base `2` (defined at the start of “Two-server PIR”; `ρ^γ = 1/2` for `ρ = 1 - 1/A`). -/
noncomputable def gamma (A : ℝ) : ℝ :=
  1 / Real.logb 2 (A / (A - 1))

end DesignPIR
