import DesignPIR.Defs.Schedule

/-!
# Sanity checks for row polynomials (`Defs/RowPoly.lean`) and the schedule (`Defs/Schedule.lean`)
-/

namespace DesignPIR.Sanity

open DesignPIR MvPolynomial

/-- Binary weight. -/
example : (wt 0, wt 1, wt 5, wt 8, wt 255) = (0, 1, 2, 1, 8) := by
  simp [wt]

/-- `Z` is a row polynomial of gap `1` in one variable: `(Z + b)` has constant term `b`, and gap
`1` forbids nothing. -/
theorem isRowPoly_X_one : IsRowPoly 1 (X 0 : MvPolynomial (Fin 1) F2) := by
  intro b
  refine ⟨?_, fun β _ h => by omega⟩
  simp [translate, coeff_X, coeff_C]

/-- `Z` is not a row polynomial of gap `2`: at `b = 0` it contains `Z^1`, and `wt(1) = 1`. -/
theorem not_isRowPoly_X_two : ¬ IsRowPoly 2 (X 0 : MvPolynomial (Fin 1) F2) := by
  intro h
  have h2 := (h 0).2 (Finsupp.single 0 1) (by simp [translate, support_X])
  simp [wt] at h2

/-- `Z_1 Z_2` is a row polynomial of gap `1` in two variables. -/
theorem isRowPoly_X0X1_one : IsRowPoly 1 (X 0 * X 1 : MvPolynomial (Fin 2) F2) := by
  intro b
  refine ⟨?_, fun β _ h => by omega⟩
  simp [translate, Fin.prod_univ_two, ← constantCoeff_eq, map_mul]

/-- `Z³ + Z⁵ + Z⁶` keeps its monomials under every shift: `(Z + c)³ + (Z + c)⁵ + (Z + c)⁶ =
Z³ + Z⁵ + Z⁶ + c` for `c ∈ F_2`. -/
theorem translate_gap_two (b : Fin 1 → F2) :
    translate (X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6 : MvPolynomial (Fin 1) F2) b =
      X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6 + C (b 0) := by
  simp only [translate, map_add, map_pow, aeval_X]
  rcases (show ∀ z : F2, z = 0 ∨ z = 1 by decide) (b 0) with h | h <;> rw [h]
  · simp
  · simp only [map_one]
    linear_combination (3 * X 0 ^ 5 + 10 * X 0 ^ 4 + 15 * X 0 ^ 3 + 14 * X 0 ^ 2 + 7 * X 0 + 1 :
      MvPolynomial (Fin 1) F2) * (CharTwo.two_eq_zero : (2 : MvPolynomial (Fin 1) F2) = 0)

/-- Every monomial of `Z³ + Z⁵ + Z⁶ + c` has exponent of binary weight `0` or `2`. -/
theorem wt_gap_two (c : F2) (β : Fin 1 →₀ ℕ)
    (hβ : β ∈ (X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6 + C c : MvPolynomial (Fin 1) F2).support) :
    wt (∑ i, β i) = 0 ∨ wt (∑ i, β i) = 2 := by
  obtain ⟨e, rfl⟩ : ∃ e, β = Finsupp.single 0 e := ⟨β 0, Finsupp.ext fun i => by fin_cases i; simp⟩
  rw [mem_support_iff] at hβ
  simp only [Fin.sum_univ_one, Finsupp.single_eq_same]
  by_cases h3 : e = 3
  · subst h3; right; simp [wt]
  by_cases h5 : e = 5
  · subst h5; right; simp [wt]
  by_cases h6 : e = 6
  · subst h6; right; simp [wt]
  by_cases h0 : e = 0
  · subst h0; left; simp [wt]
  exfalso
  apply hβ
  have h0' : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 e := by
    intro h
    have := congrArg (· 0) h
    simp at this
    omega
  simp [coeff_X_pow, coeff_C, Ne.symm h3, Ne.symm h5, Ne.symm h6, h0']

/-- A positive control for gap `2`: `Z³ + Z⁵ + Z⁶` is a row polynomial of gap `2` in one
variable (exponents `3, 5, 6` have weight `2`). -/
theorem isRowPoly_gap_two :
    IsRowPoly 2 (X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6 : MvPolynomial (Fin 1) F2) := by
  intro b
  rw [translate_gap_two]
  refine ⟨?_, fun β hβ h => ?_⟩
  · simp [coeff_X_pow, coeff_C]
  · rcases wt_gap_two _ β hβ with h' | h' <;> omega

/-- It is not a row polynomial of gap `3`: at `b = 0` it contains `Z³`, and `wt(3) = 2`. -/
theorem not_isRowPoly_gap_two_three :
    ¬ IsRowPoly 3 (X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6 : MvPolynomial (Fin 1) F2) := by
  intro h
  have h3 := (h 0).2 (Finsupp.single 0 3) (by
    rw [translate_gap_two]
    simp [mem_support_iff, coeff_X_pow])
  simp [wt] at h3

/-- A multivariate negative control for gap `2`: with `P₁(Z) = Z³ + Z⁵ + Z⁶`, the product
`P₁(Z₀) P₁(Z₁)` is not a row polynomial of gap `2`. Its monomials have exponents of binary weight
`2` in each variable, so it would pass a gap condition on the weights of the separate exponents;
but `Z₀³Z₁⁵` has total degree `8` and `wt(8) = 1`. The gap condition is on the total degree. -/
theorem not_isRowPoly_two_product : ¬ IsRowPoly 2
    ((X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6) * (X 1 ^ 3 + X 1 ^ 5 + X 1 ^ 6) : MvPolynomial (Fin 2) F2) := by
  intro h
  have h0 : translate ((X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6) * (X 1 ^ 3 + X 1 ^ 5 + X 1 ^ 6) :
      MvPolynomial (Fin 2) F2) 0 = (X 0 ^ 3 + X 0 ^ 5 + X 0 ^ 6) * (X 1 ^ 3 + X 1 ^ 5 + X 1 ^ 6) := by
    simp [translate]
  have h8 := (h 0).2 (Finsupp.single 0 3 + Finsupp.single 1 5) (by
    rw [h0, mem_support_iff]
    simp only [add_mul, mul_add, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    simp [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two])
  simp [wt] at h8

/-- Entry degree counts binary weights of the exponents: `Z^3` has entry degree `wt(3) = 2`,
while its degree is `3`. -/
example : entryDeg (X 0 ^ 3 : MvPolynomial (Fin 1) F2) = 2 := by
  simp [entryDeg, X_pow_eq_monomial, support_monomial, wt]

/-! ### The schedule -/

/-- The setup of “A schedule for any slope” is satisfiable: `A = 24`, `c₀ = 0`, `J = J₀ = 41`. -/
example : SchedSetup ⟨24, 0, 41⟩ := by
  refine ⟨by norm_num, le_refl _, ?_⟩
  simp only [schedJ₀]
  norm_num

/-- `passCount f S b` counts the passes of "while `b > S`, replace `b` by `f(b)`": from `10`,
stepping down by one, it takes `7` passes to reach `3`. -/
example : passCount (fun b => b - 1) 3 10 = 7 := by
  apply IsLeast.csInf_eq
  refine ⟨by decide, fun k hk => ?_⟩
  simp only [Set.mem_ofPred_eq] at hk
  by_contra h
  push Not at h
  interval_cases k <;> revert hk <;> decide

/-- `γ_A = 1/log₂(A/(A-1))`: `γ_2 = 1`. -/
example : gamma 2 = 1 := by
  norm_num [gamma]

/-! ### A proved trace of the schedule

At `A = 24`, `c₀ = 0`, `J = 41` (the setup above) the whole schedule is evaluated: the caps
`midCap j` and pass counts `ν j` of every stage, the `112` final passes, the boundary between
intermediate and final passes, and `d̄` through stage `11`. The values agree with two independent
simulations. -/

open Finset

/-- The least `k` with `f^[k](b) ≤ S`, from the witness and minimality. -/
theorem passCount_eq_of {f : ℕ → ℕ} {S b k : ℕ} (hk : f^[k] b ≤ S)
    (hlt : ∀ i < k, S < f^[i] b) : passCount f S b = k := by
  apply IsLeast.csInf_eq
  refine ⟨hk, fun i hi => ?_⟩
  by_contra h
  exact absurd hi (not_le.2 (hlt i (not_le.1 h)))

/-- The two descriptions of the cap in a stage agree at the boundary `k = ν j`: after the last
intermediate pass of stage `j ≥ 1` the cap is `midCap j`, which is where the final passes start. -/
theorem stageCap_nu (S : SchedParams) (j : ℕ) :
    S.stageCap (j + 1) (S.ν (j + 1)) = S.midCap (j + 1) ∧
      S.ψ^[S.ν (j + 1) - S.ν (j + 1)] (S.midCap (j + 1)) = S.midCap (j + 1) := by
  simp [SchedParams.stageCap, SchedParams.ν, SchedParams.liftCap, SchedParams.midCap]

/-- The first final pass of stage `j` goes from `midCap j` to `ψ(midCap j)`. -/
theorem stageCap_nu_succ (S : SchedParams) (j : ℕ) :
    S.stageCap j (S.ν j + 1) = S.ψ (S.midCap j) := by
  simp [SchedParams.stageCap]

/-- The parameters `A = 24`, `c₀ = 0`, `J = 41` (which satisfy `SchedSetup`): `B = 1681`,
`M = T = 163`. -/
noncomputable def S₀ : SchedParams := ⟨24, 0, 41⟩

theorem S₀_B : S₀.B = 1681 := rfl

theorem S₀_T : S₀.T = 163 := by
  norm_num [S₀, SchedParams.T, SchedParams.M]

/-- At these parameters `φ(b) = ⌊b - (b - 163)/24⌋ = ⌊(23b + 163)/24⌋`. -/
def φ₀ (b : ℕ) : ℕ := (23 * b + 163) / 24

/-- `ψ(b) = max{φ(b), 163}`. -/
def ψ₀ (b : ℕ) : ℕ := max (φ₀ b) 163

theorem S₀_φ : S₀.φ = φ₀ := by
  funext b
  have h : ((b : ℝ) - ((b : ℝ) - S₀.M) / S₀.A) = ((23 * b + 163 : ℕ) : ℝ) / (24 : ℕ) := by
    simp only [S₀, SchedParams.M]
    push_cast
    ring
  rw [SchedParams.φ, h, Nat.floor_div_eq_div]
  rfl

theorem S₀_ψ : S₀.ψ = ψ₀ := by
  funext b
  rw [SchedParams.ψ, S₀_φ, S₀_T]
  rfl

/-- The caps `midCap j`, `j = 0, …, 41`, and the pass counts `ν j` (index `0` unused). -/
def midL : List ℕ := [0, 1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 1619, 1648, 1678, 1640, 1669, 1634, 1663, 1629, 1660, 1625, 1656, 1620, 1649, 1680, 1642, 1671, 1635, 1664, 1629, 1660, 1625, 1656, 1620, 1649, 1680, 1642, 1671, 1635, 1664, 1629, 1660]
def nuL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 17, 17, 18, 17, 18, 17, 18, 17, 18, 17, 18, 17, 17, 18, 17, 18, 17, 18, 17, 18, 17, 18, 17, 17, 18, 17, 18, 17, 18, 17]

/-- Each stage of the trace, checked by evaluation: from `2 midCap(j) + 1`, `ν(j+1)` passes of
`φ` reach `midCap(j+1) ≤ B`, and no fewer do. -/
theorem trace_step : ∀ j < 41,
    φ₀^[nuL.getD (j + 1) 0] (2 * midL.getD j 0 + 1) = midL.getD (j + 1) 0 ∧
      midL.getD (j + 1) 0 ≤ 1681 ∧
      ∀ i < nuL.getD (j + 1) 0, 1681 < φ₀^[i] (2 * midL.getD j 0 + 1) := by
  decide +kernel

theorem midCap_trace : ∀ j, j ≤ 41 → S₀.midCap j = midL.getD j 0
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := midCap_trace j (by omega)
    obtain ⟨h1, h2, h3⟩ := trace_step j (by omega)
    have hp : passCount S₀.φ S₀.B (2 * S₀.midCap j + 1) = nuL.getD (j + 1) 0 := by
      rw [ih, S₀_φ, S₀_B]
      exact passCount_eq_of (h1 ▸ h2) h3
    simp only [SchedParams.midCap]
    rw [hp, ih, S₀_φ, h1]

theorem ν_trace (j : ℕ) (hj : j < 41) : S₀.ν (j + 1) = nuL.getD (j + 1) 0 := by
  obtain ⟨h1, h2, h3⟩ := trace_step j hj
  rw [SchedParams.ν, SchedParams.liftCap, Nat.add_sub_cancel, midCap_trace j (by omega), S₀_φ,
    S₀_B]
  exact passCount_eq_of (h1 ▸ h2) h3

/-- The first stage with passes: `ν 11 = 6`, `midCap 11 = 1619`; its first pass goes from
`2 · 1023 + 1 = 2047` to `1968`. -/
example : S₀.midCap 10 = 1023 ∧ S₀.ν 11 = 6 ∧ S₀.midCap 11 = 1619 ∧ S₀.stageCap 11 1 = 1968 := by
  have h10 : S₀.midCap 10 = 1023 := midCap_trace 10 (by norm_num)
  have h11 : S₀.ν 11 = 6 := ν_trace 10 (by norm_num)
  refine ⟨h10, h11, midCap_trace 11 (by norm_num), ?_⟩
  simp only [SchedParams.stageCap, h11, show (1 : ℕ) ≤ 6 by norm_num, ↓reduceIte,
    SchedParams.liftCap, show 11 - 1 = 10 from rfl, h10, S₀_φ]
  decide

/-- The top stage: `ν 41 = 17`, `midCap 41 = 1660`, then `ν_* = 112` final passes end at
`T = 163`, the first of them going to `ψ(1660) = 1597`. -/
example : S₀.ν 41 = 17 ∧ S₀.midCap 41 = 1660 ∧ S₀.νStar = 112 ∧ S₀.stageCap 41 18 = 1597 ∧
    S₀.capEnd 41 = 163 := by
  have hm : S₀.midCap 41 = 1660 := midCap_trace 41 le_rfl
  have hJ : S₀.J = 41 := rfl
  have hs : S₀.νStar = 112 := by
    rw [SchedParams.νStar, hJ, hm, S₀_ψ, S₀_T]
    exact passCount_eq_of (by decide +kernel) (by decide +kernel)
  have h41 : S₀.ν 41 = 17 := ν_trace 40 (by norm_num)
  refine ⟨h41, hm, hs, ?_, ?_⟩
  · have := stageCap_nu_succ S₀ 41
    rw [h41] at this
    rw [this, hm, S₀_ψ]
    decide
  · simp only [SchedParams.capEnd, hJ, ↓reduceIte, hs, hm, S₀_ψ]
    decide +kernel

/-- Degree tracking (\`lem:sched-degree\`): \`d̄\` doubles at each of the ten lifts without passes, then
stage \`11\` adds \`8(2047 - 1619)\` over its six passes. -/
example : S₀.dbarEnd 10 = 2 ^ 10 ∧ S₀.dbarEnd 11 = 2 * 2 ^ 10 + 8 * (2047 - 1619) := by
  have hJ : S₀.J = 41 := rfl
  have hz : ∀ j < 10, nuL.getD (j + 1) 0 = 0 := by decide
  have hd : ∀ j, j ≤ 10 → S₀.dbarEnd j = 2 ^ j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hp : S₀.stagePasses (j + 1) = 0 := by
        simp only [SchedParams.stagePasses, ν_trace j (by omega), hz j (by omega), hJ,
          show j + 1 ≠ 41 by omega, ↓reduceIte]
      rw [SchedParams.dbarEnd, hp, ih (by omega)]
      simp [pow_succ, mul_comm]
  refine ⟨hd 10 le_rfl, ?_⟩
  have h11 : S₀.ν 11 = 6 := ν_trace 10 (by norm_num)
  have hp : S₀.stagePasses 11 = 6 := by
    simp only [SchedParams.stagePasses, h11, hJ, show (11 : ℕ) ≠ 41 by norm_num, ↓reduceIte]
  have hc : ∀ i ≤ 6, S₀.stageCap 11 i = φ₀^[i] 2047 := by
    intro i hi
    simp only [SchedParams.stageCap, h11, hi, ↓reduceIte, SchedParams.liftCap,
      show 11 - 1 = 10 from rfl, midCap_trace 10 (by norm_num), S₀_φ]
    rfl
  have hs : ∑ i ∈ range 6, 8 * (S₀.stageCap 11 i - S₀.stageCap 11 (i + 1)) =
      ∑ i ∈ range 6, 8 * (φ₀^[i] 2047 - φ₀^[i + 1] 2047) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      rw [hc i (by omega), hc (i + 1) (by omega)]
  have e : S₀.dbarEnd 11 = 2 * S₀.dbarEnd 10 +
      ∑ i ∈ range (S₀.stagePasses 11), 8 * (S₀.stageCap 11 i - S₀.stageCap 11 (i + 1)) := rfl
  rw [e, hd 10 le_rfl, hp, hs]
  decide +kernel

end DesignPIR.Sanity
