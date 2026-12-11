import DesignPIR.Defs.Finer

/-!
# Sanity checks for the finer row polynomials
-/

namespace DesignPIR

open Finset

/-- The natural logarithm of the ratio in `eq:finer-c`. -/
private noncomputable def lambdaLog (x : ℝ) : ℝ :=
  (x - 1) * Real.log (2 * (x - 1)) - x * Real.log x

private theorem hasDerivAt_lambdaLog (x : ℝ) (hx : 2 < x) :
    HasDerivAt lambdaLog (Real.log (2 * (x - 1) / x)) x := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  have hx₂ : 0 < 2 * (x - 1) := by positivity
  have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hdouble : HasDerivAt (fun t : ℝ => 2 * (t - 1)) (2 * 1) x := hsub.const_mul 2
  have hlog := ((hsub.mul (hdouble.log hx₂.ne')).sub
    ((hasDerivAt_id x).mul ((hasDerivAt_id x).log hx₀.ne')))
  convert hlog using 1
  · rfl
  · rw [Real.log_div hx₂.ne' hx₀.ne']
    dsimp
    field_simp [hx₀.ne', hx₁.ne']
    ring

private theorem lambdaLog_strictMono : StrictMonoOn lambdaLog (Set.Ioi 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact (hasDerivAt_lambdaLog x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    change 2 < x at hx
    rw [(hasDerivAt_lambdaLog x hx).deriv]
    apply Real.log_pos
    rw [lt_div_iff₀ (show 0 < x by linarith)]
    linarith

private theorem lambda_equation_iff (x : ℝ) (hx : 2 < x) :
    ((2 : ℝ) ^ (x - 1) * (x - 1) ^ (x - 1) = x ^ x) ↔ lambdaLog x = 0 := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  have hleft := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (x - 1))
    (Real.rpow_pos_of_pos hx₁ (x - 1))
  have hright := Real.rpow_pos_of_pos hx₀ x
  have hlog : Real.log ((2 : ℝ) ^ (x - 1) * (x - 1) ^ (x - 1)) - Real.log (x ^ x) =
      lambdaLog x := by
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hx₁ _).ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow hx₁, Real.log_rpow hx₀, lambdaLog, Real.log_mul two_ne_zero hx₁.ne']
    ring
  rw [← hlog, sub_eq_zero]
  exact (Real.log_injOn_pos.eq_iff hleft hright).symm

private theorem lambdaLog_eq {x : ℝ} (hx : 2 < x) :
    lambdaLog x = (x - 1) * Real.log (2 * (x - 1) / x) -
      (2 * Real.log 2 + Real.log (x / 4)) := by
  have hx₀ : x ≠ 0 := by linarith
  have hx₁ : 2 * (x - 1) ≠ 0 := by linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
    ring
  rw [lambdaLog, Real.log_div hx₁ hx₀, Real.log_div hx₀ (by norm_num), hlog4]
  ring

private theorem rational_log_bounds {q z lower upper : ℝ} (n : ℕ)
    (hz₀ : 0 ≤ z) (hz₁ : z < 1) (hq : (1 + z) / (1 - z) = q)
    (hlower : lower ≤ 2 * ∑ i ∈ range n, z ^ (2 * i + 1) / (2 * i + 1))
    (hupper : 2 * ((∑ i ∈ range n, z ^ (2 * i + 1) / (2 * i + 1)) +
      z ^ (2 * n + 1) / (1 - z ^ 2)) ≤ upper) :
    lower ≤ Real.log q ∧ Real.log q ≤ upper := by
  have hlo := Real.sum_range_le_log_div hz₀ hz₁ n
  have hhi := Real.log_div_le_sum_range_add hz₀ hz₁ n
  rw [hq] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private theorem lambdaLog_lower_endpoint : lambdaLog 4.403497 < 0 := by
  rw [lambdaLog_eq (by norm_num)]
  have hr : (0.4355516150 : ℝ) ≤ Real.log (2 * (4.403497 - 1) / 4.403497) ∧
      Real.log (2 * (4.403497 - 1) / 4.403497) ≤ 0.4355516153 :=
    rational_log_bounds 7 (z := 2403497 / 11210491) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hs : (0.0961046368 : ℝ) ≤ Real.log (4.403497 / 4) ∧
      Real.log (4.403497 / 4) ≤ 0.0961046370 :=
    rational_log_bounds 4 (z := 403497 / 8403497) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  linarith only [hr.2, hs.1, Real.log_two_gt_d9]

private theorem lambdaLog_upper_endpoint : 0 < lambdaLog 4.403498 := by
  rw [lambdaLog_eq (by norm_num)]
  have hr : (0.4355516817 : ℝ) ≤ Real.log (2 * (4.403498 - 1) / 4.403498) ∧
      Real.log (2 * (4.403498 - 1) / 4.403498) ≤ 0.4355516820 :=
    rational_log_bounds 7 (z := 1201749 / 5605247) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hs : (0.0961048639 : ℝ) ≤ Real.log (4.403498 / 4) ∧
      Real.log (4.403498 / 4) ≤ 0.0961048641 :=
    rational_log_bounds 4 (z := 201749 / 4201749) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  linarith only [hr.1, hs.2, Real.log_two_lt_d9]

private theorem finerLambda_root_and_bounds :
    4.403497 < finerLambda ∧ finerLambda < 4.403498 ∧ lambdaLog finerLambda = 0 := by
  have hcontinuous : ContinuousOn lambdaLog (Set.Icc 4.403497 4.403498) := by
    intro x hx
    have hx₀ : 2 < x := lt_of_lt_of_le (by norm_num) hx.1
    exact (hasDerivAt_lambdaLog x hx₀).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc
    (by norm_num : (4.403497 : ℝ) ≤ 4.403498) hcontinuous
    (show (0 : ℝ) ∈ Set.Icc (lambdaLog 4.403497) (lambdaLog 4.403498) from
      ⟨lambdaLog_lower_endpoint.le, lambdaLog_upper_endpoint.le⟩)
  have hx₀ : 2 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hset : {y : ℝ | 2 < y ∧ (2 : ℝ) ^ (y - 1) * (y - 1) ^ (y - 1) = y ^ y} = {x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, heq⟩
      exact lambdaLog_strictMono.injOn hy hx₀ (((lambda_equation_iff y hy).mp heq).trans hroot.symm)
    · rintro rfl
      exact ⟨hx₀, (lambda_equation_iff y hx₀).mpr hroot⟩
  rw [finerLambda, hset, csInf_singleton]
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hroot⟩
  · rintro rfl
    exact lambdaLog_lower_endpoint.ne hroot
  · rintro rfl
    exact (ne_of_gt lambdaLog_upper_endpoint) hroot

/-- The interval for the root `Λ` in the proof of `thm:main-sharp`. -/
theorem finerLambda_bounds : 4.403497 < finerLambda ∧ finerLambda < 4.403498 :=
  ⟨finerLambda_root_and_bounds.1, finerLambda_root_and_bounds.2.1⟩

/-- The constant `Λ` from `eq:finer-c` satisfies its equation and is the unique root above `2`. -/
theorem finerLambda_spec :
    (2 < finerLambda ∧ (2 : ℝ) ^ (finerLambda - 1) * (finerLambda - 1) ^ (finerLambda - 1) =
      finerLambda ^ finerLambda) ∧
    ∀ x : ℝ, 2 < x → (2 : ℝ) ^ (x - 1) * (x - 1) ^ (x - 1) = x ^ x → x = finerLambda := by
  have hΛ : 2 < finerLambda := lt_trans (by norm_num) finerLambda_bounds.1
  have hroot := finerLambda_root_and_bounds.2.2
  refine ⟨⟨hΛ, (lambda_equation_iff finerLambda hΛ).mpr hroot⟩, ?_⟩
  intro x hx hpow
  exact lambdaLog_strictMono.injOn hx hΛ (((lambda_equation_iff x hx).mp hpow).trans hroot.symm)

/-- The bounds on the communication coefficient `c*` from the proof of `thm:main-sharp`. -/
theorem cStar_bounds : 3.776213 < cStar ∧ cStar < 3.776215 := by
  have hlo : (0.0917780546 : ℝ) ≤ Real.log (11.403498 / 10.403498) ∧
      Real.log (11.403498 / 10.403498) ≤ 0.0917780548 :=
    rational_log_bounds 4 (z := 250000 / 5451749) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hhi : (0.0917780630 : ℝ) ≤ Real.log (11.403497 / 10.403497) ∧
      Real.log (11.403497 / 10.403497) ≤ 0.0917780633 :=
    rational_log_bounds 4 (z := 500000 / 10903497) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  have hpos : 0 < 6 + finerLambda := by linarith [finerLambda_bounds.1]
  have hqlo : (11.403498 : ℝ) / 10.403498 ≤ (7 + finerLambda) / (6 + finerLambda) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    linarith [finerLambda_bounds.2]
  have hqhi : (7 + finerLambda) / (6 + finerLambda) ≤ (11.403497 : ℝ) / 10.403497 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith [finerLambda_bounds.1]
  have hloglo := hlo.1.trans (Real.log_le_log (by norm_num) hqlo)
  have hloghi := (Real.log_le_log (lt_of_lt_of_le (by norm_num) hqlo) hqhi).trans hhi.2
  have hlogpos : 0 < Real.log ((7 + finerLambda) / (6 + finerLambda)) := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : cStar = Real.log 2 / (2 * Real.log ((7 + finerLambda) / (6 + finerLambda))) := by
    unfold cStar gamma Real.logb
    rw [show 7 + finerLambda - 1 = 6 + finerLambda by ring]
    field_simp
  rw [hc]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [hloghi, Real.log_two_gt_d9]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [hloglo, Real.log_two_lt_d9]

/-- The advertised upper bound from `thm:main-sharp`. -/
theorem cStar_lt : cStar < 3.777 := lt_trans cStar_bounds.2 (by norm_num)

example : admissibleBound 0 = 5 / 36 := by
  norm_num [admissibleBound, Int.even_iff]

example : admissibleBound (-1) = 1 / 9 := by
  norm_num [admissibleBound, Int.even_iff]

/-- `Ξ(i + 2) = 2 Ξ(i)` for every integer `i`, as `lem:finer-quotient` and `lem:finer-tree` use.
Catches an exponent `i` or `i - 1` in place of `i/2` or `(i - 1)/2`. -/
example (i : ℤ) : admissibleBound (i + 2) = 2 * admissibleBound i := by
  unfold admissibleBound
  by_cases hi : Even i
  · have hi2 : Even (i + 2) := hi.add even_two
    rw [ite_eq_left hi2, ite_eq_left hi, show (i + 2) / 2 = i / 2 + 1 by omega,
      zpow_add_one₀ two_ne_zero]
    ring
  · have hi2 : ¬ Even (i + 2) := fun h => hi (by simpa using h.sub even_two)
    rw [ite_eq_right hi2, ite_eq_right hi, show (i + 2 - 1) / 2 = (i - 1) / 2 + 1 by omega,
      zpow_add_one₀ two_ne_zero]
    ring

/-- `Ξ` is strictly increasing: `(5/36) 2^k < (2/9) 2^k < (5/36) 2^(k+1)`. Catches swapped
coefficients for even and odd arguments, or an odd exponent `(i + 1)/2`. -/
example : StrictMono admissibleBound := by
  apply strictMono_int_of_lt_succ
  intro i
  unfold admissibleBound
  by_cases hi : Even i
  · have hi1 : ¬ Even (i + 1) := Int.not_even_iff_odd.mpr hi.add_one
    rw [ite_eq_left hi, ite_eq_right hi1, show i + 1 - 1 = i by ring]
    have hpos : (0 : ℝ) < 2 ^ (i / 2) := zpow_pos two_pos _
    linarith
  · have hi1 : Even (i + 1) := (Int.not_even_iff_odd.mp hi).add_one
    rw [ite_eq_right hi, ite_eq_left hi1, show (i + 1) / 2 = (i - 1) / 2 + 1 by
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hi
      omega, zpow_add_one₀ two_ne_zero]
    have hpos : (0 : ℝ) < 2 ^ ((i - 1) / 2) := zpow_pos two_pos _
    linarith

private theorem admissibleBound_pos (i : ℤ) : 0 < admissibleBound i := by
  unfold admissibleBound
  split_ifs <;> positivity

example : one_variable_per_block (MvPolynomial.X (0, 0) :
    MvPolynomial (Fin 1 × Fin 1) F2) := by
  intro β hβ j
  simp only [MvPolynomial.support_X, Finset.mem_singleton] at hβ
  subst β
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp

example : ¬ one_variable_per_block
    (MvPolynomial.monomial (Finsupp.single ((0, 0) : Fin 1 × Fin 1) 2) (1 : F2)) := by
  intro h
  have hβ : Finsupp.single ((0, 0) : Fin 1 × Fin 1) 2 ∈
      (MvPolynomial.monomial (Finsupp.single ((0, 0) : Fin 1 × Fin 1) 2) (1 : F2)).support := by
    simp [MvPolynomial.mem_support_iff]
  have hbound := h _ hβ 0
  norm_num at hbound

example : copies_compute_product 1 (MvPolynomial.X (0, 0) :
    MvPolynomial (Fin 1 × Fin 1) F2) := by
  intro b v hv
  have heq : v = fun _ => b := hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hv)
  subst v
  simp

example : ¬ copies_compute_product 1 (0 : MvPolynomial (Fin 1 × Fin 1) F2) := by
  intro h
  have heq := h (fun _ => 1) (fun _ _ => 1) (by simp)
  simp at heq

/-- One variable in each of two blocks: `X(0,0) X(1,0)` is accepted. Catches a bound of one on the
total degree in place of the degree in each block. -/
example : one_variable_per_block (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) :
    MvPolynomial (Fin 2 × Fin 1) F2) := by
  intro β hβ j
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial] at hβ
  simp only [MvPolynomial.support_monomial, mul_one, one_ne_zero, ite_false,
    Finset.mem_singleton] at hβ
  subst hβ
  fin_cases j <;> simp [Finsupp.single_apply]

/-- Two variables of one block: `X(0,0) X(0,1)` is rejected. Catches a bound of one on each
exponent in place of the degree in each block. -/
example : ¬ one_variable_per_block (MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1) :
    MvPolynomial (Fin 1 × Fin 2) F2) := by
  intro h
  have hβ : Finsupp.single ((0, 0) : Fin 1 × Fin 2) 1 + Finsupp.single (0, 1) 1 ∈
      (MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1) :
        MvPolynomial (Fin 1 × Fin 2) F2).support := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    simp [MvPolynomial.support_monomial]
  have hbound := h _ hβ 0
  simp [Fin.sum_univ_two] at hbound

/-- The majority `X₀X₁ + X₀X₂ + X₁X₂` of three one-bit copies. -/
private noncomputable def majority : MvPolynomial (Fin 3 × Fin 1) F2 :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) + MvPolynomial.X (0, 0) * MvPolynomial.X (2, 0) +
    MvPolynomial.X (1, 0) * MvPolynomial.X (2, 0)

/-- With gap two, one of three copies may differ from `b`, and the majority still returns `b`.
Catches a distance that counts differing coordinate columns of the transposed array, that is the
`i : Fin D` at which the column `j ↦ v j i` differs from the constant column `j ↦ b i`, instead
of differing copies: with `D = 1` there is one column, so it would let two copies differ. Also
catches a bound `h` in place of `h - 1`. Each copy is one bit here, so this does not separate
whole-copy distance from flattened bit distance; the `D = 2` control `e₅ + e₆` below does. -/
example : copies_compute_product 2 majority := by
  intro b v hv
  simp only [majority, map_add, map_mul, MvPolynomial.eval_X, Fin.prod_univ_one]
  revert b v
  decide

/-- Control: with gap three, two of three copies may differ, and they outvote `b`. Catches a
bound `h - 2` in place of `h - 1`. -/
example : ¬ copies_compute_product 3 majority := by
  intro h
  have := h (fun _ => 1) ![fun _ => 0, fun _ => 0, fun _ => 1] (by decide)
  simp [majority] at this

/-- Control: one copy cannot survive one differing copy, so `X(0,0)` fails at gap two among three
copies. Catches a bound `h - 2` in place of `h - 1`, under which no copy may differ. -/
example : ¬ copies_compute_product 2 (MvPolynomial.X (0, 0) : MvPolynomial (Fin 3 × Fin 1) F2) := by
  intro h
  have := h (fun _ => 1) ![fun _ => 0, fun _ => 1, fun _ => 1] (by decide)
  simp at this

/-- `e₅ + e₆` on three two-bit copies: the sum of all squarefree monomials of degree five or six
in the six bit variables. On an array of total weight `t` it is `C(t, 5) + C(t, 6) mod 2`, which
is `0` for `t ≤ 4` and `1` for `t = 5, 6`. -/
private noncomputable def topSymmetric : MvPolynomial (Fin 3 × Fin 2) F2 :=
  MvPolynomial.esymm (Fin 3 × Fin 2) F2 5 + MvPolynomial.esymm (Fin 3 × Fin 2) F2 6

/-- Control with `D = 2`: at gap two, `e₅ + e₆` is rejected. With `b = (1, 1)` and copies
`(0, 0), (1, 1), (1, 1)` one copy differs, but the total weight is four, so `F = 0 ≠ 1 = b₀b₁`.
Catches a distance that counts differing bits of the flattened array instead of differing copies:
that mutation accepts `e₅ + e₆` (next check), since here two bits differ. -/
example : ¬ copies_compute_product 2 topSymmetric := by
  intro h
  have := h ![1, 1] ![![0, 0], ![1, 1], ![1, 1]] (by decide)
  simp only [topSymmetric, MvPolynomial.esymm, map_add, map_sum, map_prod,
    MvPolynomial.eval_X] at this
  revert this
  decide

/-- The flattened-distance mutation of `copies_compute_product`: at most `h - 1` of the `ℓ D`
individual bits differ from those of the repeated `b`. -/
private def flat_copies_compute_product {ℓ D : ℕ} (h : ℕ)
    (F : MvPolynomial (Fin ℓ × Fin D) F2) : Prop :=
  ∀ (b : Bits D) (v : Fin ℓ → Bits D),
    hammingDist (fun ji : Fin ℓ × Fin D => v ji.1 ji.2) (fun ji => b ji.2) ≤ h - 1 →
      MvPolynomial.eval (fun ji => v ji.1 ji.2) F = ∏ i, b i

/-- The flattened-distance mutation accepts `e₅ + e₆` at gap two: one changed bit leaves the
weights `0, 3, 3` of the repeated bases `00, 01, 10` at most four and the weight `6` of `11` at
least five. Together with the previous control, this shows that a `copies_compute_product`
defined with flattened bit distance would be caught. Checked on all 256 pairs `(b, v)`. -/
example : flat_copies_compute_product 2 topSymmetric := by
  intro b v _
  simp only [topSymmetric, MvPolynomial.esymm, map_add, map_sum, map_prod, MvPolynomial.eval_X]
  revert b v
  decide

/-- The first coordinate is the nonzero form of level `1` in the flag checks. -/
private def firstCoordinate : Dual (Bits 2) := LinearMap.proj 0

private theorem firstCoordinate_ne_zero : firstCoordinate ≠ 0 := by
  intro h
  have heq := congrArg (fun f : Dual (Bits 2) => f 1) h
  exact one_ne_zero (show (1 : F2) = 0 from heq)

private theorem finrank_bits_two : Module.finrank F2 (Bits 2) = 2 := by
  simp [Bits]

/-- A flag in dimension two with first coordinate span at level `1`. -/
private def planeFlag : DualFlag (Bits 2) where
  subspace j := if j = 0 then ⊥ else if j = 1 then F2 ∙ firstCoordinate else ⊤
  monotone_subspace := by
    intro j k hjk
    by_cases h₀ : j = 0
    · simp [h₀]
    by_cases hk₀ : k = 0
    · omega
    by_cases hk₁ : k = 1
    · have hj₁ : j = 1 := by omega
      simp [hj₁, hk₁]
    · simp [hk₀, hk₁]
  finrank_subspace := by
    intro j
    let S : Submodule F2 (Dual (Bits 2)) :=
      if j = 0 then ⊥ else if j = 1 then F2 ∙ firstCoordinate else ⊤
    change Module.finrank F2 S = min j (Module.finrank F2 (Bits 2))
    have congrRank (W : Submodule F2 (Dual (Bits 2))) (h : S = W) :
        Module.finrank F2 S = Module.finrank F2 W :=
      congrArg (fun U : Submodule F2 (Dual (Bits 2)) => Module.finrank F2 U) h
    rw [finrank_bits_two]
    by_cases h₀ : j = 0
    · rw [congrRank ⊥ (by simp [S, h₀])]
      simp [h₀]
    by_cases h₁ : j = 1
    · rw [congrRank (F2 ∙ firstCoordinate) (by simp [S, h₁])]
      simpa [h₁] using finrank_span_singleton firstCoordinate_ne_zero
    · rw [congrRank ⊤ (by simp [S, h₀, h₁]), finrank_top, Subspace.dual_finrank_eq,
        finrank_bits_two, min_eq_right (show 2 ≤ j by omega)]

private theorem weightedCount_planeFlag_zero :
    weightedCount planeFlag 0 (fun _ : Fin 1 => firstCoordinate) = 1 := by
  classical
  simp [weightedCount, outsideCount, planeFlag, firstCoordinate_ne_zero,
    Submodule.mem_span_singleton_self]

private theorem weightedCount_planeFlag_one :
    weightedCount planeFlag 1 (fun _ : Fin 1 => firstCoordinate) = 0 := by
  classical
  simp [weightedCount, outsideCount, planeFlag, Submodule.mem_span_singleton_self]

example : weightedCount planeFlag 0 (fun _ : Fin 1 => (0 : Dual (Bits 2))) = 0 := by
  simp [weightedCount, outsideCount]

example : weightedCount planeFlag 0 (fun _ : Fin 1 => LinearMap.proj (1 : Fin 2)) = 1 / 2 := by
  classical
  have hout : LinearMap.proj (1 : Fin 2) ∉ F2 ∙ firstCoordinate := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    have heq := DFunLike.congr_fun ha (fun i : Fin 2 => if i = 1 then 1 else 0)
    simp [firstCoordinate] at heq
  have hne : (LinearMap.proj (1 : Fin 2) : Dual (Bits 2)) ≠ 0 := by
    intro h
    exact hout (h ▸ Submodule.zero_mem _)
  simp [weightedCount, outsideCount, planeFlag, hout, hne]
  norm_num

example : is_finer_admissible planeFlag 6 (fun _ : Fin 1 => firstCoordinate) := by
  intro j hj
  rw [finrank_bits_two] at hj
  interval_cases j
  · rw [weightedCount_planeFlag_zero]
    norm_num [admissibleBound, Int.even_iff]
  · rw [weightedCount_planeFlag_one]
    norm_num [admissibleBound, Int.even_iff]
  · simp [weightedCount, outsideCount, planeFlag, admissibleBound, Int.even_iff]

example : ¬ is_finer_admissible planeFlag 0 (fun _ : Fin 1 => firstCoordinate) := by
  intro h
  have hzero := h 0 (Nat.zero_le _)
  rw [weightedCount_planeFlag_zero] at hzero
  norm_num [admissibleBound, Int.even_iff] at hzero

/-- The starting level of `cor:finer-identity` for `D = 2`: `ν₀ = 2⌈log₂(36 · 2/5)⌉ = 8`, since
`8 < 14.4 ≤ 16`. -/
private theorem start_level_two : 2 * ⌈Real.logb 2 (36 * ((2 : ℕ) : ℝ) / 5)⌉ = 8 := by
  have h : ⌈Real.logb 2 (36 * ((2 : ℕ) : ℝ) / 5)⌉ = 4 := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    · rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
  rw [h]
  norm_num

/-- For the constant tuple `(φ, φ)` with `E_1 = ⟨φ⟩`, `χ_0 = 2` and `χ_j = 0` for `j ≥ 1`. -/
private theorem weightedCount_pair (j : ℕ) :
    weightedCount planeFlag j (fun _ : Fin 2 => firstCoordinate) = if j = 0 then 2 else 0 := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [weightedCount, outsideCount, planeFlag, firstCoordinate_ne_zero,
      Submodule.mem_span_singleton_self]
  · have hmem (l : ℕ) (hl : 1 ≤ l) : firstCoordinate ∈ planeFlag.subspace l :=
      planeFlag.monotone_subspace hl (by simp [planeFlag, Submodule.mem_span_singleton_self])
    simp [weightedCount, outsideCount, hmem j hj, hmem (j + 1) (by omega), show j ≠ 0 by omega]

/-- The starting tuple of `cor:finer-identity` for `D = 2`: `(φ, φ)` with `E_1 = ⟨φ⟩` is
`ν₀`-admissible for `ν₀ = 2⌈log₂(36D/5)⌉`, as `χ_0 = 2 ≤ Ξ(8) = 20/9`. Catches a starting level or
a bound `Ξ` too small for the paper's start. -/
example : is_finer_admissible planeFlag (2 * ⌈Real.logb 2 (36 * ((2 : ℕ) : ℝ) / 5)⌉)
    (fun _ : Fin 2 => firstCoordinate) := by
  rw [start_level_two]
  intro j _
  rw [weightedCount_pair]
  split_ifs with h
  · subst h
    norm_num [admissibleBound, Int.even_iff]
  · exact (admissibleBound_pos _).le

/-- Control: one level lower the start fails, as `χ_0 = 2 > Ξ(7) = 16/9`, so the check above is
tight at level zero and exercises the odd branch of `Ξ`. -/
example : ¬ is_finer_admissible planeFlag 7 (fun _ : Fin 2 => firstCoordinate) := by
  intro h
  have h0 := h 0 (Nat.zero_le _)
  rw [weightedCount_pair] at h0
  norm_num [admissibleBound, Int.even_iff] at h0

/-- A single-slot difference whose form detects its direction and belongs to level `1`. -/
private def planeDifference : Difference (Bits 2) (Fin 1) := ⟨1, 0, fun _ => firstCoordinate⟩

private theorem planeDifference_count : planeDifference.count = 1 := by
  simp [Difference.count, detectionCount, hammingNorm, Difference.direction, planeDifference,
    firstCoordinate]

private theorem planeDifference_split_allowed : finer_split_allowed planeFlag 1 1 planeDifference := by
  refine ⟨by simp, ⟨0, rfl⟩, ?_, ⟨0, ?_, ?_⟩⟩
  · rw [planeDifference_count]
    change (1 : ℝ) + weightedCount planeFlag 1 (fun _ : Fin 1 => firstCoordinate) ≤ 1
    rw [weightedCount_planeFlag_one, add_zero]
  · simp [Difference.detectedRows, Difference.direction, planeDifference, firstCoordinate]
  · simp [planeFlag, planeDifference, Submodule.mem_span_singleton_self]

example : ¬ finer_split_allowed planeFlag 2 1 planeDifference := by
  intro h
  simpa [finrank_bits_two] using h.1

private theorem planeDifference_split_sum :
    is_finer_split_sum planeFlag 1 1 planeDifference [planeDifference] := by
  refine ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, ?_, ?_⟩
  · intro k Y _ _ g hg
    simp [Difference.listSum]
  · intro child hc
    simp only [List.mem_singleton] at hc
    subst child
    refine ⟨Or.inl rfl, ?_, by simp, by simp⟩
    rw [planeDifference_count]
    change (1 : ℝ) ≤ (max 1 (1 - 1) : ℕ) + weightedCount planeFlag 1
      (fun _ : Fin 1 => firstCoordinate)
    rw [weightedCount_planeFlag_one]
    norm_num

example : ¬ is_finer_split_sum planeFlag 1 1 planeDifference
    [⟨(1 : Bits 2), 0, fun _ => 0⟩] := by
  rintro ⟨v, hv, μ, hμ, _, hchildren⟩
  let child : Difference (Bits 2) (Fin 1) := ⟨1, 0, fun _ => 0⟩
  have hchange : child.forms 0 ≠ planeDifference.forms 0 := firstCoordinate_ne_zero.symm
  have hnotmem := ((hchildren child (by simp [child])).2.2.2 0 hchange).2.2
  exact hnotmem (Submodule.zero_mem _)

private theorem add_self_zero {X : Type} [AddCommGroup X] [Module F2 X] (a : X) : a + a = 0 := by
  calc
    a + a = ((1 + 1 : F2) • a) := by rw [add_smul, one_smul]
    _ = 0 := by rw [show (1 + 1 : F2) = 0 by decide, zero_smul]

/-- The second coordinate, a form outside `E_1`, used as `μ` in the genuine splits below. -/
private def secondCoordinate : Dual (Bits 2) := LinearMap.proj 1

private theorem firstCoordinate_mem_one : firstCoordinate ∈ planeFlag.subspace 1 := by
  simp [planeFlag, Submodule.mem_span_singleton_self]

private theorem secondCoordinate_not_mem_one : secondCoordinate ∉ planeFlag.subspace 1 := by
  simp only [planeFlag, one_ne_zero, ite_false, ite_true]
  rw [Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have heq := DFunLike.congr_fun ha (Pi.single 1 1)
  simp [firstCoordinate, secondCoordinate] at heq

private theorem sum_not_mem_one : firstCoordinate + secondCoordinate ∉ planeFlag.subspace 1 := by
  intro h
  apply secondCoordinate_not_mem_one
  simpa using (planeFlag.subspace 1).sub_mem h firstCoordinate_mem_one

/-- The forms `(e₀*, e₀*)` on two slots. -/
private def pairForms : Fin 2 → Dual (Bits 2) := fun _ => firstCoordinate

/-- The difference `δ(e₀, 0; e₀*, e₀*)`, of direction `e₀` and count two. -/
private def pairDifference : Difference (Bits 2) (Fin 2) := ⟨Pi.single 0 1, 0, pairForms⟩

private theorem pairDifference_count : pairDifference.count = 2 := by
  simp [Difference.count, Difference.direction, detectionCount, hammingNorm, pairDifference,
    pairForms, firstCoordinate]

private theorem pairDifference_detected : (0 : Fin 2) ∈ pairDifference.detectedRows := by
  simp [Difference.detectedRows, Difference.direction, pairDifference, pairForms, firstCoordinate]

private theorem weightedCount_pair_one : weightedCount planeFlag 1 pairForms = 0 := by
  rw [show pairForms = fun _ : Fin 2 => firstCoordinate from rfl, weightedCount_pair]
  rfl

/-- A filter on two slots that keeps only slot `0` has at most one element. -/
private theorem filter_card_le_one {p : Fin 2 → Prop} {_ : DecidablePred p}
    (h : ∀ i, p i → i = 0) : (univ.filter p).card ≤ 1 :=
  Finset.card_le_one.mpr fun a ha b hb =>
    (h a (mem_filter.mp ha).2).trans (h b (mem_filter.mp hb).2).symm

/-- A child that changes slot `0` to `μ = e₁*` or to `e₀* + μ` changes only that slot, a detected
one, to an allowed form outside `E_1`. -/
private theorem update_child_changes (f : Dual (Bits 2))
    (hf : f = secondCoordinate ∨ f = firstCoordinate + secondCoordinate) :
    (∀ i, Function.update pairForms 0 f i ≠ pairForms i → i = 0) ∧
    ∀ i, Function.update pairForms 0 f i ≠ pairForms i → i ∈ pairDifference.detectedRows ∧
      (Function.update pairForms 0 f i = secondCoordinate ∨
        Function.update pairForms 0 f i = pairForms i + secondCoordinate) ∧
      Function.update pairForms 0 f i ∉ planeFlag.subspace 1 := by
  have hzero (i : Fin 2) (hi : Function.update pairForms 0 f i ≠ pairForms i) : i = 0 := by
    by_contra h
    exact hi (Function.update_of_ne h _ _)
  refine ⟨hzero, fun i hi => ?_⟩
  obtain rfl := hzero i hi
  rw [Function.update_self]
  refine ⟨pairDifference_detected, ?_, ?_⟩
  · rcases hf with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hf with rfl | rfl
    · exact secondCoordinate_not_mem_one
    · exact sum_not_mem_one

private theorem regroup_four {X : Type} [AddCommGroup X] [Module F2 X] (a b c p q r : X) :
    a + b = a + p + (c + r) + (c + b + (p + q + (q + r))) := by
  calc
    a + b = a + b + ((p + p) + (c + c) + (q + q) + (r + r)) := by simp [add_self_zero]
    _ = _ := by abel

private theorem regroup_two {X : Type} [AddCommGroup X] [Module F2 X] (a b p q : X) :
    a + b = a + p + (b + q) + (p + q) := by
  calc
    a + b = a + b + ((p + p) + (q + q)) := by simp [add_self_zero]
    _ = _ := by abel

/-- The four children of a split of `δ(e₀, 0; e₀*, e₀*)` with `v = e₁` and `μ = e₁*`. They use the
directions `w + v`, `v`, `w` and `v`. The first changes slot `0` to `e₀* + μ`, the third and fourth
change it to `μ`, and the second keeps the original forms `(e₀*, e₀*)`. Their counts are
`(1, 0, 1, 1)`: each child has count at most one, and the second has count zero. -/
private def pairChildren : List (Difference (Bits 2) (Fin 2)) :=
  [⟨Pi.single 0 1, Pi.single 1 1, Function.update pairForms 0 (firstCoordinate + secondCoordinate)⟩,
    ⟨Pi.single 1 1, 0, pairForms⟩,
    ⟨Pi.single 0 1, 0, Function.update pairForms 0 secondCoordinate⟩,
    ⟨0, Pi.single 1 1, Function.update pairForms 0 secondCoordinate⟩]

/-- The split premises hold for `δ(e₀, 0; e₀*, e₀*)` at level `1` with power `1`. -/
example : finer_split_allowed planeFlag 1 1 pairDifference := by
  refine ⟨by simp, ⟨0, rfl⟩, ?_, ⟨0, pairDifference_detected, firstCoordinate_mem_one⟩⟩
  rw [pairDifference_count]
  change (1 : ℝ) + weightedCount planeFlag 1 pairForms ≤ 2
  rw [weightedCount_pair_one]
  norm_num

/-- A genuine split: the parent has count two and the largest child count is one (the counts are
`(1, 0, 1, 1)`). Three children change slot `0`, to `e₀* + μ` at the direction `w + v` and to `μ`
at the directions `w` and `v`; the second child, at direction `v`, keeps the original forms. Fails
if the equality clause, the direction clause or the bound `max(d, U - d) + χ_p` cannot be met by a
split that changes forms. -/
example : is_finer_split_sum planeFlag 1 1 pairDifference pairChildren := by
  refine ⟨Pi.single 1 1, ?_, secondCoordinate, by simp [planeFlag], ?_, ?_⟩
  · rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    simp only [planeFlag, one_ne_zero, ite_false, ite_true, Submodule.mem_span_singleton] at hφ
    obtain ⟨a, rfl⟩ := hφ
    simp [firstCoordinate]
  · intro k X _ _ g _
    have hσ : Function.update pairForms 0 firstCoordinate = pairForms :=
      Function.update_eq_self 0 pairForms
    simp only [pairDifference, pairChildren, Difference.apply, Difference.listSum, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(g _).map_update_add pairForms 0 firstCoordinate secondCoordinate,
      (g _).map_update_add pairForms 0 firstCoordinate secondCoordinate, hσ]
    exact regroup_four _ _ _ _ _ _
  · have hbound (c : Difference (Bits 2) (Fin 2)) (hc : c.count ≤ 1) :
        (c.count : ℝ) ≤ (max 1 (pairDifference.count - 1) : ℕ) +
          weightedCount planeFlag 1 pairDifference.forms := by
      rw [pairDifference_count, show pairDifference.forms = pairForms from rfl,
        weightedCount_pair_one]
      norm_num
      exact_mod_cast hc
    have hcount (c : Difference (Bits 2) (Fin 2)) : c.count ≤ 1 ↔
        detectionCount (c.x + c.y, c.forms) ≤ 1 := Iff.rfl
    intro child hchild
    simp only [pairChildren, List.mem_cons, List.mem_nil_iff, or_false] at hchild
    rcases hchild with rfl | rfl | rfl | rfl
    · have h := update_child_changes _ (Or.inr rfl)
      refine ⟨Or.inr (Or.inr ?_), hbound _ ?_, filter_card_le_one h.1, h.2⟩
      · simp [Difference.direction, pairDifference]
      · simp [hcount, detectionCount, hammingNorm, Function.update_apply, pairForms,
          firstCoordinate, secondCoordinate]
        decide
    · refine ⟨Or.inr (Or.inl ?_), hbound _ ?_, filter_card_le_one fun i hi => absurd rfl hi,
        fun i hi => absurd rfl hi⟩
      · simp [Difference.direction]
      · simp [hcount, detectionCount, hammingNorm, pairForms, firstCoordinate]
    · have h := update_child_changes _ (Or.inl rfl)
      refine ⟨Or.inl rfl, hbound _ ?_, filter_card_le_one h.1, h.2⟩
      simp [hcount, detectionCount, hammingNorm, Function.update_apply, pairForms,
        firstCoordinate, secondCoordinate]
      decide
    · have h := update_child_changes _ (Or.inl rfl)
      refine ⟨Or.inr (Or.inl ?_), hbound _ ?_, filter_card_le_one h.1, h.2⟩
      · simp [Difference.direction]
      · simp [hcount, detectionCount, hammingNorm, Function.update_apply, pairForms,
          firstCoordinate, secondCoordinate]
        decide

/-- Splitting only the forms of slot `0`, at the same two points. -/
private def formChildren : List (Difference (Bits 2) (Fin 2)) :=
  [⟨Pi.single 0 1, 0, Function.update pairForms 0 (firstCoordinate + secondCoordinate)⟩,
    ⟨Pi.single 0 1, 0, Function.update pairForms 0 secondCoordinate⟩]

private theorem formChildren_count :
    (⟨Pi.single 0 1, 0, Function.update pairForms 0 (firstCoordinate + secondCoordinate)⟩ :
      Difference (Bits 2) (Fin 2)).count = 2 := by
  simp [Difference.count, Difference.direction, detectionCount, hammingNorm,
    Function.update_apply, pairForms, firstCoordinate, secondCoordinate]
  decide

/-- With power `d = 2` the count bound is `max(2, 0) + 0 = 2`, so splitting the forms alone,
keeping a child of count two, is a valid split sum. -/
example : is_finer_split_sum planeFlag 1 2 pairDifference formChildren := by
  refine ⟨0, Submodule.zero_mem _, secondCoordinate, by simp [planeFlag], ?_, ?_⟩
  · intro k X _ _ g _
    have hσ : Function.update pairForms 0 firstCoordinate = pairForms :=
      Function.update_eq_self 0 pairForms
    simp only [pairDifference, formChildren, Difference.apply, Difference.listSum, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [(g _).map_update_add pairForms 0 firstCoordinate secondCoordinate,
      (g _).map_update_add pairForms 0 firstCoordinate secondCoordinate, hσ]
    exact regroup_two _ _ _ _
  · intro child hchild
    simp only [formChildren, List.mem_cons, List.mem_nil_iff, or_false] at hchild
    have hbound (c : Difference (Bits 2) (Fin 2)) (hc : c.count ≤ 2) :
        (c.count : ℝ) ≤ (max 2 (pairDifference.count - 2) : ℕ) +
          weightedCount planeFlag 1 pairDifference.forms := by
      rw [pairDifference_count, show pairDifference.forms = pairForms from rfl,
        weightedCount_pair_one]
      norm_num
      exact_mod_cast hc
    rcases hchild with rfl | rfl
    · have h := update_child_changes _ (Or.inr rfl)
      exact ⟨Or.inl rfl, hbound _ formChildren_count.le,
        (filter_card_le_one h.1).trans (by norm_num), h.2⟩
    · have h := update_child_changes _ (Or.inl rfl)
      refine ⟨Or.inl rfl, hbound _ ?_, (filter_card_le_one h.1).trans (by norm_num), h.2⟩
      simp [Difference.count, Difference.direction, detectionCount, hammingNorm,
        Function.update_apply, pairForms, firstCoordinate, secondCoordinate]
      decide

/-- Control: with power `d = 1` the same children are rejected, since the child of count two
exceeds `max(1, 1) + 0`. Catches a count bound that ignores `d`. -/
example : ¬ is_finer_split_sum planeFlag 1 1 pairDifference formChildren := by
  rintro ⟨v, _, μ, _, _, hchildren⟩
  have h := (hchildren _ List.mem_cons_self).2.1
  rw [formChildren_count, pairDifference_count, show pairDifference.forms = pairForms from rfl,
    weightedCount_pair_one] at h
  norm_num at h

/-- The single permitted split above, with one ordered child. -/
private def planeTree : FinerSplitTree (Bits 2) (Fin 1) :=
  .branch planeDifference 1 1 [.leaf planeDifference]

example : planeTree.root = planeDifference := rfl

example : planeTree.root ≠ ⟨0, 0, fun _ => 0⟩ := by
  intro h
  have hcount := congrArg Difference.count h
  change planeDifference.count = detectionCount ((0 : Bits 2), fun _ : Fin 1 => 0) at hcount
  simp [planeDifference_count, detectionCount, hammingNorm] at hcount

example : planeTree.subtree [0] = some (.leaf planeDifference) := rfl

example : planeTree.subtree [1] = none := rfl

example : planeTree.pathSplits [0] = [(planeDifference, 1, 1)] := rfl

example : planeTree.pathSplits [] = [] := rfl

example : planeTree.levels_increase := by
  intro path node hpath
  cases path with
  | nil => simp [FinerSplitTree.pathSplits]
  | cons i rest =>
    cases i with
    | zero => simp [planeTree, FinerSplitTree.pathSplits, FinerSplitTree.subtree] at hpath ⊢
              cases rest <;> simp [FinerSplitTree.pathSplits, FinerSplitTree.subtree] at hpath ⊢
    | succ i => simp [planeTree, FinerSplitTree.subtree] at hpath

example : ¬ (FinerSplitTree.branch planeDifference 2 1 [planeTree]).levels_increase := by
  intro h
  have hbad := h [0, 0] (.leaf planeDifference) rfl
  norm_num [planeTree, FinerSplitTree.pathSplits] at hbad

example : planeTree.is_split_tree planeFlag := by
  refine ⟨fun _ _ _ => [planeDifference], ?_⟩
  intro path δ p d children hpath
  cases path with
  | nil =>
    change some (FinerSplitTree.branch planeDifference 1 1 [.leaf planeDifference]) = _ at hpath
    injection hpath with hbranch
    cases hbranch
    exact ⟨by simp, planeDifference_split_allowed, planeDifference_split_sum, rfl⟩
  | cons i rest =>
    cases i with
    | zero => cases rest <;> simp [planeTree, FinerSplitTree.subtree] at hpath
    | succ i => simp [planeTree, FinerSplitTree.subtree] at hpath

example : ¬ (FinerSplitTree.branch planeDifference 1 1 []).is_split_tree planeFlag := by
  rintro ⟨sums, h⟩
  exact (h [] planeDifference 1 1 [] rfl).1 rfl

example : ¬ finer_split_rule 0 1 0 0 := by
  intro h
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) h.1

example : finer_split_rule 3 2 1 1 := by
  refine ⟨by norm_num, 1, ?_⟩
  norm_num

example : finer_split_rule 6 5 1 2 := by
  refine ⟨by norm_num, 3, ?_⟩
  have hceil : ⌈(5 / 2 : ℝ)⌉ = 3 := Int.ceil_eq_iff.mpr (by norm_num)
  norm_num [show (6 - 1 : ℝ) = 5 by norm_num, hceil]

example : ¬ finer_split_rule 3 2 1 2 := by
  rintro ⟨_, a, hM, hrule, _⟩
  let M : ℕ := 2 ^ a
  change (M : ℝ) / 2 < 2 ∧ 2 ≤ M at hM
  have hMlt : M < 4 := by exact_mod_cast (show (M : ℝ) < 4 by linarith [hM.1])
  have hcase : 36 * 2 > 23 * M := by omega
  change (if 36 * 2 > 23 * M then (1 : ℤ) = 3 - 2 * (a : ℤ) ∧ 2 = M / 2
    else (1 : ℤ) = 3 - 2 * (a : ℤ) + 1 ∧ 2 = M / 4) at hrule
  rw [ite_eq_left hcase] at hrule
  omega

end DesignPIR
