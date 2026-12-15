import DesignPIR.Lib.DepirT.Stage
import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree

/-! Turn the masked tree's level bounds into the estimates in the main theorem. -/

namespace DesignPIR.Lib.DepirT

open Filter

/-- The coefficient in the uniform logarithmic bound for the output counts. -/
noncomputable def outputCoefficient (r jStar : ℕ) : ℝ :=
  (r : ℝ) * (2 : ℝ) ^ ((jStar + 1) * r)

/-- The coefficient in the communication exponent of the tree scheme. -/
noncomputable def commCoefficient (r jStar : ℕ) : ℝ :=
  (r : ℝ) + 1 + ((r : ℝ) + 2) * (2 : ℝ) ^ ((jStar + 1) * r) * (2 : ℝ) ^ (2 * r + 1)

/-- A polynomial storage exponent large enough for all leaves. -/
noncomputable def storageExponent (r jStar : ℕ) : ℝ :=
  1 + (summaryLength jStar (2 ^ lagrangeWidth jStar ^ (r - 1)) : ℝ) / (2 : ℝ) ^ jStar

/-- The starting stage eventually exceeds all truncation stages and the bound on
the logarithm of the output count fits the given positive fraction of `log₂ n`. -/
theorem eventually_tree_stage_bounds (r jStar : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ r * jStar < firstTreeStage n ∧
      outputCoefficient r jStar * (firstTreeStage n : ℝ) ^ (2 * r) ≤
        η * Real.logb 2 (n : ℝ) := by
  let C := outputCoefficient r jStar + 1
  have hC : 0 < C := by unfold C outputCoefficient; positivity
  have hcoeff : outputCoefficient r jStar ≤ C := le_add_of_nonneg_right zero_le_one
  have h := (tendsto_natCast_atTop_atTop.comp tendsto_firstTreeStage).eventually
      (eventually_pow_le_mul_two_rpow (2 * r) (div_pos (half_pos hη) hC))
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    tendsto_firstTreeStage.eventually (eventually_ge_atTop (r * jStar + 1)), h] with n hn hJ hp
  have h2 : 2 ≤ n := by omega
  have hlog := Lib.CodeCors.one_le_log_two h2
  have htwo := two_pow_firstTreeStage_le h2
  change (firstTreeStage n : ℝ) ^ (2 * r) ≤ η / 2 / C * (2 : ℝ) ^ (firstTreeStage n : ℝ) at hp
  rw [Real.rpow_natCast, div_mul_eq_mul_div] at hp
  have hpoly := (le_div_iff₀ hC).mp hp
  refine ⟨hn, by omega, ?_⟩
  calc
    _ ≤ C * (firstTreeStage n : ℝ) ^ (2 * r) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ ≤ (η / 2) * (2 : ℝ) ^ firstTreeStage n := by simpa only [mul_comm C] using hpoly
    _ ≤ (η / 2) * (2 * Real.logb 2 (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (htwo.trans (by linarith only [hlog])) (div_nonneg hη.le (by norm_num))
    _ = _ := by ring

private theorem nat_le_two_rpow_of_logb_le (a : ℕ) {x : ℝ}
    (h : Real.logb 2 (a : ℝ) ≤ x) : (a : ℝ) ≤ (2 : ℝ) ^ x := by
  by_cases ha : a = 0
  · simpa only [ha, Nat.cast_zero] using Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) x
  exact (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha))).1 h

private theorem level_output_le {J jStar r k : ℕ} (hJ : 1 ≤ J) (hk : k ≤ r)
    (hCounts : Real.logb 2 ((depirLevelBounds J jStar k).outputCount : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ ((jStar + 1) * k) * (J : ℝ) ^ (2 * k)) :
    Real.logb 2 ((depirLevelBounds J jStar k).outputCount : ℝ) ≤
      outputCoefficient r jStar * (J : ℝ) ^ (2 * r) := by
  have hkR : (k : ℝ) ≤ r := by exact_mod_cast hk
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : (2 : ℝ) ^ ((jStar + 1) * k) ≤ (2 : ℝ) ^ ((jStar + 1) * r) :=
    pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hk)
  have hq : (J : ℝ) ^ (2 * k) ≤ (J : ℝ) ^ (2 * r) :=
    pow_le_pow_right₀ hJr (Nat.mul_le_mul_left 2 hk)
  unfold outputCoefficient
  exact hCounts.trans
    (mul_le_mul (mul_le_mul hkR hp (by positivity) (by positivity)) hq (by positivity) (by positivity))

private theorem uniform_level_comm_bounds (hcounts : Statements.lem_depir_counts)
    {J jStar r k : ℕ} (hj : 1 ≤ jStar) (hStage : r * jStar < J) (hk : k ≤ r) :
    let E := ((r : ℝ) + 2) * (2 : ℝ) ^ ((jStar + 1) * r) * (J : ℝ) ^ (2 * r + 1)
    ((depirLevelBounds J jStar k).targetLength : ℝ) ≤ (2 : ℝ) ^ E ∧
    ((depirLevelBounds J jStar k).outputCount : ℝ) ≤ (2 : ℝ) ^ E := by
  dsimp only
  obtain ⟨hN, hR⟩ := (hcounts J jStar r hj hStage).1 k hk
  have hJ : 1 ≤ J := by omega
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : (2 : ℝ) ^ ((jStar + 1) * k) ≤ (2 : ℝ) ^ ((jStar + 1) * r) :=
    pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hk)
  have hq : (J : ℝ) ^ (2 * k + 1) ≤ (J : ℝ) ^ (2 * r + 1) :=
    pow_le_pow_right₀ hJr (by omega)
  constructor
  · refine (le_add_of_nonneg_left zero_le_one).trans
      ((Real.logb_le_iff_le_rpow one_lt_two (by positivity)).mp (hN.trans ?_))
    rw [pow_succ']
    refine mul_le_mul ?_ hq (by positivity) (by positivity)
    exact mul_le_mul (by linarith only [Nat.cast_nonneg (α := ℝ) r]) hp
      (by positivity) (by positivity)
  · apply nat_le_two_rpow_of_logb_le
    refine (level_output_le hJ hk hR).trans ?_
    unfold outputCoefficient
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) (by positivity)
    · exact pow_le_pow_right₀ hJr (by omega)
    · positivity
    · positivity

/-- The total communication bound, for any scheme whose lengths satisfy the tree bounds. -/
theorem comm_le_of_leaf_bounds (hcounts : Statements.lem_depir_counts)
    {n t jStar : ℕ} (hn : 4 ≤ n) (hj : 1 ≤ jStar)
    (P : PreprocessedPIRScheme n (t + 1)) :
    let r := Nat.clog 2 (t + 1)
    let J := firstTreeStage n
    r * jStar < J →
    (∀ b, ∃ k ≤ r, P.qlen b ≤ (depirLevelBounds J jStar k).targetLength ∧
      P.alen b ≤ (depirLevelBounds J jStar k).outputCount) →
    (P.toPIRScheme.comm : ℝ) ≤ (2 : ℝ) ^ (commCoefficient r jStar * loglog n ^ (2 * r + 1)) := by
  dsimp only
  intro hStage hlength
  let r := Nat.clog 2 (t + 1)
  let J := firstTreeStage n
  let A := ((r : ℝ) + 2) * (2 : ℝ) ^ ((jStar + 1) * r)
  let E := A * (J : ℝ) ^ (2 * r + 1)
  let B := (2 : ℝ) ^ E
  have hlength' (b : Fin (t + 1)) : ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ 2 * B := by
    obtain ⟨k, hk, hq, ha⟩ := hlength b
    obtain ⟨hN, hR⟩ := uniform_level_comm_bounds hcounts hj hStage hk
    rw [Nat.cast_add, two_mul]
    exact add_le_add ((Nat.cast_le.mpr hq).trans hN) ((Nat.cast_le.mpr ha).trans hR)
  have hservers : (t + 1 : ℕ) ≤ 2 ^ r := Nat.le_pow_clog (by decide) _
  have hlog := Lib.CodeCors.one_le_loglog hn
  have hExp : (r : ℝ) + 1 + E ≤ commCoefficient r jStar * loglog n ^ (2 * r + 1) := by
    unfold commCoefficient E
    rw [add_mul]
    apply add_le_add
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)
    · rw [mul_assoc A, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg J) (firstTreeStage_le_two_loglog hn) _) (by positivity)
  calc
    (P.toPIRScheme.comm : ℝ) = ∑ b, ((P.qlen b + P.alen b : ℕ) : ℝ) := by
      simp only [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, Nat.cast_sum]
    _ ≤ ∑ _ : Fin (t + 1), 2 * B := Finset.sum_le_sum fun b _ => hlength' b
    _ = ((t + 1 : ℕ) : ℝ) * (2 * B) := by simp
    _ ≤ (2 : ℝ) ^ r * (2 * B) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hservers) (by positivity)
    _ = (2 : ℝ) ^ ((r : ℝ) + 1 + E) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
      unfold B
      rw [mul_assoc]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two hExp

private theorem alphabetLog_eq (J jStar ℓ : ℕ) :
    (depirLevelBounds J jStar ℓ).alphabetLog = lagrangeWidth jStar ^ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [depirLevelBounds, ih, pow_succ]

/-- At a leaf, the budget on the component count controls both the probes and the
component factor in the bound on storage. -/
theorem leaf_cost_bounds (hcounts : Statements.lem_depir_counts)
    {n J jStar r ℓ : ℕ} {η ε : ℝ} (hn : 2 ≤ n) (hJ : J = firstTreeStage n)
    (hj : 1 ≤ jStar) (hStage : r * jStar < J) (hℓ : ℓ < r)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hηε : η + η ≤ ε)
    (hcomponent : (r : ℝ) *
      ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3)) ≤
        η * (2 : ℝ) ^ jStar)
    (houtput : outputCoefficient r jStar * (J : ℝ) ^ (2 * r) ≤
      η * Real.logb 2 (n : ℝ)) :
    let prev := depirLevelBounds J jStar ℓ
    let next := depirLevelBounds J jStar (ℓ + 1)
    let d := truncationBlocks (J - ℓ * jStar) jStar
    let α := storageExponent r jStar
    (next.componentCount : ℝ) ≤ 2 * (n : ℝ) ^ ε ∧
    ((next.outputCount * next.componentCount : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ε ∧
    ((next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ α * (n : ℝ) ^ α := by
  dsimp only
  let I := (depirLevelBounds J jStar (ℓ + 1)).componentCount
  let R := (depirLevelBounds J jStar (ℓ + 1)).outputCount
  let μ := summaryLength jStar (2 ^ lagrangeWidth jStar ^ (r - 1))
  let αTail := (μ : ℝ) / (2 : ℝ) ^ jStar
  let d := truncationBlocks (J - ℓ * jStar) jStar
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hJpow : (2 : ℝ) ^ J ≤ 1 + Real.logb 2 (n : ℝ) := hJ ▸ two_pow_firstTreeStage_le hn
  have hjJ : jStar ≤ J := Nat.le_of_lt (lt_of_le_of_lt
    (by simpa only [one_mul] using Nat.mul_le_mul_right jStar (show 1 ≤ r by omega)) hStage)
  have hlogI : Real.logb 2 (I : ℝ) ≤ η * (1 + Real.logb 2 (n : ℝ)) := by
    calc
      _ ≤ (r : ℝ) * (2 : ℝ) ^ (J - jStar) *
          ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3)) :=
        (hcounts J jStar r hj hStage).2 ℓ hℓ
      _ = (2 : ℝ) ^ (J - jStar) * ((r : ℝ) *
          ((truncationConstant jStar : ℝ) + (2 : ℝ) ^ r * (2 * (jStar : ℝ) + 3))) := by ring
      _ ≤ (2 : ℝ) ^ (J - jStar) * (η * (2 : ℝ) ^ jStar) :=
        mul_le_mul_of_nonneg_left hcomponent (by positivity)
      _ = η * (2 : ℝ) ^ J := by
        rw [← mul_assoc, mul_comm _ η, mul_assoc, ← pow_add, Nat.sub_add_cancel hjJ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hJpow hη
  have hexp_log x : (2 : ℝ) ^ (x * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ x := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb zero_lt_two (by norm_num) hnpos]
  have hI : (I : ℝ) ≤ 2 * (n : ℝ) ^ η := by
    refine (nat_le_two_rpow_of_logb_le I hlogI).trans ?_
    rw [mul_add, mul_one, Real.rpow_add (by norm_num), hexp_log]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hη₁)
      (by positivity)
  have hR : (R : ℝ) ≤ (n : ℝ) ^ η := by
    rw [← hexp_log]
    apply nat_le_two_rpow_of_logb_le
    exact (level_output_le (by omega) (show ℓ + 1 ≤ r by omega)
      ((hcounts J jStar r hj hStage).1 (ℓ + 1) (by omega)).2).trans houtput
  refine ⟨hI.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hη, hηε])) (by norm_num)), ?_, ?_⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ (n : ℝ) ^ η * (2 * (n : ℝ) ^ η) := mul_le_mul hR hI (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) ^ (η + η) := by rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.rpow_add hnpos]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hηε) (by norm_num)
  · have hW : 1 ≤ lagrangeWidth jStar := by
      unfold lagrangeWidth
      rw [pow_succ]
      have := Nat.two_pow_pos jStar
      omega
    have hμ : summaryLength jStar (2 ^ (depirLevelBounds J jStar ℓ).alphabetLog) ≤ μ := by
      unfold μ summaryLength
      rw [alphabetLog_eq]
      gcongr
      omega
    have hd : (d : ℝ) ≤ (1 + Real.logb 2 (n : ℝ)) / (2 : ℝ) ^ jStar := by
      apply (le_div_iff₀ (by positivity)).2
      have hd_pow : d ≤ 2 ^ (J - jStar) := by
        unfold d truncationBlocks
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (Nat.sub_le _ _) _)
      calc
        _ ≤ (2 : ℝ) ^ (J - jStar) * (2 : ℝ) ^ jStar :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd_pow) (by positivity)
        _ = (2 : ℝ) ^ J := by rw [← pow_add, Nat.sub_add_cancel hjJ]
        _ ≤ _ := hJpow
    have hI' : (I : ℝ) ≤ 2 * (n : ℝ) :=
      hI.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hη₁) (by norm_num))
    have hE : (d * summaryLength jStar (2 ^ (depirLevelBounds J jStar ℓ).alphabetLog) : ℕ) ≤
        αTail * (1 + Real.logb 2 (n : ℝ)) := by
      rw [Nat.cast_mul]
      have hlog_nonneg : 0 ≤ 1 + Real.logb 2 (n : ℝ) := (by positivity : 0 ≤ (2 : ℝ) ^ J).trans hJpow
      calc
        _ ≤ (1 + Real.logb 2 (n : ℝ)) / (2 : ℝ) ^ jStar * (μ : ℝ) :=
          mul_le_mul hd (Nat.cast_le.mpr hμ) (by positivity) (div_nonneg hlog_nonneg (by positivity))
        _ = _ := by unfold αTail; ring
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change (I : ℝ) * (2 : ℝ) ^ (d * summaryLength jStar (2 ^ _)) ≤ _
    calc
      _ ≤ (2 * (n : ℝ)) * (2 : ℝ) ^ (αTail * (1 + Real.logb 2 (n : ℝ))) :=
        mul_le_mul hI'
          (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hE)
          (by positivity) (by positivity)
      _ = _ := by
        rw [storageExponent]
        change _ = (2 : ℝ) ^ (1 + αTail) * (n : ℝ) ^ (1 + αTail)
        rw [mul_add, mul_one, Real.rpow_add (by norm_num), hexp_log,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add hnpos, Real.rpow_one, Real.rpow_one]
        ring

end DesignPIR.Lib.DepirT
