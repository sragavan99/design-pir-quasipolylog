import DesignPIR.Lib.RTreeTime.DirectWideAdmission

/-! The direct TREE callback budget from independent preparation and row allowances. -/

namespace DesignPIR.Lib.RTreeTime

open Filter TreeServers

/-- Preparation runs once and the row budget is charged on every database index.
The combined allowance includes the scanner and branch instructions. -/
theorem direct_wide_callback_time_le {n J level Tprep Trow : ℕ} {Cprep Crow : ℝ}
    (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (hPrep : (Tprep : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (Cprep * (J : ℝ) ^ (2 * level + 3)))
    (hRow : (Trow : ℝ) ≤ (2 : ℝ) ^ (Crow * (J : ℝ) ^ (2 * level + 3))) :
    ((Tprep + (n * (Trow + 14) + 7) + 5 : ℕ) : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ ((max (max Cprep Crow) 0 + 5) * (J : ℝ) ^ (2 * level + 3)) := by
  let K := max (max Cprep Crow) 0
  let P := (J : ℝ) ^ (2 * level + 3)
  let work := (2 : ℝ) ^ (K * P)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hJ)
  have hPzero : 0 ≤ P := zero_le_one.trans hP
  have hK : 0 ≤ K := le_max_right _ _
  have hWork : 1 ≤ work := Real.one_le_rpow one_le_two (mul_nonneg hK hPzero)
  have hNWork : 1 ≤ (n : ℝ) * work := one_le_mul_of_one_le_of_one_le hN hWork
  have hMono {C : ℝ} (hC : C ≤ K) : (2 : ℝ) ^ (C * P) ≤ work :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hC hPzero)
  have hPrep' : (Tprep : ℝ) ≤ (n : ℝ) * work :=
    hPrep.trans (mul_le_mul_of_nonneg_left (hMono ((le_max_left Cprep Crow).trans (le_max_left _ _)))
      (Nat.cast_nonneg n))
  have hRow' : (Trow : ℝ) ≤ work :=
    hRow.trans (hMono ((le_max_right Cprep Crow).trans (le_max_left _ _)))
  have hScan : (n : ℝ) * ((Trow : ℝ) + 14) ≤ (n : ℝ) * (15 * work) :=
    mul_le_mul_of_nonneg_left (by linarith only [hRow', hWork]) (Nat.cast_nonneg n)
  have hControl : (12 : ℝ) ≤ 12 * ((n : ℝ) * work) := by linarith only [hNWork]
  have hFive : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hBudget : 32 * work ≤ (2 : ℝ) ^ ((K + 5) * P) := by
    calc
      32 * work = (2 : ℝ) ^ (5 + K * P) := by
        rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), hFive]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        rw [add_mul]
        linarith only [hP]
  calc
    _ = (Tprep : ℝ) + (n : ℝ) * ((Trow : ℝ) + 14) + 12 := by push_cast; ring
    _ ≤ (n : ℝ) * work + (n : ℝ) * (15 * work) + 12 * ((n : ℝ) * work) :=
      add_le_add (add_le_add hPrep' hScan) hControl
    _ ≤ (n : ℝ) * (32 * work) := by
      rw [show (n : ℝ) * work + (n : ℝ) * (15 * work) + 12 * ((n : ℝ) * work) =
        28 * ((n : ℝ) * work) by ring, show (n : ℝ) * (32 * work) = 32 * ((n : ℝ) * work) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (Nat.cast_nonneg n)

/-- The separately proved stage estimates and the address admission hold above one
database threshold, uniformly across leaves and admitted word widths. -/
theorem eventually_direct_wide_admission_and_budget (hcounts : Statements.lem_depir_counts)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    {prepareTime rowTime : ℕ → Fin (t + 1) → ℕ} {Cprep Crow : ℝ}
    (hPrep : ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (prepareTime n b : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^
        (Cprep * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)))
    (hRow : ∀ᶠ n : ℕ in atTop, ∀ b : Fin (t + 1),
      (rowTime n b : ℝ) ≤ (2 : ℝ) ^
        (Crow * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3))) :
    let jStar := TreeBuild.leastStage t ε hε
    ∃ (C : ℝ) (Kaddr Ktime n₀ : ℕ), ∀ n ≥ n₀, 2 ≤ n →
      ∀ (b : Fin (t + 1)) (W B : ℕ), Kaddr * n ≤ B → n + B ≤ 2 ^ W →
        DirectWideAdmission n t jStar W B (Ktime * n) b ∧
        ((prepareTime n b + (n * (rowTime n b + 14) + 7) + 5 : ℕ) : ℝ) ≤
          (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * serverLeafLevel t b + 3)) := by
  let jStar := TreeBuild.leastStage t ε hε
  obtain ⟨Kaddr, Ktime, nAdmit, hAdmit⟩ := eventually_direct_wide_admission hcounts ht hε
  refine ⟨max (max Cprep Crow) 0 + 5, Kaddr, Ktime, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop nAdmit, DepirT.tendsto_firstTreeStage.eventually_ge_atTop 1,
    hPrep, hRow] with n hnAdmit hJ hnPrep hnRow
  intro hn b W B hFront hWidth
  exact ⟨hAdmit n hnAdmit hn b W B hFront hWidth,
    direct_wide_callback_time_le (by omega) hJ (hnPrep b) (hnRow b)⟩

end DesignPIR.Lib.RTreeTime
