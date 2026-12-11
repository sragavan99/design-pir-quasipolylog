import DesignPIR.Defs.Finer

/-! Recurrence for the counts of an admissible tuple in “The finer row polynomials”. -/

namespace DesignPIR.Lib.FinerSplit

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

theorem subspace_eq_top (flag : DualFlag V) {j : ℕ} (hj : Module.finrank F2 V ≤ j) :
    flag.subspace j = ⊤ := by
  by_contra h
  have hlt := Submodule.finrank_lt h
  rw [flag.finrank_subspace, min_eq_right hj, Subspace.dual_finrank_eq] at hlt
  exact (lt_irrefl _ hlt)

theorem outsideCount_eq_zero_of_finrank_le [Fintype I] (flag : DualFlag V)
    (σ : I → Dual V) {j : ℕ} (hj : Module.finrank F2 V ≤ j) :
    outsideCount flag j σ = 0 := by
  classical
  simp [outsideCount, subspace_eq_top flag hj]

/-- The bound for the unweighted count at signed index `i`. -/
noncomputable def admissibleCountBound (i : ℤ) : ℝ :=
  if Even i then (2 / 9) * (2 : ℝ) ^ (i / 2) else (1 / 6) * (2 : ℝ) ^ ((i + 1) / 2)

theorem admissibleCountBound_pos (i : ℤ) : 0 < admissibleCountBound i := by
  unfold admissibleCountBound
  split <;> positivity

/-- The two parity formulas satisfy the same recurrence as the unweighted counts. -/
theorem admissibleCountBound_succ (i : ℤ) :
    admissibleCountBound i = admissibleBound i + admissibleCountBound (i - 1) / 2 := by
  by_cases hi : Even i
  · have hi' : ¬ Even (i - 1) := by
      rw [Int.even_iff] at hi ⊢
      omega
    simp only [admissibleCountBound, admissibleBound, ite_eq_left hi, ite_eq_right hi',
      Int.sub_add_cancel]
    ring
  · have hi' : Even (i - 1) := by
      rw [Int.even_iff] at hi ⊢
      omega
    have hpow : (i + 1) / 2 = (i - 1) / 2 + 1 := by omega
    simp only [admissibleCountBound, admissibleBound, ite_eq_left hi', ite_eq_right hi,
      hpow, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring

theorem outsideCount_le_admissibleCountBound
    {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]
    (flag : DualFlag V) (ν : ℤ) (ρ : I → Dual V) (h : is_finer_admissible flag ν ρ)
    (j : ℕ) :
    (outsideCount flag j ρ : ℝ) ≤ admissibleCountBound (ν - j) := by
  by_cases hj : Module.finrank F2 V ≤ j
  · rw [outsideCount_eq_zero_of_finrank_le flag ρ hj, Nat.cast_zero]
    exact (admissibleCountBound_pos _).le
  · have hstep := outsideCount_le_admissibleCountBound flag ν ρ h (j + 1)
    have hweight := h j (by omega)
    have hindex : ν - ((j + 1 : ℕ) : ℤ) = ν - (j : ℤ) - 1 := by omega
    rw [hindex] at hstep
    rw [admissibleCountBound_succ]
    unfold weightedCount at hweight
    linarith only [hweight, hstep]
termination_by Module.finrank F2 V - j
decreasing_by omega

end DesignPIR.Lib.FinerSplit
