import DesignPIR.Defs.Finer
import DesignPIR.Lib.RowPoly.Flags

/-! Weighted counts for the restricted flag in “A finer row polynomial”. -/

namespace DesignPIR.Lib.FinerInterp

open Finset

theorem admissibleBound_pos (i : ℤ) : 0 < admissibleBound i := by
  unfold admissibleBound
  split_ifs <;> positivity

/-- The successive values are `(5/36) 2^a`, `(2/9) 2^a`, and `(5/36) 2^(a+1)`. -/
theorem admissibleBound_strictMono : StrictMono admissibleBound := by
  apply strictMono_int_of_lt_succ
  intro i
  unfold admissibleBound
  by_cases hi : Even i
  · have hi1 : ¬ Even (i + 1) := Int.not_even_iff_odd.mpr hi.add_one
    rw [ite_eq_left hi, ite_eq_right hi1, show i + 1 - 1 = i by ring]
    have hpos : (0 : ℝ) < 2 ^ (i / 2) := zpow_pos two_pos _
    linarith only [hpos]
  · have hi1 : Even (i + 1) := (Int.not_even_iff_odd.mp hi).add_one
    rw [ite_eq_right hi, ite_eq_left hi1, show (i + 1) / 2 = (i - 1) / 2 + 1 by
      obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hi
      omega, zpow_add_one₀ two_ne_zero]
    have hpos : (0 : ℝ) < 2 ^ ((i - 1) / 2) := zpow_pos two_pos _
    linarith only [hpos]

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]

/-- At and above the dimension, both terms of the weighted count vanish. -/
theorem weightedCount_eq_zero_of_finrank_le [Fintype I] (flag : DualFlag V)
    (σ : I → Dual V) {j : ℕ} (hj : Module.finrank F2 V ≤ j) : weightedCount flag j σ = 0 := by
  let flag₀ : RowPoly.DualFlag V := ⟨flag.subspace, flag.monotone_subspace, flag.finrank_subspace⟩
  change (RowPoly.outsideCount flag₀ j σ : ℝ) - (RowPoly.outsideCount flag₀ (j + 1) σ : ℝ) / 2 = 0
  rw [RowPoly.outsideCount_eq_zero_of_finrank_le flag₀ σ hj,
    RowPoly.outsideCount_eq_zero_of_finrank_le flag₀ σ (hj.trans (Nat.le_succ j))]
  norm_num

/-- Quotienting the point space by a nonzero direction removes one dimension. -/
theorem finrank_pointQuotient_add_one {δ : Difference V I} (hδ : δ.direction ≠ 0) :
    Module.finrank F2 δ.PointQuotient + 1 = Module.finrank F2 V := by
  simpa only [finrank_span_singleton hδ] using
    (F2 ∙ δ.direction).finrank_quotient_add_finrank

private noncomputable def formWeight (flag : DualFlag V) (j : ℕ) (φ : Dual V) : ℝ := by
  classical
  exact (if φ ∉ flag.subspace j then 1 else 0) -
    (if φ ∉ flag.subspace (j + 1) then 1 else 0) / 2

private theorem formWeight_nonneg (flag : DualFlag V) (j : ℕ) (φ : Dual V) :
    0 ≤ formWeight flag j φ := by
  classical
  by_cases hφ : φ ∈ flag.subspace j
  · have hφ' := flag.monotone_subspace (Nat.le_succ j) hφ
    simp [formWeight, hφ, hφ']
  · by_cases hφ' : φ ∈ flag.subspace (j + 1) <;> norm_num [formWeight, hφ, hφ']

private theorem weightedCount_eq_sum [Fintype I] (flag : DualFlag V) (j : ℕ) (σ : I → Dual V) :
    weightedCount flag j σ = ∑ i, formWeight flag j (σ i) := by
  classical
  simp only [formWeight, sum_sub_distrib, ← sum_div, sum_boole, weightedCount, outsideCount]

/-- When adjacent quotient levels correspond to adjacent original levels on the surviving
forms, the quotient count is bounded by the original weighted count at those levels. -/
theorem weightedCount_quotient_le [Fintype I] (flag : DualFlag V) (δ : Difference V I)
    (flag' : DualFlag δ.PointQuotient) (j l : ℕ)
    (h₀ : ∀ i : δ.QuotientIndex, δ.quotientForms i ∈ flag'.subspace j ↔ δ.forms i ∈ flag.subspace l)
    (h₁ : ∀ i : δ.QuotientIndex,
      δ.quotientForms i ∈ flag'.subspace (j + 1) ↔ δ.forms i ∈ flag.subspace (l + 1)) :
    weightedCount flag' j δ.quotientForms ≤ weightedCount flag l δ.forms := by
  classical
  rw [weightedCount_eq_sum, weightedCount_eq_sum]
  calc
    (∑ i : δ.QuotientIndex, formWeight flag' j (δ.quotientForms i)) =
        ∑ i : δ.QuotientIndex, formWeight flag l (δ.forms i) := by
      apply sum_congr rfl
      intro i _
      simp only [formWeight, h₀ i, h₁ i]
    _ = ∑ i ∈ univ.filter (fun i => δ.forms i δ.direction = 0),
          formWeight flag l (δ.forms i) := by
      exact (sum_subtype (p := fun i : I => δ.forms i δ.direction = 0)
        (univ.filter (fun i => δ.forms i δ.direction = 0)) (fun i => by simp)
        (fun i => formWeight flag l (δ.forms i))).symm
    _ ≤ ∑ i, formWeight flag l (δ.forms i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        formWeight_nonneg flag l (δ.forms i)

end DesignPIR.Lib.FinerInterp
