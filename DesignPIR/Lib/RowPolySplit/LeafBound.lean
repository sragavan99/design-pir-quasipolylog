import DesignPIR.Lib.RowPolySplit.Chain

/-! The geometric reserve for the strict leaf bound of a split chain. -/

namespace DesignPIR.Lib.RowPolySplit

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]

/-- The current outside-count profile plus a reserve for future changes to the forms. -/
noncomputable def reservedProfile (flag : DualFlag V) (δ : Difference V I) (j : ℕ) : ℝ :=
  ((outsideCount flag j δ.forms : ℝ) + RowPoly.splitReserve * ((δ.count - 1 : ℕ) : ℝ)) *
    (Real.sqrt 2) ^ j

omit [FiniteDimensional F2 V] in
private lemma card_detectedRows (δ : Difference V I) : δ.detectedRows.card = δ.count := by
  unfold Difference.detectedRows Difference.count detectionCount hammingWeight hammingNorm
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => by rw [h]; exact one_ne_zero, RowPoly.f2_eq_one_of_ne_zero⟩

private lemma outsideCount_child_le_add (flag : DualFlag V) (j : ℕ) {δ d : Difference V I}
    (hsame : ∀ i ∉ δ.detectedRows, d.forms i = δ.forms i) :
    outsideCount flag j d.forms ≤ outsideCount flag j δ.forms + δ.count := by
  classical
  let outside (a : Difference V I) := univ.filter fun i => a.forms i ∉ flag.subspace j
  have hsub : outside d ⊆ outside δ ∪ δ.detectedRows := by
    intro i hi
    by_cases hdet : i ∈ δ.detectedRows
    · exact mem_union_right _ hdet
    · apply mem_union_left
      simpa only [outside, mem_filter, mem_univ, true_and, hsame i hdet] using hi
  rw [← card_detectedRows δ]
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma outsideCount_child_le_of_mem (flag : DualFlag V) {j : ℕ} {δ d : Difference V I}
    {μ : Dual V} (hμ : μ ∈ flag.subspace j)
    (hform : ∀ i, d.forms i = δ.forms i ∨ d.forms i = δ.forms i + μ ∨ d.forms i = μ) :
    outsideCount flag j d.forms ≤ outsideCount flag j δ.forms := by
  classical
  unfold outsideCount
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  intro hδ
  rcases hform i with h | h | h
  · exact hi (h ▸ hδ)
  · exact hi (h ▸ (flag.subspace j).add_mem hδ hμ)
  · exact hi (h ▸ hμ)

lemma reservedProfile_child_le (flag : DualFlag V) (j : ℕ) {δ d : Difference V I}
    (hn : 2 ≤ δ.count) (hc : d.count ≤ splitCount δ.count hn)
    (hsame : ∀ i ∉ δ.detectedRows, d.forms i = δ.forms i) :
    reservedProfile flag d j ≤ reservedProfile flag δ j := by
  have hout : (outsideCount flag j d.forms : ℝ) ≤ (outsideCount flag j δ.forms : ℝ) + δ.count := by
    exact_mod_cast outsideCount_child_le_add flag j hsame
  have hres := RowPoly.split_reserve_decay hn (split_child_decay hn hc)
  unfold reservedProfile
  exact mul_le_mul_of_nonneg_right (by linarith only [hout, hres]) (by positivity)

lemma outsideCount_mul_pow_le_reservedProfile (flag : DualFlag V) (δ : Difference V I) (j : ℕ) :
    (outsideCount flag j δ.forms : ℝ) * (Real.sqrt 2) ^ j ≤ reservedProfile flag δ j := by
  unfold reservedProfile RowPoly.splitReserve
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- The strict lower-threshold inequality for a split level leaves a positive margin in the
reserve bound at the first split that can increase an outside count. -/
lemma split_reserve_entry_lt {L : ℝ} {n p j : ℕ} (hp : RowPoly.is_split_level L n p)
    (hp₀ : 1 ≤ p) (hj : j ≤ p) :
    L + RowPoly.splitReserve * ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ j < 166 * L := by
  have hmin := hp.2 (p - 1) (by omega)
  have h17 : (0 : ℝ) < 17 := by norm_num
  have hdiv : ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (p - 1) / 17 < L :=
    (div_lt_iff₀ h17).mpr (by simpa only [mul_comm L] using hmin)
  obtain ⟨L', hlow, hhigh⟩ := _root_.exists_between hdiv
  have hp' : RowPoly.is_split_level L' n p := by
    refine ⟨(mul_le_mul_of_nonneg_left hhigh.le h17.le).trans hp.1, fun l hl => ?_⟩
    calc
      _ ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Real.one_lt_sqrt_two.le (by omega)) (by positivity)
      _ < 17 * L' := by simpa only [mul_comm L'] using (div_lt_iff₀ h17).mp hlow
  have hentry := RowPoly.split_reserve_entry hp' hp₀ hj
  linarith only [hentry, hhigh]

end DesignPIR.Lib.RowPolySplit
