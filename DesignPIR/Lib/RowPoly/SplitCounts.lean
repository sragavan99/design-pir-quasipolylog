import DesignPIR.Lib.RowPoly.Flags
import DesignPIR.Lib.RowPoly.Evaluation

/-! The three count estimates at the end of the one-split lemma in “Interpolation identities from flags”. -/

namespace DesignPIR.Lib.RowPoly

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V]

/-- The rows whose forms detect the direction of the difference. -/
def Difference.detectedRows [Fintype I] (δ : Difference V I) : Finset I :=
  univ.filter fun i => δ.forms i δ.direction ≠ 0

@[simp]
theorem Difference.mem_detectedRows [Fintype I] {δ : Difference V I} {i : I} :
    i ∈ δ.detectedRows ↔ δ.forms i δ.direction ≠ 0 := by
  simp only [Difference.detectedRows, mem_filter, mem_univ, true_and]

@[simp]
theorem Difference.card_detectedRows [Fintype I] (δ : Difference V I) :
    δ.detectedRows.card = δ.count := rfl

variable [Fintype I] [DecidableEq I]

/-- Replacing the forms on selected detected rows by a form vanishing on the direction
removes exactly those rows from the count. -/
theorem split_replacement_count (δ : Difference V I) (μ : Dual V) (T : Finset I)
    (hT : T ⊆ δ.detectedRows) (hμw : μ δ.direction = 0) :
    (Difference.mk δ.x δ.y (T.piecewise (fun _ => μ) δ.forms)).count = δ.count - T.card := by
  have hrows :
      (Difference.mk δ.x δ.y (T.piecewise (fun _ => μ) δ.forms)).detectedRows =
        δ.detectedRows \ T := by
    ext i
    simp only [Difference.mem_detectedRows, mem_sdiff]
    change (T.piecewise (fun _ => μ) δ.forms i) δ.direction ≠ 0 ↔
      δ.forms i δ.direction ≠ 0 ∧ i ∉ T
    by_cases hi : i ∈ T
    · rw [piecewise_eq_of_mem _ _ _ hi, hμw]
      exact ⟨fun h => (h rfl).elim, fun h => (h.2 hi).elim⟩
    · rw [piecewise_eq_of_notMem _ _ _ hi]
      exact ⟨fun h => ⟨h, hi⟩, And.left⟩
  rw [← Difference.card_detectedRows, hrows, card_sdiff_of_subset hT, Difference.card_detectedRows]

/-- The left split has direction `v`. Its detected rows lie among the modified rows and
the original rows detecting `v`. -/
theorem split_left_count (δ : Difference V I) (μ : Dual V) (T : Finset I) (v : V) :
    (Difference.mk δ.x (δ.x + v) (T.piecewise (fun i => μ + δ.forms i) δ.forms)).count ≤
      T.card + hammingWeight (fun i => δ.forms i v) := by
  let δ' := Difference.mk δ.x (δ.x + v) (T.piecewise (fun i => μ + δ.forms i) δ.forms)
  let B := univ.filter fun i => δ.forms i v ≠ 0
  have hdir : δ'.direction = v := by
    change δ.x + (δ.x + v) = v
    rw [← add_assoc, add_self_eq_zero_of_module, zero_add]
  have hsub : δ'.detectedRows ⊆ T ∪ B := by
    intro i hi
    by_cases hiT : i ∈ T
    · exact mem_union_left _ hiT
    · apply mem_union_right T
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hi' := Difference.mem_detectedRows.mp hi
      change (T.piecewise (fun i => μ + δ.forms i) δ.forms i) δ'.direction ≠ 0 at hi'
      simpa only [hdir, piecewise_eq_of_notMem _ _ _ hiT] using hi'
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- The right split has direction `w + v`. On a modified row detecting `w`, the added
form cancels that detection, so the row can only be counted if its original form detects `v`. -/
theorem split_right_count (δ : Difference V I) (μ : Dual V) (T : Finset I) (v : V)
    (hT : T ⊆ δ.detectedRows) (hμw : μ δ.direction = 0) (hμv : μ v = 1) :
    (Difference.mk (δ.x + v) δ.y (T.piecewise (fun i => μ + δ.forms i) δ.forms)).count ≤
      (δ.count - T.card) + hammingWeight (fun i => δ.forms i v) := by
  let δ' := Difference.mk (δ.x + v) δ.y (T.piecewise (fun i => μ + δ.forms i) δ.forms)
  let B := univ.filter fun i => δ.forms i v ≠ 0
  have hdir : δ'.direction = δ.direction + v := by
    change (δ.x + v) + δ.y = (δ.x + δ.y) + v
    ac_rfl
  have hsub : δ'.detectedRows ⊆ (δ.detectedRows \ T) ∪ B := by
    intro i hi
    by_cases hiv : δ.forms i v = 0
    · apply mem_union_left
      have hi' := Difference.mem_detectedRows.mp hi
      change (T.piecewise (fun i => μ + δ.forms i) δ.forms i) δ'.direction ≠ 0 at hi'
      rw [hdir] at hi'
      by_cases hiT : i ∈ T
      · rw [piecewise_eq_of_mem _ _ _ hiT] at hi'
        have hiw : δ.forms i δ.direction = 1 :=
          f2_eq_one_of_ne_zero (Difference.mem_detectedRows.mp (hT hiT))
        have hzero : (μ + δ.forms i) (δ.direction + v) = 0 := by
          simp only [LinearMap.add_apply, map_add, hμw, hμv, hiw, hiv, zero_add, add_zero,
            show (1 + 1 : F2) = 0 by decide]
        exact (hi' hzero).elim
      · refine mem_sdiff.mpr ⟨Difference.mem_detectedRows.mpr ?_, hiT⟩
        simpa only [piecewise_eq_of_notMem _ _ _ hiT, map_add, hiv, add_zero] using hi'
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hiv⟩)
  change δ'.detectedRows.card ≤ δ.detectedRows.card - T.card + B.card
  rw [← card_sdiff_of_subset hT]
  exact (card_le_card hsub).trans (card_union_le _ _)

end DesignPIR.Lib.RowPoly
