import DesignPIR.Lib.BooleanCube.Coefficients

/-! Degree bounds for linear combinations and functions supported on specified cube coordinates. -/

namespace DesignPIR.Lib.LoglogServers

open Finset BooleanCube

variable {S : Type} [DecidableEq S] [Fintype S]

/-- A degree cap is equivalent to vanishing of every coefficient above the cap. -/
theorem cubeDeg_le_iff {g : (S → F2) → F2} {d : ℕ} :
    cubeDeg g ≤ (d : WithBot ℕ) ↔ ∀ a, d < a.card → cubeCoeff g a = 0 := by
  classical
  unfold cubeDeg
  simp only [Finset.sup_le_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun a => not_imp_not.symm.trans (by simp)

omit [Fintype S] in
theorem cubeCoeff_sum_mul {I : Type} (s : Finset I) (c : I → F2)
    (g : I → (S → F2) → F2) (a : Finset S) :
    cubeCoeff (fun x => ∑ i ∈ s, c i * g i x) a = ∑ i ∈ s, c i * cubeCoeff (g i) a := by
  unfold cubeCoeff
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-- A finite sum of fixed scalar multiples preserves a common degree cap. -/
theorem cubeDeg_sum_mul_le {I : Type} {s : Finset I} (c : I → F2)
    {g : I → (S → F2) → F2} {d : ℕ}
    (hg : ∀ i ∈ s, cubeDeg (g i) ≤ (d : WithBot ℕ)) :
    cubeDeg (fun x => ∑ i ∈ s, c i * g i x) ≤ (d : WithBot ℕ) := by
  rw [cubeDeg_le_iff]
  intro a ha
  rw [cubeCoeff_sum_mul]
  exact sum_eq_zero fun i hi => by rw [cubeDeg_le_iff.mp (hg i hi) a ha, mul_zero]

private theorem cubeDeg_mul_const_le {g : (S → F2) → F2} {d : ℕ} (c : F2)
    (hg : cubeDeg g ≤ (d : WithBot ℕ)) : cubeDeg (fun x => c * g x) ≤ (d : WithBot ℕ) := by
  rw [cubeDeg_le_iff] at *
  intro a ha
  unfold cubeCoeff
  rw [← mul_sum]
  change c * cubeCoeff g a = 0
  rw [hg a ha, mul_zero]

theorem cubeDeg_cubeMono_le (a : Finset S) : cubeDeg (cubeMono a) ≤ (a.card : WithBot ℕ) := by
  rw [cubeDeg_le_iff]
  intro b hb
  rw [cubeCoeff_cubeMono, ite_eq_right]
  exact fun h => (lt_irrefl a.card) (h ▸ hb)

theorem cubeDeg_const_le (c : F2) : cubeDeg (fun _ : S → F2 => c) ≤ (0 : WithBot ℕ) := by
  have h : (fun _ : S → F2 => c) = fun x => c * cubeMono ∅ x := by
    funext x
    simp [cubeMono]
  rw [h]
  exact cubeDeg_mul_const_le c (by simpa using cubeDeg_cubeMono_le (S := S) ∅)

omit [Fintype S] in
private theorem cubeCoeff_eq_zero_of_not_subset {g : (S → F2) → F2} {s a : Finset S}
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) (ha : ¬ a ⊆ s) :
    cubeCoeff g a = 0 := by
  obtain ⟨j, hj, hs⟩ := not_subset.mp ha
  rw [← insert_erase hj, cubeCoeff, sum_powerset_insert (notMem_erase j a)]
  have heq (b : Finset S) : g (ind (insert j b)) = g (ind b) := by
    apply hg
    intro i hi
    have hij : i ≠ j := fun h => hs (h ▸ hi)
    simp [ind, hij]
  simp only [heq, ZModModule.add_self]

/-- A function depending on the coordinates in a set has degree at most its cardinality. -/
theorem cubeDeg_le_of_eqOn {g : (S → F2) → F2} (s : Finset S)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) :
    cubeDeg g ≤ (s.card : WithBot ℕ) := by
  rw [cubeDeg_le_iff]
  intro a ha
  exact cubeCoeff_eq_zero_of_not_subset hg fun hsub => (not_le_of_gt ha) (card_le_card hsub)

end DesignPIR.Lib.LoglogServers
