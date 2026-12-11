import DesignPIR.Statements.LowerBound

namespace DesignPIR

theorem lem_unit_linearize : Statements.lem_unit_linearize := by
  classical
  intro F _ n P _ i q v θ _ h
  funext j
  have hu := h (Pi.single j (1 : F2))
  have hz := h 0
  have hdiff :
      (∑ b, v b ⬝ᵥ P.answer b (Pi.single j 1) (q b)) -
        (∑ b, v b ⬝ᵥ P.answer b 0 (q b)) = (Pi.single i 1 : Fin n → F) j := by
    have hd := congrArg₂ (· - ·) hu hz
    rw [add_sub_add_right_eq_sub] at hd
    by_cases hij : i = j
    · subst j
      simpa using hd
    · have hji : j ≠ i := Ne.symm hij
      simpa [hij, hji] using hd
  rw [Finset.sum_apply, ← hdiff, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.vecMul_apply, ← dotProduct_sub]
  rfl

end DesignPIR
