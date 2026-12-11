import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerRows.Lambda
import DesignPIR.Proofs.lem_copies_to_row
import DesignPIR.Proofs.lem_adaptive_tree
import DesignPIR.Proofs.lem_distance_matrix

/-! Proof of `lem:small-rows`. -/

namespace DesignPIR

open MvPolynomial Lib.FinerRows

theorem lem_small_rows : Statements.lem_small_rows := by
  intro h D hh hD hDh
  let n := ⌈finerLambda * h⌉₊
  let ℓ := n + h - 1
  change (ℓ : ℝ) < (finerLambda + 1) * h ∧ _
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; omega
  constructor
  · have hnonneg : 0 ≤ finerLambda * (h : ℝ) :=
      mul_nonneg (by linarith only [finerLambda_spec.1.1]) (Nat.cast_nonneg _)
    have hc : (n : ℝ) < finerLambda * (h : ℝ) + 1 := Nat.ceil_lt_add_one hnonneg
    have hcast : (ℓ : ℝ) = (n : ℝ) + (h : ℝ) - 1 := by
      dsimp [ℓ]
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast, add_mul, one_mul]
    linarith only [hc]
  · obtain ⟨B, hB⟩ := lem_distance_matrix h D hh hD hDh
    obtain ⟨F, hblock, hrobust⟩ := lem_adaptive_tree h D n B hh hD hB
    let P : MvPolynomial (Fin D) F2 :=
      aeval (fun ji : Fin ℓ × Fin D => X ji.2 ^ (2 ^ ji.1.val : ℕ)) F
    have hP : IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ :=
      lem_copies_to_row h D ℓ F (by omega) hD hℓ hblock hrobust
    exact ⟨P, hP⟩

end DesignPIR
