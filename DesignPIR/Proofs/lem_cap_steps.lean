import DesignPIR.Statements.Main

/-! Proof of `lem:cap-steps` (paper, “A schedule for any slope”). -/

namespace DesignPIR

theorem lem_cap_steps : Statements.lem_cap_steps := by
  intro S ⟨hA, hc₀, _⟩ b hb
  have hA_pos : 0 < S.A := by linarith only [hA]
  have hM : S.A ≤ S.M := by
    unfold SchedParams.M
    linarith only [hc₀, Nat.cast_nonneg (α := ℝ) S.J]
  have hM_div : 1 ≤ S.M / S.A := by
    rw [le_div_iff₀ hA_pos, one_mul]
    exact hM
  have hρ : 0 ≤ S.ρ := by
    unfold SchedParams.ρ
    rw [sub_nonneg, div_le_iff₀ hA_pos, one_mul]
    linarith only [hA]
  let θ := (b : ℝ) - ((b : ℝ) - S.M) / S.A
  have hθ_eq : θ = S.ρ * b + S.M / S.A := by
    unfold θ SchedParams.ρ
    rw [sub_mul, one_mul, one_div_mul_eq_div, sub_div]
    ring
  have hθ_nonneg : 0 ≤ θ := by
    rw [hθ_eq]
    exact add_nonneg (mul_nonneg hρ (Nat.cast_nonneg b)) (zero_le_one.trans hM_div)
  have hφ_le : (S.φ b : ℝ) ≤ θ := Nat.floor_le hθ_nonneg
  have hφ_gt : θ < (S.φ b : ℝ) + 1 := Nat.lt_floor_add_one θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hθ_eq, hM_div, hφ_gt]
  · apply (Nat.floor_lt hθ_nonneg).2
    exact sub_lt_self _ (div_pos (sub_pos.mpr hb) hA_pos)
  · calc
      (S.φ b : ℝ) - S.M ≤ θ - S.M := sub_le_sub_right hφ_le _
      _ = S.ρ * ((b : ℝ) - S.M) := by
        unfold θ SchedParams.ρ
        rw [sub_mul, one_mul, one_div_mul_eq_div]
        ring
  · intro b' hb'
    have hb'_real : (S.φ b : ℝ) ≤ b' := Nat.cast_le.mpr hb'
    have hdiv : (b : ℝ) - b' - 1 < ((b : ℝ) - S.M) / S.A := by
      dsimp only [θ] at hφ_gt
      linarith only [hφ_gt, hb'_real]
    calc
      S.A * ((b : ℝ) - b') + S.M - S.A = ((b : ℝ) - b' - 1) * S.A + S.M := by ring
      _ < ((b : ℝ) - S.M) + S.M := add_lt_add_left ((lt_div_iff₀ hA_pos).mp hdiv) _
      _ = b := sub_add_cancel _ _

end DesignPIR
