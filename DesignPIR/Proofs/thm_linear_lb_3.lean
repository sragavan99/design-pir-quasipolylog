import DesignPIR.Proofs.lem_lb_choice_of_k
import DesignPIR.Proofs.cor_lb_log_form
import DesignPIR.Lib.LinearLB.HalfMass

namespace DesignPIR

open scoped ENNReal
open Lib.LinearLB

theorem thm_linear_lb_3 : Statements.thm_linear_lb_3 := by
  obtain ⟨c₀, e, hc₀, he, hchoice⟩ := lem_lb_choice_of_k
  let c₂ := max 1 (max c₀ (4 / e))
  have hc₂ : 1 ≤ c₂ := le_max_left _ _
  refine ⟨c₂, e / 4, zero_lt_one.trans_le hc₂, by positivity, ?_⟩
  intro F _ _ n P code hn hpriv hrec hL b i
  let ℓ := P.answerCap
  let L := Real.logb 2 n
  let σ := Real.logb 2 (2 + (ℓ : ℝ) / L)
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hlog : 1 ≤ Real.logb 2 (ℓ + 2 : ℕ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast (show 2 ≤ ℓ + 2 by omega))
  have hL1 : 1 ≤ L := hc₂.trans ((le_mul_of_one_le_right (zero_le_one.trans hc₂) hlog).trans hL)
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hσ : 0 < σ := Real.logb_pos (by norm_num) (by
    linarith only [div_nonneg (Nat.cast_nonneg ℓ) hLp.le])
  have hσlog : σ ≤ Real.logb 2 (ℓ + 2 : ℕ) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast
    linarith only [div_le_self (Nat.cast_nonneg ℓ) hL1]
  have hσL : c₂ * σ ≤ L := (mul_le_mul_of_nonneg_left hσlog (zero_le_one.trans hc₂)).trans hL
  have hp : c₀ * Real.logb 2 (ℓ + 2 : ℕ) ≤ L :=
    (mul_le_mul_of_nonneg_right ((le_max_left c₀ (4 / e)).trans (le_max_right 1 _))
      (zero_le_one.trans hlog)).trans hL
  have hFour : (4 : ℝ) ≤ e * L ^ 2 / σ := by
    have hle : 4 ≤ e * c₂ := by
      simpa only [mul_comm e c₂] using
        (div_le_iff₀ he).mp ((le_max_right c₀ (4 / e)).trans (le_max_right 1 _))
    apply (le_div_iff₀ hσ).mpr
    calc
      _ ≤ (e * c₂) * σ := mul_le_mul_of_nonneg_right hle hσ.le
      _ ≤ e * L := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hσL he.le
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (by
          simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hL1 hLp.le) he.le
  have hbound (E : ℝ≥0∞)
      (hcutoff : E ≠ ∞ → ∃ H : Finset (P.Query b), 1 / 2 ≤ P.queryMass i b H ∧
        Real.logb 2 H.card ≤ 2 * E.toReal + 2) :
      ENNReal.ofReal ((e / 4) * L ^ 2 / σ) ≤ E := by
    by_cases hE : E = ∞
    · simp only [hE, le_top]
    obtain ⟨H, hmass, hcard⟩ := hcutoff hE
    have hle := hchoice ℓ L (2 * E.toReal + 2) hℓ (by positivity) hp
      (choice_hyp_of_queryMass P cor_lb_log_form hn hpriv hrec i b H hmass _ hcard)
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_toReal hE).le
    rw [show (e / 4) * L ^ 2 / σ = (e * L ^ 2 / σ) / 4 by ring]
    linarith only [hFour, hle]
  exact ⟨hbound _ (exists_short_finset P code i b), hbound _ (exists_heavy_finset P i b)⟩

end DesignPIR
