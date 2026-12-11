import DesignPIR.Proofs.lem_lb_choice_of_k
import DesignPIR.Proofs.cor_lb_log_form
import DesignPIR.Lib.LinearLB.QueryLengths
import DesignPIR.Lib.LinearLB.LogEstimates

namespace DesignPIR

open scoped ENNReal
open Lib.LinearLB

theorem thm_linear_lb_1 : Statements.thm_linear_lb_1 := by
  obtain ⟨c₀, e, hc₀, he, hchoice⟩ := lem_lb_choice_of_k
  obtain ⟨R, _, hR⟩ := exists_logb_add_one_le_mul (1 / (2 * c₀)) (by positivity)
  obtain ⟨n₀, hn₀, hthreshold⟩ := exists_nat_logb_ge (max R (max 2 (8 / e)))
  let ε := min (e / 4) 1
  have hε : 0 < ε := lt_min (by positivity) one_pos
  refine ⟨ε, hε, n₀, ?_⟩
  intro n hn F _ _ P code hpriv hrec
  let L := Real.logb 2 n
  have hT := hthreshold n hn
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hLp : 0 < L := by linarith only [hL2]
  have hlogL1 : 1 ≤ Real.logb 2 L := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL2
  have hlogLp : 0 < Real.logb 2 L := zero_lt_one.trans_le hlogL1
  by_cases htop : P.comm code = ∞
  · simp only [htop, le_top]
  let C := (P.comm code).toReal
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_toReal htop).le
  change ε * L ^ 2 / Real.logb 2 L ≤ C
  by_cases hlarge : L ^ 2 ≤ C
  · calc
      _ ≤ ε * L ^ 2 := div_le_self (by positivity) hlogL1
      _ ≤ L ^ 2 := mul_le_of_le_one_left (sq_nonneg L) (min_le_right _ _)
      _ ≤ C := hlarge
  have hUtop : P.upload code ≠ ∞ := ne_top_of_le_ne_top htop (upload_le_comm P code)
  have hU : (P.upload code).toReal ≤ C := ENNReal.toReal_mono htop (upload_le_comm P code)
  let ℓ := P.answerCap
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓsmall : (ℓ : ℝ) ≤ L ^ 2 :=
    (answerCap_le_max_comm P code htop).trans
      (max_le (by nlinarith only [hL2, sq_nonneg (L - 2)]) (le_of_not_ge hlarge))
  have hℓlog : Real.logb 2 (ℓ + 2 : ℕ) ≤ 2 * Real.logb 2 (L + 1) := by
    have hle : ((ℓ + 2 : ℕ) : ℝ) ≤ (L + 1) ^ 2 := by
      push_cast
      nlinarith only [hℓsmall, hL2]
    simpa only [Real.logb_pow, Nat.cast_ofNat] using
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  have hc : c₀ * Real.logb 2 (ℓ + 2 : ℕ) ≤ L := by
    calc
      _ ≤ c₀ * (2 * Real.logb 2 (L + 1)) := mul_le_mul_of_nonneg_left hℓlog hc₀.le
      _ ≤ c₀ * (2 * ((1 / (2 * c₀)) * L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR L ((le_max_left _ _).trans hT))
          (by norm_num)) hc₀.le
      _ = L := by field_simp
  let σ := Real.logb 2 (2 + (ℓ : ℝ) / L)
  have hσ : 0 < σ := Real.logb_pos (by norm_num) (by
    linarith only [div_nonneg (Nat.cast_nonneg ℓ) hLp.le])
  have hσle : σ ≤ 2 * Real.logb 2 L := by
    have hratio : (ℓ : ℝ) / L ≤ L := by
      apply (div_le_iff₀ hLp).mpr
      simpa only [pow_two] using hℓsmall
    have hle : 2 + (ℓ : ℝ) / L ≤ L ^ 2 := by
      nlinarith only [hratio, hL2, mul_nonneg (sub_nonneg.mpr hL2) hLp.le]
    simpa only [Real.logb_pow, Nat.cast_ofNat] using
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨H, hmass, hcard⟩ := exists_finset_queryMass_eq_one P code i 0 hUtop
  have hmass' : 1 / 2 ≤ P.queryMass i 0 H := by rw [hmass]; norm_num
  have hbound := hchoice ℓ L ((P.upload code).toReal + 1) hℓ (by positivity) hc
    (choice_hyp_of_queryMass P cor_lb_log_form (hn₀.trans hn) hpriv hrec i 0 H
      hmass' _ hcard)
  have hdouble : 2 * ((e / 4) * L ^ 2 / Real.logb 2 L) ≤ C + 1 := by
    calc
      _ = e * L ^ 2 / (2 * Real.logb 2 L) := by ring
      _ ≤ e * L ^ 2 / σ := div_le_div_of_nonneg_left (by positivity) hσ hσle
      _ ≤ _ := hbound.trans (by linarith only [hU])
  have hyone : 1 ≤ (e / 4) * L ^ 2 / Real.logb 2 L := by
    apply (le_div_iff₀ hlogLp).mpr
    have hLe : 8 / e ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    have hEight := (div_le_iff₀ he).mp hLe
    nlinarith only [logb_le_two_mul hL2,
      mul_le_mul_of_nonneg_right hEight hLp.le]
  calc
    _ ≤ (e / 4) * L ^ 2 / Real.logb 2 L := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (sq_nonneg L)) hlogLp.le
    _ ≤ C := by linarith only [hdouble, hyone]

end DesignPIR
