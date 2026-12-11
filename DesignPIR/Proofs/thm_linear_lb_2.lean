import DesignPIR.Proofs.lem_lb_choice_of_k
import DesignPIR.Proofs.cor_lb_log_form
import DesignPIR.Lib.LinearLB.QueryLengths
import DesignPIR.Lib.LinearLB.LogEstimates

namespace DesignPIR

open scoped ENNReal
open Lib.LinearLB

theorem thm_linear_lb_2 : Statements.thm_linear_lb_2 := by
  intro c₁
  obtain ⟨c₀, e, hc₀, he, hchoice⟩ := lem_lb_choice_of_k
  let M := max 1 c₁
  have hM : 1 ≤ M := le_max_left _ _
  let D := Real.logb 2 (M + 2)
  have hD : 0 < D := Real.logb_pos (by norm_num) (by linarith only [hM])
  obtain ⟨R, hR₁, hR⟩ := exists_logb_add_one_le_mul (1 / (2 * c₀)) (by positivity)
  obtain ⟨n₀, hn₀, hthreshold⟩ := exists_nat_logb_ge (max R (max (2 * c₀ * D) (2 * D / e)))
  refine ⟨e / (2 * D), by positivity, n₀, ?_⟩
  intro n hn F _ _ P code hpriv hrec hcap
  let L := Real.logb 2 n
  have hT := hthreshold n hn
  have hLR : R ≤ L := (le_max_left _ _).trans hT
  have hL1 := hR₁.trans hLR
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  by_cases htop : P.upload code = ∞
  · simp only [htop, le_top]
  let ℓ := P.answerCap
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓM : (ℓ : ℝ) ≤ M * L :=
    hcap.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hLp.le)
  have hℓlog : Real.logb 2 (ℓ + 2 : ℕ) ≤ D + Real.logb 2 (L + 1) := by
    have hp : ((ℓ + 2 : ℕ) : ℝ) ≤ (M + 2) * (L + 1) := by
      push_cast
      nlinarith only [hℓM, hM, hLp]
    change Real.logb 2 (ℓ + 2 : ℕ) ≤ Real.logb 2 (M + 2) + Real.logb 2 (L + 1)
    rw [← Real.logb_mul (show M + 2 ≠ 0 by linarith only [hM])
      (show L + 1 ≠ 0 by linarith only [hLp])]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hp
  have hbase : c₀ * Real.logb 2 (ℓ + 2 : ℕ) ≤ L := by
    have hLD : 2 * c₀ * D ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    have heq : c₀ * (1 / (2 * c₀) * L) = L / 2 := by field_simp
    calc
      _ ≤ c₀ * (D + Real.logb 2 (L + 1)) := mul_le_mul_of_nonneg_left hℓlog hc₀.le
      _ ≤ c₀ * (D + (1 / (2 * c₀)) * L) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (hR L hLR) D) hc₀.le
      _ = c₀ * D + L / 2 := by rw [mul_add, heq]
      _ ≤ L := by linarith only [hLD]
  let σ := Real.logb 2 (2 + (ℓ : ℝ) / L)
  have hσ : 0 < σ := Real.logb_pos (by norm_num) (by
    linarith only [div_nonneg (Nat.cast_nonneg ℓ) hLp.le])
  have hσle : σ ≤ D := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by
    have hdiv := (div_le_iff₀ hLp).mpr hℓM
    linarith only [hdiv])
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨H, hmass, hcard⟩ := exists_finset_queryMass_eq_one P code i 0 htop
  have hmass' : 1 / 2 ≤ P.queryMass i 0 H := by rw [hmass]; norm_num
  have hbound := hchoice ℓ L ((P.upload code).toReal + 1) hℓ (by positivity) hbase
    (choice_hyp_of_queryMass P cor_lb_log_form (hn₀.trans hn) hpriv hrec i 0 H hmass' _ hcard)
  have hdouble : 2 * ((e / (2 * D)) * L ^ 2) ≤ (P.upload code).toReal + 1 := by
    calc
      _ = e * L ^ 2 / D := by ring
      _ ≤ e * L ^ 2 / σ := div_le_div_of_nonneg_left (by positivity) hσ hσle
      _ ≤ _ := hbound
  have hyone : 1 ≤ (e / (2 * D)) * L ^ 2 := by
    have hLe : 2 * D / e ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    have hTwoD := (div_le_iff₀ he).mp hLe
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hTwoD hLp.le,
      mul_nonneg (sub_nonneg.mpr hL1) hD.le]
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_toReal htop).le
  linarith only [hdouble, hyone]

end DesignPIR
