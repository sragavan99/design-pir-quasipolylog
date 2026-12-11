import DesignPIR.Proofs.lem_transcendence_bound
import DesignPIR.Lib.LinearLB.Binomial

namespace DesignPIR

open scoped ENNReal

theorem cor_lb_log_form : Statements.cor_lb_log_form := by
  intro F _ n P hn hpriv hrec b i H δ hδ hmass k hk
  have hh : 0 < H.card := by
    by_contra h
    have hempty : H = ∅ := Finset.card_eq_zero.mp (by omega)
    have hzero : P.queryMass i b H = 0 := by simp [hempty, LowerBoundScheme.queryMass]
    linarith only [hδ, hmass, hzero]
  let m := P.answerCap + k
  have hm : 2 ≤ m := by
    have hℓ : 1 ≤ P.answerCap := le_max_left _ _
    dsimp only [m]
    omega
  have hkm : k ≤ m := Nat.le_add_left _ _
  obtain ⟨d, hkd, hchoose, hcoeff⟩ :=
    Lib.LinearLB.exists_degree H.card m k hh hm hk hkm
  have hbound := (lem_transcendence_bound F n P hn hpriv hrec).1 b i H δ hδ hmass
    k d hk hkd hchoose
  have hprod : δ * n ≤ ((H.card : ℝ) ^ (1 / (k : ℝ)) * (m : ℝ) ^ 7) * m.choose k := by
    push_cast at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _))
  have hleft : 0 < δ * n := mul_pos hδ (by exact_mod_cast (show 0 < n by omega))
  have hH : (0 : ℝ) < H.card := by exact_mod_cast hh
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hB : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hleft hprod
  have hpowH : ((H.card : ℝ) ^ (1 / (k : ℝ))) ≠ 0 := by positivity
  have hpowm : ((m : ℝ) ^ 7) ≠ 0 := by positivity
  rw [Real.logb_mul (mul_ne_zero hpowH hpowm) hB.ne',
    Real.logb_mul hpowH hpowm, Real.logb_rpow_eq_mul_logb_of_pos hH,
    Real.logb_pow] at hlog
  change Real.logb 2 (δ * n) ≤ Real.logb 2 H.card / k +
    Real.logb 2 (m.choose k) + 7 * Real.logb 2 m
  simp only [div_eq_mul_inv, one_mul] at hlog ⊢
  linarith only [hlog]

end DesignPIR
