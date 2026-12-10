import DesignPIR.Lib.GeneralSchedule.Asymptotics
import DesignPIR.Lib.GeneralSchedule.Bounds
import DesignPIR.Proofs.lem_cost_cap
import DesignPIR.Proofs.lem_pass_count
import DesignPIR.Proofs.lem_schedule_designs

/-! Proof of `prop:general-schedule` (paper, “A schedule for any slope”). -/

namespace DesignPIR

open Finset Lib.GeneralSchedule

theorem prop_general_schedule : Statements.prop_general_schedule := by
  intro A c₀ hA hc₀ hrow
  let d : ℝ := (schedJ₀ A c₀ : ℝ) + 1
  let C := uploadCoefficient A
  let D := A + c₀ + 23
  have hγ : 0 ≤ gamma A := le_trans (by norm_num) (six_le_gamma hA)
  have hC : 0 ≤ C := upload_coefficient_nonneg hA
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨scheduleError (gamma A) C D d, schedule_error_isBigO hγ hC hD hd, ?_⟩
  intro n hn
  let L := loglog n
  let J := schedJ₀ A c₀ + ⌈L⌉₊
  let S : SchedParams := ⟨A, c₀, J⟩
  let w : ℕ := 2 ^ (J + 1) - 2 + 1
  let x := L + d
  have hS : SchedSetup S := ⟨hA, hc₀, Nat.le_add_right _ _⟩
  have hL : 0 ≤ L := loglog_nonneg_of_two_le hn
  have hJlo : L ≤ (J : ℝ) := by
    dsimp only [J]
    push_cast
    exact (Nat.le_ceil L).trans (le_add_of_nonneg_left (by positivity))
  have hJhi : (J : ℝ) ≤ x := by
    have hceil := Nat.ceil_lt_add_one hL
    dsimp only [J, x, d]
    push_cast
    linarith
  have hJw : 2 ^ J ≤ w := by
    have h := stage_width_add_one J
    change w + 1 = 2 ^ (J + 1) at h
    rw [pow_succ] at h
    have hp : 0 < (2 : ℕ) ^ J := pow_pos (by decide) _
    omega
  have hw : Real.logb 2 n ≤ w := calc
    Real.logb 2 n ≤ (2 : ℝ) ^ (J : ℝ) :=
      (Real.logb_le_iff_le_rpow one_lt_two
        (lt_of_lt_of_le zero_lt_one (one_le_logb_of_two_le hn))).1 hJlo
    _ ≤ (w : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hJw
  obtain ⟨G, hdesign, hanswer, hquery, hrot⟩ := lem_schedule_designs S hS hrow
  obtain ⟨_, _, _, _, _, htail, hfinal⟩ := lem_pass_count S hS
  refine ⟨w, hw, G, hdesign, ?_⟩
  have hu := upload_le_rpow S hS G _ rfl hquery hrot (fun j hj => (htail j hj).le) hfinal.le
  have ha := download_le_rpow S hS G (lem_cost_cap w S.T G.answerSets hanswer)
  change (cost 2 G.querySets : ℝ) ≤
    (2 : ℝ) ^ (gamma A / 2 * (J : ℝ) ^ 2 + C * (J : ℝ) * Real.logb 2 J) at hu
  change (cost 2 G.answerSets : ℝ) ≤
    (2 : ℝ) ^ (gamma A / 2 * (J : ℝ) ^ 2 + D * ((J : ℝ) + 2)) at ha
  have hJ₂ : (2 : ℝ) ≤ J := by
    have hJ := stage_ge_27 hS
    change 27 ≤ J at hJ
    exact_mod_cast (show 2 ≤ J by omega)
  have hJ₀ : (0 : ℝ) ≤ J := by positivity
  have hx₀ : 0 ≤ x := hJ₀.trans hJhi
  have hJlog := Real.logb_nonneg one_lt_two (show 1 ≤ (J : ℝ) by linarith)
  have hxlog := Real.logb_nonneg one_lt_two (show 1 ≤ x by linarith)
  have hlog := Real.logb_le_logb_of_le one_lt_two (show 0 < (J : ℝ) by linarith) hJhi
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ₀ hJhi 2)
    (show 0 ≤ gamma A / 2 by positivity)
  have hU := mul_le_mul (mul_le_mul_of_nonneg_left hJhi hC) hlog hJlog
    (show 0 ≤ C * x by positivity)
  have hD' := mul_le_mul_of_nonneg_left (add_le_add_right hJhi 2) hD
  let E := gamma A / 2 * x ^ 2 + C * x * Real.logb 2 x + D * (x + 2)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hu' : (cost 2 G.querySets : ℝ) ≤ (2 : ℝ) ^ E := hu.trans <|
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (by dsimp only [E]; linarith only [hsq, hU, show 0 ≤ D * (x + 2) by positivity])
  have ha' : (cost 2 G.answerSets : ℝ) ≤ (2 : ℝ) ^ E := ha.trans <|
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (by dsimp only [E]; linarith only [hsq, hD', show 0 ≤ C * x * Real.logb 2 x by positivity])
  have hcost := logb_cost_add_le hE hu' ha'
  rw [Nat.cast_add] at hcost
  apply hcost.trans_eq
  dsimp only [E, scheduleError, x, L]
  ring

end DesignPIR
