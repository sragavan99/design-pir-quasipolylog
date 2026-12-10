import DesignPIR.Lib.SchedDegree.Degree
import DesignPIR.Proofs.lem_pass_count

/-! Proof of `lem:sched-degree` (table degree along the schedule). -/

namespace DesignPIR

open Finset Lib.SchedDegree

theorem lem_sched_degree : Statements.lem_sched_degree := by
  intro S hS j hj k hk
  have hpasses := (lem_pass_count S hS).2.2.1
  have hsteps : ∀ i ∈ Icc 1 S.J, ∀ l < S.stagePasses i,
      S.stageCap i (l + 1) ≤ S.stageCap i l := by
    intro i hi l hl
    exact (hpasses i hi l hl).2.1.le
  have hdegree : S.dbar j k < 33 * 2 ^ j := by
    have heq := dbar_add_stageCap_add_eq S hsteps hj hk
    omega
  refine ⟨hdegree, ?_⟩
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hlog := Real.logb_lt_logb htwo
    (show 0 < (S.dbar j k : ℝ) by exact_mod_cast dbar_pos S j k)
    (show (S.dbar j k : ℝ) < 33 * 2 ^ j by exact_mod_cast hdegree)
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one htwo, mul_one] at hlog
  have hlog33 : 3 * Real.logb 2 33 < 16 := by
    have hlogPowers : Real.logb 2 ((33 : ℝ) ^ (3 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) :=
      Real.logb_lt_logb htwo (by norm_num) (by norm_num)
    simpa only [Real.logb_pow, Real.logb_self_eq_one htwo, mul_one, Nat.cast_ofNat] using hlogPowers
  have hjJ : (j : ℝ) ≤ S.J := by exact_mod_cast (mem_Icc.mp hj).2
  unfold SchedParams.M
  linarith only [hlog, hlog33, hjJ]

end DesignPIR
