import DesignPIR.Proofs.lem_seed_design
import DesignPIR.Proofs.lem_cycle_lift
import DesignPIR.Proofs.lem_pass
import DesignPIR.Proofs.lem_rotation
import DesignPIR.Proofs.lem_pass_count
import DesignPIR.Proofs.lem_sched_degree

/-!
# Constructing the designs of the schedule

An induction over stages, with an induction over the passes within each stage, tracks the
answer cap, table degree, query cap, and a multiplicative bound on rotation classes.
-/

namespace DesignPIR.Lib.ScheduleDesigns

open Finset

/-- One less than the number of positions in stage `j`. Writing the width as a successor
allows the rotation count to be used at each stage. -/
def stageWidthPred : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * (stageWidthPred j + 1)

private theorem stage_width_pred_add_two (j : ℕ) : stageWidthPred j + 1 + 1 = 2 ^ (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stageWidthPred, pow_succ, ← ih]
    omega

theorem stage_width_pred_eq (j : ℕ) : stageWidthPred j = 2 ^ (j + 1) - 2 := by
  have h := stage_width_pred_add_two j
  omega

/-- The count of intermediate and final passes through stage `j`. -/
noncomputable def passesThrough (S : SchedParams) (j : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 j, S.stagePasses i

/-- The contribution to the rotation bound of all passes through stage `j`.
A pass in stage `i` contributes `i + 1` to this exponent. -/
noncomputable def weightedPassesThrough (S : SchedParams) (j : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 j, (i + 1) * S.stagePasses i

/-- The final query cap, which also bounds the factor from each lift in the rotation count. -/
noncomputable def queryBudget (S : SchedParams) : ℕ := 1 + S.NGe 1 + S.νStar

theorem one_le_query_budget (S : SchedParams) : 1 ≤ queryBudget S := by
  unfold queryBudget
  omega

private theorem one_le_top_stage (S : SchedParams) (hS : SchedSetup S) : 1 ≤ S.J := by
  have hJ := hS.2.2
  unfold schedJ₀ at hJ
  omega

private theorem sum_stage_passes (S : SchedParams) (weight : ℕ → ℕ) (hJ : 1 ≤ S.J) :
    (∑ i ∈ Icc 1 S.J, weight i * S.stagePasses i) =
      (∑ i ∈ Icc 1 S.J, weight i * S.ν i) + weight S.J * S.νStar := by
  simp only [SchedParams.stagePasses, mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq', mem_Icc, hJ, le_refl, and_self, ite_true]

theorem passes_through_top (S : SchedParams) (hS : SchedSetup S) :
    passesThrough S S.J = S.NGe 1 + S.νStar := by
  simpa only [passesThrough, SchedParams.NGe, one_mul] using
    sum_stage_passes S (fun _ => 1) (one_le_top_stage S hS)

theorem weighted_passes_through_top (S : SchedParams) (hS : SchedSetup S) :
    weightedPassesThrough S S.J = (∑ i ∈ Icc 1 S.J, (i + 1) * S.ν i) + (S.J + 1) * S.νStar :=
  sum_stage_passes S (· + 1) (one_le_top_stage S hS)

private theorem passes_through_succ (S : SchedParams) (j : ℕ) :
    passesThrough S (j + 1) = passesThrough S j + S.stagePasses (j + 1) :=
  sum_Icc_succ_top (Nat.succ_pos j) S.stagePasses

private theorem weighted_passes_through_succ (S : SchedParams) (j : ℕ) :
    weightedPassesThrough S (j + 1) =
      weightedPassesThrough S j + (j + 1 + 1) * S.stagePasses (j + 1) :=
  sum_Icc_succ_top (Nat.succ_pos j) (fun i => (i + 1) * S.stagePasses i)

private theorem passes_through_le (S : SchedParams) {i j : ℕ} (h : i ≤ j) :
    passesThrough S i ≤ passesThrough S j :=
  sum_le_sum_of_subset (Icc_subset_Icc_right h)

private theorem stage_cap_zero (S : SchedParams) (j : ℕ) : S.stageCap j 0 = S.liftCap j := by
  simp [SchedParams.stageCap]

private theorem lift_cap_succ (S : SchedParams) {j : ℕ} (hj : j < S.J) :
    S.liftCap (j + 1) = 2 * S.capEnd j + 1 := by
  simp [SchedParams.liftCap, SchedParams.capEnd, hj.ne]

private theorem stage_cap_end (S : SchedParams) (j : ℕ) :
    S.stageCap (j + 1) (S.stagePasses (j + 1)) = S.capEnd (j + 1) := by
  have hmid : S.φ^[S.ν (j + 1)] (S.liftCap (j + 1)) = S.midCap (j + 1) := by
    simp only [SchedParams.midCap, SchedParams.ν, SchedParams.liftCap, Nat.add_sub_cancel]
  by_cases htop : j + 1 = S.J
  · unfold SchedParams.stagePasses SchedParams.capEnd
    simp only [ite_eq_left htop]
    rw [← htop]
    by_cases hstar : S.νStar = 0
    · simpa only [hstar, add_zero, SchedParams.stageCap, le_refl, ite_true,
        Function.iterate_zero, id_eq] using hmid
    · have hle : ¬ S.ν (j + 1) + S.νStar ≤ S.ν (j + 1) := by omega
      simp only [SchedParams.stageCap, ite_eq_right hle, Nat.add_sub_cancel_left]
  · simp only [SchedParams.stagePasses, SchedParams.capEnd, ite_eq_right htop, add_zero,
      SchedParams.stageCap, le_refl, ite_true]
    exact hmid

private theorem dbar_zero (S : SchedParams) (j : ℕ) : S.dbar (j + 1) 0 = 2 * S.dbarEnd j := by
  simp [SchedParams.dbar]

private theorem dbar_succ (S : SchedParams) (j t : ℕ) :
    S.dbar j (t + 1) = S.dbar j t + 8 * (S.stageCap j t - S.stageCap j (t + 1)) := by
  simp only [SchedParams.dbar, sum_range_succ, add_assoc]

private theorem dbar_end (S : SchedParams) (j : ℕ) :
    S.dbar (j + 1) (S.stagePasses (j + 1)) = S.dbarEnd (j + 1) := by
  simp only [SchedParams.dbar, SchedParams.dbarEnd, Nat.add_sub_cancel]

private theorem one_le_dbar_end (S : SchedParams) (j : ℕ) : 1 ≤ S.dbarEnd j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [SchedParams.dbarEnd]
    omega

private theorem one_le_dbar (S : SchedParams) (j t : ℕ) : 1 ≤ S.dbar j t := by
  have h := one_le_dbar_end S (j - 1)
  unfold SchedParams.dbar
  omega

/-- The first `t` passes of stage `j + 1` raise the query cap by `t` and multiply the
rotation count by at most `2 ^ ((j + 2) * t)`. -/
private theorem design_after_passes (S : SchedParams) (hS : SchedSetup S)
    (hSlope : RowPolySlope S.A S.c₀) {j : ℕ} (hj : j + 1 ≤ S.J)
    (F : MLPoly (Fin (stageWidthPred (j + 1) + 1))) (q : ℕ)
    (hDesign : IsDesign F) (hQuery : F.HasQueryCap q)
    (hAnswer : F.HasAnswerCap (S.stageCap (j + 1) 0))
    (hDegree : F.HasTableDegree (S.dbar (j + 1) 0)) (t : ℕ) (ht : t ≤ S.stagePasses (j + 1)) :
    ∃ G : MLPoly (Fin (stageWidthPred (j + 1) + 1)),
      IsDesign G ∧ G.HasQueryCap (q + t) ∧ G.HasAnswerCap (S.stageCap (j + 1) t) ∧
        G.HasTableDegree (S.dbar (j + 1) t) ∧ rot G ≤ rot F * 2 ^ ((j + 1 + 1) * t) := by
  induction t with
  | zero =>
    exact ⟨F, hDesign, by simpa only [add_zero] using hQuery, hAnswer, hDegree,
      by simp only [mul_zero, pow_zero, mul_one, le_refl]⟩
  | succ t ih =>
    let b := S.stageCap (j + 1) t
    let b' := S.stageCap (j + 1) (t + 1)
    let d := S.dbar (j + 1) t
    have hjmem : j + 1 ∈ Icc 1 S.J := mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩
    have ht' : t < S.stagePasses (j + 1) := ht
    obtain ⟨F', hD, hQ, hA, hT, hR⟩ := ih ht'.le
    obtain ⟨_, _, hPassSteps, _, _, _, _⟩ := lem_pass_count S hS
    obtain ⟨_, hDrop, hCap⟩ := hPassSteps (j + 1) hjmem t ht'
    have hLog := (lem_sched_degree S hS (j + 1) hjmem t ht'.le).2
    have hAllowed : S.A * ((b : ℝ) - b') + 3 * Real.logb 2 d + S.c₀ < b := by
      change S.A * ((b : ℝ) - b') + S.M - S.A < b at hCap
      change 3 * Real.logb 2 d + S.c₀ < S.M - S.A at hLog
      linarith only [hCap, hLog]
    have hSlopeMin : 1 ≤ S.A := le_trans (by norm_num) hS.1
    obtain ⟨G, hGD, hGA, hGT, hSets, hGQ⟩ :=
      lem_pass S.A S.c₀ hSlopeMin hS.2.1 hSlope (Fin (stageWidthPred (j + 1) + 1))
        F' b d b' hD hA hT (one_le_dbar S (j + 1) t) hDrop hAllowed
    refine ⟨G, hGD, hGQ (q + t) hQ, hGA, ?_, ?_⟩
    · rw [dbar_succ]
      exact hGT
    · calc
        rot G ≤ (stageWidthPred (j + 1) + 1 + 1) * rot F' :=
          (lem_rotation (stageWidthPred (j + 1)) F' (q + t) hD hQ).2 G hGD hSets
        _ ≤ 2 ^ (j + 1 + 1) * (rot F * 2 ^ ((j + 1 + 1) * t)) := by
          rw [stage_width_pred_add_two]
          exact Nat.mul_le_mul_left _ hR
        _ = rot F * 2 ^ ((j + 1 + 1) * (t + 1)) := by
          rw [Nat.mul_succ, pow_add 2 ((j + 1 + 1) * t) (j + 1 + 1)]
          ac_rfl

/-- The design at the end of stage `j` has the caps and degree of the schedule.
At each lift the factor in the rotation count is at most the final query budget. -/
theorem design_at_stage_end (S : SchedParams) (hS : SchedSetup S)
    (hSlope : RowPolySlope S.A S.c₀) (j : ℕ) (hj : j ≤ S.J) :
    ∃ F : MLPoly (Fin (stageWidthPred j + 1)),
      IsDesign F ∧ F.HasQueryCap (1 + passesThrough S j) ∧ F.HasAnswerCap (S.capEnd j) ∧
        F.HasTableDegree (S.dbarEnd j) ∧
          rot F ≤ queryBudget S ^ j * 2 ^ weightedPassesThrough S j := by
  induction j with
  | zero =>
    let F : MLPoly (Fin 1) := fun _ y => y univ
    obtain ⟨hD, hQ, hA, hT, hTerms⟩ := lem_seed_design (Fin 1) (by simp)
    have hJ : 0 ≠ S.J := Nat.ne_of_lt (one_le_top_stage S hS)
    refine ⟨F, hD, ?_, ?_, hT, ?_⟩
    · change F.HasQueryCap (1 + passesThrough S 0)
      have hQ' : F.HasQueryCap 1 := by simpa only [Fintype.card_fin] using hQ
      simpa [passesThrough] using hQ'
    · change F.HasAnswerCap (S.capEnd 0)
      have hA' : F.HasAnswerCap 0 := hA
      simpa [SchedParams.capEnd, SchedParams.midCap, hJ] using hA'
    · have hRot : rot F = 1 := by
        simp [rot, MLPoly.querySets, show F.terms = {(∅, {univ})} from hTerms]
      change rot F ≤ queryBudget S ^ 0 * 2 ^ weightedPassesThrough S 0
      simp [weightedPassesThrough, hRot]
  | succ j ih =>
    have hj' : j < S.J := hj
    obtain ⟨F, hD, hQ, hA, hT, hR⟩ := ih hj'.le
    let q := 1 + passesThrough S j
    let F₀ : MLPoly (Fin (stageWidthPred (j + 1) + 1)) := lift F
    obtain ⟨hLD, hLQ, hLA, hLT, _⟩ :=
      lem_cycle_lift (stageWidthPred j + 1) F q (S.capEnd j) (S.dbarEnd j) hD hQ hA hT
    have hF₀Answer : F₀.HasAnswerCap (S.stageCap (j + 1) 0) := by
      rw [stage_cap_zero, lift_cap_succ S hj']
      exact hLA
    have hF₀Degree : F₀.HasTableDegree (S.dbar (j + 1) 0) := by
      rw [dbar_zero]
      exact hLT
    obtain ⟨G, hGD, hGQ, hGA, hGT, hGR⟩ :=
      design_after_passes S hS hSlope hj F₀ q hLD hLQ hF₀Answer hF₀Degree
        (S.stagePasses (j + 1)) le_rfl
    refine ⟨G, hGD, ?_, ?_, ?_, ?_⟩
    · rw [passes_through_succ, ← add_assoc]
      exact hGQ
    · rw [← stage_cap_end S j]
      exact hGA
    · rw [← dbar_end S j]
      exact hGT
    · have hBudget : q ≤ queryBudget S := by
        have h := passes_through_le S hj'.le
        rw [passes_through_top S hS] at h
        unfold q queryBudget
        omega
      have hLift : rot F₀ ≤ queryBudget S * rot F :=
        (lem_rotation (stageWidthPred j) F q hD hQ).1.trans
          (Nat.mul_le_mul_right _ (max_le (one_le_query_budget S) hBudget))
      calc
        rot G ≤ rot F₀ * 2 ^ ((j + 1 + 1) * S.stagePasses (j + 1)) := hGR
        _ ≤ (queryBudget S * (queryBudget S ^ j * 2 ^ weightedPassesThrough S j)) *
            2 ^ ((j + 1 + 1) * S.stagePasses (j + 1)) :=
          Nat.mul_le_mul_right _ (hLift.trans (Nat.mul_le_mul_left _ hR))
        _ = queryBudget S ^ (j + 1) * 2 ^ weightedPassesThrough S (j + 1) := by
          rw [weighted_passes_through_succ, pow_succ' (queryBudget S) j, pow_add]
          ac_rfl

/-- Take logarithms of the multiplicative bound on rotation classes. -/
theorem logb_le_of_le_pow_mul_pow {r k j t : ℕ} (hk : 1 ≤ k) (h : r ≤ k ^ j * 2 ^ t) :
    Real.logb 2 r ≤ (j : ℝ) * Real.logb 2 k + t := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hk'
  have hLog : Real.logb 2 r ≤ Real.logb 2 ((k : ℝ) ^ j * 2 ^ t) := by
    by_cases hr : r = 0
    · rw [hr, Nat.cast_zero, Real.logb_zero]
      apply Real.logb_nonneg (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk') (one_le_pow₀ (by norm_num))
    · have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
      apply Real.logb_le_logb_of_le (by norm_num) hr'
      exact_mod_cast h
  rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hLog

end DesignPIR.Lib.ScheduleDesigns
