import DesignPIR.Lib.ScheduleDesigns.Construction

/-! Proof of `lem:schedule-designs` (paper, “A schedule for any slope”). -/

namespace DesignPIR

open Lib.ScheduleDesigns

theorem lem_schedule_designs : Statements.lem_schedule_designs := by
  intro S hS hSlope
  have h := design_at_stage_end S hS hSlope S.J le_rfl
  rw [stage_width_pred_eq] at h
  obtain ⟨G, hDesign, hQuery, hAnswer, _, hRot⟩ := h
  refine ⟨G, hDesign, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, hFinalCap, _, _⟩ := lem_pass_count S hS
    exact fun a ha => (hAnswer a ha).trans hFinalCap
  · simpa only [passes_through_top S hS, ← add_assoc] using hQuery
  · have hLog := logb_le_of_le_pow_mul_pow (one_le_query_budget S) hRot
    rw [weighted_passes_through_top S hS] at hLog
    push_cast at hLog
    simpa only [queryBudget, add_assoc] using hLog

end DesignPIR
