import DesignPIR.Lib.PassCount.Tail
import DesignPIR.Proofs.lem_cap_steps

/-! Proof of `lem:pass-count` (paper, “A schedule for any slope”). -/

namespace DesignPIR

open Finset Lib.PassCount

theorem lem_pass_count : Statements.lem_pass_count := by
  intro S hS
  refine ⟨fun j _ => intermediate_loop_terminates lem_cap_steps hS j,
    final_loop_terminates lem_cap_steps hS, ?_,
    fun _ hj => capEnd_le_of_lt lem_cap_steps hS hj, capEnd_le lem_cap_steps hS,
    fun _ hj => intermediate_count_lt lem_cap_steps hS hj, final_count_lt lem_cap_steps hS⟩
  intro j hj k hk
  exact stageCap_drop lem_cap_steps hS (mem_Icc.mp hj).1 hk

end DesignPIR
