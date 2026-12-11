import DesignPIR.Lib.Stages.Construction
import DesignPIR.Proofs.lem_seed_design
import DesignPIR.Proofs.lem_cycle_lift
import DesignPIR.Proofs.lem_pass
import DesignPIR.Proofs.thm_row_poly

/-! Proof of `thm:stages`. -/

namespace DesignPIR

open Finset Lib.Stages

theorem thm_stages : Statements.thm_stages := by
  intro j
  refine ⟨?_, stage_table_degree_lt j⟩
  induction j with
  | zero =>
    let F : MLPoly (Fin 1) := fun _ y => y univ
    obtain ⟨hD, hQ, hA, hT, _⟩ := lem_seed_design (Fin 1) (by simp)
    refine ⟨F, hD, ?_, fun a ha => (hA a ha).trans (Nat.zero_le _), hT⟩
    simpa only [Fintype.card_fin] using hQ
  | succ j ih =>
    obtain ⟨F, hD, hQ, hA, hT⟩ := ih
    rw [← stage_width_succ j]
    obtain ⟨hD', hQ', hA', hT', _⟩ := lem_cycle_lift _ F _ _ _ hD hQ hA hT
    exact finish_stage lem_pass (row_poly_slope_twenty_four thm_row_poly) j
      (lift F) hD' hQ' hA' hT'

end DesignPIR
