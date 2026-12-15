import DesignPIR.Lib.Lagrange.Coefficients
import DesignPIR.Lib.Lagrange.Lift
import DesignPIR.Lib.RTower.Lowering
import DesignPIR.Proofs.lem_cycle_lift
import DesignPIR.Proofs.lem_gap_one
import DesignPIR.Proofs.lem_seed_design

/-! Proof of the Lagrange tower invariant (`lem:tower`). -/

namespace DesignPIR

open Finset DesignPIR.Lib.Lagrange DesignPIR.Lib.RTower

theorem lem_tower : Statements.lem_tower := by
  intro choices j
  induction j with
  | zero =>
    dsimp only
    have hw : Fintype.card (Fin (lagrangeWidth 0)) = 1 := by decide
    obtain ⟨hd, hq, ha, _, hterms⟩ :=
      lem_seed_design (Fin (lagrangeWidth 0)) (by rw [hw])
    rw [hw] at hq
    refine ⟨hd, hq, ha, ?_, by omega, answer_coefficient_eq_sum _⟩
    intro m hm
    change m ∈ MLPoly.terms (fun _ y => y (univ : Finset (Fin (lagrangeWidth 0)))) at hm
    rw [hterms] at hm
    obtain rfl := mem_singleton.mp hm
    refine ⟨card_singleton _, ?_⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    refine ⟨⟨0, by decide⟩, hu, mem_univ _, notMem_empty _, ?_⟩
    intro v hv hvne
    exact (hvne (mem_singleton.mp hv)).elim
  | succ j ih =>
    obtain ⟨hd, hq, ha, hm, _, _⟩ := ih
    let F := lagrangeTowerWith choices j
    let G := rename (lagrangeLiftPosition j) (lift F)
    obtain ⟨hd', hq', ha', hm'⟩ := properties_cycle_lift lem_cycle_lift F hd hq ha hm
    obtain ⟨hdG, hqG, haG, hmG⟩ :=
      properties_rename_equiv (lagrangeLiftPosition j) (lift F) hd' hq' ha' hm'
    have hprefix (steps : ℕ) (hsteps : steps ≤ j) :=
      properties_apply_lagrange_lowerings lem_gap_one choices G hdG hqG haG hmG steps hsteps
    obtain ⟨hdH, hqH, haH, hmH⟩ := hprefix j le_rfl
    have hcap : lagrangeQueryCap j + j = lagrangeQueryCap (j + 1) := by
      unfold lagrangeQueryCap
      rw [Nat.choose_succ_succ j 1, Nat.choose_one_right]
      change 1 + j.choose 2 + j = 1 + (j + j.choose 2)
      omega
    have hanswer : 2 * j + 1 - j = j + 1 := by omega
    rw [hcap] at hqH
    rw [hanswer] at haH
    refine ⟨hdH, hqH, haH, hmH, ?_, answer_coefficient_eq_sum _⟩
    intro _ steps hsteps
    exact (hprefix steps (by omega)).2.2.2

end DesignPIR
