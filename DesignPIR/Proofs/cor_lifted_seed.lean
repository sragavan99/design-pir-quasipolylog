import DesignPIR.Statements.DesignsMore
import DesignPIR.Lib.LiftedSqrt.Iteration
import DesignPIR.Proofs.lem_seed_design
import DesignPIR.Proofs.lem_cycle_lift

/-! Proof of `cor:lifted-seed` (paper, “The seed design and the cycle lift”). -/

namespace DesignPIR

open Finset Lib.LiftedSqrt

theorem cor_lifted_seed : Statements.cor_lifted_seed := by
  intro k ℓ hk
  have hs := lem_seed_design (Fin k) (by simpa using hk)
  refine iteratedLift_properties (fun _ y => y univ) ⟨hs.1, ?_, hs.2.2.1, hs.2.2.2.1⟩ ?_ ℓ
  · simpa using hs.2.1
  · intro w G t d hG hq ha hd
    obtain ⟨hG', hq', ha', hd', _⟩ := lem_cycle_lift w G k t d hG hq ha hd
    exact ⟨hG', hq', ha', hd'⟩

end DesignPIR
