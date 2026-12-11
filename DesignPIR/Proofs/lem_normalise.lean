import DesignPIR.Statements.DesignsMore
import DesignPIR.Lib.LiftedSqrt.Normalise

/-! Proof of `lem:normalise` (paper, “Designs and the difference operator”). -/

namespace DesignPIR

open Lib.LiftedSqrt

theorem lem_normalise : Statements.lem_normalise := by
  refine ⟨?_, ?_⟩
  · intro X _ _ F hF
    exact isDesign_sum_covering_terms F hF
  · intro X _ _ a s M _ hM _ y
    exact sum_sieved_terms a s M hM y

end DesignPIR
