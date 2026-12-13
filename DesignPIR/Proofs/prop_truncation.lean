import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.lem_stage_expansion
import DesignPIR.Proofs.lem_two_children
import DesignPIR.Lib.TruncStagesAlt.Construction

namespace DesignPIR

open Lib.TruncStagesAlt

theorem prop_truncation : Statements.prop_truncation := by
  refine ⟨?_, ?_⟩
  · intro ξ hξ j jStar hs hj
    obtain ⟨labels, construction, hv, hn⟩ :=
      truncationConstruction_exists lem_stage_expansion lem_two_children ξ hξ hs hj
    refine ⟨labels, construction, hv, hn, fun ψ => ?_⟩
    obtain ⟨data, hm⟩ := truncationData_exists_of_construction construction ψ
    exact ⟨data, truncationConstruction_valid_data lem_tower lem_two_children hs hj
      construction hv ψ data hm, hm⟩
  · intro j jStar hs hj labels construction hv ψ data hm
    exact truncationConstruction_valid_data lem_tower lem_two_children hs hj construction hv ψ data hm

end DesignPIR
