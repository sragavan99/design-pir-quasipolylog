import DesignPIR.Lib.Legacy.Proofs.lem_tower
import DesignPIR.Lib.Legacy.Proofs.lem_stage_expansion
import DesignPIR.Lib.Legacy.Proofs.lem_two_children
import DesignPIR.Lib.TruncStagesAlt.Construction

namespace DesignPIR.Legacy

open DesignPIR.Lib.TruncStagesAlt

theorem prop_truncation : Legacy.Statements.prop_truncation := by
  refine ⟨?_, ?_⟩
  · intro ξ hξ j jStar hs hj
    obtain ⟨labels, construction, hv, hn⟩ :=
      truncationConstruction_exists Legacy.lem_stage_expansion Legacy.lem_two_children ξ hξ hs hj
    refine ⟨labels, construction, hv, hn, fun ψ => ?_⟩
    obtain ⟨data, hm⟩ := truncationData_exists_of_construction construction ψ
    exact ⟨data, truncationConstruction_valid_data Legacy.lem_tower Legacy.lem_two_children hs hj
      construction hv ψ data hm, hm⟩
  · intro j jStar hs hj labels construction hv ψ data hm
    exact truncationConstruction_valid_data Legacy.lem_tower Legacy.lem_two_children hs hj construction hv ψ data hm

end DesignPIR.Legacy
