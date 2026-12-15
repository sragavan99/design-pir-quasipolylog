import DesignPIR.Statements.Designs
import DesignPIR.Lib.Legacy.Statements.Designs
import DesignPIR.Lib.CycleLift.Difference
import DesignPIR.Lib.CycleLift.Terms

/-! Proof of `lem:cycle-lift` (paper, “The seed design and the cycle lift”). -/

namespace DesignPIR

open Lib.CycleLift

theorem lem_cycle_lift : Statements.lem_cycle_lift := by
  intro w F k T d hF hk hT hd
  exact ⟨isDesign_lift F hF, hasQueryCap_lift F hk, hasAnswerCap_lift F hT,
    hasTableDegree_lift F hd, mem_terms_lift F, card_entries_union F⟩

end DesignPIR
