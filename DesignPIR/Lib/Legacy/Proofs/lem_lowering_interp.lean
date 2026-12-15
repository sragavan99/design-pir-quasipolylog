import DesignPIR.Lib.EveryChoice.Lowering
import DesignPIR.Lib.TruncInterp.LoweringStep
import DesignPIR.Lib.Legacy.Proofs.lem_gap_one
import DesignPIR.Lib.Legacy.Proofs.lem_tower

namespace DesignPIR.Legacy

open DesignPIR.Lib.TruncInterp

theorem lem_lowering_interp : Legacy.Statements.lem_lowering_interp := by
  apply Lib.EveryChoice.lem_lowering_interp_iff_part1.mpr
  intro j ℓ hj hlo hhi nodes hnodes
  refine ⟨loweringData nodes, rfl, ?_, loweringData_followsFormula nodes⟩
  refine ⟨hnodes, ?_, lowering_bound_le hj, ?_,
    lowering_data_expansion Legacy.lem_gap_one Legacy.lem_tower j ℓ hlo hhi nodes hnodes⟩
  · exact hnodes.trans_le (lowering_nodes_card_le hj hhi)
  · intro a _ b _ s _ x u
    exact loweringEntryMap_dependsOn a s (x : StageField j) u

end DesignPIR.Legacy
