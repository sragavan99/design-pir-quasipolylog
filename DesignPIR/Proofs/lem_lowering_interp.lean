import DesignPIR.Lib.EveryChoice.Lowering
import DesignPIR.Lib.TruncInterp.LoweringStep
import DesignPIR.Proofs.lem_gap_one
import DesignPIR.Proofs.lem_tower

namespace DesignPIR

open Lib.TruncInterp

theorem lem_lowering_interp : Statements.lem_lowering_interp := by
  apply Lib.EveryChoice.lem_lowering_interp_iff_part1.mpr
  intro j ℓ hj hlo hhi nodes hnodes
  refine ⟨loweringData nodes, rfl, ?_, loweringData_followsFormula nodes⟩
  refine ⟨hnodes, ?_, lowering_bound_le hj, ?_,
    lowering_data_expansion lem_gap_one lem_tower j ℓ hlo hhi nodes hnodes⟩
  · exact hnodes.trans_le (lowering_nodes_card_le hj hhi)
  · intro a _ b _ s _ x u
    exact loweringEntryMap_dependsOn a s (x : StageField j) u

end DesignPIR
