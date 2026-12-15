import DesignPIR.Statements.Cds
import DesignPIR.Lib.Legacy.Statements.Cds
import DesignPIR.Lib.CdsIndex.TwoParty
import DesignPIR.Proofs.lem_shift_identity

namespace DesignPIR.Legacy

theorem thm_cds_2party : Legacy.Statements.thm_cds_2party := by
  classical
  intro w hw F U A hF hU hA Alphabet _ hq
  have : Nonempty Alphabet := Fintype.card_pos_iff.mp (zero_lt_two.trans_le hq)
  exact Lib.CdsIndex.exists_protocol hw F fun db Y σ i =>
    (lem_shift_identity w F hF Alphabet U A hU hA db Y σ).2 i

end DesignPIR.Legacy
