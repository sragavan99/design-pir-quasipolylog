import DesignPIR.Lib.RMain.NoPrep
import DesignPIR.Lib.RTimingFacts.TwoOrder
import DesignPIR.Lib.RTimingFacts.TwoUniqueness
import DesignPIR.Proofs.lem_client_time_1
import DesignPIR.Proofs.lem_depir_no_prep_time
import DesignPIR.Proofs.lem_depir_no_prep_t_time
import DesignPIR.Proofs.thm_depir_t

namespace DesignPIR

open Lib.RMain Lib.RTimingFacts Lib.RTwoTime

theorem cor_depir_no_prep : Statements.cor_depir_no_prep :=
  cor_depir_no_prep_of_party_bounds commonTwoScheme_followsCanonicalTwo
    followsCanonicalTwo_toPIRScheme_eq twoClientBounds twoDirectBounds thm_depir_t
    timedCanonicalTree tree_direct_programs_gap

end DesignPIR
