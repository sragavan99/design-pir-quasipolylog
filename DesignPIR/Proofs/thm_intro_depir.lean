import DesignPIR.Lib.TwoMain.Intro
import DesignPIR.Proofs.thm_depir_two

namespace DesignPIR

theorem thm_intro_depir : Statements.thm_intro_depir :=
  Lib.TwoMain.thm_intro_depir_of_thm_depir_two thm_depir_two

end DesignPIR
