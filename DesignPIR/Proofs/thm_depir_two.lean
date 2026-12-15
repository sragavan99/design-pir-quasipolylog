import DesignPIR.Lib.RMain.Two
import DesignPIR.Lib.RTimingFacts.TwoOrder
import DesignPIR.Lib.RTwoTime.Client
import DesignPIR.Lib.RTwoTime.Lengths
import DesignPIR.Lib.RTwoTime.Online
import DesignPIR.Lib.RTwoTime.Prep

namespace DesignPIR

open Lib.RMain Lib.RTimingFacts Lib.RTwoTime

theorem thm_depir_two : Statements.thm_depir_two := by
  refine thm_depir_two_of_party_bounds commonTwoScheme_followsCanonicalTwo
    twoClientBounds twoPrepBounds twoOnlineBounds (fun jStar hStar => ?_)
  obtain ⟨Kaddr, hLengths⟩ := commonLengthsWithin_on_scheme jStar hStar
  exact ⟨Kaddr, 16, commonLengthsProgram jStar, hLengths⟩

end DesignPIR
