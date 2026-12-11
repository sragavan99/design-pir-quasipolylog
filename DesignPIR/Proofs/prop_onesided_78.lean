import DesignPIR.Statements.MultiServer
import DesignPIR.Lib.LoglogServers.CentreCancellation

namespace DesignPIR

open Lib.LoglogServers

theorem prop_onesided_78 : Statements.prop_onesided_78 := by
  intro h w hh hw
  let pivot : Fin w := ⟨0, by omega⟩
  exact onesided_of_centre_shift (by omega) hh pivot
    (fun c hp hc => exists_centre_shift pivot c hp hc hh hw)

end DesignPIR
