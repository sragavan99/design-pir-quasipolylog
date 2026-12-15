import DesignPIR.Statements.Codes
import DesignPIR.Lib.Legacy.Statements.Codes
import DesignPIR.Lib.Compilers.Smooth

namespace DesignPIR

theorem lem_smooth_code_compile : Statements.lem_smooth_code_compile := by
  intro n s P hn hs hP hpriv hLin hXor
  dsimp only
  exact ⟨Lib.Compilers.smooth_code_of_private P _ hs hP hpriv hLin hXor,
    fun _ answer => Lib.Compilers.smooth_code_of_uniform P _ hs hP hLin hXor answer⟩

end DesignPIR
