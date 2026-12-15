import DesignPIR.Statements.Designs
import DesignPIR.Lib.RDesign.Binary

namespace DesignPIR

open Lib.DesignToPir in
theorem thm_design_to_pir : Statements.thm_design_to_pir := by
  intro w F hF U A hU hA n hn
  obtain ⟨record⟩ : Nonempty (Fin n ↪ Bits w) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_fin, Fintype.card_pi_const, ZMod.card] using hn)
  exact ⟨scheme F U A record, scheme_correct F hF U A hU hA record, scheme_tPrivate F U A record,
    scheme_linearAnswers F U A record, scheme_linearReconstruction F U A record,
    fun _ => ⟨rfl, rfl⟩, record, Lib.RDesign.binary_scheme_maps F U A record⟩

end DesignPIR
