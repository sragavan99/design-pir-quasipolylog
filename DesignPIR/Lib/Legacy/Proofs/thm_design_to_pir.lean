import DesignPIR.Lib.DesignToPir.Scheme
import DesignPIR.Statements.Designs
import DesignPIR.Lib.Legacy.Statements.Designs

/-! Proof of the binary PIR case of `thm:design-to-pir` (paper, “The scheme of a design”). -/

namespace DesignPIR.Legacy

theorem thm_design_to_pir : Legacy.Statements.thm_design_to_pir := by
  intro w F hF U A hU hA n hn
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Bits w) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_fin, Fintype.card_pi_const, ZMod.card] using hn)
  open Lib.DesignToPir in
  exact ⟨scheme F U A e, scheme_correct F hF U A hU hA e, scheme_tPrivate F U A e,
    scheme_linearAnswers F U A e, scheme_linearReconstruction F U A e, fun _ => ⟨rfl, rfl⟩⟩

end DesignPIR.Legacy
