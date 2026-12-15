import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Lib.TreeParts.SubtreeSeed
import DesignPIR.Proofs.prop_fork
import DesignPIR.Lib.Legacy.Proofs.thm_design_to_pir_2

namespace DesignPIR

theorem lem_subtree_scheme : Statements.lem_subtree_scheme := by
  classical
  intro r L hL i T hT hHeight DB I _ _ D hD hWidth Alphabet ξ
  obtain ⟨P, hCorrect, hPrivate, hLinear, hLeaf, hSeed⟩ :=
    Lib.TreeScheme.lem_subtree_scheme Legacy.thm_design_to_pir_2 prop_fork L hL T i hT hHeight D hD hWidth ξ
  rw [Lib.TreeParts.subtreeSeedBits_eq L i (Fintype.card I) T i.val (le_refl _)] at hSeed
  exact ⟨P, hCorrect, hPrivate, hLinear, hSeed, hLeaf⟩

end DesignPIR
