import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Lib.TreeParts.RepeatOrdering

namespace DesignPIR

open Lib.TreeParts in
theorem lem_rep_ordering : Statements.lem_rep_ordering := by
  classical
  intro w F U A d _ _ hU _ hne hdeg φ
  refine ⟨fun a y => sum_repeatedEntryCoefficient F U hU hne hdeg a y, ?_⟩
  intro Alphabet _ c
  refine ⟨repeatArray F U A hU hne hdeg c, ?_, designAnswer_eq_product F U A hU hne hdeg c⟩
  intro ξ g
  simp only [repeatArray, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter]
  rfl

end DesignPIR
