import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.SplitArithmetic

namespace DesignPIR

theorem lem_split_arith : Statements.lem_split_arith := by
  intro U hU
  obtain ⟨hpos, hlt, hdecay, hallow, hlayers⟩ := Lib.RowPoly.split_parameters hU
  change 1 ≤ splitCount U hU at hpos
  change splitCount U hU < U at hlt
  change ((splitCount U hU - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ ((U - 1 : ℕ) : ℝ) at hdecay
  change splitAllowance U hU < U at hallow
  change (splitWidth U hU + splitAllowance U hU) + splitWidth U hU - 1 ≤
    splitCount U hU - splitAllowance U hU at hlayers
  have hwidth : 1 ≤ splitWidth U hU := by unfold splitWidth; omega
  have hweighted : 3 * splitCount U hU ≥ 2 * U + 2 * splitAllowance U hU - 1 := by
    unfold splitWidth at hlayers hwidth
    omega
  exact ⟨hpos, by omega, hwidth, (le_div_iff₀ (by positivity)).mpr hdecay,
    hallow, hweighted, hlayers, by omega⟩

end DesignPIR
