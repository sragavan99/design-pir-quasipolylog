import DesignPIR.Statements.BlockSummary
import DesignPIR.Lib.Legacy.Statements.BlockSummary
import DesignPIR.Lib.Block.Tabulation

namespace DesignPIR.Legacy

open DesignPIR.Lib.Block

theorem lem_tabulated_answer : Legacy.Statements.lem_tabulated_answer := by
  intro j jStar _ _ Alphabet _ _ hq labels data h S hS ξ
  refine ⟨fun Y c => designAnswer_eq_sum_tabulated h S hS ξ Y c,
    card_tabulationPair_le h.labels_valid (by omega), ?_⟩
  simp [← pow_mul, Nat.mul_comm]

end DesignPIR.Legacy
