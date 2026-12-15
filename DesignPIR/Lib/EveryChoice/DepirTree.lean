import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree

/-! The storage clause of `lem:depir-tree`'s second part, at one leaf: the range of `storedCoord`
has the paper's size, and every stored string is zero outside it. -/

namespace DesignPIR.Lib.EveryChoice

open DesignPIR DesignPIR.Statements Finset

/-- R4 at one leaf: the range of `storedCoord` is a set of exactly
`|I| * |pairs| * 2^(d * μ)` positions outside which every stored string is zero. -/
theorem leaf_storage_support {DB Alphabet X I O : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    [Fintype X] [DecidableEq X] [Fintype I] [Fintype O] {D e j jStar : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (summaries : BlockSummaryFamily Alphabet labels)
    (answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) →
      (O × MaskCoordinate X e j → F2))
    (server : DepirStoredServer DB) (gates : ℕ)
    (queryCoord : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin server.queryLength)
    (answerCoord : (O × MaskCoordinate X e j) ≃ Fin server.answerLength)
    (h : task.tabulatesMaskedAnswer hD diamond hLabels summaries answer server gates
      queryCoord answerCoord) :
    ∃ S : Finset (Fin server.storedLength),
      S.card = Fintype.card I * Fintype.card (TabulationPair Alphabet labels) *
        2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)) ∧
      ∀ db i, i ∉ S → server.prep db i = 0 := by
  classical
  obtain ⟨-, storedCoord, -, -, -, hzero, -⟩ := h
  refine ⟨univ.map storedCoord, ?_, fun db i hi => hzero db i ?_⟩
  · rw [card_map, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    simp only [Bits, Fintype.card_fun, Fintype.card_fin]
    rw [show Fintype.card F2 = 2 from rfl, ← pow_mul, mul_comm (summaryLength _ _), mul_assoc]
  · rintro ⟨a, rfl⟩
    exact hi (mem_map_of_mem _ (mem_univ a))

end DesignPIR.Lib.EveryChoice
