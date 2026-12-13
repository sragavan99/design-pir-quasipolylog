import DesignPIR.Lib.TwoServers.TabulateOrder

/-! # Factor evaluations on compatible tuples suffice for region tabulation -/

namespace DesignPIR.Lib.TwoServers

/-- Factor entries can be arbitrary at inconsistent letters. Every nonzero input array
entry comes from a record that agrees with the shared word at each overlapping position. -/
theorem tabulate_result_high_eq_of_consistent_block {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] {J jStar q : ℕ} {labels : TruncationLabels J jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth J) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q)
    (factors : Fin (truncationBlocks J jStar) →
      Bits (2 ^ summaryLength jStar (Fintype.card Alphabet) * q))
    (heval : ∀ ν h σ, wordConsistent ((labels.path p.1).terminalEmbedding (Fin.rev ν)) p.2 σ →
      factors ν (finProdFinEquiv (TwoBuild.bitCode h, letter σ)) = (S p (Fin.rev ν)).evaluate h σ)
    (h : Fin (truncationBlocks J jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) :
    tabulateResult ((regionTablesHigh S p ξ letter).1, factors) (highSummaryIndex h) =
      tabulatedDatabase S ξ (p, h) := by
  classical
  rw [← tabulate_result_high_eq_tabulated_database S p ξ letter h]
  unfold tabulateResult
  apply Finset.sum_congr rfl
  intro σ _
  let words := fun ν => letter.symm (σ (Fin.rev ν))
  have ha : (regionTablesHigh S p ξ letter).1 (finFunctionFinEquiv σ) = TreeServers.fiberArray p ξ words := by
    simp [regionTablesHigh_array, words]
  dsimp only
  by_cases hrec : ∃ z : Fin (lagrangeWidth J) → Alphabet,
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧
        TreeServers.terminalRecord (labels.path p.1) z = words
  · obtain ⟨z, hz, hwords⟩ := hrec
    congr 1
    apply Finset.prod_congr rfl
    intro ν _
    let summary := finFunctionFinEquiv.symm (Fin.cast (pow_mul 2 _ _) (highSummaryIndex h)) ν
    let word := letter.symm (σ ν)
    have hs : TwoBuild.bitCode (TwoBuild.bitCode.symm summary) = summary := TwoBuild.bitCode.apply_symm_apply _
    have hw : letter word = σ ν := letter.apply_symm_apply _
    have hc : wordConsistent ((labels.path p.1).terminalEmbedding (Fin.rev ν)) p.2 word := by
      intro j hj
      have hcoord := congrFun (congrFun hwords (Fin.rev ν)) j
      change z (((labels.path p.1).terminalEmbedding (Fin.rev ν)) j) =
        letter.symm (σ (Fin.rev (Fin.rev ν))) j at hcoord
      rw [Fin.rev_rev] at hcoord
      exact hcoord.symm.trans (congrFun hz ⟨_, hj⟩)
    change factors ν (finProdFinEquiv (summary, σ ν)) =
      (regionTablesHigh S p ξ letter).2 ν (finProdFinEquiv (summary, σ ν))
    rw [← hs, ← hw, heval ν _ _ hc, regionTablesHigh_block]
  · rw [ha, TreeServers.fiber_array_eq_zero_of_no_record p ξ words hrec]
    simp only [zero_mul]

end DesignPIR.Lib.TwoServers
