import DesignPIR.Lib.RTimingFacts.TreeCoordinates

/-! Transport legacy leaf tables to the high-first summary layout of the timed tree. -/

namespace DesignPIR.Lib.RTimingFacts

/-- Reorder the stored bits and transport the answer's reads through the same equivalence. -/
def reorderLeafServer {DB : Type} (S : DepirStoredServer DB)
    (coord : Equiv.Perm (Fin S.storedLength)) : DepirStoredServer DB :=
  { S with
    prep := fun db => S.prep db ∘ coord
    answer := fun stored => S.answer (stored ∘ coord.symm) }

theorem reverseRegionOffsets_leafAddress {Alphabet X I O : Type} [Fintype Alphabet]
    {j jStar e q a c : ℕ} {stage : DepirStageData j jStar}
    (layout : TreeBuild.LeafLayout Alphabet X I O e q a c stage)
    (κ : I) (p : TabulationPair Alphabet stage.labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) :
    (reverseRegionOffsets c (truncationBlocks j jStar) (summaryLength jStar (Fintype.card Alphabet))).symm
      (TreeBuild.leafAddress layout (κ, p, h)) =
      TreeBuild.leafAddress layout (κ, p, h ∘ Fin.rev) := by
  apply (Equiv.symm_apply_eq _).mpr
  simp only [reverseRegionOffsets, reverseSummaryOffset, TreeBuild.leafAddress_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  congr 2
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  apply congrArg TreeBuild.leafSummaryTupleCode
  funext i
  change h i = h (Fin.rev (Fin.rev i))
  rw [Fin.rev_rev]

variable {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j)
    (hStar : 1 ≤ jStar) (hj : jStar < j)

abbrev taskLeafPermutation :
    Equiv.Perm (Fin (u.leaf (treeConfiguration hStar) hj).storedLength) :=
  reverseRegionOffsets (depirLevelBounds J jStar (level + 1)).componentCount
    (truncationBlocks j jStar) (summaryLength jStar (Fintype.card u.Alphabet))

/-- The parent's legacy leaf with the first terminal summary at the high end of its region. -/
noncomputable def taskLeaf : DepirStoredServer (Bits n) :=
  reorderLeafServer (u.leaf (treeConfiguration hStar) hj) (taskLeafPermutation u hStar hj)

open Classical in
theorem taskLeaf_tabulation :
    (taskOrder u).TabulatesLeaf (timingTruncation hStar hj) u.task u.arity_le u.diamond
      (u.summaries (treeConfiguration hStar) hj) u.queryCoord u.answerCoord
      (taskLeaf u hStar hj) rfl rfl := by
  let stage := (timingTruncation hStar hj).truncation
  let c := (depirLevelBounds J jStar (level + 1)).componentCount
  let d := truncationBlocks j jStar
  let μ := summaryLength jStar (Fintype.card u.Alphabet)
  let layout : TreeBuild.LeafLayout u.Alphabet u.X u.I u.O (TreeBuild.selectorDegree jStar level)
      (TreeBuild.targetLength J jStar (level + 1)) (TreeBuild.outputCount J jStar (level + 1))
      c stage :=
    u.leafLayout (treeConfiguration hStar) hj
  let summaries : BlockSummaryFamily u.Alphabet stage.labels := u.summaries (treeConfiguration hStar) hj
  let coord := reverseRegionOffsets c d μ
  let address := (TreeBuild.leafAddress layout).trans coord.symm.toEmbedding
  refine ⟨?_, address, ?_, ?_, ?_, ?_⟩
  · rw [← child_taskOrder u hStar hj]
    rfl
  · rintro κ ⟨p, h⟩
    change (coord.symm (TreeBuild.leafAddress layout (κ, p, h))).val =
      timingTabulationIndex (((taskOrder u).child (timingTruncation hStar hj)
        u.queryCoord u.answerCoord).component (κ, p)) h
    have hAddr := congrArg Fin.val (reverseRegionOffsets_leafAddress layout κ p h)
    rw [hAddr, TreeBuild.leafAddress_val, TreeBuild.leafSummaryTupleCode_val]
    unfold timingTabulationIndex timingSummaryOffset
    rw [← childComponentCoord_timingChildRegion u hStar hj (κ, p)]
    rfl
  · intro db κ A
    change TreeBuild.leafPrep u.task u.arity_le u.diamond stage summaries layout db
      (coord (coord.symm (TreeBuild.leafAddress layout (κ, A)))) = _
    rw [Equiv.apply_symm_apply]
    exact TreeBuild.leafPrep_apply u.task u.arity_le u.diamond stage summaries layout db κ A
  · intro db i hi
    exact TreeBuild.leafPrep_eq_zero u.task u.arity_le u.diamond stage summaries layout db
      (i := coord i) (fun ⟨pos, hpos⟩ => hi ⟨pos, (Equiv.symm_apply_eq coord).2 hpos⟩)
  · intro stored query o s
    exact TreeBuild.leafAnswer_apply u.task u.arity_le u.diamond stage summaries
      layout (stored ∘ coord.symm) query o s

theorem taskLeaf_eq_reorderLeafServer {c d μ : ℕ}
    (hc : c = (depirLevelBounds J jStar (level + 1)).componentCount)
    (hd : d = truncationBlocks j jStar)
    (hμ : μ = summaryLength jStar (Fintype.card u.Alphabet))
    (hLen : (u.leaf (treeConfiguration hStar) hj).storedLength = c * 2 ^ (d * μ)) :
    taskLeaf u hStar hj =
      reorderLeafServer (u.leaf (treeConfiguration hStar) hj)
        ((finCongr hLen).trans ((reverseRegionOffsets c d μ).trans (finCongr hLen.symm))) := by
  subst c d μ
  rfl

end DesignPIR.Lib.RTimingFacts
