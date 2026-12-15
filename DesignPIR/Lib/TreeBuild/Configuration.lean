import DesignPIR.Lib.TreeBuild.Tasks
import DesignPIR.Lib.TwoBuild.Address
import DesignPIR.Lib.TwoBuild.Summary
import DesignPIR.Lib.Summaries.TraceInjective
import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation

/-! Fix the node, path and summary layouts used by the tree construction. -/

namespace DesignPIR.Lib.TreeBuild

/-- The trace chosen for a stage uses the common interpolation nodes and computes its data. -/
structure CertifiedStage (j jStar : ℕ) where
  truncation : DepirStageData j jStar
  trace : TruncationConstruction truncation.labels
  trace_valid : trace.Valid
  trace_nodes : trace.UsesNodes Summaries.canonicalNodeChoice
  trace_matches : trace.MatchesData truncation.data (stageProjection j)

/-- Take the canonical-node specialization of the truncation construction. Labels are
indexed by their path codes in memory, independently of their finite enumeration. -/
noncomputable def certifiedStage (trunc : Legacy.Statements.prop_truncation) {jStar j : ℕ}
    (hStar : 1 ≤ jStar) (hj : jStar < j) : CertifiedStage j jStar :=
  Classical.choice (show Nonempty (CertifiedStage j jStar) from by
    obtain ⟨labels, trace, hValid, hNodes, hData⟩ :=
      trunc.1 Summaries.canonicalNodeChoice Summaries.canonicalNodeChoice_valid j jStar hStar hj
    obtain ⟨data, hData, hMatch⟩ := hData (stageProjection j)
    exact ⟨⟨⟨labels, data, hData, trace, hValid, hMatch⟩, trace, hValid, hNodes, hMatch⟩⟩)

/-- Use the same ordered block summaries and padded path addresses at every level. -/
noncomputable def configuration (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hStar : 1 ≤ jStar) : Configuration jStar where
  cutoff_pos := hStar
  tower_valid := tower
  stage _ hj := (certifiedStage trunc hStar hj).truncation
  summaryLayout := fun {Alphabet} _ {m} letter =>
    let hCard : Fintype.card Alphabet = 2 ^ m :=
      (Fintype.card_congr letter).trans (Fintype.card_fin _)
    TwoBuild.summaryLayout jStar (letter.trans (finCongr hCard.symm))
      (hCard.symm ▸ Nat.one_le_two_pow)
  pairCoord := fun {_} _ {m _j} hj letter =>
    let stage := certifiedStage trunc hStar hj
    TwoBuild.pairAddress stage.trace hStar stage.truncation.valid.labels_valid
      (Summaries.pathCode_injective stage.trace hj stage.trace_nodes) m letter.toEmbedding

end DesignPIR.Lib.TreeBuild
