import DesignPIR.Lib.TwoBuild.Address
import DesignPIR.Lib.TwoBuild.Storage
import DesignPIR.Lib.TwoBuild.Summary

/-! # The two-server scheme with the fixed choices of “Running times” -/

namespace DesignPIR.Lib.TwoBuild

open Summaries

/-- A truncation into all valid traces of the stage data for the specified node sets,
with the factors evaluated from those traces and the standard top projection. -/
structure Truncation (j jStar : ℕ) where
  labels : TruncationLabels j jStar
  construction : TruncationConstruction labels
  valid : construction.Valid
  usesNodes : construction.UsesNodes canonicalNodeChoice
  data : TruncationData labels
  matchesData : construction.MatchesData data (stageProjection j)
  dataValid : data.Valid (stageProjection j)

/-- Interpret the canonical trace data via the existing every-choice truncation theorem.
The ordering of the trace witnesses is immaterial to the numeric address, which uses
the trace's code. -/
noncomputable def canonicalTruncation (truncation : Legacy.Statements.prop_truncation)
    {j jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < j) : Truncation j jStar :=
  Classical.choice (by
    obtain ⟨labels, construction, hv, hn, hex⟩ :=
      truncation.1 canonicalNodeChoice canonicalNodeChoice_valid j jStar hjStar hj
    obtain ⟨data, hd, hm⟩ := hex (stageProjection j)
    exact ⟨⟨labels, construction, hv, hn, data, hm, hd⟩⟩)

/-- The summary of each pair and terminal block in the fixed field-coordinate layout. -/
noncomputable def summaries {j jStar : ℕ} (T : Truncation j jStar) :
    BlockSummaryFamily F2 T.labels :=
  Block.summaryFamily T.data (binarySummaryLayout jStar)

theorem summaries_hasEntryLayout {j jStar : ℕ} (T : Truncation j jStar) :
    (summaries T).HasEntryLayout T.data :=
  Block.summaryFamily_hasEntryLayout T.dataValid (binarySummaryLayout jStar)

theorem summaries_valid (block : Legacy.Statements.lem_block_summary) {j jStar : ℕ}
    (hjStar : 1 ≤ jStar) (hj : jStar < j) (T : Truncation j jStar) :
    (summaries T).Valid T.data :=
  (block j jStar hjStar hj F2 (by simp) T.labels T.data T.dataValid).2 (summaries T)
    (summaries_hasEntryLayout T)

/-- Numeric addresses of used entries in the padded tabulation. -/
noncomputable def canonicalAddress {j jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hj : jStar < j) (T : Truncation j jStar) :
    TabulationAddress F2 T.labels ↪ Fin (paddedLength j jStar) :=
  (tabulationAddress 1 (pairAddress T.construction hjStar T.dataValid.labels_valid
    (pathCode_injective T.construction hj T.usesNodes) 1 binaryLetter.toEmbedding)).trans
      (finCongr (by simp [paddedLength])).toEmbedding

/-- For large stages, the scheme uses the padded tabulation with trace and shared-word codes. -/
noncomputable def canonicalPaddedStorage (truncation : Legacy.Statements.prop_truncation)
    (n jStar : ℕ) (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n) :
    {s : Storage n // s.length = paddedLength (firstTreeStage n) jStar} :=
  let T := canonicalTruncation truncation hjStar hj
  ⟨paddedStorage n jStar (summaries T) T.dataValid.labels_valid (canonicalAddress hjStar hj T), rfl⟩

/-- The canonical scheme stores the dense answers through the cutoff and the padded
tabulation at larger stages. Both branches have the same client. -/
noncomputable def scheme (truncation : Legacy.Statements.prop_truncation) (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    PreprocessedPIRScheme n 2 :=
  schemeOf n jStar (canonicalPaddedStorage truncation n jStar hjStar)

theorem scheme_eq_dense (truncation : Legacy.Statements.prop_truncation) (n jStar : ℕ)
    (hjStar : 1 ≤ jStar) (h : firstTreeStage n ≤ jStar) :
    scheme truncation n jStar hjStar = storageScheme (denseStorage n) :=
  schemeOf_eq_dense n jStar h _

theorem scheme_eq_padded (truncation : Legacy.Statements.prop_truncation) (n jStar : ℕ)
    (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n) :
    let T := canonicalTruncation truncation hjStar hj
    scheme truncation n jStar hjStar =
      storageScheme (paddedStorage n jStar (summaries T) T.dataValid.labels_valid
        (canonicalAddress hjStar hj T)) :=
  schemeOf_eq_padded n jStar hj _

theorem scheme_dlen (truncation : Legacy.Statements.prop_truncation) (n jStar : ℕ)
    (hjStar : 1 ≤ jStar) (b : Fin 2) :
    (scheme truncation n jStar hjStar).dlen b =
      if firstTreeStage n ≤ jStar then
        2 ^ (scheme truncation n jStar hjStar).qlen b * (scheme truncation n jStar hjStar).alen b
      else paddedLength (firstTreeStage n) jStar :=
  schemeOf_dlen n jStar _ b

theorem scheme_common_storage (truncation : Legacy.Statements.prop_truncation) (n jStar : ℕ)
    (hjStar : 1 ≤ jStar) :
    let P := scheme truncation n jStar hjStar
    ∃ hlen : ∀ b, P.dlen b = P.dlen 0,
      ∀ b x, P.prep b x = P.prep 0 x ∘ Fin.cast (hlen b) :=
  schemeOf_common_storage n jStar _

end DesignPIR.Lib.TwoBuild
