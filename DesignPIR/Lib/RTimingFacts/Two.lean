import DesignPIR.Defs.TimingTwoServer
import DesignPIR.Lib.Legacy.Proofs.prop_truncation
import DesignPIR.Lib.TwoBuild.Cutoff

/-! # The two-server construction with one common stored string -/

namespace DesignPIR.Lib.RTimingFacts

/-- View the identical stored representations of the two servers as one common string. -/
noncomputable def commonTwoStorageScheme {n : ℕ} (s : TwoBuild.Storage n) :
    CommonPreprocessedPIRScheme n 2 where
  slen := Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))
  dlen := s.length
  qlen _ := Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))
  alen _ := Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))
  prep := s.preprocess
  query := TwoBuild.clientQuery
  answer _ := s.answer
  reconstruct i _ := TwoBuild.clientReconstruct i

set_option maxHeartbeats 1000000 in
theorem commonTwoStorageScheme_toPreprocessedPIRScheme {n : ℕ} (s : TwoBuild.Storage n) :
    (commonTwoStorageScheme s).toPreprocessedPIRScheme = TwoBuild.storageScheme s := by
  unfold commonTwoStorageScheme TwoBuild.storageScheme
    CommonPreprocessedPIRScheme.toPreprocessedPIRScheme
  rfl

/-- Dense through the cutoff, and the canonical padded table above it. -/
noncomputable def commonTwoScheme (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    CommonPreprocessedPIRScheme n 2 :=
  commonTwoStorageScheme
    (if h : firstTreeStage n ≤ jStar then TwoBuild.denseStorage n
     else (TwoBuild.canonicalPaddedStorage Legacy.prop_truncation n jStar hjStar
       (Nat.lt_of_not_ge h)).val)

@[simp] theorem commonTwoScheme_toPreprocessedPIRScheme (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    (commonTwoScheme n jStar hjStar).toPreprocessedPIRScheme =
      TwoBuild.scheme Legacy.prop_truncation n jStar hjStar := by
  unfold commonTwoScheme TwoBuild.scheme TwoBuild.schemeOf
  exact commonTwoStorageScheme_toPreprocessedPIRScheme _

theorem commonTwoScheme_eq_dense (n jStar : ℕ) (hjStar : 1 ≤ jStar)
    (h : firstTreeStage n ≤ jStar) :
    commonTwoScheme n jStar hjStar = commonTwoStorageScheme (TwoBuild.denseStorage n) := by
  simp only [commonTwoScheme, dite_eq_left h]

theorem commonTwoScheme_eq_padded (n jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hj : jStar < firstTreeStage n) :
    commonTwoScheme n jStar hjStar =
      commonTwoStorageScheme
        (TwoBuild.canonicalPaddedStorage Legacy.prop_truncation n jStar hjStar hj).val := by
  simp only [commonTwoScheme, dite_eq_right (Nat.not_le_of_gt hj)]

theorem commonTwoScheme_dlen (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    (commonTwoScheme n jStar hjStar).dlen = TwoBuild.storedLength (firstTreeStage n) jStar :=
  TwoBuild.schemeOf_dlen n jStar _ 0

/-- The least positive cutoff chosen by the legacy routines meets the ordered cutoff condition. -/
theorem leastTwoStage_spec (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    IsLeast (twoTimingStages ε) (TwoBuild.leastStage ε hε hε₁) :=
  TwoBuild.leastStage_spec ε hε hε₁

/-- The two-server resource conclusion transfers from the repeated legacy representation. -/
theorem commonTwoScheme_depirTwoConclusion_iff {n jStar : ℕ} (hjStar : 1 ≤ jStar)
    {α ε C Kstorage Kanswer : ℝ} :
    (commonTwoScheme n jStar hjStar).DepirTwoConclusion α ε C Kstorage Kanswer ↔
      (TwoBuild.scheme Legacy.prop_truncation n jStar hjStar).DepirTwoConclusion
        α ε C Kstorage Kanswer := by
  rw [← commonTwoScheme_toPreprocessedPIRScheme]
  constructor
  · rintro ⟨hCorrect, hPrivate, hStorage, hServer⟩
    exact ⟨hCorrect, hPrivate, fun b =>
      ⟨(hServer b).1, hStorage, (hServer b).2⟩⟩
  · rintro ⟨hCorrect, hPrivate, hServer⟩
    exact ⟨hCorrect, hPrivate, (hServer 0).2.1, fun b =>
      ⟨(hServer b).1, (hServer b).2.2⟩⟩

end DesignPIR.Lib.RTimingFacts
