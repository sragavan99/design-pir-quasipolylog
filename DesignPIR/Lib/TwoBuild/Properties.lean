import DesignPIR.Lib.TwoBuild.Construction

/-! # Correctness, privacy, communication and probe bounds for the fixed two-server scheme -/

namespace DesignPIR.Lib.TwoBuild

open Summaries

/-- Preprocessing can be removed without changing the composite scheme. -/
theorem scheme_toPIRScheme (truncation : Legacy.Statements.prop_truncation) (block : Legacy.Statements.lem_block_summary)
    (tabulate : Legacy.Statements.lem_tabulated_answer) (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    (scheme truncation n jStar hjStar).toPIRScheme = (directScheme n).toPIRScheme := by
  by_cases h : firstTreeStage n ≤ jStar
  · rw [scheme, schemeOf_eq_dense _ _ h]
    exact storageScheme_toPIRScheme _ (denseStorage_answer n)
  · have hj := Nat.lt_of_not_ge h
    rw [scheme_eq_padded truncation n jStar hjStar hj]
    let T := canonicalTruncation truncation hjStar hj
    let s := paddedStorage n jStar (summaries T) T.dataValid.labels_valid (canonicalAddress hjStar hj T)
    exact storageScheme_toPIRScheme s (fun db q =>
      paddedStorage_answer tabulate (n := n) hjStar hj T.dataValid
        (summaries_valid block hjStar hj T) (canonicalAddress hjStar hj T) db q)

theorem scheme_isLagrange (truncation : Legacy.Statements.prop_truncation) (block : Legacy.Statements.lem_block_summary)
    (tabulate : Legacy.Statements.lem_tabulated_answer) (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    IsLagrangePIRScheme (firstTreeStage n) (scheme truncation n jStar hjStar).toPIRScheme := by
  rw [scheme_toPIRScheme truncation block tabulate n jStar hjStar]
  exact directScheme_isLagrange n

/-- For large stages the fixed construction has the two-server correctness, privacy,
communication, storage, probe and gate bounds. -/
theorem scheme_depirTwoConclusion (truncation : Legacy.Statements.prop_truncation)
    (block : Legacy.Statements.lem_block_summary) (tabulate : Legacy.Statements.lem_tabulated_answer)
    {n jStar : ℕ} {ε C : ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (hstage : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    (hwidth : (2 : ℝ) ^ firstTreeStage n < 1 + Real.logb 2 (n : ℝ))
    (hLag : ∀ P : PIRScheme n 2, IsLagrangePIRScheme (firstTreeStage n) P →
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
      ∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3)) :
    (scheme truncation n jStar hjStar).DepirTwoConclusion (DepirTwo.storageExponent ε jStar) ε C
      ((2 : ℝ) ^ DepirTwo.storageExponent ε jStar) ((2 : ℝ) ^ ε) := by
  rw [scheme_eq_padded truncation n jStar hjStar hj]
  let T := canonicalTruncation truncation hjStar hj
  let s := paddedStorage n jStar (summaries T) T.dataValid.labels_valid (canonicalAddress hjStar hj T)
  have layout : DepirTwo.TabulatedSchemeLayout (summaries T) T.dataValid.labels_valid (storageScheme s) :=
    paddedStorage_layout n jStar (summaries T) T.dataValid.labels_valid (canonicalAddress hjStar hj T)
  exact DepirTwo.depirTwoConclusion_of_valid_nodes truncation block tabulate
    hn hε hjStar hj hstage hwidth hLag canonicalNodeChoice_valid
    T.construction T.valid T.usesNodes T.matchesData (summaries_hasEntryLayout T) layout
    (fun _ => le_rfl)

end DesignPIR.Lib.TwoBuild
