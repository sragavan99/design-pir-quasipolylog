import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower
import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation
import DesignPIR.Lib.DepirTwo.Bounds
import DesignPIR.Lib.DepirTwo.Scheme

/-! # Two-server DE-PIR assembly for fixed tabulation choices -/

namespace DesignPIR.Lib.DepirTwo

/-- The tower gives a single eventual communication bound for every scheme with its query,
answer and reconstruction equations. -/
theorem lagrange_tower_bounds (lagrange : Legacy.Statements.cor_lagrange_tower) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, Real.logb 2 (n : ℝ) ≤ lagrangeWidth (firstTreeStage n) ∧
        (2 : ℝ) ^ firstTreeStage n < 1 + Real.logb 2 (n : ℝ) ∧
        ∀ P : PIRScheme n 2, IsLagrangePIRScheme (firstTreeStage n) P →
          P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
          ∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3) := by
  obtain ⟨C, n₀, hC, hn₀, hall⟩ := lagrange.2
  refine ⟨C, n₀, hC, hn₀, ?_⟩
  intro n hn
  obtain ⟨hwidth, hpow, -, ⟨Q, -, -, -, hQ⟩, hP⟩ := hall n (hn₀.trans hn)
  refine ⟨hwidth, hpow, ?_⟩
  intro P h
  obtain ⟨hcorrect, hprivate, hlength⟩ := hP P h
  refine ⟨hcorrect, hprivate, fun b => ?_⟩
  rw [(hlength b).1, (hlength b).2, ← (hQ b).1, ← (hQ b).2.1]
  exact (hQ b).2.2.2 hn

/-- A database with enough records has a tower stage strictly above a fixed cutoff. -/
theorem lt_firstTreeStage_of_large {n jStar : ℕ} (hn : 2 ^ (lagrangeWidth jStar + 1) ≤ n)
    (hwidth : Real.logb 2 (n : ℝ) ≤ lagrangeWidth (firstTreeStage n)) :
    jStar < firstTreeStage n := by
  have hpos : 0 < n := (pow_pos (by decide : (0 : ℕ) < 2) _).trans_le hn
  have hlog : ((lagrangeWidth jStar + 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    apply (Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast hpos)).2
    rw [Real.rpow_natCast]
    exact_mod_cast hn
  by_contra! h
  have hw : lagrangeWidth (firstTreeStage n) ≤ lagrangeWidth jStar := by
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right h 1)) 1
  have hw' : (lagrangeWidth (firstTreeStage n) : ℝ) ≤ lagrangeWidth jStar := by exact_mod_cast hw
  push_cast at hlog
  linarith only [hlog, hwidth, hw']

/-- When `log₂ n` fits in the stage width, the database records embed into its binary words. -/
theorem recordEmbedding_nonempty {n j : ℕ} (hn : 0 < n)
    (hwidth : Real.logb 2 (n : ℝ) ≤ lagrangeWidth j) :
    Nonempty (Fin n ↪ Bits (lagrangeWidth j)) := by
  apply Function.Embedding.nonempty_of_card_le
  have h := (Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hn)).mp hwidth
  rw [Real.rpow_natCast] at h
  have hnat : n ≤ 2 ^ lagrangeWidth j := by exact_mod_cast h
  simpa only [Bits, Fintype.card_fin, Fintype.card_fun, ZMod.card] using hnat

/-- A concrete scheme inherits the DE-PIR conclusion from the tabulation equations with any
valid truncation data and block summaries. -/
theorem TabulatedSchemeLayout.depirTwoConclusion
    (tabulate : Legacy.Statements.lem_tabulated_answer) {n jStar : ℕ} {ε C : ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (hstage : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    (hwidth : (2 : ℝ) ^ firstTreeStage n < 1 + Real.logb 2 (n : ℝ))
    (hLag : ∀ P : PIRScheme n 2, IsLagrangePIRScheme (firstTreeStage n) P →
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
      ∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3))
    {labels : TruncationLabels (firstTreeStage n) jStar} {data : TruncationData labels}
    (hData : data.Valid (stageProjection (firstTreeStage n))) {S : BlockSummaryFamily F2 labels}
    (hS : S.Valid data) {P : PreprocessedPIRScheme n 2}
    (layout : TabulatedSchemeLayout S hData.labels_valid P)
    (hStorage : ∀ b, P.dlen b ≤ tabulationPairBound (firstTreeStage n) jStar 2 *
      2 ^ (truncationBlocks (firstTreeStage n) jStar * summaryLength jStar 2)) :
    P.DepirTwoConclusion (storageExponent ε jStar) ε C
      ((2 : ℝ) ^ storageExponent ε jStar) ((2 : ℝ) ^ ε) := by
  have hshape := layout.isLagrangePIRScheme tabulate hjStar hj hData hS
  obtain ⟨hcorrect, hprivate, hcomm⟩ := hLag _ hshape
  have hcard : Fintype.card (TabulationPair F2 labels) ≤ tabulationPairBound (firstTreeStage n) jStar 2 := by
    simpa only [ZMod.card] using
      (tabulate (firstTreeStage n) jStar hjStar hj F2 (by simp) labels data hData S hS (fun _ => 0)).2.1
  have hp : (Fintype.card (TabulationPair F2 labels) : ℝ) ≤ (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    exact (Nat.cast_le.mpr hcard).trans (tabulationPairBound_le hn hj.le hwidth hε hstage)
  refine ⟨hcorrect, hprivate, fun b => ⟨hcomm b, ?_, _, _, hp, hp, layout.readsWithXor b⟩⟩
  exact (Nat.cast_le.mpr (hStorage b)).trans (paddedTabulation_length_le hn hj.le hwidth hε hstage)

/-- The DE-PIR conclusion for a specified scheme, with a fixed choice of nodes, truncation
construction, summary layout and tabulation addresses. -/
theorem depirTwoConclusion_of_valid_nodes
    (truncation : Legacy.Statements.prop_truncation) (block : Legacy.Statements.lem_block_summary)
    (tabulate : Legacy.Statements.lem_tabulated_answer) {n jStar : ℕ} {ε C : ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (hstage : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    (hwidth : (2 : ℝ) ^ firstTreeStage n < 1 + Real.logb 2 (n : ℝ))
    (hLag : ∀ P : PIRScheme n 2, IsLagrangePIRScheme (firstTreeStage n) P →
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
      ∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3))
    {ξ : NodeChoice} (_hξ : ξ.Valid)
    {labels : TruncationLabels (firstTreeStage n) jStar}
    (construction : TruncationConstruction labels) (hConstruction : construction.Valid)
    (_hNodes : construction.UsesNodes ξ) {data : TruncationData labels}
    (hData : construction.MatchesData data (stageProjection (firstTreeStage n)))
    {S : BlockSummaryFamily F2 labels} (hSummary : S.HasEntryLayout data) {hLabels : labels.Valid}
    {P : PreprocessedPIRScheme n 2} (layout : TabulatedSchemeLayout S hLabels P)
    (hStorage : ∀ b, P.dlen b ≤ tabulationPairBound (firstTreeStage n) jStar 2 *
      2 ^ (truncationBlocks (firstTreeStage n) jStar * summaryLength jStar 2)) :
    P.DepirTwoConclusion (storageExponent ε jStar) ε C
      ((2 : ℝ) ^ storageExponent ε jStar) ((2 : ℝ) ^ ε) := by
  have hd := truncation.2 (firstTreeStage n) jStar hjStar hj labels construction hConstruction
    (stageProjection (firstTreeStage n)) data hData
  have hs := (block (firstTreeStage n) jStar hjStar hj F2 (by simp) labels data hd).2 S hSummary
  exact layout.depirTwoConclusion tabulate hn hε hjStar hj hstage hwidth hLag hd hs hStorage

/-- For any valid choice of nodes, construct a scheme in the padded storage layout. -/
theorem exists_tabulatedScheme_conclusion
    (truncation : Legacy.Statements.prop_truncation) (block : Legacy.Statements.lem_block_summary)
    (tabulate : Legacy.Statements.lem_tabulated_answer) {n jStar : ℕ} {ε C : ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (hstage : (truncationConstant jStar : ℝ) + 2 * jStar + 3 ≤ ε * 2 ^ jStar)
    (hrecord : Real.logb 2 (n : ℝ) ≤ lagrangeWidth (firstTreeStage n))
    (hwidth : (2 : ℝ) ^ firstTreeStage n < 1 + Real.logb 2 (n : ℝ))
    (hLag : ∀ P : PIRScheme n 2, IsLagrangePIRScheme (firstTreeStage n) P →
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
      ∀ b : Fin 2, ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3))
    {ξ : NodeChoice} (hξ : ξ.Valid) :
    ∃ P : PreprocessedPIRScheme n 2, P.DepirTwoConclusion (storageExponent ε jStar) ε C
      ((2 : ℝ) ^ storageExponent ε jStar) ((2 : ℝ) ^ ε) := by
  let J := firstTreeStage n
  obtain ⟨labels, construction, hConstruction, hNodes, hdata⟩ := truncation.1 ξ hξ J jStar hjStar hj
  obtain ⟨data, hd, hData⟩ := hdata (stageProjection J)
  obtain ⟨⟨S, hs, hSummary⟩, -⟩ := block J jStar hjStar hj F2 (by simp) labels data hd
  let size := tabulationPairBound J jStar 2 * 2 ^ (truncationBlocks J jStar * summaryLength jStar 2)
  obtain ⟨encode⟩ := recordEmbedding_nonempty hn hrecord
  have hcounts := (tabulate J jStar hjStar hj F2 (by simp) labels data hd S hs (fun _ => 0)).2
  have hcard : Fintype.card (TabulationAddress F2 labels) ≤ Fintype.card (Fin size) := by
    rw [Fintype.card_prod, hcounts.2, Fintype.card_fin]
    simpa only [size, ZMod.card] using Nat.mul_le_mul_right
      (2 ^ (truncationBlocks J jStar * summaryLength jStar (Fintype.card F2))) hcounts.1
  obtain ⟨address⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨tabulatedScheme S hd.labels_valid encode address, ?_⟩
  exact depirTwoConclusion_of_valid_nodes truncation block tabulate
    hn hε hjStar hj hstage hwidth hLag hξ construction hConstruction hNodes hData hSummary
    (tabulatedSchemeLayout S hd.labels_valid encode address) (fun _ => le_rfl)

end DesignPIR.Lib.DepirTwo
