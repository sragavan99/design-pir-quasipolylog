import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.Legacy.Proofs.lem_depir_two_time
import DesignPIR.Lib.TwoClient.Budget

/-! The properties shared by the two-server time and address statements. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts TwoClient

/-- Both storage branches use the same canonical client and the composed Lagrange answers. -/
theorem commonTwoScheme_toPIRScheme_eq (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    (commonTwoScheme n jStar hjStar).toPIRScheme = (TwoBuild.directScheme n).toPIRScheme := by
  unfold CommonPreprocessedPIRScheme.toPIRScheme
  rw [commonTwoScheme_toPreprocessedPIRScheme]
  exact TwoBuild.scheme_toPIRScheme Legacy.prop_truncation Legacy.lem_block_summary
    Legacy.lem_tabulated_answer n jStar hjStar

/-- Both branches are correct and one-private, and have the capped-dictionary communication bound. -/
theorem commonTwoScheme_properties {n jStar : ℕ} (hn : 2 ≤ n) (hjStar : 1 ≤ jStar) :
    let P := commonTwoScheme n jStar hjStar
    P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
      P.toPIRScheme.comm ≤ 2 ^ ((firstTreeStage n ^ 3 + firstTreeStage n ^ 2) / 2 + 4) := by
  dsimp only
  rw [commonTwoScheme_toPIRScheme_eq n jStar hjStar]
  obtain ⟨_, _, _, _, hTower⟩ := Legacy.cor_lagrange_tower.2
  have hLagrange := TwoBuild.directScheme_isLagrange n
  obtain ⟨hcorrect, hprivate, _⟩ := (hTower n hn).2.2.2.2 _ hLagrange
  exact ⟨hcorrect, hprivate, lagrange_comm_le _ hLagrange⟩

/-- The least-stage witness has the same eventual storage and probe estimates after moving
to the one-string representation. -/
theorem commonTwoScheme_tail :
    ∃ Cα Ccomm : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (jStar : ℕ) (hjStar : 1 ≤ jStar) (n₀ : ℕ),
        IsLeast (twoTimingStages ε) jStar ∧ 2 ≤ n₀ ∧
        DepirTwo.storageExponent ε jStar ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧
        ∀ n ≥ n₀,
          let α := DepirTwo.storageExponent ε jStar
          (commonTwoScheme n jStar hjStar).DepirTwoConclusion α ε Ccomm
            ((2 : ℝ) ^ α) ((2 : ℝ) ^ ε) := by
  obtain ⟨Cα, Ccomm, h⟩ := Legacy.two_server_conclusion_on_scheme
  refine ⟨Cα, Ccomm, fun ε hε hε₁ => ?_⟩
  obtain ⟨jStar, hjStar, n₀, hleast, hα, htail⟩ := h ε hε hε₁
  refine ⟨jStar, hjStar, max 2 n₀, hleast, le_max_left _ _, hα, ?_⟩
  intro n hn
  exact (commonTwoScheme_depirTwoConclusion_iff hjStar).2 (htail n (le_of_max_le_right hn))

private theorem directComm_bound {n : ℕ} (hn : 4 ≤ n) :
    ((TwoBuild.directScheme n).toPIRScheme.comm : ℝ) ≤ (2 : ℝ) ^ (16 * loglog n ^ 3) := by
  have hserver (b : Fin 2) :
      (((TwoBuild.directScheme n).toPIRScheme.qlen b +
        (TwoBuild.directScheme n).toPIRScheme.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (15 * loglog n ^ 3) := by
    change ((Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)) +
      Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)) : ℕ) : ℝ) ≤ _
    rw [← query_length_eq_card, ← answer_length_eq_card, queryLength, answerLength,
      table_length_eq_cost, table_length_eq_cost]
    exact Lagrange.communication_eventually_le hn
  simpa only [show (15 : ℝ) + 1 = 16 by norm_num] using
    DepirTwo.comm_le_of_per_server hn (P := (TwoBuild.directScheme n).toPIRScheme) hserver

/-- A uniform subexponential-in-logarithm time bound follows from the exact client budget,
including the two lengths below the usual communication estimate's range. -/
theorem exists_two_length_exponent (K : ℝ) :
    ∃ (Cclient Klengths : ℝ), ∀ n ≥ 2,
      ⌊K * ((TwoBuild.directScheme n).toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
      ⌊Klengths * (2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ := by
  obtain ⟨Cclient, htime⟩ := TwoMain.exists_client_time_exponent 16 K
  let A (n : ℕ) := K * ((TwoBuild.directScheme n).toPIRScheme.comm : ℝ) *
    lagrangeQueryCap (firstTreeStage n)
  let E (n : ℕ) := (2 : ℝ) ^ (Cclient * loglog n ^ 3)
  let Klengths := 1 + max 0 (A 2 / E 2) + max 0 (A 3 / E 3)
  have hK : 1 ≤ Klengths := by
    dsimp only [Klengths]
    linarith only [le_max_left 0 (A 2 / E 2), le_max_left 0 (A 3 / E 3)]
  have hE (n : ℕ) : 0 < E n := by dsimp only [E]; positivity
  refine ⟨Cclient, Klengths, fun n hn => ?_⟩
  by_cases h4 : 4 ≤ n
  · exact (htime n h4 _ (directComm_bound h4)).trans <|
      Nat.floor_le_floor (le_mul_of_one_le_left (hE n).le hK)
  · apply Nat.floor_le_floor
    change A n ≤ Klengths * E n
    apply (div_le_iff₀ (hE n)).1
    have h : n = 2 ∨ n = 3 := by omega
    rcases h with rfl | rfl
    · dsimp only [Klengths]
      linarith only [le_max_right 0 (A 2 / E 2), le_max_left 0 (A 3 / E 3)]
    · dsimp only [Klengths]
      linarith only [le_max_left 0 (A 2 / E 2), le_max_right 0 (A 3 / E 3)]

end DesignPIR.Lib.RTwoTime
