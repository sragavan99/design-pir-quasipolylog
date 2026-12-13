import DesignPIR.Lib.DepirT.Stage
import DesignPIR.Lib.TwoBuild.Client
import DesignPIR.Lib.TwoClient.TableLengths
import DesignPIR.Defs.WordRAM

/-! # Word widths and time budgets for computing the two-server lengths -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM Filter

private theorem query_answer_card_le (J : ℕ) :
    Fintype.card (TwoBuild.QueryCoord J) + Fintype.card (TwoBuild.AnswerCoord J) ≤
      2 ^ ((J ^ 3 + J ^ 2) / 2 + 3) := by
  change Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary J)) +
    Fintype.card (TableCoordinate F2 (lagrangeAnswerDictionary J)) ≤ _
  rw [lagrangeQueryDictionary, lagrangeAnswerDictionary, TwoClient.card_table_coordinate,
    TwoClient.card_table_coordinate, TwoClient.table_length_eq_cost, TwoClient.table_length_eq_cost]
  exact Lagrange.communication_le J

private theorem eventually_client_product_exponent :
    ∀ᶠ J : ℕ in atTop, (J ^ 3 + J ^ 2) / 2 + J + 5 ≤ 2 ^ J := by
  have hpow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (DepirT.eventually_pow_le_mul_two_rpow 3 (show 0 < (1 : ℝ) / 8 by norm_num))
  filter_upwards [hpow, eventually_ge_atTop (1 : ℕ)] with J hpow hJ
  have hsq : J ^ 2 ≤ J ^ 3 := Nat.pow_le_pow_right hJ (by decide)
  have hJ3 : J ≤ J ^ 3 := by simpa using Nat.pow_le_pow_right hJ (show 1 ≤ 3 by decide)
  have hJ3pos : 1 ≤ J ^ 3 := Nat.one_le_pow _ _ hJ
  have hdiv := Nat.div_le_self (J ^ 3 + J ^ 2) 2
  have hpoly : (J ^ 3 + J ^ 2) / 2 + J + 5 ≤ 8 * J ^ 3 := by omega
  apply hpoly.trans
  rw [Real.rpow_natCast] at hpow
  exact_mod_cast (show (8 : ℝ) * (J : ℝ) ^ 3 ≤ (2 : ℝ) ^ J by linarith only [hpow])

private theorem pow_stage_le_log_succ {n : ℕ} (hn : 2 ≤ n) :
    2 ^ firstTreeStage n ≤ Nat.log 2 n + 1 := by
  have hc : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
  rw [TwoClient.first_tree_stage_eq_log_clog hn]
  exact (Nat.pow_log_le_self _ (Nat.clog_pos (by decide) (by omega : 1 < n)).ne').trans hc

/-- At widths of at least three times the binary length of the record count, the
first-stage computation, cap arithmetic, and dictionary-length intermediates fit. -/
theorem eventually_client_sizes_fits :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ {W : ℕ}, logWidth 3 n ≤ W →
      let J := firstTreeStage n
      let Q := Fintype.card (TwoBuild.QueryCoord J)
      let A := Fintype.card (TwoBuild.AnswerCoord J)
      Fits W (max (2 * n) (max (J * J + 2) (2 * (lagrangeWidth J + 1) * (Q + A)))) := by
  have hstage := DepirT.tendsto_firstTreeStage.eventually eventually_client_product_exponent
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstage
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro n hn W hW
  let J := firstTreeStage n
  let S := Nat.log 2 n + 1
  let Q := Fintype.card (TwoBuild.QueryCoord J)
  let A := Fintype.card (TwoBuild.AnswerCoord J)
  have hn2 : 2 ≤ n := le_of_max_le_left hn
  have hS : 1 ≤ S := Nat.succ_pos _
  have hstage : 2 ^ J ≤ S := pow_stage_le_log_succ hn2
  have hJ : J ≤ S := (Nat.lt_two_pow_self (n := J)).le.trans hstage
  have hlarge : (J ^ 3 + J ^ 2) / 2 + J + 5 ≤ S := (hN n (le_of_max_le_right hn)).trans hstage
  have hp2 : 2 ^ (2 * S) < 2 ^ W :=
    Nat.pow_lt_pow_right (by decide) ((show 2 * S < 3 * S by omega).trans_le hW)
  change max (2 * n) (max (J * J + 2) (2 * (lagrangeWidth J + 1) * (Q + A))) < 2 ^ W
  refine max_lt_iff.mpr ⟨?_, max_lt_iff.mpr ⟨?_, ?_⟩⟩
  · apply lt_of_le_of_lt _ hp2
    calc
      2 * n ≤ 2 * 2 ^ S := Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self (by decide) n).le
      _ = 2 ^ (S + 1) := by rw [pow_succ (2 : ℕ) S, mul_comm]
      _ ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide) (by omega)
  · apply lt_of_le_of_lt _ hp2
    calc
      J * J + 2 ≤ (S + 1) ^ 2 := by nlinarith only [Nat.mul_le_mul hJ hJ, hS]
      _ ≤ (2 ^ S) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) 2
      _ = 2 ^ (2 * S) := by rw [← pow_mul, mul_comm S]
  · have hw : lagrangeWidth J + 1 = 2 ^ (J + 1) :=
      Nat.sub_add_cancel (Nat.one_le_two_pow)
    apply lt_of_le_of_lt _ hp2
    calc
      2 * (lagrangeWidth J + 1) * (Q + A)
          ≤ 2 * 2 ^ (J + 1) * 2 ^ ((J ^ 3 + J ^ 2) / 2 + 3) := by
        rw [hw]
        exact Nat.mul_le_mul_left _ (query_answer_card_le J)
      _ = 2 ^ ((J ^ 3 + J ^ 2) / 2 + J + 5) := by
        rw [mul_comm 2 (2 ^ (J + 1)), ← pow_succ, ← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (2 * S) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem width_le_query_card (J : ℕ) :
    lagrangeWidth J ≤ Fintype.card (TwoBuild.QueryCoord J) := by
  have hcap : 1 ≤ lagrangeQueryCap J := by unfold lagrangeQueryCap; omega
  change lagrangeWidth J ≤ Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary J))
  rw [lagrangeQueryDictionary, TwoClient.card_table_coordinate]
  have h := TwoClient.table_length_mono (lagrangeWidth J) hcap
  have hfirst (w : ℕ) : TwoClient.tableLength w 1 = 1 + 2 * w := by
    simp [TwoClient.tableLength, Finset.sum_range_succ, mul_comm]
  rw [hfirst] at h
  omega

/-- The stage computation and the lengths routines, including up to thirty steps after
computing the client lengths, fit a constant times the actual total communication and cap. -/
theorem client_sizes_steps_le {n : ℕ} (hn : 2 ≤ n) :
    let J := firstTreeStage n
    let C := (TwoBuild.directScheme n).toPIRScheme.comm
    TwoClient.stageSteps n + 9 * (lagrangeQueryCap J + J) + 54 ≤ 100 * C * lagrangeQueryCap J := by
  let J := firstTreeStage n
  let C := (TwoBuild.directScheme n).toPIRScheme.comm
  let cap := lagrangeQueryCap J
  change TwoClient.stageSteps n + 9 * (cap + J) + 54 ≤ 100 * C * cap
  have hwidth : Nat.clog 2 n ≤ lagrangeWidth J := TPrivate.clog_le_first_stage_width hn
  have hj : J ≤ Nat.clog 2 n := by
    dsimp only [J]
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact Nat.log_le_self _ _
  have hC : lagrangeWidth J ≤ C := by
    apply (width_le_query_card J).trans
    simp only [C, J, Scheme.comm, Fin.sum_univ_two, TwoBuild.directScheme,
      PreprocessedPIRScheme.toPIRScheme]
    omega
  have hcap : 1 ≤ cap := by dsimp only [cap, lagrangeQueryCap]; omega
  have hclog : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hC1 : 1 ≤ C := hclog.trans_le (hwidth.trans hC)
  have hCcap : C ≤ C * cap := by
    simpa only [mul_one] using Nat.mul_le_mul_left C hcap
  have hcapC : cap ≤ C * cap := by
    simpa only [one_mul] using Nat.mul_le_mul_right cap hC1
  have hOne : 1 ≤ C * cap := hC1.trans hCcap
  unfold TwoClient.stageSteps
  change 4 * (Nat.clog 2 n + J + 1) + 13 + 9 * (cap + J) + 54 ≤ 100 * C * cap
  rw [mul_assoc]
  omega

end DesignPIR.Lib.TwoMain
