import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.TwoMain.ClientSizesBounds
import DesignPIR.Lib.TwoServers.SummaryBounds

/-! One-word bounds for the two-server client sizes and server setup. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM DesignPIR.WordRAM Filter
open DesignPIR.Lib.TwoClient

/-- The dictionary-length arithmetic uses at most a record count for large databases. -/
theorem eventually_two_client_dimensions_le :
    ∀ᶠ n : ℕ in atTop,
      let J := firstTreeStage n
      J * J + 2 ≤ n ∧
        2 * (lagrangeWidth J + 1) * (queryLength J + answerLength J) ≤ n := by
  filter_upwards [TwoServers.eventually_twoSummary_total_exponent_le_log,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop (1 : ℕ),
    eventually_ge_atTop (2 : ℕ)] with n hExp hJ hn
  let J := firstTreeStage n
  change 1 ≤ J at hJ
  change 64 * J ^ 3 + 4 ≤ Nat.log 2 n at hExp
  have hsq : J ^ 2 ≤ J ^ 3 := Nat.pow_le_pow_right hJ (by decide)
  have hlin : J ≤ J ^ 3 := by
    simpa using Nat.pow_le_pow_right hJ (show 1 ≤ 3 by decide)
  have hQ : queryLength J + answerLength J ≤ 2 ^ ((J ^ 3 + J ^ 2) / 2 + 3) := by
    rw [queryLength, answerLength, table_length_eq_cost, table_length_eq_cost]
    exact Lagrange.communication_le J
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self _ (by omega)
  have hw : lagrangeWidth J + 1 = 2 ^ (J + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  constructor
  · have hdiv : J ^ 2 + 2 ≤ Nat.log 2 n := by omega
    rw [← pow_two]
    exact hdiv.trans ((Nat.lt_two_pow_self (n := Nat.log 2 n)).le.trans hlog)
  · calc
      2 * (lagrangeWidth J + 1) * (queryLength J + answerLength J)
          ≤ 2 * 2 ^ (J + 1) * 2 ^ ((J ^ 3 + J ^ 2) / 2 + 3) := by
            rw [hw]
            exact Nat.mul_le_mul_left _ hQ
      _ = 2 ^ ((J ^ 3 + J ^ 2) / 2 + J + 5) := by
            rw [mul_comm 2 (2 ^ (J + 1)), ← pow_succ, ← pow_add]
            congr 1
            omega
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ n := hlog

/-- Eventually, the database-size intermediate is the largest in the client size routine. -/
theorem eventually_clientSizesWordBound_le :
    ∀ᶠ n : ℕ in atTop, clientSizesWordBound n ≤ 2 * n := by
  filter_upwards [eventually_two_client_dimensions_le] with n hn
  obtain ⟨hj, hc⟩ := hn
  exact max_le le_rfl (max_le (hj.trans (by omega)) (hc.trans (by omega)))

/-- Increase the coefficient to cover the finitely many small database sizes. -/
theorem exists_clientSizesWordBound_linear :
    ∃ K : ℕ, ∀ n ≥ 2, clientSizesWordBound n ≤ K * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_clientSizesWordBound_le
  let B := (Finset.range N).sup clientSizesWordBound
  refine ⟨max 2 B, fun n hn => ?_⟩
  by_cases h : N ≤ n
  · exact (hN n h).trans (Nat.mul_le_mul_right n (le_max_left _ _))
  · have hb : clientSizesWordBound n ≤ B := Finset.le_sup
      (f := clientSizesWordBound) (Finset.mem_range.mpr (by omega))
    exact (hb.trans (le_max_right _ _)).trans (Nat.le_mul_of_pos_right _ (by omega))

end DesignPIR.Lib.RAddr
