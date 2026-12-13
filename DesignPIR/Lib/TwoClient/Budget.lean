import DesignPIR.Lib.TwoClient.Lengths
import DesignPIR.Lib.TwoMain.ClientSizesBounds

/-! Width and step bounds for the common client. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM DesignPIR.WordRAM

/-- The word-length multiplier for both client operations and the client length calculation. -/
def clientWidth : ℕ := 3

/-- An absolute multiplier for the client step allowance. -/
def clientTimeConstant : ℝ := 1000

/-- The client allowance, measured using actual total communication. -/
noncomputable def clientBudget (j C : ℕ) : ℕ :=
  ⌊clientTimeConstant * (C : ℝ) * lagrangeQueryCap j⌋₊

theorem client_budget_eq (j C : ℕ) :
    clientBudget j C = 1000 * C * lagrangeQueryCap j := by
  unfold clientBudget clientTimeConstant
  exact_mod_cast Nat.floor_natCast (R := ℝ) (1000 * C * lagrangeQueryCap j)

theorem lagrange_comm_eq {n j : ℕ} (P : PIRScheme n 2) (h : IsLagrangePIRScheme j P) :
    P.comm = 2 * (queryLength j + answerLength j) := by
  obtain ⟨_, _, q, a, _, _, _⟩ := h
  have hq (b : Fin 2) : P.qlen b = queryLength j := by
    rw [query_length_eq_card]
    simpa only [Fintype.card_fin] using (Fintype.card_congr (q b)).symm
  have ha (b : Fin 2) : P.alen b = answerLength j := by
    rw [answer_length_eq_card]
    simpa only [Fintype.card_fin] using (Fintype.card_congr (a b)).symm
  simp only [Scheme.comm, hq, ha, Fin.sum_univ_two, two_mul]

/-- The exact cubic communication estimate for both servers of the tower scheme. -/
theorem lagrange_comm_le {n j : ℕ} (P : PIRScheme n 2) (h : IsLagrangePIRScheme j P) :
    P.comm ≤ 2 ^ ((j ^ 3 + j ^ 2) / 2 + 4) := by
  rw [lagrange_comm_eq P h, queryLength, answerLength, table_length_eq_cost, table_length_eq_cost]
  rw [show (j ^ 3 + j ^ 2) / 2 + 4 = (j ^ 3 + j ^ 2) / 2 + 3 + 1 by omega, pow_succ, mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (Lagrange.communication_le j)

private theorem address_thirteen_fits {W n : ℕ} (hn : 2 ≤ n) (hW : logWidth clientWidth n ≤ W) :
    Fits W 13 := by
  apply RamKit.fits_of_lt_succ_pow hW
  change 13 < (n + 1) ^ 3
  have h := Nat.pow_le_pow_left (show 3 ≤ n + 1 by omega) 3
  omega

/-- On one tail of database lengths, the same client lengths program meets the absolute
allowance for every admitted width. -/
theorem eventually_client_lengths_within :
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N,
      let P := TwoBuild.directScheme n
      ClientLengthsWithin clientLengthsProgram clientWidth P
        (clientBudget (firstTreeStage n) P.toPIRScheme.comm) := by
  obtain ⟨N, hN, hfit⟩ := TwoMain.eventually_client_sizes_fits
  refine ⟨N, hN, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := hN.trans hn
  have he := client_lengths_within_of_fits (k := clientWidth) hn2 (fun W hW => by
    refine ⟨?_, address_thirteen_fits hn2 hW⟩
    simpa only [clientSizesWordBound, query_length_eq_card, answer_length_eq_card] using
      hfit n hn hW)
  have hsteps := TwoMain.client_sizes_steps_le hn2
  have htime : clientLengthsSteps n + 1 ≤
      clientBudget (firstTreeStage n) (TwoBuild.directScheme n).toPIRScheme.comm := by
    rw [client_budget_eq]
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 100 ≤ 1000 by decide)))
    unfold clientLengthsSteps clientSizesSteps
    exact (show _ ≤ _ from by omega).trans hsteps
  dsimp only
  intro W hW
  obtain ⟨hf, hp⟩ := he W hW
  exact ⟨hf, fun a w hw ha => by
    obtain ⟨m, hm, ht⟩ := hp a w hw ha
    exact ⟨m, hm, ht.trans htime⟩⟩

end DesignPIR.Lib.TwoClient
