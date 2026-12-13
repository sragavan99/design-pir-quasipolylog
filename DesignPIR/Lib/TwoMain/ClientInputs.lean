import DesignPIR.Lib.TwoMain.ClientSizesBounds
import DesignPIR.Lib.TwoMain.ServerInputs

/-! # The packed client input at each admitted word width -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM DesignPIR.WordRAM

private theorem pow_stage_le_width (J : ℕ) : 2 ^ J ≤ lagrangeWidth J := by
  unfold lagrangeWidth
  rw [pow_succ]
  have h : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  omega

private theorem card_ge_two_pow_cap {w cap : ℕ} (h : cap ≤ w) :
    2 ^ cap ≤ Fintype.card (TableCoordinate F2 (cappedDictionary (X := Fin w) cap)) := by
  rw [TwoClient.card_table_coordinate, TwoClient.tableLength]
  have hc : 1 ≤ w.choose cap := Nat.choose_pos h
  calc
    2 ^ cap ≤ w.choose cap * 2 ^ cap := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ cap) hc
    _ ≤ _ := Finset.single_le_sum (f := fun i => w.choose i * 2 ^ i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self cap))

/-- The full-cap tables bound the largest power of two used in indexing them
by the length of the corresponding table family. -/
theorem client_shift_bases_le (J : ℕ) :
    2 ^ lagrangeQueryCap J ≤ Fintype.card (TwoBuild.QueryCoord J) ∧
    2 ^ J ≤ Fintype.card (TwoBuild.AnswerCoord J) := by
  have hw := pow_stage_le_width J
  have hk : lagrangeQueryCap J ≤ lagrangeWidth J := by
    by_cases hJ : J = 0
    · subst J
      decide
    · have hc := Nat.choose_lt_two_pow J 2 (Nat.pos_of_ne_zero hJ)
      unfold lagrangeQueryCap
      exact (show 1 + J.choose 2 ≤ 2 ^ J by omega).trans hw
  exact ⟨card_ge_two_pow_cap hk, card_ge_two_pow_cap (Nat.lt_two_pow_self.le.trans hw)⟩

/-- Fitting table lengths ensure that all in-table binary shift counts are below the width. -/
theorem client_shift_counts_lt {W J : ℕ}
    (hQ : Fits W (Fintype.card (TwoBuild.QueryCoord J)))
    (hA : Fits W (Fintype.card (TwoBuild.AnswerCoord J))) :
    lagrangeQueryCap J < W ∧ J < W := by
  obtain ⟨hq, ha⟩ := client_shift_bases_le J
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (hQ.of_le hq),
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (hA.of_le ha)⟩

/-- The workspace after the query or reconstruction input fits below the size
computation's bound even when each bit occupies its own word. -/
theorem client_workspaces_le (J : ℕ) :
    let w := lagrangeWidth J
    let Q := Fintype.card (TwoBuild.QueryCoord J)
    let A := Fintype.card (TwoBuild.AnswerCoord J)
    let B := 2 * (w + 1) * (Q + A)
    3 + 2 * Q + (w + 1) ≤ B ∧ 3 + Q + 2 * A + (w + 1) ≤ B := by
  intro w Q A B
  have h := client_shift_bases_le J
  have hQ : 1 ≤ Q := Nat.one_le_two_pow.trans h.1
  have hA : 1 ≤ A := Nat.one_le_two_pow.trans h.2
  have hw : 1 ≤ w := Nat.one_le_two_pow.trans (pow_stage_le_width J)
  have hprod := Nat.mul_le_mul_left w (show 2 ≤ Q + A by omega)
  dsimp only [B]
  exact ⟨by nlinarith only [hw, hQ, hA, hprod], by nlinarith only [hw, hQ, hA, hprod]⟩

private theorem direct_query_fits {n W : ℕ} (hW : 0 < W)
    (hn : Fits W n) (hQ : Fits W (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)) + 2))
    (a : Fin n × Bits (TwoBuild.directScheme n).slen) :
    InputFits W (queryInput (TwoBuild.directScheme n) W a) :=
  inputFits_header hn (hn.of_le a.1.isLt.le) (fun _ hx => RamKit.pack_fits a.2 hx)
    (hQ.of_le (Nat.add_le_add_right (RamKit.length_pack_le hW a.2) 2))

private theorem reconstruct_fits {n W Q A : ℕ} {P : PreprocessedPIRScheme n 2}
    (hW : 0 < W) (hn : Fits W n) (hQ : P.slen = Q) (hA : ∀ b, P.alen b = A)
    (hfit : Fits W (Q + 2 * A + 2)) (a : Fin n × Bits P.slen × ((b : Fin 2) → Bits (P.alen b))) :
    InputFits W (reconstructInput P W a) := by
  have hQA : Fits W (P.slen + P.alen 0 + P.alen 1 + 2) := by
    rw [hQ, hA 0, hA 1, Nat.add_assoc Q, ← two_mul]
    exact hfit
  unfold reconstructInput
  rw [List.append_assoc]
  refine inputFits_header hn (hn.of_le a.1.isLt.le) ?_ (hQA.of_le ?_)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact RamKit.pack_fits a.2.1 hv
    · exact RamKit.pack_all_fits a.2.2 hv
  · have hpack : packAll W a.2.2 = pack W (a.2.2 0) ++ pack W (a.2.2 1) := by
      simp [packAll, List.finRange_succ]
    rw [hpack, List.length_append, List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add (RamKit.length_pack_le hW a.2.1)
      (Nat.add_le_add (RamKit.length_pack_le hW (a.2.2 0))
        (RamKit.length_pack_le hW (a.2.2 1)))) _ |>.trans_eq
        (by simp only [Nat.add_assoc])

/-- The packed inputs of both client programs fit at their absolute width, independently
of the stage that determines the stored layout. -/
theorem eventually_direct_client_inputs_fit :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ {W : ℕ}, logWidth 3 n ≤ W →
      (∀ a, InputFits W (queryInput (TwoBuild.directScheme n) W a)) ∧
      (∀ a, InputFits W (reconstructInput (TwoBuild.directScheme n) W a)) := by
  obtain ⟨n₀, h2, h⟩ := eventually_client_sizes_fits
  refine ⟨n₀, h2, fun n hn W hW => ?_⟩
  let J := firstTreeStage n
  let Q := Fintype.card (TwoBuild.QueryCoord J)
  let A := Fintype.card (TwoBuild.AnswerCoord J)
  let B := 2 * (lagrangeWidth J + 1) * (Q + A)
  have hworkspace := (client_workspaces_le J).2
  change 3 + Q + 2 * A + (lagrangeWidth J + 1) ≤ B at hworkspace
  have hB : Q + 2 * A + 2 ≤ B := by omega
  have hQ : Q + 2 ≤ B := by omega
  have hfit := h n hn hW
  have hB_fit : Fits W B := hfit.of_le ((le_max_right _ _).trans (le_max_right _ _))
  have hn_fit : Fits W n := hfit.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hW_pos : 0 < W := (show 0 < logWidth 3 n by unfold logWidth; omega).trans_le hW
  constructor
  · exact direct_query_fits (n := n) (W := W) hW_pos hn_fit (hB_fit.of_le hQ)
  · exact reconstruct_fits (P := TwoBuild.directScheme n) (Q := Q) (A := A)
      hW_pos hn_fit rfl (fun _ => rfl) (hB_fit.of_le hB)

end DesignPIR.Lib.TwoMain
