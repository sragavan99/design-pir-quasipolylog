import DesignPIR.Lib.Tables.Packed
import CslibFrontier.Computability.WordRAM.Time

/-! # Addresses and width for the frozen tabulation input encoding -/

namespace DesignPIR.Lib.Tables

set_option autoImplicit false

open Cslib.WordRAM WordRAM

theorem pack_all_length_eq {W d len : ℕ} (bits : Fin d → Bits len) :
    (packAll W bits).length = d * ((len + W - 1) / W) := by
  induction d with
  | zero => simp [packAll, List.finRange_zero]
  | succ d ih =>
    rw [show packAll W bits = pack W (bits 0) ++ packAll W (fun i : Fin d => bits i.succ) by
      simp [packAll, List.finRange_succ, List.flatMap_map]]
    rw [List.length_append, ih, Nat.succ_mul, add_comm]
    simp [pack]

theorem pack_all_getD {W d len : ℕ} (bits : Fin d → Bits len) (i : Fin d)
    {j : ℕ} (hj : j < (pack W (bits i)).length) :
    (packAll W bits).getD (i.val * ((len + W - 1) / W) + j) 0 = (pack W (bits i)).getD j 0 := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    rw [show packAll W bits = pack W (bits 0) ++ packAll W (fun i : Fin d => bits i.succ) by
      simp [packAll, List.finRange_succ, List.flatMap_map]]
    refine Fin.cases ?_ (fun i => ?_) i hj
    · intro hj
      simp only [Fin.val_zero, zero_mul, zero_add]
      exact List.getD_append _ _ _ _ hj
    · intro hj
      simp only [Fin.val_succ, Nat.succ_mul]
      have hlen : (pack W (bits 0)).length = (len + W - 1) / W := by simp [pack]
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      rw [show i.val * ((len + W - 1) / W) + (len + W - 1) / W + j - (len + W - 1) / W =
          i.val * ((len + W - 1) / W) + j by omega]
      exact ih (fun i => bits i.succ) i hj

/-- The input-array address in `tabulateInput`. -/
theorem tabulate_input_array {W d q μ r : ℕ} (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) :
    PackedTableAt W (Data.init (tabulateInput W tables) : Data r) 4 tables.1 := by
  intro j hj
  rw [show 4 + j = 3 + j + 1 by omega, Data.init_mem_succ, tabulateInput]
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  exact List.getD_append _ _ _ _ hj

/-- The factor-table addresses in `tabulateInput` follow the packed input array. -/
theorem tabulate_input_factors {W d q μ r : ℕ} (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (hW : 0 < W) (hq : 0 < q) (i : Fin d) :
    PackedTableAt W (Data.init (tabulateInput W tables) : Data r)
      (4 + tableWords W (q ^ d) + i.val * tableWords W (2 ^ μ * q)) (tables.2 i) := by
  intro j hj
  let A := tableWords W (q ^ d)
  let Φ := tableWords W (2 ^ μ * q)
  have hA := length_pack_eq_table_words hW (pow_pos hq d) tables.1
  have hΦ := length_pack_eq_table_words hW (Nat.mul_pos (by simp : 0 < 2 ^ μ) hq) (tables.2 i)
  have hΦ' : ((2 ^ μ * q + W - 1) / W) = Φ := by simpa only [pack, List.length_ofFn] using hΦ
  change (Data.init (tabulateInput W tables) : Data r).mem (4 + A + i.val * Φ + j) = _
  rw [show 4 + A + i.val * Φ + j = 3 + (A + i.val * Φ + j) + 1 by omega, Data.init_mem_succ,
    tabulateInput]
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by rw [hA]; change A ≤ A + i.val * Φ + j; omega), hA]
  rw [show A + i.val * Φ + j - A = i.val * Φ + j by omega, ← hΦ']
  exact pack_all_getD tables.2 i hj

/-- At the admitted widths the entire input fits, with room for scratch and output. -/
theorem tabulate_workspace_fits {W n : ℕ} (hW : logWidth 5 n ≤ W) :
    Fits W (4 * n + 8) := by
  have hN := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpow : 2 ^ (Nat.log 2 n + 1 + 4) ≤ 2 ^ W :=
    Nat.pow_le_pow_right (by decide) (by unfold logWidth at hW; omega)
  rw [pow_add] at hpow
  have hp2 : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := Nat.log 2 n); omega
  unfold Fits
  omega

/-- The tabulation input's header and all of its packed words fit. -/
theorem tabulate_input_fits {W d q μ : ℕ} (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (hW : 1 ≤ W) (hq : 0 < q) (hd : 0 < d)
    (hf : Fits W (4 * (q ^ d + d * (2 ^ μ * q) + 2 ^ (μ * d)) + 8)) :
    InputFits W (tabulateInput W tables) := by
  have hB : 1 ≤ 2 ^ (μ * d) := Nat.one_le_two_pow
  have hs : 0 < 2 ^ μ * q := Nat.mul_pos (by simp) hq
  have hsle : 2 ^ μ * q ≤ d * (2 ^ μ * q) := Nat.le_mul_of_pos_left _ hd
  have hqle : q ≤ 2 ^ μ * q := Nat.le_mul_of_pos_left _ (by simp)
  have hmule : μ ≤ 2 ^ μ * q :=
    (Nat.lt_two_pow_self (n := μ)).le.trans (Nat.le_mul_of_pos_right _ hq)
  have hdle : d ≤ d * (2 ^ μ * q) := Nat.le_mul_of_pos_right _ hs
  have hA := length_pack_le_self hW tables.1
  have hφ : (packAll W tables.2).length ≤ d * (2 ^ μ * q) := by
    rw [pack_all_length_eq]
    have h0 := length_pack_le_self hW (tables.2 ⟨0, hd⟩)
    simp only [pack, List.length_ofFn] at h0
    exact Nat.mul_le_mul_left _ h0
  refine ⟨hf.of_le ?_, ?_⟩
  · simp only [tabulateInput, List.length_append, List.length_cons, List.length_nil]
    omega
  · intro v hv
    simp only [tabulateInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl | rfl) | hv) | hv
    · exact hf.of_le (by omega)
    · exact hf.of_le (by omega)
    · exact hf.of_le (by omega)
    · exact pack_lt _ hv
    · obtain ⟨_, _, hv⟩ := List.mem_flatMap.1 hv
      exact pack_lt _ hv

end DesignPIR.Lib.Tables
