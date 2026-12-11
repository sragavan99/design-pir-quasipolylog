import DesignPIR.Proofs.cor_cds_index
import DesignPIR.Lib.CdsIndex.Reinput

namespace DesignPIR

open Lib.CdsIndex

theorem cor_cds_pred : Statements.cor_cds_pred := by
  classical
  obtain ⟨K, n₀, hK, hn₀, hindex⟩ := cor_cds_index
  have hbase : (1 : ℝ) < 2 := by norm_num
  have one_le_logb {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Real.logb 2 k := by
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) (by exact_mod_cast hk)
  have hN := one_le_logb hn₀
  refine ⟨K * Real.logb 2 n₀ ^ 2, mul_pos hK (pow_pos (zero_lt_one.trans_le hN) _), ?_⟩
  intro v hv v₁ v₂ _ hv₂ f
  let w := max v n₀
  have hn : n₀ ≤ 2 ^ w := (le_max_right v n₀).trans w.lt_two_pow_self.le
  obtain ⟨P, hcorrect, hprivate, hcomm⟩ := hindex (2 ^ w) hn
  have hcard : Fintype.card (Bits v₂) ≤ Fintype.card (Fin (2 ^ w)) := by
    simp only [Bits, Fintype.card_pi_const, ZMod.card, Fintype.card_fin]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (hv₂.trans (le_max_left v n₀))
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le hcard
  let mapInput : (j : Option (Fin 1)) →
      TwoPartyInputs (Bits v₁) (Bits v₂) j → TwoPartyInputs (Bits (2 ^ w)) (Fin (2 ^ w)) j
    | none, x => fun i => ∑ y : Bits v₂, if embed y = i then f (x, y) else 0
    | some _, y => embed y
  have hpredicate (x : (j : Option (Fin 1)) → TwoPartyInputs (Bits v₁) (Bits v₂) j) :
      indexPredicate (2 ^ w) (fun j => mapInput j (x j)) = f (x none, x (some 0)) := by
    change (∑ y : Bits v₂, if embed y = embed (x (some 0)) then f (x none, y) else 0) =
      f (x none, x (some 0))
    simp only [embed.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨reinput P mapInput, reinput_correct P mapInput hpredicate hcorrect,
    reinput_private P mapInput hpredicate hprivate, ?_⟩
  change (P.comm : ℝ) ≤ _
  have hv_log := one_le_logb hv
  have hw_log : Real.logb 2 w ≤ Real.logb 2 n₀ * Real.logb 2 v := by
    rcases le_total v n₀ with h | h
    · rw [show w = n₀ from max_eq_right h]
      exact le_mul_of_one_le_right (zero_le_one.trans hN) hv_log
    · rw [show w = v from max_eq_left h]
      exact le_mul_of_one_le_left (zero_le_one.trans hv_log) hN
  have hw_log_nonneg : 0 ≤ Real.logb 2 w :=
    zero_le_one.trans (one_le_logb (hv.trans (le_max_left v n₀)))
  have hloglog : loglog (2 ^ w) = Real.logb 2 w := by
    rw [loglog, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one hbase, mul_one]
  have hexponent :
      K * loglog (2 ^ w) ^ 2 ≤ Real.logb 2 v * (K * Real.logb 2 n₀ ^ 2 * Real.logb 2 v) := by
    rw [hloglog]
    calc
      _ ≤ K * (Real.logb 2 n₀ * Real.logb 2 v) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_log_nonneg hw_log 2) hK.le
      _ = _ := by ring
  have hv_pos : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  calc
    _ ≤ (2 : ℝ) ^ (K * loglog (2 ^ w) ^ 2) := hcomm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 v * (K * Real.logb 2 n₀ ^ 2 * Real.logb 2 v)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
    _ = _ := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num)
        (by norm_num) hv_pos]

end DesignPIR
