import DesignPIR.Proofs.thm_t_private
import DesignPIR.Lib.Legacy.Proofs.lem_cyclic_compile
import DesignPIR.Proofs.lem_smooth_code_compile

namespace DesignPIR

open Finset

theorem cor_3ldc : Statements.cor_3ldc := by
  obtain ⟨K, n₀, h⟩ := thm_t_private 2 (by decide)
  refine ⟨max K 0 + 2, max n₀ 2, by positivity, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn₀ : n₀ ≤ n := by omega
  obtain ⟨G, hG, hL, T, hT, hheight, leaves, e, P, hPc, hPp, hPl, hPr, hLeaves, hSeed, hComm⟩ :=
    h n hn2
  have hcomm : (P.comm : ℝ) ≤ (2 : ℝ) ^ (K * loglog n ^ 3) := by
    simpa only [show Nat.clog 2 (2 + 1) + 1 = 3 by decide] using hComm hn₀
  obtain ⟨m, hm, ⟨seed⟩⟩ := hSeed rfl
  obtain ⟨Q, hQc, hQp, hQx, ⟨maskSeed⟩, hQl, hQlen⟩ := Legacy.lem_cyclic_compile n P hn2 hPc hPp hPr
  have card_bits (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have card_Q : Fintype.card Q.Seed = 2 ^ (m + ∑ b, P.alen b) := by
    rw [Fintype.card_congr maskSeed, Fintype.card_prod, Fintype.card_congr seed, card_bits,
      Fintype.card_pi]
    simp_rw [card_bits]
    rw [Finset.prod_pow_eq_pow_sum, pow_add]
  have hlog : 1 ≤ loglog n := by
    have hbase : (1 : ℝ) < 2 := by norm_num
    have h2 : (2 : ℝ) ≤ Real.logb 2 n := by
      apply (Real.le_logb_iff_rpow_le hbase (by positivity)).mpr
      norm_num
      exact_mod_cast hn4
    unfold loglog
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) h2
  have he : 0 ≤ loglog n ^ 3 := by positivity
  have hexp : 1 ≤ (2 : ℝ) ^ (max K 0 * loglog n ^ 3) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (le_max_right _ _) he)
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * loglog n ^ 3) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 3])
  have hlog3 : Real.logb 2 3 ≤ 2 := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr
    norm_num
  obtain ⟨⟨C, d, hDe, hDs⟩, _⟩ :=
    lem_smooth_code_compile n 3 Q hn2 (by decide) hQc hQp (hQl hPl) hQx
  refine ⟨3 * Fintype.card Q.Seed, Nat.mul_pos (by decide) Fintype.card_pos, ?_, C, d, hDe, hDs⟩
  rw [card_Q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hm' : m + (∑ b, P.alen b) ≤ P.comm := by
    rw [Scheme.comm, Finset.sum_add_distrib]
    exact Nat.add_le_add_right hm _
  calc
    _ ≤ (P.comm : ℝ) + 2 := by
      have hmR : ((m + ∑ b, P.alen b : ℕ) : ℝ) ≤ P.comm := by exact_mod_cast hm'
      simpa only [add_comm] using add_le_add hlog3 hmR
    _ ≤ (2 : ℝ) ^ (max K 0 * loglog n ^ 3) + 2 :=
      add_le_add_left (hcomm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he))) _
    _ ≤ (2 : ℝ) ^ (max K 0 * loglog n ^ 3) * (2 : ℝ) ^ (2 * loglog n ^ 3) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hexp) (sub_nonneg.mpr hpow)]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← add_mul]

end DesignPIR
