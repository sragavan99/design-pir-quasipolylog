import DesignPIR.Proofs.thm_t_private
import DesignPIR.Lib.Legacy.Proofs.lem_cyclic_compile
import DesignPIR.Statements.Codes
import DesignPIR.Lib.Legacy.Statements.Codes
import DesignPIR.Lib.CodeCors.Bounds
import DesignPIR.Lib.CodeCors.DPF

namespace DesignPIR

open Lib.CodeCors

theorem cor_3dpf : Statements.cor_3dpf := by
  obtain ⟨K, n₀, h⟩ := thm_t_private 2 (by decide)
  refine ⟨8 * max K 1, max n₀ 2, by have := le_max_right K (1 : ℝ); linarith, ?_⟩
  intro n hn ℓ hℓ
  have hn4 : 4 ≤ n := by omega
  have hn₀ : n₀ ≤ n + 1 := by omega
  obtain ⟨G, hG, hL, T, hT, hheight, leaves, e, P, hPc, hPp, hPl, hPr, hLeaves, hSeed, hComm⟩ :=
    h (n + 1) (by omega)
  obtain ⟨Q, hQc, hQp, hQx, _, _, hQlen⟩ :=
    Legacy.lem_cyclic_compile (n + 1) P (by omega) hPc hPp hPr
  have hquery (b : Fin 3) : Q.qlen b ≤ P.comm := by
    rw [hQlen]
    unfold Scheme.comm
    rw [Fin.sum_univ_three]
    fin_cases b <;> simp (config := { decide := true }) [Fin.reduceAdd] <;> omega
  have hcomm : (P.comm : ℝ) ≤ (2 : ℝ) ^ (K * loglog (n + 1) ^ 3) := by
    simpa only [show Nat.clog 2 (2 + 1) + 1 = 3 by decide] using hComm hn₀
  have hexp : K * loglog (n + 1) ^ 3 ≤ 8 * max K 1 * loglog n ^ 3 := by
    have hy : 0 ≤ loglog (n + 1) := zero_le_one.trans (one_le_loglog (by omega))
    calc
      _ ≤ max K 1 * loglog (n + 1) ^ 3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max K 1 * (2 * loglog n) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy (loglog_succ_le hn4) _) (zero_le_one.trans (le_max_right _ _))
      _ = _ := by ring
  obtain ⟨D, hDc, hDp, hlen⟩ := exists_vector_dpf ℓ (by omega : 1 ≤ n) (by decide) Q hQc hQp hQx
  have hlen' : D.keySize ≤ ℓ * P.comm := by
    apply dpf_keySize_le
    intro b i g ω
    rw [hlen]
    exact Nat.mul_le_mul_left ℓ (hquery b)
  refine ⟨D, hDc, hDp, ?_⟩
  calc
    (D.keySize : ℝ) ≤ (ℓ : ℝ) * P.comm := by exact_mod_cast hlen'
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcomm.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)) (by positivity)

end DesignPIR
