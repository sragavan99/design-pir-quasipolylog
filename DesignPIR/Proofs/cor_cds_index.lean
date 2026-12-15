import DesignPIR.Proofs.def_cds_claim
import DesignPIR.Lib.Legacy.Proofs.thm_cds_2party
import DesignPIR.Proofs.thm_main_design
import DesignPIR.Lib.Main.CommunicationBound

namespace DesignPIR

open Filter

theorem cor_cds_index : Statements.cor_cds_index := by
  obtain ⟨f, hf, hdesign⟩ := thm_main_design
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((Lib.Main.add_one_isLittleO_of_isBigO hf).bound (by norm_num : (0 : ℝ) < 1))
  let K : ℝ := max 1 (gamma 24 / 2 + 1)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, max 2 n₀, hK, le_max_left _ _, ?_⟩
  intro n hn
  have hn₂ : 2 ≤ n := (le_max_left 2 n₀).trans hn
  obtain ⟨w, hw, F, hF, hcost⟩ := hdesign n hn₂
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hpow : n ≤ 2 ^ w := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num) hn_pos).mp hw
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  have hw_pos : 1 ≤ w := by
    by_contra! hw_pos
    have hw_zero : w = 0 := by omega
    simp [hw_zero] at hpow
    omega
  have hcard : Fintype.card F2 = 2 := ZMod.card 2
  obtain ⟨P, hc, hp, ha, hq⟩ := Legacy.thm_cds_2party w hw_pos F F.querySets F.answerSets
    hF (Finset.Subset.refl _) (Finset.Subset.refl _) F2 hcard.ge
  obtain ⟨_, hpad⟩ := def_cds_claim F2 w n hw_pos (by simpa only [hcard] using hpow)
  obtain ⟨R, _, hlen, _, _, hRc, hRp⟩ := hpad P
  refine ⟨R, hRc hc, hRp hp, ?_⟩
  let C := cost 2 F.querySets + cost 2 F.answerSets
  have hcomm : R.comm = C + 1 := by
    rw [CDSProtocol.comm, hlen, Fintype.sum_option, Fin.sum_univ_one, ha, hq, hcard]
    dsimp only [C]
    ac_rfl
  have herror : f n + 1 ≤ loglog n ^ 2 := by
    have h := hn₀ n ((le_max_right 2 n₀).trans hn)
    simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg (loglog n))] at h
    exact (le_abs_self (f n + 1)).trans h
  have hbound : Real.logb 2 (C : ℝ) + 1 ≤ K * loglog n ^ 2 := by
    calc
      _ ≤ (gamma 24 / 2 + 1) * loglog n ^ 2 := by
        have hlog : Real.logb 2 (C : ℝ) ≤ gamma 24 / 2 * loglog n ^ 2 + f n := by
          simpa only [C, Nat.cast_add] using hcost
        linarith only [hlog, herror]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  rw [hcomm, Nat.cast_add, Nat.cast_one]
  by_cases hzero : C = 0
  · rw [hzero, Nat.cast_zero, zero_add]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hK.le (sq_nonneg _))
  · have hC : 1 ≤ (C : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hzero)
    have hdbl_pos : 0 < 2 * (C : ℝ) := by positivity
    calc
      (C : ℝ) + 1 ≤ 2 * (C : ℝ) := by linarith only [hC]
      _ ≤ _ := (Real.logb_le_iff_le_rpow (by norm_num) hdbl_pos).mp
        ((Lib.Main.logb_two_mul_le_add_one _).trans hbound)

end DesignPIR
