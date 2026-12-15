import DesignPIR.Lib.Main.CommunicationBound
import DesignPIR.Proofs.thm_main_design
import DesignPIR.Lib.Legacy.Proofs.thm_design_to_pir

/-! Proof of `thm:main`, two-server PIR (stated in “Two-server PIR”, proved at the end of “A schedule for any slope”). -/

namespace DesignPIR

open Lib.Main

theorem thm_main : Statements.thm_main := by
  refine ⟨gamma24_div_two_lt, ?_⟩
  obtain ⟨f, hf, hdesign⟩ := thm_main_design
  refine ⟨fun n => f n + 1, add_one_isLittleO_of_isBigO hf, ?_⟩
  intro n hn
  obtain ⟨w, hw, G, hG, hcost⟩ := hdesign n hn
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hn_pow : n ≤ 2 ^ w := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num) hn_pos).mp hw
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  obtain ⟨P, hcorrect, hprivate, hanswers, hreconstruction, hlengths⟩ :=
    Legacy.thm_design_to_pir w G hG G.querySets G.answerSets (Finset.Subset.refl _)
      (Finset.Subset.refl _) n hn_pow
  refine ⟨P, hcorrect, hprivate, hanswers, hreconstruction, ?_⟩
  have hcomm : P.comm = 2 * (cost 2 G.querySets + cost 2 G.answerSets) := by
    rw [Scheme.comm, Fin.sum_univ_two, (hlengths 0).1, (hlengths 0).2,
      (hlengths 1).1, (hlengths 1).2, two_mul]
  calc
    Real.logb 2 P.comm ≤ Real.logb 2 (cost 2 G.querySets + cost 2 G.answerSets) + 1 := by
      rw [hcomm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
      exact logb_two_mul_le_add_one _
    _ ≤ gamma 24 / 2 * loglog n ^ 2 + (f n + 1) := by
      rw [← add_assoc]
      exact add_le_add_left hcost 1

end DesignPIR
