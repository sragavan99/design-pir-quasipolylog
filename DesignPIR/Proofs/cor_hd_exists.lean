import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.Interpolation

namespace DesignPIR

open Finset

theorem cor_hd_exists : Statements.cor_hd_exists := by
  classical
  intro h D m hh hD hm hb V _ _ _ hdim e φ hφ
  obtain ⟨flag, hflag⟩ := Lib.RowPoly.exists_flag_mem_one e φ hφ
  have hprof : Lib.RowPoly.has_profile_bound (I := Fin D) flag (fun _ => φ) D := by
    intro j
    cases j with
    | zero =>
      have hne : φ ≠ 0 := by
        intro h0
        exact zero_ne_one (by simpa only [h0, LinearMap.zero_apply] using hφ)
      simp only [Lib.RowPoly.outsideCount, flag.subspace_zero, Submodule.mem_bot, hne,
        not_false_eq_true, filter_true, card_univ, Fintype.card_fin, pow_zero, mul_one, le_refl]
    | succ j =>
      have hj : φ ∈ flag.subspace j.succ :=
        flag.monotone_subspace (Nat.succ_le_succ (Nat.zero_le j)) hflag
      simp only [Lib.RowPoly.outsideCount, hj, not_true_eq_false, filter_false, card_empty,
        Nat.cast_zero, zero_mul, Nat.cast_nonneg]
  obtain ⟨E, hdet, hagree⟩ := Lib.RowPoly.exists_general_interpolation (h - 1) V (Fin D) flag
    (e, fun _ => φ) D hprof (by rwa [hdim])
  refine ⟨E, hh, by simpa using hD, hφ, fun t ht => ?_, fun X _ _ g hg => ?_⟩
  · have := hdet t ht
    simpa [detectionCount, Lib.RowPoly.detectionCount, hammingWeight,
      Lib.RowPoly.hammingWeight, hammingNorm] using this
  · have := hagree X g hg
    simpa [evaluationSum, Lib.RowPoly.evaluationSum] using this

end DesignPIR
