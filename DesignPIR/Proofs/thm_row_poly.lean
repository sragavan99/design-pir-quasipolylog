import DesignPIR.Statements.Main
import DesignPIR.Lib.RowPoly.CodeMatrix
import DesignPIR.Lib.RowPoly.CodePolynomial
import DesignPIR.Lib.RowPoly.Interpolation
import DesignPIR.Lib.RowPoly.LetterWeights
import DesignPIR.Lib.RowPoly.WordPolynomials

/-! Proof of `thm:row-poly`, following the code, word and interpolation constructions of the section “Row polynomials”. -/

namespace DesignPIR.Lib.RowPoly

private lemma exists_interpolation_dimension (h D : ℕ) (hh : 1 ≤ h) (hD : 1 ≤ D) :
    ∃ m : ℕ, 1 ≤ m ∧ (256 : ℝ) ^ (h - 1) * D ≤ (Real.sqrt 2) ^ m ∧
      2 ^ (8 * h) * D * 2 ^ (m - 1) ≤ 2 ^ (24 * h) * D ^ 3 := by
  let r := 8 * (h - 1) + (D.log2 + 1)
  have hD₀ : D ≠ 0 := by omega
  have hr : 1 ≤ 2 * r := by dsimp [r]; omega
  refine ⟨2 * r, hr, ?_, ?_⟩
  · have hpow : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [pow_mul, hpow]
    calc
      (256 : ℝ) ^ (h - 1) * D ≤ 256 ^ (h - 1) * 2 ^ (D.log2 + 1) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_log2_self.le) (by positivity)
      _ = 2 ^ r := by
        rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add]
  · have hsmall : 2 ^ D.log2 ≤ D := Nat.log2_self_le hD₀
    have hexponent : 8 * h + 16 * (h - 1) + 2 ≤ 24 * h := by omega
    calc
      2 ^ (8 * h) * D * 2 ^ (2 * r - 1) ≤ 2 ^ (8 * h) * D * 2 ^ (2 * r) := by
        gcongr
        omega
      _ = 2 ^ (8 * h + 16 * (h - 1) + 2) * D * (2 ^ D.log2) ^ 2 := by
        have : 2 * r = 16 * (h - 1) + 2 + D.log2 * 2 := by dsimp [r]; omega
        simp only [this, pow_add, ← pow_mul (2 : ℕ) D.log2 2]
        ac_rfl
      _ ≤ 2 ^ (24 * h) * D * D ^ 2 := by gcongr
      _ = 2 ^ (24 * h) * D ^ 3 := by ring

end DesignPIR.Lib.RowPoly

namespace DesignPIR

theorem thm_row_poly : Statements.thm_row_poly := by
  intro h D hh hD
  obtain ⟨m, hm, hprofile, hdegree⟩ := Lib.RowPoly.exists_interpolation_dimension h D hh hD
  obtain ⟨φ, L, hφ, hL⟩ := Lib.RowPoly.exists_field_interpolation_identity hm hprofile
  obtain ⟨words, hw⟩ := Lib.RowPoly.exists_word_family_of_interpolation_identity hh hD hm φ hφ L hL
  obtain ⟨P, hP, htotal, hentry⟩ :=
    Lib.RowPoly.exists_rowPoly_of_wordFamily (ℓ := 8 * h) hh hD hm words hw
      (fun d hd hdh _ => by
        obtain ⟨A, hA⟩ := Lib.RowPoly.exists_code_matrix_min_distance h d hd hdh
        exact Lib.RowPoly.exists_row_poly_of_code_matrix hh A hA)
  exact ⟨P, hP, htotal.trans hdegree, hentry⟩

end DesignPIR
