import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerRows.Lambda
import DesignPIR.Lib.RowPoly.FieldFlag
import DesignPIR.Lib.RowPoly.BinaryWeight
import DesignPIR.Proofs.prop_table_to_row
import DesignPIR.Proofs.lem_id_to_table
import DesignPIR.Proofs.lem_small_rows
import DesignPIR.Proofs.cor_finer_identity

/-! Proof of `thm:row-poly-finer`. -/

namespace DesignPIR

open Finset MvPolynomial Lib.FinerRows

private theorem exists_gap_one_product (D : ℕ) :
    ∃ P : MvPolynomial (Fin D) F2, IsRowPoly 1 P ∧ P.totalDegree = D ∧ entryDeg P = D := by
  classical
  let d : Fin D →₀ ℕ := Finsupp.indicator univ fun _ _ => 1
  let P : MvPolynomial (Fin D) F2 := ∏ i, X i
  have hd (i : Fin D) : d i = 1 := by simp [d]
  have hmon : P = MvPolynomial.monomial d (1 : F2) := by
    simpa only [pow_one] using
      (MvPolynomial.prod_X_pow (R := F2) (fun _ : Fin D => 1) univ)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro b
    constructor
    · change constantCoeff (translate P b) = _
      simp [translate, P, map_prod]
    · intro β _ ⟨hpos, hlt⟩
      omega
  · rw [hmon, totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
    simp [hd]
  · have hw : wt 1 = 1 := Lib.RowPoly.wt_two_pow 0
    simp [entryDeg, hmon, support_monomial, one_ne_zero, hd, hw]

theorem thm_row_poly_finer : Statements.thm_row_poly_finer := by
  intro h D hh hD
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by positivity
  have hlogD := Real.logb_nonneg (b := 2) (by norm_num) hDreal
  have hΛ : 2 < finerLambda := finerLambda_spec.1.1
  by_cases hone : h = 1
  · subst h
    obtain ⟨P, hP, hdeg, hentry⟩ := exists_gap_one_product D
    exact ⟨P, hP, by rw [hdeg]; simp only [Nat.cast_one, mul_one, add_zero]; linarith,
      by rw [hentry]; omega⟩
  have hh₂ : 2 ≤ h := by omega
  let ν : ℤ := 2 * ⌈Real.logb 2 (36 * (D : ℝ) / 5)⌉
  let m : ℕ := (ν + 6 * (h : ℤ) - 13).toNat
  let ℓ : ℕ := ⌈finerLambda * h⌉₊ + h - 1
  have hν : 2 ≤ ν := by
    have hlog : 0 < Real.logb 2 (36 * (D : ℝ) / 5) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hc : (0 : ℤ) < ⌈Real.logb 2 (36 * (D : ℝ) / 5)⌉ := Int.lt_ceil.mpr (by simpa using hlog)
    dsimp [ν]
    omega
  have hmcast : (m : ℤ) = ν + 6 * (h : ℤ) - 13 := Int.toNat_of_nonneg (by omega)
  have hm : 1 ≤ m := by omega
  obtain ⟨hidentity, hmbound⟩ := cor_finer_identity h D m hh₂ hD
  obtain ⟨φ, _, hφ, _⟩ := Lib.RowPoly.exists_field_flag_profile (D := D) hm
  have hfield := hidentity hmcast.ge (GaloisField 2 m) (GaloisField.finrank 2 (by omega)) 1 φ hφ
  obtain ⟨W, hW⟩ := lem_id_to_table h D m hh hD hm φ hφ hfield
  obtain ⟨P, hP, hdegree, hentry⟩ := prop_table_to_row h D m ℓ hh hD hm W hW
    (fun D' hD' hmin => (lem_small_rows h D' hh₂ hD' (hmin.trans (min_le_left _ _))).2)
  have hℓ := (lem_small_rows h 1 hh₂ le_rfl (by omega)).1
  change (ℓ : ℝ) < (finerLambda + 1) * h at hℓ
  have hhreal : (0 : ℝ) < h := by positivity
  have hΛupper : finerLambda + 1 ≤ 8 := by linarith only [finerLambda_bounds.2]
  have hℓbound : ℓ ≤ 8 * h := by
    have hb := hℓ.le.trans (mul_le_mul_of_nonneg_right hΛupper hhreal.le)
    exact_mod_cast hb
  refine ⟨P, hP, ?_, hentry.trans (Nat.add_le_add_left hℓbound D)⟩
  have hmain : (0 : ℝ) ≤ (7 + finerLambda) * (h : ℝ) + 3 * Real.logb 2 D :=
    add_nonneg (mul_nonneg (by linarith only [hΛ]) hhreal.le) (mul_nonneg (by norm_num) hlogD)
  by_cases h0 : P.totalDegree = 0
  · simpa [h0] using hmain
  have hdegpos : (0 : ℝ) < P.totalDegree := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hcast : (P.totalDegree : ℝ) ≤ 2 ^ ℓ * D * 2 ^ (m - 1) := by exact_mod_cast hdegree
  calc
    Real.logb 2 P.totalDegree ≤ Real.logb 2 ((2 : ℝ) ^ ℓ * D * 2 ^ (m - 1)) :=
      Real.logb_le_logb_of_le (by norm_num) hdegpos hcast
    _ = ℓ + Real.logb 2 D + ((m : ℝ) - 1) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) hDpos.ne',
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, mul_one, Nat.cast_sub hm, Nat.cast_one]
    _ ≤ (7 + finerLambda) * (h : ℝ) + 3 * Real.logb 2 D + 0 := by
      linarith only [hℓ, hmbound hmcast]

end DesignPIR
