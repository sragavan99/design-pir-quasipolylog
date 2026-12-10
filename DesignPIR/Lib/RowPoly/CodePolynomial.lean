import DesignPIR.Lib.RowPoly.Data
import DesignPIR.Lib.RowPoly.BinaryWeight
import DesignPIR.Proofs.lem_boolean_cube

/-! Row polynomials from binary codes with minimum distance (“Few rows: code polynomials”, `lem:code-poly`). -/

namespace DesignPIR.Lib.RowPoly

open Finset
open MvPolynomial (C X)

variable {h D ℓ : ℕ}

private theorem codeword_eq_of_near (hh : 1 ≤ h)
    {A : Matrix (Fin ℓ) (Fin D) F2}
    (hA : ∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b))
    {b b' : Fin D → F2} {z : Fin ℓ → F2}
    (hb : hammingDist z (A.mulVec b) < h) (hb' : hammingDist z (A.mulVec b') < h) :
    b = b' := by
  by_contra hne
  have hsub : b' + b ≠ 0 := by
    rwa [← ZModModule.neg_eq_self b, ← sub_eq_add_neg, sub_ne_zero, ne_comm]
  have hmin := hA (b' + b) hsub
  change 2 * h - 1 ≤ hammingNorm (A.mulVec (b' + b)) at hmin
  rw [Matrix.mulVec_add, add_comm, ← ZModModule.neg_eq_self (A.mulVec b),
    ← hammingDist_eq_hammingNorm] at hmin
  have hdist := hammingDist_triangle_left (A.mulVec b) (A.mulVec b') z
  omega

private noncomputable def codeDecoder (h : ℕ) (A : Matrix (Fin ℓ) (Fin D) F2)
    (z : Fin ℓ → F2) : F2 := by
  classical
  exact if H : ∃ b : Fin D → F2, hammingDist z (A.mulVec b) < h then ∏ i, H.choose i else 0

private theorem codeDecoder_eq_of_lt (hh : 1 ≤ h) {A : Matrix (Fin ℓ) (Fin D) F2}
    (hA : ∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b))
    {z : Fin ℓ → F2} {b : Fin D → F2} (hb : hammingDist z (A.mulVec b) < h) :
    codeDecoder h A z = ∏ i, b i := by
  classical
  have H : ∃ b : Fin D → F2, hammingDist z (A.mulVec b) < h := ⟨b, hb⟩
  unfold codeDecoder
  rw [dite_eq_left H, codeword_eq_of_near hh hA H.choose_spec hb]

private theorem hammingDist_ind_add {I : Type} [Fintype I] [DecidableEq I]
    (R : Finset I) (z : I → F2) : hammingDist (ind R + z) z = R.card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, ne_eq, add_eq_right]
  by_cases hi : i ∈ R <;> simp [ind, hi]

private theorem cubeCoeff_decoder_empty (hh : 1 ≤ h) {A : Matrix (Fin ℓ) (Fin D) F2}
    (hA : ∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b))
    (b : Fin D → F2) :
    cubeCoeff (fun x => codeDecoder h A (x + A.mulVec b)) ∅ = ∏ i, b i := by
  simp only [cubeCoeff, powerset_empty, sum_singleton]
  exact codeDecoder_eq_of_lt hh hA (by simpa only [hammingDist_ind_add, card_empty] using (show 0 < h by omega))

private theorem cubeCoeff_decoder_eq_zero (hh : 1 ≤ h) {A : Matrix (Fin ℓ) (Fin D) F2}
    (hA : ∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b))
    (b : Fin D → F2) {R : Finset (Fin ℓ)} (hR : 0 < R.card) (hRh : R.card < h) :
    cubeCoeff (fun x => codeDecoder h A (x + A.mulVec b)) R = 0 := by
  calc
    _ = ∑ S ∈ R.powerset, (∏ i, b i) := by
      apply sum_congr rfl
      intro S hS
      apply codeDecoder_eq_of_lt hh hA
      rw [hammingDist_ind_add]
      exact (card_le_card (mem_powerset.mp hS)).trans_lt hRh
    _ = 0 := by
      rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow]
      have htwo : ((2 : ℕ) : F2) = 0 := by decide
      rw [htwo, zero_pow hR.ne', zero_mul]

private noncomputable def shiftedCubeCoeff {I : Type} [Fintype I] [DecidableEq I]
    (c : Finset I → F2) (z : I → F2) (T : Finset I) : F2 :=
  ∑ R with T ⊆ R, c R * cubeMono (R \ T) z

/-- Expansion of a multilinear polynomial after adding a binary vector to its inputs. -/
private theorem sum_cubeProd_shift {I K : Type} [Fintype I] [DecidableEq I] [CommSemiring K]
    (f : F2 →+* K) (c : Finset I → F2) (z : I → F2) (x : I → K) :
    (∑ R : Finset I, f (c R) * ∏ j ∈ R, (x j + f (z j))) =
      ∑ T : Finset I, f (shiftedCubeCoeff c z T) * ∏ j ∈ T, x j := by
  have hpowerset (R : Finset I) : R.powerset = univ.filter (fun T => T ⊆ R) := by
    ext T
    simp
  simp_rw [prod_add, mul_sum, hpowerset, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  simp only [shiftedCubeCoeff, sum_filter, map_sum, sum_mul]
  refine sum_congr rfl fun R _ => ?_
  by_cases hTR : T ⊆ R
  · simp only [ite_eq_left hTR, map_mul, cubeMono, map_prod]
    ac_rfl
  · simp [hTR]

private theorem shiftedCubeCoeff_eq_cubeCoeff {I : Type} [Fintype I] [DecidableEq I]
    (g : (I → F2) → F2) (z : I → F2) :
    shiftedCubeCoeff (cubeCoeff g) z = cubeCoeff (fun x => g (x + z)) := by
  have h := (lem_boolean_cube.2.1 I F2 g).1
  apply (lem_boolean_cube.2.1 I F2 (fun x => g (x + z))).2.1
  intro x
  calc
    g (x + z) = ∑ R : Finset I, cubeCoeff g R * ∏ j ∈ R, (x j + z j) := by
      simpa only [cubeMono, smul_eq_mul, Pi.add_apply, mul_comm] using h (x + z)
    _ = _ := by
      simpa only [RingHom.id_apply, cubeMono, smul_eq_mul, mul_comm] using
        sum_cubeProd_shift (RingHom.id F2) (cubeCoeff g) z x

private noncomputable def codeForm (A : Matrix (Fin ℓ) (Fin D) F2) (j : Fin ℓ) :
    MvPolynomial (Fin D) F2 :=
  ∑ i, C (A j i) * X i ^ (2 ^ j.val)

private noncomputable def codePolynomial (A : Matrix (Fin ℓ) (Fin D) F2)
    (c : Finset (Fin ℓ) → F2) : MvPolynomial (Fin D) F2 :=
  ∑ R : Finset (Fin ℓ), C (c R) * ∏ j ∈ R, codeForm A j

private theorem translate_codeForm (A : Matrix (Fin ℓ) (Fin D) F2) (b : Fin D → F2)
    (j : Fin ℓ) :
    translate (codeForm A j) b = codeForm A j + C (A.mulVec b j) := by
  unfold translate codeForm
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  simp_rw [add_pow_char_pow (p := 2), ← map_pow C, ZMod.pow_card_pow, mul_add, sum_add_distrib]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]

private theorem translate_codePolynomial (A : Matrix (Fin ℓ) (Fin D) F2)
    (g : (Fin ℓ → F2) → F2) (b : Fin D → F2) :
    translate (codePolynomial A (cubeCoeff g)) b =
      codePolynomial A (cubeCoeff (fun x => g (x + A.mulVec b))) := by
  calc
    _ = ∑ R : Finset (Fin ℓ), C (cubeCoeff g R) * ∏ j ∈ R, (codeForm A j + C (A.mulVec b j)) := by
      have h := translate_codeForm A b
      simp only [translate] at h
      simp only [translate, codePolynomial, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, map_prod, h]
    _ = _ := by
      rw [sum_cubeProd_shift, shiftedCubeCoeff_eq_cubeCoeff]
      rfl

/-- The powers assigned to each variable by one choice of terms from the linear forms. -/
private noncomputable def codeExponent {R : Finset (Fin ℓ)} (v : R → Fin D) : Fin D →₀ ℕ :=
  ∑ j : R, Finsupp.single (v j) (2 ^ j.val.val)

private theorem prod_codeForm (A : Matrix (Fin ℓ) (Fin D) F2) (R : Finset (Fin ℓ)) :
    (∏ j ∈ R, codeForm A j) =
      ∑ v : R → Fin D, MvPolynomial.monomial (codeExponent v) (∏ j : R, A j.val (v j)) := by
  rw [← prod_coe_sort]
  simp only [codeForm, MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  exact AddMonoidAlgebra.prod_single _ _ _

private theorem mem_support_prod_codeForm {A : Matrix (Fin ℓ) (Fin D) F2}
    {R : Finset (Fin ℓ)} {β : Fin D →₀ ℕ} (hβ : β ∈ (∏ j ∈ R, codeForm A j).support) :
    ∃ v : R → Fin D, β = codeExponent v := by
  rw [prod_codeForm] at hβ
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp (MvPolynomial.support_sum hβ)
  exact ⟨v, mem_singleton.mp (MvPolynomial.support_monomial_subset hv)⟩

private theorem mem_support_codePolynomial {A : Matrix (Fin ℓ) (Fin D) F2}
    {c : Finset (Fin ℓ) → F2} {β : Fin D →₀ ℕ} (hβ : β ∈ (codePolynomial A c).support) :
    ∃ R : Finset (Fin ℓ), c R ≠ 0 ∧ ∃ v : R → Fin D, β = codeExponent v := by
  unfold codePolynomial at hβ
  obtain ⟨R, _, hR⟩ := mem_biUnion.mp (MvPolynomial.support_sum hβ)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hR
  exact ⟨R, left_ne_zero_of_mul hR,
    mem_support_prod_codeForm (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hR))⟩

private theorem sum_codeExponent {R : Finset (Fin ℓ)} (v : R → Fin D) :
    ∑ i : Fin D, codeExponent v i = ∑ j ∈ R, 2 ^ j.val := by
  simp only [codeExponent, Finset.sum_apply', Finsupp.single_apply]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  exact sum_coe_sort R (fun j : Fin ℓ => 2 ^ j.val)

private theorem sum_wt_codeExponent {R : Finset (Fin ℓ)} (v : R → Fin D) :
    ∑ i : Fin D, wt (codeExponent v i) = R.card := by
  classical
  let emb : R ↪ Fin ℓ := ⟨Subtype.val, Subtype.val_injective⟩
  have hwt (i : Fin D) : wt (codeExponent v i) = (univ.filter fun j => v j = i).card := by
    rw [← Finset.card_map emb, ← wt_sum_pow_two_finset]
    congr 1
    simp only [codeExponent, Finset.sum_apply', Finsupp.single_apply, sum_map, sum_filter]
    rfl
  simp only [hwt]
  rw [← card_eq_sum_card_fiberwise (s := (univ : Finset R)) (t := univ) (f := v)
    (fun _ _ => mem_univ _)]
  simp

private theorem constantCoeff_codeForm (A : Matrix (Fin ℓ) (Fin D) F2) (j : Fin ℓ) :
    (codeForm A j).constantCoeff = 0 := by
  simp only [codeForm, map_sum, map_mul, map_pow, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)),
    mul_zero, sum_const_zero]

private theorem constantCoeff_codePolynomial (A : Matrix (Fin ℓ) (Fin D) F2)
    (c : Finset (Fin ℓ) → F2) :
    (codePolynomial A c).constantCoeff = c ∅ := by
  simp only [codePolynomial, map_sum, map_mul, MvPolynomial.constantCoeff_C, map_prod,
    constantCoeff_codeForm]
  rw [sum_eq_single (∅ : Finset (Fin ℓ))]
  · simp
  · intro R _ hR
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hR
    rw [prod_eq_zero hj rfl, mul_zero]
  · simp

/-- A binary code of minimum distance at least `2h - 1` gives a row polynomial of gap `h`.
Coordinate `j` contributes a distinct power `2^j`, so it increases the entry degree by at most one. -/
theorem exists_row_poly_of_code_matrix (hh : 1 ≤ h) (A : Matrix (Fin ℓ) (Fin D) F2)
    (hA : ∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b)) :
    ∃ P : MvPolynomial (Fin D) F2,
      IsRowPoly h P ∧ P.totalDegree ≤ 2 ^ ℓ - 1 ∧ entryDeg P ≤ ℓ := by
  let g := codeDecoder h A
  let P := codePolynomial A (cubeCoeff g)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro b
    change (translate P b).constantCoeff = (∏ i, b i) ∧
      ∀ β ∈ (translate P b).support, ¬ (0 < wt (∑ i, β i) ∧ wt (∑ i, β i) < h)
    rw [show translate P b = codePolynomial A (cubeCoeff (fun x => g (x + A.mulVec b))) from
      translate_codePolynomial A g b, constantCoeff_codePolynomial]
    refine ⟨cubeCoeff_decoder_empty hh hA b, ?_⟩
    intro β hβ ⟨hpos, hlt⟩
    obtain ⟨R, hc, v, rfl⟩ := mem_support_codePolynomial hβ
    rw [sum_codeExponent, wt_sum_pow_two_finset] at hpos hlt
    exact hc (cubeCoeff_decoder_eq_zero hh hA b hpos hlt)
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    obtain ⟨R, _, v, rfl⟩ := mem_support_codePolynomial hβ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), sum_codeExponent]
    calc
      ∑ j ∈ R, 2 ^ j.val ≤ ∑ j : Fin ℓ, 2 ^ j.val := sum_le_sum_of_subset (subset_univ R)
      _ = 2 ^ ℓ - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        simpa using Nat.geomSum_eq (le_refl 2) ℓ
  · unfold entryDeg
    refine Finset.sup_le fun β hβ => ?_
    obtain ⟨R, _, v, rfl⟩ := mem_support_codePolynomial hβ
    rw [sum_wt_codeExponent]
    simpa only [Fintype.card_fin] using card_le_univ R

end DesignPIR.Lib.RowPoly
