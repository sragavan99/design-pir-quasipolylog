import DesignPIR.Defs.Tasks

namespace DesignPIR.Lib.Tasks

open Finset

variable {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet] {D w : ℕ}

/-- Extending by zeros on arrays and by point selectors on the new positions preserves the
product-task sum. -/
theorem sum_padArray_mul_prod_padSelectors (h : D ≤ w) (diamond : Alphabet)
    (ξ : (Fin D → Alphabet) → F2) (τ : Fin D → Alphabet → F2) :
    (∑ z : Fin w → Alphabet, padArray h diamond ξ z * ∏ p, padSelectors h diamond τ p (z p)) =
      ∑ z : Fin D → Alphabet, ξ z * ∏ p, τ p (z p) := by
  let index : Fin D ⊕ Fin (w - D) ≃ Fin w := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  let words : ((Fin D → Alphabet) × (Fin (w - D) → Alphabet)) ≃ (Fin w → Alphabet) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr index (Equiv.refl _))
  have cast_left (p : Fin D) :
      Fin.cast (Nat.add_sub_of_le h) (Fin.castAdd (w - D) p) = Fin.castLE h p := by
    apply Fin.ext
    rfl
  have words_left (z : (Fin D → Alphabet) × (Fin (w - D) → Alphabet)) (p : Fin D) :
      words z (Fin.castLE h p) = z.1 p := by
    rw [← cast_left p]
    simp [words, index, finCongr, Equiv.sumArrowEquivProdArrow]
  have words_right (z : (Fin D → Alphabet) × (Fin (w - D) → Alphabet)) (p : Fin (w - D)) :
      words z (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd D p)) = z.2 p := by
    simp [words, index, finCongr, Equiv.sumArrowEquivProdArrow]
  have selectors (z : (Fin D → Alphabet) × (Fin (w - D) → Alphabet))
      (hz : ∀ p, z.2 p = diamond) :
      (∏ p : Fin w, padSelectors h diamond τ p (words z p)) = ∏ p : Fin D, τ p (z.1 p) := by
    rw [← Fin.prod_congr' (fun p => padSelectors h diamond τ p (words z p)) (Nat.add_sub_of_le h),
      Fin.prod_univ_add]
    simp only [cast_left, words_left, words_right]
    have hsLeft (p : Fin D) : padSelectors h diamond τ (Fin.castLE h p) = τ p := by
      rw [← cast_left]
      simp [padSelectors]
    have hsRight (p : Fin (w - D)) :
        padSelectors h diamond τ (Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd D p)) (z.2 p) = 1 := by
      simp [padSelectors, pointSelectors, hz p]
    simp only [hsLeft, hsRight, Finset.prod_const_one, mul_one]
  calc
    _ = ∑ z : (Fin D → Alphabet) × (Fin (w - D) → Alphabet),
        if z.2 = fun _ => diamond then ξ z.1 * ∏ p, τ p (z.1 p) else 0 := by
      symm
      apply Fintype.sum_equiv words
      intro z
      have hz : (∀ p, z.2 p = diamond) ↔ z.2 = fun _ => diamond := ⟨funext, congrFun⟩
      by_cases he : ∀ p, z.2 p = diamond
      · simp only [ite_eq_left (hz.mp he), padArray, words_right, ite_eq_left he, words_left, selectors z he]
      · simp only [ite_eq_right (mt hz.mpr he), padArray, words_right, ite_eq_right he, zero_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Zero padding of an array is a linear map. -/
def padArrayLinear (h : D ≤ w) (diamond : Alphabet) :
    ((Fin D → Alphabet) → F2) →ₗ[F2] (Fin w → Alphabet) → F2 where
  toFun := padArray h diamond
  map_add' ξ η := by
    funext z
    simp only [padArray, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a ξ := by
    funext z
    simp only [padArray, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

end DesignPIR.Lib.Tasks
