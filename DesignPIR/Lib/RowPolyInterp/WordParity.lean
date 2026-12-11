import DesignPIR.Defs.RowPolyMore
import DesignPIR.Lib.RowPoly.BinaryWeight

/-! Coefficients of the shifted word monomials in the word family. -/

namespace DesignPIR.Lib.RowPolyInterp

open Finset MvPolynomial

private theorem letterExponent_injective (m : ℕ) : Function.Injective (@letterExponent m) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (pow_ne_zero _ (by decide) h.symm).elim
  · exact (pow_ne_zero _ (by decide) h).elim
  · congr
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) h)

private noncomputable def wordExponents {D m : ℕ} (ℓ : ℕ) (θ : Word D m) (S : Finset (Fin D)) :
    Fin D →₀ ℕ :=
  Finsupp.indicator S fun i _ => 2 ^ ℓ * letterExponent (θ i)

private theorem wordExponents_support {D m : ℕ} (ℓ : ℕ) (θ : Word D m)
    {S : Finset (Fin D)} (hS : S ⊆ univ \ blankRows θ) :
    (wordExponents ℓ θ S).support = S := by
  apply Subset.antisymm (Finsupp.support_indicator_subset _ _)
  intro i hi
  have hnonblank : θ i ≠ none := by
    simpa [blankRows] using (mem_sdiff.mp (hS hi)).2
  apply Finsupp.mem_support_iff.mpr
  change Finsupp.indicator S (fun j _ => 2 ^ ℓ * letterExponent (θ j)) i ≠ 0
  rw [Finsupp.indicator_of_mem hi]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (fun hzero => hnonblank
    (letterExponent_injective m (a₂ := none) hzero))

/-- The coefficient only records whether the word prescribes each nonzero exponent of the
monomial. Every prescribing word has the same contribution from the complementary rows. -/
private theorem coeff_shifted_word {D m : ℕ} (ℓ : ℕ)
    (θ : Word D m) (b : Fin D → F2) (β : Fin D →₀ ℕ) :
    (C (∏ i ∈ blankRows θ, b i) * ∏ i ∈ univ \ blankRows θ,
      ((X i : MvPolynomial (Fin D) F2) ^ (2 ^ ℓ * letterExponent (θ i)) + C (b i))).coeff β =
      if β.support ⊆ univ \ blankRows θ ∧ wordExponents ℓ θ β.support = β
      then ∏ i ∈ univ \ β.support, b i else 0 := by
  classical
  have hexpand :
      C (∏ i ∈ blankRows θ, b i) * ∏ i ∈ univ \ blankRows θ,
        ((X i : MvPolynomial (Fin D) F2) ^ (2 ^ ℓ * letterExponent (θ i)) + C (b i)) =
      ∑ S ∈ (univ \ blankRows θ).powerset,
        MvPolynomial.monomial (wordExponents ℓ θ S) (∏ i ∈ univ \ S, b i) := by
    rw [Finset.prod_add, mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [MvPolynomial.prod_X_pow, ← map_prod, mul_comm _ (C _), C_mul_monomial,
      mul_one, C_mul_monomial]
    congr 1
    have hBS : blankRows θ ⊆ univ \ S := by
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _, fun hiS => ?_⟩
      exact (mem_sdiff.mp (mem_powerset.mp hS hiS)).2 hi
    have heq : (univ \ blankRows θ) \ S = (univ \ S) \ blankRows θ := by
      ext i
      simp only [mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq, mul_comm, prod_sdiff hBS]
  rw [hexpand, coeff_sum]
  simp only [coeff_monomial]
  by_cases h : β.support ⊆ univ \ blankRows θ ∧ wordExponents ℓ θ β.support = β
  · rw [ite_eq_left h, sum_eq_single_of_mem β.support (mem_powerset.mpr h.1)]
    · rw [ite_eq_left h.2]
    · intro S hS hne
      refine ite_eq_right fun he => hne ?_
      rw [← he, wordExponents_support ℓ θ (mem_powerset.mp hS)]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro S hS
    refine ite_eq_right fun he => h ?_
    have heS : β.support = S := by
      rw [← he, wordExponents_support ℓ θ (mem_powerset.mp hS)]
    exact ⟨heS ▸ mem_powerset.mp hS, by rwa [heS]⟩

noncomputable section

/-- A word is counted at an exponent when its selected letters exactly generate it. -/
def matchingWords {D m : ℕ} (ℓ : ℕ) (W : Finset (Word D m)) (β : Fin D →₀ ℕ) :
    Finset (Word D m) :=
  W.filter fun θ => β.support ⊆ univ \ blankRows θ ∧ wordExponents ℓ θ β.support = β

theorem coeff_sum_shifted_words {D m : ℕ} (ℓ : ℕ) (W : Finset (Word D m))
    (b : Fin D → F2) (β : Fin D →₀ ℕ) :
    (∑ θ ∈ W, C (∏ i ∈ blankRows θ, b i) * ∏ i ∈ univ \ blankRows θ,
      ((X i : MvPolynomial (Fin D) F2) ^ (2 ^ ℓ * letterExponent (θ i)) + C (b i))).coeff β =
      ((matchingWords ℓ W β).card : F2) * ∏ i ∈ univ \ β.support, b i := by
  classical
  rw [coeff_sum]
  simp_rw [coeff_shifted_word]
  rw [← sum_filter]
  simp only [matchingWords, sum_const, nsmul_eq_mul]

@[simp] theorem matchingWords_zero {D m : ℕ} (ℓ : ℕ) (W : Finset (Word D m)) :
    matchingWords ℓ W 0 = W := by
  have hexp (θ : Word D m) : wordExponents ℓ θ ∅ = 0 := by
    ext i
    exact Finsupp.indicator_of_notMem (notMem_empty i) _
  simp [matchingWords, hexp]

theorem matchingWords_even {h D m : ℕ} (ℓ : ℕ) (hm : 1 ≤ m) (W : Finset (Word D m))
    (hw : is_word_family h W) (β : Fin D →₀ ℕ) (hβ : β ≠ 0)
    (hwt : wt (∑ i, β i) < h) :
    ((matchingWords ℓ W β).card : F2) = 0 := by
  classical
  by_cases hnonempty : (matchingWords ℓ W β).Nonempty
  · obtain ⟨θ, hθ⟩ := hnonempty
    obtain ⟨_, hS, hexp⟩ := mem_filter.mp hθ
    let c (i : Fin D) : Fin m := (θ i).getD ⟨0, hm⟩
    have hletters {i : Fin D} (hi : i ∈ β.support) : θ i = some (c i) := by
      have hnonblank : θ i ≠ none := by
        simpa [blankRows] using (mem_sdiff.mp (hS hi)).2
      cases hij : θ i with
      | none => exact (hnonblank hij).elim
      | some j => simp only [c, hij, Option.getD_some]
    have hfilter : matchingWords ℓ W β = W.filter (fun φ => ∀ i ∈ β.support, φ i = some (c i)) := by
      ext φ
      simp only [matchingWords, mem_filter, and_congr_right_iff]
      intro _
      constructor
      · intro ⟨_, hexp'⟩ i hi
        have he := DFunLike.congr_fun (hexp'.trans hexp.symm) i
        simp only [wordExponents, Finsupp.indicator_of_mem hi] at he
        exact (letterExponent_injective m (mul_left_cancel₀ (pow_ne_zero ℓ (by decide)) he)).trans
          (hletters hi)
      · intro hagree
        refine ⟨?_, Eq.trans ?_ hexp⟩
        · intro i hi
          simp [blankRows, hagree i hi]
        · ext i
          by_cases hi : i ∈ β.support
          · simp only [wordExponents, Finsupp.indicator_of_mem hi, hagree i hi, hletters hi]
          · simp only [wordExponents, Finsupp.indicator_of_notMem hi]
    have hsum : (∑ i, β i) = 2 ^ ℓ * ∑ i ∈ β.support, letterExponent (some (c i)) := by
      conv_lhs => rw [← hexp]
      rw [← (wordExponents ℓ θ β.support).sum_fintype (fun _ e => e) (fun _ => rfl),
        Finsupp.sum, wordExponents_support ℓ θ hS, mul_sum]
      exact sum_congr rfl fun i hi => by
        simp only [wordExponents, Finsupp.indicator_of_mem hi, hletters hi]
    have hweight : wt (∑ i ∈ β.support, letterExponent (some (c i))) < h := by
      simpa only [hsum, RowPoly.wt_two_pow_mul] using hwt
    rw [hfilter, hw.2.2.2.2.2 β.support c (Finsupp.support_nonempty_iff.mpr hβ) hweight]
  · rw [not_nonempty_iff_eq_empty.mp hnonempty, card_empty, Nat.cast_zero]

end

end DesignPIR.Lib.RowPolyInterp
