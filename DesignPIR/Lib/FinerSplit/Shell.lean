import DesignPIR.Defs.Finer
import DesignPIR.Lib.BooleanCube.Coefficients

/-! The Boolean shell identity for powers of two. -/

namespace DesignPIR.Lib.FinerSplit

open Finset BooleanCube

private theorem cast_choose_two (n k : ℕ) :
    (n.choose k : F2) =
      ((n % 2).choose (k % 2) : F2) * ((n / 2).choose (k / 2) : F2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)

/-- At cardinality `2d - 1`, the degree-zero and degree-`d` monomials contribute
once to the shell sum, and the intermediate terms contribute an even number of times. -/
theorem shell_choose_cast (a s : ℕ) (hs : s ≤ 2 ^ a) :
    ((2 * 2 ^ a - 1 - s).choose (2 ^ a - s) : F2) =
      if s = 0 ∨ s = 2 ^ a then 1 else 0 := by
  induction a generalizing s with
  | zero =>
      have hcases : s = 0 ∨ s = 1 := by simp only [pow_zero] at hs; omega
      rcases hcases with rfl | rfl <;> decide
  | succ a ih =>
      rw [pow_succ] at hs ⊢
      let d : ℕ := 2 ^ a
      change s ≤ d * 2 at hs
      change ((2 * (d * 2) - 1 - s).choose (d * 2 - s) : F2) =
        if s = 0 ∨ s = d * 2 then 1 else 0
      have hpos : 0 < d := pow_pos (by decide) _
      rw [cast_choose_two]
      by_cases heven : s % 2 = 0
      · have ht₁ : (2 * (d * 2) - 1 - s) % 2 = 1 := by omega
        have ht₂ : (d * 2 - s) % 2 = 0 := by omega
        have ht₃ : (2 * (d * 2) - 1 - s) / 2 = 2 * d - 1 - s / 2 := by omega
        have ht₄ : (d * 2 - s) / 2 = d - s / 2 := by omega
        rw [ht₁, ht₂, ht₃, ht₄, Nat.choose_zero_right, Nat.cast_one, one_mul]
        rw [ih (s / 2) (by change s / 2 ≤ d; omega)]
        have hends : s / 2 = 0 ∨ s / 2 = 2 ^ a ↔ s = 0 ∨ s = d * 2 := by
          change s / 2 = 0 ∨ s / 2 = d ↔ s = 0 ∨ s = d * 2
          omega
        simp only [hends]
      · have ht₁ : (2 * (d * 2) - 1 - s) % 2 = 0 := by omega
        have ht₂ : (d * 2 - s) % 2 = 1 := by omega
        rw [ht₁, ht₂]
        have hends : ¬ (s = 0 ∨ s = d * 2) := by omega
        simp [hends]

section Projection

variable {α β Y : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
  [AddCommGroup Y] [Module F2 Y]

private theorem sum_projected_shell (a : ℕ) (T : Finset (α ⊕ β))
    (hT : T.card = 2 * 2 ^ a - 1) (coeff : Finset α → Y) :
    (∑ t ∈ T.powersetCard (2 ^ a), ∑ s : Finset α, cubeMono s (ind t.toLeft) • coeff s) =
      coeff ∅ + ∑ s ∈ T.toLeft.powersetCard (2 ^ a), coeff s := by
  classical
  let d : ℕ := 2 ^ a
  change (∑ t ∈ T.powersetCard d, ∑ s : Finset α, cubeMono s (ind t.toLeft) • coeff s) =
    coeff ∅ + ∑ s ∈ T.toLeft.powersetCard d, coeff s
  rw [sum_comm]
  have hzero : (∑ s : Finset α, if s = ∅ then coeff s else 0) = coeff ∅ := by simp
  have htop : (∑ s ∈ T.toLeft.powersetCard d, coeff s) =
      ∑ s : Finset α, if s ∈ T.toLeft.powersetCard d then coeff s else 0 := by
    rw [← sum_filter]
    congr 1
    ext s
    simp
  rw [← hzero, htop, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  simp_rw [cubeMono_ind, ite_smul, one_smul, zero_smul, ← map_inl_subset_iff_subset_toLeft]
  rw [← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul F2]
  by_cases hs : s ⊆ T.toLeft ∧ s.card ≤ d
  · have hsub : s.map Function.Embedding.inl ⊆ T :=
      map_inl_subset_iff_subset_toLeft.mpr hs.1
    rw [card_filter_powersetCard_subset _ _ _ hsub (by simpa using hs.2),
      card_map, hT, shell_choose_cast a s.card hs.2]
    have hd : 0 < d := pow_pos (by decide) _
    by_cases hempty : s = ∅
    · subst s
      simp [mem_powersetCard, Nat.ne_of_lt hd]
    · have hsne : s.card ≠ 0 := by simpa
      by_cases heq : s.card = d <;> simp [hempty, hsne, mem_powersetCard, hs.1, heq, d] at *
  · have hfilter : ((T.powersetCard d).filter (s.map Function.Embedding.inl ⊆ ·)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      rw [mem_filter, mem_powersetCard] at ht
      exact hs ⟨map_inl_subset_iff_subset_toLeft.mp (ht.2.trans ht.1.1),
        by simpa [ht.1.2] using card_le_card ht.2⟩
    have hsne : s ≠ ∅ := by
      rintro rfl
      exact hs (by simp)
    have hsnot : s ∉ T.toLeft.powersetCard d := by
      intro h
      have h' := mem_powersetCard.mp h
      exact hs ⟨h'.1, h'.2.le⟩
    simp [hfilter, hsne, hsnot]

end Projection

private theorem hammingWeight_ind {α : Type} [Fintype α] [DecidableEq α] (t : Finset α) :
    hammingWeight (ind t) = t.card := by
  change (univ.filter fun i => ind t i ≠ 0).card = t.card
  congr 1
  ext i
  by_cases hi : i ∈ t <;> simp [ind, hi]

/-- Project a shell on `2d - 1` coordinates onto the actual coordinates and keep points
with odd multiplicity. The missing or excess coordinates implement the padding and the
restriction in the paper. -/
theorem exists_shell (r a : ℕ) (_hr : 2 ^ a ≤ r) :
    ∃ (Z : Finset (Bits r)) (S : Finset (Finset (Fin r))),
      (∀ z ∈ Z, hammingWeight z ≤ 2 ^ a ∧ r - hammingWeight z ≤ max (2 ^ a) (r - 2 ^ a)) ∧
      (∀ s ∈ S, s.card = 2 ^ a) ∧
      ∀ (Y : Type) [AddCommGroup Y] [Module F2 Y] (coeff : Finset (Fin r) → Y),
        let f := fun z : Bits r => ∑ s, cubeMono s z • coeff s
        f 0 = (∑ z ∈ Z, f z) + ∑ s ∈ S, coeff s := by
  classical
  let d : ℕ := 2 ^ a
  let n := 2 * d - 1
  let A : Finset (Fin r) := univ.map (Fin.castLEEmb (min_le_left r n))
  let b := n - r
  let T : Finset (Fin r ⊕ Fin b) := A.disjSum univ
  let P := T.powersetCard d
  let proj (t : Finset (Fin r ⊕ Fin b)) : Bits r := ind t.toLeft
  let Z : Finset (Bits r) := (P.image proj).filter fun z =>
    ((P.filter fun t => proj t = z).card : F2) = 1
  have hA : A.card = min r n := by simp [A]
  have hT : T.card = 2 * 2 ^ a - 1 := by
    change T.card = n
    simp only [T, card_disjSum, hA, card_univ, Fintype.card_fin, b]
    omega
  refine ⟨Z, A.powersetCard d, ?_, fun s hs => (mem_powersetCard.mp hs).2, ?_⟩
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    have htd : t.card = d := (mem_powersetCard.mp ht).2
    have hright : t.toRight.card ≤ b := by
      simpa only [card_univ, Fintype.card_fin] using card_le_univ t.toRight
    have hadd := card_toLeft_add_card_toRight (u := t)
    have hd : 0 < d := pow_pos (by decide) _
    change hammingWeight (ind t.toLeft) ≤ d ∧
      r - hammingWeight (ind t.toLeft) ≤ max d (r - d)
    rw [hammingWeight_ind]
    constructor
    · omega
    · by_cases hnr : n ≤ r
      · have hb : b = 0 := Nat.sub_eq_zero_of_le hnr
        have hleft : t.toLeft.card = d := by omega
        rw [hleft]
        exact le_max_right _ _
      · have hle : r - t.toLeft.card ≤ d := by
          have hb : b = 2 * d - 1 - r := rfl
          have hn : n = 2 * d - 1 := rfl
          omega
        exact hle.trans (le_max_left _ _)
  · intro Y _ _ coeff f
    have hproj : (∑ t ∈ P, f (proj t)) = ∑ z ∈ Z, f z := by
      rw [← sum_fiberwise_of_maps_to (t := P.image proj) (fun t ht => mem_image_of_mem proj ht)]
      simp only [Z, sum_filter]
      apply sum_congr rfl
      intro z _
      rw [← sum_filter]
      rw [sum_congr rfl (fun t ht => congrArg f (mem_filter.mp ht).2),
        sum_const, ← Nat.cast_smul_eq_nsmul F2]
      rcases bit_eq_zero_or_one ((P.filter fun t => proj t = z).card : F2) with h | h
      · simp [h]
      · simp [h]
    have hco := sum_projected_shell a T hT coeff
    change (∑ t ∈ P, f (proj t)) = coeff ∅ + ∑ s ∈ T.toLeft.powersetCard d, coeff s at hco
    rw [hproj, show T.toLeft = A by simp [T]] at hco
    have hf0 : f 0 = coeff ∅ := by
      have hzero : ind (∅ : Finset (Fin r)) = 0 := by
        funext i
        simp [ind]
      rw [← hzero]
      simp only [f, cubeMono_ind, subset_empty, ite_smul, one_smul, zero_smul,
        sum_ite_eq', mem_univ, ite_true]
    rw [hf0, hco, add_assoc, ZModModule.add_self, add_zero]

end DesignPIR.Lib.FinerSplit
