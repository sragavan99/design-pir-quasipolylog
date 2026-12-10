import DesignPIR.Lib.RowPoly.Data

/-! The binary code matrix of “Few rows: code polynomials”, obtained by counting matrices and their images. -/

namespace DesignPIR.Lib.RowPoly

open Finset

private theorem f2_eq_one_of_ne_zero (a : F2) : a ≠ 0 → a = 1 := by
  exact (show ∀ a : F2, a ≠ 0 → a = 1 by decide) a

/-- A binary vector is specified by the subset of its nonzero coordinates. -/
private def binarySupportEquiv (n : ℕ) : (Fin n → F2) ≃ Finset (Fin n) where
  toFun b := univ.filter fun i => b i ≠ 0
  invFun := ind
  left_inv b := by
    funext i
    by_cases hi : b i = 0
    · simp [ind, hi]
    · simp [ind, f2_eq_one_of_ne_zero _ hi]
  right_inv s := by
    ext i
    by_cases hi : i ∈ s <;> simp [ind, hi]

private theorem card_weight_eq_choose (n k : ℕ) :
    ((univ : Finset (Fin n → F2)).filter fun v => hammingWeight v = k).card = n.choose k := by
  calc
    _ = ((univ : Finset (Fin n)).powersetCard k).card := by
      apply card_equiv (binarySupportEquiv n)
      intro v
      constructor
      · intro hv
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hv).2⟩
      · intro hs
        exact mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hs).2⟩
    _ = n.choose k := by simp only [card_powersetCard, card_univ, Fintype.card_fin]

private theorem card_weight_lt_eq_sum_choose (n k : ℕ) :
    ((univ : Finset (Fin n → F2)).filter fun v => hammingWeight v < k).card =
      ∑ i ∈ range k, n.choose i := by
  calc
    _ = ∑ i ∈ range k,
        ((univ : Finset (Fin n → F2)).filter fun v => hammingWeight v = i).card := by
      simpa only [mem_range] using
        (sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n → F2)) (range k)
          hammingWeight).symm
    _ = _ := sum_congr rfl fun i _ => card_weight_eq_choose n i

/-- The paper's weighted binomial bound, after clearing the denominator `3 ^ (6 * h)`. -/
private theorem sum_choose_lt_pow (h : ℕ) (hh : 0 < h) :
    (∑ i ∈ range (2 * h - 1), (8 * h).choose i) < 2 ^ (7 * h) := by
  have hWeighted : (∑ i ∈ range (2 * h - 1), (8 * h).choose i) * 3 ^ (6 * h) ≤
      4 ^ (8 * h) := by
    calc
      _ = ∑ i ∈ range (2 * h - 1), (8 * h).choose i * 3 ^ (6 * h) := sum_mul ..
      _ ≤ ∑ i ∈ range (2 * h - 1), (8 * h).choose i * 3 ^ (8 * h - i) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega))
      _ ≤ ∑ i ∈ range (8 * h + 1), (8 * h).choose i * 3 ^ (8 * h - i) :=
        sum_le_sum_of_subset (range_mono (by omega))
      _ = 4 ^ (8 * h) := by
        simpa only [show (1 : ℕ) + 3 = 4 from rfl, one_pow, one_mul, Nat.cast_id, mul_comm] using
          (add_pow (1 : ℕ) 3 (8 * h)).symm
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (3 ^ (6 * h)))
  calc
    _ ≤ 4 ^ (8 * h) := hWeighted
    _ = (4 ^ 8) ^ h := pow_mul 4 8 h
    _ < (2 ^ 7 * 3 ^ 6) ^ h := pow_lt_pow_left₀ (by norm_num) (by decide) hh.ne'
    _ = 2 ^ (7 * h) * 3 ^ (6 * h) := by rw [mul_pow, ← pow_mul, ← pow_mul]

private theorem surjective_mul_vec_of_ne_zero {n D : ℕ} (b : Fin D → F2) (hb : b ≠ 0) :
    Function.Surjective (fun A : Matrix (Fin n) (Fin D) F2 => A.mulVec b) := by
  have hex : ∃ j, b j ≠ 0 := by
    by_contra! hn
    exact hb (funext hn)
  obtain ⟨j, hj⟩ := hex
  intro v
  refine ⟨Matrix.of (fun i k => if k = j then v i else 0), ?_⟩
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true, f2_eq_one_of_ne_zero _ hj, mul_one]

/-- Every output of a surjective homomorphism has a fiber of the same size. This equality
counts the preimage of a set of outputs with the common fiber size cancelled by scaling. -/
private theorem card_preimage_mul_eq_of_surjective {G H : Type*} [AddGroup G] [AddMonoid H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f)
    (s : Finset H) :
    ((univ : Finset G).filter fun a => f a ∈ s).card * Fintype.card H = s.card * Fintype.card G := by
  let c := ((univ : Finset G).filter fun a => f a = 0).card
  have hfiber (y : H) : ((univ : Finset G).filter fun a => f a = y).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have hcard (t : Finset H) : ((univ : Finset G).filter fun a => f a ∈ t).card = t.card * c := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun y _ => hfiber y
  have htotal : Fintype.card G = Fintype.card H * c := by
    simpa only [mem_univ, filter_true, card_univ] using hcard (univ : Finset H)
  rw [hcard s, htotal]
  ac_rfl

private theorem card_binary_vectors (n : ℕ) : Fintype.card (Fin n → F2) = 2 ^ n := by
  simp only [Fintype.card_fun, Fintype.card_fin, F2, ZMod.card]

/-- `lem:code-matrix` in “Few rows: code polynomials”. A union bound over the nonzero input vectors gives a binary
matrix whose outputs at those inputs have Hamming weight at least `2 * h - 1`. -/
theorem exists_code_matrix_min_distance (h D : ℕ) (hD : 1 ≤ D) (hDh : D < h) :
    ∃ A : Matrix (Fin (8 * h)) (Fin D) F2,
      ∀ b : Fin D → F2, b ≠ 0 → 2 * h - 1 ≤ hammingWeight (A.mulVec b) := by
  classical
  let inputs : Finset (Fin D → F2) := univ.erase 0
  let lowWeight : Finset (Fin (8 * h) → F2) := univ.filter fun v => hammingWeight v < 2 * h - 1
  let badMatrices (b : Fin D → F2) : Finset (Matrix (Fin (8 * h)) (Fin D) F2) :=
    univ.filter fun A => A.mulVec b ∈ lowWeight
  let total := Fintype.card (Matrix (Fin (8 * h)) (Fin D) F2)
  have htotal : 0 < total := Fintype.card_pos
  have hcount (b : Fin D → F2) (hb : b ∈ inputs) :
      (badMatrices b).card * 2 ^ (8 * h) = lowWeight.card * total := by
    have hne : b ≠ 0 := ne_of_mem_erase hb
    let f : Matrix (Fin (8 * h)) (Fin D) F2 →+ (Fin (8 * h) → F2) :=
      Matrix.mulVec.addMonoidHomLeft b
    have hfilter : badMatrices b = univ.filter (fun A => f A ∈ lowWeight) := by
      apply Finset.ext
      intro A
      simp only [badMatrices, mem_filter]
      rfl
    rw [hfilter, ← card_binary_vectors]
    exact card_preimage_mul_eq_of_surjective f (surjective_mul_vec_of_ne_zero b hne) lowWeight
  have hInputs : inputs.card ≤ 2 ^ D :=
    card_erase_le.trans_eq (card_univ.trans (card_binary_vectors D))
  have hLow : lowWeight.card < 2 ^ (7 * h) := by
    rw [show lowWeight.card = _ from card_weight_lt_eq_sum_choose (8 * h) (2 * h - 1)]
    exact sum_choose_lt_pow h (by omega)
  have hProduct : inputs.card * lowWeight.card < 2 ^ (8 * h) := by
    calc
      _ ≤ 2 ^ D * lowWeight.card := Nat.mul_le_mul_right _ hInputs
      _ < 2 ^ D * 2 ^ (7 * h) := Nat.mul_lt_mul_of_pos_left hLow (by positivity)
      _ = 2 ^ (D + 7 * h) := (pow_add 2 D (7 * h)).symm
      _ ≤ 2 ^ (8 * h) := pow_le_pow_right₀ (by decide) (by omega)
  by_contra! hAll
  have hCover : univ ⊆ inputs.biUnion badMatrices := by
    intro A _
    obtain ⟨b, hb, hbad⟩ := hAll A
    refine mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩, ?_⟩
    simpa only [badMatrices, lowWeight, mem_filter, mem_univ, true_and] using hbad
  have hCard : total ≤ ∑ b ∈ inputs, (badMatrices b).card := by
    simpa only [card_univ] using (card_le_card hCover).trans card_biUnion_le
  have hlt : total * 2 ^ (8 * h) < total * 2 ^ (8 * h) := by
    calc
      _ ≤ (∑ b ∈ inputs, (badMatrices b).card) * 2 ^ (8 * h) := Nat.mul_le_mul_right _ hCard
      _ = ∑ b ∈ inputs, (badMatrices b).card * 2 ^ (8 * h) := sum_mul ..
      _ = inputs.card * (lowWeight.card * total) := sum_const_nat hcount
      _ = (inputs.card * lowWeight.card) * total := (Nat.mul_assoc ..).symm
      _ < 2 ^ (8 * h) * total := Nat.mul_lt_mul_of_pos_right hProduct htotal
      _ = total * 2 ^ (8 * h) := Nat.mul_comm ..
  exact (lt_irrefl _) hlt

end DesignPIR.Lib.RowPoly
