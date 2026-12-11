import DesignPIR.Lib.FinerRows.Lambda
import DesignPIR.Lib.RowPoly.Data

/-! The weighted binomial estimate and matrix count for `lem:distance-matrix`. -/

namespace DesignPIR.Lib.FinerRows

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

/-- The paper's weighted binomial estimate after multiplying by the number of inputs
of length `h`. Here the rational weight is written using its reciprocal `x = Λ - 1`. -/
private theorem mul_sum_choose_le (h : ℕ) :
    2 ^ h * (∑ i ∈ range h, ⌈finerLambda * h⌉₊.choose i) ≤ 2 ^ ⌈finerLambda * h⌉₊ := by
  let n := ⌈finerLambda * h⌉₊
  let x := finerLambda - 1
  have hΛ := finerLambda_spec.1.1
  have hx : 1 < x := by dsimp [x]; linarith only [hΛ]
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hΛeq : 1 + x = finerLambda := by dsimp [x]; ring
  have hncast : finerLambda * (h : ℝ) ≤ n := Nat.le_ceil _
  have hn : h ≤ n := by
    have hh : (h : ℝ) ≤ finerLambda * h := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ finerLambda by linarith) (Nat.cast_nonneg h)
    exact_mod_cast hh.trans hncast
  have hweight : (∑ i ∈ range h, (n.choose i : ℝ)) * x ^ n ≤ x ^ h * (1 + x) ^ n := by
    calc
      _ = ∑ i ∈ range h, (n.choose i : ℝ) * x ^ n := sum_mul ..
      _ ≤ ∑ i ∈ range h, (n.choose i : ℝ) * (x ^ h * x ^ (n - i)) := by
        apply sum_le_sum
        intro i hi
        have hil := mem_range.mp hi
        gcongr
        rw [← pow_add]
        exact pow_le_pow_right₀ hx.le (by omega)
      _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (x ^ h * x ^ (n - i)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
      _ = x ^ h * (1 + x) ^ n := by
        rw [add_pow, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [one_pow, one_mul]
        ring
  let q := (1 + x) / (2 * x)
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqone : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (by positivity)]
    linarith only [hx]
  have hroot : q ^ finerLambda = (2 * x)⁻¹ := by
    have hpow : (2 * x) ^ x = finerLambda ^ finerLambda := by
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      exact finerLambda_spec.1.2
    have hxΛ : x + 1 = finerLambda := by linarith only [hΛeq]
    dsimp [q]
    rw [Real.div_rpow (by positivity) (by positivity), hΛeq]
    conv_lhs => arg 2; rw [← hxΛ, Real.rpow_add_one (by positivity), hpow]
    have hpowpos : 0 < finerLambda ^ finerLambda :=
      Real.rpow_pos_of_pos (by linarith only [hΛ]) _
    field_simp
  have hqbound : q ^ n ≤ ((2 * x)⁻¹) ^ h := by
    have hbound := Real.rpow_le_rpow_of_exponent_ge hqpos hqone hncast
    rw [Real.rpow_natCast, Real.rpow_mul hqpos.le, hroot, Real.rpow_natCast] at hbound
    exact hbound
  have hratio : (1 + x) ^ n * (2 * x) ^ h ≤ (2 * x) ^ n := by
    dsimp [q] at hqbound
    rw [div_pow, inv_pow, ← one_div] at hqbound
    have h := (div_le_div_iff₀ (by positivity) (by positivity)).mp hqbound
    simpa only [one_mul] using h
  have hreal : (2 : ℝ) ^ h * (∑ i ∈ range h, (n.choose i : ℝ)) ≤ 2 ^ n := by
    apply le_of_mul_le_mul_right (a := x ^ n) _ (by positivity)
    calc
      _ = 2 ^ h * ((∑ i ∈ range h, (n.choose i : ℝ)) * x ^ n) := mul_assoc ..
      _ ≤ 2 ^ h * (x ^ h * (1 + x) ^ n) := mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = (1 + x) ^ n * (2 * x) ^ h := by rw [mul_pow]; ring
      _ ≤ (2 * x) ^ n := hratio
      _ = 2 ^ n * x ^ n := mul_pow ..
  change 2 ^ h * (∑ i ∈ range h, n.choose i) ≤ 2 ^ n
  exact_mod_cast hreal

/-- Count bad matrices for each nonzero vector. The common fiber size cancels from the
comparison between the union of their bad matrices and the space of all matrices. -/
theorem exists_distance_matrix (h D : ℕ) (hDh : D < h) :
    ∃ B : Matrix (Fin ⌈finerLambda * h⌉₊) (Fin D) F2,
      ∀ b, b ≠ 0 → h ≤ hammingWeight (B.mulVec b) := by
  classical
  let n := ⌈finerLambda * h⌉₊
  let inputs : Finset (Fin D → F2) := univ.erase 0
  let lowWeight : Finset (Fin n → F2) := univ.filter fun v => hammingWeight v < h
  let badMatrices (b : Fin D → F2) : Finset (Matrix (Fin n) (Fin D) F2) :=
    univ.filter fun A => A.mulVec b ∈ lowWeight
  let total := Fintype.card (Matrix (Fin n) (Fin D) F2)
  have htotal : 0 < total := Fintype.card_pos
  have hcount (b : Fin D → F2) (hb : b ∈ inputs) :
      (badMatrices b).card * 2 ^ n = lowWeight.card * total := by
    have hne : b ≠ 0 := ne_of_mem_erase hb
    let f : Matrix (Fin n) (Fin D) F2 →+ (Fin n → F2) :=
      Matrix.mulVec.addMonoidHomLeft b
    change ((univ : Finset (Matrix (Fin n) (Fin D) F2)).filter
      (fun A => f A ∈ lowWeight)).card * 2 ^ n = _
    rw [← card_binary_vectors]
    exact card_preimage_mul_eq_of_surjective f (surjective_mul_vec_of_ne_zero b hne) lowWeight
  have hInputs : inputs.card < 2 ^ h :=
    (card_erase_le.trans_eq (card_univ.trans (card_binary_vectors D))).trans_lt
      (pow_lt_pow_right₀ (by decide) hDh)
  have hLow : 2 ^ h * lowWeight.card ≤ 2 ^ n := by
    rw [show lowWeight.card = _ from card_weight_lt_eq_sum_choose n h]
    exact mul_sum_choose_le h
  have hProduct : inputs.card * lowWeight.card < 2 ^ n := by
    by_cases hl : lowWeight.card = 0
    · simp [hl]
    · exact (Nat.mul_lt_mul_of_pos_right hInputs (Nat.pos_of_ne_zero hl)).trans_le hLow
  by_contra! hAll
  have hCover : univ ⊆ inputs.biUnion badMatrices := by
    intro A _
    obtain ⟨b, hb, hbad⟩ := hAll A
    refine mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩, ?_⟩
    simpa only [badMatrices, lowWeight, mem_filter, mem_univ, true_and] using hbad
  have hCard : total ≤ ∑ b ∈ inputs, (badMatrices b).card := by
    simpa only [card_univ] using (card_le_card hCover).trans card_biUnion_le
  have hlt : total * 2 ^ n < total * 2 ^ n := by
    calc
      _ ≤ (∑ b ∈ inputs, (badMatrices b).card) * 2 ^ n := Nat.mul_le_mul_right _ hCard
      _ = ∑ b ∈ inputs, (badMatrices b).card * 2 ^ n := sum_mul ..
      _ = inputs.card * (lowWeight.card * total) := sum_const_nat hcount
      _ = (inputs.card * lowWeight.card) * total := (Nat.mul_assoc ..).symm
      _ < 2 ^ n * total := Nat.mul_lt_mul_of_pos_right hProduct htotal
      _ = total * 2 ^ n := Nat.mul_comm ..
  exact (lt_irrefl _) hlt

end DesignPIR.Lib.FinerRows
