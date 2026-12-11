import DesignPIR.Lib.BooleanCube.Coefficients
import DesignPIR.Lib.RowPoly.Data

/-! Even-row matrices for the one-sided step, selected by the finite union bound. -/

namespace DesignPIR.Lib.LoglogServers

open Finset BooleanCube RowPoly

variable {C Q : Type} [Fintype C] [Fintype Q]

/-- The input to the free entries of the even-row matrices. Each entry in column `p` acts on the
difference between `p` and the pivot, so it contributes an even row. -/
def centreDifference {h : ℕ} (pivot : C) (v : Bits h) (x : C → F2) :
    Fin h × C → F2 :=
  fun j => v j.1 * (x j.2 + x pivot)

/-- The action of the matrix `B(v)` from the paper. The pivot coordinate is its constant term
and `A` parametrizes the even rows of all matrices in the linear part. -/
def centreAction {h : ℕ} (pivot : C) (A : Matrix Q (Fin h × C) F2)
    (v : Bits h) (x : C → F2) : Q → F2 :=
  (fun _ => x pivot) + A.mulVec (centreDifference pivot v x)

omit [Fintype Q] in
theorem centreAction_zero_seed {h : ℕ} (pivot : C) (A : Matrix Q (Fin h × C) F2)
    (x : C → F2) : centreAction pivot A 0 x = fun _ => x pivot := by
  rw [centreAction, show centreDifference pivot (0 : Bits h) x = 0 by
    funext j; simp [centreDifference], Matrix.mulVec_zero, add_zero]

omit [Fintype Q] in
theorem centreAction_one {h : ℕ} (pivot : C) (A : Matrix Q (Fin h × C) F2)
    (v : Bits h) : centreAction pivot A v (1 : C → F2) = 1 := by
  rw [centreAction, show centreDifference pivot v (1 : C → F2) = 0 by
    funext j
    simp only [centreDifference, Pi.one_apply, ZModModule.add_self, mul_zero, Pi.zero_apply],
    Matrix.mulVec_zero, add_zero]
  rfl

omit [Fintype Q] in
theorem centreAction_add {h : ℕ} (pivot : C) (A : Matrix Q (Fin h × C) F2)
    (v : Bits h) (x z : C → F2) :
    centreAction pivot A v (x + z) = centreAction pivot A v x + centreAction pivot A v z := by
  have heq : centreDifference pivot v (x + z) =
      centreDifference pivot v x + centreDifference pivot v z := by
    funext j
    simp only [centreDifference, Pi.add_apply, mul_add]
    abel
  rw [centreAction, heq, Matrix.mulVec_add]
  funext q
  simp only [centreAction, Pi.add_apply]
  abel

omit [Fintype Q] in
theorem centreAction_smul {h : ℕ} (pivot : C) (A : Matrix Q (Fin h × C) F2)
    (v : Bits h) (a : F2) (x : C → F2) :
    centreAction pivot A v (a • x) = a • centreAction pivot A v x := by
  have heq : centreDifference pivot v (a • x) = a • centreDifference pivot v x := by
    funext j
    simp only [centreDifference, Pi.smul_apply, smul_eq_mul]
    ring
  rw [centreAction, heq, Matrix.mulVec_smul]
  funext q
  simp only [centreAction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]

private theorem bit_eq_one_of_ne_zero (a : F2) (ha : a ≠ 0) : a = 1 :=
  (bit_eq_zero_or_one a).resolve_left ha

private theorem card_weight_eq_choose {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) :
    ((univ : Finset (I → F2)).filter fun v => hammingWeight v = k).card =
      (Fintype.card I).choose k := by
  classical
  have hw (s : Finset I) : hammingWeight (ind s) = s.card := by
    unfold hammingWeight
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [ind, hi]
  calc
    _ = ((univ : Finset I).powersetCard k).card := by
      apply card_equiv (indEquiv (S := I)).symm
      intro v
      obtain ⟨s, rfl⟩ := (indEquiv (S := I)).surjective v
      simp only [Equiv.symm_apply_apply, mem_filter, true_and, mem_powersetCard,
        subset_univ]
      rw [show hammingWeight (indEquiv s) = s.card from hw s]
      simp
    _ = _ := by rw [card_powersetCard, card_univ]

private theorem card_weight_lt_eq_sum_choose {I : Type} [Fintype I] [DecidableEq I] (h : ℕ) :
    ((univ : Finset (I → F2)).filter fun v => hammingWeight v < h).card =
      ∑ j ∈ range h, (Fintype.card I).choose j := by
  classical
  calc
    _ = ∑ j ∈ range h, ((univ : Finset (I → F2)).filter fun v => hammingWeight v = j).card := by
      simpa only [mem_range] using
        (sum_card_fiberwise_eq_card_filter (univ : Finset (I → F2)) (range h) hammingWeight).symm
    _ = _ := sum_congr rfl fun j _ => card_weight_eq_choose j

/-- The weighted binomial estimate in the paper after clearing the denominator, using the
upper bound `4^h` for the reciprocal weight on all terms of weight less than `h`. -/
private theorem pow_mul_sum_choose_lt (h N : ℕ) (hh : 0 < h) (hN : 7 * h ≤ N) :
    2 ^ (2 * h) * (∑ j ∈ range h, N.choose j) < 2 ^ N := by
  have hweighted : (∑ j ∈ range h, N.choose j) * 4 ^ (N - h) ≤ 5 ^ N := by
    calc
      _ = ∑ j ∈ range h, N.choose j * 4 ^ (N - h) := sum_mul ..
      _ ≤ ∑ j ∈ range h, N.choose j * 4 ^ (N - j) := by
        apply sum_le_sum
        intro j hj
        have := mem_range.mp hj
        exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega))
      _ ≤ ∑ j ∈ range (N + 1), N.choose j * 4 ^ (N - j) :=
        sum_le_sum_of_subset (range_mono (by omega))
      _ = _ := by
        simpa only [show (1 : ℕ) + 4 = 5 from rfl, one_pow, one_mul, Nat.cast_id, mul_comm] using
          (add_pow (1 : ℕ) 4 N).symm
  have haux : 5 ^ (7 * h) < 2 ^ (17 * h) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ (by decide) (by decide) hh.ne'
  have hlarge : 5 ^ N < 2 ^ N * 2 ^ (2 * (N - h)) / 2 ^ (2 * h) := by
    have hN' : N = 7 * h + (N - 7 * h) := by omega
    have hexp : N + 2 * (N - h) = (17 * h + 3 * (N - 7 * h)) + 2 * h := by omega
    have hdiv : 2 ^ N * 2 ^ (2 * (N - h)) / 2 ^ (2 * h) =
        2 ^ (17 * h + 3 * (N - 7 * h)) := by
      rw [← pow_add, hexp, pow_add, Nat.mul_div_cancel _ (by positivity)]
    have htail : 5 ^ (N - 7 * h) ≤ 2 ^ (3 * (N - 7 * h)) := by
      rw [pow_mul]
      exact pow_le_pow_left' (by decide) _
    rw [hdiv, pow_add]
    conv_lhs => rw [hN', pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le haux htail (by positivity)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (4 ^ (N - h)))
  calc
    _ = 2 ^ (2 * h) * ((∑ j ∈ range h, N.choose j) * 4 ^ (N - h)) := Nat.mul_assoc ..
    _ ≤ 2 ^ (2 * h) * 5 ^ N := Nat.mul_le_mul_left _ hweighted
    _ < 2 ^ (2 * h) * (2 ^ N * 2 ^ (2 * (N - h)) / 2 ^ (2 * h)) :=
      Nat.mul_lt_mul_of_pos_left hlarge (by positivity)
    _ ≤ _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm (2 ^ (2 * h))]
      exact Nat.div_mul_le_self _ _

omit [Fintype Q] in
private theorem surjective_mul_vec_of_ne_zero {I : Type} [Fintype I]
    (b : I → F2) (hb : b ≠ 0) :
    Function.Surjective (fun A : Matrix Q I F2 => A.mulVec b) := by
  classical
  have hex : ∃ j, b j ≠ 0 := by
    by_contra! hn
    exact hb (funext hn)
  obtain ⟨j, hj⟩ := hex
  intro y
  refine ⟨Matrix.of (fun q k => if k = j then y q else 0), ?_⟩
  funext q
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true, bit_eq_one_of_ne_zero _ hj, mul_one]

/-- The affine image of the uniform distribution on a finite group is uniform when its
linear part is surjective, expressed as a cardinality identity. -/
private theorem card_affine_preimage_mul_eq {G H : Type} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f)
    (a : H) (s : Finset H) :
    (univ.filter fun z => a + f z ∈ s).card * Fintype.card H = s.card * Fintype.card G := by
  let c := (univ.filter fun z => f z = 0).card
  have hfiber (y : H) : (univ.filter fun z => f z = y).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have hcard (t : Finset H) : (univ.filter fun z => f z ∈ t).card = t.card * c := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun y _ => hfiber y
  have htotal : Fintype.card G = Fintype.card H * c := by
    simpa only [mem_univ, filter_true, card_univ] using hcard (univ : Finset H)
  let t := univ.filter fun y : H => a + y ∈ s
  have ht : t.card = s.card := card_equiv (Equiv.addLeft a) (fun y => by simp [t])
  have heq : (univ.filter fun z => a + f z ∈ s) = univ.filter fun z => f z ∈ t := by
    ext z
    simp [t]
  rw [heq, hcard t, ht, htotal]
  ac_rfl

omit [Fintype C] in
private theorem centreDifference_ne_zero {h : ℕ} (pivot : C) {v : Bits h}
    {x : C → F2} (hv : v ≠ 0) (hx : x ≠ 0) (hx₁ : x ≠ 1) :
    centreDifference pivot v x ≠ 0 := by
  have hv' : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  obtain ⟨i, hi⟩ := hv'
  intro hz
  have hconst (p : C) : x p = x pivot := by
    have hp := congrFun hz (i, p)
    simp only [centreDifference, bit_eq_one_of_ne_zero _ hi, one_mul, Pi.zero_apply] at hp
    calc
      x p = x p + (x pivot + x pivot) := by rw [ZModModule.add_self, add_zero]
      _ = x pivot := by rw [← add_assoc, hp, zero_add]
  rcases bit_eq_zero_or_one (x pivot) with h0 | h1
  · exact hx (funext fun p => (hconst p).trans h0)
  · exact hx₁ (funext fun p => (hconst p).trans h1)

/-- `lem:even-centre-code`. Matrices with the specified pivot action and even linear rows
can be chosen so every nonzero seed maps each nonzero centre word to weight at least `h`. -/
theorem exists_even_centre_code (h : ℕ) (hh : 0 < h) (pivot : C)
    (hc : Fintype.card C ≤ h) (hq : 7 * h ≤ Fintype.card Q) :
    ∃ A : Matrix Q (Fin h × C) F2, ∀ v : Bits h, v ≠ 0 →
      ∀ x : C → F2, x ≠ 0 → h ≤ hammingWeight (centreAction pivot A v x) := by
  classical
  let inputs := (univ : Finset (Bits h × (C → F2))).filter fun b =>
    b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ b.2 ≠ 1
  let N := Fintype.card Q
  let lowWeight := (univ : Finset (Q → F2)).filter fun y => hammingWeight y < h
  let bad (b : Bits h × (C → F2)) : Finset (Matrix Q (Fin h × C) F2) :=
    univ.filter fun A => centreAction pivot A b.1 b.2 ∈ lowWeight
  let total := Fintype.card (Matrix Q (Fin h × C) F2)
  have htotal : 0 < total := Fintype.card_pos
  have hcount (b : Bits h × (C → F2)) (hb : b ∈ inputs) :
      (bad b).card * 2 ^ N = lowWeight.card * total := by
    have hb' : b.1 ≠ 0 ∧ b.2 ≠ 0 ∧ b.2 ≠ 1 := (mem_filter.mp hb).2
    let δ := centreDifference pivot b.1 b.2
    let f : Matrix Q (Fin h × C) F2 →+ (Q → F2) := Matrix.mulVec.addMonoidHomLeft δ
    have hf := surjective_mul_vec_of_ne_zero (Q := Q) δ
      (centreDifference_ne_zero pivot hb'.1 hb'.2.1 hb'.2.2)
    have hcard : Fintype.card (Q → F2) = 2 ^ N := by simp [N, F2, ZMod.card]
    rw [← hcard]
    exact card_affine_preimage_mul_eq f hf (fun _ => b.2 pivot) lowWeight
  have hInputs : inputs.card ≤ 2 ^ (2 * h) := by
    calc
      _ ≤ Fintype.card (Bits h × (C → F2)) := card_filter_le _ _ |>.trans_eq card_univ
      _ = 2 ^ (h + Fintype.card C) := by
        simp [Fintype.card_prod, Fintype.card_fin, F2, ZMod.card, pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  have hProduct : inputs.card * lowWeight.card < 2 ^ N := by
    apply (Nat.mul_le_mul_right lowWeight.card hInputs).trans_lt
    change 2 ^ (2 * h) * (univ.filter fun y : Q → F2 => hammingWeight y < h).card < 2 ^ N
    rw [card_weight_lt_eq_sum_choose (I := Q)]
    exact pow_mul_sum_choose_lt h N hh hq
  by_contra! hAll
  have hCover : univ ⊆ inputs.biUnion bad := by
    intro A _
    obtain ⟨v, hv, x, hx, hbad⟩ := hAll A
    have hx₁ : x ≠ 1 := by
      intro heq
      have hweight : hammingWeight (1 : Q → F2) = Fintype.card Q := by
        unfold hammingWeight
        have he : (univ.filter fun q : Q => (1 : Q → F2) q ≠ 0) = univ := by
          ext q
          simp only [mem_filter, mem_univ, true_and, Pi.one_apply]
          decide
        rw [he, card_univ]
      rw [heq, centreAction_one, hweight] at hbad
      omega
    exact mem_biUnion.mpr ⟨(v, x), by simp [inputs, hv, hx, hx₁], by simp [bad, lowWeight, hbad]⟩
  have hCard : total ≤ ∑ b ∈ inputs, (bad b).card := by
    simpa only [card_univ] using (card_le_card hCover).trans card_biUnion_le
  have hlt : total * 2 ^ N < total * 2 ^ N := by
    calc
      _ ≤ (∑ b ∈ inputs, (bad b).card) * 2 ^ N := Nat.mul_le_mul_right _ hCard
      _ = ∑ b ∈ inputs, (bad b).card * 2 ^ N := sum_mul ..
      _ = inputs.card * (lowWeight.card * total) := sum_const_nat hcount
      _ = (inputs.card * lowWeight.card) * total := (Nat.mul_assoc ..).symm
      _ < 2 ^ N * total := Nat.mul_lt_mul_of_pos_right hProduct htotal
      _ = total * 2 ^ N := Nat.mul_comm ..
  exact (lt_irrefl _) hlt

end DesignPIR.Lib.LoglogServers
