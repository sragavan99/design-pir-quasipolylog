import DesignPIR.Lib.RowPoly.Data
import DesignPIR.Lib.RowPoly.BinaryWeight
import DesignPIR.Proofs.lem_boolean_cube

/-! Trace-dual letter weights and the word family of an interpolation identity (“Word families from interpolation identities”). -/

namespace DesignPIR.Lib.RowPoly

open Finset
private theorem bit_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def traceDual (m : ℕ) : Dual (GaloisField 2 m) ≃ₗ[F2] GaloisField 2 m :=
  ((Algebra.traceForm F2 (GaloisField 2 m)).toDual
    (traceForm_nondegenerate F2 (GaloisField 2 m))).symm

private theorem trace_traceDual {m : ℕ} (μ : Dual (GaloisField 2 m)) (x : GaloisField 2 m) :
    Algebra.trace F2 (GaloisField 2 m) (traceDual m μ * x) = μ x := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_toDual_symm_apply _ _

private theorem traceDual_sum {m : ℕ} (hm : m ≠ 0) (μ : Dual (GaloisField 2 m))
    (x : GaloisField 2 m) :
    (∑ j : Fin m, (traceDual m μ * x) ^ (2 ^ j.val)) = algebraMap F2 (GaloisField 2 m) (μ x) := by
  rw [← trace_traceDual (x := x) μ, FiniteField.algebraMap_trace_eq_sum_pow]
  rw [show Nat.card F2 = 2 by simp [F2, Nat.card_eq_fintype_card], GaloisField.finrank 2 hm]
  rw [Finset.sum_range]

private noncomputable def letterWeight {m : ℕ} (t : GaloisField 2 m)
    (μ : Dual (GaloisField 2 m)) : Option (Fin m) → GaloisField 2 m
  | none => algebraMap F2 (GaloisField 2 m) (μ t)
  | some j => (traceDual m μ * (1 + t)) ^ (2 ^ j.val)

private theorem sum_letterWeight {m : ℕ} (hm : m ≠ 0) (t : GaloisField 2 m)
    (μ : Dual (GaloisField 2 m)) :
    ∑ c : Option (Fin m), letterWeight t μ c = algebraMap F2 (GaloisField 2 m) (μ 1) := by
  rw [Fintype.sum_option]
  change algebraMap F2 (GaloisField 2 m) (μ t) + (∑ j : Fin m,
    (traceDual m μ * (1 + t)) ^ (2 ^ j.val)) = _
  rw [traceDual_sum hm μ, ← map_add, ← map_add, add_left_comm, ZModModule.add_self, add_zero]

private noncomputable def frobeniusLinear (m j : ℕ) : GaloisField 2 m →ₗ[F2] GaloisField 2 m where
  toFun x := x ^ (2 ^ j)
  map_add' x y := map_add (iterateFrobenius (GaloisField 2 m) 2 j) x y
  map_smul' a x := by
    rcases bit_eq_zero_or_one a with ha | ha
    · simp [ha]
    · simp [ha]

private noncomputable def wordWeight {D m : ℕ} (e : Evaluation (GaloisField 2 m) (Fin D))
    (θ : Word D m) : GaloisField 2 m :=
  ∏ i, letterWeight e.1 (e.2 i) (θ i)

private noncomputable def wordTest {D m : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin m) :
    PointFunction (GaloisField 2 m) (Fin D) (GaloisField 2 m) :=
  fun t => (MultilinearMap.mkPiAlgebra F2 (Fin D) (GaloisField 2 m)).compLinearMap fun i =>
    if i ∈ S then
      (1 + t) ^ (2 ^ (c i).val) •
        (frobeniusLinear m (c i).val).comp (traceDual m).toLinearMap
    else
      (Algebra.linearMap F2 (GaloisField 2 m)).comp (LinearMap.applyₗ (R := F2) (M₂ := F2) (1 : GaloisField 2 m))

private theorem wordTest_apply {D m : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin m)
    (t : GaloisField 2 m) (σ : Fin D → Dual (GaloisField 2 m)) :
    wordTest S c t σ = ∏ i, if i ∈ S then (traceDual m (σ i) * (1 + t)) ^ (2 ^ (c i).val)
      else algebraMap F2 (GaloisField 2 m) (σ i 1) := by
  unfold wordTest
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, ite_eq_left hi]
    change (1 + t) ^ (2 ^ (c i).val) * (traceDual m (σ i)) ^ (2 ^ (c i).val) =
      (traceDual m (σ i) * (1 + t)) ^ (2 ^ (c i).val)
    rw [mul_pow, mul_comm]
  · simp [hi]

private theorem sum_wordWeight_matching {D m : ℕ} (hm : m ≠ 0)
    (e : Evaluation (GaloisField 2 m) (Fin D)) (S : Finset (Fin D)) (c : Fin D → Fin m) :
    (∑ θ : Word D m with ∀ i ∈ S, θ i = some (c i), wordWeight e θ) = wordTest S c e.1 e.2 := by
  rw [sum_filter, wordTest_apply]
  have expand : (∏ i : Fin D, ∑ j : Option (Fin m),
      if i ∈ S then
        if j = some (c i) then letterWeight e.1 (e.2 i) j else 0
      else letterWeight e.1 (e.2 i) j) =
        ∏ i, if i ∈ S then (traceDual m (e.2 i) * (1 + e.1)) ^ (2 ^ (c i).val)
          else algebraMap F2 (GaloisField 2 m) (e.2 i 1) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, letterWeight]
    · simp [hi, sum_letterWeight hm]
  rw [← expand, Fintype.prod_sum]
  refine sum_congr rfl fun θ _ => ?_
  by_cases h : ∀ i ∈ S, θ i = some (c i)
  · rw [ite_eq_left h, wordWeight]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, h i hi]
    · simp [hi]
  · push Not at h
    obtain ⟨i, hi, hbad⟩ := h
    have hn : ¬ ∀ j ∈ S, θ j = some (c j) := fun h => hbad (h i hi)
    rw [ite_eq_right hn]
    symm
    exact prod_eq_zero (mem_univ i) (by simp [hi, hbad])

section Degree

variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] [Algebra F2 K]

private theorem cubeCoeff_cubeMono (R T : Finset S) :
    cubeCoeff (cubeMono R) T = if T = R then 1 else 0 := by
  let c (U : Finset S) : F2 := if U = R then 1 else 0
  have h : ∀ x, cubeMono R x = ∑ U : Finset S, cubeMono U x • c U := by
    intro x
    simp [c, smul_eq_mul, mul_ite]
  exact (congrFun ((lem_boolean_cube.2.1 S F2 (cubeMono R)).2.1 c h) T).symm

private theorem cubeMono_union_eq_mul (R T : Finset S) (x : S → F2) :
    cubeMono (R ∪ T) x = cubeMono R x * cubeMono T x := by
  let U := univ.filter fun i => x i = 1
  have hx : x = ind U := by
    funext i
    rcases bit_eq_zero_or_one (x i) with hi | hi <;> simp [U, ind, hi]
  have eval_ind (A : Finset S) : cubeMono A (ind U) = if A ⊆ U then 1 else 0 := by
    by_cases h : A ⊆ U
    · rw [ite_eq_left h, cubeMono]
      exact prod_eq_one fun i hi => ite_eq_left (h hi)
    · rw [ite_eq_right h, cubeMono]
      obtain ⟨i, hi, hiU⟩ := not_subset.mp h
      exact prod_eq_zero hi (ite_eq_right hiU)
  rw [hx]
  simp only [eval_ind, union_subset_iff]
  by_cases hR : R ⊆ U <;> by_cases hT : T ⊆ U <;> simp [hR, hT]

/-- A sum of monomials has a degree bound whenever each nonzero summand does. -/
private theorem cubeDeg_le_of_monomial_sum {I V : Type} [Fintype I] [AddCommMonoid V] [Module F2 V]
    (R : I → Finset S) (c : I → V) {d : ℕ}
    (h : ∀ i, c i ≠ 0 → (R i).card ≤ d) :
    cubeDeg (fun x => ∑ i, cubeMono (R i) x • c i) ≤ (d : WithBot ℕ) := by
  classical
  unfold cubeDeg
  refine Finset.sup_le_iff.mpr fun T hT => WithBot.coe_le_coe.mpr ?_
  have hcoeff := (mem_filter.mp hT).2
  by_contra hbound
  apply hcoeff
  calc
    _ = ∑ i, cubeCoeff (cubeMono (R i)) T • c i := by
      simp only [cubeCoeff, sum_smul]
      exact sum_comm
    _ = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [cubeCoeff_cubeMono]
      by_cases hi : T = R i
      · have hc : c i = 0 := by
          by_contra hne
          exact hbound (hi ▸ h i hne)
        simp [hc]
      · simp [hi]

private theorem cubeDeg_const_le (z : K) : cubeDeg (fun _ : S → F2 => z) ≤ ((0 : ℕ) : WithBot ℕ) := by
  simpa [cubeMono] using
    (cubeDeg_le_of_monomial_sum (I := Unit) (fun _ => (∅ : Finset S)) (fun _ => z) (d := 0) (by simp))

/-- Multiplication unions the variable sets and adds the degree bounds. -/
private theorem cubeDeg_mul_le {f g : (S → F2) → K} {a b : ℕ}
    (hf : cubeDeg f ≤ a) (hg : cubeDeg g ≤ b) :
    cubeDeg (fun x => f x * g x) ≤ ((a + b : ℕ) : WithBot ℕ) := by
  have expand : (fun x => f x * g x) = fun x =>
      ∑ p : Finset S × Finset S,
        cubeMono (p.1 ∪ p.2) x • (cubeCoeff f p.1 * cubeCoeff g p.2) := by
    funext x
    rw [(lem_boolean_cube.2.1 S K f).1 x, (lem_boolean_cube.2.1 S K g).1 x, Fintype.sum_prod_type]
    simp only [Algebra.smul_def]
    rw [sum_mul]
    simp only [mul_sum, cubeMono_union_eq_mul, map_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  rw [expand]
  refine cubeDeg_le_of_monomial_sum _ _ fun p hp => ?_
  have card_le_degree (u : (S → F2) → K) (R : Finset S) (h : cubeCoeff u R ≠ 0) :
      (R.card : WithBot ℕ) ≤ cubeDeg u := by
    classical
    unfold cubeDeg
    apply le_sup (b := R)
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  exact (card_union_le _ _).trans (Nat.add_le_add
    (WithBot.coe_le_coe.mp ((card_le_degree f p.1 (left_ne_zero_of_mul hp)).trans hf))
    (WithBot.coe_le_coe.mp ((card_le_degree g p.2 (right_ne_zero_of_mul hp)).trans hg)))

private theorem cubeDeg_affine_form_le (z : K) (L : (S → F2) →ₗ[F2] K) :
    cubeDeg (fun x => z + L x) ≤ 1 := by
  let R (j : Option S) : Finset S := j.elim ∅ fun i => {i}
  let c (j : Option S) : K := j.elim z fun i => L (Pi.single i 1)
  have expand : (fun x => z + L x) = fun x => ∑ j : Option S, cubeMono (R j) x • c j := by
    funext x
    have hx : (∑ j : S, x j • Pi.single j (1 : F2)) = x := by
      simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
    have hL : L x = ∑ j : S, x j • L (Pi.single j 1) := by
      calc
        L x = L (∑ j : S, x j • Pi.single j (1 : F2)) := congrArg L hx.symm
        _ = _ := by simp only [map_sum, LinearMap.map_smul]
    rw [Fintype.sum_option, hL]
    simp [R, c, cubeMono]
  rw [expand]
  refine cubeDeg_le_of_monomial_sum R c (d := 1) fun j _ => ?_
  cases j <;> simp [R]

end Degree

private theorem cubeDeg_one_add_pow_le {S : Type} [Fintype S] [DecidableEq S] {m : ℕ}
    (L : (S → F2) →ₗ[F2] GaloisField 2 m) (n : ℕ) :
    cubeDeg (fun x => (1 + L x) ^ n) ≤ (wt n : WithBot ℕ) := by
  have factor_degree (j : ℕ) : cubeDeg (fun x => (1 + L x) ^ (2 ^ j)) ≤ 1 := by
    have expand : (fun x => (1 + L x) ^ (2 ^ j)) =
        fun x => 1 + (frobeniusLinear m j).comp L x := by
      funext x
      change iterateFrobenius (GaloisField 2 m) 2 j (1 + L x) =
        1 + iterateFrobenius (GaloisField 2 m) 2 j (L x)
      rw [map_add, map_one]
    rw [expand]
    exact cubeDeg_affine_form_le _ _
  have product_degree (J : Finset ℕ) :
      cubeDeg (fun x => ∏ j ∈ J, (1 + L x) ^ (2 ^ j)) ≤ J.card := by
    induction J using Finset.induction_on with
    | empty => simpa using (cubeDeg_const_le (S := S) (1 : GaloisField 2 m))
    | @insert j J hj ih =>
      simp only [prod_insert hj, card_insert_of_notMem hj]
      exact (cubeDeg_mul_le (a := 1) (factor_degree j) ih).trans
        (WithBot.coe_le_coe.mpr (Nat.add_comm _ _).le)
  let J := n.bitIndices.toFinset
  have hcard : J.card = wt n := by
    rw [List.toFinset_card_of_nodup n.bitIndices_nodup, wt_eq_length_bitIndices]
  have hsum : (∑ j ∈ J, 2 ^ j) = n := by
    rw [List.sum_toFinset (fun j => 2 ^ j) n.bitIndices_nodup]
    exact Nat.sum_map_two_pow_bitIndices n
  have expand : (fun x => (1 + L x) ^ n) = fun x => ∏ j ∈ J, (1 + L x) ^ (2 ^ j) := by
    funext x
    rw [prod_pow_eq_pow_sum, hsum]
  rw [expand, ← hcard]
  exact product_degree J

private theorem wordTest_apply_factor {D m : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin m)
    (t : GaloisField 2 m) (σ : Fin D → Dual (GaloisField 2 m)) :
    wordTest S c t σ =
      (1 + t) ^ (∑ i ∈ S, 2 ^ (c i).val) *
        ∏ i, if i ∈ S then (traceDual m (σ i)) ^ (2 ^ (c i).val)
          else algebraMap F2 (GaloisField 2 m) (σ i 1) := by
  rw [wordTest_apply]
  calc
    _ = ∏ i : Fin D,
        (if i ∈ S then (1 + t) ^ (2 ^ (c i).val) else 1) *
        (if i ∈ S then (traceDual m (σ i)) ^ (2 ^ (c i).val)
          else algebraMap F2 (GaloisField 2 m) (σ i 1)) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi, mul_pow, mul_comm]
    _ = _ := by rw [prod_mul_distrib, Fintype.prod_ite_mem, prod_pow_eq_pow_sum]

private theorem wordTest_point_degree {D m : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin m) :
    point_degree_at_most (wt (∑ i ∈ S, 2 ^ (c i).val)) (wordTest S c) := by
  intro σ
  simp_rw [wordTest_apply_factor]
  have h := cubeDeg_one_add_pow_le (Module.finBasis F2 (GaloisField 2 m)).equivFun.symm.toLinearMap
    (∑ i ∈ S, 2 ^ (c i).val)
  exact (cubeDeg_mul_le h (cubeDeg_const_le _)).trans (by rw [Nat.add_zero])

private noncomputable def totalWordWeight {D m : ℕ}
    (L : List (Evaluation (GaloisField 2 m) (Fin D))) (θ : Word D m) : GaloisField 2 m :=
  (L.map fun e => wordWeight e θ).sum

private theorem sum_totalWordWeight_matching {D m : ℕ} (hm : m ≠ 0)
    (L : List (Evaluation (GaloisField 2 m) (Fin D))) (S : Finset (Fin D)) (c : Fin D → Fin m) :
    (∑ θ : Word D m with ∀ i ∈ S, θ i = some (c i), totalWordWeight L θ) =
      evaluationSum L (wordTest S c) := by
  induction L with
  | nil => simp [totalWordWeight, evaluationSum]
  | cons e L ih =>
    simp only [totalWordWeight, evaluationSum, List.map_cons, List.sum_cons] at *
    rw [sum_add_distrib, sum_wordWeight_matching hm, ih]

private theorem cast_card_filter_weight {I : Type} {m : ℕ}
    (φ : Dual (GaloisField 2 m)) (q : I → GaloisField 2 m) (T : Finset I) :
    ((T.filter fun θ => φ (q θ) = 1).card : F2) = φ (∑ θ ∈ T, q θ) := by
  rw [Finset.cast_card, sum_filter, map_sum]
  refine sum_congr rfl fun θ _ => ?_
  rcases bit_eq_zero_or_one (φ (q θ)) with h | h <;> simp [h]

private theorem wordWeight_eq_zero_of_detection_lt {D m : ℕ}
    (e : Evaluation (GaloisField 2 m) (Fin D)) (θ : Word D m)
    (h : detectionCount e < (blankRows θ).card) : wordWeight e θ = 0 := by
  have hex : ∃ i ∈ blankRows θ, e.2 i e.1 = 0 := by
    by_contra! hne
    have hsub : blankRows θ ⊆ univ.filter (fun i => e.2 i e.1 ≠ 0) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, hne i hi⟩
    exact (not_le_of_gt h) (card_le_card hsub)
  obtain ⟨i, hi, hzero⟩ := hex
  have hblank := (mem_filter.mp hi).2
  exact prod_eq_zero (mem_univ i) (by simp [letterWeight, hblank, hzero])

/-- The letter weights of an interpolation identity give (T1), (T2), and (T3). -/
theorem exists_word_family_of_interpolation_identity {h D m : ℕ} (hh : 1 ≤ h) (_hD : 1 ≤ D)
    (hm : 1 ≤ m) (φ : Dual (GaloisField 2 m)) (hφ : φ 1 = 1)
    (L : List (Evaluation (GaloisField 2 m) (Fin D))) (hL : is_interpolation_identity h 1 φ L) :
    ∃ words : Finset (Word D m), is_word_family h words := by
  let W : Finset (Word D m) := univ.filter fun θ => φ (totalWordWeight L θ) = 1
  have parity (S : Finset (Fin D)) (c : Fin D → Fin m)
      (hw : wt (∑ i ∈ S, 2 ^ (c i).val) < h) :
      ((W.filter fun θ => ∀ i ∈ S, θ i = some (c i)).card : F2) =
        if S.Nonempty then 0 else 1 := by
    unfold W
    rw [filter_comm, cast_card_filter_weight, sum_totalWordWeight_matching (by omega)]
    have htest : point_degree_at_most (h - 1) (wordTest S c) := by
      intro σ
      have hnat : wt (∑ i ∈ S, 2 ^ (c i).val) ≤ h - 1 := by omega
      exact (wordTest_point_degree S c σ).trans (WithBot.coe_le_coe.mpr hnat)
    rw [← hL.2 (GaloisField 2 m) (wordTest S c) htest, wordTest_apply_factor]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [hφ]
    · have hsum : 0 < ∑ i ∈ S, 2 ^ (c i).val := sum_pos (fun _ _ => Nat.two_pow_pos _) hS
      simp [hS, hsum.ne', ZModModule.add_self (1 : GaloisField 2 m)]
  refine ⟨W, ?_, ?_, ?_⟩
  · have hpos : 0 < h := by omega
    simpa using parity ∅ (fun _ => ⟨0, by omega⟩) (by simpa [wt] using hpos)
  · intro θ hθ
    by_contra hbad
    have hz : totalWordWeight L θ = 0 := by
      unfold totalWordWeight
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact wordWeight_eq_zero_of_detection_lt e θ (by have := hL.1 e he; omega)
    have hθ₁ := (mem_filter.mp hθ).2
    simp [hz] at hθ₁
  · intro S c hS hw
    simpa [hS] using parity S c hw

end DesignPIR.Lib.RowPoly
