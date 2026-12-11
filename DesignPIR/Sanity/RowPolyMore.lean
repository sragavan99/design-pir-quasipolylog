import DesignPIR.Defs.RowPolyMore
import DesignPIR.Lib.RowPoly.Evaluation
import DesignPIR.Lib.RowPoly.Flags

/-! Sanity checks for the words, evaluation identities and flags of the section
“Row polynomials”. -/

namespace DesignPIR.Sanity

open Finset Module

/-- The blank is distinct from the letters for positive exponents. -/
example : letterExponent (none : Option (Fin 3)) = 0 ∧ letterExponent (some (2 : Fin 3)) = 4 := by
  decide

/-- Blank rows and Hamming weight count slots satisfying their respective tests. -/
example : blankRows (![none, some 0] : Word 2 1) = {0} ∧
    hammingWeight (![0, 1, 1] : Fin 3 → F2) = 2 := by
  decide

/-- The minimum-distance premise of `lem:code-poly` can hold for one variable and gap one. -/
example : ∃ A : Matrix (Fin 1) (Fin 1) F2,
    ∀ b : Fin 1 → F2, b ≠ 0 → 2 * 1 - 1 ≤ hammingWeight (A.mulVec b) :=
  ⟨1, by decide⟩

/-- The one word fails (T3) already at the singleton `S = {0}`: one word matches, and
`wt(2^0) = 1 < 2`. This check does not involve carries; the checks below do. -/
example : ¬ is_word_family 2 ({![some 0, some 0]} : Finset (Word 2 1)) := by
  unfold is_word_family
  decide

/-- These three words pass the tests for gap two and fail the test for gap three on both rows. -/
example : let W : Finset (Word 2 2) := {![some 0, some 1], ![none, some 1], ![some 0, none]}
    is_word_family 2 W ∧ ¬ is_word_family 3 W := by
  dsimp only
  unfold is_word_family
  decide

/-- A control for the carry checks: (T1)–(T3) with the weight `wt(∑_{i∈S} 2^{c_i})` in (T3)
replaced by a statistic `w S c` of the prescription. -/
private def wordFamilyWith {D m : ℕ} (w : Finset (Fin D) → (Fin D → Fin m) → ℕ) (h : ℕ)
    (words : Finset (Word D m)) : Prop :=
  1 ≤ h ∧ 1 ≤ D ∧ 1 ≤ m ∧
  (words.card : F2) = 1 ∧
  (∀ θ ∈ words, (blankRows θ).card < h) ∧
  ∀ (S : Finset (Fin D)) (c : Fin D → Fin m), S.Nonempty → w S c < h →
    ((words.filter fun θ => ∀ i ∈ S, θ i = some (c i)).card : F2) = 0

/-- With the weight of the ordinary sum, the control is the definition itself, so the controls
below differ from `is_word_family` only in the statistic. -/
example {D m : ℕ} (h : ℕ) (W : Finset (Word D m)) :
    is_word_family h W ↔
      wordFamilyWith (fun S c => wt (∑ i ∈ S, letterExponent (some (c i)))) h W :=
  Iff.rfl

/-- A carry-free (T3): the sum `∑_{i∈S} wt(2^{c_i}) = |S|` of the weights. -/
private def sumOfWeights {D m : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin m) : ℕ :=
  ∑ i ∈ S, wt (letterExponent (some (c i)))

/-- A carry-free (T3): the weight of the bitwise OR of the `2^{c_i}`, the number of distinct
places. -/
private def orWeight {D m : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin m) : ℕ :=
  (S.image c).card

/-- A carry-free (T3): the weight of the bitwise XOR of the `2^{c_i}` (the sum in `F2^m`), the
number of places used an odd number of times. -/
private def xorWeight {D m : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin m) : ℕ :=
  (univ.filter fun j : Fin m => Odd (S.filter fun i => c i = j).card).card

/-- The family `{(1,1), (1,_), (_,1)}` with `1 = 2^0` and `_` a blank (`D = 2`, `m = 1`). -/
private def carryFamily : Finset (Word 2 1) :=
  {![some 0, some 0], ![some 0, none], ![none, some 0]}

/-- (T3) with carries: at `S = {0,1}`, `c = (0,0)` the sum `2^0 + 2^0 = 2` has weight one, below
the gap two, and only the word `(1,1)` matches. Catches (T3) with the sum of the weights. -/
example : ¬ is_word_family 2 carryFamily := by
  unfold is_word_family carryFamily
  decide

/-- Control: (T3) with the sum of the weights (`1 + 1 = 2`, not below two) accepts the family. -/
example : wordFamilyWith sumOfWeights 2 carryFamily := by
  unfold wordFamilyWith sumOfWeights carryFamily
  decide

/-- Five words on three rows with places below two (`D = 3`, `m = 2`). -/
private def orFamily : Finset (Word 3 2) :=
  {![none, some 0, some 0], ![some 1, none, some 0], ![some 1, some 0, some 0],
    ![some 1, some 1, none], ![some 1, some 1, some 0]}

/-- (T3) with carries: at `S = {0,1,2}` and places `c = (1,0,0)` the sum `2 + 1 + 1 = 4` has
weight one, and only the word with these places matches. Catches (T3) with the bitwise OR or the
sum of the weights. -/
example : ¬ is_word_family 2 orFamily := by
  unfold is_word_family orFamily
  decide

/-- Control: (T3) with the bitwise OR (weight two at the prescription above) accepts the family. -/
example : wordFamilyWith orWeight 2 orFamily := by
  unfold wordFamilyWith orWeight orFamily
  decide

/-- Control: (T3) with the sum of the weights (three at the prescription above) accepts it too. -/
example : wordFamilyWith sumOfWeights 2 orFamily := by
  unfold wordFamilyWith sumOfWeights orFamily
  decide

/-- With gap one, (T3) asks nothing, since a positive sum has weight at least one, so the single
word `(1,1)` is a family. Catches (T3) with the bitwise XOR, where `2^0 ⊕ 2^0 = 0` has weight
zero. -/
example : is_word_family 1 ({![some 0, some 0]} : Finset (Word 2 1)) := by
  unfold is_word_family
  decide

/-- Control: (T3) with the bitwise XOR rejects the single word `(1,1)` at gap one. -/
example : ¬ wordFamilyWith xorWeight 1 ({![some 0, some 0]} : Finset (Word 2 1)) := by
  unfold wordFamilyWith xorWeight
  decide

/-- `𝓕_k` uses the same degree bound in any finite basis. -/
example {V I X J : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [AddCommGroup X] [Module F2 X] [Fintype J] [DecidableEq J]
    (b : Basis J F2 V) (k : ℕ) (g : PointFunction V I X) :
    point_degree_at_most k g ↔
      ∀ σ, cubeDeg (fun t => g (b.equivFun.symm t) σ) ≤ (k : WithBot ℕ) :=
  ⟨fun hg => Lib.RowPoly.point_degree_at_most_in_basis b hg,
    Lib.RowPoly.point_degree_at_most_of_basis b⟩

/-- A function constant at `c` in the point, with zero slots. -/
private def constantPoint (c : F2) : PointFunction F2 (Fin 0) F2 :=
  fun _ => MultilinearMap.constOfIsEmpty (RingHom.id F2) (fun _ : Fin 0 => Dual F2) c

/-- The point itself as the value of a function with zero slots. -/
private def varyingPoint : PointFunction F2 (Fin 0) F2 :=
  fun t => MultilinearMap.constOfIsEmpty (RingHom.id F2) (fun _ : Fin 0 => Dual F2) t

private theorem constant_point_degree (c : F2) : point_degree_at_most 0 (constantPoint c) := by
  intro σ
  rw [Lib.RowPoly.cube_degrees_le_iff_coefficients]
  intro R hR
  have hpos : R.card ≠ 0 := Nat.ne_of_gt hR
  change (∑ T ∈ R.powerset, c) = 0
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow]
  simp [show (2 : F2) = 0 by decide, zero_pow hpos]

/-- The zero-slot map returning the point has degree greater than zero. -/
example : ¬ point_degree_at_most 0 varyingPoint := by
  intro h
  exact one_ne_zero (Lib.RowPoly.point_function_eq_of_degree_zero varyingPoint h (1 : F2) 0)

/-- Repeated evaluations contribute with their list multiplicities. -/
example (e : Evaluation F2 (Fin 0)) : evaluations_agree_on 0 [e, e] [] := by
  intro X _ _ g _
  simp [evaluationSum, Lib.RowPoly.add_self_eq_zero_of_module]

/-- A single evaluation of the constant-one function disagrees with the empty sum. -/
example (e : Evaluation F2 (Fin 0)) : ¬ evaluations_agree_on 0 [e] [] := by
  intro h
  exact one_ne_zero (h F2 (constantPoint 1) (constant_point_degree 1))

/-- The evaluation using the identity form at the point `1`. -/
private def bitEvaluation : Evaluation F2 (Fin 1) := (1, fun _ => LinearMap.id)

/-- The identity form has detecting counts one at `1` and zero at `0`. -/
example : detectionCount bitEvaluation = 1 ∧
    detectionCount ((0 : F2), bitEvaluation.2) = 0 := by
  simp [bitEvaluation, detectionCount, hammingWeight, hammingNorm]

/-- A single evaluation can expand itself when its detecting count meets the bound. -/
example : is_evaluation_expansion 1 bitEvaluation [bitEvaluation] := by
  refine ⟨?_, fun _ _ _ _ _ => rfl⟩
  simp [bitEvaluation, detectionCount, hammingWeight, hammingNorm]

/-- The detection bound can fail for two identical evaluation lists. -/
example : ¬ is_evaluation_expansion 0 bitEvaluation [bitEvaluation] := by
  intro h
  have hc := h.1 bitEvaluation (by simp)
  simp [bitEvaluation, detectionCount, hammingWeight, hammingNorm] at hc

/-- With one slot and gap two, the distinguished evaluation is already an identity. -/
example : is_interpolation_identity 2 (1 : F2) LinearMap.id [bitEvaluation] := by
  refine ⟨by decide, by simp, rfl, ?_, fun _ _ _ _ _ => rfl⟩
  simp [bitEvaluation, detectionCount, hammingWeight, hammingNorm]

/-- The identity predicate rejects the zero distinguished form, whose evaluation vanishes. -/
example : ¬ is_interpolation_identity 2 (1 : F2) (0 : Dual F2)
    ([] : List (Evaluation F2 (Fin 1))) := by
  simp [is_interpolation_identity]

/-- The element inverse to a form under trace duality is its trace-pairing representative. -/
private theorem trace_dual_pairing {m : ℕ} (hm : 1 ≤ m) (μ : Dual (GaloisField 2 m))
    (x : GaloisField 2 m) : Algebra.trace F2 (GaloisField 2 m) (traceDual m hm μ * x) = μ x := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_toDual_symm_apply _ _

/-- The Frobenius sum characterizes the trace representative of a linear form uniquely. -/
theorem trace_dual_spec {m : ℕ} (hm : 1 ≤ m) (μ : Dual (GaloisField 2 m)) :
    (∀ x : GaloisField 2 m,
      (∑ j : Fin m, (traceDual m hm μ * x) ^ (2 ^ j.val)) =
        algebraMap F2 (GaloisField 2 m) (μ x)) ∧
    ∀ z : GaloisField 2 m,
      (∀ x : GaloisField 2 m,
        (∑ j : Fin m, (z * x) ^ (2 ^ j.val)) = algebraMap F2 (GaloisField 2 m) (μ x)) →
      z = traceDual m hm μ := by
  have htrace (z : GaloisField 2 m) :
      algebraMap F2 (GaloisField 2 m) (Algebra.trace F2 (GaloisField 2 m) z) =
        ∑ j : Fin m, z ^ (2 ^ j.val) := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow]
    rw [show Nat.card F2 = 2 by simp [F2, Nat.card_eq_fintype_card], GaloisField.finrank 2 (by omega)]
    rw [Finset.sum_range]
  constructor
  · intro x
    rw [← htrace, trace_dual_pairing]
  · intro z hz
    apply (traceDual m hm).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    ext x
    change Algebra.trace F2 (GaloisField 2 m) (z * x) = μ x
    apply (algebraMap F2 (GaloisField 2 m)).injective
    rw [htrace, hz]

/-- A nonzero form has a nonzero trace-pairing representative. -/
example {m : ℕ} (hm : 1 ≤ m) (μ : Dual (GaloisField 2 m)) (hμ : μ ≠ 0) : traceDual m hm μ ≠ 0 := by
  intro h
  exact hμ ((traceDual m hm).injective (h.trans (map_zero _).symm))

/-- At the point `1`, a detecting form gives weight one to the blank and zero to every
nonblank letter. -/
example {m : ℕ} (hm : 1 ≤ m) (μ : Dual (GaloisField 2 m)) (hμ : μ 1 = 1) (j : Fin m) :
    letterWeight hm 1 μ none = 1 ∧ letterWeight hm 1 μ (some j) = 0 := by
  simp [letterWeight, ZModModule.add_self, hμ]

/-- The blank and nonblank weight checks occur together over the two-element field. -/
example : ∃ μ : Dual (GaloisField 2 1),
    letterWeight (by decide) 1 μ none = 1 ∧ letterWeight (by decide) 1 μ (some 0) = 0 := by
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one F2
    (one_ne_zero : (1 : GaloisField 2 1) ≠ 0)
  exact ⟨μ, by simp [letterWeight, ZModModule.add_self, hμ]⟩

/-- In a one-row word, the word weight is exactly that row's letter weight. -/
example {m : ℕ} (hm : 1 ≤ m) (μ : Dual (GaloisField 2 m)) (hμ : μ 1 = 1) (j : Fin m) :
    wordWeight hm (1, fun _ => μ) (fun _ : Fin 1 => none) = 1 ∧
    wordWeight hm (1, fun _ => μ) (fun _ : Fin 1 => some j) = 0 := by
  simp [wordWeight, letterWeight, ZModModule.add_self, hμ]

/-- At every point `t`, the `m + 1` letter weights add up to `μ(t) + μ(1 + t) = μ(1)`, the identity
that `lem:word-weights` rests on. Catches nonblank weights built from `μ̂ t` instead of
`μ̂ (1 + t)`, or a blank weight `μ(1 + t)`: either makes the sum zero. -/
example {m : ℕ} (hm : 1 ≤ m) (μ : Dual (GaloisField 2 m)) (t : GaloisField 2 m) :
    (∑ a : Option (Fin m), letterWeight hm t μ a) = algebraMap F2 (GaloisField 2 m) (μ 1) := by
  rw [Fintype.sum_option]
  simp only [letterWeight]
  rw [(trace_dual_spec hm μ).1 (1 + t), ← map_add, map_add μ]
  congr 1
  generalize μ 1 = a
  generalize μ t = b
  revert a b
  decide

/-- The complete flag of the scalar dual consists of the zero space and the full space. -/
private def scalarFlag : DualFlag F2 where
  subspace j := if j = 0 then ⊥ else ⊤
  monotone_subspace := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  finrank_subspace j := by
    cases j with
    | zero => simp
    | succ j =>
      change finrank F2 (⊤ : Submodule F2 (Dual F2)) = min (j + 1) (finrank F2 F2)
      rw [finrank_top, Subspace.dual_finrank_eq, finrank_self, Nat.min_eq_right (by omega)]

private theorem id_form_ne_zero : (LinearMap.id : Dual F2) ≠ 0 := by
  intro h
  exact one_ne_zero (LinearMap.congr_fun h (1 : F2))

/-- The identity form lies outside `E_0` and inside `E_1`. -/
example : outsideCount scalarFlag 0 bitEvaluation.2 = 1 ∧
    outsideCount scalarFlag 1 bitEvaluation.2 = 0 := by
  simp [outsideCount, scalarFlag, bitEvaluation, id_form_ne_zero]

/-- For the repeated tuple of identity forms, the profile is the number of slots. -/
private theorem scalar_flag_profile (D : ℕ) :
    flagProfile scalarFlag (fun _ : Fin D => LinearMap.id) = D := by
  simp only [flagProfile, finrank_self]
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    rw [mem_range] at hj
    interval_cases j <;> simp [outsideCount, scalarFlag, id_form_ne_zero]
  · let term (j : ℕ) := (Real.sqrt 2) ^ j *
        (outsideCount scalarFlag j (fun _ : Fin D => LinearMap.id) : ℝ)
    calc
      (D : ℝ) = term 0 := by simp [term, outsideCount, scalarFlag, id_form_ne_zero]
      _ ≤ _ := le_sup' term (show 0 ∈ range (1 + 1) by decide)

/-- The zero tuple has profile zero, even with a slot present. -/
example : flagProfile scalarFlag (0 : Fin 1 → Dual F2) = 0 := by
  simp only [flagProfile, finrank_self]
  have h (j : ℕ) : outsideCount scalarFlag j (0 : Fin 1 → Dual F2) = 0 := by
    simp [outsideCount]
  simp [h]

/-- The coordinate form `i` on `F2^n`. -/
private def coord {n : ℕ} (i : Fin n) : Dual (Fin n → F2) := LinearMap.proj i

private theorem coord_single {n : ℕ} (i k : Fin n) :
    coord i (Pi.single k 1) = if i = k then 1 else 0 := by
  by_cases h : i = k
  · subst h
    simp [coord]
  · simp [coord, h]

private theorem coord_linearIndependent (n : ℕ) : LinearIndependent F2 (coord (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simpa [coord_single] using LinearMap.congr_fun hg (Pi.single i 1)

/-- The coordinate flag on `F2^n`: `E_j` is spanned by the first `min j n` coordinate forms. -/
private def coordFlag (n : ℕ) : DualFlag (Fin n → F2) where
  subspace j := Submodule.span F2 (Set.range fun i : Fin (min j n) =>
    coord (Fin.castLE (min_le_right _ _) i))
  monotone_subspace := by
    intro j l hjl
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE (min_le_min_right _ hjl) i, rfl⟩
  finrank_subspace j := by
    rw [finrank_fin_fun]
    simpa only [Fintype.card_fin, Function.comp_def] using
      finrank_span_eq_card ((coord_linearIndependent n).comp _
        (Fin.castLE_injective (min_le_right j n)))

/-- The coordinate form `i` lies in `E_j` exactly when `i < j`. -/
private theorem coord_mem_coordFlag {n : ℕ} (i : Fin n) (j : ℕ) :
    coord i ∈ (coordFlag n).subspace j ↔ i.val < j := by
  constructor
  · intro h
    by_contra hij
    have hle : (coordFlag n).subspace j ≤
        LinearMap.ker (Module.Dual.eval F2 (Fin n → F2) (Pi.single i 1)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      have hk : (Fin.castLE (min_le_right _ _) k : Fin n) ≠ i := by
        intro hk
        have := k.isLt
        rw [← hk] at hij
        simp at hij
        omega
      simp [coord_single, hk]
    simpa [coord_single] using hle h
  · intro h
    exact Submodule.subset_span ⟨⟨i.val, lt_min h i.isLt⟩, rfl⟩

/-- For coordinate forms, `κ_j` counts the slots whose coordinate index is at least `j`. -/
private theorem outsideCount_coord {n : ℕ} {I : Type} [Fintype I] (c : I → Fin n) (j : ℕ) :
    outsideCount (coordFlag n) j (fun s => coord (c s)) =
      (univ.filter fun s => j ≤ (c s).val).card := by
  classical
  unfold outsideCount
  congr 1
  apply filter_congr
  intro s _
  rw [coord_mem_coordFlag]
  omega

/-- In the plane, the second coordinate form lies outside `E_1`, so `κ_0 = κ_1 = 1` and the
profile `max(1, √2 · 1, 2 · 0)` is `√2`, from level one. Catches a weight `2^j` (profile `2`) or
`2^⌊j/2⌋` (profile `1`) in place of `(√2)^j`. -/
example : flagProfile (coordFlag 2) (fun _ : Fin 1 => coord 1) = Real.sqrt 2 := by
  have hκ (j : ℕ) : outsideCount (coordFlag 2) j (fun _ : Fin 1 => coord 1) =
      if j ≤ 1 then 1 else 0 := by
    rw [outsideCount_coord (fun _ : Fin 1 => (1 : Fin 2))]
    split_ifs with h <;> simp [h]
  simp only [flagProfile, finrank_fin_fun]
  have hs : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    rw [mem_range] at hj
    interval_cases j <;> simp [hκ, hs]
  · let term (j : ℕ) := (Real.sqrt 2) ^ j *
        (outsideCount (coordFlag 2) j (fun _ : Fin 1 => coord 1) : ℝ)
    calc
      Real.sqrt 2 = term 1 := by simp [term, hκ]
      _ ≤ _ := le_sup' term (show 1 ∈ range (2 + 1) by decide)

/-- Control: the first coordinate form lies in `E_1`, so `κ_1 = 0` and the profile is `1`, from
level zero. Catches a weight `(√2)^(j+1)` or a count shifted by one level. -/
example : flagProfile (coordFlag 2) (fun _ : Fin 1 => coord 0) = 1 := by
  have hκ (j : ℕ) : outsideCount (coordFlag 2) j (fun _ : Fin 1 => coord 0) =
      if j = 0 then 1 else 0 := by
    rw [outsideCount_coord (fun _ : Fin 1 => (0 : Fin 2))]
    split_ifs with h <;> simp [h]
  simp only [flagProfile, finrank_fin_fun]
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    rw [mem_range] at hj
    interval_cases j <;> simp [hκ]
  · let term (j : ℕ) := (Real.sqrt 2) ^ j *
        (outsideCount (coordFlag 2) j (fun _ : Fin 1 => coord 0) : ℝ)
    calc
      (1 : ℝ) = term 0 := by simp [term, hκ]
      _ ≤ _ := le_sup' term (show 0 ∈ range (2 + 1) by decide)

/-- A difference from `1` to `0` with the identity form. -/
private def detectingDifference : Difference F2 (Fin 1) := ⟨1, 0, bitEvaluation.2⟩

/-- This difference has direction `1`, count one and a single detecting row. -/
example : detectingDifference.direction = 1 ∧ detectingDifference.count = 1 ∧
    detectingDifference.detectedRows = univ := by
  simp [detectingDifference, bitEvaluation, Difference.direction, Difference.count,
    Difference.detectedRows, detectionCount, hammingWeight, hammingNorm]

/-- Replacing the second point by the first gives direction zero and no detecting rows. -/
example : let δ : Difference F2 (Fin 1) := ⟨1, 1, bitEvaluation.2⟩
    δ.direction = 0 ∧ δ.count = 0 ∧ δ.detectedRows = ∅ := by
  simp [bitEvaluation, Difference.direction, Difference.count, Difference.detectedRows,
    detectionCount, hammingWeight, hammingNorm, show (1 : F2) + 1 = 0 by decide]

/-- A difference with two different points is detected by the degree-one point-value test. -/
example : let δ : Difference F2 (Fin 0) := ⟨1, 0, 0⟩
    δ.apply varyingPoint = 1 ∧ Difference.listSum [δ, δ] varyingPoint = 0 := by
  simp [Difference.apply, Difference.listSum, varyingPoint, show (1 : F2) + 1 = 0 by decide]

/-- In a quotient evaluation, the first coordinate is the class of the first point and each
surviving form pulls back to the original form. -/
example {V I : Type} [AddCommGroup V] [Module F2 V] (δ : Difference V I) (i : δ.QuotientIndex)
    (z : V) :
    δ.quotientEvaluation.1 = (F2 ∙ δ.direction).mkQ δ.x ∧
      δ.quotientEvaluation.2 i ((F2 ∙ δ.direction).mkQ z) = δ.forms i z := by
  exact ⟨rfl, Submodule.liftQ_apply _ _ _⟩

/-- On a nonzero direction, the zero form gives a quotient slot and the identity form leaves none. -/
example : Nonempty ((⟨1, 0, 0⟩ : Difference F2 (Fin 1)).QuotientIndex) ∧
    IsEmpty detectingDifference.QuotientIndex := by
  exact ⟨⟨⟨0, rfl⟩⟩, ⟨fun i => one_ne_zero i.property⟩⟩

/-- At level one in dimension two, a flag space containing a form detecting `w` gives way to
`E₂ ∩ w^⊥`. -/
example :
    let V := Fin 2 → F2
    let w : V := Pi.single 0 1
    ∃ flag : DualFlag V, restrictFlagSpace flag w 1 = (F2 ∙ w).dualAnnihilator ∧
      (LinearMap.proj 0 : Dual V) ∉ restrictFlagSpace flag w 1 := by
  dsimp only
  let V := Fin 2 → F2
  let w : V := Pi.single 0 1
  let φ : Dual V := LinearMap.proj 0
  have hw : φ w = 1 := by
    change w 0 = 1
    simp [w]
  obtain ⟨original, hφ⟩ := Lib.RowPoly.exists_flag_mem_one w φ hw
  let flag : DualFlag V := ⟨original.subspace, original.monotone_subspace, original.finrank_subspace⟩
  have hφann : φ ∉ (F2 ∙ w).dualAnnihilator := by
    intro h
    have hz := ((F2 ∙ w).mem_dualAnnihilator φ).mp h w (Submodule.mem_span_singleton_self w)
    exact one_ne_zero (hw.symm.trans hz)
  have htop : flag.subspace 2 = ⊤ := original.subspace_eq_top (by simp [V])
  have hrestrict : restrictFlagSpace flag w 1 = (F2 ∙ w).dualAnnihilator := by
    unfold restrictFlagSpace
    rw [ite_eq_right (fun h => hφann (h hφ)), htop, top_inf_eq]
  refine ⟨flag, hrestrict, ?_⟩
  rw [hrestrict]
  exact hφann

/-- For the nonzero scalar direction the dual quotient has just its zero flag space. -/
example : ∃ flag' : DualFlag (F2 ⧸ (F2 ∙ (1 : F2))), quotientFlagMatches scalarFlag 1 flag' := by
  have hrank : finrank F2 (F2 ⧸ (F2 ∙ (1 : F2))) = 0 := by
    have h := (F2 ∙ (1 : F2)).finrank_quotient_add_finrank
    rw [finrank_span_singleton one_ne_zero, finrank_self] at h
    omega
  refine ⟨⟨fun _ => ⊥, monotone_const, fun j => by simp [hrank]⟩, ?_⟩
  intro j hj
  have hj' : j = 0 := by omega
  subst j
  simp [restrictFlagSpace, scalarFlag]

/-- For the direction along coordinate zero, the flags starting with the surviving coordinate
forms one and two fail the matching condition. -/
example :
    let V := Fin 3 → F2
    let w : V := Pi.single 0 1
    ∃ (flag : DualFlag V) (flag' : DualFlag (V ⧸ (F2 ∙ w))),
      ¬ quotientFlagMatches flag w flag' := by
  dsimp only
  let V := Fin 3 → F2
  let φ (i : Fin 3) : Dual V := LinearMap.proj i
  let e (i : Fin 3) : V := Pi.single i 1
  let w := e 0
  let W : Submodule F2 V := F2 ∙ w
  have hker (i : Fin 3) (hi : i ≠ 0) : W ≤ LinearMap.ker (φ i) := by
    apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    apply LinearMap.mem_ker.mpr
    change e 0 i = 0
    simp [e, hi]
  let φq := W.liftQ (φ 2) (hker 2 (by decide))
  have hφ (i : Fin 3) : φ i (e i) = 1 := by
    change e i i = 1
    simp [e]
  have hw : w ≠ 0 := by
    intro hz
    have heval : φ 0 w = 1 := hφ 0
    rw [hz, map_zero] at heval
    exact one_ne_zero heval.symm
  obtain ⟨original, h₁⟩ := Lib.RowPoly.exists_flag_mem_one (e 1) (φ 1) (hφ 1)
  obtain ⟨other, hq⟩ := Lib.RowPoly.exists_flag_mem_one (W.mkQ (e 2)) φq
    ((Submodule.liftQ_apply _ _ _).trans (hφ 2))
  let flag : DualFlag V := ⟨original.subspace, original.monotone_subspace, original.finrank_subspace⟩
  let flag' : DualFlag (V ⧸ W) := ⟨other.subspace, other.monotone_subspace, other.finrank_subspace⟩
  refine ⟨flag, flag', ?_⟩
  intro h
  have hdim : finrank F2 V = 3 := by simp [V]
  have hrank : finrank F2 (V ⧸ W) = 2 := by
    have hsum := W.finrank_quotient_add_finrank
    have hW : finrank F2 W = 1 := finrank_span_singleton hw
    rw [hW, hdim] at hsum
    omega
  have hpull : W.mkQ.dualMap φq = φ 2 := by
    change φq.comp W.mkQ = φ 2
    exact W.liftQ_mkQ _ _
  have hm : φ 2 ∈ (flag'.subspace 1).map W.mkQ.dualMap := Submodule.mem_map.mpr ⟨φq, hq, hpull⟩
  have hlevel : 1 ≤ finrank F2 (V ⧸ (F2 ∙ w)) := by
    change 1 ≤ finrank F2 (V ⧸ W)
    rw [hrank]
    decide
  rw [h 1 hlevel] at hm
  have hne : φ 1 ≠ 0 := by
    intro hz
    have heval := hφ 1
    rw [hz] at heval
    exact one_ne_zero heval.symm
  have heq : F2 ∙ φ 1 = flag.subspace 1 :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 h₁) (by
      rw [finrank_span_singleton hne, flag.finrank_subspace, hdim]
      decide)
  have hann : flag.subspace 1 ≤ W.dualAnnihilator := by
    rw [← heq, Submodule.span_singleton_le_iff_mem, W.mem_dualAnnihilator]
    intro z hz
    exact LinearMap.mem_ker.mp (hker 1 (by decide) hz)
  have hrestrict : restrictFlagSpace flag w 1 = flag.subspace 1 := by
    unfold restrictFlagSpace
    exact ite_eq_left hann
  rw [hrestrict, ← heq] at hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have heval := LinearMap.congr_fun hc (e 2)
  change c • (e 2 1) = e 2 2 at heval
  simp [e, show (1 : Fin 3) ≠ 2 by decide] at heval

private theorem sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

/-- A split of count two has a child count bound of one. -/
private theorem split_count_two : splitCount 2 (by decide) = 1 := by
  have hf : ⌊(1 : ℝ) / Real.sqrt 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by
    simpa only [one_div] using inv_lt_one_of_one_lt₀ sqrt_two_gt_one)
  simpa [splitCount] using hf

/-- For count two the layer width is one and the allowance is zero. -/
example : splitWidth 2 (by decide) = 1 ∧ splitAllowance 2 (by decide) = 0 := by
  simp [splitWidth, split_count_two, splitAllowance]

/-- The split allowance becomes one at count eighteen. -/
example : splitAllowance 17 (by decide) = 0 ∧ splitAllowance 18 (by decide) = 1 := by decide

/-- The split level formula yields signed integers, including negative levels for small profiles. -/
example : splitLevel (2 / 17) 2 (by norm_num) (by decide) = 2 ∧
    splitLevel (1 / 34) 2 (by norm_num) (by decide) = -2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlog : Real.logb (Real.sqrt 2) 2 = 2 := by
    calc
      _ = Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ 2) := congrArg (Real.logb _) hsq.symm
      _ = 2 := by
        rw [Real.logb_pow, Real.logb_self_eq_one sqrt_two_gt_one, mul_one]
        norm_num
  constructor
  · simp only [splitLevel, show 17 * (2 / 17 : ℝ) / ↑(2 - 1 : ℕ) = 2 by norm_num, hlog]
    norm_num
  · simp only [splitLevel, show 17 * (1 / 34 : ℝ) / ↑(2 - 1 : ℕ) = (2 : ℝ)⁻¹ by norm_num,
      Real.logb_inv, hlog]
    norm_num

/-- The profile loss in the tree step fits within the budget for the quotient induction. -/
example : 166 * Real.sqrt 2 < 256 := by
  have hs : Real.sqrt 2 < (3 : ℝ) / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- A difference with two detecting slots and one zero form. -/
private def splittingDifference : Difference F2 (Fin 3) :=
  ⟨1, 0, ![LinearMap.id, LinearMap.id, 0]⟩

/-- The zero form makes this difference evaluate to zero on every point function. -/
example : is_split_sum splittingDifference (by decide) 0 [] := by
  refine ⟨?_, by simp⟩
  intro k X _ _ g _
  have hz (t : F2) : g t splittingDifference.forms = 0 :=
    (g t).map_coord_zero 2 rfl
  simp [Difference.apply, Difference.listSum, hz]

/-- The original difference has too many detecting slots to occur as its own child. -/
example : ¬ is_split_sum splittingDifference (by decide) 0 [splittingDifference] := by
  intro h
  have hc : 2 ≤ splitCount 2 (by decide) := (h.2 splittingDifference (by simp)).1
  rw [split_count_two] at hc
  omega

/-- A chain consisting of the root alone needs no split. Extending it by another node
requires the root count to be at least two. -/
example :
    let hL : 0 < flagProfile scalarFlag bitEvaluation.2 := by
      change 0 < flagProfile scalarFlag (fun _ : Fin 1 => LinearMap.id)
      rw [scalar_flag_profile]
      norm_num
    is_split_chain scalarFlag 1 bitEvaluation.2 hL (fun _ : Fin (0 + 1) => detectingDifference) ∧
    ¬ is_split_chain scalarFlag 1 bitEvaluation.2 hL (fun _ : Fin (1 + 1) => detectingDifference) := by
  refine ⟨⟨rfl, fun i => i.elim0⟩, ?_⟩
  intro h
  obtain ⟨hc, _⟩ := h.2 0
  simp [detectingDifference, bitEvaluation, Difference.direction, Difference.count,
    detectionCount, hammingWeight, hammingNorm] at hc

/-- On every point function, `δ(x, y; ρ)` is the sum of `δ(x, z; ρ)` and `δ(z, y; ρ)` for any
intermediate point `z`. This pins `apply` and `listSum` on a nonempty list; it fails if `apply`
drops the second point or `listSum` keeps only one summand. -/
private theorem apply_eq_through {V I X : Type} [AddCommGroup V] [Module F2 V]
    [AddCommGroup X] [Module F2 X] (x y z : V) (ρ : I → Dual V) (g : PointFunction V I X) :
    (⟨x, y, ρ⟩ : Difference V I).apply g = Difference.listSum [⟨x, z, ρ⟩, ⟨z, y, ρ⟩] g := by
  simp only [Difference.apply, Difference.listSum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  rw [add_assoc, ← add_assoc (g z ρ), Lib.RowPoly.add_self_eq_zero_of_module, zero_add]

/-- The coordinate forms `0` and `1` on `F2^12`, in the coordinate flag: `κ_0 = 2`, `κ_1 = 1` and
`κ_j = 0` for `j ≥ 2`. -/
private def chainForms : Fin 2 → Dual (Fin 12 → F2) := ![coord 0, coord 1]

/-- The point `e_0 + e_1`, detected by both forms. -/
private def chainPoint : Fin 12 → F2 := Pi.single 0 1 + Pi.single 1 1

/-- The intermediate point `e_0`. -/
private def chainMiddle : Fin 12 → F2 := Pi.single 0 1

/-- The root `δ(e_0 + e_1, 0; e_0*, e_1*)`. -/
private def chainRoot : Difference (Fin 12 → F2) (Fin 2) := ⟨chainPoint, 0, chainForms⟩

/-- The children `δ(e_0 + e_1, e_0)` and `δ(e_0, 0)`, with the forms unchanged. -/
private def chainChildren : List (Difference (Fin 12 → F2) (Fin 2)) :=
  [⟨chainPoint, chainMiddle, chainForms⟩, ⟨chainMiddle, 0, chainForms⟩]

private theorem chain_root_count : chainRoot.count = 2 := by
  simp [chainRoot, Difference.count, Difference.direction, detectionCount, hammingWeight,
    hammingNorm, chainForms, chainPoint]
  decide

/-- Each child has a direction detected by exactly one of the two forms. -/
private theorem chain_child_counts :
    (⟨chainPoint, chainMiddle, chainForms⟩ : Difference _ (Fin 2)).count = 1 ∧
    (⟨chainMiddle, 0, chainForms⟩ : Difference _ (Fin 2)).count = 1 := by
  constructor <;>
  simp [Difference.count, Difference.direction, detectionCount, hammingWeight, hammingNorm,
    chainForms, chainPoint, chainMiddle] <;> decide

private theorem split_count_of_eq_two (U : ℕ) (hU : 2 ≤ U) (h : U = 2) : splitCount U hU = 1 := by
  subst h
  exact split_count_two

/-- A split sum with a nonempty child list: the root of count two splits through `e_0` into two
children of count one, within the bound `U' = 1`. Fails if `apply` and `listSum` do not telescope,
or if `U' = 1 + ⌊(U - 1)/√2⌋` is below one at `U = 2`. -/
private theorem chain_split_sum (hU : 2 ≤ chainRoot.count) (μ : Dual (Fin 12 → F2)) :
    is_split_sum chainRoot hU μ chainChildren := by
  refine ⟨fun k X _ _ g _ => apply_eq_through _ _ _ _ g, ?_⟩
  intro child hchild
  simp only [chainChildren, List.mem_cons, List.mem_nil_iff, or_false] at hchild
  rw [split_count_of_eq_two _ hU chain_root_count]
  rcases hchild with rfl | rfl
  · exact ⟨chain_child_counts.1.le, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩
  · exact ⟨chain_child_counts.2.le, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩

/-- Every point function on a space of dimension `n` has degree at most `n`. -/
private theorem point_degree_at_most_finrank {V I X : Type} [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [AddCommGroup X] [Module F2 X] (g : PointFunction V I X) :
    point_degree_at_most (finrank F2 V) g := by
  intro σ
  rw [Lib.RowPoly.cube_degrees_le_iff_coefficients]
  intro R hR
  exact absurd (R.card_le_univ.trans_eq (Fintype.card_fin _)) (not_le.mpr hR)

/-- The point function `g_p(σ) = σ_0(p) σ_1(e_1)`, linear in each form. -/
private def splitProbe : PointFunction (Fin 12 → F2) (Fin 2) F2 := fun p =>
  (MultilinearMap.mkPiAlgebra F2 (Fin 2) F2).compLinearMap
    ![Module.Dual.eval F2 _ p, Module.Dual.eval F2 _ (Pi.single 1 1)]

/-- Control: dropping the second child breaks the equality clause, since `g_p` above gives `1` on
the root and `0` on the first child. Catches an equality clause that holds for every list, for
example one tested only on point functions that do not depend on the point. -/
example :
    ¬ is_split_sum chainRoot chain_root_count.ge 0 [⟨chainPoint, chainMiddle, chainForms⟩] := by
  intro h
  have := h.1 _ F2 splitProbe (point_degree_at_most_finrank splitProbe)
  simp [Difference.apply, Difference.listSum, splitProbe, chainRoot, chainForms, chainPoint,
    chainMiddle, coord] at this

/-- The profile of the two coordinate forms is `max(2, √2 · 1) = 2`, attained at level zero. -/
private theorem chain_profile : flagProfile (coordFlag 12) chainForms = 2 := by
  have hforms : chainForms = fun s => coord (![0, 1] s) := by
    ext s : 1
    fin_cases s <;> rfl
  have hκ (j : ℕ) : outsideCount (coordFlag 12) j chainForms =
      if j = 0 then 2 else if j = 1 then 1 else 0 := by
    rw [hforms, outsideCount_coord]
    split_ifs with h0 h1
    · subst h0
      decide
    · subst h1
      decide
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro s _
      fin_cases s <;> simp <;> omega
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  simp only [flagProfile, finrank_fin_fun]
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j <;> simp [hκ, hs]
    · simp [hκ, show j ≠ 0 by omega, show j ≠ 1 by omega]
  · let term (j : ℕ) := (Real.sqrt 2) ^ j * (outsideCount (coordFlag 12) j chainForms : ℝ)
    calc
      (2 : ℝ) = term 0 := by simp [term, hκ]
      _ ≤ _ := le_sup' term (show 0 ∈ range (12 + 1) by decide)

/-- For profile two and count two, the split level is `⌈log_{√2} 34⌉ = 11`, since
`(√2)^10 = 32 < 34 ≤ 32 √2 = (√2)^11`. -/
private theorem chain_level (L : ℝ) (U : ℕ) (hL : 0 < L) (hU : 2 ≤ U) (hL2 : L = 2)
    (hU2 : U = 2) : splitLevel L U hL hU = 11 := by
  subst hL2 hU2
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h10 : (Real.sqrt 2) ^ (10 : ℝ) = 32 := by
    rw [show (10 : ℝ) = ((2 * 5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, hsq]
    norm_num
  have h11 : (Real.sqrt 2) ^ (11 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (11 : ℝ) = ((2 * 5 + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ, pow_mul,
      hsq]
    norm_num
  have hs17 : (17 : ℝ) / 16 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  unfold splitLevel
  rw [Int.ceil_eq_iff]
  norm_num
  constructor
  · rw [Real.lt_logb_iff_rpow_lt sqrt_two_gt_one (by norm_num), h10]
    norm_num
  · rw [Real.logb_le_iff_le_rpow sqrt_two_gt_one (by norm_num), h11]
    linarith

/-- The chain predicate has a nontrivial instance: a two-node chain (`r = 1`) satisfies
`is_split_chain`. In `F2^12` with the coordinate flag, the root has profile `2` and count `2`,
level `11 < 12`, no form outside `E_11`, and the child `δ(e_0 + e_1, e_0)` of the split above.
Fails if no nonempty split sum exists or if the level is not below the dimension. This instance
does not meet the budget `256^k L ≤ (√2)^12` of `lem_chain_inv` and `lem_leaf_bound`
(`256 · 2 = 512 > 64`), so it says nothing about whether those lemmas are vacuous; the
dimension-18 chain at the end of this file meets it. -/
example : ∃ hL : 0 < flagProfile (coordFlag 12) chainForms,
    is_split_chain (r := 1) (coordFlag 12) chainPoint chainForms hL
      ![chainRoot, ⟨chainPoint, chainMiddle, chainForms⟩] := by
  refine ⟨by rw [chain_profile]; norm_num, rfl, ?_⟩
  intro s
  obtain rfl : s = 0 := Subsingleton.elim _ _
  refine ⟨chain_root_count.ge, ?_⟩
  intro p
  have hp : p = 11 := chain_level _ _ _ _ chain_profile chain_root_count
  have hout : outsideCount (coordFlag 12) 11 chainForms = 0 := by
    rw [show chainForms = fun s => coord (![0, 1] s) by
      ext s : 1
      fin_cases s <;> rfl, outsideCount_coord]
    decide
  rw [hp]
  exact ⟨by norm_num, by simp, hout.le.trans (Nat.zero_le _), 0, Submodule.zero_mem _,
    chainChildren, chain_split_sum _ 0, List.mem_cons_self⟩

/-- Control: the next node of a chain must be a child of a valid split, so the root cannot follow
itself, its count two exceeding `U' = 1`. Catches a chain condition that asks only for some split
to exist. -/
example : ∀ hL : 0 < flagProfile (coordFlag 12) chainForms,
    ¬ is_split_chain (r := 1) (coordFlag 12) chainPoint chainForms hL ![chainRoot, chainRoot] := by
  intro hL h
  obtain ⟨hU, _, _, _, μ, _, children, hsplit, hmem⟩ := h.2 0
  have hc := (hsplit.2 chainRoot hmem).1
  have hroot : (![chainRoot, chainRoot] (Fin.castSucc 0)).count = 2 := chain_root_count
  rw [split_count_of_eq_two _ hU hroot] at hc
  have h2 : chainRoot.count = 2 := chain_root_count
  omega

/-! The same chain in `F2^18`, where it meets the budget of `lem_chain_inv` and
`lem_leaf_bound`. -/

/-- The coordinate forms `0` and `1` on `F2^18`, in the coordinate flag: `κ_0 = 2`, `κ_1 = 1` and
`κ_j = 0` for `j ≥ 2`. -/
private def chainForms18 : Fin 2 → Dual (Fin 18 → F2) := ![coord 0, coord 1]

/-- The point `e_0 + e_1` of `F2^18`, detected by both forms. -/
private def chainPoint18 : Fin 18 → F2 := Pi.single 0 1 + Pi.single 1 1

/-- The intermediate point `e_0` of `F2^18`. -/
private def chainMiddle18 : Fin 18 → F2 := Pi.single 0 1

/-- The root `δ(e_0 + e_1, 0; e_0*, e_1*)` in `F2^18`. -/
private def chainRoot18 : Difference (Fin 18 → F2) (Fin 2) := ⟨chainPoint18, 0, chainForms18⟩

/-- The children `δ(e_0 + e_1, e_0)` and `δ(e_0, 0)` in `F2^18`, with the forms unchanged. -/
private def chainChildren18 : List (Difference (Fin 18 → F2) (Fin 2)) :=
  [⟨chainPoint18, chainMiddle18, chainForms18⟩, ⟨chainMiddle18, 0, chainForms18⟩]

private theorem chain_root_count18 : chainRoot18.count = 2 := by
  simp [chainRoot18, Difference.count, Difference.direction, detectionCount, hammingWeight,
    hammingNorm, chainForms18, chainPoint18]
  decide

/-- Each child in `F2^18` has a direction detected by exactly one of the two forms. -/
private theorem chain_child_counts18 :
    (⟨chainPoint18, chainMiddle18, chainForms18⟩ : Difference _ (Fin 2)).count = 1 ∧
    (⟨chainMiddle18, 0, chainForms18⟩ : Difference _ (Fin 2)).count = 1 := by
  constructor <;>
  simp [Difference.count, Difference.direction, detectionCount, hammingWeight, hammingNorm,
    chainForms18, chainPoint18, chainMiddle18] <;> decide

/-- The split of the root of count two through `e_0` into two children of count one, in
`F2^18`. -/
private theorem chain_split_sum18 (hU : 2 ≤ chainRoot18.count) (μ : Dual (Fin 18 → F2)) :
    is_split_sum chainRoot18 hU μ chainChildren18 := by
  refine ⟨fun k X _ _ g _ => apply_eq_through _ _ _ _ g, ?_⟩
  intro child hchild
  simp only [chainChildren18, List.mem_cons, List.mem_nil_iff, or_false] at hchild
  rw [split_count_of_eq_two _ hU chain_root_count18]
  rcases hchild with rfl | rfl
  · exact ⟨chain_child_counts18.1.le, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩
  · exact ⟨chain_child_counts18.2.le, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩

/-- In `F2^18` the profile of the two coordinate forms is still `max(2, √2 · 1) = 2`. -/
private theorem chain_profile18 : flagProfile (coordFlag 18) chainForms18 = 2 := by
  have hforms : chainForms18 = fun s => coord (![0, 1] s) := by
    ext s : 1
    fin_cases s <;> rfl
  have hκ (j : ℕ) : outsideCount (coordFlag 18) j chainForms18 =
      if j = 0 then 2 else if j = 1 then 1 else 0 := by
    rw [hforms, outsideCount_coord]
    split_ifs with h0 h1
    · subst h0
      decide
    · subst h1
      decide
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro s _
      fin_cases s <;> simp <;> omega
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  simp only [flagProfile, finrank_fin_fun]
  apply le_antisymm
  · refine sup'_le _ _ fun j hj => ?_
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j <;> simp [hκ, hs]
    · simp [hκ, show j ≠ 0 by omega, show j ≠ 1 by omega]
  · let term (j : ℕ) := (Real.sqrt 2) ^ j * (outsideCount (coordFlag 18) j chainForms18 : ℝ)
    calc
      (2 : ℝ) = term 0 := by simp [term, hκ]
      _ ≤ _ := le_sup' term (show 0 ∈ range (18 + 1) by decide)

/-- A chain with `r = 1` that meets the hypotheses of `lem_chain_inv` and `lem_leaf_bound`, so
neither lemma is vacuous past the root. In `F2^18` with the coordinate flag the forms
`e_0*, e_1*` have profile `L = 2`, and the budget for `k = 1` holds with equality:
`256 · 2 = 512 = (√2)^18`. The root `δ(e_0 + e_1, 0)` has count `2`, level `11 < 18` (equal to
the bound `18 - 7` in `lem_chain_inv`) and no form outside `E_11`; the next node is the child
`δ(e_0 + e_1, e_0)` of its split through `e_0`. That child has count one, the terminal hypothesis
of `lem_leaf_bound`. Fails if the profile were larger than the maximum `2` of the weighted counts
(for example their sum `2 + √2`, which breaks the budget), if no nonempty split sum exists, or if
the child's count were above one. -/
example : ∃ hL : 0 < flagProfile (coordFlag 18) chainForms18,
    (256 : ℝ) ^ 1 * flagProfile (coordFlag 18) chainForms18 ≤
        Real.sqrt 2 ^ Module.finrank F2 (Fin 18 → F2) ∧
      is_split_chain (r := 1) (coordFlag 18) chainPoint18 chainForms18 hL
        ![chainRoot18, ⟨chainPoint18, chainMiddle18, chainForms18⟩] ∧
      (![chainRoot18, ⟨chainPoint18, chainMiddle18, chainForms18⟩] (Fin.last 1)).count ≤ 1 := by
  refine ⟨by rw [chain_profile18]; norm_num, ?_, ⟨rfl, ?_⟩, chain_child_counts18.1.le⟩
  · have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [chain_profile18, finrank_fin_fun, show 18 = 2 * 9 from rfl, pow_mul, hsq]
    norm_num
  intro s
  obtain rfl : s = 0 := Subsingleton.elim _ _
  refine ⟨chain_root_count18.ge, ?_⟩
  intro p
  have hp : p = 11 := chain_level _ _ _ _ chain_profile18 chain_root_count18
  have hout : outsideCount (coordFlag 18) 11 chainForms18 = 0 := by
    rw [show chainForms18 = fun s => coord (![0, 1] s) by
      ext s : 1
      fin_cases s <;> rfl, outsideCount_coord]
    decide
  rw [hp]
  exact ⟨by norm_num, by simp, hout.le.trans (Nat.zero_le _), 0, Submodule.zero_mem _,
    chainChildren18, chain_split_sum18 _ 0, List.mem_cons_self⟩

/-- Control: in `F2^12` the same forms miss the budget of `lem_chain_inv` and `lem_leaf_bound`
for every `k ≥ 1`, since `256^k · 2 ≥ 512 > 64 = (√2)^12`. This checks the claim in the
docstring of the dimension-12 chain, and is why the chain above is taken in `F2^18`. It fails if
the profile of `e_0*, e_1*` were at most `1/4`, for example if `flagProfile` took the minimum of
the weighted counts `(√2)^j κ_j` over `j ≤ 12` (which is `0`) instead of their maximum. -/
example : ∀ k : ℕ, 1 ≤ k → ¬ (256 : ℝ) ^ k * flagProfile (coordFlag 12) chainForms ≤
    Real.sqrt 2 ^ Module.finrank F2 (Fin 12 → F2) := by
  intro k hk h
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [chain_profile, finrank_fin_fun, show 12 = 2 * 6 from rfl, pow_mul, hsq] at h
  have h256 : (256 : ℝ) ≤ 256 ^ k := le_self_pow₀ (by norm_num) (by omega)
  norm_num at h
  linarith

