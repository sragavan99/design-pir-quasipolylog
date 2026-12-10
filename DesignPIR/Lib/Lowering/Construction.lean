import DesignPIR.Lib.Lowering.Homogeneous
import DesignPIR.Lib.Lowering.PackedRows

/-! The invariant polynomial used for lowering, and its two expansions. -/

namespace DesignPIR.Lib.Lowering

open Finset

noncomputable section

variable {X K : Type} [DecidableEq X] [Field K] [Algebra F2 K] [CharP K 2]
variable {a : Finset X} {D : ℕ}

/-- The homogenized row polynomial evaluated on the invariant forms. -/
def invariantPolynomial (e : a → K) (u : Fin D → Finset X) (P : MvPolynomial (Fin D) F2) :
    CubeFn X K :=
  fun l y => homogeneousEval (algebraMap F2 K) (2 ^ a.card - 1) P (packedAnswer e l y)
    (fun i => invariantRow e (u i) l y)

theorem invariantPolynomial_shift (e : a → K) (u : Fin D → Finset X)
    (P : MvPolynomial (Fin D) F2) (l : X → F2) (y : Finset X → F2) :
    invariantPolynomial e u P l (y + shift l) = invariantPolynomial e u P l y := by
  simp only [invariantPolynomial, packedAnswer_apply, invariantRow_shift]

/-- The original monomial plus the invariant polynomial, before projection to F2. -/
def loweredPolynomial (e : a → K) (u : Fin D → Finset X) (P : MvPolynomial (Fin D) F2) :
    CubeFn X K :=
  fieldMonomial K (a, univ.image u) + invariantPolynomial e u P

omit [CharP K 2] in
private theorem invariantPolynomial_eq_sum (e : a → K) (u : Fin D → Finset X)
    (P : MvPolynomial (Fin D) F2) :
    invariantPolynomial e u P = ∑ β ∈ P.support,
      algebraMap F2 K (P.coeff β) • (packedAnswer e ^ (2 ^ a.card - 1 - ∑ i, β i) *
        ∏ i, invariantRow e (u i) ^ β i) := by
  funext l y
  simp only [invariantPolynomial, homogeneousEval, Finset.sum_apply, Finset.prod_apply,
    Pi.smul_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, mul_assoc]

private theorem invariantPolynomial_mem_entryBound (e : a → K) (u : Fin D → Finset X)
    (P : MvPolynomial (Fin D) F2) (U : Set (Finset X))
    (hu : ∀ i, u i ∈ U) (hins : ∀ i p, p ∈ a → insert p (u i) ∈ U) :
    invariantPolynomial e u P ∈ monomialSpan K (EntryBound U (entryDeg P)) := by
  rw [invariantPolynomial_eq_sum]
  apply Submodule.sum_mem
  intro β hβ
  apply Submodule.smul_mem
  have hrows := prod_mem_monomialSpan univ
    (fun i => invariantRow e (u i) ^ β i) (fun i => wt (β i)) (EntryBound U)
    (by simp [EntryBound]) entryBound_union
    (fun i _ => invariantRow_pow_mem_entryBound e (u i) _ U (hu i) (fun p hp => hins i p hp))
  have hmul := mul_mem_monomialSpan (packedAnswer_pow_mem_entryBound e (2 ^ a.card - 1 - ∑ i, β i) U)
    hrows (entryBound_union 0 _)
  apply monomialSpan_mono _ hmul
  intro m hm
  have hwt : ∑ i, wt (β i) ≤ entryDeg P :=
    Finset.le_sup (f := fun γ : Fin D →₀ ℕ => ∑ i, wt (γ i)) hβ
  exact ⟨hm.1, (by simpa only [zero_add] using hm.2 : m.2.card ≤ ∑ i, wt (β i)).trans hwt⟩

/-- The first expansion bounds the entries by the entry degree of the row polynomial. -/
theorem loweredPolynomial_mem_entryBound (e : a → K) (u : Fin D → Finset X)
    (P : MvPolynomial (Fin D) F2) (U : Set (Finset X))
    (hu : ∀ i, u i ∈ U) (hins : ∀ i p, p ∈ a → insert p (u i) ∈ U) :
    loweredPolynomial e u P ∈ monomialSpan K (EntryBound U (max D (entryDeg P))) := by
  apply Submodule.add_mem
  · apply fieldMonomial_mem_span
    constructor
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hu i
    · exact (card_image_le.trans_eq (Fintype.card_fin D)).trans (le_max_left _ _)
  · exact monomialSpan_mono (fun _ hm => ⟨hm.1, hm.2.trans (le_max_right _ _)⟩)
      (invariantPolynomial_mem_entryBound e u P U hu hins)

/-- The possible supported exponents with weight at least h in a Boolean translate. -/
def gapSupport (h : ℕ) (P : MvPolynomial (Fin D) F2) : Finset (Fin D →₀ ℕ) :=
  univ.biUnion fun b : Fin D → F2 =>
    (translate P b).support.filter (fun β => h ≤ wt (∑ i, β i))

theorem mem_gapSupport_degree_weight {h : ℕ} {P : MvPolynomial (Fin D) F2}
    {β : Fin D →₀ ℕ} (hβ : β ∈ gapSupport h P) :
    (∑ i, β i) ≤ P.totalDegree ∧ h ≤ wt (∑ i, β i) := by
  obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hβ
  obtain ⟨hs, hw⟩ := Finset.mem_filter.mp hb
  exact ⟨(sum_exponents_le_totalDegree hs).trans (totalDegree_translate_le P b), hw⟩

private theorem sum_exponents_ne_zero {β : Fin D →₀ ℕ} (hβ : β ≠ 0) : (∑ i, β i) ≠ 0 := by
  intro hs
  apply hβ
  ext i
  have hi := Finset.single_le_sum (f := fun i => β i) (fun i _ => Nat.zero_le (β i)) (mem_univ i)
  rw [hs] at hi
  exact Nat.eq_zero_of_le_zero hi

omit [CharP K 2] in
private theorem homogeneousEval_translate_eq_sum (Q h : ℕ) (P : MvPolynomial (Fin D) F2)
    (hh : 0 < h) (hrow : IsRowPoly h P) (b : Fin D → F2) (t : K) (z : Fin D → K) :
    homogeneousEval (algebraMap F2 K) Q (translate P b) t z =
      algebraMap F2 K (∏ i, b i) * t ^ Q +
      ∑ β ∈ gapSupport h P, algebraMap F2 K ((translate P b).coeff β) *
        t ^ (Q - ∑ i, β i) * ∏ i, z i ^ β i := by
  let term := fun β : Fin D →₀ ℕ => algebraMap F2 K ((translate P b).coeff β) *
    t ^ (Q - ∑ i, β i) * ∏ i, z i ^ β i
  change (∑ β ∈ (translate P b).support, term β) =
    algebraMap F2 K (∏ i, b i) * t ^ Q + ∑ β ∈ gapSupport h P, term β
  have hs : (translate P b).support ⊆ insert 0 (gapSupport h P) := by
    intro β hβ
    by_cases hzero : β = 0
    · exact Finset.mem_insert.mpr (Or.inl hzero)
    · have hwt := wt_pos (sum_exponents_ne_zero hzero)
      have hgap : h ≤ wt (∑ i, β i) := by
        by_contra! hlt
        exact (hrow b).2 β hβ ⟨hwt, hlt⟩
      exact Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hβ, hgap⟩⟩
  have hzero : 0 ∉ gapSupport h P := by
    intro hz
    have hle := (mem_gapSupport_degree_weight hz).2
    simp [wt, Nat.digits_zero, Nat.not_le_of_gt hh] at hle
  have hsum : (∑ β ∈ (translate P b).support, term β) = ∑ β ∈ insert 0 (gapSupport h P), term β := by
    refine Finset.sum_subset hs fun β _ hβ => ?_
    simp [term, MvPolynomial.notMem_support_iff.mp hβ]
  rw [hsum, Finset.sum_insert hzero]
  simp [term, (hrow b).1]

/-- The entry-only factor in the second expansion. -/
def translatedRowFactor (e : a → K) (u : Fin D → Finset X)
    (P : MvPolynomial (Fin D) F2) (β : Fin D →₀ ℕ) (y : Finset X → F2) : K :=
  algebraMap F2 K ((translate P (fun i => y (u i))).coeff β) *
    ∏ i, rowSum e (u i) 0 y ^ β i

/-- The second expansion cancels the full answer monomial using the constant coefficient
of each translate. Each remaining answer factor has exponent of binary weight at most r-h. -/
theorem loweredPolynomial_eq_answerExpansion [Fintype K] (ha : 0 < a.card)
    (hcard : Fintype.card K = 2 ^ a.card) (e : Module.Basis a F2 K) (u : Fin D → Finset X)
    (P : MvPolynomial (Fin D) F2) (h : ℕ) (hh : 0 < h) (hu : Function.Injective u)
    (hP : P.totalDegree ≤ 2 ^ a.card - 1) (hrow : IsRowPoly h P) :
    loweredPolynomial e u P =
      (fun _ y => algebraMap F2 K (∏ i, y (u i))) +
      ∑ β ∈ gapSupport h P, packedAnswer e ^ (2 ^ a.card - 1 - ∑ i, β i) *
        (fun _ y => translatedRowFactor e u P β y) := by
  funext l y
  let Q := 2 ^ a.card - 1
  let t := packedAnswer e l y
  let b := fun i => y (u i)
  let z := fun i => rowSum e (u i) l y
  let c := algebraMap F2 K (∏ i, b i)
  let s := ∑ β ∈ gapSupport h P, algebraMap F2 K ((translate P b).coeff β) *
    t ^ (Q - ∑ i, β i) * ∏ i, z i ^ β i
  have hτ : fieldMonomial K (a, univ.image u) l y = (1 + t ^ Q) * c := by
    rw [fieldMonomial, monomial, Finset.prod_image (fun i _ j _ h => hu h), map_mul]
    exact congrArg (fun x => x * c) (packedAnswer_indicator ha hcard e l y)
  have hI : invariantPolynomial e u P l y = c * t ^ Q + s := by
    calc
      _ = homogeneousEval (algebraMap F2 K) Q P t (fun i => z i + algebraMap F2 K (b i) * t) := by
        simp only [invariantPolynomial, invariantRow_eq_rowSum_add, Q, t, z, b]
      _ = homogeneousEval (algebraMap F2 K) Q (translate P b) t z :=
        homogeneousEval_translate _ Q P hP b t z
      _ = _ := homogeneousEval_translate_eq_sum Q h P hh hrow b t z
  simp only [loweredPolynomial, Pi.add_apply, hτ, hI]
  have hrhs : (∑ β ∈ gapSupport h P, packedAnswer e ^ (2 ^ a.card - 1 - ∑ i, β i) *
      (fun _ y => translatedRowFactor e u P β y) : CubeFn X K) l y = s := by
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, translatedRowFactor, s]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hz (i : Fin D) : rowSum e (u i) 0 y = z i := by simp only [rowSum_apply, z]
    simp only [hz, b, t, Q]
    ring
  rw [hrhs]
  change (1 + t ^ Q) * c + (c * t ^ Q + s) = c + s
  calc
    _ = c + (c * t ^ Q + c * t ^ Q) + s := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

end

end DesignPIR.Lib.Lowering
