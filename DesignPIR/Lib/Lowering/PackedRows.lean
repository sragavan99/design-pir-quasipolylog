import DesignPIR.Lib.Lowering.BinaryWeight
import DesignPIR.Lib.Lowering.MonomialSpan

/-! The packed answer and row forms from “Lowering an answer set”, with their Boolean degree bounds. -/

namespace DesignPIR.Lib.Lowering

open Finset

noncomputable section

variable {X K : Type} [DecidableEq X] [Field K] [Algebra F2 K] [CharP K 2]
variable {a : Finset X}

/-- The paper's α, the field element obtained by packing the complemented answer bits. -/
def packedAnswer (e : a → K) : CubeFn X K :=
  ∑ p : a, e p • (1 + fieldMonomial K ({p.1}, ∅))

/-- The paper's ζ for one row, using only the supplied entries. -/
def rowSum (e : a → K) (u : Finset X) : CubeFn X K :=
  ∑ p : a, e p • (fieldMonomial K (∅, {u}) + fieldMonomial K (∅, {insert p.1 u}))

/-- The paper's ξ for one row. The two summands have the same change under the shift. -/
def invariantRow (e : a → K) (u : Finset X) : CubeFn X K :=
  ∑ p : a, e p • (fieldMonomial K (∅, {insert p.1 u}) + fieldMonomial K ({p.1}, {u}))

omit [DecidableEq X] [CharP K 2] in
theorem packedAnswer_apply (e : a → K) (l : X → F2) (y : Finset X → F2) :
    packedAnswer e l y = ∑ p : a, e p * (1 + algebraMap F2 K (l p.1)) := by
  simp [packedAnswer, fieldMonomial, monomial, Finset.sum_apply, smul_eq_mul, mul_add]

omit [CharP K 2] in
theorem rowSum_apply (e : a → K) (u : Finset X) (l : X → F2) (y : Finset X → F2) :
    rowSum e u l y =
      ∑ p : a, e p * (algebraMap F2 K (y u) + algebraMap F2 K (y (insert p.1 u))) := by
  simp [rowSum, fieldMonomial, monomial, Finset.sum_apply, smul_eq_mul, mul_add]

omit [CharP K 2] in
theorem invariantRow_apply (e : a → K) (u : Finset X) (l : X → F2) (y : Finset X → F2) :
    invariantRow e u l y = ∑ p : a, e p *
      (algebraMap F2 K (y (insert p.1 u)) + algebraMap F2 K (l p.1) * algebraMap F2 K (y u)) := by
  simp [invariantRow, fieldMonomial, monomial, Finset.sum_apply, smul_eq_mul, mul_add]

theorem invariantRow_eq_rowSum_add (e : a → K) (u : Finset X) (l : X → F2) (y : Finset X → F2) :
    invariantRow e u l y = rowSum e u l y + algebraMap F2 K (y u) * packedAnswer e l y := by
  rw [invariantRow_apply, rowSum_apply, packedAnswer_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  let x := algebraMap F2 K (l p.1)
  let v := algebraMap F2 K (y u)
  let w := algebraMap F2 K (y (insert p.1 u))
  change e p * (w + x * v) = e p * (v + w) + v * (e p * (1 + x))
  calc
    _ = e p * (w + x * v) + e p * (v + v) := by rw [CharTwo.add_self_eq_zero, mul_zero, add_zero]
    _ = _ := by ring

theorem invariantRow_shift (e : a → K) (u : Finset X) (l : X → F2) (y : Finset X → F2) :
    invariantRow e u l (y + shift l) = invariantRow e u l y := by
  simp only [invariantRow_apply, Pi.add_apply, map_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : shift l (insert p.1 u) = l p.1 * shift l u := prod_insert_bit l p.1 u
  rw [hs, map_mul]
  let x := algebraMap F2 K (l p.1)
  let v := algebraMap F2 K (y u)
  let w := algebraMap F2 K (y (insert p.1 u))
  let d := algebraMap F2 K (shift l u)
  change e p * (w + x * d + x * (v + d)) = e p * (w + x * v)
  calc
    _ = e p * (w + x * v + (x * d + x * d)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

omit [DecidableEq X] [CharP K 2] in
private theorem packedAnswer_eq_zero_iff (e : Module.Basis a F2 K)
    (l : X → F2) (y : Finset X → F2) :
    packedAnswer e l y = 0 ↔ ∀ p ∈ a, l p = 1 := by
  have hexpr : packedAnswer e l y = ∑ p : a, (1 + l p.1) • e p := by
    rw [packedAnswer_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [Algebra.smul_def, map_add, map_one, mul_comm]
  constructor
  · intro h p hp
    have hrepr := congrArg (fun z : K => (e.repr z) ⟨p, hp⟩) h
    rw [hexpr, e.repr_sum_self, map_zero, Finsupp.zero_apply] at hrepr
    rcases bit_eq_zero_or_one (l p) with hl | hl
    · simp [hl] at hrepr
    · exact hl
  · intro hl
    rw [hexpr]
    exact Finset.sum_eq_zero (fun p _ => by rw [hl p.1 p.2, CharTwo.add_self_eq_zero, zero_smul])

omit [DecidableEq X] in
/-- The full answer monomial is the indicator of the vanishing packed answer. -/
theorem packedAnswer_indicator [Fintype K] (ha : 0 < a.card)
    (hcard : Fintype.card K = 2 ^ a.card) (e : Module.Basis a F2 K)
    (l : X → F2) (y : Finset X → F2) :
    algebraMap F2 K (shift l a) = 1 + packedAnswer e l y ^ (2 ^ a.card - 1) := by
  by_cases h : packedAnswer e l y = 0
  · have hl := (packedAnswer_eq_zero_iff e l y).mp h
    have hshift : shift l a = 1 := Finset.prod_eq_one hl
    have hQ : 2 ^ a.card - 1 ≠ 0 := by
      have hp := Nat.one_lt_pow (Nat.ne_of_gt ha) (by decide : 1 < 2)
      omega
    rw [hshift, h, zero_pow hQ, add_zero, map_one]
  · obtain ⟨p, hp⟩ := not_forall.mp (mt (packedAnswer_eq_zero_iff e l y).mpr h)
    obtain ⟨hp, hl⟩ := not_forall.mp hp
    have hl0 : l p = 0 := (bit_eq_zero_or_one (l p)).resolve_right hl
    have hshift : shift l a = 0 := Finset.prod_eq_zero hp hl0
    rw [hshift, map_zero, ← hcard, FiniteField.pow_card_sub_one_eq_one _ h, CharTwo.add_self_eq_zero]

omit [DecidableEq X] [CharP K 2] in
private theorem fieldMonomial_pow_two_pow (m : CubeMonomial X) (j : ℕ) :
    fieldMonomial K m ^ (2 ^ j) = fieldMonomial K m := by
  funext l y
  simp only [Pi.pow_apply, fieldMonomial, ← map_pow]
  rw [ZMod.pow_card_pow]

omit [DecidableEq X] [Algebra F2 K] in
private theorem pow_two_pow_sum_smul {ι : Type} [Fintype ι] (e : ι → K)
    (f : ι → CubeFn X K) (j : ℕ) (hf : ∀ i, f i ^ (2 ^ j) = f i) :
    (∑ i, e i • f i) ^ (2 ^ j) = ∑ i, e i ^ (2 ^ j) • f i := by
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext l y
  simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hi := congrFun (congrFun (hf i) l) y
  simp only [Pi.pow_apply] at hi
  rw [hi]

omit [DecidableEq X] in
private theorem packedAnswer_pow_two_pow (e : a → K) (j : ℕ) :
    packedAnswer e ^ (2 ^ j) = packedAnswer (fun p => e p ^ (2 ^ j)) := by
  apply pow_two_pow_sum_smul
  intro p
  rw [add_pow_char_pow, one_pow, fieldMonomial_pow_two_pow]

private theorem invariantRow_pow_two_pow (e : a → K) (u : Finset X) (j : ℕ) :
    invariantRow e u ^ (2 ^ j) = invariantRow (fun p => e p ^ (2 ^ j)) u := by
  apply pow_two_pow_sum_smul
  intro p
  rw [add_pow_char_pow, fieldMonomial_pow_two_pow, fieldMonomial_pow_two_pow]

omit [CharP K 2] in
private theorem pow_mem_monomialSpan_of_bitFactors (x : CubeFn X K) (n k : ℕ)
    (p : ℕ → CubeMonomial X → Prop) (hone : p 0 (∅, ∅))
    (hmul : ∀ i j m l, p i m → p j l → p (i + j) (m.1 ∪ l.1, m.2 ∪ l.2))
    (h : ∀ j, x ^ (2 ^ j) ∈ monomialSpan K (p k)) :
    x ^ n ∈ monomialSpan K (p (wt n * k)) := by
  rw [pow_eq_prod_pow_bits, wt_eq_card_bitIndices, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  exact prod_mem_monomialSpan _ _ _ p hone hmul (fun j _ => h j)

theorem packedAnswer_pow_mem_answerBound (e : a → K) (n : ℕ) :
    packedAnswer e ^ n ∈ monomialSpan K (AnswerBound a (wt n)) := by
  rw [← Nat.mul_one (wt n)]
  apply pow_mem_monomialSpan_of_bitFactors _ _ 1 _ (by simp [AnswerBound]) answerBound_union
  intro j
  rw [packedAnswer_pow_two_pow]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · exact one_mem_monomialSpan (by simp [AnswerBound])
  · exact fieldMonomial_mem_span (by simp [AnswerBound, p.2])

theorem packedAnswer_pow_mem_entryBound (e : a → K) (n : ℕ) (U : Set (Finset X)) :
    packedAnswer e ^ n ∈ monomialSpan K (EntryBound U 0) := by
  rw [← Nat.mul_zero (wt n)]
  apply pow_mem_monomialSpan_of_bitFactors _ _ 0 _ (by simp [EntryBound]) entryBound_union
  intro j
  rw [packedAnswer_pow_two_pow]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · exact one_mem_monomialSpan (by simp [EntryBound])
  · exact fieldMonomial_mem_span (by simp [EntryBound])

theorem invariantRow_pow_mem_entryBound (e : a → K) (u : Finset X) (n : ℕ)
    (U : Set (Finset X)) (hu : u ∈ U) (hins : ∀ p ∈ a, insert p u ∈ U) :
    invariantRow e u ^ n ∈ monomialSpan K (EntryBound U (wt n)) := by
  rw [← Nat.mul_one (wt n)]
  apply pow_mem_monomialSpan_of_bitFactors _ _ 1 _ (by simp [EntryBound]) entryBound_union
  intro j
  rw [invariantRow_pow_two_pow]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply Submodule.add_mem <;> apply fieldMonomial_mem_span
  · simp [EntryBound, hins p.1 p.2]
  · simp [EntryBound, hu]

end

end DesignPIR.Lib.Lowering
