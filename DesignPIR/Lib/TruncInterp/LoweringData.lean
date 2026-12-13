import DesignPIR.Lib.TruncInterp.Functional

/-! The node count and explicit maps of a lowering step. -/

namespace DesignPIR.Lib.TruncInterp

open Finset
open scoped Polynomial

noncomputable section

/-- The row substitution evaluated at one interpolation node. -/
def loweringEntryMap {w : ℕ} {E : Type} [Field E] (a s : Finset (Fin w)) (x : E) :
    EntryVector E (Fin w) →ₗ[E] EntryVector E (Fin w) :=
  LinearMap.pi fun u =>
    ∑ i : Fin a.card,
      let p : Fin w := a.orderIsoOfFin rfl i
      x ^ i.val • (LinearMap.proj (R := E) (φ := fun _ : Finset (Fin w) => E) (insert p u) +
        if p ∈ s then LinearMap.proj u else 0)

theorem loweringEntryMap_apply {w : ℕ} {E : Type} [Field E]
    (a s : Finset (Fin w)) (x : E) (y : EntryVector E (Fin w)) (u : Finset (Fin w)) :
    loweringEntryMap a s x y u =
      ∑ i : Fin a.card,
        let p : Fin w := a.orderIsoOfFin rfl i
        x ^ i.val * (y (insert p u) + if p ∈ s then y u else 0) := by
  simp only [loweringEntryMap, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

/-- The complemented answer bits packed in the field of a lowering. -/
def loweringAlpha {w : ℕ} (a s : Finset (Fin w)) (ha : 0 < a.card) :
    GaloisField 2 a.card :=
  ∑ p : a, if (p : Fin w) ∈ s then 0 else loweringBasis a ha p

open Classical in
/-- The prescribed weights and maps for a set of interpolation nodes. -/
def loweringData {j : ℕ} (nodes : Finset (StageField j)) : LoweringInterpolationData j where
  nodes := nodes
  weight a s x :=
    if ha : 0 < a.card then
      interpolationWeight (loweringGenerator a) (loweringProjection a ha) nodes x *
        evaluatePowerBasis (galoisBasis a.card ha) (x : StageField j)
          (loweringAlpha a s ha ^ (2 ^ a.card - 1 - 2 ^ j))
    else 0
  entryMap a s x := loweringEntryMap a s (x : StageField j)

theorem loweringData_followsFormula {j ℓ : ℕ} (nodes : Finset (StageField j)) :
    (loweringData nodes).FollowsFormula ℓ := by
  intro a _ ha b _ s _ x
  refine ⟨?_, fun y u => loweringEntryMap_apply a s (x : StageField j) y u⟩
  simp only [loweringData, dite_eq_left ha, loweringAlpha]

theorem loweringEntryMap_dependsOn {w : ℕ} {E : Type} [Field E]
    (a s : Finset (Fin w)) (x : E) (u : Finset (Fin w)) :
    EntryVector.DependsOn (fun y => loweringEntryMap a s x y u)
      (insert u (a.image fun p => insert p u)) := by
  intro y z h
  change loweringEntryMap a s x y u = loweringEntryMap a s x z u
  rw [loweringEntryMap_apply, loweringEntryMap_apply]
  apply sum_congr rfl
  intro i _
  let p : Fin w := a.orderIsoOfFin rfl i
  have hpu : y (insert p u) = z (insert p u) :=
    h _ (mem_insert_of_mem (mem_image_of_mem _ (a.orderIsoOfFin rfl i).property))
  have hu : y u = z u := h _ (mem_insert_self _ _)
  change x ^ i.val * (y (insert p u) + if p ∈ s then y u else 0) =
    x ^ i.val * (z (insert p u) + if p ∈ s then z u else 0)
  rw [hpu, hu]

theorem lowering_nodes_card_le {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ : ℓ ≤ 2 * j - 1) :
    1 + (2 ^ j + 1) * (ℓ - 1) ≤ 4 * j * 2 ^ j := by
  have hd : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  calc
    _ ≤ 1 + (2 * 2 ^ j) * (2 * j - 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
    _ ≤ (2 * 2 ^ j) * (2 * j - 2 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ (2 * 2 ^ j) * (2 * j) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem lowering_bound_le {j : ℕ} (hj : 2 ≤ j) : 4 * j * 2 ^ j ≤ 2 ^ (2 * j + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  have hn : n + 2 ≤ (2 : ℕ) ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n.succ + 1 = n + 1 + 1 by omega, pow_succ]
      omega
  calc
    4 * (n + 2) * 2 ^ (n + 2) ≤ 4 * 2 ^ (n + 1) * 2 ^ (n + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
    _ = 2 ^ (2 * (n + 2) + 1) := by
      rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_add, ← pow_add]
      congr 1
      omega

/-- The next step after the lowering prefix is the step with answer-set size `ℓ`. -/
theorem lagrangeStagePolynomial_loweringPrefix_succ {j ℓ : ℕ}
    (hlo : j + 1 ≤ ℓ) (hhi : ℓ ≤ 2 * j - 1) :
    lagrangeStagePolynomial j (loweringPrefix j ℓ + 1) =
      lagrangeLoweringStep ℓ (lagrangeStagePolynomial j (loweringPrefix j ℓ)) := by
  have hnext : loweringPrefix j ℓ < j - 1 := by unfold loweringPrefix; omega
  let L := (List.range' (j + 1) (j - 1)).reverse
  have hindex : loweringPrefix j ℓ < L.length := by simpa [L] using hnext
  have hget : L[loweringPrefix j ℓ] = ℓ := by
    dsimp [L]
    rw [List.getElem_reverse]
    simp only [List.length_range', List.getElem_range']
    unfold loweringPrefix
    omega
  cases j with
  | zero => omega
  | succ j =>
    simp only [lagrangeStagePolynomial, applyLagrangeLowerings]
    change (L.take (loweringPrefix (j + 1) ℓ + 1)).foldl _ _ =
      lagrangeLoweringStep ℓ ((L.take (loweringPrefix (j + 1) ℓ)).foldl _ _)
    rw [List.take_succ_eq_append_getElem hindex, hget, List.foldl_append]
    rfl

end

end DesignPIR.Lib.TruncInterp
