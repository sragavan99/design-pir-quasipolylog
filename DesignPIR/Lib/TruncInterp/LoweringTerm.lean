import DesignPIR.Lib.TruncInterp.Cube
import DesignPIR.Lib.TruncInterp.LoweringScalar
import DesignPIR.Lib.Barrier.Bound

/-! The field-valued contribution of an individual term to a lowering step. -/

namespace DesignPIR.Lib.TruncInterp

open Finset

noncomputable section

private theorem cubeEvaluate_prod_loweringEntryMap {w : ℕ} {E : Type} [Field E]
    [Algebra F2 E] (a s : Finset (Fin w)) (S : Finset (Finset (Fin w))) (x : E)
    (y : EntryVector E (Fin w))
    (hrows : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (loweringRow u a 1) (loweringRow v a 1)) :
    cubeEvaluate y (fun z => ∏ u ∈ S, loweringEntryMap a s x (EntryVector.ofBinary z) u) =
      ∏ u ∈ S, loweringEntryMap a s x y u := by
  classical
  let c (_ : S) (i : Fin a.card × Bool) : E :=
    if i.2 then
      if (a.orderIsoOfFin rfl i.1 : Fin w) ∈ s then x ^ i.1.val else 0
    else x ^ i.1.val
  let v (u : S) (i : Fin a.card × Bool) : Finset (Fin w) :=
    if i.2 then u.1 else insert (a.orderIsoOfFin rfl i.1 : Fin w) u.1
  have hmem (u : S) (i : Fin a.card × Bool) : v u i ∈ loweringRow u.1 a 1 := by
    unfold v
    split
    · exact Barrier.mem_loweringRow_self _ _ _
    · exact Barrier.insert_mem_loweringRow_one _ _ (a.orderIsoOfFin rfl i.1).property
  have hv (d : S → Fin a.card × Bool) : Function.Injective (fun u => v u (d u)) := by
    intro u u' h
    by_contra hne
    have hne' : u.1 ≠ u'.1 := fun h => hne (Subtype.ext h)
    exact disjoint_left.mp (hrows u.1 u.2 u'.1 u'.2 hne') (hmem u (d u))
      (by change v u (d u) = v u' (d u') at h; rw [h]; exact hmem u' (d u'))
  have hprod (t : EntryVector E (Fin w)) :
      (∏ u ∈ S, loweringEntryMap a s x t u) =
        ∏ u : S, ∑ i : Fin a.card × Bool, c u i * t (v u i) := by
    rw [← Finset.prod_attach, attach_eq_univ]
    apply prod_congr rfl
    intro u _
    rw [loweringEntryMap_apply, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [c, v, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all [mul_add, add_comm]
  rw [show (fun z => ∏ u ∈ S, loweringEntryMap a s x (EntryVector.ofBinary z) u) =
    _ from funext (fun z => hprod (EntryVector.ofBinary z)), hprod y]
  exact cubeEvaluate_prod_linear y c v hv

theorem evalAnswerCoefficient_gap_lowering {j : ℕ}
    (a b : Finset (Fin (lagrangeWidth j))) (ha : 0 < a.card) (hb : b ⊂ a)
    (S : Finset (Finset (Fin (lagrangeWidth j)))) (hS : S.card = 2 ^ j)
    (nodes : Finset (StageField j))
    (hnodes : (S.card + 1) * (a.card - 1) < nodes.card)
    (y : StageEntries j)
    (hrows : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (loweringRow u a 1) (loweringRow v a 1)) :
    let data := loweringData nodes
    (gapOneLowering a ha S).evalAnswerCoefficient b y =
      ∑ s ∈ b.powerset, ∑ x : data.nodes,
        data.weight a s x * ∏ u ∈ S, data.entryMap a s x y u := by
  classical
  intro data
  have hbinary (z : EntryVector F2 (Fin (lagrangeWidth j))) :
      algebraMap F2 (StageField j) ((gapOneLowering a ha S).answerCoefficient b z) =
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * ∏ u ∈ S, data.entryMap a s x (EntryVector.ofBinary z) u := by
    simp only [MLPoly.answerCoefficient, cubeCoeff, map_sum]
    apply sum_congr rfl
    intro s hs
    have hnot : ¬ a ⊆ s := fun h => (ssubset_iff_subset_not_subset.mp hb).2
      (h.trans (mem_powerset.mp hs))
    have hzero :
        Lowering.fieldMonomial (GaloisField 2 a.card) (a, S) (ind s) z = 0 := by
      change algebraMap F2 _ (cubeMono a (ind s) * ∏ u ∈ S, z u) = 0
      rw [BooleanCube.cubeMono_ind, ite_eq_right hnot, zero_mul, map_zero]
    simp only [gapOneLowering, gapOneFieldPolynomial, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      Finset.prod_apply]
    rw [hzero, zero_add, ← loweringAlpha_eq_packedAnswer]
    simpa only [data, loweringData, dite_eq_left ha, hS] using!
      interpolate_lowering_on_binary a s ha S nodes z hnodes
  rw [evalAnswerCoefficient_eq_cubeEvaluate]
  rw [show (fun z => algebraMap F2 (StageField j) ((gapOneLowering a ha S).answerCoefficient b z)) =
    _ from funext hbinary, cubeEvaluate_sum]
  apply sum_congr rfl
  intro s _
  rw [cubeEvaluate_sum]
  apply sum_congr rfl
  intro x _
  rw [cubeEvaluate_const_mul]
  exact congrArg (data.weight a s x * ·) (cubeEvaluate_prod_loweringEntryMap a s S
    (x : StageField j) y hrows)

end

end DesignPIR.Lib.TruncInterp
