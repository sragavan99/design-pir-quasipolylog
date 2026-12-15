import DesignPIR.Defs.TimingSmallTree
import DesignPIR.Lib.TreeScheme.RepeatOrdering

open private answerCoefficient_eq_sum from DesignPIR.Lib.TreeScheme.RepeatOrdering

/-! The timed repeat order preserves the binary product of a design term. -/

namespace DesignPIR.Lib.RTimingFacts

open Finset

private theorem timingRepeatedSet_mem {w : ℕ} {sets : Finset (Finset (Fin w))}
    (hne : sets.Nonempty) (p : ℕ) : timingRepeatedSet sets p ∈ sets := by
  classical
  let l := sets.toList.mergeSort fun u v => decide (¬ timingSetBefore v u)
  have hperm : l.Perm sets.toList := List.mergeSort_perm _ _
  have hpos : 0 < l.length := by
    rw [hperm.length_eq, Finset.length_toList]
    exact Finset.card_pos.mpr hne
  change l[p]?.getD (l[0]?.getD ∅) ∈ sets
  by_cases h : p < l.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact Finset.mem_toList.mp (hperm.mem_iff.mp (List.getElem_mem h))
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt h), Option.getD_none,
      List.getElem?_eq_getElem hpos, Option.getD_some]
    exact Finset.mem_toList.mp (hperm.mem_iff.mp (List.getElem_mem hpos))

private theorem exists_timingRepeatedSet_eq {w d : ℕ} {sets : Finset (Finset (Fin w))}
    (hd : sets.card ≤ d) {s : Finset (Fin w)} (hs : s ∈ sets) :
    ∃ p : Fin d, timingRepeatedSet sets p.val = s := by
  classical
  let l := sets.toList.mergeSort fun u v => decide (¬ timingSetBefore v u)
  have hperm : l.Perm sets.toList := List.mergeSort_perm _ _
  obtain ⟨p, hp, h⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr (Finset.mem_toList.mpr hs))
  have hlen : l.length ≤ d := by rw [hperm.length_eq, Finset.length_toList]; exact hd
  refine ⟨⟨p, hp.trans_le hlen⟩, ?_⟩
  change l[p]?.getD (l[0]?.getD ∅) = s
  rw [List.getElem?_eq_getElem hp, Option.getD_some, h]

private theorem prod_timingRepeatedSet {w d : ℕ} {sets : Finset (Finset (Fin w))}
    (hne : sets.Nonempty) (hd : sets.card ≤ d) (y : Finset (Fin w) → F2) :
    (∏ p : Fin d, y (timingRepeatedSet sets p.val)) = cubeMono sets y := by
  classical
  unfold cubeMono
  by_cases h : ∀ s ∈ sets, y s = 1
  · rw [Finset.prod_eq_one h]
    exact Finset.prod_eq_one fun p _ => h _ (timingRepeatedSet_mem hne p.val)
  · push Not at h
    obtain ⟨s, hs, hy⟩ := h
    have hzero : y s = 0 := (BooleanCube.bit_eq_zero_or_one (y s)).resolve_right hy
    obtain ⟨p, hp⟩ := exists_timingRepeatedSet_eq hd hs
    rw [Finset.prod_eq_zero hs hzero]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hp, hzero])

private noncomputable def timingTermTuple {Alphabet : Type} {w d : ℕ}
    {U : Finset (Finset (Fin w))} (H : MLPoly (Fin w)) (hU : H.querySets ⊆ U)
    (hne : ∀ m ∈ H.terms, m.2.Nonempty) (z : Fin w → Alphabet) (m : H.terms)
    (p : Fin d) : TableCoordinate Alphabet U :=
  let u := timingRepeatedSet m.val.2 p.val
  let hu := timingRepeatedSet_mem (hne m m.property) p.val
  ⟨⟨u, hU (Finset.mem_biUnion.mpr ⟨m, m.property, hu⟩)⟩, fun v => z v⟩

private theorem eq_timingTermTuple_iff {Alphabet : Type} {w d : ℕ}
    {U : Finset (Finset (Fin w))} (H : MLPoly (Fin w)) (hU : H.querySets ⊆ U)
    (hne : ∀ m ∈ H.terms, m.2.Nonempty) (z : Fin w → Alphabet) (m : H.terms)
    (g : Fin d → TableCoordinate Alphabet U) :
    (∀ p : Fin d, (g p).1.val = timingRepeatedSet m.val.2 p.val ∧
      (g p).2 = (fun u : (g p).1.val => z u)) ↔
      g = timingTermTuple H hU hne z m := by
  constructor
  · intro hg
    funext p
    obtain ⟨hset, hword⟩ := hg p
    let c := timingTermTuple (d := d) H hU hne z m p
    have he : (g p).1 = c.1 := Subtype.ext hset
    have hc : (g p) = ⟨(g p).1, fun u => z u⟩ :=
      Sigma.ext rfl (heq_of_eq hword)
    exact hc.trans (congrArg (fun u : U => (⟨u, fun v => z v⟩ : TableCoordinate Alphabet U)) he)
  · rintro rfl p
    exact ⟨rfl, rfl⟩

private theorem sum_timingTermTuple {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {w d : ℕ} {U : Finset (Finset (Fin w))} (H : MLPoly (Fin w)) (hU : H.querySets ⊆ U)
    (hne : ∀ m ∈ H.terms, m.2.Nonempty) (hdeg : H.HasTableDegree d)
    (z : Fin w → Alphabet) (a : Finset (Fin w)) (y : TableCoordinate Alphabet U → F2) :
    (∑ g : Fin d → TableCoordinate Alphabet U,
      (∑ m ∈ H.terms.filter (fun m => m.1 = a),
        (if ∀ p : Fin d, (g p).1.val = timingRepeatedSet m.2 p.val ∧
          (g p).2 = (fun u : (g p).1.val => z u) then 1 else 0) : F2) * ∏ p, y (g p)) =
      H.answerCoefficient a (tableRead y z) := by
  classical
  rw [answerCoefficient_eq_sum]
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter, ← Finset.sum_attach, Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.val.1 = a
  · rw [ite_eq_left hm, ite_eq_left hm.symm]
    simp_rw [eq_timingTermTuple_iff H hU hne z m, Fintype.sum_ite_eq']
    rw [← prod_timingRepeatedSet (hne m m.property) (hdeg m m.property) (tableRead y z)]
    apply Finset.prod_congr rfl
    intro p _
    have hu := timingRepeatedSet_mem (hne m m.property) p.val
    have huU := hU (Finset.mem_biUnion.mpr ⟨m, m.property, hu⟩)
    simp only [tableRead, huU, dite_true, timingTermTuple]
  · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm)]

open Classical in
/-- The timed child array, in size-then-colex order, evaluates to the parent's
answer with one copy of the received query table as the selector at every position. -/
theorem timingChildArray_answer {DB Alphabet X I : Type} [Fintype Alphabet]
    {D w d : ℕ} {U A : Finset (Finset (Fin w))}
    (task : TimingDesignTask DB Alphabet X I D) (H : MLPoly (Fin w))
    (hD : D ≤ w) (hU : H.querySets ⊆ U) (hne : ∀ m ∈ H.terms, m.2.Nonempty)
    (hdeg : H.HasTableDegree d) (db : DB) (κ : I) (a : TableCoordinate Alphabet A)
    (y : TableCoordinate Alphabet U → F2) :
    (∑ g : Fin d → TableCoordinate Alphabet U, task.childArray H hD db κ a g *
      ∏ p, y (g p)) =
    designAnswer H (padArray hD task.diamond (task.arrays db κ)) y a := by
  classical
  simp only [TimingDesignTask.childArray, designAnswer, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_timingTermTuple H hU hne hdeg z a.1.val y]

end DesignPIR.Lib.RTimingFacts
