import DesignPIR.Defs.DesignsMore
import DesignPIR.Lib.BooleanCube.Coefficients
import DesignPIR.Lib.DiffBasic.Monomials
import DesignPIR.Lib.Pass.FiniteSum

/-! Isolating the terms of an invariant polynomial that meet every row. -/

namespace DesignPIR.Lib.Barrier

open Finset Lib.BooleanCube Lib.DiffBasic Lib.Pass

variable {X : Type} [DecidableEq X]

/-- With at most one entry in a row, a known entry is its entire intersection. -/
theorem filter_row_eq_singleton {S R : Finset (Finset X)} {v : Finset X}
    (hone : (S.filter (· ∈ R)).card ≤ 1) (hv : v ∈ S) (hvR : v ∈ R) :
    S.filter (· ∈ R) = {v} := by
  have hv' := mem_filter.mpr ⟨hv, hvR⟩
  apply eq_singleton_iff_unique_mem.mpr
  exact ⟨hv', fun _ hw => card_le_one_iff.mp hone hw hv'⟩

private theorem shift_mul_shift (l : X → F2) (a b : Finset X) :
    shift l a * shift l b = shift l (a ∪ b) := by
  unfold shift
  rw [← prod_union_inter]
  let x := ∏ p ∈ a ∪ b, l p
  change x * (∏ p ∈ a ∩ b, l p) = x
  rcases bit_eq_zero_or_one x with hx | hx
  · simp [hx]
  · have h (p) (hp : p ∈ a ∩ b) : l p = 1 := by
      rcases bit_eq_zero_or_one (l p) with h0 | h1
      · have := prod_eq_zero (mem_union_left b (mem_inter.mp hp).1) h0
        exact (one_ne_zero (hx.symm.trans this)).elim
      · exact h1
    rw [prod_eq_one h, mul_one]

/-- Replacing the unique entry in a row adjoins its query set to the answer set. -/
theorem substitute_row_in_monomial {S R : Finset (Finset X)} {v : Finset X}
    (hfilter : S.filter (· ∈ R) = {v}) (a : Finset X)
    (l : X → F2) (y : Finset X → F2) :
    monomial a S l (fun w => if w ∈ R then shift l w else y w) =
      monomial (a ∪ v) (S \ {v}) l y := by
  have hother : S.filter (· ∉ R) = S \ {v} := by
    ext w
    simp only [mem_filter, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨hw, hwR⟩
      refine ⟨hw, ?_⟩
      intro h
      subst v
      have : w ∈ S.filter (· ∈ R) := hfilter.symm ▸ mem_singleton_self w
      exact hwR (mem_filter.mp this).2
    · rintro ⟨hw, hne⟩
      refine ⟨hw, fun hwR => hne (mem_singleton.mp ?_)⟩
      rw [← hfilter]
      exact mem_filter.mpr ⟨hw, hwR⟩
  change shift l a * (∏ w ∈ S, if w ∈ R then shift l w else y w) =
    shift l (a ∪ v) * ∏ w ∈ S \ {v}, y w
  rw [prod_ite, hfilter, hother, prod_singleton, ← mul_assoc, shift_mul_shift]

variable [Fintype X]

private noncomputable def projectEntries (keep : Finset (Finset X) → Prop)
    (f : (Finset X → F2) → F2) (y : Finset X → F2) : F2 := by
  classical
  exact ∑ T ∈ univ.filter keep, cubeCoeff f T * cubeMono T y

private theorem projectEntries_sum {I : Type} (s : Finset I)
    (f : I → (Finset X → F2) → F2) (keep : Finset (Finset X) → Prop) (y : Finset X → F2) :
    projectEntries keep (fun z => ∑ i ∈ s, f i z) y = ∑ i ∈ s, projectEntries keep (f i) y := by
  classical
  have hc (T : Finset (Finset X)) :
      cubeCoeff (fun z => ∑ i ∈ s, f i z) T = ∑ i ∈ s, cubeCoeff (f i) T := by
    unfold cubeCoeff
    exact sum_comm
  simp_rw [projectEntries, hc, sum_mul]
  exact sum_comm

open Classical in
private theorem projectEntries_monomial (keep : Finset (Finset X) → Prop)
    (a : Finset X) (S : Finset (Finset X)) (l : X → F2) (y : Finset X → F2) :
    projectEntries keep (monomial a S l) y = if keep S then monomial a S l y else 0 := by
  classical
  have hc (T : Finset (Finset X)) : cubeCoeff (monomial a S l) T =
      shift l a * (if T = S then 1 else 0) := by
    have hmul : cubeCoeff (monomial a S l) T = shift l a * cubeCoeff (cubeMono S) T := by
      simp only [cubeCoeff, monomial, shift, cubeMono, mul_sum]
    rw [hmul, cubeCoeff_cubeMono]
  unfold projectEntries
  simp_rw [hc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and, monomial, shift, cubeMono]

private def survives {D : ℕ} (R : Fin D → Finset (Finset X)) (i₀ : Fin D)
    (S : Finset (Finset X)) : Prop :=
  (∀ v ∈ S, v ∉ R i₀) ∧ (∀ i, i ≠ i₀ → ∃ v ∈ S, v ∈ R i)

omit [Fintype X] in
private theorem survives_sdiff_iff {D : ℕ} (R : Fin D → Finset (Finset X)) (i₀ : Fin D)
    (hR : Pairwise (fun i j => Disjoint (R i) (R j)))
    {S W : Finset (Finset X)} (hW : W ⊆ S) (hWne : W.Nonempty)
    (hrows : ∀ v ∈ S, ∃ i, v ∈ R i)
    (hone : ∀ i, (S.filter (· ∈ R i)).card ≤ 1) :
    survives R i₀ (S \ W) ↔ (∀ i, ∃ v ∈ S, v ∈ R i) ∧ W = S.filter (· ∈ R i₀) := by
  constructor
  · intro hs
    have hfilter : W = S.filter (· ∈ R i₀) := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hvi⟩ := hrows v (hW hv)
        have hi : i = i₀ := by
          by_contra hne
          obtain ⟨w, hw, hwi⟩ := hs.2 i hne
          obtain ⟨hwS, hwW⟩ := mem_sdiff.mp hw
          have hvw := card_le_one_iff.mp (hone i) (mem_filter.mpr ⟨hW hv, hvi⟩)
            (mem_filter.mpr ⟨hwS, hwi⟩)
          exact hwW (hvw ▸ hv)
        exact mem_filter.mpr ⟨hW hv, hi ▸ hvi⟩
      · intro hv
        obtain ⟨hvS, hvR⟩ := mem_filter.mp hv
        by_contra hvW
        exact (hs.1 v (mem_sdiff.mpr ⟨hvS, hvW⟩)) hvR
    refine ⟨?_, hfilter⟩
    intro i
    by_cases hi : i = i₀
    · subst i
      obtain ⟨v, hv⟩ := hWne
      exact ⟨v, mem_filter.mp (hfilter ▸ hv)⟩
    · obtain ⟨v, hv, hvi⟩ := hs.2 i hi
      exact ⟨v, (mem_sdiff.mp hv).1, hvi⟩
  · rintro ⟨hfull, rfl⟩
    constructor
    · intro v hv hvR
      obtain ⟨hvS, hvW⟩ := mem_sdiff.mp hv
      exact hvW (mem_filter.mpr ⟨hvS, hvR⟩)
    · intro i hi
      obtain ⟨v, hv, hvi⟩ := hfull i
      refine ⟨v, mem_sdiff.mpr ⟨hv, ?_⟩, hvi⟩
      exact fun hvW => (disjoint_left.mp (hR hi)) hvi (mem_filter.mp hvW).2

private theorem projectEntries_diff_monomial {D : ℕ} (R : Fin D → Finset (Finset X)) (i₀ : Fin D)
    (hR : Pairwise (fun i j => Disjoint (R i) (R j)))
    (a : Finset X) (S : Finset (Finset X))
    (hrows : ∀ v ∈ S, ∃ i, v ∈ R i)
    (hone : ∀ i, (S.filter (· ∈ R i)).card ≤ 1) (l : X → F2) (y : Finset X → F2) :
    projectEntries (survives R i₀) (diff (monomial a S) l) y =
      if (∀ i, ∃ v ∈ S, v ∈ R i) then
        monomial a S l (fun v => if v ∈ R i₀ then shift l v else y v)
      else 0 := by
  classical
  rw [diff_monomial, projectEntries_sum]
  simp_rw [projectEntries_monomial]
  have hsurv (W) (hW : W ∈ S.powerset.filter (· ≠ ∅)) :=
    survives_sdiff_iff R i₀ hR (mem_powerset.mp (mem_filter.mp hW).1)
      (nonempty_iff_ne_empty.mpr (mem_filter.mp hW).2) hrows hone
  by_cases hfull : ∀ i, ∃ v ∈ S, v ∈ R i
  · rw [ite_eq_left hfull]
    obtain ⟨v, hv, hvi⟩ := hfull i₀
    have hf := filter_row_eq_singleton (hone i₀) hv hvi
    have hmem : {v} ∈ S.powerset.filter (· ≠ ∅) :=
      mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv), singleton_ne_empty v⟩
    rw [sum_eq_single_of_mem {v} hmem]
    · rw [ite_eq_left ((hsurv {v} hmem).mpr ⟨hfull, hf.symm⟩), singleton_biUnion, id_eq,
        substitute_row_in_monomial hf]
    · intro W hW hne
      exact ite_eq_right (fun hs => hne (((hsurv W hW).mp hs).2.trans hf))
  · rw [ite_eq_right hfull]
    exact sum_eq_zero fun W hW => ite_eq_right (fun hs => hfull ((hsurv W hW).mp hs).1)

/-- Projection onto monomials that meet all rows except the substituted row
isolates the full-row terms of the difference. -/
theorem one_per_row_of_expansion {D : ℕ} (R : Fin D → Finset (Finset X))
    (hR : Pairwise (fun i j => Disjoint (R i) (R j))) (H : MLPoly X)
    (hH : diff H = 0)
    (hrows : ∀ m ∈ H.terms, ∀ v ∈ m.2, ∃ i, v ∈ R i)
    (hone : ∀ m ∈ H.terms, ∀ i, (m.2.filter (· ∈ R i)).card ≤ 1)
    (i₀ : Fin D)
    (hexp : H = fun l y => ∑ m ∈ H.terms, monomial m.1 m.2 l y) :
    (fun l y => H.sumTerms (fun m => ∀ i, ∃ v ∈ m.2, v ∈ R i) l
      (fun v => if v ∈ R i₀ then shift l v else y v)) = (0 : MLPoly X) := by
  classical
  have hd : diff H = fun l y => ∑ m ∈ H.terms, diff (monomial m.1 m.2) l y :=
    (congrArg diff hexp).trans (diff_sum H.terms _)
  funext l y
  simp only [MLPoly.sumTerms, Pi.zero_apply, sum_filter]
  have hp : projectEntries (survives R i₀) (diff H l) y = 0 := by
    rw [hH]
    simp [projectEntries, cubeCoeff]
  rw [hd, projectEntries_sum] at hp
  refine Eq.trans (sum_congr rfl ?_) hp
  intro m hm
  have h := (projectEntries_diff_monomial R i₀ hR m.1 m.2 (hrows m hm) (hone m hm) l y).symm
  by_cases hfull : ∀ i, ∃ v ∈ m.2, v ∈ R i
  · simpa only [ite_eq_left hfull] using h
  · simpa only [ite_eq_right hfull] using h

end DesignPIR.Lib.Barrier
