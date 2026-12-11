import DesignPIR.Lib.LoglogServers.CentreShift

/-! The parity cancellation over nested centre sets in the one-sided step. -/

namespace DesignPIR.Lib.LoglogServers

open Finset

variable {α : Type} [DecidableEq α]

private theorem mem_shortSubsets_iff {E r : Finset α} {h : ℕ} :
    r ∈ shortSubsets E h ↔ r ⊆ E ∧ r.card < h := by
  simp only [shortSubsets, mem_filter, mem_powerset]

private theorem sum_shortSubsets_sdiff (E t : Finset α) (h : ℕ) (g : Finset α → F2) :
    ∑ r ∈ shortSubsets (E \ t) h, g r =
      ∑ r ∈ shortSubsets E h, if Disjoint r t then g r else 0 := by
  rw [← sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_shortSubsets_iff, subset_sdiff]
  tauto

private theorem sum_powerset_const (s : Finset α) (a : F2) :
    ∑ _t ∈ s.powerset, a = if s = ∅ then a else 0 := by
  by_cases hs : s = ∅
  · simp [hs]
  · obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hs
    rw [← insert_erase hp, sum_powerset_insert (notMem_erase p s)]
    simp only [insert_erase hp, ite_eq_right hs, ZModModule.add_self]

private theorem sum_powerset_disjoint (r s : Finset α) (a : F2) :
    ∑ t ∈ s.powerset, (if Disjoint r t then a else 0) = if s ⊆ r then a else 0 := by
  rw [← sum_filter]
  have hs : s.powerset.filter (Disjoint r) = (s \ r).powerset := by
    ext t
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm]
  rw [hs, sum_powerset_const]
  simp only [sdiff_eq_empty_iff_subset]

private theorem sum_shortSubsets_subset (E r : Finset α) (h : ℕ) (hr : r ∈ shortSubsets E h)
    (a : F2) :
    ∑ s ∈ shortSubsets E h, (if s ⊆ r then a else 0) = if r = ∅ then a else 0 := by
  rw [← sum_filter]
  have hsets : (shortSubsets E h).filter (· ⊆ r) = r.powerset := by
    ext s
    simp only [mem_filter, mem_powerset, mem_shortSubsets_iff]
    refine ⟨And.right, fun hs => ⟨⟨hs.trans (mem_shortSubsets_iff.mp hr).1, ?_⟩, hs⟩⟩
    exact (card_le_card hs).trans_lt (mem_shortSubsets_iff.mp hr).2
  rw [hsets, sum_powerset_const]

/-- Summing over the nested centres leaves just the empty omitted set. -/
theorem sum_nested_centres (E : Finset α) (h : ℕ) (hh : 0 < h) (g : Finset α → F2) :
    ∑ s ∈ shortSubsets E h, ∑ t ∈ s.powerset, ∑ r ∈ shortSubsets (E \ t) h, g r =
      g ∅ := by
  calc
    _ = ∑ s ∈ shortSubsets E h, ∑ r ∈ shortSubsets E h,
        ∑ t ∈ s.powerset, if Disjoint r t then g r else 0 := by
      refine sum_congr rfl fun s _ => ?_
      simp only [sum_shortSubsets_sdiff]
      rw [sum_comm]
    _ = ∑ r ∈ shortSubsets E h, ∑ s ∈ shortSubsets E h,
        ∑ t ∈ s.powerset, if Disjoint r t then g r else 0 := sum_comm
    _ = ∑ r ∈ shortSubsets E h, if r = ∅ then g r else 0 := by
      refine sum_congr rfl fun r hr => ?_
      simp only [sum_powerset_disjoint, sum_shortSubsets_subset E r h hr]
    _ = g ∅ := by
      rw [sum_ite_eq']
      simp only [mem_shortSubsets_iff, empty_subset, card_empty, hh, and_self, ite_true]

/-- Given the centre-shift expansion for each small centre, the nested sum is a
one-sided step by parity cancellation. -/
private theorem onesided_of_centre_shift_family {w h : ℕ} (hw : 1 ≤ w) (hh : 0 < h) (p : Fin w)
    {F : Finset (Fin w) → QuadraticTable w → F2}
    (hdeg : ∀ t ∈ shortSubsets (univ.erase p) h, ∀ y : QuadraticTable w,
      cubeDeg (fun x : Bits w =>
        F t (y + fun u => shift x u.val) +
          ∑ r ∈ shortSubsets (univ.erase p \ t) h, centreTerm p y x r) ≤
        (w - h : ℕ))
    (hentries : ∀ t ∈ shortSubsets (univ.erase p) h, ∀ y y' : QuadraticTable w,
      (∀ u, u.val.card = 2 → y u = y' u) → F t y = F t y') :
    ∃ f : QuadraticTable w → F2, IsOneSidedStep f (w - h) ∧
      ∀ y y' : QuadraticTable w, (∀ u, u.val.card = 2 → y u = y' u) → f y = f y' := by
  let E : Finset (Fin w) := univ.erase p
  let f : QuadraticTable w → F2 :=
    fun y => ∑ s ∈ shortSubsets E h, ∑ t ∈ s.powerset, F t y
  have hmem {s t : Finset (Fin w)} (hs : s ∈ shortSubsets E h) (ht : t ∈ s.powerset) :
      t ∈ shortSubsets E h := by
    have hts := mem_powerset.mp ht
    obtain ⟨hsE, hsh⟩ := mem_shortSubsets_iff.mp hs
    exact mem_shortSubsets_iff.mpr ⟨hts.trans hsE, (card_le_card hts).trans_lt hsh⟩
  refine ⟨f, ⟨hw, fun y => ?_⟩, ?_⟩
  · let R : Finset (Fin w) → Bits w → F2 := fun t x =>
      F t (y + fun u => shift x u.val) +
        ∑ r ∈ shortSubsets (E \ t) h, centreTerm p y x r
    have heq : (fun x : Bits w => f (y + fun u => shift x u.val) + shift x univ) =
        fun x => ∑ s ∈ shortSubsets E h, ∑ t ∈ s.powerset, R t x := by
      funext x
      simp only [R, sum_add_distrib, sum_nested_centres E h hh, centreTerm,
        sdiff_empty, prod_empty, one_mul, shift, cubeMono, f]
    rw [heq]
    have hs {s : Finset (Fin w)} (hs : s ∈ shortSubsets E h) :
        cubeDeg (fun x => ∑ t ∈ s.powerset, R t x) ≤
          ((w - h : ℕ) : WithBot ℕ) := by
      simpa only [one_mul] using
        (cubeDeg_sum_mul_le (s := s.powerset) (fun _ => 1)
          (g := R) (fun t ht => hdeg t (hmem hs ht) y))
    simpa only [one_mul] using
      (cubeDeg_sum_mul_le (s := shortSubsets E h) (fun _ => 1)
        (g := fun s x => ∑ t ∈ s.powerset, R t x) (fun _ hs' => hs hs'))
  · intro y y' hy
    exact sum_congr rfl fun _ hs => sum_congr rfl fun t ht => hentries t (hmem hs ht) y y' hy

/-- A centre-shift step for each centre containing the pivot yields the one-sided step
supported on two-position entries. -/
theorem onesided_of_centre_shift {w h : ℕ} (hw : 1 ≤ w) (hh : 0 < h) (pivot : Fin w)
    (hcentre : ∀ c : Finset (Fin w), pivot ∈ c → c.card ≤ h →
      ∃ f : QuadraticTable w → F2,
        (∀ y y' : QuadraticTable w, (∀ u, u.val.card = 2 → y u = y' u) → f y = f y') ∧
        ∀ y : QuadraticTable w,
          cubeDeg (fun x : Bits w => f (y + fun u => shift x u.val) +
            ∑ r ∈ shortSubsets (univ \ c) h, centreTerm pivot y x r) ≤ (w - h : ℕ)) :
    ∃ f : QuadraticTable w → F2, IsOneSidedStep f (w - h) ∧
      ∀ y y' : QuadraticTable w, (∀ u, u.val.card = 2 → y u = y' u) → f y = f y' := by
  let E : Finset (Fin w) := univ.erase pivot
  have hfamily (t : Finset (Fin w)) :
      ∃ f : QuadraticTable w → F2, t ∈ shortSubsets E h →
        (∀ y y' : QuadraticTable w, (∀ u, u.val.card = 2 → y u = y' u) → f y = f y') ∧
        ∀ y : QuadraticTable w,
          cubeDeg (fun x : Bits w => f (y + fun u => shift x u.val) +
            ∑ r ∈ shortSubsets (E \ t) h, centreTerm pivot y x r) ≤ (w - h : ℕ) := by
    by_cases ht : t ∈ shortSubsets E h
    · obtain ⟨htE, hth⟩ := mem_shortSubsets_iff.mp ht
      have hp : pivot ∉ t := fun hmem => notMem_erase pivot univ (htE hmem)
      have hcard : (insert pivot t).card ≤ h := by
        rw [card_insert_of_notMem hp]
        exact Nat.succ_le_of_lt hth
      have heq : univ \ insert pivot t = E \ t := by
        ext q
        simp only [E, mem_sdiff, mem_univ, true_and, mem_insert, not_or, mem_erase, and_true]
      obtain ⟨f, hentries, hdeg⟩ := hcentre (insert pivot t) (mem_insert_self _ _) hcard
      exact ⟨f, fun _ => ⟨hentries, fun y => by simpa only [heq] using hdeg y⟩⟩
    · exact ⟨0, fun hmem => (ht hmem).elim⟩
  choose F hF using hfamily
  exact onesided_of_centre_shift_family hw hh pivot (F := F)
    (fun t ht => (hF t ht).2) (fun t ht => (hF t ht).1)

end DesignPIR.Lib.LoglogServers
