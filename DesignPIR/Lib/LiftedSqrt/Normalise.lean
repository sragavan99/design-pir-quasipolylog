import DesignPIR.Defs.DesignsMore
import DesignPIR.Lib.BooleanCube.Designs
import DesignPIR.Lib.DiffBasic.Monomials

/-! The covering projection and the inclusion–exclusion sieve of the section “Designs”. -/

namespace DesignPIR.Lib.LiftedSqrt

open Finset
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

private noncomputable def coverProjection (F : MLPoly X) : MLPoly X :=
  fun l y => ∑ m ∈ univ.filter (fun m : Finset X × Finset (Finset X) => IsCovering m.1 m.2),
    F.coeff m.1 m.2 * monomial m.1 m.2 l y

private theorem coverProjection_sum {ι : Type} (s : Finset ι) (f : ι → MLPoly X) :
    coverProjection (fun l y => ∑ i ∈ s, f i l y) =
      fun l y => ∑ i ∈ s, coverProjection (f i) l y := by
  funext l y
  unfold coverProjection MLPoly.coeff
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [sum_comm (t := s)]

private theorem coverProjection_monomial (a : Finset X) (S : Finset (Finset X)) :
    coverProjection (monomial a S) = fun l y => if IsCovering a S then monomial a S l y else 0 := by
  classical
  funext l y
  unfold coverProjection
  simp only [BooleanCube.coeff_monomial (a, S), ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_filter, mem_univ, true_and]

omit [Fintype X] [DecidableEq X] in
private theorem diff_sum {ι : Type} (s : Finset ι) (f : ι → MLPoly X) :
    diff (fun l y => ∑ i ∈ s, f i l y) = fun l y => ∑ i ∈ s, diff (f i) l y := by
  funext l y
  simp only [diff, sum_add_distrib]

private theorem coverProjection_diff_monomial (a : Finset X) (S : Finset (Finset X)) :
    coverProjection (diff (monomial a S)) =
      fun l y => if IsCovering a S ∧ S.Nonempty then diff (monomial a S) l y else 0 := by
  classical
  simp only [DiffBasic.diff_monomial, coverProjection_sum]
  funext l y
  by_cases hS : S.Nonempty
  · simp only [hS, and_true, coverProjection_monomial]
    have hcover (S' : Finset (Finset X)) (hS' : S' ∈ S.powerset.filter (· ≠ ∅)) :
        IsCovering (a ∪ S'.biUnion id) (S \ S') ↔ IsCovering a S := by
      have hsub := mem_powerset.mp (mem_filter.mp hS').1
      unfold IsCovering
      rw [union_assoc, ← union_biUnion, union_sdiff_of_subset hsub]
    split_ifs with hc
    · exact sum_congr rfl fun S' hS' => ite_eq_left ((hcover S' hS').2 hc)
    · exact sum_eq_zero fun S' hS' => ite_eq_right (fun h => hc ((hcover S' hS').1 h))
  · have h := not_nonempty_iff_eq_empty.mp hS
    simp [h, filter_singleton]

/-- The difference of the covering terms with entries is the covering projection of
the difference of the original polynomial. -/
theorem isDesign_sum_covering_terms (F : MLPoly X) (hF : IsDesign F) :
    IsDesign (F.sumTerms fun m => IsCovering m.1 m.2 ∧ m.2.Nonempty) := by
  classical
  have hproj :
      coverProjection (diff F) = diff (F.sumTerms fun m => IsCovering m.1 m.2 ∧ m.2.Nonempty) := by
    conv_lhs => rw [BooleanCube.eq_sum_terms F]
    unfold MLPoly.sumTerms
    simp only [diff_sum, coverProjection_sum, coverProjection_diff_monomial]
    funext l y
    rw [sum_filter]
    exact sum_congr rfl fun m _ => by split_ifs <;> rfl
  rw [IsDesign, ← hproj, hF]
  have hmono : (fun (l : X → F2) (_ : Finset X → F2) => ∏ p, l p) = monomial univ ∅ := by
    funext l y
    simp [monomial]
  rw [hmono, coverProjection_monomial]
  simp [IsCovering]

private theorem sum_sieved_monomial (a s : Finset X) (S : Finset (Finset X))
    (hS : univ \ s ⊆ a ∪ S.biUnion id) (y : Finset X → F2) :
    (∑ v ∈ (s \ a).powerset, cubeMono S (fun u => if Disjoint u v then y u else 0)) =
      if IsCovering a S then cubeMono S y else 0 := by
  classical
  let W := a ∪ S.biUnion id
  have hv (v : Finset X) (hv : v ∈ (s \ a).powerset) :
      cubeMono S (fun u => if Disjoint u v then y u else 0) =
        if v ∈ (s \ W).powerset then cubeMono S y else 0 := by
    have hd : v ∈ (s \ W).powerset ↔ ∀ u ∈ S, Disjoint u v := by
      have hvs := subset_sdiff.mp (mem_powerset.mp hv)
      rw [mem_powerset, subset_sdiff, disjoint_union_right, disjoint_biUnion_right]
      simpa only [hvs.1, hvs.2, true_and, id_eq] using
        (show (∀ u ∈ S, Disjoint v u) ↔ (∀ u ∈ S, Disjoint u v) from by
          simp only [disjoint_comm])
    split_ifs with hvW
    · exact prod_congr rfl fun u hu => ite_eq_left (hd.mp hvW u hu)
    ·
      obtain ⟨u, hu⟩ := not_forall.mp (fun h => hvW (hd.mpr h))
      obtain ⟨hu, hdisj⟩ := not_imp.mp hu
      exact prod_eq_zero hu (ite_eq_right hdisj)
  rw [sum_congr rfl hv, ← sum_filter]
  have hfilter : (s \ a).powerset.filter (· ∈ (s \ W).powerset) = (s \ W).powerset := by
    have hsub : (s \ W).powerset ⊆ (s \ a).powerset :=
      powerset_mono.mpr (sdiff_subset_sdiff_right s subset_union_left)
    ext v
    exact mem_filter.trans ⟨And.right, fun hv => ⟨hsub hv, hv⟩⟩
  rw [hfilter, sum_const, card_powerset, ← Nat.cast_smul_eq_nsmul F2]
  have hcover : IsCovering a S ↔ s \ W = ∅ := by
    change W = univ ↔ s \ W = ∅
    rw [sdiff_eq_empty_iff_subset]
    refine ⟨fun h => h.symm ▸ subset_univ s, fun hs => eq_univ_of_forall fun x => ?_⟩
    by_cases hx : x ∈ s
    · exact hs hx
    · exact hS (mem_sdiff.mpr ⟨mem_univ _, hx⟩)
  by_cases hc : IsCovering a S
  · simp [hc, hcover.mp hc]
  · have hcard : (s \ W).card ≠ 0 := fun h => hc (hcover.mpr (card_eq_zero.mp h))
    rw [ite_eq_right hc, Nat.cast_pow, show ((2 : ℕ) : F2) = 0 by decide, zero_pow hcard, zero_smul]

/-- Zeroing entries incident to a chosen subset and summing over the subsets retains
exactly the covering terms. -/
theorem sum_sieved_terms (a s : Finset X) (M : Finset (Finset (Finset X)))
    (hM : ∀ S ∈ M, univ \ s ⊆ a ∪ S.biUnion id) (y : Finset X → F2) :
    (∑ v ∈ (s \ a).powerset, ∑ S ∈ M, cubeMono S (fun u => if Disjoint u v then y u else 0)) =
      ∑ S ∈ M.filter (IsCovering a), cubeMono S y := by
  classical
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun S hS => sum_sieved_monomial a s S (hM S hS) y

end DesignPIR.Lib.LiftedSqrt
