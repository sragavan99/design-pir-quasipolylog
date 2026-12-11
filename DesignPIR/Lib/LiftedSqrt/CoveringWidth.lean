import DesignPIR.Lib.LiftedSqrt.Normalise

/-! Width of a design in terms of its caps and table degree. -/

namespace DesignPIR.Lib.LiftedSqrt

open Finset

/-- A covering term supplies a cover by its answer set and at most `d` query sets. -/
theorem width_le_of_caps {w k T d : ℕ} (F : MLPoly (Fin w)) (hF : IsDesign F)
    (hq : F.HasQueryCap k) (ha : F.HasAnswerCap T) (hd : F.HasTableDegree d) :
    w ≤ d * k + T := by
  classical
  let C := F.terms.filter (fun m => IsCovering m.1 m.2 ∧ m.2.Nonempty)
  have hN := isDesign_sum_covering_terms F hF
  have hC : C.Nonempty := by
    by_contra hne
    have hz : F.sumTerms (fun m => IsCovering m.1 m.2 ∧ m.2.Nonempty) = 0 := by
      funext l y
      simp only [MLPoly.sumTerms, Pi.zero_apply]
      rw [filter_congr_decidable]
      change (∑ m ∈ C, monomial m.1 m.2 l y) = 0
      rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    have hzero : IsDesign (0 : MLPoly (Fin w)) := hz ▸ hN
    have hval := congrFun (congrFun hzero (fun _ => 1)) (fun _ => 0)
    simp [diff] at hval
  obtain ⟨m, hm⟩ := hC
  obtain ⟨hterm, hcover, _⟩ := mem_filter.mp hm
  have hsmall (u : Finset (Fin w)) (hu : u ∈ m.2) : u.card ≤ k :=
    hq u (mem_biUnion.mpr ⟨m, hterm, hu⟩)
  calc
    w = (m.1 ∪ m.2.biUnion id).card := by rw [hcover, card_univ, Fintype.card_fin]
    _ ≤ m.1.card + (m.2.biUnion id).card := card_union_le _ _
    _ ≤ T + ∑ u ∈ m.2, u.card :=
      Nat.add_le_add (ha _ (mem_image_of_mem Prod.fst hterm)) card_biUnion_le
    _ ≤ T + ∑ _u ∈ m.2, k := Nat.add_le_add_left (sum_le_sum hsmall) _
    _ = T + m.2.card * k := by simp
    _ ≤ T + d * k := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hd m hterm)) _
    _ = _ := Nat.add_comm _ _

end DesignPIR.Lib.LiftedSqrt
