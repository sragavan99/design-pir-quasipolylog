import DesignPIR.Lib.Pass.DegreeBound
import DesignPIR.Lib.Pass.FiniteSum
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Proofs.lem_diff_basic
import DesignPIR.Proofs.prop_lowering

/-! Proof of a single design pass (paper, “Stage designs”). -/

namespace DesignPIR

open Finset Lib.Pass

theorem lem_pass : Statements.lem_pass := by
  classical
  intro A c₀ hA _ hslope X _ _ F b d b' hF hanswer htable _ _ hpass
  have hreplace (m : Finset X × Finset (Finset X)) (hm : m ∈ F.terms) :
      ∃ G : MLPoly X, diff G = diff (monomial m.1 m.2) ∧
        ∀ n ∈ G.terms, n.1.card ≤ b' ∧ n.2.card ≤ d + 8 * (b - b') ∧
          ∀ v ∈ n.2, ∃ u ∈ m.2, v = u ∨ ∃ p, v = insert p u := by
    -- Entry-free terms have zero difference and can be dropped.
    by_cases hS : m.2 = ∅
    · refine ⟨fun _ _ => 0, ?_, ?_⟩
      · rw [hS, lem_diff_basic.1 X m.1 ∅]
        funext l y
        simp only [diff, add_zero, powerset_empty, filter_singleton, ne_eq,
          not_true_eq_false, ite_false, sum_empty]
      · intro n hn
        have hne := (mem_filter.mp hn).2
        exact (hne (by simp only [MLPoly.coeff, sum_const_zero])).elim
    -- Terms already within the new cap can be retained.
    by_cases hr : m.1.card ≤ b'
    · refine ⟨monomial m.1 m.2, rfl, ?_⟩
      have ht : (monomial m.1 m.2).terms = {m} := by
        apply (lem_boolean_cube.2.2 X _).2
        funext l y
        simp only [sum_singleton]
      intro n hn
      rw [ht, mem_singleton] at hn
      subst n
      exact ⟨hr, (htable m hm).trans (Nat.le_add_right _ _),
        fun v hv => ⟨v, hv, Or.inl rfl⟩⟩
    let r := m.1.card
    let h := r - b'
    let D := m.2.card
    have hD : 1 ≤ D := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
    have hb'r : b' < r := Nat.lt_of_not_ge hr
    have hh : 1 ≤ h := Nat.sub_pos_of_lt hb'r
    have hrpos : 1 ≤ r := Nat.zero_lt_of_lt hb'r
    have hrb : r ≤ b := hanswer m.1 (mem_image_of_mem Prod.fst hm)
    have hDd : D ≤ d := htable m hm
    let e : Fin D ≃ m.2 := m.2.equivFin.symm
    let u : Fin D → Finset X := fun i => (e i).val
    have hu : Function.Injective u := Subtype.val_injective.comp e.injective
    have hu_mem (i : Fin D) : u i ∈ m.2 := (e i).property
    have hu_image : univ.image u = m.2 := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        exact hu_mem i
      · intro hv
        obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
        exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
    obtain ⟨P, hP, hdeg, hentry⟩ := hslope h D hh hD
    have hdeg' : P.totalDegree ≤ 2 ^ r - 1 :=
      degree_le_of_pass hA hb'r.le hrb hD hDd hpass hdeg
    obtain ⟨G, hdiff, hG⟩ := prop_lowering X D m.1 u h P hD hu hrpos hh
      (Nat.sub_le r b') hP hdeg'
    refine ⟨G, by simpa only [hu_image] using hdiff, ?_⟩
    intro n hn
    obtain ⟨⟨_, hanswer'⟩, hquery', htable'⟩ := hG n hn
    have hsize : r - h = b' := Nat.sub_sub_self hb'r.le
    have hh_le : h ≤ b - b' := Nat.sub_le_sub_right hrb b'
    refine ⟨hanswer'.trans_eq hsize, htable'.trans (max_le ?_ ?_), ?_⟩
    · exact hDd.trans (Nat.le_add_right _ _)
    · exact hentry.trans (Nat.add_le_add hDd (Nat.mul_le_mul_left 8 hh_le))
    · intro v hv
      obtain ⟨i, hi | ⟨p, _, hp⟩⟩ := hquery' v hv
      · exact ⟨u i, hu_mem i, Or.inl hi⟩
      · exact ⟨u i, hu_mem i, Or.inr ⟨p, hp⟩⟩
  choose! G hG using hreplace
  -- Sum the replacements and use coefficient linearity to bound their terms.
  let F' : MLPoly X := fun l y => ∑ m ∈ F.terms, G m l y
  have hdiff : diff F' = diff F := calc
    diff F' = (fun l y => ∑ m ∈ F.terms, diff (G m) l y) := diff_sum F.terms G
    _ = (fun l y => ∑ m ∈ F.terms, diff (monomial m.1 m.2) l y) := by
      funext l y
      exact sum_congr rfl fun m hm => congrFun (congrFun (hG m hm).1 l) y
    _ = diff (fun l y => ∑ m ∈ F.terms, monomial m.1 m.2 l y) :=
      (diff_sum F.terms (fun m => monomial m.1 m.2)).symm
    _ = diff F := congrArg diff (lem_boolean_cube.2.2 X F).1.symm
  have hterms {n : Finset X × Finset (Finset X)} (hn : n ∈ F'.terms) :
      n.1.card ≤ b' ∧ n.2.card ≤ d + 8 * (b - b') ∧
        ∀ v ∈ n.2, ∃ u ∈ F.querySets, v = u ∨ ∃ p, v = insert p u := by
    obtain ⟨m, hm, hnG⟩ := mem_terms_of_sum F.terms G hn
    obtain ⟨ha, hd, hq⟩ := (hG m hm).2 n hnG
    refine ⟨ha, hd, ?_⟩
    intro v hv
    obtain ⟨u, hu, huv⟩ := hq v hv
    exact ⟨u, mem_biUnion.mpr ⟨m, hm, hu⟩, huv⟩
  have hqueries (v : Finset X) (hv : v ∈ F'.querySets) :
      ∃ u ∈ F.querySets, v = u ∨ ∃ p, v = insert p u := by
    obtain ⟨n, hn, hvn⟩ := mem_biUnion.mp hv
    exact (hterms hn).2.2 v hvn
  refine ⟨F', hdiff.trans hF, ?_, fun _ hn => (hterms hn).2.1, hqueries, ?_⟩
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    exact (hterms hn).1
  · intro k hk v hv
    obtain ⟨u, hu, heq | ⟨p, heq⟩⟩ := hqueries v hv
    · rw [heq]
      exact (hk u hu).trans (Nat.le_succ _)
    · rw [heq]
      exact (card_insert_le p u).trans (Nat.add_le_add_right (hk u hu) 1)

end DesignPIR
