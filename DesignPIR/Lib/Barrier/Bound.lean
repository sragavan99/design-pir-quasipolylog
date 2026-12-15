import DesignPIR.Statements.MainMore
import DesignPIR.Statements.Designs
import DesignPIR.Lib.Legacy.Statements.Designs
import DesignPIR.Lib.Barrier.Rows

/-! Extracting the highest answer coefficient after substituting a row. -/

namespace DesignPIR.Lib.Barrier

open Finset Lib.BooleanCube

variable {X : Type} [DecidableEq X]

/-- Adjoining no positions leaves the original query set in its row. -/
theorem mem_loweringRow_self (u a : Finset X) (g : ℕ) : u ∈ loweringRow u a g := by
  apply mem_image.mpr
  exact ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩, union_empty _⟩

/-- Adjoining one answer position produces a query set in the gap-one row. -/
theorem insert_mem_loweringRow_one (u a : Finset X) {p : X} (hp : p ∈ a) :
    insert p u ∈ loweringRow u a 1 := by
  apply mem_image.mpr
  refine ⟨{p}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp), by simp⟩, ?_⟩
  rw [union_comm, singleton_union]

private theorem card_inter_union_le {a b u v : Finset X} {g : ℕ}
    (hv : v ∈ loweringRow u a g) : ((b ∪ v) ∩ a).card ≤ b.card + g + (u ∩ a).card := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
  have hs' : s ⊆ a := mem_powerset.mp (mem_filter.mp hs).1
  have hsg : s.card ≤ g := (mem_filter.mp hs).2
  rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr hs']
  have hb : (b ∩ a).card ≤ b.card := card_le_card inter_subset_left
  have h₁ := card_union_le (b ∩ a) ((u ∩ a) ∪ s)
  have h₂ := card_union_le (u ∩ a) s
  omega

private def restrictAnswers (a : Finset X) (l : X → F2) (p : X) : F2 :=
  if p ∈ a then l p else 1

private theorem cubeMono_restrictAnswers (a b : Finset X) (l : X → F2) :
    cubeMono b (restrictAnswers a l) = cubeMono (b ∩ a) l := by
  simp only [cubeMono, restrictAnswers]
  rw [← prod_filter, filter_mem_eq_inter]

variable [Fintype X]

private theorem restricted_substitution_coeff {a b v : Finset X} {S R : Finset (Finset X)}
    (hfilter : S.filter (· ∈ R) = {v}) (y : Finset X → F2) :
    cubeCoeff (fun l => monomial b S (restrictAnswers a l)
      (fun w => if w ∈ R then shift (restrictAnswers a l) w else y w)) a =
        (if a = (b ∪ v) ∩ a then 1 else 0) * cubeMono (S \ {v}) y := by
  simp_rw [substitute_row_in_monomial hfilter]
  have heval (l : X → F2) : monomial (b ∪ v) (S \ {v}) (restrictAnswers a l) y =
      cubeMono ((b ∪ v) ∩ a) l * cubeMono (S \ {v}) y := by
    rw [← cubeMono_restrictAnswers]
    rfl
  simp_rw [heval]
  unfold cubeCoeff
  rw [← sum_mul]
  exact congrArg (· * cubeMono (S \ {v}) y) (cubeCoeff_cubeMono ((b ∪ v) ∩ a) a)

/-- In a lowering with at most one entry per row, the overlap in any chosen row
bounds how many positions can be removed from every answer set. -/
theorem exists_large_answer_term
    (booleanCube : Statements.lem_boolean_cube) (onePerRow : Statements.lem_one_per_row)
    {D : ℕ} (a : Finset X) (u : Fin D → Finset X) (g : ℕ) (i₀ : Fin D)
    (hR : Pairwise (fun i j => Disjoint (loweringRow (u i) a g) (loweringRow (u j) a g)))
    (G : MLPoly X) (hG : diff G = diff (monomial a (univ.image u)))
    (hrows : ∀ m ∈ G.terms, ∀ v ∈ m.2, ∃ i, v ∈ loweringRow (u i) a g)
    (hone : ∀ m ∈ G.terms, ∀ i, (m.2.filter (· ∈ loweringRow (u i) a g)).card ≤ 1) :
    ∃ m ∈ G.terms, a.card ≤ m.1.card + g + (u i₀ ∩ a).card := by
  classical
  by_contra! hsmall
  let R := fun i => loweringRow (u i) a g
  let S := univ.image u
  let t := (a, S)
  let τ := monomial t.1 t.2
  have htG : t ∉ G.terms := by
    intro ht
    have := hsmall t ht
    change a.card + g + (u i₀ ∩ a).card < a.card at this
    omega
  let H := G + τ
  have hd : diff H = 0 := by
    funext l y
    calc
      diff H l y = diff G l y + diff τ l y := by
        simp only [diff, H, Pi.add_apply]
        ac_rfl
      _ = diff τ l y + diff τ l y := by rw [hG]
      _ = (0 : MLPoly X) l y := CharTwo.add_self_eq_zero _
  have ht : H.terms = insert t G.terms := by
    apply (booleanCube.2.2 X H).2
    funext l y
    rw [sum_insert htG]
    change G l y + τ l y = τ l y + ∑ m ∈ G.terms, monomial m.1 m.2 l y
    rw [← congrFun (congrFun (booleanCube.2.2 X G).1 l) y, add_comm]
  have hbase (i) : u i ∈ R i := mem_loweringRow_self _ _ _
  have huS (i) : u i ∈ S := mem_image.mpr ⟨i, mem_univ i, rfl⟩
  have htfilter (i) : S.filter (· ∈ R i) = {u i} := by
    ext v
    constructor
    · intro hv
      obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
      have hji : j = i := by
        by_contra hne
        exact (disjoint_left.mp (hR hne)) (hbase j) (mem_filter.mp hv).2
      exact mem_singleton.mpr (congrArg u hji)
    · intro hv
      obtain rfl := mem_singleton.mp hv
      exact mem_filter.mpr ⟨huS i, hbase i⟩
  have hHrows (m) (hm : m ∈ H.terms) : ∀ v ∈ m.2, ∃ i, v ∈ R i := by
    rw [ht, mem_insert] at hm
    rcases hm with rfl | hm
    · intro v hv
      obtain ⟨i, -, rfl⟩ := mem_image.mp hv
      exact ⟨i, hbase i⟩
    · exact hrows m hm
  have hHone (m) (hm : m ∈ H.terms) : ∀ i, (m.2.filter (· ∈ R i)).card ≤ 1 := by
    rw [ht, mem_insert] at hm
    rcases hm with rfl | hm
    · intro i
      change (S.filter (· ∈ R i)).card ≤ 1
      rw [htfilter, card_singleton]
    · exact hone m hm
  let full : (Finset X × Finset (Finset X)) → Prop := fun m => ∀ i, ∃ v ∈ m.2, v ∈ R i
  let : DecidablePred full := fun m => Classical.propDecidable (full m)
  have hfullt : ∀ i, ∃ v ∈ t.2, v ∈ R i := fun i => ⟨u i, huS i, hbase i⟩
  let y := ind ((univ.erase i₀).image u)
  let p (m : Finset X × Finset (Finset X)) (l : X → F2) :=
    monomial m.1 m.2 (restrictAnswers a l)
      (fun v => if v ∈ R i₀ then shift (restrictAnswers a l) v else y v)
  have hsum (l : X → F2) : (∑ m ∈ insert t (G.terms.filter full), p m l) = 0 := by
    have hzero := congrFun (congrFun
      (onePerRow X D R hR H hd hHrows hHone i₀) (restrictAnswers a l)) y
    simp only [MLPoly.sumTerms, Pi.zero_apply, ht, filter_insert, ite_eq_left hfullt] at hzero
    exact hzero
  have htc : cubeCoeff (p t) a = 1 := by
    change cubeCoeff (fun l => monomial a S (restrictAnswers a l)
      (fun v => if v ∈ R i₀ then shift (restrictAnswers a l) v else y v)) a = 1
    rw [restricted_substitution_coeff (htfilter i₀), inter_eq_right.mpr subset_union_left,
      ite_eq_left rfl, one_mul, cubeMono]
    apply prod_eq_one
    intro v hv
    obtain ⟨hvS, hvne⟩ := mem_sdiff.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hvS
    have hj : j ≠ i₀ := fun h => hvne (mem_singleton.mpr (congrArg u h))
    exact ite_eq_left (mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, rfl⟩)
  have hGc (m) (hm : m ∈ G.terms.filter full) : cubeCoeff (p m) a = 0 := by
    obtain ⟨hmG, hmfull⟩ := mem_filter.mp hm
    obtain ⟨v, hv, hvR⟩ := hmfull i₀
    have hf := filter_row_eq_singleton (hone m hmG i₀) hv hvR
    have hlt : ((m.1 ∪ v) ∩ a).card < a.card :=
      (card_inter_union_le hvR).trans_lt (hsmall m hmG)
    have hne : a ≠ (m.1 ∪ v) ∩ a := fun h => (ne_of_lt hlt) (congrArg card h.symm)
    change cubeCoeff (fun l => monomial m.1 m.2 (restrictAnswers a l)
      (fun w => if w ∈ R i₀ then shift (restrictAnswers a l) w else y w)) a = 0
    rw [restricted_substitution_coeff hf, ite_eq_right hne, zero_mul]
  have hcoeff : ∑ m ∈ insert t (G.terms.filter full), cubeCoeff (p m) a = 0 := by
    unfold cubeCoeff
    rw [sum_comm]
    simp only [hsum, sum_const_zero]
  rw [sum_insert (fun hm => htG (mem_filter.mp hm).1), htc, sum_eq_zero hGc, add_zero] at hcoeff
  exact one_ne_zero hcoeff

end DesignPIR.Lib.Barrier
