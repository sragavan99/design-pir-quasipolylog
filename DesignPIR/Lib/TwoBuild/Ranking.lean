import DesignPIR.Lib.TwoBuild.Summary

/-! # Counting the positions before a table coordinate -/

namespace DesignPIR.Lib.TwoBuild

open Finset

private theorem card_fin_lt {n : ℕ} (i : Fin n) :
    Fintype.card {j : Fin n // j < i} = i.val := by
  rw [Fintype.card_subtype]
  have h : (univ.filter fun j : Fin n => j < i) = Iio i := by ext; simp
  rw [h, Fin.card_Iio]

/-- The position of a coordinate is the number of smaller keys. -/
theorem tableCoord_val_eq_card_filter {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x : TableCoordinate Alphabet U) :
    (tableCoord U letterCode x).val = (univ.filter
      (fun y : TableCoordinate Alphabet U => tableKey letterCode y < tableKey letterCode x)).card := by
  let e := tableCoord U letterCode
  have h := Fintype.card_congr (e.subtypeEquiv
    (p := fun y => tableKey letterCode y < tableKey letterCode x)
    (q := fun i => i < e x)
    (fun y => (tableCoord_lt_tableCoord_iff letterCode y x).symm))
  rw [card_fin_lt, Fintype.card_subtype] at h
  exact h.symm

/-- Whether one dictionary set precedes another in size-then-colex order. -/
def setBefore {w : ℕ} (s t : Finset (Fin w)) : Prop :=
  s.card < t.card ∨ s.card = t.card ∧ toColex s < toColex t

instance {w : ℕ} (s t : Finset (Fin w)) : Decidable (setBefore s t) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-- Comparison of two keys reduces to set order and then word order. -/
theorem tableKey_lt_iff {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x y : TableCoordinate Alphabet U) :
    tableKey letterCode x < tableKey letterCode y ↔
      setBefore x.1.val y.1.val ∨ x.1 = y.1 ∧
        (wordCode letterCode x.1.val x.2).val < (wordCode letterCode y.1.val y.2).val := by
  simp only [tableKey, Prod.Lex.lt_iff, setBefore]
  constructor
  · rintro (h | ⟨hc, h | ⟨hs, hw⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨hc, h⟩)
    · exact Or.inr ⟨Subtype.ext hs, hw⟩
  · rintro ((h | ⟨hc, h⟩) | ⟨hs, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hc, Or.inl h⟩
    · have hv := congrArg Subtype.val hs
      exact Or.inr ⟨congrArg Finset.card hv, Or.inr ⟨hv, hw⟩⟩

private def lowerKeySigmaEquiv {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x : TableCoordinate Alphabet U) :
    {y : TableCoordinate Alphabet U // tableKey letterCode y < tableKey letterCode x} ≃
      ((u : U) × {z : u.val → Alphabet // tableKey letterCode ⟨u, z⟩ < tableKey letterCode x}) where
  toFun y := ⟨y.val.1, ⟨y.val.2, y.property⟩⟩
  invFun z := ⟨⟨z.1, z.2.val⟩, z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_lower_words {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x : TableCoordinate Alphabet U) (u : U) :
    Fintype.card {z : u.val → Alphabet // tableKey letterCode ⟨u, z⟩ < tableKey letterCode x} =
      if setBefore u.val x.1.val then Fintype.card Alphabet ^ u.val.card
      else if u = x.1 then (wordCode letterCode x.1.val x.2).val else 0 := by
  classical
  by_cases hset : setBefore u.val x.1.val
  · rw [ite_eq_left hset, Fintype.card_subtype]
    have hp : ∀ z : u.val → Alphabet, tableKey letterCode ⟨u, z⟩ < tableKey letterCode x :=
      fun z => (tableKey_lt_iff letterCode ⟨u, z⟩ x).2 (Or.inl hset)
    simp only [filter_true_of_mem (fun z _ => hp z), card_univ, Fintype.card_fun, Fintype.card_coe]
  · rw [ite_eq_right hset]
    by_cases heq : u = x.1
    · subst u
      rw [ite_eq_left rfl]
      let e := wordCode letterCode x.1.val
      have h := Fintype.card_congr
        (e.subtypeEquiv (p := fun z => tableKey letterCode ⟨x.1, z⟩ < tableKey letterCode x)
          (q := fun i => i < e x.2) (fun z => show
          tableKey letterCode ⟨x.1, z⟩ < tableKey letterCode x ↔ e z < e x.2 by
            rw [tableKey_lt_iff]
            simp only [hset, false_or, true_and, eq_self]
            rfl))
      rw [card_fin_lt] at h
      exact h
    · rw [ite_eq_right heq, Fintype.card_subtype, card_filter_eq_zero_iff]
      intro z _ hz
      exact ((tableKey_lt_iff letterCode ⟨u, z⟩ x).1 hz).elim hset (fun h => heq h.1)

/-- The numeric table position is the total width of preceding tables plus the word's
offset within its own table. -/
theorem tableCoord_val_eq_sum {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x : TableCoordinate Alphabet U) :
    (tableCoord U letterCode x).val =
      (∑ u ∈ U.filter (fun u => setBefore u x.1.val), Fintype.card Alphabet ^ u.card) +
        (wordCode letterCode x.1.val x.2).val := by
  classical
  rw [tableCoord_val_eq_card_filter, ← Fintype.card_subtype]
  rw [Fintype.card_congr (lowerKeySigmaEquiv letterCode x), Fintype.card_sigma]
  simp only [card_lower_words]
  have hnot : ¬ setBefore x.1.val x.1.val := by simp [setBefore]
  have hsplit (u : U) :
      (if setBefore u.val x.1.val then Fintype.card Alphabet ^ u.val.card else
        if u = x.1 then (wordCode letterCode x.1.val x.2).val else 0) =
      (if setBefore u.val x.1.val then Fintype.card Alphabet ^ u.val.card else 0) +
        (if u = x.1 then (wordCode letterCode x.1.val x.2).val else 0) := by
    by_cases heq : u = x.1
    · subst u
      simp [hnot]
    · simp [heq]
  simp_rw [hsplit]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ x.1), sum_coe_sort U
    (fun u : Finset (Fin w) => if setBefore u x.1.val then Fintype.card Alphabet ^ u.card else 0),
    sum_filter]

/-- A set's rank among sets of the same size, in colex order. -/
def sameSizeColexRank {w : ℕ} (s : Finset (Fin w)) : ℕ :=
  (((univ : Finset (Fin w)).powersetCard s.card).filter (fun a => toColex a < toColex s)).card

private theorem sum_smaller_size {w k r q : ℕ} (hr : r ≤ k) :
    (∑ u ∈ (cappedDictionary (X := Fin w) k).filter (fun u => u.card < r), q ^ u.card) =
      ∑ i ∈ range r, w.choose i * q ^ i := by
  let L := (cappedDictionary (X := Fin w) k).filter (fun u => u.card < r)
  have hmaps : ∀ u ∈ L, u.card ∈ range r := fun u hu => mem_range.mpr (mem_filter.mp hu).2
  change ∑ u ∈ L, q ^ u.card = _
  rw [← sum_fiberwise_of_maps_to hmaps (fun u => q ^ u.card)]
  refine sum_congr rfl (fun i hi => ?_)
  have hset : L.filter (fun u => u.card = i) = (univ : Finset (Fin w)).powersetCard i := by
    ext u
    simp only [L, cappedDictionary, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
    · rw [h]
      exact (mem_range.mp hi).le.trans hr
    · exact h ▸ mem_range.mp hi
  rw [hset, sum_const_nat (fun u hu => by rw [(mem_powersetCard.mp hu).2])]
  simp

/-- Capped tables at smaller cardinalities contribute the binomial prefix sum.
Within the selected cardinality the offset is the colex rank times the table width. -/
theorem tableCoord_capped_val {Alphabet : Type} [Fintype Alphabet] {w k : ℕ}
    (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x : TableCoordinate Alphabet (cappedDictionary (X := Fin w) k)) :
    (tableCoord _ letterCode x).val =
      (∑ i ∈ range x.1.val.card, w.choose i * Fintype.card Alphabet ^ i) +
        sameSizeColexRank x.1.val * Fintype.card Alphabet ^ x.1.val.card +
        (wordCode letterCode x.1.val x.2).val := by
  classical
  rw [tableCoord_val_eq_sum]
  let D := cappedDictionary (X := Fin w) k
  let r := x.1.val.card
  let L := D.filter fun u => u.card < r
  let E := ((univ : Finset (Fin w)).powersetCard r).filter (fun u => toColex u < toColex x.1.val)
  have hr : r ≤ k := (mem_filter.mp x.1.property).2
  have hsets : D.filter (fun u => setBefore u x.1.val) = L ∪ E := by
    ext u
    simp only [D, L, E, r, mem_union, mem_filter, cappedDictionary, mem_univ, true_and,
      mem_powersetCard, subset_univ, setBefore]
    constructor
    · rintro ⟨hu, h | h⟩
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr h
    · rintro (⟨hu, h⟩ | ⟨hc, h⟩)
      · exact ⟨hu, Or.inl h⟩
      · exact ⟨hc ▸ hr, Or.inr ⟨hc, h⟩⟩
  have hdisj : Disjoint L E := by
    apply disjoint_left.2
    intro u hu hv
    exact (ne_of_lt (mem_filter.mp hu).2) (mem_powersetCard.mp (mem_filter.mp hv).1).2
  change (∑ u ∈ D.filter (fun u => setBefore u x.1.val), Fintype.card Alphabet ^ u.card) +
    (wordCode letterCode x.1.val x.2).val = _
  have hE : ∑ u ∈ E, Fintype.card Alphabet ^ u.card =
      E.card * Fintype.card Alphabet ^ r := by
    exact sum_const_nat (fun u hu => by rw [(mem_powersetCard.mp (mem_filter.mp hu).1).2])
  rw [hsets, sum_union hdisj, hE, sum_smaller_size hr]
  rfl

end DesignPIR.Lib.TwoBuild
