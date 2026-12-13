import DesignPIR.Lib.TwoClient.Sizes
import DesignPIR.Lib.TreeClient.Coordinates

/-! The offset of a table is the sum of the word counts of all earlier position sets. -/

namespace DesignPIR.Lib.TwoClient

open Finset

/-- A position set in one of the capped dictionaries. -/
abbrev CappedPositions (width cap : ℕ) := MaskCoordinate (Fin width) 1 cap

/-- The positions with size at most the cap, as a member of the frozen dictionary. -/
def dictionaryMaskEquiv (width cap : ℕ) :
    (cappedDictionary (X := Fin width) cap) ≃ CappedPositions width cap where
  toFun u := ⟨u.val, by
    simpa only [one_mul] using (mem_filter.mp u.property).2⟩
  invFun u := ⟨u.val, mem_filter.mpr ⟨mem_univ _, by
    simpa only [one_mul] using u.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The dictionary's colex rank, after sorting by size. -/
noncomputable def setRank (width cap : ℕ) :
    CappedPositions width cap ≃ Fin (TreeClient.maskLength width (1 * cap)) :=
  TreeClient.maskCoord width 1 cap

/-- The number of table bits strictly before a given rank. -/
noncomputable def tableBoundary (width cap rank : ℕ) : ℕ :=
  ∑ i : Fin (TreeClient.maskLength width (1 * cap)),
    if i.val < rank then 2 ^ ((setRank width cap).symm i).val.card else 0

theorem table_boundary_zero (width cap : ℕ) : tableBoundary width cap 0 = 0 := by
  simp [tableBoundary]

theorem table_boundary_mono (width cap : ℕ) : Monotone (tableBoundary width cap) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < a
  · simp only [ite_eq_left hi, ite_eq_left (hi.trans_le hab), le_rfl]
  · simp only [ite_eq_right hi, Nat.zero_le]

theorem table_boundary_rank_succ {width cap : ℕ} (u : CappedPositions width cap) :
    tableBoundary width cap ((setRank width cap u).val + 1) =
      tableBoundary width cap (setRank width cap u).val + 2 ^ u.val.card := by
  classical
  let r := setRank width cap u
  let weight (i : Fin (TreeClient.maskLength width (1 * cap))) :=
    2 ^ ((setRank width cap).symm i).val.card
  change (∑ i, if i.val < r.val + 1 then weight i else 0) =
    (∑ i, if i.val < r.val then weight i else 0) + 2 ^ u.val.card
  have hr : weight r = 2 ^ u.val.card := by simp only [weight, r, Equiv.symm_apply_apply]
  have hs : (∑ i, if i = r then weight i else 0) = weight r := by simp
  rw [← hr, ← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = r
  · subst i
    simp
  · have hne : i.val ≠ r.val := fun h => he (Fin.ext h)
    have hiff : i.val < r.val + 1 ↔ i.val < r.val := by omega
    simp only [ite_eq_right he, add_zero, hiff]

theorem table_boundary_total (width cap : ℕ) :
    tableBoundary width cap (TreeClient.maskLength width (1 * cap)) = tableLength width cap := by
  classical
  unfold tableBoundary
  simp only [Fin.isLt, ite_true]
  rw [table_length_eq_cost]
  calc
    _ = ∑ u : CappedPositions width cap, 2 ^ u.val.card :=
      (setRank width cap).symm.sum_comp _
    _ = ∑ u : (cappedDictionary (X := Fin width) cap), 2 ^ u.val.card :=
      ((dictionaryMaskEquiv width cap).sum_comp (fun u => 2 ^ u.val.card)).symm
    _ = _ := Finset.sum_attach (cappedDictionary (X := Fin width) cap) (fun u => 2 ^ u.card)

theorem table_boundary_lt_next {width cap : ℕ} (u : CappedPositions width cap) :
    tableBoundary width cap (setRank width cap u).val <
      tableBoundary width cap ((setRank width cap u).val + 1) := by
  rw [table_boundary_rank_succ]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem table_boundary_lt_total {width cap : ℕ} (u : CappedPositions width cap) :
    tableBoundary width cap (setRank width cap u).val < tableLength width cap := by
  rw [← table_boundary_total]
  exact (table_boundary_lt_next u).trans_le
    (table_boundary_mono width cap (setRank width cap u).isLt)

private noncomputable def numericTableIndex {width cap : ℕ}
    (c : TableCoordinate F2 (cappedDictionary (X := Fin width) cap)) : ℕ :=
  let u := dictionaryMaskEquiv width cap c.1
  tableBoundary width cap (setRank width cap u).val +
    (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).val

private theorem numeric_index_lt_total {width cap : ℕ}
    (c : TableCoordinate F2 (cappedDictionary (X := Fin width) cap)) :
    numericTableIndex c < tableLength width cap := by
  let u := dictionaryMaskEquiv width cap c.1
  have hword := (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).isLt
  change _ < 2 ^ u.val.card at hword
  rw [← table_boundary_total]
  apply lt_of_lt_of_le _ (table_boundary_mono width cap (setRank width cap u).isLt)
  rw [table_boundary_rank_succ]
  exact Nat.add_lt_add_left hword _

private theorem numeric_index_lt_of_mask_rank_lt {width cap : ℕ}
    {c d : TableCoordinate F2 (cappedDictionary (X := Fin width) cap)}
    (h : setRank width cap (dictionaryMaskEquiv width cap c.1) <
      setRank width cap (dictionaryMaskEquiv width cap d.1)) :
    numericTableIndex c < numericTableIndex d := by
  let u := dictionaryMaskEquiv width cap c.1
  let v := dictionaryMaskEquiv width cap d.1
  have hc := (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).isLt
  change _ < 2 ^ u.val.card at hc
  unfold numericTableIndex
  change tableBoundary width cap (setRank width cap u).val + _ <
    tableBoundary width cap (setRank width cap v).val + _
  apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
  apply lt_of_lt_of_le _ (table_boundary_mono width cap h)
  rw [table_boundary_rank_succ]
  exact Nat.add_lt_add_left hc _

private theorem numeric_index_lt_of_key_lt {width cap : ℕ}
    {c d : TableCoordinate F2 (cappedDictionary (X := Fin width) cap)}
    (h : TwoBuild.tableKey TwoBuild.binaryLetter c < TwoBuild.tableKey TwoBuild.binaryLetter d) :
    numericTableIndex c < numericTableIndex d := by
  rcases c with ⟨u, x⟩
  rcases d with ⟨v, y⟩
  change toLex (u.val.card, toLex (toColex u.val, (TwoBuild.wordCode TwoBuild.binaryLetter u.val x).val)) <
    toLex (v.val.card, toLex (toColex v.val, (TwoBuild.wordCode TwoBuild.binaryLetter v.val y).val)) at h
  rcases Prod.Lex.toLex_lt_toLex.mp h with hCard | ⟨hCard, hRest⟩
  · apply numeric_index_lt_of_mask_rank_lt
    exact (TreeClient.maskCoord_lt_maskCoord_iff _ _).2 (Or.inl hCard)
  · rcases Prod.Lex.toLex_lt_toLex.mp hRest with hSets | ⟨hSets, hWords⟩
    · apply numeric_index_lt_of_mask_rank_lt
      exact (TreeClient.maskCoord_lt_maskCoord_iff _ _).2 (Or.inr ⟨hCard, hSets⟩)
    · have hEq : u = v := Subtype.ext (toColex.injective hSets)
      subst v
      exact Nat.add_lt_add_left hWords _

private theorem strict_mono_fin_eq_id {m : ℕ} {f : Fin m → Fin m}
    (hf : StrictMono f) (i : Fin m) : f i = i := by
  apply le_antisymm _ (hf.id_le i)
  have h := ((Fin.rev_strictAnti.comp_strictMono hf).comp Fin.rev_strictAnti).id_le (Fin.rev i)
  simpa using h

/-- The abstract table order assigns each set a whole interval, and then adds the numerical
code of the word to the beginning of that interval. -/
theorem table_coord_val {width cap : ℕ}
    (c : TableCoordinate F2 (cappedDictionary (X := Fin width) cap)) :
    (TwoBuild.tableCoord (cappedDictionary (X := Fin width) cap) TwoBuild.binaryLetter c).val =
      tableBoundary width cap
        (setRank width cap (dictionaryMaskEquiv width cap c.1)).val +
      (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).val := by
  let e := TwoBuild.tableCoord (cappedDictionary (X := Fin width) cap) TwoBuild.binaryLetter
  let f (i : Fin (Fintype.card (TableCoordinate F2 (cappedDictionary (X := Fin width) cap)))) :
      Fin (Fintype.card (TableCoordinate F2 (cappedDictionary (X := Fin width) cap))) :=
    ⟨numericTableIndex (e.symm i), (numeric_index_lt_total _).trans_le (card_table_coordinate width cap).ge⟩
  have hf : StrictMono f := by
    intro i j hij
    apply numeric_index_lt_of_key_lt
    apply (TwoBuild.tableCoord_lt_tableCoord_iff TwoBuild.binaryLetter _ _).mp
    simpa only [e, Equiv.apply_symm_apply] using hij
  have h := congrArg Fin.val (strict_mono_fin_eq_id hf (e c))
  change numericTableIndex (e.symm (e c)) = (e c).val at h
  rw [e.symm_apply_apply] at h
  exact h.symm

end DesignPIR.Lib.TwoClient
