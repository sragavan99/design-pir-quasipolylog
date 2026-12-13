import DesignPIR.Lib.TwoBuild.Encodings
import DesignPIR.Lib.Lagrange.Communication
import DesignPIR.Lib.Block.Summary

/-! # The padded layout of a block summary -/

namespace DesignPIR.Lib.TwoBuild

open Finset

/-- The dense length of the capped tables can be calculated by summing the sizes of
the tables at each set cardinality. -/
theorem card_tableCoord_cappedDictionary (Alphabet : Type) [Fintype Alphabet] (w k : ℕ) :
    Fintype.card (TableCoordinate Alphabet (cappedDictionary (X := Fin w) k)) =
      ∑ s ∈ range (k + 1), w.choose s * Fintype.card Alphabet ^ s := by
  classical
  let D := cappedDictionary (X := Fin w) k
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  rw [sum_coe_sort D (fun a : Finset (Fin w) => Fintype.card Alphabet ^ a.card)]
  have hmaps : ∀ s ∈ D, s.card ∈ range (k + 1) := by
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  rw [← sum_fiberwise_of_maps_to hmaps (fun s => Fintype.card Alphabet ^ s.card)]
  refine sum_congr rfl (fun s hs => ?_)
  have hset : D.filter (fun a => a.card = s) = (univ : Finset (Fin w)).powersetCard s := by
    ext a
    simp only [D, cappedDictionary, mem_filter, mem_univ, true_and, mem_powersetCard,
      subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.lt_succ_iff.mp (mem_range.mp hs), h⟩⟩
  rw [hset]
  calc
    _ = ∑ _ ∈ (univ : Finset (Fin w)).powersetCard s, Fintype.card Alphabet ^ s := by
      refine sum_congr rfl fun a ha => ?_
      rw [(mem_powersetCard.mp ha).2]
    _ = _ := by simp

private theorem card_query_coord_le (Alphabet : Type) [Fintype Alphabet] (j : ℕ)
    (hq : 1 ≤ Fintype.card Alphabet) :
    Fintype.card (TableCoordinate Alphabet (lagrangeQueryDictionary j)) ≤
      (lagrangeWidth j + 1) ^ lagrangeQueryCap j * Fintype.card Alphabet ^ lagrangeQueryCap j := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  calc
    _ ≤ ∑ _ : lagrangeQueryDictionary j, Fintype.card Alphabet ^ lagrangeQueryCap j :=
      sum_le_sum fun u _ => Nat.pow_le_pow_right hq (mem_filter.mp u.property).2
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Lagrange.card_capped_dictionary_le _ _)

/-- Each table entry occupies a consecutive field word in table order.
The remaining summary slots are zero. -/
noncomputable def summaryLayout {Alphabet : Type} [Fintype Alphabet] (j : ℕ)
    (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet)) (hq : 1 ≤ Fintype.card Alphabet) :
    BlockSummaryLayout Alphabet j :=
  ((Equiv.prodCongr (tableCoord (lagrangeQueryDictionary j) letterCode) (Equiv.refl _)).trans
    finProdFinEquiv).toEmbedding.trans (Fin.castLEEmb (by
      unfold summaryLength
      calc
        _ ≤ ((lagrangeWidth j + 1) ^ lagrangeQueryCap j * Fintype.card Alphabet ^ lagrangeQueryCap j) *
            stageFieldDegree j := Nat.mul_le_mul_right _ (card_query_coord_le Alphabet j hq)
        _ = _ := by ac_rfl))

/-- The bit address of a field coordinate in the summary string. -/
theorem summaryLayout_val {Alphabet : Type} [Fintype Alphabet] (j : ℕ)
    (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet)) (hq : 1 ≤ Fintype.card Alphabet)
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary j)) (i : Fin (stageFieldDegree j)) :
    (summaryLayout j letterCode hq (c, i)).val =
      i.val + stageFieldDegree j * (tableCoord (lagrangeQueryDictionary j) letterCode c).val := rfl

/-- The common layout specialized to binary words. -/
noncomputable def binarySummaryLayout (j : ℕ) : BlockSummaryLayout F2 j :=
  summaryLayout j binaryLetter (by simp)

end DesignPIR.Lib.TwoBuild
