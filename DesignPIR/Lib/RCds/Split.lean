import DesignPIR.Defs.CdsDesignMaps
import DesignPIR.Lib.PrivateProduct.Split

/-! The seed and coordinatewise maps of the existing split-index design protocol. -/

open private splitProtocol splitProtocol_correct splitProtocol_private card_tableCoordinate
  holderEquiv runBit multiplier summand
  from DesignPIR.Lib.PrivateProduct.Split

namespace DesignPIR.Lib.RCds

open Finset

variable {Alphabet : Type} [Fintype Alphabet]
variable {w p : ℕ} {U A : Finset (Finset (Fin w))}

private abbrev Coord (Alphabet : Type) (U A : Finset (Finset (Fin w))) :=
  TableCoordinate Alphabet U ⊕ TableCoordinate Alphabet A

private noncomputable def holderCoordinateEquiv (Alphabet : Type) [Fintype Alphabet]
    (U A : Finset (Finset (Fin w))) (n : ℕ) :
    Coord Alphabet U A × Fin n ≃ Fin (Fintype.card (Coord Alphabet U A) * n) :=
  (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)).trans finProdFinEquiv

private theorem holderEquiv_apply_pair (n : ℕ) (f : Coord Alphabet U A → Bits n)
    (c : Coord Alphabet U A) (h : Fin n) :
    holderEquiv Alphabet U A n f (holderCoordinateEquiv Alphabet U A n (c, h)) = f c h := by
  change (fun z : Coord Alphabet U A × Fin n => f z.1 z.2)
    ((holderCoordinateEquiv Alphabet U A n).symm (holderCoordinateEquiv Alphabet U A n (c, h))) =
    f c h
  rw [Equiv.symm_apply_apply]

variable [DecidableEq Alphabet]

private theorem split_protocol_maps (G : PrivateProductProtocol p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) (F : MLPoly (Fin w)) :
    IsDesignSplitIndexCDS G hw hp part F U A
      (splitProtocol (Alphabet := Alphabet) G hw hp part F U A) := by
  refine ⟨Equiv.refl _, Fintype.equivFin _, fun j => holderCoordinateEquiv Alphabet U A (G.len j),
    ?_, ?_, ?_, ?_⟩
  · intro db σ ρ c
    change (designAnswer F db ρ.1.1.1 + ρ.1.1.2 : TableCoordinate Alphabet A → F2)
      ((Fintype.equivFin _).symm (Fintype.equivFin _ c)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro j word σ ρ c h
    change holderEquiv Alphabet U A (G.len j)
      (fun d => G.send j (runBit part j word d) (multiplier ρ.1 σ d) (summand ρ.1 d) (ρ.2 d))
      (holderCoordinateEquiv Alphabet U A (G.len j) (.inl c, h)) = _
    rw [holderEquiv_apply_pair]
    rfl
  · intro j word σ ρ c h
    change holderEquiv Alphabet U A (G.len j)
      (fun d => G.send j (runBit part j word d) (multiplier ρ.1 σ d) (summand ρ.1 d) (ρ.2 d))
      (holderCoordinateEquiv Alphabet U A (G.len j) (.inr c, h)) = _
    rw [holderEquiv_apply_pair]
    rfl
  · intro x m
    rfl

/-- The legacy split witness with its independent seeds, local messages and total referee. -/
theorem exists_split_protocol_with_maps (G : PrivateProductProtocol p)
    (hG : G.Correct) (hP : G.Private) (hGc : G.comm ≤ 6 * p ^ 3)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) (F : MLPoly (Fin w))
    (hF : IsDesign F) (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A) :
    let Q := cost (Fintype.card Alphabet) U
    let B := cost (Fintype.card Alphabet) A
    ∃ P : SplitIndexCDS Alphabet hw hp part,
      P.Correct (splitIndexPredicate hw hp part) ∧ P.Private (splitIndexPredicate hw hp part) ∧
      P.len none = B ∧ (∑ j : Fin p, P.len (some j)) = G.comm * (Q + B) ∧
      P.comm ≤ 7 * p ^ 3 * (Q + B) ∧ IsDesignSplitIndexCDS G hw hp part F U A P := by
  let P := splitProtocol (Alphabet := Alphabet) G hw hp part F U A
  have hNone : P.len none = cost (Fintype.card Alphabet) A := card_tableCoordinate A
  have hLen : (∑ j : Fin p, P.len (some j)) =
      G.comm * (cost (Fintype.card Alphabet) U + cost (Fintype.card Alphabet) A) := by
    change (∑ j : Fin p, Fintype.card (Coord Alphabet U A) * G.len j) = _
    rw [Fintype.card_sum, card_tableCoordinate, card_tableCoordinate, ← Finset.mul_sum,
      mul_comm]
    rfl
  refine ⟨P, splitProtocol_correct G hG hw hp part F hF hU hA,
    splitProtocol_private G hP hw hp part F hF hU hA, hNone, hLen, ?_,
    split_protocol_maps G hw hp part F⟩
  unfold CDSProtocol.comm
  rw [Fintype.sum_option, hNone, hLen]
  let B := cost (Fintype.card Alphabet) A
  let Q := cost (Fintype.card Alphabet) U
  change B + G.comm * (Q + B) ≤ _
  calc
    _ ≤ (Q + B) + (6 * p ^ 3) * (Q + B) := by gcongr; omega
    _ = (1 + 6 * p ^ 3) * (Q + B) := by rw [add_mul, one_mul]
    _ ≤ _ := by
      have hp3 : 0 < p ^ 3 := by positivity
      exact Nat.mul_le_mul_right _ (by omega)

end DesignPIR.Lib.RCds
