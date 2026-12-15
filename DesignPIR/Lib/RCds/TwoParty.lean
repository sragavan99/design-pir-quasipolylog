import DesignPIR.Defs.CdsDesignMaps
import DesignPIR.Lib.CdsIndex.TwoParty

/-! The seed, messages and total referee of the existing two-party design protocol. -/

open private protocol protocol_correct protocol_private card_tableCoordinate
  from DesignPIR.Lib.CdsIndex.TwoParty

namespace DesignPIR.Lib.RCds

variable {w : ℕ} {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
variable {U A : Finset (Finset (Fin w))}

private noncomputable def tableCoordinateEquiv (D : Finset (Finset (Fin w))) :
    TableCoordinate Alphabet D ≃ Fin (cost (Fintype.card Alphabet) D) :=
  Fintype.equivFinOfCardEq (card_tableCoordinate D)

private theorem two_party_protocol_maps (hw : 1 ≤ w) (F : MLPoly (Fin w)) :
    IsDesignTwoPartyCDS hw F U A (protocol (Alphabet := Alphabet) hw F U A) := by
  refine ⟨Equiv.refl _, tableCoordinateEquiv A, tableCoordinateEquiv U, rfl, ?_, ?_, ?_⟩
  · intro db σ ρ c
    change (designAnswer F db ρ.1 + ρ.2 : TableCoordinate Alphabet A → F2)
      ((tableCoordinateEquiv A).symm (tableCoordinateEquiv A c)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro word σ ρ
    rfl
  · intro x m
    rfl

/-- The legacy two-party witness with its mask, message and referee equations. -/
theorem exists_two_party_protocol (hw : 1 ≤ w) (F : MLPoly (Fin w))
    (hshift : ∀ (db : (Fin w → Alphabet) → F2) (Y : TableCoordinate Alphabet U → F2)
      (σ : F2) (i : Fin w → Alphabet),
      dotProduct (designAnswer (A := A) F db (Y + σ • selectorVector (pointSelectors i)) +
        designAnswer F db Y) (selectorVector (pointSelectors i)) = σ * db i) :
    ∃ P : SplitIndexCDS Alphabet hw le_rfl (fun _ => 0),
      P.Correct (splitIndexPredicate hw le_rfl _) ∧ P.Private (splitIndexPredicate hw le_rfl _) ∧
      P.len none = cost (Fintype.card Alphabet) A ∧
      P.len (some 0) = cost (Fintype.card Alphabet) U + 1 ∧ IsDesignTwoPartyCDS hw F U A P :=
  ⟨protocol hw F U A, protocol_correct hw F hshift, protocol_private hw F hshift,
    rfl, rfl, two_party_protocol_maps hw F⟩

end DesignPIR.Lib.RCds
