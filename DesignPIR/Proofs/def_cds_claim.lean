import DesignPIR.Statements.Cds
import DesignPIR.Lib.Legacy.Statements.Cds
import DesignPIR.Lib.CdsIndex.Reinput

namespace DesignPIR

open Lib.CdsIndex

theorem def_cds_claim : Statements.def_cds_claim := by
  classical
  intro Alphabet _ w n hw hcard
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin w → Alphabet) by
      simpa only [Fintype.card_fin, Fintype.card_pi_const] using hcard)
  refine ⟨embed, ?_⟩
  dsimp only
  intro P
  let mapInput : (j : Option (Fin 1)) →
      TwoPartyInputs (Bits n) (Fin n) j →
        SplitIndexInputs Alphabet hw le_rfl (fun _ => 0) j
    | none, db => fun word => ∑ i : Fin n, if embed i = word then db i else 0
    | some _, i => fun k => embed i k.1
  have hpredicate (x : (j : Option (Fin 1)) → TwoPartyInputs (Bits n) (Fin n) j) :
      splitIndexPredicate hw le_rfl (fun _ => 0) (fun j => mapInput j (x j)) =
        indexPredicate n x := by
    change (∑ i : Fin n, if embed i = embed (x (some 0)) then x none i else 0) =
      x none (x (some 0))
    simp only [embed.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨reinput P mapInput, Equiv.refl _, rfl, ?_, ?_, ?_, ?_⟩
  · intro x σ ρ j k
    cases j <;> rfl
  · intro x m
    have hinput : (fun j => mapInput j (x j)) =
        (fun | none => fun word => ∑ i : Fin n, if embed i = word then x none i else 0
             | some j => fun k => embed (x (some j)) k.1) := by
      funext j
      cases j <;> rfl
    change P.referee (fun j => mapInput j (x j)) m = _
    rw [hinput]
    rfl
  · exact reinput_correct P mapInput hpredicate
  · exact reinput_private P mapInput hpredicate

end DesignPIR
