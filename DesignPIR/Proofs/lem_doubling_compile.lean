import DesignPIR.Statements.Codes
import DesignPIR.Lib.Compilers.Doubling

open private doublingScheme doublingParty
  doublingLen doubling_correct
  doubling_private doubling_linearAnswers
  doublingParty_query doublingParty_answer
  doublingAnswer alignedAnswer
  unpack_append from DesignPIR.Lib.Compilers.Doubling

namespace DesignPIR

open Lib.Compilers

theorem lem_doubling_compile : Statements.lem_doubling_compile := by
  intro n P _ hP hpriv
  refine ⟨?_, doubling_shared n P hP hpriv⟩
  intro hrec
  classical
  choose c hc using hrec
  let Q := doublingScheme P P.alen (fun _ => rfl) c (fun m => m)
  have hQ (b : Fin 2) (e : F2) : Q.qlen (doublingParty (b, e)) =
      P.qlen b + P.alen b := by
    change doublingLen P P.alen
      (doublingParty.symm (doublingParty (b, e))) = _
    rw [doublingParty.symm_apply_apply]
    rfl
  refine ⟨Q, doublingParty, c, hQ, Equiv.refl _,
    doubling_correct P hP _ (fun _ => rfl) c (fun m => m) hc,
    doubling_private P hpriv _ (fun _ => rfl) c (fun m => m) ?_,
    bitScheme_xorReconstruction _ _ _ _,
    fun h => doubling_linearAnswers P h _ _ _ _, hc, ?_, ?_⟩
  · intro b v
    exact ⟨Equiv.addRight (Pi.single b v), fun m => by simp⟩
  · intro i ω b e
    change _ = Fin.append ((P.query i ω.1).2 b) (ω.2 b + e • c (P.query i ω.1).1 b)
    exact doublingParty_query P _ (fun _ => rfl) c (fun m => m) i ω (b, e) (hQ b e)
  · intro b e db qu mask
    exact (doublingParty_answer P _ (fun _ => rfl) c (fun m => m) (b, e) db
      (Fin.append qu mask) (hQ b e)).trans (by
        simp only [doublingAnswer, unpack_append, alignedAnswer,
          dotProduct, Function.comp_apply]
        rfl)

end DesignPIR
