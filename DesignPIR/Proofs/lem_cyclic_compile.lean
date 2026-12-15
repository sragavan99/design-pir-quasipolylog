import DesignPIR.Statements.Codes
import DesignPIR.Lib.Compilers.Cyclic

open private cyclicScheme cyclic_correct
  cyclic_private cyclic_linearAnswers
  cyclicAnswer cyclicPacking
  from DesignPIR.Lib.Compilers.Cyclic

namespace DesignPIR

open Lib.Compilers

theorem lem_cyclic_compile : Statements.lem_cyclic_compile := by
  intro n P _ hP hpriv hrec
  classical
  choose c hc using hrec
  refine ⟨cyclicScheme P c, c, fun _ => rfl, Equiv.refl _,
    cyclic_correct P hP c hc, cyclic_private P hpriv c,
    bitScheme_xorReconstruction _ _ _ _, fun h => cyclic_linearAnswers P h c,
    hc, ?_, ?_⟩
  · intro i ω b
    change _ = Fin.append (Fin.append (Fin.append ((P.query i ω.1).2 b)
      ((P.query i ω.1).2 (b + 1))) (c (P.query i ω.1).1 b + ω.2 b)) (ω.2 (b + 1))
    rfl
  · intro b db qu qu' mask mask'
    change (∑ _ : Fin 1, cyclicAnswer P b db
      (cyclicPacking P b (((qu, qu'), mask), mask'))) = _
    simp only [Fin.sum_univ_one, cyclicAnswer, Equiv.symm_apply_apply]

end DesignPIR
