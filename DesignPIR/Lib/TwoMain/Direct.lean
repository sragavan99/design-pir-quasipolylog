import DesignPIR.Defs.WordRAM

/-! # Direct server programs depend only on the composite PIR scheme -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM DesignPIR.WordRAM

/-- A direct server receives the database itself and returns the composite answer.
Changing the preprocessing therefore preserves its time and address bounds whenever
the two composite schemes agree. -/
theorem serverFromDBWithin_of_toPIRScheme_eq {n s r k T A : ℕ}
    {p : Program Basis.standard r} {P Q : PreprocessedPIRScheme n s}
    (heq : P.toPIRScheme = Q.toPIRScheme) (h : ServerFromDBWithin p k P T A) :
    ServerFromDBWithin p k Q T A := by
  let check (S : PIRScheme n s) : Prop :=
    ∀ b : Fin s,
      let input := fun W (a : Bits n × Bits (S.qlen b)) => [n, b.val] ++ pack W a.2 ++ pack W a.1
      RunsWithin p k n input (fun W a => pack W (S.answer b a.1 a.2)) T ∧
      ∀ (a : Bits n × Bits (S.qlen b)) (W : ℕ), logWidth k n ≤ W →
        InputFits W (input W a) → AddressesBelow W p (input W a) A
  change check Q.toPIRScheme
  rw [← heq]
  exact h

end DesignPIR.Lib.TwoMain
