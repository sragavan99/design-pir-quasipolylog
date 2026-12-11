import DesignPIR.Lib.BooleanCube.Coefficients
import DesignPIR.Defs.RowPolyMore

/-! Convert the list of terms in the consecutive-layer interpolation to finite sets. -/

namespace DesignPIR.Lib.RowPolyInterp

open Finset

/-- Keep the terms whose multiplicity in the list is odd. -/
def oddOccurrences {A : Type} [DecidableEq A] (terms : List A) : Finset A :=
  terms.toFinset.filter fun a => (terms.count a : F2) = 1

/-- Terms occurring an even number of times cancel in a binary module. -/
theorem sum_oddOccurrences {A X : Type} [DecidableEq A] [AddCommGroup X] [Module F2 X]
    (terms : List A) (f : A → X) :
    (∑ a ∈ oddOccurrences terms, f a) = (terms.map f).sum := by
  rw [sum_list_map_count, oddOccurrences, sum_filter]
  apply sum_congr rfl
  intro a _
  rw [← Nat.cast_smul_eq_nsmul F2]
  rcases BooleanCube.bit_eq_zero_or_one (terms.count a : F2) with h | h <;> simp [h]

theorem hammingWeight_ind {r : ℕ} (z : Finset (Fin r)) :
    hammingWeight (ind z) = z.card := by
  unfold hammingWeight hammingNorm
  congr 1
  ext i
  by_cases hi : i ∈ z <;> simp [ind, hi]

end DesignPIR.Lib.RowPolyInterp
