import DesignPIR.Defs.MultiServer

/-! # The two-level answer algorithm for `cor:4ldc-2step` -/

namespace DesignPIR

open Finset

/-- Extend the database by zero on the binary cube. Apply the answer recursion once
using the chosen design `G`, and once using the seed polynomial on `k` positions.
The second step has degree zero under the cap conditions, so its constant coefficient
is the answer bit. -/
noncomputable def twoStepRecursionAnswer {n w width k : ℕ} (record : Fin n ↪ Bits w)
    (G : MLPoly (Fin width))
    (place₁ : (a : BoundedSubset w width) → a.val ↪ Fin width)
    (place₂ : (a : BoundedSubset w k) → a.val ↪ Fin k)
    (db : Bits n) (Y : Fin 2 → RecursionTable w k) : F2 :=
  let g₀ (x : Bits w) := ∑ i : Fin n, if record i = x then db i else 0
  let g₁ := answerRecursionStep G place₁ (Y 0) (fun a => cubeCoeff g₀ a.val)
  let S : MLPoly (Fin k) := fun _ y => y univ
  let g₂ := answerRecursionStep S place₂ (Y 1) (fun a => cubeCoeff g₁ a.val)
  cubeCoeff g₂ ∅

end DesignPIR
