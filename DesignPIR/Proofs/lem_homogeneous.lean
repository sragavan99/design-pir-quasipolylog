import DesignPIR.Statements.MainMore
import DesignPIR.Lib.Lowering.Homogeneous

/-! Proof of the homogenized translation identity. -/

namespace DesignPIR

open MvPolynomial Lib.Lowering

theorem lem_homogeneous : Statements.lem_homogeneous := by
  intro D Q P b hP
  let A := MvPolynomial (Fin (D + 1)) F2
  let j : A →+* FractionRing A := algebraMap A (FractionRing A)
  change homogeneousEval C Q P (X 0) (fun i => X i.succ + C (b i) * X 0) =
    homogeneousEval C Q (translate P b) (X 0) (fun i => X i.succ)
  apply IsFractionRing.injective A (FractionRing A)
  change j _ = j _
  simp only [homogeneousEval, map_sum, map_mul, map_pow, map_prod, map_add]
  exact homogeneousEval_translate (j.comp C) Q P hP b (j (X 0)) (fun i => j (X i.succ))

end DesignPIR
