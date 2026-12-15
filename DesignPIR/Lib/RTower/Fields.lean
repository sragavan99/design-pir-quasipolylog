import DesignPIR.Defs.TowerWithGenerators
import DesignPIR.Defs.Truncation
import DesignPIR.Lib.Lagrange.Coefficients

/-! The powers and projection identities of the chosen bases. -/

namespace DesignPIR.Lib.RTower

open Finset

/-- The ordered power basis evaluates to the corresponding power of its generator. -/
theorem orderedBasis_apply {m : ℕ} (B : PrimitivePowerBasis m) (hm : 0 < m) (i : Fin m) :
    B.orderedBasis hm i = B.val.gen ^ i.val := by
  simp only [PrimitivePowerBasis.orderedBasis, Module.Basis.reindex_apply,
    PowerBasis.basis_eq_pow, finCongr_symm, finCongr_apply, Fin.val_cast]

/-- The lowering basis assigns generator powers to the answer positions in increasing order. -/
theorem loweringBasis_apply {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) (i : Fin a.card) :
    loweringBasisWith a ha B (a.orderIsoOfFin rfl i) = B.val.gen ^ i.val := by
  simp only [loweringBasisWith, Module.Basis.reindex_apply]
  let e := (a.orderIsoOfFin rfl).toEquiv
  change B.orderedBasis ha (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply, orderedBasis_apply]

/-- The projection in a lowering fixes embedded binary elements. -/
theorem loweringProjection_algebraMap {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) (b : F2) :
    loweringProjectionWith a ha B (algebraMap F2 (GaloisField 2 a.card) b) = b := by
  have hone : loweringBasisWith a ha B (a.orderIsoOfFin rfl ⟨0, ha⟩) = 1 := by
    rw [loweringBasis_apply, Fin.val_mk, pow_zero]
  have hcoord : loweringProjectionWith a ha B 1 = 1 := by
    rw [← hone, loweringProjectionWith, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hcoord, smul_eq_mul, mul_one]

/-- The ordered powers in a stage field use the chosen stage generator. -/
theorem stageFieldBasis_apply (choices : LagrangeFieldChoices) (j : ℕ)
    (i : Fin (stageFieldDegree j)) :
    choices.stageBasis j i = (choices.stage j).val.gen ^ i.val :=
  orderedBasis_apply _ _ i

/-- The coefficient-of-one projection fixes one, for every stage basis. -/
theorem stageProjection_one (choices : LagrangeFieldChoices) (j : ℕ) :
    choices.stageProjection j 1 = 1 := by
  have h : choices.stageBasis j ⟨0, by unfold stageFieldDegree; omega⟩ = 1 := by
    rw [stageFieldBasis_apply, Fin.val_mk, pow_zero]
  rw [← h, LagrangeFieldChoices.stageProjection, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- The stage projection fixes embedded binary elements. -/
theorem stageProjection_algebraMap (choices : LagrangeFieldChoices) (j : ℕ) (x : F2) :
    choices.stageProjection j (algebraMap F2 (StageField j) x) = x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, stageProjection_one, smul_eq_mul, mul_one]

/-- At binary entries, extension-field evaluation is the embedded binary answer coefficient. -/
theorem evalAnswerCoefficient_ofBinary (choices : LagrangeFieldChoices) {j : ℕ}
    (a : Finset (Fin (lagrangeWidth j))) (y : EntryVector F2 (Fin (lagrangeWidth j))) :
    (lagrangeTowerWith choices j).evalAnswerCoefficient a (y.ofBinary (R := StageField j)) =
      algebraMap F2 (StageField j) ((lagrangeTowerWith choices j).answerCoefficient a y) := by
  rw [Lagrange.answer_coefficient_eq_sum]
  simp only [MLPoly.evalAnswerCoefficient, map_sum, map_prod, EntryVector.ofBinary]

end DesignPIR.Lib.RTower
