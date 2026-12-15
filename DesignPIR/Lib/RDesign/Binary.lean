import DesignPIR.Defs.DesignSchemeMaps
import DesignPIR.Lib.DesignToPir.Scheme
import DesignPIR.Lib.Tasks.Shift

/-! The literal table and point-selector maps of the binary design constructor. -/

namespace DesignPIR.Lib.RDesign

open Finset DesignToPir

variable {w n : ℕ} {U A : Finset (Finset (Fin w))}

open private coordinateEquiv from DesignPIR.Lib.DesignToPir.Scheme
open private answerCoeff_eq_answerCoefficient from DesignPIR.Lib.Tasks.Shift

private theorem selector_eq_selectorVector {S : Finset (Finset (Fin w))}
    (i : Bits w) (c : TableCoordinate F2 S) :
    selector i c = selectorVector (pointSelectors i) c := by
  simp only [selectorVector, pointSelectors, Fintype.prod_boole, selector, funext_iff]
  rfl

private theorem answer_eq_designAnswer (F : MLPoly (Fin w)) (record : Fin n ↪ Bits w)
    (db : Bits n) (Y : TableCoordinate F2 U → F2) (c : TableCoordinate F2 A) :
    answer F record db Y c =
      designAnswer F (fun z => ∑ i : Fin n, if record i = z then db i else 0) Y c := by
  classical
  calc
    _ = ∑ i : Fin n, ∑ z : Bits w,
        if (fun p : (c.1 : Finset (Fin w)) => z p) = c.2 then
          (if record i = z then db i else 0) * F.answerCoefficient c.1 (tableRead Y z)
        else 0 := by
      unfold answer
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (record i)]
      · rw [answerCoeff_eq_answerCoefficient, ite_eq_left rfl]
        change ((if c.2 = _ then 1 else 0) *
          F.answerCoefficient c.1 (tableRead Y (record i))) * db i =
            if (c.1 : Finset (Fin w)).restrict (record i) = c.2 then
              db i * F.answerCoefficient c.1 (tableRead Y (record i)) else 0
        by_cases hc : c.2 = (c.1 : Finset (Fin w)).restrict (record i)
        · simp only [ite_eq_left hc, ite_eq_left hc.symm, one_mul]
          exact mul_comm _ _
        · simp only [ite_eq_right hc, ite_eq_right (Ne.symm hc), zero_mul]
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    _ = _ := by
      rw [Finset.sum_comm, designAnswer, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp [Finset.sum_mul]

/-- The binary design constructor uses exactly the seed tables, shifted tables, answers
on the zero-extended database, and selected-answer reconstruction of the paper. -/
theorem binary_scheme_maps (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
    (record : Fin n ↪ Bits w) :
    let P := scheme F U A record
    ∃ (state : Fin n → P.State)
      (seed : P.Seed ≃ (TableCoordinate F2 U → F2))
      (queryCoord : (b : Fin 2) → TableCoordinate F2 U ≃ Fin (P.qlen b))
      (answerCoord : (b : Fin 2) → TableCoordinate F2 A ≃ Fin (P.alen b)),
      (∀ i ω, (P.query i ω).1 = state i) ∧
      P.ShiftedTableQueries seed queryCoord
        (fun i => selectorVector (pointSelectors (record i))) ∧
      (∀ b db (q : Bits (P.qlen b)) c,
        P.answer b db q (answerCoord b c) = designAnswer F
          (fun z => ∑ i : Fin n, if record i = z then db i else 0)
          (fun u => q (queryCoord b u)) c) ∧
      ∀ i (x : (b : Fin 2) → Bits (P.alen b)), P.reconstruct (state i) x =
        ∑ b : Fin 2, ∑ c : TableCoordinate F2 A,
          x b (answerCoord b c) * selectorVector (pointSelectors (record i)) c := by
  let queryCoord := coordinateEquiv U
  let answerCoord := coordinateEquiv A
  refine ⟨id, Equiv.arrowCongr queryCoord.symm (Equiv.refl _), fun _ => queryCoord,
    fun _ => answerCoord, fun _ _ => rfl, ⟨fun _ _ _ => rfl, ?_⟩, ?_, ?_⟩
  · intro i ω c
    change ω (queryCoord c) + selector (record i) (queryCoord.symm (queryCoord c)) = _
    rw [Equiv.symm_apply_apply, selector_eq_selectorVector]
    rfl
  · intro b db q c
    change answer F record db (fun u => q (queryCoord u))
      (answerCoord.symm (answerCoord c)) = _
    rw [Equiv.symm_apply_apply, answer_eq_designAnswer]
    rfl
  · intro i x
    change (∑ b : Fin 2, ∑ c : TableCoordinate F2 A,
      selector (record i) c * x b (answerCoord c)) = _
    simp only [selector_eq_selectorVector, mul_comm]
    rfl

end DesignPIR.Lib.RDesign
