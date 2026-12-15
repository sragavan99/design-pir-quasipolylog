import DesignPIR.Defs.DesignSchemeMaps
import DesignPIR.Lib.Tasks.Scheme

/-! # Joint queries in the scheme of a design -/

namespace DesignPIR.Sanity

open Finset

private abbrev seedDesign : MLPoly (Fin 1) := fun _ y => y univ
private abbrev queryDictionary : Finset (Finset (Fin 1)) := {univ}
private abbrev answerDictionary : Finset (Finset (Fin 1)) := {∅}

private abbrev zeroArray (_ _ : Unit) (_ : Fin 1 → Unit) : F2 := 0

/-- One position, one component and a zero array. Both servers get the same uniform bit,
both return zero, and reconstruction sums the two supplied answer bits. -/
private abbrev sameQuery : ProductScheme Unit Unit 1 Unit le_rfl 2 where
  Seed := Bits 1
  State := ProductSelectors Unit 1 Unit
  qlen := fun _ => 1
  alen := fun _ => 1
  query := fun τ ω => (τ, fun _ => ω)
  answer := fun _ _ _ => 0
  reconstruct := fun _ x _ => x 0 0 + x 1 0

example : IsDesign seedDesign ∧ seedDesign.querySets ⊆ queryDictionary ∧
    seedDesign.answerSets ⊆ answerDictionary := by
  constructor
  · change diff seedDesign = _
    decide
  · decide

example : sameQuery.Correct (productTask Unit 1 Unit le_rfl zeroArray) ∧
    sameQuery.UniformQueries ∧ sameQuery.TPrivate 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro db τ ω
    funext κ
    change (0 : F2) = ∑ z : Fin 1 → Unit, (0 : F2) * ∏ p, τ κ p (z p)
    simp
  · intro b τ q
    change Fintype.card (Bits 1) * (univ.filter fun ω : Bits 1 => ω = q).card =
      Fintype.card (Bits 1)
    have h : (univ.filter fun ω : Bits 1 => ω = q) = {q} := by
      ext ω
      simp
    rw [h, card_singleton, mul_one]
  · intro K hK τ τ' v
    rfl

/-- Marginal uniformity leaves the joint queries undetermined. Even with arbitrary coordinate
and seed relabelings, two zero queries on the zero seed cannot give the required shift one. -/
example : ¬ sameQuery.IsDesignProductScheme seedDesign queryDictionary answerDictionary
    (D := 1) le_rfl () zeroArray := by
  rintro ⟨state, seed, queryCoord, answerCoord, hState, hQuery, hAnswer, hReconstruct⟩
  let τ : ProductSelectors Unit 1 Unit := fun _ _ _ => 1
  let c : TableCoordinate Unit queryDictionary := ⟨⟨univ, mem_singleton_self _⟩, fun _ => ()⟩
  have h₀ := hQuery.1 τ (0 : Bits 1) ((), c)
  have h₁ := hQuery.2 τ (0 : Bits 1) ((), c)
  change (0 : F2) = seed 0 ((), c) at h₀
  change (0 : F2) = seed 0 ((), c) + selectorVector (padSelectors le_rfl () (τ ())) c at h₁
  have hShift : selectorVector (padSelectors le_rfl () (τ ())) c = (1 : F2) := by decide
  rw [← h₀, hShift, zero_add] at h₁
  exact zero_ne_one h₁

/-- A one-record PIR scheme in which both servers receive the same uniform bit. -/
private abbrev samePIR : PIRScheme 1 2 where
  Seed := Bits 1
  State := Unit
  qlen := fun _ => 1
  alen := fun _ => 1
  query := fun _ ω => ((), fun _ => ω)
  answer := fun _ _ _ => 0
  reconstruct := fun _ x => x 0 0 + x 1 0

/-- The query equations of `thm_design_to_pir` exclude a scheme that sends the same query to
both servers, for every record embedding, seed relabeling and query-coordinate bijections:
at the coordinate of the record, the second query must differ from the first by one. -/
example : ¬ ∃ (record : Fin 1 ↪ Bits 1)
    (seed : samePIR.Seed ≃ (TableCoordinate F2 queryDictionary → F2))
    (queryCoord : (b : Fin 2) → TableCoordinate F2 queryDictionary ≃ Fin (samePIR.qlen b)),
    samePIR.ShiftedTableQueries seed queryCoord
      (fun i => selectorVector (pointSelectors (record i))) := by
  rintro ⟨record, seed, queryCoord, h0, h1⟩
  let c : TableCoordinate F2 queryDictionary :=
    ⟨⟨univ, mem_singleton_self _⟩, fun p => record 0 p⟩
  have e0 := h0 0 0 c
  have e1 := h1 0 0 c
  have hs : selectorVector (pointSelectors (record 0)) c = (1 : F2) := by
    simp [selectorVector, pointSelectors, c]
  change (0 : Bits 1) (queryCoord 0 c) = _ at e0
  change (0 : Bits 1) (queryCoord 1 c) = _ at e1
  simp only [hs, Pi.zero_apply] at e0 e1
  rw [← e0] at e1
  exact zero_ne_one (e1.trans (zero_add 1))

/-- The product constructor sends the seed and its shift in the coordinates also used
by its answers, even when the task has only one letter and a zero array. -/
example : (Lib.Tasks.productScheme seedDesign queryDictionary answerDictionary
    (D := 1) le_rfl le_rfl () zeroArray).IsDesignProductScheme seedDesign queryDictionary
      answerDictionary (D := 1) le_rfl () zeroArray := by
  let queryCoord := Lib.Tasks.coordinateEquiv (Alphabet := Unit) (I := Unit) queryDictionary
  let answerCoord := Lib.Tasks.coordinateEquiv (Alphabet := Unit) (I := Unit) answerDictionary
  refine ⟨id, Equiv.arrowCongr queryCoord.symm (Equiv.refl _), fun _ => queryCoord,
    fun _ => answerCoord, fun _ _ => rfl, ⟨?_, ?_⟩, ?_, fun _ _ _ => rfl⟩
  · intro τ ω c
    rfl
  · intro τ ω c
    change ω (queryCoord c) +
      selectorVector (padSelectors le_rfl () (τ (queryCoord.symm (queryCoord c)).1))
        (queryCoord.symm (queryCoord c)).2 = _
    simp only [Equiv.symm_apply_apply]
    rfl
  · intro b db q κ c
    change designAnswer seedDesign
        (padArray le_rfl () (zeroArray (answerCoord.symm (answerCoord (κ, c))).1 db))
        (fun u => q (queryCoord ((answerCoord.symm (answerCoord (κ, c))).1, u)))
        (answerCoord.symm (answerCoord (κ, c))).2 = _
    simp only [Equiv.symm_apply_apply]
    rfl

end DesignPIR.Sanity
