import DesignPIR.Lib.Tasks.Scheme

/-! The existing padded product constructor with its seed and message maps exposed. -/

namespace DesignPIR.Lib.RDesign

open Finset Tasks

open private productScheme_answer productScheme_correct productScheme_uniformQueries
  productScheme_query_bijective tPrivate_one_of_query_bijective
  productScheme_answersLinearIn productScheme_linearReconstructionVector
  from DesignPIR.Lib.Tasks.Scheme

variable {w D : ℕ} {Alphabet I : Type} [Fintype Alphabet] [DecidableEq Alphabet] [Fintype I]
variable {DB : Type} [Finite DB]
variable (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
variable (hD : 1 ≤ D) (h : D ≤ w) (diamond : Alphabet)
variable (ξ : I → DB → (Fin D → Alphabet) → F2)

/-- The product constructor sends the joint seed tables and their padded-selector shift,
answers with the design applied to the padded arrays, and reconstructs in the same coordinates. -/
theorem product_scheme_maps :
    (productScheme F U A hD h diamond ξ).IsDesignProductScheme F U A h diamond ξ := by
  let queryCoord := coordinateEquiv (Alphabet := Alphabet) (I := I) U
  let answerCoord := coordinateEquiv (Alphabet := Alphabet) (I := I) A
  refine ⟨id, Equiv.arrowCongr queryCoord.symm (Equiv.refl _), fun _ => queryCoord,
    fun _ => answerCoord, fun _ _ => rfl, ⟨fun _ _ _ => rfl, ?_⟩,
    productScheme_answer F U A hD h diamond ξ, fun _ _ _ => rfl⟩
  · intro τ ω c
    change ω (queryCoord c) +
      selectorVector (padSelectors h diamond (τ (queryCoord.symm (queryCoord c)).1))
        (queryCoord.symm (queryCoord c)).2 = _
    simp only [Equiv.symm_apply_apply]
    rfl

/-- The correctness, privacy, communication and linearity of the legacy witness, with
the exact product design maps added for the same scheme. -/
theorem product_scheme_spec (hShift : Statements.lem_shift_identity) (hF : IsDesign F)
    (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A) :
    let P := productScheme F U A hD h diamond ξ
    P.Correct (productTask Alphabet D I hD ξ) ∧ P.UniformQueries ∧ P.TPrivate 1 ∧
      (∀ b, P.qlen b = Fintype.card I * cost (Fintype.card Alphabet) U ∧
        P.alen b = Fintype.card I * cost (Fintype.card Alphabet) A) ∧
      P.AnswersLinearIn (fun db => (fun κ => ξ κ db : ProductArrays Alphabet D I)) ∧
      P.LinearReconstructionVector ∧
      Fintype.card P.Seed = 2 ^ (Fintype.card I * cost (Fintype.card Alphabet) U) ∧
      P.IsDesignProductScheme F U A h diamond ξ := by
  let P := productScheme F U A hD h diamond ξ
  refine ⟨productScheme_correct F U A hD h diamond ξ hShift hF hU hA,
    productScheme_uniformQueries F U A hD h diamond ξ,
    tPrivate_one_of_query_bijective P (productScheme_query_bijective F U A hD h diamond ξ),
    fun _ => ⟨rfl, rfl⟩, productScheme_answersLinearIn F U A hD h diamond ξ,
    productScheme_linearReconstructionVector F U A hD h diamond ξ, ?_,
    product_scheme_maps F U A hD h diamond ξ⟩
  change Fintype.card (Bits (Fintype.card I * cost (Fintype.card Alphabet) U)) = _
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]

end DesignPIR.Lib.RDesign
