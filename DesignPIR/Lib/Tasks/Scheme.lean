import DesignPIR.Statements.Tasks
import DesignPIR.Lib.Legacy.Statements.Tasks
import DesignPIR.Statements.DesignsMore
import DesignPIR.Lib.Tasks.Padding

namespace DesignPIR.Lib.Tasks

open Finset

variable {w D : ℕ} {Alphabet I : Type} [Fintype Alphabet] [DecidableEq Alphabet] [Fintype I]
variable {DB : Type} [Finite DB]

omit [DecidableEq Alphabet] in
private theorem card_tableCoordinate (S : Finset (Finset (Fin w))) :
    Fintype.card (TableCoordinate Alphabet S) = cost (Fintype.card Alphabet) S := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  exact Finset.sum_attach S (fun a => Fintype.card Alphabet ^ a.card)

/-- Identify the table coordinates of all components with the positions in a message. -/
noncomputable def coordinateEquiv (S : Finset (Finset (Fin w))) :
    (I × TableCoordinate Alphabet S) ≃ Fin (Fintype.card I * cost (Fintype.card Alphabet) S) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, card_tableCoordinate])

private noncomputable def queryShift (U : Finset (Finset (Fin w))) (h : D ≤ w) (diamond : Alphabet)
    (τ : ProductSelectors Alphabet D I) : Bits (Fintype.card I * cost (Fintype.card Alphabet) U) :=
  fun j =>
    let (κ, c) := (coordinateEquiv U).symm j
    selectorVector (padSelectors h diamond (τ κ)) c

private noncomputable def reconstructLinear (A : Finset (Finset (Fin w))) (h : D ≤ w)
    (diamond : Alphabet) (τ : ProductSelectors Alphabet D I) :
    (Fin 2 → Bits (Fintype.card I * cost (Fintype.card Alphabet) A)) →ₗ[F2] (I → F2) where
  toFun x κ := ∑ b : Fin 2, ∑ c : TableCoordinate Alphabet A,
    x b (coordinateEquiv A (κ, c)) * selectorVector (padSelectors h diamond (τ κ)) c
  map_add' x y := by
    funext κ
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext κ
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- For the first server send the seed, and for the second send its translate. Both servers
answer their component arrays independently, and reconstruction pairs each answer with that
component's selector. -/
noncomputable def productScheme (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
    (hD : 1 ≤ D) (h : D ≤ w) (diamond : Alphabet)
    (ξ : I → DB → (Fin D → Alphabet) → F2) : ProductScheme DB Alphabet D I hD 2 where
  Seed := Bits (Fintype.card I * cost (Fintype.card Alphabet) U)
  State := ProductSelectors Alphabet D I
  qlen _ := Fintype.card I * cost (Fintype.card Alphabet) U
  alen _ := Fintype.card I * cost (Fintype.card Alphabet) A
  query τ seed := (τ, fun b => if b = 0 then seed else seed + queryShift U h diamond τ)
  answer _ db q j :=
    let (κ, c) := (coordinateEquiv A).symm j
    designAnswer F (padArray h diamond (ξ κ db)) (fun u => q (coordinateEquiv U (κ, u))) c
  reconstruct τ := reconstructLinear A h diamond τ

variable (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
variable (hD : 1 ≤ D) (h : D ≤ w) (diamond : Alphabet)
variable (ξ : I → DB → (Fin D → Alphabet) → F2)

private theorem productScheme_answer (b : Fin 2) (db : DB)
    (q : Bits ((productScheme F U A hD h diamond ξ).qlen b)) (κ : I) (c : TableCoordinate Alphabet A) :
    (productScheme F U A hD h diamond ξ).answer b db q (coordinateEquiv A (κ, c)) =
      designAnswer F (padArray h diamond (ξ κ db)) (fun u => q (coordinateEquiv U (κ, u))) c := by
  simp only [productScheme, Equiv.symm_apply_apply]

private theorem productScheme_correct (hShift : Statements.lem_shift_identity)
    (hF : IsDesign F) (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A) :
    (productScheme F U A hD h diamond ξ).Correct (productTask Alphabet D I hD ξ) := by
  let _ : Nonempty Alphabet := ⟨diamond⟩
  intro db τ (seed : Bits (Fintype.card I * cost (Fintype.card Alphabet) U))
  funext κ
  let τ' := padSelectors h diamond (τ κ)
  let ξ' := padArray h diamond (ξ κ db)
  let Y : TableCoordinate Alphabet U → F2 := fun u => seed (coordinateEquiv U (κ, u))
  change (∑ b : Fin 2, ∑ c : TableCoordinate Alphabet A,
    (productScheme F U A hD h diamond ξ).answer b db
      (((productScheme F U A hD h diamond ξ).query τ seed).2 b) (coordinateEquiv A (κ, c)) *
        selectorVector τ' c) = _
  simp only [productScheme_answer]
  have hOne : (1 : Fin 2) ≠ 0 := by decide
  have hdecode : (fun u => (seed + queryShift U h diamond τ) (coordinateEquiv U (κ, u))) =
      Y + selectorVector (S := U) τ' := by
    funext u
    simp only [queryShift, Pi.add_apply, Equiv.symm_apply_apply, Y, τ']
  change (∑ b : Fin 2, dotProduct (designAnswer (A := A) F ξ'
    (fun u => (if b = 0 then seed else seed + queryShift U h diamond τ) (coordinateEquiv U (κ, u))))
      (selectorVector τ')) = _
  rw [Fin.sum_univ_two, ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_right hOne, hdecode, add_comm, ← add_dotProduct]
  have hs := (hShift w F hF Alphabet U A hU hA ξ' Y 1).1 τ'
  rw [one_smul, one_mul] at hs
  rw [hs]
  exact sum_padArray_mul_prod_padSelectors h diamond (ξ κ db) (τ κ)

private theorem card_filter_eq_one_of_bijective {α β : Type} [Fintype α] (f : α → β)
    (hf : Function.Bijective f) (x : β) [DecidablePred (fun a => f a = x)] :
    (univ.filter fun a => f a = x).card = 1 := by
  obtain ⟨a, ha⟩ := hf.surjective x
  rw [Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hb => hf.injective (hb.trans ha.symm), fun hb => hb ▸ ha⟩

private theorem productScheme_query_bijective (τ : ProductSelectors Alphabet D I) (b : Fin 2) :
    Function.Bijective (fun seed => ((productScheme F U A hD h diamond ξ).query τ seed).2 b) := by
  change Function.Bijective (fun seed => if b = 0 then seed else seed + queryShift U h diamond τ)
  by_cases hb : b = 0
  · simp only [ite_eq_left hb]
    exact Function.bijective_id
  · simpa only [ite_eq_right hb, Equiv.coe_addRight] using
      (Equiv.addRight (queryShift U h diamond τ)).bijective

private theorem productScheme_uniformQueries : (productScheme F U A hD h diamond ξ).UniformQueries := by
  classical
  intro b τ q
  rw [card_filter_eq_one_of_bijective _ (productScheme_query_bijective F U A hD h diamond ξ τ b), mul_one]
  rfl

omit [Finite DB] in
private theorem tPrivate_one_of_query_bijective {Target Value : Type} (P : Scheme DB Target Value 2)
    (hQuery : ∀ i b, Function.Bijective (fun ω => (P.query i ω).2 b)) : P.TPrivate 1 := by
  classical
  intro K hK i i' v
  obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp hK
  rcases Finset.subset_singleton_iff.mp hb with rfl | rfl
  · have hEmpty (j : Target) (ω : P.Seed) : P.coalitionQuery ∅ j ω = v :=
      funext fun c => absurd c.2 (Finset.notMem_empty _)
    simp only [hEmpty]
  · let c : ({b} : Finset (Fin 2)) := ⟨b, Finset.mem_singleton_self b⟩
    have hOne (j : Target) : (univ.filter fun ω => P.coalitionQuery {b} j ω = v).card = 1 := by
      have hEq (ω : P.Seed) : P.coalitionQuery {b} j ω = v ↔ (P.query j ω).2 b = v c := by
        constructor
        · exact fun hEq => congrFun hEq c
        · intro hEq
          funext c'
          have hc' : c' = c := Subtype.ext (Finset.mem_singleton.mp c'.2)
          subst c'
          exact hEq
      simp only [hEq]
      exact card_filter_eq_one_of_bijective _ (hQuery j b) (v c)
    rw [hOne i, hOne i']

private def designAnswerLinear {U A : Finset (Finset (Fin w))}
    (Y : TableCoordinate Alphabet U → F2) :
    ((Fin w → Alphabet) → F2) →ₗ[F2] (TableCoordinate Alphabet A → F2) where
  toFun ξ := designAnswer F ξ Y
  map_add' ξ η := by
    funext c
    simp only [designAnswer, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a ξ := by
    funext c
    simp only [designAnswer, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem productScheme_answersLinearIn :
    (productScheme F U A hD h diamond ξ).AnswersLinearIn (fun db κ => ξ κ db) := by
  intro b q
  let L (κ : I) : ProductArrays Alphabet D I →ₗ[F2] (TableCoordinate Alphabet A → F2) :=
    (designAnswerLinear F (fun u => q (coordinateEquiv U (κ, u)))).comp
      ((padArrayLinear h diamond).comp (LinearMap.proj κ))
  let L' (j : Fin (Fintype.card I * cost (Fintype.card Alphabet) A)) : ProductArrays Alphabet D I →ₗ[F2] F2 :=
    let (κ, c) := (coordinateEquiv A).symm j
    (LinearMap.proj c).comp (L κ)
  refine ⟨LinearMap.pi L', fun db => ?_⟩
  funext j
  rfl

private theorem productScheme_linearReconstructionVector :
    (productScheme F U A hD h diamond ξ).LinearReconstructionVector := by
  intro τ
  exact (reconstructLinear A h diamond τ).isLinear

/-- The padded product scheme has all properties of the two parts of the design compiler. -/
theorem exists_productScheme (hShift : Statements.lem_shift_identity) : Legacy.Statements.thm_design_to_pir_2 := by
  intro w F hF U A hU hA Alphabet _ _ diamond DB I _ _ D hD h ξ
  let P := productScheme F U A hD h diamond ξ
  refine ⟨P, productScheme_correct F U A hD h diamond ξ hShift hF hU hA,
    productScheme_uniformQueries F U A hD h diamond ξ,
    tPrivate_one_of_query_bijective P (productScheme_query_bijective F U A hD h diamond ξ),
    fun _ => ⟨rfl, rfl⟩, productScheme_answersLinearIn F U A hD h diamond ξ,
    productScheme_linearReconstructionVector F U A hD h diamond ξ, ?_, ?_⟩
  · change Fintype.card (Bits (Fintype.card I * cost (Fintype.card Alphabet) U)) = _
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · exact ⟨id, fun _ => coordinateEquiv U, fun _ => coordinateEquiv A, fun _ _ => rfl,
      productScheme_answer F U A hD h diamond ξ, fun _ _ _ => rfl⟩

end DesignPIR.Lib.Tasks
