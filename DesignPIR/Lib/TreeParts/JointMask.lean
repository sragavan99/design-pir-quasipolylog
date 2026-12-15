import DesignPIR.Statements.DepirTree
import DesignPIR.Lib.Legacy.Statements.DepirTree
import DesignPIR.Lib.TreeParts.MaskDegree
import DesignPIR.Lib.Tasks.Padding
import DesignPIR.Lib.Tasks.Shift

/-! A two-server scheme with one shared mask for all components. -/

namespace DesignPIR.Lib.TreeParts

open Finset

section MaskScheme

variable {DB Alphabet X I O : Type} [Fintype Alphabet] [DecidableEq Alphabet]
  [Fintype X] [DecidableEq X] [Fintype I] [Fintype O] {D w e k T : ℕ}

private abbrev MaskQuery (X : Type) (e k : ℕ) := MaskCoordinate X e k
private abbrev MaskAnswer (X O : Type) (e T : ℕ) := O × MaskCoordinate X e T

private def targetMonomials (e k : ℕ) (x : X → F2) : MaskQuery X e k → F2 :=
  fun s => cubeMono s.val x

omit [Fintype Alphabet] [Fintype I] [Fintype O] in
private theorem maskedTable_add_targetMonomials
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hDegree : task.hasSelectorDegree e)
    (hD : D ≤ w) (diamond : Alphabet) (κ : I) (q : MaskQuery X e k → F2) (x : X → F2) :
    task.maskedTable hD diamond (cappedDictionary (X := Fin w) k) κ (q + targetMonomials e k x) =
      task.maskedTable hD diamond (cappedDictionary (X := Fin w) k) κ q +
        selectorVector (padSelectors hD diamond (task.selectors x κ)) := by
  funext u
  simp only [PolynomialSelectorTask.maskedTable, Pi.add_apply, add_mul, sum_add_distrib, targetMonomials]
  congr 1
  symm
  exact eq_sum_maskCoordinate (cubeDeg_paddedSelectorVector_le task hDegree hD diamond κ u) x

omit [Fintype O] in
private theorem decode_maskedAnswer
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hDegree : task.hasSelectorDegree e)
    (H : MLPoly (Fin w)) (hD : D ≤ w) (diamond : Alphabet) (U : Finset (Finset (Fin w)))
    {answer : DB → (MaskQuery X e k → F2) → MaskAnswer X O e T → F2}
    (ha : task.isMaskedAnswer H hD diamond U (cappedDictionary (X := Fin w) T) answer)
    (db : DB) (q : MaskQuery X e k → F2) (x : X → F2) (o : O) :
    (∑ s : MaskCoordinate X e T, cubeMono s.val x * answer db q (o, s)) =
      ∑ κ, ∑ a : TableCoordinate Alphabet (cappedDictionary (X := Fin w) T),
        (task.coefficients o κ * selectorVector (padSelectors hD diamond (task.selectors x κ)) a) *
          designAnswer H (padArray hD diamond (task.arrays db κ))
            (task.maskedTable hD diamond U κ q) a := by
  simp_rw [ha db q o, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro κ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  symm
  exact eq_sum_maskCoordinate
    (cubeDeg_const_mul_le (cubeDeg_paddedSelectorVector_le task hDegree hD diamond κ a)
      (task.coefficients o κ)) x

omit [Fintype O] in
variable [Finite DB] in
/-- The sum of the two masked replies decodes to the task value at every mask and target. -/
theorem maskedReconstruction_correct
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hDegree : task.hasSelectorDegree e)
    (H : MLPoly (Fin w)) (hH : IsDesign H) (hU : H.HasQueryCap k) (hA : H.HasAnswerCap T)
    (hD : D ≤ w) (diamond : Alphabet)
    {answer : DB → (MaskQuery X e k → F2) → MaskAnswer X O e T → F2}
    (ha : task.isMaskedAnswer H hD diamond (cappedDictionary (X := Fin w) k)
      (cappedDictionary (X := Fin w) T) answer)
    (db : DB) (mask : MaskQuery X e k → F2) (x : X → F2) (o : O) :
    (∑ s : MaskCoordinate X e T, cubeMono s.val x *
      (answer db mask (o, s) + answer db (mask + fun u => cubeMono u.val x) (o, s))) =
        task.value db x o := by
  let U := cappedDictionary (X := Fin w) k
  let A := cappedDictionary (X := Fin w) T
  have hQU : H.querySets ⊆ U := fun u hu => mem_filter.mpr ⟨mem_univ _, hU u hu⟩
  have hAA : H.answerSets ⊆ A := fun a ha' => mem_filter.mpr ⟨mem_univ _, hA a ha'⟩
  change (∑ s : MaskCoordinate X e T, cubeMono s.val x *
    (answer db mask (o, s) + answer db (mask + targetMonomials e k x) (o, s))) = _
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, decode_maskedAnswer task hDegree H hD diamond U ha,
    decode_maskedAnswer task hDegree H hD diamond U ha, ← Finset.sum_add_distrib]
  unfold PolynomialSelectorTask.value
  apply Finset.sum_congr rfl
  intro κ _
  dsimp only [U]
  rw [← Finset.sum_add_distrib]
  simp_rw [maskedTable_add_targetMonomials task hDegree hD diamond κ mask x]
  simp_rw [mul_assoc, ← mul_add]
  rw [← Finset.mul_sum]
  congr 1
  let τ := padSelectors hD diamond (task.selectors x κ)
  let Y := task.maskedTable hD diamond U κ mask
  let ξ := padArray hD diamond (task.arrays db κ)
  calc
    _ = dotProduct (designAnswer (A := A) H ξ (Y + selectorVector (S := U) τ) +
        designAnswer (A := A) H ξ Y) (selectorVector (S := A) τ) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro a _
      simp only [Pi.add_apply, τ, Y, ξ, U, A]
      ring
    _ = ∑ z, ξ z * ∏ p, τ p (z p) := by
      simpa only [one_smul, one_mul] using Tasks.shift_identity H hH hQU hAA ξ Y 1 τ
    _ = _ := Tasks.sum_padArray_mul_prod_padSelectors hD diamond (task.arrays db κ) (task.selectors x κ)

variable (task : PolynomialSelectorTask DB Alphabet X I O D) (H : MLPoly (Fin w))
  (hD : D ≤ w) (diamond : Alphabet) (U A : Finset (Finset (Fin w)))

private noncomputable def designAnswerLinear (Y : TableCoordinate Alphabet U → F2)
    (a : TableCoordinate Alphabet A) : ((Fin w → Alphabet) → F2) →ₗ[F2] F2 where
  toFun ξ := designAnswer H ξ Y a
  map_add' ξ η := by
    simp only [designAnswer, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' b ξ := by
    simp only [designAnswer, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private noncomputable def maskedAnswerLinear
    (q : MaskQuery X e k → F2) : ProductArrays Alphabet D I →ₗ[F2] (MaskAnswer X O e T → F2) :=
  LinearMap.pi fun (o, s) =>
    ∑ κ, ∑ a : TableCoordinate Alphabet A,
      task.decodingCoefficient hD diamond o κ a s.val •
        ((designAnswerLinear H U A (task.maskedTable hD diamond U κ q) a).comp
          ((Tasks.padArrayLinear hD diamond).comp (LinearMap.proj κ)))

private noncomputable def maskedAnswer
    (db : DB) (q : MaskQuery X e k → F2) : MaskAnswer X O e T → F2 :=
  maskedAnswerLinear task H hD diamond U A q (task.arrays db)

omit [Fintype O] in
private theorem isMaskedAnswer :
    task.isMaskedAnswer H hD diamond U A (maskedAnswer (e := e) (k := k) (T := T) task H hD diamond U A) := by
  intro db q o s
  simp only [maskedAnswer, maskedAnswerLinear, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

private noncomputable def maskQueryCoord : MaskQuery X e k ≃ Fin (Fintype.card (MaskQuery X e k)) :=
  Fintype.equivFin _

private noncomputable def maskAnswerCoord : MaskAnswer X O e T ≃ Fin (Fintype.card (MaskAnswer X O e T)) :=
  Fintype.equivFin _

private noncomputable def maskedScheme : Scheme DB (X → F2) (O → F2) 2 where
  Seed := MaskQuery X e k → F2
  State := X → F2
  qlen _ := Fintype.card (MaskQuery X e k)
  alen _ := Fintype.card (MaskAnswer X O e T)
  query x ω :=
    (x, fun b q => if b = 0 then ω (maskQueryCoord.symm q)
      else (ω + targetMonomials e k x) (maskQueryCoord.symm q))
  answer _ db q a := maskedAnswer task H hD diamond U A db
    (fun u => q (maskQueryCoord u)) (maskAnswerCoord.symm a)
  reconstruct x ans o :=
    ∑ s : MaskCoordinate X e T,
      cubeMono s.val x * (ans 0 (maskAnswerCoord (o, s)) + ans 1 (maskAnswerCoord (o, s)))

private theorem maskedScheme_query (x : X → F2) (ω : MaskQuery X e k → F2) (s : MaskQuery X e k) :
    ((maskedScheme (e := e) (k := k) (T := T) task H hD diamond U A).query x ω).2 0
        (maskQueryCoord s) = ω s ∧
      ((maskedScheme (e := e) (k := k) (T := T) task H hD diamond U A).query x ω).2 1
        (maskQueryCoord s) = ω s + cubeMono s.val x := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · simp only [maskedScheme, ite_true, Equiv.symm_apply_apply]
  · simp only [maskedScheme, ite_eq_right hne, Equiv.symm_apply_apply, Pi.add_apply, targetMonomials]

private theorem maskedScheme_answer (db : DB) (b : Fin 2)
    (q : MaskQuery X e k → F2) (a : MaskAnswer X O e T) :
    (maskedScheme (e := e) (k := k) (T := T) task H hD diamond U A).answer b db
      (fun i => q (maskQueryCoord.symm i)) (maskAnswerCoord a) =
        maskedAnswer task H hD diamond U A db q a := by
  simp only [maskedScheme, Equiv.symm_apply_apply]

private theorem maskedScheme_answersLinearIn :
    (maskedScheme (e := e) (k := k) (T := T) task H hD diamond U A).AnswersLinearIn task.arrays := by
  intro b q
  let L := maskedAnswerLinear (T := T) task H hD diamond U A (fun u => q (maskQueryCoord u))
  exact ⟨LinearMap.pi fun j => (LinearMap.proj (maskAnswerCoord.symm j)).comp L, fun db => rfl⟩

private theorem maskedScheme_query_bijective (x : X → F2) (b : Fin 2) :
    Function.Bijective (fun ω => ((maskedScheme (e := e) (k := k) (T := T) task H hD diamond U A).query x ω).2 b) := by
  let coord := Equiv.arrowCongr (maskQueryCoord (X := X) (e := e) (k := k)) (Equiv.refl F2)
  by_cases hb : b = 0
  · simp only [maskedScheme, ite_eq_left hb]
    exact coord.bijective
  · simp only [maskedScheme, ite_eq_right hb]
    exact ((Equiv.addRight (targetMonomials e k x)).trans coord).bijective

end MaskScheme

private theorem card_filter_eq_one_of_bijective {α β : Type} [Fintype α] (f : α → β)
    (hf : Function.Bijective f) (x : β) [DecidablePred (fun a => f a = x)] :
    (univ.filter fun a => f a = x).card = 1 := by
  obtain ⟨a, ha⟩ := hf.surjective x
  rw [Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hb => hf.injective (hb.trans ha.symm), fun hb => hb ▸ ha⟩

private theorem tPrivate_one_of_query_bijective {DB Target Value : Type} (P : Scheme DB Target Value 2)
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

/-- Reindex a bounded monomial set by an enumeration of the target coordinates. -/
theorem card_maskCoordinate_le
    (hCapped : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k)
    {X : Type} [Fintype X] [DecidableEq X] (e cap : ℕ) :
    Fintype.card (MaskCoordinate X e cap) ≤ (1 + Fintype.card X) ^ (e * cap) := by
  classical
  let index := (Fintype.equivFin X).toEmbedding
  let encode (s : MaskCoordinate X e cap) :
      cappedDictionary (X := Fin (Fintype.card X)) (e * cap) :=
    ⟨s.val.map index, mem_filter.mpr ⟨mem_univ _, by simpa only [Finset.card_map] using s.property⟩⟩
  have hinj : Function.Injective encode := fun s t h =>
    Subtype.ext (Finset.map_injective index (congrArg Subtype.val h))
  have hcard := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe] at hcard
  exact hcard.trans (by simpa only [Nat.add_comm] using hCapped (Fintype.card X) (e * cap))

open Classical in
/-- The shared mask construction, with both table-coordinate lengths and exact algorithms. -/
theorem joint_mask
    (hCapped : ∀ w k : ℕ, (cappedDictionary (X := Fin w) k).card ≤ (w + 1) ^ k) :
    Statements.lem_joint_mask := by
  intro DB Alphabet X I O _ _ _ _ _ _ _ e _ _ _ D w k T hD diamond H hH hU hA
    N R U A Query Answer task hDegree
  let P := maskedScheme (e := e) (k := k) (T := T) task H hD diamond U A
  let answer := maskedAnswer (e := e) (k := k) (T := T) task H hD diamond U A
  have hQuery := maskedScheme_query_bijective (e := e) (k := k) (T := T) task H hD diamond U A
  have hAnswer := isMaskedAnswer (e := e) (k := k) (T := T) task H hD diamond U A
  refine ⟨P, Equiv.refl _, fun _ => maskQueryCoord, fun _ => maskAnswerCoord, answer,
    ?_, tPrivate_one_of_query_bijective P hQuery, ?_,
    maskedScheme_answersLinearIn task H hD diamond U A, ?_,
    maskedScheme_query task H hD diamond U A, hAnswer,
    maskedScheme_answer task H hD diamond U A, fun _ _ _ _ => rfl⟩
  · intro db x mask
    funext o
    change (∑ s : MaskCoordinate X e T, cubeMono s.val x *
      (P.answer 0 db ((P.query x mask).2 0) (maskAnswerCoord (o, s)) +
        P.answer 1 db ((P.query x mask).2 1) (maskAnswerCoord (o, s)))) = _
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [P, maskedScheme, ite_true, ite_eq_right hne, Equiv.symm_apply_apply]
    exact maskedReconstruction_correct task hDegree H hH hU hA hD diamond hAnswer db mask x o
  · intro b x q
    rw [card_filter_eq_one_of_bijective _ (hQuery x b), mul_one]
    exact Fintype.card_congr
      (Equiv.arrowCongr (maskQueryCoord (X := X) (e := e) (k := k)).symm (Equiv.refl F2))
  · intro b
    constructor
    · exact card_maskCoordinate_le hCapped e k
    · change Fintype.card (O × MaskCoordinate X e T) ≤ R * (1 + N) ^ (e * T)
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul_left R (card_maskCoordinate_le hCapped e T)

end DesignPIR.Lib.TreeParts
