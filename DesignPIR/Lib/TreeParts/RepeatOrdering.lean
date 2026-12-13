import DesignPIR.Defs.DepirTree
import DesignPIR.Lib.BooleanCube.Designs

/-! Repetition in colexicographic order and the induced product-task arrays. -/

namespace DesignPIR.Lib.TreeParts

open Finset

private theorem prod_repeatEntries {α β : Type} [DecidableEq α] (S : Finset α) {d : ℕ}
    (e : Fin S.card ≃ S) (hS : S.Nonempty) (hd : S.card ≤ d) (y : α → F2)
    (entries : Fin S.card → β) (value : β → F2) (hvalue : ∀ i, value (entries i) = y (e i)) :
    (∏ i : Fin d, value (repeatEntries entries (Finset.card_pos.mpr hS) hd i)) =
      cubeMono S y := by
  let first := y (e ⟨0, Finset.card_pos.mpr hS⟩)
  have hprod :
      (∏ i : Fin d, value (repeatEntries entries (Finset.card_pos.mpr hS) hd i)) =
      (∏ i : Fin S.card, y (e i)) * first ^ (d - S.card) := by
    rw [← Fintype.prod_equiv (Fin.castOrderIso (Nat.add_sub_of_le hd)).toEquiv
      (fun i => value (repeatEntries entries (Finset.card_pos.mpr hS) hd
        (Fin.cast (Nat.add_sub_of_le hd) i))) _ (fun _ => rfl)]
    rw [Fin.prod_univ_add]
    simp [repeatEntries, hvalue, first]
  rw [hprod]
  have hbase : (∏ i : Fin S.card, y (e i)) = cubeMono S y := by
    calc
      (∏ i : Fin S.card, y (e i)) = ∏ u : S, y u :=
        Fintype.prod_equiv e (fun i => y (e i)) (fun u => y u) (fun _ => rfl)
      _ = cubeMono S y := by rw [cubeMono, ← Finset.attach_eq_univ, Finset.prod_attach]
  rw [hbase]
  rcases BooleanCube.bit_eq_zero_or_one first with h | h
  · have hz : cubeMono S y = 0 :=
      Finset.prod_eq_zero (e ⟨0, Finset.card_pos.mpr hS⟩).property h
    simp [hz]
  · simp [h]

private noncomputable def colexEntryEquiv {w : ℕ} (S : Finset (Finset (Fin w))) : Fin S.card ≃ S :=
  let ordered := S.map (@toColex (Finset (Fin w))).toEmbedding
  (ordered.orderIsoOfFin (Finset.card_map _)).toEquiv.trans
    (S.equivMap (@toColex (Finset (Fin w))).toEmbedding).symm

private theorem coe_colexEntryEquiv {w : ℕ} (S : Finset (Finset (Fin w))) (i : Fin S.card) :
    (colexEntryEquiv S i : Finset (Fin w)) =
      ofColex ((S.map (@toColex (Finset (Fin w))).toEmbedding).orderEmbOfFin
        (Finset.card_map _) i) := by
  apply (@toColex (Finset (Fin w))).injective
  change ((S.equivMap (@toColex (Finset (Fin w))).toEmbedding
    (colexEntryEquiv S i)).val) = _
  let ordered := S.map (@toColex (Finset (Fin w))).toEmbedding
  let mapEquiv := S.equivMap (@toColex (Finset (Fin w))).toEmbedding
  exact congrArg Subtype.val (mapEquiv.apply_symm_apply (ordered.orderIsoOfFin (Finset.card_map _) i))

private noncomputable def colexTermOrder {w d : ℕ} (F : MLPoly (Fin w)) (U : Finset (Finset (Fin w)))
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (m : F.terms) : Fin d → U :=
  repeatEntries (fun i =>
    let u := colexEntryEquiv m.val.2 i
    ⟨u, hU (Finset.mem_biUnion.mpr ⟨m, m.property, u.property⟩)⟩)
    (Finset.card_pos.mpr (hne m m.property)) (hdeg m m.property)

private theorem repeatedEntryCoefficient_eq_sum {w d : ℕ}
    (F : MLPoly (Fin w)) (U : Finset (Finset (Fin w))) (hU : F.querySets ⊆ U)
    (hne : ∀ m ∈ F.terms, m.2.Nonempty) (hdeg : F.HasTableDegree d)
    (a : Finset (Fin w)) (W : Fin d → U) :
    repeatedEntryCoefficient F U hU hne hdeg a W =
      ∑ m : F.terms, if colexTermOrder F U hU hne hdeg m = W then
        (if a = m.val.1 then 1 else 0) else 0 := by
  classical
  unfold repeatedEntryCoefficient
  apply Finset.sum_congr rfl
  intro m _
  have hOrder :
      (fun i : Fin m.val.2.card =>
        ⟨ofColex ((m.val.2.map (@toColex (Finset (Fin w))).toEmbedding).orderEmbOfFin
          (Finset.card_map _) i),
            hU (Finset.mem_biUnion.mpr ⟨m, m.property, Finset.mem_map_equiv.mp
              ((m.val.2.map (@toColex (Finset (Fin w))).toEmbedding).orderEmbOfFin_mem
                (Finset.card_map _) i)⟩)⟩ : Fin m.val.2.card → U) =
      (fun i =>
        let u := colexEntryEquiv m.val.2 i
        ⟨u, hU (Finset.mem_biUnion.mpr ⟨m, m.property, u.property⟩)⟩) := by
    funext i
    apply Subtype.ext
    exact (coe_colexEntryEquiv _ _).symm
  dsimp only
  rw [hOrder]
  change (if m.val.1 = a ∧ colexTermOrder F U hU hne hdeg m = W then 1 else 0) = _
  by_cases ha : a = m.val.1 <;> by_cases hw : colexTermOrder F U hU hne hdeg m = W <;>
    simp [ha, hw, eq_comm]

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem answerCoefficient_eq_sum (F : MLPoly X) (a : Finset X)
    (y : Finset X → F2) :
    F.answerCoefficient a y =
      ∑ m : F.terms, if a = m.val.1 then cubeMono m.val.2 y else 0 := by
  classical
  have h (l : X → F2) : F l y =
      ∑ m ∈ F.terms, cubeMono m.1 l * cubeMono m.2 y :=
    congrFun (congrFun (BooleanCube.eq_sum_terms F) l) y
  simp only [MLPoly.answerCoefficient, cubeCoeff, h]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  apply sum_congr rfl
  intro m _
  change cubeCoeff (cubeMono m.val.1) a * cubeMono m.val.2 y = _
  rw [BooleanCube.cubeCoeff_cubeMono]
  split_ifs <;> simp

private theorem sum_grouped {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (key : α → β) (coeff : α → F2) (value : β → F2) :
    (∑ b, (∑ a, if key a = b then coeff a else 0) * value b) =
      ∑ a, coeff a * value (key a) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Grouping the terms of the coefficient by the repeated tuple gives the same evaluation. -/
theorem sum_repeatedEntryCoefficient {w d : ℕ}
    (F : MLPoly (Fin w)) (U : Finset (Finset (Fin w))) (hU : F.querySets ⊆ U)
    (hne : ∀ m ∈ F.terms, m.2.Nonempty) (hdeg : F.HasTableDegree d)
    (a : Finset (Fin w)) (y : Finset (Fin w) → F2) :
    (∑ W : Fin d → U, repeatedEntryCoefficient F U hU hne hdeg a W *
      ∏ i, y (W i)) = F.answerCoefficient a y := by
  classical
  rw [answerCoefficient_eq_sum]
  simp only [repeatedEntryCoefficient_eq_sum]
  rw [sum_grouped]
  apply Finset.sum_congr rfl
  intro m _
  have hprod :
      (∏ i, y (colexTermOrder F U hU hne hdeg m i)) = cubeMono m.val.2 y := by
    unfold colexTermOrder
    exact prod_repeatEntries m.val.2 (colexEntryEquiv m.val.2) (hne m m.property) (hdeg m m.property)
      y _ (fun u : U => y u) (fun _ => rfl)
  rw [hprod]
  split_ifs <;> simp

variable {w : ℕ}

variable {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]

/-- Restrict a record to the entries of its repeated tuple. -/
private def restrictWord {U : Finset (Finset (Fin w))} {d : ℕ}
    (z : Fin w → Alphabet) (W : Fin d → U) (i : Fin d) : TableCoordinate Alphabet U :=
  ⟨W i, fun p => z p⟩

/-- The new array for one answer coordinate, as a linear map of the full-width array. -/
noncomputable def repeatArray (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w))) {d : ℕ}
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (c : TableCoordinate Alphabet A) :
    ((Fin w → Alphabet) → F2) →ₗ[F2] ((Fin d → TableCoordinate Alphabet U) → F2) := by
  classical
  let records := univ.filter (fun z : Fin w → Alphabet =>
    (fun p : (c.1 : Finset (Fin w)) => z p) = c.2)
  let grouped : (Fin w → Alphabet) → (Fin d → TableCoordinate Alphabet U) → F2 :=
    fun z g => ∑ W : Fin d → U, if restrictWord z W = g then
      repeatedEntryCoefficient F U hU hne hdeg c.1 W else 0
  refine
    { toFun := fun ξ g => ∑ z ∈ records, ξ z * grouped z g
      map_add' := ?_
      map_smul' := ?_ }
  · intro ξ ψ
    ext g
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro s ξ
    ext g
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- lem:rep-ordering (2). A design answer is a product task on the table-coordinate
alphabet. Every selector is the parent query table. -/
theorem designAnswer_eq_product (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w))) {d : ℕ}
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (c : TableCoordinate Alphabet A)
    (ξ : (Fin w → Alphabet) → F2) (Y : TableCoordinate Alphabet U → F2) :
    designAnswer F ξ Y c =
      ∑ g : Fin d → TableCoordinate Alphabet U,
        repeatArray F U A hU hne hdeg c ξ g * ∏ i, tableSelector Y (g i) := by
  classical
  simp only [repeatArray, designAnswer, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [sum_grouped, ← sum_repeatedEntryCoefficient F U hU hne hdeg c.1 (tableRead Y z)]
  apply Finset.sum_congr rfl
  intro W _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [tableRead, (W i).property, dite_true, tableSelector, restrictWord]

end DesignPIR.Lib.TreeParts

