import DesignPIR.Defs.TPrivate
import DesignPIR.Lib.BooleanCube.Designs

/-! The fixed-arity expansion of design answers used by the next level of a server tree. -/

namespace DesignPIR.Lib.TreeScheme

open Finset

variable {X : Type}

/-- Enumerate the members of a nonempty entry set, then repeat the first to reach arity d. -/
private noncomputable def repeatOrder {S : Finset (Finset X)} {d : ℕ}
    (hS : S.Nonempty) (hd : S.card ≤ d) (i : Fin d) : S :=
  Fin.addCases S.equivFin.symm
    (fun _ => S.equivFin.symm ⟨0, Finset.card_pos.mpr hS⟩)
    (Fin.cast (Nat.add_sub_of_le hd).symm i)

private theorem prod_repeatOrder {S : Finset (Finset X)} {d : ℕ}
    (hS : S.Nonempty) (hd : S.card ≤ d) (y : Finset X → F2) :
    (∏ i : Fin d, y (repeatOrder hS hd i)) = cubeMono S y := by
  let e := S.equivFin
  let first := y (e.symm ⟨0, Finset.card_pos.mpr hS⟩)
  have hprod :
      (∏ i : Fin d, y (repeatOrder hS hd i)) =
      (∏ i : Fin S.card, y (e.symm i)) * first ^ (d - S.card) := by
    rw [← Fintype.prod_equiv (Fin.castOrderIso (Nat.add_sub_of_le hd)).toEquiv
      (fun i => y (repeatOrder hS hd
        (Fin.cast (Nat.add_sub_of_le hd) i))) _ (fun _ => rfl)]
    rw [Fin.prod_univ_add]
    simp [repeatOrder, e, first]
  rw [hprod]
  have hbase : (∏ i : Fin S.card, y (e.symm i)) = cubeMono S y := by
    calc
      (∏ i : Fin S.card, y (e.symm i)) = ∏ u : S, y u :=
        Fintype.prod_equiv e.symm (fun i => y (e.symm i)) (fun u => y u) (fun _ => rfl)
      _ = cubeMono S y := by rw [cubeMono, ← Finset.attach_eq_univ, Finset.prod_attach]
  rw [hbase]
  rcases BooleanCube.bit_eq_zero_or_one first with h | h
  · have hz : cubeMono S y = 0 :=
      Finset.prod_eq_zero (e.symm ⟨0, Finset.card_pos.mpr hS⟩).property h
    simp [hz]
  · simp [h]

variable [Fintype X] [DecidableEq X]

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

/-- The entries of a term, ordered and padded to the level's prescribed arity. -/
private noncomputable def termOrder (F : MLPoly X) (U : Finset (Finset X)) {d : ℕ}
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (m : F.terms) (i : Fin d) : U :=
  let u := repeatOrder (hne m m.property) (hdeg m m.property) i
  ⟨u, hU (Finset.mem_biUnion.mpr ⟨m, m.property, u.property⟩)⟩

/-- The parity coefficient of the repeated entry tuple W at answer set a. -/
noncomputable def repeatCoefficient (F : MLPoly X) (U : Finset (Finset X)) {d : ℕ}
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (a : Finset X) (W : Fin d → U) : F2 := by
  classical
  exact ∑ m : F.terms, if termOrder F U hU hne hdeg m = W then
    (if a = m.val.1 then 1 else 0) else 0

/-- lem:rep-ordering (1). Grouping terms by their repeated entry tuples recovers each answer
coefficient on binary entries. -/
theorem sum_repeatCoefficient (F : MLPoly X) (U : Finset (Finset X)) {d : ℕ}
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (a : Finset X) (y : Finset X → F2) :
    (∑ W : Fin d → U, repeatCoefficient F U hU hne hdeg a W *
      ∏ i, y (W i)) = F.answerCoefficient a y := by
  classical
  rw [answerCoefficient_eq_sum]
  simp only [repeatCoefficient]
  rw [sum_grouped]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (∏ i, y (termOrder F U hU hne hdeg m i)) = cubeMono m.val.2 y
    from prod_repeatOrder (hne m m.property) (hdeg m m.property) y]
  split_ifs <;> simp

variable {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]

/-- Restrict a record to the entries of its repeated tuple. -/
private def restrictWord {U : Finset (Finset X)} {d : ℕ}
    (z : X → Alphabet) (W : Fin d → U) (i : Fin d) : TableCoordinate Alphabet U :=
  ⟨W i, fun p => z p⟩

/-- The new array for one answer coordinate, as a linear map of the full-width array. -/
noncomputable def repeatArray (F : MLPoly X) (U A : Finset (Finset X)) {d : ℕ}
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (c : TableCoordinate Alphabet A) :
    ((X → Alphabet) → F2) →ₗ[F2] ((Fin d → TableCoordinate Alphabet U) → F2) := by
  classical
  let records := univ.filter (fun z : X → Alphabet =>
    (fun p : (c.1 : Finset X) => z p) = c.2)
  let grouped : (X → Alphabet) → (Fin d → TableCoordinate Alphabet U) → F2 :=
    fun z g => ∑ W : Fin d → U, if restrictWord z W = g then
      repeatCoefficient F U hU hne hdeg c.1 W else 0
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
theorem designAnswer_eq_product (F : MLPoly X) (U A : Finset (Finset X)) {d : ℕ}
    (hU : F.querySets ⊆ U) (hne : ∀ m ∈ F.terms, m.2.Nonempty)
    (hdeg : F.HasTableDegree d) (c : TableCoordinate Alphabet A)
    (ξ : (X → Alphabet) → F2) (Y : TableCoordinate Alphabet U → F2) :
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
  rw [sum_grouped, ← sum_repeatCoefficient F U hU hne hdeg c.1 (tableRead Y z)]
  apply Finset.sum_congr rfl
  intro W _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [tableRead, (W i).property, dite_true, tableSelector, restrictWord]

end DesignPIR.Lib.TreeScheme
