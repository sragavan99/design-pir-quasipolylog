import DesignPIR.Statements.Tower
import DesignPIR.Statements.DesignsMore
import DesignPIR.Lib.Compilers.Common
import DesignPIR.Lib.DesignToPir.Shift

/-! The explicit two-server scheme of a Lagrange design and the properties forced by its shape. -/

namespace DesignPIR.Lib.RTower

open Finset

private abbrev Query (j : ℕ) := TableCoordinate F2 (lagrangeQueryDictionary j)
private abbrev Answer (j : ℕ) := TableCoordinate F2 (lagrangeAnswerDictionary j)

/-- The two queries are the seed table and its translate by the target's point selector.
The database is extended by zeros along the supplied record encoding. -/
noncomputable def lagrangeScheme {n j : ℕ}
    (choices : LagrangeFieldChoices) (encode : Fin n ↪ Bits (lagrangeWidth j)) :
    PIRScheme n 2 where
  Seed := Query j → F2
  State := Fin n
  qlen _ := Fintype.card (Query j)
  alen _ := Fintype.card (Answer j)
  query i Y := (i, fun b k =>
    let c := (Fintype.equivFin (Query j)).symm k
    Y c + if b = 0 then 0 else selectorVector (pointSelectors (encode i)) c)
  answer _ db q k :=
    designAnswer (lagrangeTowerWith choices j)
      (fun z => ∑ i : Fin n, if encode i = z then db i else 0)
      (fun c => q (Fintype.equivFin (Query j) c))
      ((Fintype.equivFin (Answer j)).symm k)
  reconstruct i x :=
    ∑ b : Fin 2, ∑ c : Answer j,
      x b (Fintype.equivFin (Answer j) c) * selectorVector (pointSelectors (encode i)) c

/-- The explicit construction satisfies the required table identities. -/
theorem is_lagrange_scheme {n j : ℕ}
    (choices : LagrangeFieldChoices) (encode : Fin n ↪ Bits (lagrangeWidth j)) :
    IsLagrangePIRSchemeWith choices j (lagrangeScheme choices encode) := by
  refine ⟨encode, Equiv.refl _, fun _ => Fintype.equivFin (Query j),
    fun _ => Fintype.equivFin (Answer j), ?_, ?_, fun _ _ _ => rfl⟩
  · intro i (ω : Query j → F2) b c
    let e := Fintype.equivFin (Query j)
    change ω (e.symm (e c)) +
      (if b = 0 then 0 else selectorVector (pointSelectors (encode i)) (e.symm (e c))) =
      ω c + if b = 0 then 0 else selectorVector (pointSelectors (encode i)) c
    rw [Equiv.symm_apply_apply]
  · intro b db (q : Bits (Fintype.card (Query j))) c
    let e := Fintype.equivFin (Answer j)
    let ξ : Bits (lagrangeWidth j) → F2 :=
      fun z => ∑ i : Fin n, if encode i = z then db i else 0
    let Y : Query j → F2 := fun c' => q (Fintype.equivFin (Query j) c')
    change designAnswer (lagrangeTowerWith choices j) ξ Y (e.symm (e c)) =
      designAnswer (lagrangeTowerWith choices j) ξ Y c
    rw [Equiv.symm_apply_apply]

private theorem table_lengths {n j : ℕ} {choices : LagrangeFieldChoices}
    (P : PIRScheme n 2) (h : IsLagrangePIRSchemeWith choices j P) :
    ∀ b : Fin 2, P.qlen b = cost 2 (lagrangeQueryDictionary j) ∧
      P.alen b = cost 2 (lagrangeAnswerDictionary j) := by
  obtain ⟨_, _, queryCoord, answerCoord, _, _, _⟩ := h
  intro b
  constructor
  · rw [← DesignToPir.card_coordinate, Fintype.card_congr (queryCoord b), Fintype.card_fin]
  · rw [← DesignToPir.card_coordinate, Fintype.card_congr (answerCoord b), Fintype.card_fin]

private theorem tPrivate_of_is_lagrange_scheme {n j : ℕ}
    {choices : LagrangeFieldChoices} (P : PIRScheme n 2)
    (h : IsLagrangePIRSchemeWith choices j P) : P.TPrivate 1 := by
  obtain ⟨encode, seedTables, queryCoord, _, hq, _, _⟩ := h
  apply Compilers.tPrivate_one_of_seed_equiv
  intro b i i'
  let δ (i : Fin n) (c : Query j) : F2 :=
    if b = 0 then 0 else selectorVector (pointSelectors (encode i)) c
  let d := δ i - δ i'
  let g : P.Seed ≃ P.Seed := (seedTables.trans (Equiv.addRight d)).trans seedTables.symm
  refine ⟨g, ?_⟩
  intro ω
  have hg : seedTables (g ω) = seedTables ω + d := by simp [g]
  funext k
  obtain ⟨c, rfl⟩ := (queryCoord b).surjective k
  rw [hq, hq, hg]
  change seedTables ω c + δ i c = (seedTables ω + (δ i - δ i')) c + δ i' c
  simp only [Pi.add_apply, Pi.sub_apply, add_assoc, sub_add_cancel]

private theorem correct_of_is_lagrange_scheme (hShift : Statements.lem_shift_identity)
    (hTower : Statements.lem_tower) {n j : ℕ} {choices : LagrangeFieldChoices}
    (P : PIRScheme n 2)
    (h : IsLagrangePIRSchemeWith choices j P) : P.Correct (pirTask n) := by
  obtain ⟨encode, seedTables, queryCoord, answerCoord, hq, ha, hr⟩ := h
  obtain ⟨hDesign, hQ, hA, _, _, _⟩ := hTower choices j
  have hU : (lagrangeTowerWith choices j).querySets ⊆ lagrangeQueryDictionary j := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, hQ u hu⟩
  have hB : (lagrangeTowerWith choices j).answerSets ⊆ lagrangeAnswerDictionary j := by
    intro a ha'
    exact mem_filter.mpr ⟨mem_univ _, hA a ha'⟩
  intro x i ω
  change _ = x i
  let ξ : Bits (lagrangeWidth j) → F2 := fun z => ∑ i' : Fin n, if encode i' = z then x i' else 0
  have hshift := (hShift (lagrangeWidth j) (lagrangeTowerWith choices j) hDesign F2
    (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) hU hB ξ (seedTables ω) 1).2
    (encode i)
  rw [hr]
  simp only [ha]
  have hY : ∀ b : Fin 2, (fun u => (P.query i ω).2 b (queryCoord b u)) =
      seedTables ω + if b = 0 then 0 else selectorVector (pointSelectors (encode i)) := by
    intro b
    funext u
    rw [hq]
    split_ifs <;> simp
  simp only [hY, Fin.sum_univ_two]
  simp only [Fin.isValue, ite_true, add_zero, one_ne_zero, ite_false]
  have hξ : ξ (encode i) = x i := by
    simp only [ξ]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      simp [encode.injective.ne hne]
    · simp
  rw [one_mul, hξ] at hshift
  rw [← hshift]
  simp only [dotProduct, one_smul, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [add_comm]

/-- The query, answer, and reconstruction identities imply correctness, one-server privacy,
and the exact dictionary lengths for every choice of encoding and coordinate equivalences. -/
theorem properties_of_is_lagrange_scheme (hShift : Statements.lem_shift_identity)
    (hTower : Statements.lem_tower) {n j : ℕ} {choices : LagrangeFieldChoices}
    (P : PIRScheme n 2)
    (h : IsLagrangePIRSchemeWith choices j P) :
    P.Correct (pirTask n) ∧ P.TPrivate 1 ∧
      ∀ b : Fin 2, P.qlen b = cost 2 (lagrangeQueryDictionary j) ∧
        P.alen b = cost 2 (lagrangeAnswerDictionary j) :=
  ⟨correct_of_is_lagrange_scheme hShift hTower P h, tPrivate_of_is_lagrange_scheme P h,
    table_lengths P h⟩

end DesignPIR.Lib.RTower
