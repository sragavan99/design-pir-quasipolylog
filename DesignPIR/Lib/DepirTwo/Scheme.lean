import DesignPIR.Statements.BlockSummary
import DesignPIR.Lib.Legacy.Statements.BlockSummary
import DesignPIR.Lib.DepirTwo.XorCircuit

/-! # Tabulated two-server schemes of the Lagrange tower -/

namespace DesignPIR.Lib.DepirTwo

open Finset

/-- Zero-extend the database along its embedding into the record space of stage `j`. -/
def extendDatabase {n j : ℕ} (encode : Fin n ↪ Bits (lagrangeWidth j)) (db : Bits n)
    (z : Bits (lagrangeWidth j)) : F2 :=
  ∑ i : Fin n, if encode i = z then db i else 0

/-- The coordinates, storage addresses and defining equations of the tabulated scheme.
Every injection of the used addresses into storage is allowed. -/
structure TabulatedSchemeLayout {n j jStar : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily F2 labels) (h : labels.Valid) (P : PreprocessedPIRScheme n 2) where
  record : Fin n ↪ Bits (lagrangeWidth j)
  seedTables : Bits P.slen ≃ TableFamily F2 (lagrangeQueryDictionary j)
  queryCoord : (b : Fin 2) → TableCoordinate F2 (lagrangeQueryDictionary j) ≃ Fin (P.qlen b)
  answerCoord : (b : Fin 2) → TableCoordinate F2 (lagrangeAnswerDictionary j) ≃ Fin (P.alen b)
  address : (b : Fin 2) → TabulationAddress F2 labels ↪ Fin (P.dlen b)
  query_eq : ∀ i ω b c, P.query i ω b (queryCoord b c) = seedTables ω c +
    if b = 0 then 0 else selectorVector (pointSelectors (record i)) c
  prep_eq : ∀ b db r,
    P.prep b db (address b r) = tabulatedDatabase S (extendDatabase record db) r
  answer_eq : ∀ b stored q c, P.answer b stored q (answerCoord b c) =
    ∑ p ∈ univ.filter (fun p => tabulationCoordinate h p = c),
      stored (address b (tabulationReadAddress S (fun u => q (queryCoord b u)) p))
  reconstruct_eq : ∀ i ω (x : (b : Fin 2) → Bits (P.alen b)),
    P.reconstruct i ω x = ∑ b : Fin 2, ∑ c : TableCoordinate F2 (lagrangeAnswerDictionary j),
      x b (answerCoord b c) * selectorVector (pointSelectors (record i)) c

/-- A scheme with this layout has the original Lagrange tower's queries, answers and client
reconstruction. -/
theorem TabulatedSchemeLayout.isLagrangePIRScheme
    (tabulate : Legacy.Statements.lem_tabulated_answer)
    {n j jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < j)
    {labels : TruncationLabels j jStar} {data : TruncationData labels}
    (hData : data.Valid (stageProjection j)) {S : BlockSummaryFamily F2 labels}
    (hS : S.Valid data) {P : PreprocessedPIRScheme n 2}
    (layout : TabulatedSchemeLayout S hData.labels_valid P) :
    IsLagrangePIRScheme j P.toPIRScheme := by
  refine ⟨layout.record, layout.seedTables, layout.queryCoord, layout.answerCoord,
    layout.query_eq, ?_, layout.reconstruct_eq⟩
  intro b db q c
  change Bits (P.qlen b) at q
  change P.answer b (P.prep b db) q (layout.answerCoord b c) = _
  rw [layout.answer_eq]
  simp_rw [layout.prep_eq]
  exact ((tabulate j jStar hjStar hj F2 (by simp) labels data hData S hS
    (extendDatabase layout.record db)).1 (fun u => q (layout.queryCoord b u)) c).symm

/-- In the tabulated scheme, one probe and at most one gate per tabulation pair compute
the answer. -/
theorem TabulatedSchemeLayout.readsWithXor {n j jStar : ℕ}
    {labels : TruncationLabels j jStar} {S : BlockSummaryFamily F2 labels} {h : labels.Valid}
    {P : PreprocessedPIRScheme n 2} (layout : TabulatedSchemeLayout S h P) (b : Fin 2) :
    ReadsWithXor (P.prep b) (P.toPIRScheme.answer b)
      (Fintype.card (TabulationPair F2 labels)) (Fintype.card (TabulationPair F2 labels)) := by
  classical
  change ReadsWithXor (P.prep b) (fun x q => P.answer b (P.prep b x) q) _ _
  let e := Fintype.equivFin (TabulationPair F2 labels)
  let coord (i : Fin (Fintype.card (TabulationPair F2 labels))) :=
    layout.answerCoord b (tabulationCoordinate h (e.symm i))
  refine ⟨fun q i => layout.address b
    (tabulationReadAddress S (fun u => q (layout.queryCoord b u)) (e.symm i)),
    sumCircuit coord, ?_⟩
  intro db q
  change Bits (P.qlen b) at q
  funext k
  obtain ⟨c, rfl⟩ := (layout.answerCoord b).surjective k
  change P.answer b (P.prep b db) q (layout.answerCoord b c) = _
  rw [layout.answer_eq, sumCircuit_eval]
  simp only [sum_filter, coord, Equiv.apply_eq_iff_eq]
  exact (e.symm.sum_comp fun p =>
    if tabulationCoordinate h p = c then
      P.prep b db (layout.address b (tabulationReadAddress S (fun u => q (layout.queryCoord b u)) p))
    else 0).symm

/-- Store the real tabulation entries at their chosen addresses, padding the rest with zeros. -/
noncomputable def paddedTabulation {n j jStar d : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily F2 labels) (encode : Fin n ↪ Bits (lagrangeWidth j))
    (address : TabulationAddress F2 labels ↪ Fin d) (db : Bits n) : Bits d :=
  fun i => if hi : ∃ r, address r = i then
    tabulatedDatabase S (extendDatabase encode db) hi.choose
  else 0

/-- Reading a used slot in the padded storage gives the corresponding tabulated entry. -/
theorem paddedTabulation_apply_address {n j jStar d : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily F2 labels) (encode : Fin n ↪ Bits (lagrangeWidth j))
    (address : TabulationAddress F2 labels ↪ Fin d) (db : Bits n)
    (r : TabulationAddress F2 labels) :
    paddedTabulation S encode address db (address r) = tabulatedDatabase S (extendDatabase encode db) r := by
  let hr : ∃ r', address r' = address r := ⟨r, rfl⟩
  exact (dite_eq_left hr).trans (congrArg _ (address.injective hr.choose_spec))

/-- The preprocessed scheme of the tabulated Lagrange tower. Both servers
use the same query and answer coordinate orders and the same storage layout. -/
noncomputable def tabulatedScheme {n j jStar d : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily F2 labels) (h : labels.Valid)
    (encode : Fin n ↪ Bits (lagrangeWidth j)) (address : TabulationAddress F2 labels ↪ Fin d) :
    PreprocessedPIRScheme n 2 :=
  let q := Fintype.equivFin (TableCoordinate F2 (lagrangeQueryDictionary j))
  let a := Fintype.equivFin (TableCoordinate F2 (lagrangeAnswerDictionary j))
  { slen := Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary j))
    dlen := fun _ => d
    qlen := fun _ => Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary j))
    alen := fun _ => Fintype.card (TableCoordinate F2 (lagrangeAnswerDictionary j))
    prep := fun _ => paddedTabulation S encode address
    query := fun i ω b c => ω c + if b = 0 then 0
      else selectorVector (pointSelectors (encode i)) (q.symm c)
    answer := fun _ stored qu c =>
      ∑ p ∈ univ.filter (fun p => tabulationCoordinate h p = a.symm c),
        stored (address (tabulationReadAddress S (fun u => qu (q u)) p))
    reconstruct := fun i _ x => ∑ b : Fin 2, ∑ c : TableCoordinate F2 (lagrangeAnswerDictionary j),
      x b (a c) * selectorVector (pointSelectors (encode i)) c }

/-- The scheme constructed by `tabulatedScheme` obeys the tabulation equations. -/
noncomputable def tabulatedSchemeLayout {n j jStar d : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily F2 labels) (h : labels.Valid)
    (encode : Fin n ↪ Bits (lagrangeWidth j)) (address : TabulationAddress F2 labels ↪ Fin d) :
    TabulatedSchemeLayout S h (tabulatedScheme S h encode address) where
  record := encode
  seedTables := Equiv.arrowCongr (Fintype.equivFin _).symm (Equiv.refl F2)
  queryCoord _ := Fintype.equivFin _
  answerCoord _ := Fintype.equivFin _
  address _ := address
  query_eq := by
    intro i ω b c
    let qc := Fintype.equivFin (TableCoordinate F2 (lagrangeQueryDictionary j))
    change Bits (Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary j))) at ω
    change ω (qc c) + (if b = 0 then 0 else selectorVector (pointSelectors (encode i)) (qc.symm (qc c))) =
      ω (qc c) + (if b = 0 then 0 else selectorVector (pointSelectors (encode i)) c)
    rw [qc.symm_apply_apply]
  prep_eq := fun _ => paddedTabulation_apply_address S encode address
  answer_eq := by
    intro b stored q c
    change Bits d at stored
    change Bits (Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary j))) at q
    let ac := Fintype.equivFin (TableCoordinate F2 (lagrangeAnswerDictionary j))
    let qc := Fintype.equivFin (TableCoordinate F2 (lagrangeQueryDictionary j))
    change (∑ p ∈ univ.filter (fun p => tabulationCoordinate h p = ac.symm (ac c)),
      stored (address (tabulationReadAddress S (fun u => q (qc u)) p))) =
      ∑ p ∈ univ.filter (fun p => tabulationCoordinate h p = c),
        stored (address (tabulationReadAddress S (fun u => q (qc u)) p))
    rw [ac.symm_apply_apply]
  reconstruct_eq := by intros; rfl

end DesignPIR.Lib.DepirTwo
