import DesignPIR.Lib.TwoBuild.Client
import DesignPIR.Lib.DepirTwo.Assembly

/-! # The dense and padded storage branches of the two-server scheme -/

namespace DesignPIR.Lib.TwoBuild

open Finset

/-- Bit length of the dense table for all possible queries. -/
def denseLength (j : ℕ) : ℕ := 2 ^ Fintype.card (QueryCoord j) * Fintype.card (AnswerCoord j)

/-- Bit length of the padded tabulation. -/
def paddedLength (j jStar : ℕ) : ℕ :=
  tabulationPairBound j jStar 2 * 2 ^ (truncationBlocks j jStar * summaryLength jStar 2)

/-- Stored lengths follow the dense layout through the cutoff, and the padded layout above it. -/
def storedLength (j jStar : ℕ) : ℕ :=
  if j ≤ jStar then denseLength j else paddedLength j jStar

/-- The dense layout orders queries numerically and places each answer contiguously. -/
def denseAddress (j : ℕ) :
    Bits (Fintype.card (QueryCoord j)) × Fin (Fintype.card (AnswerCoord j)) ≃ Fin (denseLength j) :=
  (Equiv.prodCongr bitCode (Equiv.refl _)).trans finProdFinEquiv

/-- Numeric address in the dense answer table. -/
theorem denseAddress_val (j : ℕ) (q : Bits (Fintype.card (QueryCoord j)))
    (i : Fin (Fintype.card (AnswerCoord j))) :
    (denseAddress j (q, i)).val =
      i.val + Fintype.card (AnswerCoord j) * (bitCode q).val := rfl

/-- A shared stored representation and the query-dependent read algorithm for one server. -/
structure Storage (n : ℕ) where
  length : ℕ
  preprocess : Bits n → Bits length
  answer : Bits length → Bits (Fintype.card (QueryCoord (firstTreeStage n))) →
    Bits (Fintype.card (AnswerCoord (firstTreeStage n)))

/-- The client and both identical servers use the given representation. -/
noncomputable def storageScheme {n : ℕ} (storage : Storage n) : PreprocessedPIRScheme n 2 :=
  { slen := Fintype.card (QueryCoord (firstTreeStage n))
    dlen := fun _ => storage.length
    qlen := fun _ => Fintype.card (QueryCoord (firstTreeStage n))
    alen := fun _ => Fintype.card (AnswerCoord (firstTreeStage n))
    prep := fun _ => storage.preprocess
    query := clientQuery
    answer := fun _ => storage.answer
    reconstruct := fun i _ => clientReconstruct i }

/-- The small-stage table stores the answer to each query in numeric order. -/
noncomputable def denseStorage (n : ℕ) : Storage n where
  length := denseLength (firstTreeStage n)
  preprocess db i :=
    let (q, a) := (denseAddress (firstTreeStage n)).symm i
    directAnswer db q a
  answer stored q a := stored (denseAddress (firstTreeStage n) (q, a))

/-- The composed answer from the dense table is the direct answer. -/
theorem denseStorage_answer (n : ℕ) (db : Bits n)
    (q : Bits (Fintype.card (QueryCoord (firstTreeStage n)))) :
    (denseStorage n).answer ((denseStorage n).preprocess db) q = directAnswer db q := by
  funext i
  change directAnswer db ((denseAddress (firstTreeStage n)).symm
    (denseAddress (firstTreeStage n) (q, i))).1 ((denseAddress (firstTreeStage n)).symm
    (denseAddress (firstTreeStage n) (q, i))).2 = directAnswer db q i
  rw [Equiv.symm_apply_apply]

/-- The large-stage bit layout stores the tabulation and reads a bit at the summaries
of each pair. Each bit is added to the pair's one answer entry. -/
noncomputable def paddedStorage (n jStar : ℕ) {labels : TruncationLabels (firstTreeStage n) jStar}
    (S : BlockSummaryFamily F2 labels) (h : labels.Valid)
    (address : TabulationAddress F2 labels ↪ Fin (paddedLength (firstTreeStage n) jStar)) :
    Storage n where
  length := paddedLength (firstTreeStage n) jStar
  preprocess := DepirTwo.paddedTabulation S (record n) address
  answer stored q i :=
    ∑ p ∈ univ.filter (fun p => tabulationCoordinate h p = (answerCoord (firstTreeStage n)).symm i),
      stored (address (tabulationReadAddress S (fun c => q (queryCoord (firstTreeStage n) c)) p))

set_option maxHeartbeats 600000 in
/-- The padded branch satisfies the equations of the tabulation assembly. -/
noncomputable def paddedStorage_layout (n jStar : ℕ)
    {labels : TruncationLabels (firstTreeStage n) jStar}
    (S : BlockSummaryFamily F2 labels) (h : labels.Valid)
    (address : TabulationAddress F2 labels ↪ Fin (paddedLength (firstTreeStage n) jStar)) :
    DepirTwo.TabulatedSchemeLayout S h (storageScheme (paddedStorage n jStar S h address)) := by
  dsimp only [storageScheme, paddedStorage]
  refine {
    record := record n
    seedTables := Equiv.arrowCongr (TwoBuild.queryCoord (firstTreeStage n)).symm (Equiv.refl F2)
    queryCoord := fun _ => TwoBuild.queryCoord (firstTreeStage n)
    answerCoord := ?_
    address := fun _ => address
    query_eq := ?_
    prep_eq := fun _ => DepirTwo.paddedTabulation_apply_address S (record n) address
    answer_eq := ?_
    reconstruct_eq := ?_ }
  · intro b
    change AnswerCoord (firstTreeStage n) ≃ Fin (Fintype.card (AnswerCoord (firstTreeStage n)))
    exact TwoBuild.answerCoord (firstTreeStage n)
  · intro i ω b c
    change ω (TwoBuild.queryCoord (firstTreeStage n) c) + (if b = 0 then 0 else
      selectorVector (pointSelectors (record n i)) ((TwoBuild.queryCoord (firstTreeStage n)).symm (TwoBuild.queryCoord (firstTreeStage n) c))) =
      ω (TwoBuild.queryCoord (firstTreeStage n) c) + (if b = 0 then 0 else selectorVector (pointSelectors (record n i)) c)
    rw [Equiv.symm_apply_apply]
  · intro b stored q c
    change (∑ p ∈ univ.filter (fun p => tabulationCoordinate h p = (TwoBuild.answerCoord (firstTreeStage n)).symm (TwoBuild.answerCoord (firstTreeStage n) c)),
      stored (address (tabulationReadAddress S (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)) p))) = _
    rw [Equiv.symm_apply_apply]
  · intro i ω x
    rfl

/-- Work with either exact layout while retaining definitionally the same client. -/
noncomputable def schemeOf (n jStar : ℕ)
    (large : ∀ _ : jStar < firstTreeStage n, {s : Storage n // s.length = paddedLength (firstTreeStage n) jStar}) :
    PreprocessedPIRScheme n 2 :=
  storageScheme (if h : firstTreeStage n ≤ jStar then denseStorage n else (large (Nat.lt_of_not_ge h)).val)

theorem schemeOf_eq_dense (n jStar : ℕ) (h : firstTreeStage n ≤ jStar) (large) :
    schemeOf n jStar large = storageScheme (denseStorage n) := by
  simp only [schemeOf, dite_eq_left h]

theorem schemeOf_eq_padded (n jStar : ℕ) (h : jStar < firstTreeStage n) (large) :
    schemeOf n jStar large = storageScheme (large h).val := by
  simp only [schemeOf, dite_eq_right (Nat.not_le_of_gt h)]

theorem schemeOf_dlen (n jStar : ℕ) (large) (b : Fin 2) :
    (schemeOf n jStar large).dlen b = storedLength (firstTreeStage n) jStar := by
  by_cases h : firstTreeStage n ≤ jStar
  · rw [schemeOf_eq_dense _ _ h, storedLength, ite_eq_left h]
    rfl
  · rw [schemeOf_eq_padded _ _ (Nat.lt_of_not_ge h), storedLength, ite_eq_right h]
    exact (large (Nat.lt_of_not_ge h)).property

/-- Both servers receive the same stored string, with an identical length. -/
theorem schemeOf_common_storage (n jStar : ℕ) (large) :
    ∃ hlen : ∀ b, (schemeOf n jStar large).dlen b = (schemeOf n jStar large).dlen 0,
      ∀ b x, (schemeOf n jStar large).prep b x =
        (schemeOf n jStar large).prep 0 x ∘ Fin.cast (hlen b) := by
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Equality of composed answers identifies the composite PIR scheme definitionally
at all other fields. -/
theorem storageScheme_toPIRScheme {n : ℕ} (s : Storage n)
    (h : ∀ db q, s.answer (s.preprocess db) q = directAnswer db q) :
    (storageScheme s).toPIRScheme = (directScheme n).toPIRScheme := by
  have ha : (fun (_ : Fin 2) db q => s.answer (s.preprocess db) q) =
      fun (_ : Fin 2) db q => directAnswer db q := by
    funext b db q
    exact h db q
  unfold storageScheme PreprocessedPIRScheme.toPIRScheme directScheme
  dsimp only
  rw [ha]
  rfl

/-- Correct reading from the tabulation gives the composed answer of the Lagrange tower. -/
theorem paddedStorage_answer (tabulate : Legacy.Statements.lem_tabulated_answer) {n jStar : ℕ}
    (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n) {labels : TruncationLabels (firstTreeStage n) jStar}
    {data : TruncationData labels} (hData : data.Valid (stageProjection (firstTreeStage n)))
    {S : BlockSummaryFamily F2 labels} (hS : S.Valid data)
    (address : TabulationAddress F2 labels ↪ Fin (paddedLength (firstTreeStage n) jStar))
    (db : Bits n) (q : Bits (Fintype.card (QueryCoord (firstTreeStage n)))) :
    let s := paddedStorage n jStar S hData.labels_valid address
    s.answer (s.preprocess db) q = directAnswer db q := by
  intro s
  let j := firstTreeStage n
  funext i
  let c := (answerCoord j).symm i
  change (∑ p ∈ univ.filter (fun p => tabulationCoordinate hData.labels_valid p = c),
      DepirTwo.paddedTabulation S (record n) address db
        (address (tabulationReadAddress S (fun u => q (queryCoord j u)) p))) =
    designAnswer (lagrangeTower j) (DepirTwo.extendDatabase (record n) db) (fun u => q (queryCoord j u)) c
  simp_rw [DepirTwo.paddedTabulation_apply_address]
  exact ((tabulate j jStar hjStar hj F2 (by simp) labels data hData S hS
    (DepirTwo.extendDatabase (record n) db)).1 (fun u => q (queryCoord j u)) c).symm

end DesignPIR.Lib.TwoBuild
