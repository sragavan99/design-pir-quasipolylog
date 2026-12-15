import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.TwoBuild.Properties
import DesignPIR.Lib.RTimingFacts.TreeOrder
import DesignPIR.Lib.RTimingFacts.Truncation
import DesignPIR.Lib.RTimingFacts.TreeUniquenessSummaries
import DesignPIR.Lib.Legacy.Proofs.lem_block_summary
import DesignPIR.Lib.Legacy.Proofs.lem_tabulated_answer

/-! # Ordered coordinates and storage of the common two-server scheme -/

namespace DesignPIR.Lib.RTimingFacts

open Finset

private theorem tableCoord_binary_rank {w : ℕ} {U : Finset (Finset (Fin w))}
    (c : TableCoordinate F2 U) :
    (TwoBuild.tableCoord U TwoBuild.binaryLetter c).val = timingTableRank 2 ZMod.val c := by
  let letter : F2 ≃ Fin (Fintype.card F2) := TwoBuild.binaryLetter
  exact (timingTableRank_eq_tableCoord letter c).symm

/-- The query and answer ranks in size, colex and numerical word order. -/
noncomputable def timingLagrangeCoordinates (j : ℕ) :
    TimingLagrangeCoordinates j (fun _ => Fintype.card (TimingLagrangeQuery j))
      (fun _ => Fintype.card (TimingLagrangeAnswer j)) where
  query _ := TwoBuild.queryCoord j
  answer _ := TwoBuild.answerCoord j
  query_rank _ := tableCoord_binary_rank
  answer_rank _ := tableCoord_binary_rank

/-- Both database extensions use the low-first numbered records. -/
theorem twoExtendDatabase_eq {n : ℕ} (db : Bits n) :
    DepirTwo.extendDatabase (TwoBuild.record n) db = timingDatabaseArray (firstTreeStage n) db :=
  rfl

/-- The ordered answer is precisely the direct answer of the legacy two-server code. -/
theorem timingLagrangeCoordinates_designAnswer {n : ℕ} (b : Fin 2) (db : Bits n)
    (q : Bits (Fintype.card (TimingLagrangeQuery (firstTreeStage n)))) :
    (timingLagrangeCoordinates (firstTreeStage n)).designAnswer b db q =
      TwoBuild.directAnswer db q := rfl

/-- The underlying scheme is the direct Lagrange scheme at the first tree stage. -/
theorem commonTwoScheme_toPIRScheme (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    (commonTwoScheme n jStar hjStar).toPIRScheme = (TwoBuild.directScheme n).toPIRScheme := by
  unfold CommonPreprocessedPIRScheme.toPIRScheme
  rw [commonTwoScheme_toPreprocessedPIRScheme]
  exact TwoBuild.scheme_toPIRScheme Legacy.prop_truncation Legacy.lem_block_summary
    Legacy.lem_tabulated_answer n jStar hjStar

set_option maxHeartbeats 1000000 in
private theorem commonTwoStorageScheme_fitsScheme {n : ℕ} (s : TwoBuild.Storage n)
    (h : ∀ db q, s.answer (s.preprocess db) q = TwoBuild.directAnswer db q) :
    (timingLagrangeCoordinates (firstTreeStage n)).FitsScheme (commonTwoStorageScheme s).toPIRScheme := by
  let J := firstTreeStage n
  dsimp only [TimingLagrangeCoordinates.FitsScheme, commonTwoStorageScheme,
    CommonPreprocessedPIRScheme.toPIRScheme, CommonPreprocessedPIRScheme.toPreprocessedPIRScheme,
    PreprocessedPIRScheme.toPIRScheme]
  refine ⟨TwoBuild.record n, Equiv.arrowCongr (TwoBuild.queryCoord J).symm (Equiv.refl F2),
    fun _ => rfl, ?_, ?_, fun _ _ _ => rfl⟩
  · intro i ω b c
    change ω (TwoBuild.queryCoord J c) +
      (if b = 0 then 0 else selectorVector (pointSelectors (TwoBuild.record n i))
        ((TwoBuild.queryCoord J).symm (TwoBuild.queryCoord J c))) =
      ω (TwoBuild.queryCoord J c) +
        (if b = 0 then 0 else selectorVector (pointSelectors (TwoBuild.record n i)) c)
    rw [Equiv.symm_apply_apply]
  · intro b db q
    change s.answer (s.preprocess db) q = TwoBuild.directAnswer db q
    exact h db q

set_option maxHeartbeats 1000000 in
/-- The literal query and reconstruction formulas hold for the common scheme. -/
theorem commonTwoScheme_fitsScheme (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    (timingLagrangeCoordinates (firstTreeStage n)).FitsScheme
      (commonTwoScheme n jStar hjStar).toPIRScheme := by
  unfold commonTwoScheme
  apply commonTwoStorageScheme_fitsScheme
  let agrees (s : TwoBuild.Storage n) :=
    ∀ db q, s.answer (s.preprocess db) q = TwoBuild.directAnswer db q
  change agrees _
  by_cases h : firstTreeStage n ≤ jStar
  · rw [dite_eq_left h]
    exact TwoBuild.denseStorage_answer n
  · rw [dite_eq_right h]
    have hj := Nat.lt_of_not_ge h
    let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hj
    exact TwoBuild.paddedStorage_answer Legacy.lem_tabulated_answer hjStar hj T.dataValid
      (TwoBuild.summaries_valid Legacy.lem_block_summary hjStar hj T)
      (TwoBuild.canonicalAddress hjStar hj T)

/-- The packed seed is itself the first query. -/
theorem commonTwoScheme_seed (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    (commonTwoScheme n jStar hjStar).HasCanonicalLagrangeSeed := by
  refine ⟨rfl, fun i ω => ?_⟩
  funext k
  change ω k + (if (0 : Fin 2) = 0 then 0 else _) = ω k
  rw [ite_eq_left rfl, add_zero]

set_option maxHeartbeats 1500000 in
/-- The dense branch places every answer immediately after the preceding query's answer. -/
theorem commonTwoDense_storesAllAnswers (n : ℕ) (b : Fin 2) :
    let P := commonTwoStorageScheme (TwoBuild.denseStorage n)
    (⟨P.dlen, P.qlen b, P.alen b, P.prep, P.answer b⟩ :
      DepirStoredServer (Bits n)).StoresAllAnswers
        ((timingLagrangeCoordinates (firstTreeStage n)).designAnswer b) := by
  let J := firstTreeStage n
  dsimp only [DepirStoredServer.StoresAllAnswers, commonTwoStorageScheme, TwoBuild.denseStorage]
  refine ⟨rfl, TwoBuild.denseAddress J, ?_, ?_, fun _ _ _ => rfl⟩
  · intro q a
    change (TwoBuild.denseAddress J (q, a)).val =
      timingBitValue q * Fintype.card (TwoBuild.AnswerCoord J) + a.val
    rw [TwoBuild.denseAddress_val, TwoBuild.bitCode_val, timingBitValue]
    ac_rfl
  · intro db q a
    change TwoBuild.directAnswer db ((TwoBuild.denseAddress J).symm
      (TwoBuild.denseAddress J (q, a))).1 ((TwoBuild.denseAddress J).symm
        (TwoBuild.denseAddress J (q, a))).2 = TwoBuild.directAnswer db q a
    rw [Equiv.symm_apply_apply]

private noncomputable def twoTimingTruncationOf {j jStar : ℕ} (T : TwoBuild.Truncation j jStar) :
    TimingTruncation j jStar :=
  ⟨⟨T.labels, T.data, T.dataValid, T.construction, T.valid, T.matchesData⟩,
    T.construction, T.valid, timingNodeChoice_eq ▸ T.usesNodes, T.matchesData⟩

/-- The certified timing witness uses the same numbered traces as the two-server routines. -/
noncomputable def twoTimingTruncation {j jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < j) :
    TimingTruncation j jStar :=
  twoTimingTruncationOf (TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hj)

set_option maxHeartbeats 1600000 in
private theorem timingTabulationAddress_val {j jStar : ℕ} (stage : TimingTruncation j jStar)
    (hjStar : 1 ≤ jStar) (hpath : Function.Injective (Summaries.pathCode stage.trace))
    (a : TabulationAddress F2 stage.truncation.labels) :
    let pair := TwoBuild.pairAddress stage.trace hjStar stage.truncation.valid.labels_valid
      hpath 1 TwoBuild.binaryLetter.toEmbedding
    (TwoBuild.tabulationAddress 1 pair a).val =
      timingTabulationIndex (timingPairValue stage 2 ZMod.val a.1) a.2 := by
  let pair := TwoBuild.pairAddress stage.trace hjStar stage.truncation.valid.labels_valid
    hpath 1 TwoBuild.binaryLetter.toEmbedding
  let width := 2 ^ (truncationBlocks j jStar * summaryLength jStar 2)
  let offset := (TwoBuild.summaryTupleCode _ _ a.2).val
  let component := timingPairValue stage 2 ZMod.val a.1
  have hPair : (pair a.1).val = component :=
    pairAddress_timingValue (m := 1) stage hjStar hpath TwoBuild.binaryLetter.toEmbedding a.1
  have hOffset : timingSummaryOffset a.2 = offset :=
    timingSummaryOffset_eq_summaryTupleCode a.2
  change offset + width * (pair a.1).val = component * width + timingSummaryOffset a.2
  calc
    _ = offset + width * component := congrArg (fun x => offset + width * x) hPair
    _ = component * width + offset := (Nat.add_comm _ _).trans
      (congrArg (· + offset) (Nat.mul_comm _ _))
    _ = _ := congrArg (component * width + ·) hOffset.symm

set_option maxHeartbeats 1600000 in
/-- Each pair selects a region and its terminal summaries fill the address from the high end. -/
private theorem twoCanonicalAddress_val {j jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < j)
    (T : TwoBuild.Truncation j jStar) (a : TabulationAddress F2 T.labels) :
    (TwoBuild.canonicalAddress hjStar hj T a).val =
      timingTabulationIndex (timingPairValue (twoTimingTruncationOf T) 2 ZMod.val a.1) a.2 :=
  timingTabulationAddress_val (twoTimingTruncationOf T) hjStar
    (Summaries.pathCode_injective T.construction hj T.usesNodes) a

/-- The padded-table equations with an explicit truncation witness. -/
def StoresCanonicalTwoTabulationAt {n j jStar : ℕ} (P : CommonPreprocessedPIRScheme n 2)
    (C : TimingLagrangeCoordinates j P.qlen P.alen) (stage : TimingTruncation j jStar) : Prop :=
  P.dlen = TwoBuild.paddedLength j jStar ∧
  ∃ (S : BlockSummaryFamily F2 stage.truncation.labels)
    (address : TabulationAddress F2 stage.truncation.labels ↪ Fin P.dlen),
    S.Valid stage.truncation.data ∧ S.UsesTimingLayout stage.truncation.data ZMod.val ∧
    (∀ a, (address a).val = timingTabulationIndex (timingPairValue stage 2 ZMod.val a.1) a.2) ∧
    (∀ db a, P.prep db (address a) = tabulatedDatabase S (timingDatabaseArray j db) a) ∧
    (∀ db i, i ∉ Set.range address → P.prep db i = 0) ∧
    ∀ b stored q c, P.answer b stored q (C.answer b c) =
      ∑ p : TabulationPair F2 stage.truncation.labels,
        if tabulationCoordinate stage.truncation.valid.labels_valid p = c then
          stored (address (tabulationReadAddress S (fun u => q (C.query b u)) p))
        else 0

theorem storesCanonicalTwoTabulation_of_at {n j jStar : ℕ} {P : CommonPreprocessedPIRScheme n 2}
    {C : TimingLagrangeCoordinates j P.qlen P.alen} {stage : TimingTruncation j jStar}
    (h : StoresCanonicalTwoTabulationAt P C stage) :
    P.StoresCanonicalTwoTabulation (jStar := jStar) C := by
  obtain ⟨hLen, S, address, hValid, hLayout, hAddress, hPrep, hUnused, hAnswer⟩ := h
  exact ⟨hLen, stage, S, address, hValid, hLayout, hAddress, hPrep, hUnused, hAnswer⟩

set_option maxHeartbeats 1500000 in
/-- The padded branch stores the ordered tabulation, including zeroes at the unused addresses. -/
theorem commonTwoScheme_storesCanonicalTwoTabulationAt (n jStar : ℕ) (hjStar : 1 ≤ jStar)
    (hj : jStar < firstTreeStage n) :
    StoresCanonicalTwoTabulationAt (commonTwoScheme n jStar hjStar)
      (timingLagrangeCoordinates (firstTreeStage n)) (twoTimingTruncation hjStar hj) := by
  let J := firstTreeStage n
  let goal (s : TwoBuild.Storage n) := StoresCanonicalTwoTabulationAt
    (commonTwoStorageScheme s) (timingLagrangeCoordinates J) (twoTimingTruncation hjStar hj)
  unfold commonTwoScheme
  change goal _
  rw [dite_eq_right (Nat.not_le_of_gt hj)]
  dsimp only [goal, StoresCanonicalTwoTabulationAt, commonTwoStorageScheme,
    TwoBuild.canonicalPaddedStorage, TwoBuild.paddedStorage]
  let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hj
  let S := TwoBuild.summaries T
  let address := TwoBuild.canonicalAddress hjStar hj T
  refine ⟨rfl, S, address, TwoBuild.summaries_valid Legacy.lem_block_summary hjStar hj T,
    ?_, twoCanonicalAddress_val hjStar hj T, ?_, ?_, ?_⟩
  · exact summaryFamily_usesTimingLayout T.dataValid TwoBuild.binaryLetter (by simp)
  · intro db a
    exact DepirTwo.paddedTabulation_apply_address S (TwoBuild.record n) address db a
  · intro db i hUnused
    change DepirTwo.paddedTabulation S (TwoBuild.record n) address db i = 0
    exact dite_eq_right hUnused
  · classical
    intro b stored q c
    change (∑ p ∈ univ.filter (fun p =>
      tabulationCoordinate T.dataValid.labels_valid p =
        (TwoBuild.answerCoord J).symm (TwoBuild.answerCoord J c)),
      stored (address (tabulationReadAddress S (fun u => q (TwoBuild.queryCoord J u)) p))) = _
    rw [Equiv.symm_apply_apply, Finset.sum_filter]
    rfl


/-- Reindexing timing traces preserves the database bit at each pair and summary tuple. -/
theorem timingTabulatedDatabase_agreement {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    [DecidableEq Alphabet] {j jStar : ℕ} {stage stage' : TimingTruncation j jStar}
    (agreement : TimingTruncationAgreement stage stage') {letter : Alphabet → ℕ}
    {S : BlockSummaryFamily Alphabet stage.truncation.labels}
    {S' : BlockSummaryFamily Alphabet stage'.truncation.labels}
    (hS : S.UsesTimingLayout stage.truncation.data letter)
    (hS' : S'.UsesTimingLayout stage'.truncation.data letter)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (a : TabulationAddress Alphabet stage.truncation.labels) :
    tabulatedDatabase S ξ a = tabulatedDatabase S' ξ (agreement.pair Alphabet a.1, a.2) := by
  let p := a.1
  let p' := agreement.pair Alphabet p
  have hPathWord : (⟨stage.truncation.labels.path p.1, p.2⟩ :
      (path : TruncationPath j jStar) × (path.sharedPositions → Alphabet)) =
      ⟨stage'.truncation.labels.path p'.1, p'.2⟩ := by
    apply Sigma.ext (agreement.path p.1)
    change HEq p.2 (transportSharedWord (agreement.path p.1) p.2)
    exact (cast_heq _ _).symm
  have hSummary : S p = S' p' := funext (timingSummary_agreement agreement hS hS' p)
  let eval (word : (path : TruncationPath j jStar) × (path.sharedPositions → Alphabet))
      (summary : Fin (truncationBlocks j jStar) → BlockSummary Alphabet (Fin (lagrangeWidth jStar))
        (lagrangeQueryDictionary j) (summaryLength jStar (Fintype.card Alphabet))) :=
    ∑ z ∈ univ.filter (fun z : Fin (lagrangeWidth j) → Alphabet =>
      (fun i : word.1.sharedPositions => z i) = word.2),
        ξ z * ∏ ν, (summary ν).evaluate (a.2 ν) (z ∘ word.1.terminalEmbedding ν)
  change eval ⟨stage.truncation.labels.path p.1, p.2⟩ (S p) =
    eval ⟨stage'.truncation.labels.path p'.1, p'.2⟩ (S' p')
  rw [hPathWord, hSummary]

set_option maxHeartbeats 1500000 in
/-- The padded-table equations hold for every enumeration of the fixed timing traces. -/
theorem storesCanonicalTwoTabulationAt_transport {n j jStar : ℕ}
    (hjStar : 1 ≤ jStar) (hj : jStar < j)
    {P : CommonPreprocessedPIRScheme n 2} {C : TimingLagrangeCoordinates j P.qlen P.alen}
    {stage stage' : TimingTruncation j jStar}
    (h : StoresCanonicalTwoTabulationAt P C stage) :
    StoresCanonicalTwoTabulationAt P C stage' := by
  classical
  obtain ⟨hLen, S, address, _, hLayout, hAddress, hPrep, hUnused, hAnswer⟩ := h
  let agreement := timingTruncation_agreement stage stage'
  let pair := agreement.pair F2
  let addr : TabulationAddress F2 stage.truncation.labels ≃
      TabulationAddress F2 stage'.truncation.labels := Equiv.prodCongr pair (Equiv.refl _)
  let address' := addr.symm.toEmbedding.trans address
  have hAddr (a : TabulationAddress F2 stage.truncation.labels) : address a = address' (addr a) :=
    (congrArg address (addr.symm_apply_apply a)).symm
  let layout := TwoBuild.binarySummaryLayout jStar
  let S' : BlockSummaryFamily F2 stage'.truncation.labels :=
    Block.summaryFamily stage'.truncation.data layout
  have hLayout' : S'.UsesTimingLayout stage'.truncation.data ZMod.val :=
    summaryFamily_usesTimingLayout stage'.truncation.valid TwoBuild.binaryLetter (by simp)
  have hValid' : S'.Valid stage'.truncation.data :=
    (Legacy.lem_block_summary j jStar hjStar hj F2 (by simp) stage'.truncation.labels
      stage'.truncation.data stage'.truncation.valid).2 S'
        (Block.summaryFamily_hasEntryLayout stage'.truncation.valid layout)
  refine ⟨hLen, S', address', hValid', hLayout', ?_, ?_, ?_, ?_⟩
  · intro a'
    obtain ⟨a, rfl⟩ := addr.surjective a'
    calc
      _ = (address a).val := congrArg Fin.val (hAddr a).symm
      _ = _ := (hAddress a).trans
        (congrArg (fun k => timingTabulationIndex k a.2) (agreement.pairValue 2 ZMod.val a.1))
  · intro db a'
    obtain ⟨a, rfl⟩ := addr.surjective a'
    exact (congrArg (P.prep db) (hAddr a).symm).trans ((hPrep db a).trans
      (timingTabulatedDatabase_agreement agreement hLayout hLayout' (timingDatabaseArray j db) a))
  · intro db i hi
    apply hUnused db i
    rintro ⟨a, rfl⟩
    exact hi ⟨addr a, (hAddr a).symm⟩
  · intro b stored q c
    let Y := fun u => q (C.query b u)
    have hRead (p : TabulationPair F2 stage.truncation.labels) :
        address (tabulationReadAddress S Y p) = address' (tabulationReadAddress S' Y (pair p)) := by
      have hSummaryAddr : addr (tabulationReadAddress S Y p) =
          tabulationReadAddress S' Y (pair p) := by
        change (pair p, fun ν => (S p ν).summarize Y) = (pair p, fun ν => (S' (pair p) ν).summarize Y)
        rw [funext (timingSummary_agreement agreement hLayout hLayout' p)]
      exact (hAddr (tabulationReadAddress S Y p)).trans (congrArg address' hSummaryAddr)
    rw [hAnswer b stored q c, ← pair.sum_comp]
    apply sum_congr rfl
    intro p _
    rw [agreement.pairCoordinate p, hRead p]

set_option maxHeartbeats 1500000 in
/-- The common padded string realizes the timing witness shared with the canonical tree. -/
theorem commonTwoScheme_storesCanonicalTwoTabulationAt_timingTruncation
    (n jStar : ℕ) (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n) :
    StoresCanonicalTwoTabulationAt (commonTwoScheme n jStar hjStar)
      (timingLagrangeCoordinates (firstTreeStage n)) (timingTruncation hjStar hj) :=
  storesCanonicalTwoTabulationAt_transport hjStar hj (stage' := timingTruncation hjStar hj)
    (commonTwoScheme_storesCanonicalTwoTabulationAt n jStar hjStar hj)

set_option maxHeartbeats 1000000 in
/-- The common scheme follows the required storage branch and the same ordered client in both cases. -/
theorem commonTwoScheme_followsCanonicalTwo {n jStar : ℕ} {ε : ℝ}
    (hLeast : IsLeast (twoTimingStages ε) jStar) :
    (commonTwoScheme n jStar hLeast.1.1).FollowsCanonicalTwo ε := by
  refine ⟨jStar, timingLagrangeCoordinates (firstTreeStage n), hLeast,
    commonTwoScheme_fitsScheme n jStar hLeast.1.1, commonTwoScheme_seed n jStar hLeast.1.1, ?_⟩
  split
  · rename_i h
    let goal (s : TwoBuild.Storage n) :=
      let P := commonTwoStorageScheme s
      ∀ b, (⟨P.dlen, P.qlen b, P.alen b, P.prep, P.answer b⟩ :
        DepirStoredServer (Bits n)).StoresAllAnswers
          ((timingLagrangeCoordinates (firstTreeStage n)).designAnswer b)
    unfold commonTwoScheme
    change goal _
    rw [dite_eq_left h]
    exact commonTwoDense_storesAllAnswers n
  · rename_i h
    exact storesCanonicalTwoTabulation_of_at
      (commonTwoScheme_storesCanonicalTwoTabulationAt_timingTruncation
        n jStar hLeast.1.1 (Nat.lt_of_not_ge h))

/-- The ordered client and composed answers also satisfy the Lagrange scheme's unranked predicate. -/
theorem isLagrangePIRScheme_of_followsCanonicalTwo {n : ℕ} {ε : ℝ}
    {P : CommonPreprocessedPIRScheme n 2} (h : P.FollowsCanonicalTwo ε) :
    IsLagrangePIRScheme (firstTreeStage n) P.toPIRScheme := by
  obtain ⟨_, C, _, hFits, _, _⟩ := h
  obtain ⟨record, seedTables, hRecord, hQuery, hAnswer, hReconstruct⟩ := hFits
  refine ⟨record, seedTables, C.query, C.answer, hQuery, ?_, hReconstruct⟩
  intro b db q c
  rw [hAnswer b db q]
  change designAnswer (lagrangeTower (firstTreeStage n)) (timingDatabaseArray _ db)
    (fun u => q (C.query b u)) ((C.answer b).symm (C.answer b c)) = _
  have hDatabase : timingDatabaseArray (firstTreeStage n) db = fun z =>
      ∑ i : Fin n, if record i = z then db i else 0 := by
    funext z
    change (∑ i : Fin n, if timingRecord _ i.val = z then db i else 0) = _
    simp only [hRecord]
  rw [Equiv.symm_apply_apply, hDatabase]
  rfl

end DesignPIR.Lib.RTimingFacts
