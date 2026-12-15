import DesignPIR.Lib.RTimingFacts.TwoOrder

/-! # Agreement of ordered two-server schemes -/

namespace DesignPIR.Lib.RTimingFacts

theorem coordinates_query_length {j : ℕ} {q a : Fin 2 → ℕ}
    (C : TimingLagrangeCoordinates j q a) (b : Fin 2) :
    q b = Fintype.card (TimingLagrangeQuery j) := by
  simpa using (Fintype.card_congr (C.query b)).symm

theorem coordinates_answer_length {j : ℕ} {q a : Fin 2 → ℕ}
    (C : TimingLagrangeCoordinates j q a) (b : Fin 2) :
    a b = Fintype.card (TimingLagrangeAnswer j) := by
  simpa using (Fintype.card_congr (C.answer b)).symm

/-- The ordered coordinates are unique for given message lengths. -/
theorem coordinates_eq {j : ℕ} {q a : Fin 2 → ℕ}
    (C D : TimingLagrangeCoordinates j q a) : C = D := by
  obtain ⟨query, answer, hQuery, hAnswer⟩ := C
  obtain ⟨query', answer', hQuery', hAnswer'⟩ := D
  have h₁ : query = query' := funext fun b => Equiv.ext fun c =>
    Fin.ext ((hQuery b c).trans (hQuery' b c).symm)
  have h₂ : answer = answer' := funext fun b => Equiv.ext fun c =>
    Fin.ext ((hAnswer b c).trans (hAnswer' b c).symm)
  subst h₁ h₂
  rfl

instance {j : ℕ} {q a : Fin 2 → ℕ} : Subsingleton (TimingLagrangeCoordinates j q a) :=
  ⟨coordinates_eq⟩

private theorem commonToPIRScheme_query {n s : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (i : Fin n) (ω : Bits P.slen) : P.toPIRScheme.query i ω = ((i, ω), P.query i ω) := rfl

/-- The ordered two-server construction fixes the message and seed lengths. -/
theorem followsCanonicalTwo_lengths {n : ℕ} {ε : ℝ} {P : CommonPreprocessedPIRScheme n 2}
    (hP : P.FollowsCanonicalTwo ε) :
    P.qlen = (fun _ => Fintype.card (TimingLagrangeQuery (firstTreeStage n))) ∧
      P.alen = (fun _ => Fintype.card (TimingLagrangeAnswer (firstTreeStage n))) ∧
      P.slen = Fintype.card (TimingLagrangeQuery (firstTreeStage n)) := by
  obtain ⟨_, C, _, _, ⟨hs, _⟩, _⟩ := hP
  exact ⟨funext (coordinates_query_length C), funext (coordinates_answer_length C),
    hs ▸ coordinates_query_length C 0⟩

/-- Two schemes that follow the ordered two-server construction for the same `ε` are the
same PIR scheme: they have the same seed and message lengths, the same queries, the same
reconstruction and the same answers on every database. -/
theorem followsCanonicalTwo_toPIRScheme_eq {n : ℕ} {ε : ℝ} {P Q : CommonPreprocessedPIRScheme n 2}
    (hP : P.FollowsCanonicalTwo ε) (hQ : Q.FollowsCanonicalTwo ε) :
    P.toPIRScheme = Q.toPIRScheme := by
  obtain ⟨slen, dlen, qlen, alen, prep, query, answer, reconstruct⟩ := P
  obtain ⟨slen', dlen', qlen', alen', prep', query', answer', reconstruct'⟩ := Q
  obtain ⟨_, C, _, hFP, ⟨hsP, hSeedP⟩, -⟩ := hP
  obtain ⟨_, D, _, hFQ, ⟨hsQ, hSeedQ⟩, -⟩ := hQ
  have hq : qlen = qlen' := funext fun b => (coordinates_query_length C b).trans (coordinates_query_length D b).symm
  have ha : alen = alen' := funext fun b => (coordinates_answer_length C b).trans
    (coordinates_answer_length D b).symm
  subst hq ha
  dsimp only at hsP hsQ
  subst hsP hsQ
  obtain rfl : C = D := Subsingleton.elim _ _
  obtain ⟨record, seed, hRecord, hQuery, hAnswer, hReconstruct⟩ := hFP
  obtain ⟨record', seed', hRecord', hQuery', hAnswer', hReconstruct'⟩ := hFQ
  obtain rfl : record = record' :=
    Function.Embedding.ext fun i => (hRecord i).trans (hRecord' i).symm
  have hFirst : ∀ i ω, query i ω 0 = query' i ω 0 := fun i ω =>
    (hSeedP i ω).trans (hSeedQ i ω).symm
  obtain rfl : query = query' := by
    funext i ω b k
    obtain ⟨c, rfl⟩ := (C.query b).surjective k
    have e₀ := hQuery i ω 0 c
    have e₀' := hQuery' i ω 0 c
    simp only [commonToPIRScheme_query, ite_true, add_zero] at e₀ e₀'
    have key : seed ω c = seed' ω c := e₀.symm.trans ((congrFun (hFirst i ω) _).trans e₀')
    exact (hQuery i ω b c).trans ((congrArg (· + _) key).trans (hQuery' i ω b c).symm)
  obtain rfl : reconstruct = reconstruct' := by
    funext i ω x
    exact (hReconstruct i ω x).trans (hReconstruct' i ω x).symm
  have hComposed : (fun b db q => answer b (prep db) q) = fun b db q => answer' b (prep' db) q := by
    funext b db q
    exact (hAnswer b db q).trans (hAnswer' b db q).symm
  unfold CommonPreprocessedPIRScheme.toPIRScheme CommonPreprocessedPIRScheme.toPreprocessedPIRScheme
    PreprocessedPIRScheme.toPIRScheme
  dsimp only
  rw [hComposed]

/-- Two dense layouts of the same answers agree position by position. -/
theorem storesAllAnswers_address_eq {DB : Type} {S : DepirStoredServer DB}
    {e e' : Bits S.queryLength × Fin S.answerLength ≃ Fin S.storedLength}
    (h : ∀ q a, (e (q, a)).val = timingBitValue q * S.answerLength + a.val)
    (h' : ∀ q a, (e' (q, a)).val = timingBitValue q * S.answerLength + a.val) : e = e' :=
  Equiv.ext fun ⟨q, a⟩ => Fin.ext ((h q a).trans (h' q a).symm)

private theorem commonTwo_eq_of_toPIRScheme_storage {n : ℕ} {P Q : CommonPreprocessedPIRScheme n 2}
    (hPIR : P.toPIRScheme = Q.toPIRScheme) (hLen : P.dlen = Q.dlen)
    (hPrep : HEq P.prep Q.prep) (hAnswer : HEq P.answer Q.answer) : P = Q := by
  obtain ⟨slen, dlen, qlen, alen, prep, query, answer, reconstruct⟩ := P
  obtain ⟨slen', dlen', qlen', alen', prep', query', answer', reconstruct'⟩ := Q
  have hq : qlen = qlen' := congrArg Scheme.qlen hPIR
  have ha : alen = alen' := congrArg Scheme.alen hPIR
  have hSeed : Bits slen = Bits slen' := congrArg Scheme.Seed hPIR
  have hCard : (2 : ℕ) ^ slen = 2 ^ slen' := by
    simpa [Bits] using Fintype.card_congr (Equiv.cast hSeed)
  have hs : slen = slen' := Nat.pow_right_injective (by decide : 2 ≤ 2) hCard
  subst qlen' alen' slen'
  change dlen = dlen' at hLen
  subst hLen
  obtain ⟨_, _, _, _, _, hQuery, _, hReconstruct⟩ := Scheme.mk.inj hPIR
  have eQuery : query = query' := by
    have h : (fun i ω => ((i, ω), query i ω)) = (fun i ω => ((i, ω), query' i ω)) :=
      eq_of_heq hQuery
    funext i ω
    exact congrArg Prod.snd (congrFun (congrFun h i) ω)
  have eReconstruct : reconstruct = reconstruct' := by
    have h : (fun (st : Fin n × Bits slen) x => reconstruct st.1 st.2 x) =
        (fun st x => reconstruct' st.1 st.2 x) := eq_of_heq hReconstruct
    funext i ω x
    exact congrFun (congrFun h (i, ω)) x
  have ePrep : prep = prep' := eq_of_heq hPrep
  have eAnswer : answer = answer' := eq_of_heq hAnswer
  subst eQuery eReconstruct ePrep eAnswer
  rfl


/-- In the dense branch the ordered two-server construction determines the scheme
completely, including the stored string and the answer maps on every stored string. -/
theorem followsCanonicalTwo_eq_of_dense {n : ℕ} {ε : ℝ} {P Q : CommonPreprocessedPIRScheme n 2}
    (hP : P.FollowsCanonicalTwo ε) (hQ : Q.FollowsCanonicalTwo ε)
    (hDense : ∃ jStar, IsLeast (twoTimingStages ε) jStar ∧ firstTreeStage n ≤ jStar) :
    P = Q := by
  have hPIR := followsCanonicalTwo_toPIRScheme_eq hP hQ
  obtain ⟨jStar, hLeast, hJ⟩ := hDense
  obtain ⟨slen, dlen, qlen, alen, prep, query, answer, reconstruct⟩ := P
  obtain ⟨slen', dlen', qlen', alen', prep', query', answer', reconstruct'⟩ := Q
  obtain ⟨jP, C, hLP, _, _, hBP⟩ := hP
  obtain ⟨jQ, D, hLQ, _, _, hBQ⟩ := hQ
  obtain rfl := hLP.unique hLeast
  obtain rfl := hLQ.unique hLeast
  have hq : qlen = qlen' := congrArg Scheme.qlen hPIR
  have ha : alen = alen' := congrArg Scheme.alen hPIR
  subst qlen' alen'
  obtain rfl : C = D := coordinates_eq _ _
  simp only [hJ, ite_true] at hBP hBQ
  obtain ⟨hLen, address, hAddress, hPrep, -⟩ := hBP 0
  obtain ⟨hLen', address', hAddress', hPrep', -⟩ := hBQ 0
  dsimp only at hLen hLen'
  subst hLen hLen'
  have prepEq : prep = prep' := by
    funext db k
    obtain ⟨⟨q, a⟩, rfl⟩ := address.surjective k
    obtain rfl := storesAllAnswers_address_eq hAddress hAddress'
    exact (hPrep db q a).trans (hPrep' db q a).symm
  have answerEq : answer = answer' := by
    funext b stored q a
    obtain ⟨-, e, he, -, hRead⟩ := hBP b
    obtain ⟨-, e', he', -, hRead'⟩ := hBQ b
    obtain rfl := storesAllAnswers_address_eq he he'
    exact (hRead stored q a).trans (hRead' stored q a).symm
  exact commonTwo_eq_of_toPIRScheme_storage hPIR rfl (heq_of_eq prepEq) (heq_of_eq answerEq)

set_option maxHeartbeats 1500000 in
private theorem commonTwo_eq_of_reindexedTabulation {n jStar : ℕ}
    {P Q : CommonPreprocessedPIRScheme n 2} (hPIR : P.toPIRScheme = Q.toPIRScheme)
    {stage stage' : TimingTruncation (firstTreeStage n) jStar}
    {C : TimingLagrangeCoordinates (firstTreeStage n) P.qlen P.alen}
    {D : TimingLagrangeCoordinates (firstTreeStage n) Q.qlen Q.alen}
    (hPadded : StoresCanonicalTwoTabulationAt P C stage)
    (hPadded' : StoresCanonicalTwoTabulationAt Q D stage') : P = Q := by
  classical
  obtain ⟨slen, dlen, qlen, alen, prep, query, answer, reconstruct⟩ := P
  obtain ⟨slen', dlen', qlen', alen', prep', query', answer', reconstruct'⟩ := Q
  have hq : qlen = qlen' := congrArg Scheme.qlen hPIR
  have ha : alen = alen' := congrArg Scheme.alen hPIR
  subst qlen' alen'
  obtain rfl : C = D := coordinates_eq _ _
  obtain ⟨hLen, S, address, _, hLayout, hAddress, hPrep, hUnused, hAnswer⟩ := hPadded
  obtain ⟨hLen', S', address', _, hLayout', hAddress', hPrep', hUnused', hAnswer'⟩ := hPadded'
  dsimp only at hLen hLen'
  subst hLen hLen'
  let agreement := timingTruncation_agreement stage stage'
  let pair := agreement.pair F2
  let addr : TabulationAddress F2 stage.truncation.labels ≃
      TabulationAddress F2 stage'.truncation.labels := Equiv.prodCongr pair (Equiv.refl _)
  have hSummary (p : TabulationPair F2 stage.truncation.labels) : S p = S' (pair p) :=
    funext (timingSummary_agreement agreement hLayout hLayout' p)
  have hAddr (a : TabulationAddress F2 stage.truncation.labels) : address a = address' (addr a) := by
    apply Fin.ext
    rw [hAddress, hAddress']
    change timingTabulationIndex (timingPairValue stage 2 ZMod.val a.1) a.2 =
      timingTabulationIndex (timingPairValue stage' 2 ZMod.val (pair a.1)) a.2
    exact congrArg (fun k => timingTabulationIndex k a.2) (agreement.pairValue 2 ZMod.val a.1)
  have rangeEq : Set.range address = Set.range address' := by
    ext i
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨addr a, (hAddr a).symm⟩
    · rintro ⟨a', rfl⟩
      obtain ⟨a, rfl⟩ := addr.surjective a'
      exact ⟨a, hAddr a⟩
  have prepEq : prep = prep' := by
    funext db i
    by_cases hi : i ∈ Set.range address
    · obtain ⟨a, rfl⟩ := hi
      calc
        _ = tabulatedDatabase S (timingDatabaseArray _ db) a := hPrep db a
        _ = tabulatedDatabase S' (timingDatabaseArray _ db) (addr a) :=
          timingTabulatedDatabase_agreement agreement hLayout hLayout' (timingDatabaseArray _ db) a
        _ = _ := (hPrep' db (addr a)).symm.trans (congrArg (prep' db) (hAddr a).symm)
    · exact (hUnused db i hi).trans (hUnused' db i (rangeEq ▸ hi)).symm
  have answerEq : answer = answer' := by
    funext b stored q i
    obtain ⟨c, rfl⟩ := (C.answer b).surjective i
    let Y := fun u => q (C.query b u)
    have hRead (p : TabulationPair F2 stage.truncation.labels) :
        address (tabulationReadAddress S Y p) = address' (tabulationReadAddress S' Y (pair p)) := by
      have hSummaryAddr : addr (tabulationReadAddress S Y p) =
          tabulationReadAddress S' Y (pair p) := by
        change (pair p, fun ν => (S p ν).summarize Y) = (pair p, fun ν => (S' (pair p) ν).summarize Y)
        rw [hSummary p]
      exact (hAddr (tabulationReadAddress S Y p)).trans (congrArg address' hSummaryAddr)
    change answer b stored q (C.answer b c) = answer' b stored q (C.answer b c)
    dsimp only at hAnswer hAnswer'
    rw [hAnswer b stored q c, hAnswer' b stored q c]
    rw [← pair.sum_comp]
    apply Finset.sum_congr rfl
    intro p _
    rw [agreement.pairCoordinate p, hRead p]
  exact commonTwo_eq_of_toPIRScheme_storage hPIR rfl (heq_of_eq prepEq) (heq_of_eq answerEq)
/-- The padded construction determines the common scheme once its timing stage is fixed. -/
theorem followsCanonicalTwo_eq_of_paddedAt {n jStar : ℕ} {ε : ℝ}
    {P Q : CommonPreprocessedPIRScheme n 2}
    (hP : P.FollowsCanonicalTwo ε) (hQ : Q.FollowsCanonicalTwo ε)
    {stage : TimingTruncation (firstTreeStage n) jStar}
    {C : TimingLagrangeCoordinates (firstTreeStage n) P.qlen P.alen}
    {D : TimingLagrangeCoordinates (firstTreeStage n) Q.qlen Q.alen}
    (hPadded : StoresCanonicalTwoTabulationAt P C stage)
    (hPadded' : StoresCanonicalTwoTabulationAt Q D stage) : P = Q :=
  commonTwo_eq_of_reindexedTabulation (followsCanonicalTwo_toPIRScheme_eq hP hQ) hPadded hPadded'

/-- The cutoff, ordered dense answers and padded trace codes determine the entire scheme. -/
theorem followsCanonicalTwo_eq {n : ℕ} {ε : ℝ} {P Q : CommonPreprocessedPIRScheme n 2}
    (hP : P.FollowsCanonicalTwo ε) (hQ : Q.FollowsCanonicalTwo ε) : P = Q := by
  have layoutP := hP
  have layoutQ := hQ
  obtain ⟨jStar, C, hLeast, _, _, hLayout⟩ := layoutP
  obtain ⟨jStar', D, hLeast', _, _, hLayout'⟩ := layoutQ
  have hCutoff : jStar' = jStar := hLeast'.unique hLeast
  subst jStar'
  by_cases hDense : firstTreeStage n ≤ jStar
  · exact followsCanonicalTwo_eq_of_dense hP hQ ⟨jStar, hLeast, hDense⟩
  · simp only [hDense, ite_false] at hLayout hLayout'
    obtain ⟨hLen, stage, hTable⟩ := hLayout
    obtain ⟨hLen', stage', hTable'⟩ := hLayout'
    exact commonTwo_eq_of_reindexedTabulation (C := C) (D := D) (stage := stage) (stage' := stage')
      (followsCanonicalTwo_toPIRScheme_eq hP hQ) ⟨hLen, hTable⟩ ⟨hLen', hTable'⟩

end DesignPIR.Lib.RTimingFacts
