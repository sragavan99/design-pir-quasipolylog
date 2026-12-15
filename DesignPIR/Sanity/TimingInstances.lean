import DesignPIR.Defs.TimingSmallTree
import DesignPIR.Lib.TwoBuild.Ranking

/-! # Instances and uniqueness of the ordered running-time constructions

The ordered coordinates of the two-server scheme exist at every stage and are unique.
The dense branch of the ordered two-server scheme is satisfied by an explicit scheme
whenever the first tree stage is at most the least admissible stage, in particular for
two records. Two schemes following the ordered two-server construction agree as PIR
schemes, and in the dense branch they are equal. The fixed interpolation node sets have
the required sizes, and a truncation of a stage to itself does not exist. -/

namespace DesignPIR.Sanity.TimingInstances

open Finset DesignPIR.Lib

/-! ### Ordered coordinates -/

/-- The binary letters in their numerical order, as a numbering of `F2`. -/
def binaryNumbering : F2 ≃ Fin (Fintype.card F2) :=
  TwoBuild.binaryLetter.trans (finCongr (ZMod.card 2).symm)

theorem timingTableRank_binary {w : ℕ} {U : Finset (Finset (Fin w))}
    (c : TableCoordinate F2 U) :
    (TwoBuild.tableCoord U binaryNumbering c).val = timingTableRank 2 ZMod.val c := by
  rw [TwoBuild.tableCoord_val_eq_sum, TwoBuild.wordCode_val]
  have h : Fintype.card F2 = 2 := ZMod.card 2
  simp only [h]
  rfl


/-- The number of query coordinates of `H_j`. -/
@[irreducible] def timingQueryCount (j : ℕ) : ℕ := Fintype.card (TimingLagrangeQuery j)

/-- The number of answer coordinates of `H_j`. -/
@[irreducible] def timingAnswerCount (j : ℕ) : ℕ := Fintype.card (TimingLagrangeAnswer j)

theorem timingQueryCount_eq (j : ℕ) : timingQueryCount j = Fintype.card (TimingLagrangeQuery j) := by
  unfold timingQueryCount
  rfl

theorem timingAnswerCount_eq (j : ℕ) :
    timingAnswerCount j = Fintype.card (TimingLagrangeAnswer j) := by
  unfold timingAnswerCount
  rfl

/-- The query coordinates of `H_j` in size, colex and word order. -/
noncomputable def timingQueryCoord (j : ℕ) : TimingLagrangeQuery j ≃ Fin (timingQueryCount j) :=
  (TwoBuild.tableCoord _ binaryNumbering).trans (finCongr (timingQueryCount_eq j).symm)

/-- The answer coordinates of `H_j` in size, colex and word order. -/
noncomputable def timingAnswerCoord (j : ℕ) : TimingLagrangeAnswer j ≃ Fin (timingAnswerCount j) :=
  (TwoBuild.tableCoord _ binaryNumbering).trans (finCongr (timingAnswerCount_eq j).symm)

/-- The ordered coordinates of the two-server scheme of `H_j`, with the message lengths
equal to the numbers of query and answer coordinates. -/
noncomputable def timingCoordinates (j : ℕ) :
    TimingLagrangeCoordinates j (fun _ => timingQueryCount j) (fun _ => timingAnswerCount j) where
  query _ := timingQueryCoord j
  answer _ := timingAnswerCoord j
  query_rank _ c := timingTableRank_binary c
  answer_rank _ c := timingTableRank_binary c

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

/-! ### Records and the first tree stage -/

/-- Distinct indices below `2^w` have distinct records. -/
theorem timingRecord_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : timingRecord w a = timingRecord w b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < w
  · have hi' := congrFun h ⟨i, hi⟩
    simp only [timingRecord] at hi'
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · have hw : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- Every index of a database of length `n` has a record of width `w_J` for the first
tree stage `J`. -/
theorem le_two_pow_firstTreeStage (n : ℕ) : n ≤ 2 ^ lagrangeWidth (firstTreeStage n) := by
  have h₁ := Nat.le_pow_clog (b := 2) (by norm_num) n
  have h₂ := Nat.le_pow_clog (b := 2) (by norm_num) (Nat.clog 2 n + 1)
  have h₃ : Nat.clog 2 (Nat.clog 2 n + 1) ≤ firstTreeStage n + 1 := by
    unfold firstTreeStage
    omega
  have h₄ : 2 ^ Nat.clog 2 (Nat.clog 2 n + 1) ≤ 2 ^ (firstTreeStage n + 1) :=
    Nat.pow_le_pow_right (by norm_num) h₃
  have h₅ : Nat.clog 2 n ≤ lagrangeWidth (firstTreeStage n) := by
    unfold lagrangeWidth
    omega
  exact h₁.trans (Nat.pow_le_pow_right (by norm_num) h₅)

/-- The numbered records of a database of length `n` at the first tree stage. -/
def timingRecordEmbedding (n : ℕ) : Fin n ↪ Bits (lagrangeWidth (firstTreeStage n)) where
  toFun i := timingRecord _ i.val
  inj' i i' h := Fin.ext (timingRecord_inj
    (lt_of_lt_of_le i.isLt (le_two_pow_firstTreeStage n))
    (lt_of_lt_of_le i'.isLt (le_two_pow_firstTreeStage n)) h)

theorem firstTreeStage_two : firstTreeStage 2 = 0 := by
  have h : Nat.clog 2 2 = 1 := by
    simpa using Nat.clog_pow 2 1 (by norm_num)
  simp [firstTreeStage, h]

/-! ### The dense two-server scheme -/

/-- The dense layout puts the answer bit `a` to the query `q` at `bin(q) · a_len + a`. -/
def denseAddress {q a : ℕ} : Bits q × Fin a ≃ Fin (2 ^ q * a) :=
  (Equiv.prodCongr TwoBuild.bitCode (Equiv.refl _)).trans finProdFinEquiv

theorem denseAddress_val {q a : ℕ} (x : Bits q) (i : Fin a) :
    (denseAddress (x, i)).val = timingBitValue x * a + i.val := by
  change i.val + a * (TwoBuild.bitCode x).val = _
  rw [TwoBuild.bitCode_val, timingBitValue, Nat.mul_comm, Nat.add_comm]

/-- The two-server scheme of `H_J` at the first tree stage `J` with dense storage. The seed
is the first query, the second query adds the point-selector shift, both servers read
the stored answer block, and the client sums the answer coordinates selected by its
target. -/
noncomputable abbrev denseTwoScheme (n : ℕ) : CommonPreprocessedPIRScheme n 2 :=
  let J := firstTreeStage n
  let C := timingCoordinates J
  let record := timingRecordEmbedding n
  { slen := timingQueryCount J
    dlen := 2 ^ timingQueryCount J * timingAnswerCount J
    qlen := fun _ => timingQueryCount J
    alen := fun _ => timingAnswerCount J
    prep := fun db k => C.designAnswer 0 db (denseAddress.symm k).1 (denseAddress.symm k).2
    query := fun i ω b k => ω k +
      if b = 0 then 0 else selectorVector (pointSelectors (record i)) ((C.query b).symm k)
    answer := fun _ stored q a => stored (denseAddress (q, a))
    reconstruct := fun i _ x => ∑ b : Fin 2, ∑ c : TimingLagrangeAnswer J,
      x b (C.answer b c) * selectorVector (pointSelectors (record i)) c }

theorem timingCoordinates_designAnswer {n j : ℕ} (b : Fin 2) :
    (timingCoordinates j).designAnswer (n := n) b = (timingCoordinates j).designAnswer 0 := rfl

theorem denseTwoScheme_prep (n : ℕ) (db : Bits n) (q : Bits (timingQueryCount (firstTreeStage n)))
    (a : Fin (timingAnswerCount (firstTreeStage n))) :
    (denseTwoScheme n).prep db (denseAddress (q, a)) =
      (timingCoordinates (firstTreeStage n)).designAnswer 0 db q a := by
  have h : ∀ k, (denseTwoScheme n).prep db k = (timingCoordinates (firstTreeStage n)).designAnswer 0
      db (denseAddress.symm k).1 (denseAddress.symm k).2 := fun _ => rfl
  rw [h, Equiv.symm_apply_apply]

theorem denseTwoScheme_fitsScheme (n : ℕ) :
    (timingCoordinates (firstTreeStage n)).FitsScheme (denseTwoScheme n).toPIRScheme := by
  refine ⟨timingRecordEmbedding n,
      (Equiv.arrowCongr (timingQueryCoord (firstTreeStage n)) (Equiv.refl F2)).symm,
      fun _ => rfl, fun i ω b c => ?_, fun b db q => ?_, fun i ω x => rfl⟩
  · have h : (denseTwoScheme n).query i ω b (timingQueryCoord _ c) =
        ω (timingQueryCoord _ c) + if b = 0 then 0 else
          selectorVector (pointSelectors (timingRecordEmbedding n i)) c := by
      show ω _ + (if b = 0 then 0 else selectorVector _
        ((timingQueryCoord _).symm (timingQueryCoord _ c))) = _
      rw [Equiv.symm_apply_apply]
    exact h
  · funext a
    exact denseTwoScheme_prep n db q a

theorem denseTwoScheme_seed (n : ℕ) : (denseTwoScheme n).HasCanonicalLagrangeSeed := by
  refine ⟨rfl, fun i ω => ?_⟩
  funext k
  show ω k + (if (0 : Fin 2) = 0 then 0 else _) = ω k
  simp

/-- The dense scheme follows the ordered two-server construction whenever the first
tree stage is at most the least admissible stage, which selects the dense branch. -/
theorem denseTwoScheme_followsCanonicalTwo {n jStar : ℕ} {ε : ℝ}
    (hLeast : IsLeast (twoTimingStages ε) jStar) (hDense : firstTreeStage n ≤ jStar) :
    (denseTwoScheme n).FollowsCanonicalTwo ε := by
  refine ⟨jStar, timingCoordinates (firstTreeStage n), hLeast, denseTwoScheme_fitsScheme n,
    denseTwoScheme_seed n, ?_⟩
  split_ifs
  intro b
  exact ⟨rfl, denseAddress, fun q a => denseAddress_val q a,
    fun db q a => denseTwoScheme_prep n db q a, fun _ _ _ => rfl⟩

/-- The least element of a nonempty set of stages. -/
theorem isLeast_sInf {s : Set ℕ} (h : s.Nonempty) : IsLeast s (sInf s) :=
  ⟨Nat.sInf_mem h, fun _ hm => Nat.sInf_le hm⟩

/-- For two records the first tree stage is zero, so the dense branch applies for every
`ε` with an admissible stage, and the ordered two-server construction is satisfiable. -/
theorem exists_followsCanonicalTwo_two {ε : ℝ} (h : (twoTimingStages ε).Nonempty) :
    ∃ P : CommonPreprocessedPIRScheme 2 2, P.FollowsCanonicalTwo ε :=
  ⟨denseTwoScheme 2, denseTwoScheme_followsCanonicalTwo (isLeast_sInf h)
    (by rw [firstTreeStage_two]; exact Nat.zero_le _)⟩

/-- Stage one is admissible for the two-server construction once `ε ≥ 445 / 2`. -/
theorem one_mem_twoTimingStages_of_le {ε : ℝ} (h : 445 / 2 ≤ ε) : (1 : ℕ) ∈ twoTimingStages ε := by
  refine ⟨le_refl 1, ?_⟩
  norm_num [truncationConstant]
  linarith

/-- In particular, stage one is admissible at `ε = 223`. -/
theorem one_mem_twoTimingStages : (1 : ℕ) ∈ twoTimingStages 223 :=
  one_mem_twoTimingStages_of_le (by norm_num)

example : ∃ P : CommonPreprocessedPIRScheme 2 2, P.FollowsCanonicalTwo 223 :=
  exists_followsCanonicalTwo_two ⟨1, one_mem_twoTimingStages⟩

/-! ### The fixed interpolation nodes -/

/-- An initial segment of the coefficient-vector order has the requested size when the
field is large enough. -/
theorem timingInitialNodes_card {j count : ℕ} (h : count ≤ 2 ^ stageFieldDegree j) :
    (timingInitialNodes j count).card = count := by
  classical
  unfold timingInitialNodes
  rw [card_image_of_injOn, card_range, min_eq_left h]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  exact timingRecord_inj (lt_of_lt_of_le ha (min_le_right _ _))
    (lt_of_lt_of_le hb (min_le_right _ _)) ((stageFieldBasis j).equivFun.symm.injective hab)

theorem lowering_count_le {j ℓ : ℕ} (hℓ : ℓ ≤ 2 * j - 1) :
    1 + (2 ^ j + 1) * (ℓ - 1) ≤ 2 ^ stageFieldDegree j := by
  have h₁ : ℓ - 1 ≤ 2 ^ (2 * j) := le_trans (by omega) (2 * j).lt_two_pow_self.le
  have h₂ : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
    have := Nat.one_le_two_pow (n := j)
    rw [pow_succ]
    omega
  have h₃ : (2 ^ j + 1) * (ℓ - 1) ≤ 2 ^ (3 * j + 1) := by
    calc (2 ^ j + 1) * (ℓ - 1) ≤ 2 ^ (j + 1) * 2 ^ (2 * j) := Nat.mul_le_mul h₂ h₁
      _ = 2 ^ (3 * j + 1) := by rw [← pow_add]; ring_nf
  have h₄ : 2 ^ (3 * j + 2) ≤ 2 ^ stageFieldDegree j :=
    Nat.pow_le_pow_right (by norm_num) (by unfold stageFieldDegree; omega)
  have h₅ : 2 ^ (3 * j + 2) = 2 * 2 ^ (3 * j + 1) := by ring
  have := Nat.one_le_two_pow (n := 3 * j + 1)
  omega

theorem child_count_le {j : ℕ} (hj : 1 ≤ j) :
    1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) ≤ 2 ^ stageFieldDegree j := by
  have h₁ : stageFieldDegree (j + 1) - 1 ≤ 2 ^ (j + 4) := by
    have := (j + 2).lt_two_pow_self
    have h : 2 ^ (j + 4) = 4 * 2 ^ (j + 2) := by ring
    unfold stageFieldDegree
    omega
  have h₂ : 2 ^ j * (stageFieldDegree (j + 1) - 1) ≤ 2 ^ (2 * j + 4) := by
    calc 2 ^ j * (stageFieldDegree (j + 1) - 1) ≤ 2 ^ j * 2 ^ (j + 4) := Nat.mul_le_mul_left _ h₁
      _ = 2 ^ (2 * j + 4) := by rw [← pow_add]; ring_nf
  have h₃ : 2 ^ (2 * j + 5) ≤ 2 ^ stageFieldDegree j :=
    Nat.pow_le_pow_right (by norm_num) (by unfold stageFieldDegree; omega)
  have h₄ : 2 ^ (2 * j + 5) = 2 * 2 ^ (2 * j + 4) := by ring
  have := Nat.one_le_two_pow (n := 2 * j + 4)
  omega

/-- The node sets fixed by the field conventions have the sizes required by the
lowering and two-children interpolations. -/
theorem timingNodeChoice_valid : timingNodeChoice.Valid :=
  ⟨fun _ _ _ _ hℓ => timingInitialNodes_card (lowering_count_le hℓ),
    fun _ hj => timingInitialNodes_card (child_count_le hj)⟩

/-! ### Uniqueness of the ordered two-server scheme -/

theorem toPIRScheme_query {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (i : Fin n)
    (ω : Bits P.slen) : P.toPIRScheme.query i ω = ((i, ω), P.query i ω) := rfl

theorem toPIRScheme_answer {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (b : Fin s)
    (db : Bits n) (q : Bits (P.qlen b)) :
    P.toPIRScheme.answer b db q = P.answer b (P.prep db) q := rfl

theorem toPIRScheme_reconstruct {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (i : Fin n)
    (ω : Bits P.slen) (x : (b : Fin s) → Bits (P.alen b)) :
    P.toPIRScheme.reconstruct (i, ω) x = P.reconstruct i ω x := rfl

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
    simp only [toPIRScheme_query, ite_true, add_zero] at e₀ e₀'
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

/-- In the dense branch the ordered two-server construction determines the scheme
completely, including the stored string and the answer maps on every stored string. -/
theorem followsCanonicalTwo_eq_of_dense {n : ℕ} {ε : ℝ} {P Q : CommonPreprocessedPIRScheme n 2}
    (hP : P.FollowsCanonicalTwo ε) (hQ : Q.FollowsCanonicalTwo ε)
    (hDense : ∃ jStar, IsLeast (twoTimingStages ε) jStar ∧ firstTreeStage n ≤ jStar) :
    P = Q := by
  obtain ⟨jStar, hLeast, hJ⟩ := hDense
  obtain ⟨slen, dlen, qlen, alen, prep, query, answer, reconstruct⟩ := P
  obtain ⟨slen', dlen', qlen', alen', prep', query', answer', reconstruct'⟩ := Q
  obtain ⟨jP, C, hLP, hFP, ⟨hsP, hSeedP⟩, hBP⟩ := hP
  obtain ⟨jQ, D, hLQ, hFQ, ⟨hsQ, hSeedQ⟩, hBQ⟩ := hQ
  obtain rfl := hLP.unique hLeast
  obtain rfl := hLQ.unique hLeast
  have hq : qlen = qlen' := funext fun b =>
    (coordinates_query_length C b).trans (coordinates_query_length D b).symm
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
    simp only [toPIRScheme_query, ite_true, add_zero] at e₀ e₀'
    have key : seed ω c = seed' ω c := e₀.symm.trans ((congrFun (hFirst i ω) _).trans e₀')
    exact (hQuery i ω b c).trans ((congrArg (· + _) key).trans (hQuery' i ω b c).symm)
  obtain rfl : reconstruct = reconstruct' := by
    funext i ω x
    exact (hReconstruct i ω x).trans (hReconstruct' i ω x).symm
  simp only [hJ, ite_true] at hBP hBQ
  obtain ⟨hLen, address, hAddress, hPrep, -⟩ := hBP 0
  obtain ⟨hLen', address', hAddress', hPrep', -⟩ := hBQ 0
  dsimp only at hLen hLen'
  subst hLen hLen'
  obtain rfl : prep = prep' := by
    funext db k
    obtain ⟨⟨q, a⟩, rfl⟩ := address.surjective k
    obtain rfl := storesAllAnswers_address_eq hAddress hAddress'
    exact (hPrep db q a).trans (hPrep' db q a).symm
  obtain rfl : answer = answer' := by
    funext b stored q a
    obtain ⟨-, e, he, -, hRead⟩ := hBP b
    obtain ⟨-, e', he', -, hRead'⟩ := hBQ b
    obtain rfl := storesAllAnswers_address_eq he he'
    exact (hRead stored q a).trans (hRead' stored q a).symm
  rfl

/-- For two records the ordered two-server construction determines the scheme for
every `ε`. -/
theorem followsCanonicalTwo_eq_two {ε : ℝ} {P Q : CommonPreprocessedPIRScheme 2 2}
    (hP : P.FollowsCanonicalTwo ε) (hQ : Q.FollowsCanonicalTwo ε) : P = Q := by
  have ⟨jStar, _, hLeast, _⟩ := hP
  exact followsCanonicalTwo_eq_of_dense hP hQ
    ⟨jStar, hLeast, by rw [firstTreeStage_two]; exact Nat.zero_le _⟩

/-! ### Truncation stages -/

/-- A truncation of a stage to itself has no instance. Its path labels are all answer
sets, and each would have to lie in the empty shared set. The padded two-server
tabulation and the masked tree use truncations only for `jStar < j`. -/
theorem timingTruncation_self_isEmpty (j : ℕ) : IsEmpty (TimingTruncation j j) := by
  refine ⟨fun T => ?_⟩
  have hValid := T.truncation.valid.labels_valid.path_valid
  have hPaths := T.trace_valid.2
  revert hPaths
  generalize T.trace = trace
  obtain ⟨stageEq, stages, label⟩ := trace
  intro hPaths
  have key : ∀ η, (TruncationTrace.answerSet (j - j) (label η).1).image
      (Fin.cast (congrArg lagrangeWidth stageEq)) ⊆
      (TruncationTrace.sharedPositions (j - j) (label η).1).image
      (Fin.cast (congrArg lagrangeWidth stageEq)) := fun η => by
    have h := (hValid η).answer_subset
    rwa [(hPaths η).1, (hPaths η).2.1] at h
  clear hPaths hValid
  revert stageEq stages label key
  generalize j - j = d
  intro stageEq
  obtain rfl : d = 0 := by omega
  intro stages label key
  have hw : 0 < lagrangeWidth j := by
    have := Nat.one_lt_two_pow (n := j + 1) (by omega)
    unfold lagrangeWidth
    omega
  have h := key (label.symm ⟨({⟨0, hw⟩} : Finset (Fin (lagrangeWidth j))), trivial⟩)
  rw [Equiv.apply_symm_apply] at h
  simp [TruncationTrace.answerSet, TruncationTrace.sharedPositions] at h

end DesignPIR.Sanity.TimingInstances
