import DesignPIR.Defs.TimingLayouts
import DesignPIR.Defs.CommonPreprocessing

/-! # The ordered two-server scheme in “Running times” -/

namespace DesignPIR

open Finset Classical

/-- The query type of the scheme of `H_j` uses all sets in the capped query dictionary. -/
abbrev TimingLagrangeQuery (j : ℕ) := TableCoordinate F2 (lagrangeQueryDictionary j)

/-- The answer type of the scheme of `H_j` uses all sets in the capped answer dictionary. -/
abbrev TimingLagrangeAnswer (j : ℕ) := TableCoordinate F2 (lagrangeAnswerDictionary j)

/-- The database array on binary records, extended by zero away from the indices. -/
def timingDatabaseArray {n : ℕ} (j : ℕ) (db : Bits n) (z : Bits (lagrangeWidth j)) : F2 :=
  ∑ i : Fin n, if timingRecord (lagrangeWidth j) i.val = z then db i else 0

/-- The bit positions of the two queries and answers use the same ordered table ranks. -/
structure TimingLagrangeCoordinates (j : ℕ) (q a : Fin 2 → ℕ) where
  query : (b : Fin 2) → TimingLagrangeQuery j ≃ Fin (q b)
  answer : (b : Fin 2) → TimingLagrangeAnswer j ≃ Fin (a b)
  query_rank : ∀ b c, (query b c).val = timingTableRank 2 ZMod.val c
  answer_rank : ∀ b c, (answer b c).val = timingTableRank 2 ZMod.val c

/-- The ordered answer of `H_j` on an arbitrary query and an original database. -/
noncomputable def TimingLagrangeCoordinates.designAnswer {n j : ℕ} {q a : Fin 2 → ℕ}
    (C : TimingLagrangeCoordinates j q a) (b : Fin 2) (db : Bits n) (query : Bits (q b)) :
    Bits (a b) :=
  fun i => DesignPIR.designAnswer (lagrangeTower j) (timingDatabaseArray j db)
    (fun c => query (C.query b c)) ((C.answer b).symm i)

/-- The client sends the uniform table family and its point-selector shift and
reconstructs by summing the coordinates selected by the binary target. -/
def TimingLagrangeCoordinates.FitsScheme {n j : ℕ} (P : PIRScheme n 2)
    (C : TimingLagrangeCoordinates j P.qlen P.alen) : Prop :=
  ∃ (record : Fin n ↪ Bits (lagrangeWidth j))
    (seedTables : P.Seed ≃ (TimingLagrangeQuery j → F2)),
    (∀ i, record i = timingRecord (lagrangeWidth j) i.val) ∧
    (∀ i ω b c, (P.query i ω).2 b (C.query b c) = seedTables ω c +
      if b = 0 then 0 else selectorVector (pointSelectors (record i)) c) ∧
    (∀ b db q, P.answer b db q = C.designAnswer b db q) ∧
    ∀ i ω (x : (b : Fin 2) → Bits (P.alen b)),
      P.reconstruct (P.query i ω).1 x = ∑ b : Fin 2, ∑ c : TimingLagrangeAnswer j,
        x b (C.answer b c) * selectorVector (pointSelectors (record i)) c

/-- The scheme `IsLagrangePIRScheme` of `H_j` on the numbered records and the
coordinate ranks fixed in “Running times”. -/
def IsCanonicalLagrangePIRScheme {n : ℕ} (j : ℕ) (P : PIRScheme n 2) : Prop :=
  ∃ C : TimingLagrangeCoordinates j P.qlen P.alen, C.FitsScheme P

/-- In the bit-string implementation the uniform seed is already the packed first query. -/
def CommonPreprocessedPIRScheme.HasCanonicalLagrangeSeed {n : ℕ}
    (P : CommonPreprocessedPIRScheme n 2) : Prop :=
  ∃ h : P.qlen 0 = P.slen, ∀ i ω, P.query i ω 0 = ω ∘ Fin.cast h

/-- The padded two-server table contains the tabulated database at exactly the
component and summary addresses. Each answer is the XOR of those entries selected by
the query and belonging to that answer coordinate. -/
def CommonPreprocessedPIRScheme.StoresCanonicalTwoTabulation {n j jStar : ℕ}
    (P : CommonPreprocessedPIRScheme n 2)
    (C : TimingLagrangeCoordinates j P.qlen P.alen) : Prop :=
  let d := truncationBlocks j jStar
  P.dlen = tabulationPairBound j jStar 2 * 2 ^ (d * summaryLength jStar 2) ∧
  ∃ (stage : TimingTruncation j jStar) (S : BlockSummaryFamily F2 stage.truncation.labels)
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

/-- The scheme and both storage branches of `thm:depir-two`. The small branch stores
all answers in query order, and the other uses the padded tabulation in “Layouts”. -/
def CommonPreprocessedPIRScheme.FollowsCanonicalTwo {n : ℕ}
    (P : CommonPreprocessedPIRScheme n 2) (ε : ℝ) : Prop :=
  let J := firstTreeStage n
  ∃ (jStar : ℕ) (C : TimingLagrangeCoordinates J P.qlen P.alen),
    IsLeast (twoTimingStages ε) jStar ∧ C.FitsScheme P.toPIRScheme ∧
    P.HasCanonicalLagrangeSeed ∧
    if J ≤ jStar then
      ∀ b, (⟨P.dlen, P.qlen b, P.alen b, P.prep, P.answer b⟩ :
        DepirStoredServer (Bits n)).StoresAllAnswers (C.designAnswer b)
    else P.StoresCanonicalTwoTabulation (jStar := jStar) C

end DesignPIR
