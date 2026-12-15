import DesignPIR.Sanity.Tower
import DesignPIR.Statements.BlockSummary
import DesignPIR.Statements.DepirTree

/-! # The statements for every choice of generators at the choices of “Running times”

Each statement below for every choice of generators implies its form at the canonical field
choices, written with the canonical definitions `lagrangeTower`, `stageProjection`,
`TruncationData.Valid`, `BlockSummaryFamily.Valid` and `BlockSummaryFamily.HasEntryLayout`.
The last checks show that the node sets of `lem:lowering-interp` and `lem:two-children` fit in
their stage fields, so the hypothesis on the node sets in `lem:depir-tree` can hold. -/

namespace DesignPIR.Sanity

open Finset

section Canonical

theorem stageProjection_canonical (j : ℕ) :
    LagrangeFieldChoices.canonical.stageProjection j = stageProjection j := rfl

theorem truncationValidWith_canonical {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (data : TruncationData labels) (ψ : StageField j →ₗ[F2] F2) :
    data.ValidWith LagrangeFieldChoices.canonical ψ ↔ data.Valid ψ := by
  constructor <;> intro h
  · refine ⟨h.labels_valid, h.coordinate_support, ?_, ?_⟩
    · simpa only [lagrangeTowerWith_canonical] using h.expansion
    · simpa only [lagrangeTowerWith_canonical, stageProjection_canonical]
        using h.projection_on_binary
  · refine ⟨h.labels_valid, h.coordinate_support, ?_, ?_⟩
    · simpa only [lagrangeTowerWith_canonical] using h.expansion
    · simpa only [lagrangeTowerWith_canonical, stageProjection_canonical]
        using h.projection_on_binary

theorem summaryValidWith_canonical {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels)
    (data : TruncationData labels) :
    S.ValidWith LagrangeFieldChoices.canonical data ↔ S.Valid data := by
  simp only [BlockSummaryFamily.ValidWith, BlockSummaryFamily.Valid, lagrangeTowerWith_canonical]

/-- A layout in the powers of the chosen generator is a layout with the chosen choices. -/
theorem summaryLayoutIn_stageBasis {Alphabet : Type} [Fintype Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels)
    (choices : LagrangeFieldChoices) (data : TruncationData labels) :
    S.HasEntryLayoutIn choices (choices.stageBasis jStar) data ↔
      S.HasEntryLayoutWith choices data := Iff.rfl

theorem summaryLayoutWith_canonical {Alphabet : Type} [Fintype Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels)
    (data : TruncationData labels) :
    S.HasEntryLayoutWith LagrangeFieldChoices.canonical data ↔ S.HasEntryLayout data := by
  unfold BlockSummaryFamily.HasEntryLayoutWith BlockSummaryFamily.HasEntryLayout
  rw [lagrangeTowerWith_canonical]
  rfl

/-- The canonical summary layout lists the coordinates in the powers of the canonical
generator of `E_jStar`. -/
theorem summaryLayoutIn_canonical {Alphabet : Type} [Fintype Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (S : BlockSummaryFamily Alphabet labels)
    (data : TruncationData labels) :
    S.HasEntryLayoutIn LagrangeFieldChoices.canonical
        (LagrangeFieldChoices.canonical.stageBasis jStar) data ↔ S.HasEntryLayout data :=
  (summaryLayoutIn_stageBasis S _ data).trans (summaryLayoutWith_canonical S data)

/-- `lem:block-summary` at the canonical choices, with the coordinates in the powers of the
canonical generator. -/
example (h : Statements.lem_block_summary) :
    ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
      ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet],
        2 ≤ Fintype.card Alphabet →
      ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels),
        data.Valid (stageProjection j) →
        (∃ S : BlockSummaryFamily Alphabet labels, S.Valid data ∧ S.HasEntryLayout data) ∧
        ∀ S : BlockSummaryFamily Alphabet labels, S.HasEntryLayout data → S.Valid data := by
  intro j jStar h1 h2 A _ _ hA labels data hd
  have hd' : data.ValidWith LagrangeFieldChoices.canonical
      (LagrangeFieldChoices.canonical.stageProjection j) :=
    (truncationValidWith_canonical data _).mpr hd
  obtain ⟨⟨S, hS, hL⟩, hall⟩ := h LagrangeFieldChoices.canonical j jStar h1 h2 A hA
    (LagrangeFieldChoices.canonical.stageBasis jStar) labels data hd'
  refine ⟨⟨S, (summaryValidWith_canonical S data).mp hS,
    (summaryLayoutIn_canonical S data).mp hL⟩, fun S hL => ?_⟩
  exact (summaryValidWith_canonical S data).mp (hall S ((summaryLayoutIn_canonical S data).mpr hL))

open Classical in
/-- `lem:tabulated-answer` at the canonical choices. -/
example (h : Statements.lem_tabulated_answer) :
    ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
      ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet],
        2 ≤ Fintype.card Alphabet →
      ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels)
        (h : data.Valid (stageProjection j)) (S : BlockSummaryFamily Alphabet labels),
        S.Valid data →
      ∀ ξ : (Fin (lagrangeWidth j) → Alphabet) → F2,
        (∀ (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
            (c : TableCoordinate Alphabet (lagrangeAnswerDictionary j)),
          designAnswer (lagrangeTower j) ξ Y c =
            ∑ p ∈ Finset.univ.filter (fun p => tabulationCoordinate h.labels_valid p = c),
              tabulatedDatabase S ξ (tabulationReadAddress S Y p)) ∧
        Fintype.card (TabulationPair Alphabet labels) ≤
          tabulationPairBound j jStar (Fintype.card Alphabet) ∧
        Fintype.card (Fin (truncationBlocks j jStar) →
            Bits (summaryLength jStar (Fintype.card Alphabet))) =
          2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)) := by
  intro j jStar h1 h2 A _ _ hA labels data hd S hS ξ
  have hd' : data.ValidWith LagrangeFieldChoices.canonical
      (LagrangeFieldChoices.canonical.stageProjection j) :=
    (truncationValidWith_canonical data _).mpr hd
  have := h LagrangeFieldChoices.canonical j jStar h1 h2 A hA labels data hd' S
    ((summaryValidWith_canonical S data).mpr hS) ξ
  simpa only [lagrangeTowerWith_canonical] using this

open Classical in
/-- `lem:child-task` at the canonical choices. -/
example (h : Statements.lem_child_task) :
    ∀ (DB Alphabet X I O : Type) [Finite DB] [Fintype Alphabet]
      [Fintype X] [DecidableEq X] [Fintype I] [Fintype O],
      2 ≤ Fintype.card Alphabet →
      ∀ e : ℕ, 1 ≤ Fintype.card X → 1 ≤ e → 1 ≤ Fintype.card O →
      ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
      ∀ (D : ℕ) (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
        (task : PolynomialSelectorTask DB Alphabet X I O D),
        task.hasSelectorDegree e →
        let Query := MaskCoordinate X e (lagrangeQueryCap j)
        let Output := O × MaskCoordinate X e j
        let U := lagrangeQueryDictionary j
        let A := lagrangeAnswerDictionary j
        let d := truncationBlocks j jStar
        ∀ (answer : DB → (Query → F2) → (Output → F2)),
          task.isMaskedAnswer (lagrangeTower j) hD diamond U A answer →
          ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels)
            (hData : data.Valid (stageProjection j))
            (summaries : BlockSummaryFamily Alphabet labels),
            summaries.Valid data →
            let ChildAlphabet := Fin (lagrangeWidth jStar) → Alphabet
            let ChildComponent := I × TabulationPair Alphabet labels
            Fintype.card ChildComponent ≤ Fintype.card I *
              tabulationPairBound j jStar (Fintype.card Alphabet) ∧
            ∃ child : PolynomialSelectorTask DB ChildAlphabet Query ChildComponent Output d,
              task.isMaskedChild hD diamond hData.labels_valid summaries answer child := by
  intro DB A X I O _ _ _ _ _ _ hA e hX he hO j jStar h1 h2 D hD diamond task hdeg _ _ _ _ _ answer
    hans labels data hd S hS
  have hd' : data.ValidWith LagrangeFieldChoices.canonical
      (LagrangeFieldChoices.canonical.stageProjection j) :=
    (truncationValidWith_canonical data _).mpr hd
  have hans' : task.isMaskedAnswer (lagrangeTowerWith LagrangeFieldChoices.canonical j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer := by
    rw [lagrangeTowerWith_canonical]; exact hans
  exact h LagrangeFieldChoices.canonical DB A X I O hA e hX he hO j jStar h1 h2 D hD diamond task
    hdeg answer hans' labels data hd' S ((summaryValidWith_canonical S data).mpr hS)

open Classical in
/-- `lem:leaf-table` at the canonical choices. -/
example (h : Statements.lem_leaf_table) :
    ∀ (DB Alphabet X I O : Type) [Finite DB] [Fintype Alphabet]
      [Fintype X] [DecidableEq X] [Fintype I] [Fintype O],
      2 ≤ Fintype.card Alphabet →
      ∀ e : ℕ, 1 ≤ Fintype.card X → 1 ≤ e → 1 ≤ Fintype.card O →
      ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
      ∀ (D : ℕ) (hD : D ≤ lagrangeWidth j) (diamond : Alphabet)
        (task : PolynomialSelectorTask DB Alphabet X I O D),
        task.hasSelectorDegree e →
        let Query := MaskCoordinate X e (lagrangeQueryCap j)
        let Output := O × MaskCoordinate X e j
        let U := lagrangeQueryDictionary j
        let A := lagrangeAnswerDictionary j
        ∀ (answer : DB → (Query → F2) → (Output → F2)),
          task.isMaskedAnswer (lagrangeTower j) hD diamond U A answer →
          ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels)
            (hData : data.Valid (stageProjection j))
            (summaries : BlockSummaryFamily Alphabet labels), summaries.Valid data →
              ∃ (server : DepirStoredServer DB) (gates : ℕ)
                (queryCoord : Query ≃ Fin server.queryLength)
                (answerCoord : Output ≃ Fin server.answerLength),
                server.storedLength ≤ Fintype.card (I × TabulationPair Alphabet labels) *
                  2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)) ∧
                task.tabulatesMaskedAnswer hD diamond hData.labels_valid summaries answer
                  server gates queryCoord answerCoord ∧
                ReadsWithXor server.prep (fun db => server.answer (server.prep db))
                  (Fintype.card (I × TabulationPair Alphabet labels)) gates := by
  intro DB A X I O _ _ _ _ _ _ hA e hX he hO j jStar h1 h2 D hD diamond task hdeg _ _ _ _ answer
    hans labels data hd S hS
  have hd' : data.ValidWith LagrangeFieldChoices.canonical
      (LagrangeFieldChoices.canonical.stageProjection j) :=
    (truncationValidWith_canonical data _).mpr hd
  have hans' : task.isMaskedAnswer (lagrangeTowerWith LagrangeFieldChoices.canonical j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer := by
    rw [lagrangeTowerWith_canonical]; exact hans
  exact h LagrangeFieldChoices.canonical DB A X I O hA e hX he hO j jStar h1 h2 D hD diamond task
    hdeg answer hans' labels data hd' S ((summaryValidWith_canonical S data).mpr hS)

end Canonical

section Nodes

/-- The stage field `E_j` has `2^(4(j+1))` elements. -/
theorem stageField_natCard (j : ℕ) : Nat.card (StageField j) = 2 ^ stageFieldDegree j :=
  GaloisField.card 2 _ (by unfold stageFieldDegree; omega)

/-- Every size up to `2^(4(j+1))` is the size of a set of elements of `E_j`. -/
theorem exists_stageField_finset (j k : ℕ) (hk : k ≤ 2 ^ stageFieldDegree j) :
    ∃ s : Finset (StageField j), s.card = k := by
  classical
  have : Fintype (StageField j) := Fintype.ofFinite _
  have hcard : k ≤ (univ : Finset (StageField j)).card := by
    rw [card_univ, ← Nat.card_eq_fintype_card, stageField_natCard]
    exact hk
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq hcard
  exact ⟨s, hs⟩

/-- The size `1 + (2^j+1)(ℓ-1)` of `Ξ_ℓ` fits in `E_j` for `ℓ ≤ 2j - 1`. -/
theorem loweringNodes_le (j ℓ : ℕ) (hℓ : ℓ ≤ 2 * j - 1) :
    1 + (2 ^ j + 1) * (ℓ - 1) ≤ 2 ^ stageFieldDegree j := by
  unfold stageFieldDegree
  have h1 : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
  have h2 : ℓ - 1 ≤ 2 ^ (j + 1) := by
    have := Nat.lt_two_pow_self (n := j); rw [pow_succ]; omega
  have h3 : (2 ^ j + 1) * (ℓ - 1) ≤ 2 ^ (j + 1) * 2 ^ (j + 1) := Nat.mul_le_mul h1 h2
  have h4 : 2 ^ (j + 1) * 2 ^ (j + 1) * 2 ≤ 2 ^ (4 * (j + 1)) := by
    rw [← pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 1 ≤ 2 ^ (j + 1) * 2 ^ (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- The size `1 + 2^j(m_{j+1}-1)` of `Ξ'` fits in `E_j`. -/
theorem childNodes_le (j : ℕ) :
    1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) ≤ 2 ^ stageFieldDegree j := by
  unfold stageFieldDegree
  have h1 : 4 * (j + 1 + 1) - 1 + 1 ≤ 2 ^ (j + 1) * 4 := by
    have := Nat.lt_two_pow_self (n := j + 1); omega
  have h2 : 1 + 2 ^ j * (4 * (j + 1 + 1) - 1) ≤ 2 ^ j * (2 ^ (j + 1) * 4) := by
    have h3 : 2 ^ j * (4 * (j + 1 + 1) - 1 + 1) ≤ 2 ^ j * (2 ^ (j + 1) * 4) :=
      Nat.mul_le_mul_left _ h1
    have h4 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [Nat.mul_add, mul_one] at h3
    omega
  have h5 : 2 ^ j * (2 ^ (j + 1) * 4) = 2 ^ (2 * j + 3) := by
    rw [show 2 * j + 3 = j + (j + 1) + 2 by omega, pow_add, pow_add]
    ring
  rw [h5] at h2
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- A node choice with the sizes of `lem:lowering-interp` and `lem:two-children`: the sizes
are cut off at the size of the field, which they reach only outside the ranges that
`NodeChoice.Valid` constrains. -/
noncomputable def fittingNodeChoice : NodeChoice where
  lowering j ℓ := (exists_stageField_finset j (min (1 + (2 ^ j + 1) * (ℓ - 1))
    (2 ^ stageFieldDegree j)) (min_le_right _ _)).choose
  child j := (exists_stageField_finset j (min (1 + 2 ^ j * (stageFieldDegree (j + 1) - 1))
    (2 ^ stageFieldDegree j)) (min_le_right _ _)).choose

/-- A valid node choice exists. -/
theorem fittingNodeChoice_valid : fittingNodeChoice.Valid := by
  refine ⟨fun j ℓ _ _ hℓ => ?_, fun j _ => ?_⟩
  · rw [fittingNodeChoice, (exists_stageField_finset j _ (min_le_right _ _)).choose_spec,
      min_eq_left (loweringNodes_le j ℓ hℓ)]
  · rw [fittingNodeChoice, (exists_stageField_finset j _ (min_le_right _ _)).choose_spec,
      min_eq_left (childNodes_le j)]

/-- The hypothesis on the node sets in the first part of `lem:depir-tree` can hold. -/
example : ∃ nodes : ℕ → NodeChoice, ∀ j, (nodes j).Valid :=
  ⟨fun _ => fittingNodeChoice, fun _ => fittingNodeChoice_valid⟩

end Nodes

end DesignPIR.Sanity
