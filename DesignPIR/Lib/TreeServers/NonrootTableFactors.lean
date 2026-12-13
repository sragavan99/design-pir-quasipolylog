import DesignPIR.Lib.TreeServers.SelectorProductSetup

/-! Interpret selected nonroot coefficient rows as one padded child table entry. -/

namespace DesignPIR.Lib.TreeServers

open Finset SummariesAlt TreeClient RamKit

set_option autoImplicit false

section FactorRows

variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
  [DecidableEq Alphabet] {D e j jStar childStage N : ℕ} {labels : TruncationLabels j jStar}
  (task : PolynomialSelectorTask DB Alphabet X I O D)
  (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
  (S : BlockSummaryFamily Alphabet labels) (κ : I) (p : TabulationPair Alphabet labels)
  (hChild : truncationBlocks j jStar ≤ lagrangeWidth childStage)
  (childDiamond : Fin (lagrangeWidth jStar) → Alphabet)
  (position : SelectorTarget X e j ≃ Fin N)

/-- Binary colex coefficients for a selected factor of the padded child task.
Genuine positions use the nonroot selector rows. Padding positions use constant rows. -/
noncomputable def nonrootTableFactorBits (ν : Fin (lagrangeWidth childStage))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) : Bits (maskLength N (2 ^ jStar)) :=
  fun t => cubeCoeff
    (fun x => padSelectors hChild childDiamond
      ((TreeTasks.maskedChild (e := e) task hD diamond hLabels S).selectors x (κ, p)) ν σ)
    (((selectorOrdinal position (2 ^ jStar)).symm t).val)

/-- The same bit coefficients embedded into the field used by the prepared product. -/
noncomputable def nonrootTableCoefficients (productStage : ℕ) (ν : Fin (lagrangeWidth childStage))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (t : Fin (maskLength N (2 ^ jStar))) :
    StageField productStage :=
  algebraMap F2 (StageField productStage)
    (nonrootTableFactorBits task hD diamond hLabels S κ p hChild childDiamond position ν σ t)

/-- At a genuine child position, the bits are exactly the row of
`nonroot_selector_row_execBounded`. -/
theorem nonroot_table_factor_bits_active (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) :
    nonrootTableFactorBits task hD diamond hLabels S κ p hChild childDiamond position
      (Fin.castLE hChild ν) σ =
    fun t => cubeCoeff
      (fun x => (TreeTasks.maskedChild (e := e) task hD diamond hLabels S).selectors x (κ, p) ν σ)
      (((selectorOrdinal position (2 ^ jStar)).symm t).val) := by
  have hCast : Fin.cast (Nat.add_sub_of_le hChild).symm (Fin.castLE hChild ν) =
      Fin.castAdd (lagrangeWidth childStage - truncationBlocks j jStar) ν := Fin.ext rfl
  funext t
  simp only [nonrootTableFactorBits, padSelectors, hCast, Fin.addCases_left]

/-- A padded position contributes a single constant coefficient, at ordinal zero.
That coefficient indicates equality with the child padding letter. -/
theorem nonroot_table_factor_bits_padding (ν : Fin (lagrangeWidth childStage))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (hPad : truncationBlocks j jStar ≤ ν.val) :
    nonrootTableFactorBits task hD diamond hLabels S κ p hChild childDiamond position ν σ =
      fun t => if t.val = 0 ∧ σ = childDiamond then 1 else 0 := by
  let q : Fin (lagrangeWidth childStage - truncationBlocks j jStar) :=
    ⟨ν.val - truncationBlocks j jStar, by have := ν.isLt; omega⟩
  have hCast : Fin.cast (Nat.add_sub_of_le hChild).symm ν =
      Fin.natAdd (truncationBlocks j jStar) q := by
    apply Fin.ext
    change ν.val = truncationBlocks j jStar + (ν.val - truncationBlocks j jStar)
    omega
  funext t
  let ord := selectorOrdinal position (2 ^ jStar)
  let empty : MaskCoordinate (SelectorTarget X e j) 1 (2 ^ jStar) := ⟨∅, by simp⟩
  have hEmpty : (ord empty).val = 0 := selectorOrdinal_empty_val position
  have hZero : (ord.symm t).val = ∅ ↔ t.val = 0 := by
    constructor
    · intro h
      have he : ord.symm t = empty := Subtype.ext h
      exact (congrArg Fin.val ((ord.apply_symm_apply t).symm.trans (congrArg ord he))).trans hEmpty
    · intro h
      have he : t = ord empty := Fin.ext (h.trans hEmpty.symm)
      rw [he, Equiv.symm_apply_apply]
  simp only [nonrootTableFactorBits, padSelectors, hCast, Fin.addCases_right, pointSelectors]
  by_cases h : σ = childDiamond
  · simp only [h, and_true]
    change cubeCoeff (fun _ : SelectorTarget X e j → F2 => 1) (ord.symm t).val = _
    rw [show (fun _ : SelectorTarget X e j → F2 => 1) =
        cubeMono (∅ : Finset (SelectorTarget X e j)) by funext x; simp [cubeMono],
      BooleanCube.cubeCoeff_cubeMono]
    simp only [hZero]
  · simp [h, cubeCoeff]

/-- A stored binary row is already encoded for any product field. -/
theorem nonroot_table_factor_at_iff (productStage row : ℕ) (mem : ℕ → ℕ)
    (ν : Fin (lagrangeWidth childStage)) (σ : Fin (lagrangeWidth jStar) → Alphabet) :
    SelectorFactorsAt
      ([⟨row, 2 ^ jStar, nonrootTableCoefficients task hD diamond hLabels S κ p hChild
        childDiamond position productStage ν σ⟩] : List (SelectorFactor N productStage)) mem ↔
    BitsAt row mem (nonrootTableFactorBits task hD diamond hLabels S κ p hChild childDiamond position ν σ) := by
  constructor
  · intro h t
    exact (h _ (List.mem_singleton_self _) t).trans (stage_word_algebra_map_bit _ _)
  · intro h f hf t
    obtain rfl := List.mem_singleton.mp hf
    exact (h t).trans (stage_word_algebra_map_bit _ _).symm

/-- The ordered rows emitted for a selected child coordinate, followed by the identity
row, evaluate to its exact padded selector-table entry. -/
theorem nonroot_table_factors_product_eq_table {data : TruncationData labels} (hS : S.Valid data)
    (productStage row oneBase : ℕ) (a : TableCoordinate (Fin (lagrangeWidth jStar) → Alphabet)
      (lagrangeQueryDictionary childStage))
    (record : Fin (lagrangeWidth childStage) → Fin (lagrangeWidth jStar) → Alphabet)
    (hRecord : ∀ ν : a.1.val, record ν = a.2 ν) (bits : Fin N → F2) :
    let coeff := nonrootTableCoefficients (childStage := childStage)
      task hD diamond hLabels S κ p hChild childDiamond position productStage
    let factors := selectedFactorRows (N := N) (cap := 2 ^ jStar) (j := productStage)
      coeff row (selectorPairsOfRecord record a.1.val)
    selectorPrepProduct (factors ++ [constantSelectorFactor oneBase 1]) bits =
      algebraMap F2 (StageField productStage)
        (selectorVector (padSelectors hChild childDiamond
          ((TreeTasks.maskedChild (e := e) task hD diamond hLabels S).selectors (bits ∘ position) (κ, p))) a) := by
  let child := TreeTasks.maskedChild (e := e) task hD diamond hLabels S
  have hDec : (inferInstance : DecidableEq Alphabet) = Classical.decEq Alphabet :=
    Subsingleton.elim _ _
  have hSClassical : @BlockSummaryFamily.Valid Alphabet inferInstance (Classical.decEq Alphabet)
      j jStar labels S data := by
    rw [← hDec]
    exact hS
  have hDegree := TreeTasks.maskedChild_hasSelectorDegree (e := e) (data := data) (S := S)
    task hD diamond hLabels hSClassical
  have hEval := selected_factor_rows_product_eq_table (row := row) (oneBase := oneBase)
    (X := SelectorTarget X e j) (e := 2 ^ jStar) (j := productStage)
    child hChild childDiamond (κ, p) position a
    hDegree record hRecord bits
  dsimp only at hEval ⊢
  delta nonrootTableCoefficients nonrootTableFactorBits
  simpa only [uniformPaddedSelectorFactor, child, selectorDictionary, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.subtype_apply] using hEval

end FactorRows

end DesignPIR.Lib.TreeServers
