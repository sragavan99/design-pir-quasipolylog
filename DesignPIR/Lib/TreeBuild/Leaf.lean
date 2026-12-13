import DesignPIR.Lib.Block.Tabulation
import DesignPIR.Lib.TreeTasks.MaskedAnswer
import DesignPIR.Lib.TreeTasks.WeightedXor

/-! The padded tabulation at a leaf of the masked server tree. -/

namespace DesignPIR.Lib.TreeBuild

open Finset

variable {DB Alphabet X I O : Type} [Fintype Alphabet] {j jStar e D q a c : ℕ}

/-- Coordinates for the messages and padded component regions of a leaf. -/
structure LeafLayout (Alphabet X I O : Type) [Fintype Alphabet] {j jStar : ℕ}
    (e q a c : ℕ) (stage : DepirStageData j jStar) where
  queryCoord : MaskCoordinate X e (lagrangeQueryCap j) ≃ Fin q
  answerCoord : (O × MaskCoordinate X e j) ≃ Fin a
  componentCoord : (I × TabulationPair Alphabet stage.labels) ↪ Fin c

/-- The numerical value of a summary string, with its first bit least significant. -/
def leafSummaryCode {μ : ℕ} : Bits μ ≃ Fin (2 ^ μ) :=
  (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv 2).toEquiv.symm).trans finFunctionFinEquiv

theorem leafSummaryCode_val {μ : ℕ} (h : Bits μ) :
    (leafSummaryCode h).val = ∑ i : Fin μ, (h i).val * 2 ^ (i : ℕ) := rfl

/-- Summary tuples are numbered with the first block as the least significant digit. -/
def leafSummaryTupleCode {d μ : ℕ} : (Fin d → Bits μ) ≃ Fin (2 ^ (d * μ)) :=
  (Equiv.arrowCongr (Equiv.refl _) leafSummaryCode).trans
    (finFunctionFinEquiv.trans (finCongr (by rw [← pow_mul, Nat.mul_comm])))

theorem leafSummaryTupleCode_apply {d μ : ℕ} (h : Fin d → Bits μ) :
    leafSummaryTupleCode h =
      Fin.cast (by rw [← pow_mul, Nat.mul_comm]) (finFunctionFinEquiv (leafSummaryCode ∘ h)) := rfl

theorem leafSummaryTupleCode_val {d μ : ℕ} (h : Fin d → Bits μ) :
    (leafSummaryTupleCode h).val =
      ∑ ν : Fin d, (leafSummaryCode (h ν)).val * (2 ^ μ) ^ (ν : ℕ) := rfl

variable {stage : DepirStageData j jStar}

/-- A component determines a contiguous region, and the summary tuple determines its offset. -/
def leafAddress (layout : LeafLayout Alphabet X I O e q a c stage) :
    (I × TabulationAddress Alphabet stage.labels) ↪
      Fin (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))) :=
  ((Equiv.prodAssoc I (TabulationPair Alphabet stage.labels) _).symm.toEmbedding.trans
    (layout.componentCoord.prodMap leafSummaryTupleCode.toEmbedding)).trans finProdFinEquiv.toEmbedding

theorem leafAddress_apply (layout : LeafLayout Alphabet X I O e q a c stage)
    (κ : I) (p : TabulationPair Alphabet stage.labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) :
    leafAddress layout (κ, p, h) =
      finProdFinEquiv (layout.componentCoord (κ, p), leafSummaryTupleCode h) := rfl

theorem leafAddress_val (layout : LeafLayout Alphabet X I O e q a c stage)
    (κ : I) (p : TabulationPair Alphabet stage.labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) :
    (leafAddress layout (κ, p, h)).val =
      (layout.componentCoord (κ, p)).val *
        2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)) +
      (leafSummaryTupleCode h).val := by
  change _ + _ * _ = _ * _ + _
  ac_rfl

/-- A stored position is in use exactly when its region names an actual component. -/
theorem leafAddress_mem_range_iff (layout : LeafLayout Alphabet X I O e q a c stage)
    (k : Fin c)
    (offset : Fin (2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))) :
    finProdFinEquiv (k, offset) ∈ Set.range (leafAddress layout) ↔
      k ∈ Set.range layout.componentCoord := by
  constructor
  · rintro ⟨⟨κ, p, h⟩, heq⟩
    rw [leafAddress_apply] at heq
    exact ⟨(κ, p), congrArg Prod.fst (finProdFinEquiv.injective heq)⟩
  · rintro ⟨⟨κ, p⟩, heq⟩
    refine ⟨(κ, p, leafSummaryTupleCode.symm offset), ?_⟩
    rw [leafAddress_apply, heq, Equiv.apply_symm_apply]

open Classical in
/-- Preprocess the tabulated regions and set all unused component regions to zero. -/
noncomputable def leafPrep (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : DB) :
    Bits (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))) :=
  fun i =>
    if hi : i ∈ Set.range (leafAddress layout) then
      let (κ, addr) := hi.choose
      tabulatedDatabase summaries (padArray hD diamond (task.arrays db κ)) addr
    else 0

open Classical in
theorem leafPrep_apply (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : DB)
    (κ : I) (addr : TabulationAddress Alphabet stage.labels) :
    leafPrep task hD diamond stage summaries layout db (leafAddress layout (κ, addr)) =
      tabulatedDatabase summaries (padArray hD diamond (task.arrays db κ)) addr := by
  have hi : leafAddress layout (κ, addr) ∈ Set.range (leafAddress layout) := ⟨_, rfl⟩
  have h : hi.choose = (κ, addr) := (leafAddress layout).injective hi.choose_spec
  rw [leafPrep, dite_eq_left hi, h]

theorem leafPrep_eq_zero (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : DB) {i}
    (hi : i ∉ Set.range (leafAddress layout)) :
    leafPrep task hD diamond stage summaries layout db i = 0 := by
  rw [leafPrep, dite_eq_right hi]

open Classical in
/-- Read an entry of an occupied component region at its numerical summary offset. -/
theorem leafPrep_region_apply (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : DB)
    (κ : I) (p : TabulationPair Alphabet stage.labels)
    (offset : Fin (2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))) :
    leafPrep task hD diamond stage summaries layout db
      (finProdFinEquiv (layout.componentCoord (κ, p), offset)) =
        tabulatedDatabase summaries (padArray hD diamond (task.arrays db κ))
          (p, leafSummaryTupleCode.symm offset) := by
  simpa only [leafAddress_apply, Equiv.apply_symm_apply] using
    leafPrep_apply task hD diamond stage summaries layout db κ (p, leafSummaryTupleCode.symm offset)

/-- Every summary offset of an unused component region is padding. -/
theorem leafPrep_region_eq_zero (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) (db : DB)
    (k : Fin c) (hk : k ∉ Set.range layout.componentCoord)
    (offset : Fin (2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))) :
    leafPrep task hD diamond stage summaries layout db (finProdFinEquiv (k, offset)) = 0 :=
  leafPrep_eq_zero task hD diamond stage summaries layout db
    (fun hi => hk ((leafAddress_mem_range_iff layout k offset).mp hi))

variable [Fintype X] [DecidableEq X]

open Classical in
/-- The address of a single probe, using the masked table and the supplied block summaries. -/
noncomputable def leafReadAddress (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (query : Bits q) (κ : I) (p : TabulationPair Alphabet stage.labels) :
    Fin (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))) :=
  leafAddress layout (κ, tabulationReadAddress summaries
    (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ
      (fun s => query (layout.queryCoord s))) p)

variable [Fintype I]

/-- Circuit input numbers enumerate exactly the child components that the leaf reads. -/
noncomputable def leafInputCoord (stage : DepirStageData j jStar) :
    (I × TabulationPair Alphabet stage.labels) ≃
      Fin (Fintype.card (I × TabulationPair Alphabet stage.labels)) :=
  Fintype.equivFin _

open Classical in
/-- The decoding coefficient for a given circuit output and read bit. -/
noncomputable def leafWeight (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (out : Fin a) (i : Fin (Fintype.card (I × TabulationPair Alphabet stage.labels))) : F2 :=
  let (o, s) := layout.answerCoord.symm out
  let (κ, p) := (leafInputCoord (I := I) stage).symm i
  task.decodingCoefficient hD diamond o κ (tabulationCoordinate stage.valid.labels_valid p) s.val

/-- The leaf reads one bit per real component and applies the fixed decoding weights. -/
noncomputable def leafAnswer (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (stored : Bits (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (query : Bits q) : Bits a :=
  (TreeTasks.weightedSumCircuit (leafWeight task hD diamond stage layout)).eval fun i =>
    let (κ, p) := (leafInputCoord (I := I) stage).symm i
    stored (leafReadAddress task hD diamond stage summaries layout query κ p)

/-- The server for a leaf, with one summary table per component slot. -/
noncomputable def leafServer (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage) : DepirStoredServer DB where
  storedLength := c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))
  queryLength := q
  answerLength := a
  prep := leafPrep task hD diamond stage summaries layout
  answer := leafAnswer task hD diamond stage summaries layout

omit [Fintype X] in
open Classical in
theorem leafCircuit_eval (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (input : Bits (Fintype.card (I × TabulationPair Alphabet stage.labels)))
    (o : O) (s : MaskCoordinate X e j) :
    (TreeTasks.weightedSumCircuit (leafWeight task hD diamond stage layout)).eval input
      (layout.answerCoord (o, s)) =
      ∑ κ, ∑ p : TabulationPair Alphabet stage.labels,
        task.decodingCoefficient hD diamond o κ (tabulationCoordinate stage.valid.labels_valid p) s.val *
          input (leafInputCoord stage (κ, p)) := by
  rw [TreeTasks.weightedSumCircuit_eval]
  symm
  calc
    _ = ∑ kp : I × TabulationPair Alphabet stage.labels,
        task.decodingCoefficient hD diamond o kp.1 (tabulationCoordinate stage.valid.labels_valid kp.2)
          s.val * input (leafInputCoord stage kp) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv (leafInputCoord stage)
      rintro ⟨κ, p⟩
      simp only [leafWeight, Equiv.symm_apply_apply]

open Classical in
/-- The server answer on arbitrary storage is the weighted sum of the bits at its read addresses. -/
theorem leafAnswer_apply (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    (stored : Bits (c * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (query : Bits q) (o : O) (s : MaskCoordinate X e j) :
    leafAnswer task hD diamond stage summaries layout stored query (layout.answerCoord (o, s)) =
      ∑ κ, ∑ p : TabulationPair Alphabet stage.labels,
        task.decodingCoefficient hD diamond o κ (tabulationCoordinate stage.valid.labels_valid p) s.val *
          stored (leafReadAddress task hD diamond stage summaries layout query κ p) := by
  rw [leafAnswer, leafCircuit_eval]
  simp only [Equiv.symm_apply_apply]

variable [Fintype O]

open Classical in
/-- The concrete leaf follows the masked tabulation interface with one probe per child component. -/
theorem leafServer_tabulates (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (stage : DepirStageData j jStar)
    (summaries : BlockSummaryFamily Alphabet stage.labels)
    (layout : LeafLayout Alphabet X I O e q a c stage)
    {answer : DB → (MaskCoordinate X e (lagrangeQueryCap j) → F2) → (O × MaskCoordinate X e j → F2)}
    (hAnswer : task.isMaskedAnswer (lagrangeTower j) hD diamond
      (lagrangeQueryDictionary j) (lagrangeAnswerDictionary j) answer)
    (hSummaries : summaries.Valid stage.data) :
    task.tabulatesMaskedAnswer hD diamond stage.valid.labels_valid summaries answer
      (leafServer task hD diamond stage summaries layout)
      (a * Fintype.card (I × TabulationPair Alphabet stage.labels)) layout.queryCoord layout.answerCoord := by
  let C := TreeTasks.weightedSumCircuit (leafWeight task hD diamond stage layout)
  refine ⟨le_rfl, leafAddress layout, leafInputCoord stage, C, ?_, ?_, ?_, ?_, ?_⟩
  · exact leafPrep_apply task hD diamond stage summaries layout
  · exact fun db _ => leafPrep_eq_zero task hD diamond stage summaries layout db
  · intro stored query
    rfl
  · exact leafCircuit_eval task hD diamond stage layout
  · intro db query output
    obtain ⟨o, s⟩ := output
    change leafAnswer task hD diamond stage summaries layout
      (leafPrep task hD diamond stage summaries layout db)
      (fun i : Fin q => query (layout.queryCoord.symm i)) (layout.answerCoord (o, s)) =
        answer db query (o, s)
    rw [leafAnswer_apply, TreeTasks.maskedAnswer_eq_sum_tabulated task hD diamond stage.valid.labels_valid summaries
        answer hAnswer (Block.designAnswer_eq_sum_tabulated stage.valid summaries hSummaries)]
    refine sum_congr rfl fun κ _ => sum_congr rfl fun p _ => ?_
    simp only [Equiv.symm_apply_apply, leafReadAddress, leafPrep_apply]

end DesignPIR.Lib.TreeBuild
