import DesignPIR.Lib.RTreeTime.DirectRecordRowCalls

/-! Connect the prepared factor arrays and final projected record to the terminal product. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit TreeBuild TreeServers RAddr

/-- The scanner registers and the three immutable terminal arrays of a prepared component. -/
structure DirectRecordTerminalTables {Alphabet : Type} [Fintype Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (W L : ℕ)
    (address : TabulationAddress Alphabet labels)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar) (x : Data 64) : Prop where
  count : x.regs 60 = truncationBlocks j jStar
  answer : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 57 + ν.val) =
    terminalAnswerMask ((labels.path address.1.1).terminalAnswerSet ν)
  scalar : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 58 + ν.val) = stageWord jStar (ζ ν)
  summary : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 59 + ν.val) =
    (leafSummaryCode (address.2 ν)).val
  answer_end : x.regs 57 + truncationBlocks j jStar ≤ L
  scalar_end : x.regs 58 + truncationBlocks j jStar ≤ L
  summary_end : x.regs 59 + truncationBlocks j jStar ≤ L
  answer_fit : Fits W (x.regs 57 + truncationBlocks j jStar)
  scalar_fit : Fits W (x.regs 58 + truncationBlocks j jStar)
  summary_fit : Fits W (x.regs 59 + truncationBlocks j jStar)

private theorem direct_record_terminal_tables_call {Alphabet : Type} [Fintype Alphabet]
    {W L j jStar wordBits capacity : ℕ} {labels : TruncationLabels j jStar}
    {address : TabulationAddress Alphabet labels}
    {wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)}
    {words : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet}
    {ζ : Fin (truncationBlocks j jStar) → StageField jStar}
    {keep : ℕ → Prop} {inB : Bool} {x : Data 64}
    (tables : DirectRecordTerminalTables W L address ζ x)
    (buffers : DirectRecordBuffers W L keep capacity x)
    (hCapacity : truncationBlocks j jStar ≤ capacity)
    (hWords : ∀ ν : Fin (truncationBlocks j jStar),
      x.mem (x.regs (directRecordBufferReg inB) + ν.val) = (wordCode (words ν)).val)
    (hStage : stageFieldDegree jStar < W)
    (hCoefficient : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits))
    (y : Data 64) (hMemory : y.mem = x.mem)
    (hCopy : ∀ i, y.regs (directProductTargets i) = x.regs (directProductSources inB i)) :
    WideBlockProductCall W L wordCode address.1 address.2 words ζ (y.comap directBlockBank) := by
  have hCount : (y.comap directBlockBank).regs 14 = x.regs 60 := hCopy 0
  have hAnswer : (y.comap directBlockBank).regs 15 = x.regs 57 := hCopy 1
  have hScalar : (y.comap directBlockBank).regs 16 = x.regs 58 := hCopy 2
  have hSummary : (y.comap directBlockBank).regs 17 = x.regs 59 := hCopy 3
  have hWord : (y.comap directBlockBank).regs 18 = x.regs (directRecordBufferReg inB) := hCopy 4
  have hWordLe : x.regs (directRecordBufferReg inB) + truncationBlocks j jStar ≤
      x.regs 56 + capacity := by
    have hSeparated := buffers.separated
    cases inB <;> simp [directRecordBufferReg] <;> omega
  have hMem : (y.comap directBlockBank).mem = x.mem := hMemory
  refine ⟨hCount.trans tables.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hStage, hCoefficient⟩
  · simpa only [hAnswer, hMem] using tables.answer
  · simpa only [hScalar, hMem] using tables.scalar
  · simpa only [hSummary, hMem] using tables.summary
  · simpa only [hWord, hMem] using hWords
  · simpa only [hAnswer] using tables.answer_end
  · simpa only [hScalar] using tables.scalar_end
  · simpa only [hSummary] using tables.summary_end
  · simpa only [hWord] using hWordLe.trans buffers.end_bound
  · simpa only [hAnswer] using tables.answer_fit
  · simpa only [hScalar] using tables.scalar_fit
  · simpa only [hSummary] using tables.summary_fit
  · simpa only [hWord] using buffers.end_fit.of_le hWordLe

/-- Execute the terminal product directly on the final projected buffer of a matching record. -/
theorem direct_record_terminal_call_execBounded
    {n J jStar j e D W L capacity record : ℕ} {Alphabet X I O : Type}
    [Fintype Alphabet] [Nonempty Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    {labels : TruncationLabels j jStar} {x : Data 64} {keep : ℕ → Prop} {inB : Bool}
    (path : TreeArrayPath n J jStar j e task diamond)
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (κ : I) (address : TabulationAddress Alphabet labels) (i : Fin n)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    {words : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet}
    (tables : DirectRecordTerminalTables W L address ζ x)
    (buffers : DirectRecordBuffers W L keep capacity x)
    (hCapacity : truncationBlocks j jStar ≤ capacity)
    (hWords : directRecordTerminalWords path κ address i = some words)
    (hRecord : record = (recordCode (childLetterCoord (pathLetterCoord path)) words).val)
    (hCells : ∀ g < truncationBlocks j jStar,
      x.mem (x.regs (directRecordBufferReg inB) + g) =
        recordDigit record (pathLetterBits path * lagrangeWidth jStar) g)
    (hFunctional : ∀ ν c, data.functional address.1.1 ν c = stageProjection jStar (ζ ν * c))
    (hStage : stageFieldDegree jStar < W)
    (hCoefficient : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet)
      (pathLetterBits path * lagrangeWidth jStar))) :
    ∃ y, ExecBounded W L
        (directRecordProductCode layout (childLetterCoord (pathLetterCoord path)) inB) x y
        (wideBlockProductTime jStar (Fintype.card Alphabet)
          (pathLetterBits path * lagrangeWidth jStar) (truncationBlocks j jStar) + 7) ∧
      y.regs directRecordResultReg =
        (∏ ν, (Block.summaryFamily data layout address.1 ν).evaluate (address.2 ν) (words ν)).val ∧
      DirectRecordFrame keep x y := by
  let wordCode := childLetterCoord (pathLetterCoord path) (jStar := jStar)
  have hWordCells (ν : Fin (truncationBlocks j jStar)) :
      x.mem (x.regs (directRecordBufferReg inB) + ν.val) = (wordCode (words ν)).val := by
    rw [hCells ν.val ν.isLt, hRecord]
    exact record_digit_code wordCode words ν
  exact direct_record_product_code_execBounded data layout wordCode address.1 address.2 words ζ
    inB keep (direct_record_terminal_tables_call tables buffers hCapacity hWordCells hStage hCoefficient)
    hFunctional (direct_record_terminal_words_agree path κ address i hWords)

end DesignPIR.Lib.RTreeTime
