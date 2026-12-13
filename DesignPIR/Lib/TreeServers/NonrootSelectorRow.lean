import DesignPIR.Lib.TreeServers.TerminalCompletion
import DesignPIR.Lib.TreeClient.Monomial

/-! Run the completed-word check before writing one nonroot selector factor. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables Summaries SummariesAlt TreeClient

/-- Complete the terminal word and set the row writer's consistency flag. -/
def completedSelectorInputCode {r : ℕ} (completion : Fin 52 → Fin r) (writer : Fin 56 → Fin r) :
    Code Basis.standard r :=
  .seq (verifiedTerminalCompletionCode.rename completion) (.op (.copy (writer 27) (completion 32)))

/-- Complete the terminal word, install the callback record, and accumulate
the matching terms under the consistency flag. -/
def nonrootSelectorRowPreparedCode {r : ℕ} (completion : Fin 52 → Fin r)
    (writer : Fin 56 → Fin r) (prepare term : Code Basis.standard r) : Code Basis.standard r :=
  .seq (completedSelectorInputCode completion writer) <|
    .seq prepare (wideSelectorRowWriterCode writer term)

/-- Complete the terminal word, pass the flag to the row writer, and accumulate
the matching terms using the completed record from the first bank. -/
def nonrootSelectorRowCode {r : ℕ} (completion : Fin 52 → Fin r) (writer : Fin 56 → Fin r)
    (term : Code Basis.standard r) : Code Basis.standard r :=
  .seq (completedSelectorInputCode completion writer) (wideSelectorRowWriterCode writer term)

def nonrootSelectorRowTime (count width j C T termTime : ℕ) : ℕ :=
  verifiedTerminalCompletionTime count width + (1 + selectorRowWriterTime j C T termTime)

/-- The state received by the term writer includes the exact flag, a packed
compatible parent word when the flag is true, and the assignment-write frame. -/
structure CompletedSelectorInput {Alphabet : Type} {r j jStar m : ℕ}
    {labels : TruncationLabels j jStar} (letter : Alphabet ≃ Fin (2 ^ m))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (completion : Fin 52 → Fin r)
    (writer : Fin 56 → Fin r) (pairBase : ℕ) (origin x : Data r) (consistent : Bool) : Prop where
  flag : x.regs (writer 27) = consistent.toNat
  compatible : consistent = true ↔ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ
  extend : consistent = true → ∃ z : Fin (lagrangeWidth j) → Alphabet,
    (recordCode letter z).val = x.regs (completion 21) ∧
    (fun a : (labels.path p.1).sharedPositions => z a) = p.2 ∧
    z ∘ (labels.path p.1).terminalEmbedding ν = σ
  inputs : ∀ k : Fin 8, completion (k.castAdd 44) ≠ writer 27 →
    x.regs (completion (k.castAdd 44)) = origin.regs (completion (k.castAdd 44))
  frame : FrameWords origin x pairBase (2 * (lagrangeWidth jStar + lagrangeWidth j))
  outside : ∀ k, k ≠ writer 27 → (∀ i, completion i ≠ k) → x.regs k = origin.regs k

open Classical in
theorem completed_selector_input_execBounded {Alphabet : Type} {r j jStar m W L pairBase geom : ℕ}
    {labels : TruncationLabels j jStar} (letter : Alphabet ≃ Fin (2 ^ m))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (positions : ℕ → ℕ)
    (completion : Fin 52 → Fin r) (writer : Fin 56 → Fin r) {x : Data r}
    (hCompletion : completion.Injective) (hRecords : writer 27 ≠ completion 21)
    (hGeom : ∀ i : Fin (lagrangeWidth jStar), positions i.val = ((labels.path p.1).terminalEmbedding ν i).val)
    (hW : 0 < W) (hWidthFit : Fits W (lagrangeWidth j))
    (hGeomBound : geom + lagrangeWidth jStar ≤ L)
    (hPairsBound : pairBase + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L)
    (call : RegionAssignmentsCall W pairBase geom (lagrangeWidth jStar) (lagrangeWidth j) m
      (recordCode letter σ).val (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val positions
      ((x.comap completion).comap terminalCompletionInputBank)) :
    ∃ a consistent, ExecBounded W L (completedSelectorInputCode completion writer) x a
        (verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) + 1) ∧
      CompletedSelectorInput letter p ν σ completion writer pairBase x a consistent := by
  obtain ⟨u, hu, ⟨huBit, huFlag, huExtend, huInput, huFrame⟩, huKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) hCompletion
      (verified_terminal_completion_execBounded letter p ν σ positions
        hGeom hW hWidthFit hGeomBound hPairsBound call)
  change u.regs (completion 32) < 2 at huBit
  change u.regs (completion 32) = 1 ↔ _ at huFlag
  let consistent := decide (u.regs (completion 32) = 1)
  let a := u.set (writer 27) (u.regs (completion 32))
  have ha : ExecBounded (B := Basis.standard) W L
      (.op (.copy (writer 27) (completion 32))) u a 1 := ExecBounded.copy
  have hCompat : consistent = true ↔ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ := by
    simpa [consistent] using huFlag
  have hInput : CompletedSelectorInput letter p ν σ completion writer pairBase x a consistent := by
    refine ⟨?_, hCompat, ?_, ?_, huFrame, ?_⟩
    · rw [Data.set_regs_self]
      by_cases h : u.regs (completion 32) = 1
      · simp [consistent, h]
      · simp [consistent, h]
        omega
    · intro he
      obtain ⟨z, hz, hshared, hterminal⟩ := huExtend (huFlag.mpr (hCompat.mp he))
      exact ⟨z, hz.trans (Data.set_regs_of_ne hRecords.symm _).symm, hshared, hterminal⟩
    · intro k hk
      exact (Data.set_regs_of_ne hk _).trans (huInput k)
    · intro k hk hfar
      exact (Data.set_regs_of_ne hk _).trans (huKeep k hfar)
  exact ⟨a, consistent, hu.seq ha, hInput⟩

open Classical in
/-- Compute the child selector factor row from runtime terminal letters.
The term implementation is supplied by the caller and runs only on a compatible completion. -/
theorem nonroot_selector_row_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar m : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    {r N W L T out src workspace span termTime pairBase geom : ℕ}
    (position : SelectorTarget X e j ≃ Fin N)
    (terms : Fin T ≃ SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    (letter : Alphabet ≃ Fin (2 ^ m)) (positions : ℕ → ℕ)
    {ζ : StageField jStar} {x : Data r} {term : Code Basis.standard r}
    (completion : Fin 52 → Fin r) (hCompletion : completion.Injective)
    (writer : Fin 56 → Fin r) (hWriter : writer.Injective)
    (hRecords : writer 27 ≠ completion 21)
    (hGeom : ∀ i : Fin (lagrangeWidth jStar),
      positions i.val = ((labels.path p.1).terminalEmbedding ν i).val)
    (hW : 0 < W) (hWidthFit : Fits W (lagrangeWidth j))
    (hGeomBound : geom + lagrangeWidth jStar ≤ L)
    (hPairsBound : pairBase + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L)
    (call : RegionAssignmentsCall W pairBase geom (lagrangeWidth jStar) (lagrangeWidth j) m
      (recordCode letter σ).val (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val positions
      ((x.comap completion).comap terminalCompletionInputBank))
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (prepared : Data r → Prop)
    (hStable : WideSelectorPreparedStable writer out (maskLength N (2 ^ jStar)) prepared)
    (writerInput : ∀ a consistent, CompletedSelectorInput letter p ν σ completion writer pairBase x a consistent →
      SelectorWriterInput W L jStar (maskLength N (2 ^ jStar)) T out src workspace span
        consistent ζ (a.comap writer))
    (hTerms : ∀ a consistent, CompletedSelectorInput letter p ν σ completion writer pairBase x a consistent →
      consistent = true → prepared a ∧
      WideSelectorTermCallback writer W L src workspace span termTime
        (fun i => selectorTermRow position
          (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x) (terms i))
        prepared a term) :
    ∃ y, ExecBounded W L (nonrootSelectorRowCode completion writer term) x y
      (nonrootSelectorRowTime (lagrangeWidth jStar) (lagrangeWidth j) jStar
        (maskLength N (2 ^ jStar)) T termTime) ∧
      BitsAt out y.mem (fun t => cubeCoeff
        (fun x => (TreeTasks.maskedChild task hD diamond hLabels S).selectors x (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
      (∀ addr, OutsideWords pairBase (2 * (lagrangeWidth jStar + lagrangeWidth j)) addr →
        OutsideWords out (maskLength N (2 ^ jStar)) addr → OutsideWords workspace span addr →
        y.mem addr = x.mem addr) ∧
      (wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ → prepared y) := by
  obtain ⟨a, consistent, ha, hInput⟩ :=
    completed_selector_input_execBounded letter p ν σ positions completion writer hCompletion hRecords
      hGeom hW hWidthFit hGeomBound hPairsBound call
  have hCompat := hInput.compatible
  obtain ⟨y, hy, hyRow, hyFrame, _, hyReady⟩ :=
    wide_masked_child_selector_row_execBounded task hD diamond hLabels S layout data κ p ν σ
      position terms writer hWriter hζ hEval hCompat (writerInput a consistent hInput)
      prepared (fun h => (hTerms a consistent hInput h).1) hStable
      (fun h => (hTerms a consistent hInput h).2)
  refine ⟨y, (ha.seq hy).mono (by simp only [nonrootSelectorRowTime, Nat.add_assoc, le_refl]), ?_, ?_, fun h => hyReady (hCompat.mpr h)⟩
  · intro i
    let s := (selectorOrdinal position (2 ^ jStar)).symm i
    have hi : (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val = i.val :=
      congrArg Fin.val ((selectorOrdinal position (2 ^ jStar)).apply_symm_apply i)
    simpa only [hi] using hyRow s
  · intro addr hPair hOut hWorkspace
    exact (hyFrame addr hOut hWorkspace).trans (hInput.frame addr hPair)

open Classical in
/-- Compute the child selector factor row from runtime terminal letters.
The term implementation is supplied by the caller and runs only on a compatible completion. -/
theorem nonroot_selector_row_prepared_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar m : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    {r N W L T out src workspace span termTime setupTime pairBase geom : ℕ}
    (position : SelectorTarget X e j ≃ Fin N)
    (terms : Fin T ≃ SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    (letter : Alphabet ≃ Fin (2 ^ m)) (positions : ℕ → ℕ)
    {ζ : StageField jStar} {x : Data r} {term setup : Code Basis.standard r}
    (completion : Fin 52 → Fin r) (hCompletion : completion.Injective)
    (writer : Fin 56 → Fin r) (hWriter : writer.Injective)
    (hRecords : writer 27 ≠ completion 21)
    (hGeom : ∀ i : Fin (lagrangeWidth jStar),
      positions i.val = ((labels.path p.1).terminalEmbedding ν i).val)
    (hW : 0 < W) (hWidthFit : Fits W (lagrangeWidth j))
    (hGeomBound : geom + lagrangeWidth jStar ≤ L)
    (hPairsBound : pairBase + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L)
    (call : RegionAssignmentsCall W pairBase geom (lagrangeWidth jStar) (lagrangeWidth j) m
      (recordCode letter σ).val (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val positions
      ((x.comap completion).comap terminalCompletionInputBank))
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (ready : Data r → Prop) (prepared : Data r → Data r → Prop) (setupResult : Data r → Data r → Prop)
    (hSetup : ∀ a consistent, CompletedSelectorInput letter p ν σ completion writer pairBase x a consistent →
      ∃ b, ExecBounded W L setup a b setupTime ∧ setupResult a b ∧ b.mem = a.mem)
    (hStable : ∀ b, WideSelectorPreparedStable writer out (maskLength N (2 ^ jStar)) (prepared b))
    (writerInput : ∀ a b consistent, CompletedSelectorInput letter p ν σ completion writer pairBase x a consistent →
      setupResult a b → SelectorWriterInput W L jStar (maskLength N (2 ^ jStar)) T out src workspace span
        consistent ζ (b.comap writer))
    (hTerms : ∀ a b consistent, CompletedSelectorInput letter p ν σ completion writer pairBase x a consistent →
      setupResult a b → consistent = true → prepared b b ∧
      WideSelectorTermCallback writer W L src workspace span termTime
        (fun i => selectorTermRow position
          (fun u x => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x) (terms i))
        (prepared b) b term)
    (hFinish : ∀ b y, prepared b y →
      (∀ k, SelectorWriterRegister k → y.regs (writer k) = b.regs (writer k)) → ready y)
    (hSkip : ∀ a b y, CompletedSelectorInput letter p ν σ completion writer pairBase x a false →
      setupResult a b → FrameWords b y out (maskLength N (2 ^ jStar)) →
      (∀ k, (∀ i, writer i ≠ k) → y.regs k = b.regs k) →
      (∀ k, SelectorWriterRegister k → y.regs (writer k) = b.regs (writer k)) → ready y) :
    ∃ y, ExecBounded W L (nonrootSelectorRowPreparedCode completion writer setup term) x y
      (verifiedTerminalCompletionTime (lagrangeWidth jStar) (lagrangeWidth j) +
        (1 + (setupTime + selectorRowWriterTime jStar (maskLength N (2 ^ jStar)) T termTime))) ∧
      BitsAt out y.mem (fun t => cubeCoeff
        (fun x => (TreeTasks.maskedChild task hD diamond hLabels S).selectors x (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
      (∀ addr, OutsideWords pairBase (2 * (lagrangeWidth jStar + lagrangeWidth j)) addr →
        OutsideWords out (maskLength N (2 ^ jStar)) addr → OutsideWords workspace span addr →
        y.mem addr = x.mem addr) ∧
      ready y := by
  obtain ⟨a, consistent, ha, hInput⟩ :=
    completed_selector_input_execBounded letter p ν σ positions completion writer hCompletion hRecords
      hGeom hW hWidthFit hGeomBound hPairsBound call
  have hCompat := hInput.compatible
  obtain ⟨b, hb, hbReady, hbMem⟩ := hSetup a consistent hInput
  obtain ⟨y, hy, hyRow, hyFrame, hyKeep, hyReady, hySkip⟩ :=
    wide_masked_child_selector_row_execBounded_with_skip task hD diamond hLabels S layout data κ p ν σ
      position terms writer hWriter hζ hEval hCompat (writerInput a b consistent hInput hbReady)
      (prepared b) (fun h => (hTerms a b consistent hInput hbReady h).1) (hStable b)
      (fun h => (hTerms a b consistent hInput hbReady h).2)
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by simp only [Nat.add_assoc, le_refl]), ?_, ?_, ?_⟩
  · intro i
    let s := (selectorOrdinal position (2 ^ jStar)).symm i
    have hi : (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val = i.val :=
      congrArg Fin.val ((selectorOrdinal position (2 ^ jStar)).apply_symm_apply i)
    simpa only [hi] using hyRow s
  · intro addr hPair hOut hWorkspace
    exact (hyFrame addr hOut hWorkspace).trans ((congrFun hbMem addr).trans (hInput.frame addr hPair))

  · cases hFlag : consistent
    · exact hSkip a b y (hFlag ▸ hInput) hbReady (hySkip hFlag).1 (hySkip hFlag).2 hyKeep
    · exact hFinish b y (hyReady hFlag) hyKeep

end DesignPIR.Lib.TreeServers
