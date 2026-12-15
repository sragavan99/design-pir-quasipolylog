import DesignPIR.Lib.RTreeTime.DirectParentRecordLift
import DesignPIR.Lib.TreeServers.NonrootTableFactors
import DesignPIR.Lib.TreeServers.PaddedSelectorRow

/-! Compute selected factor rows after lifting the parent record. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient TreeServers

set_option autoImplicit false

private def directFactorFlagCode {r : ℕ} (target flag : Fin r) : Code Basis.standard r :=
  .seq (.op (.const target 0)) <|
  .branch (.eq target flag) (.op (.const target 0)) (.op (.const target 1))

/-- Install the completed record and compatibility flag, then write the matching-term row. -/
def directGenuineSelectorFactorCode {r : ℕ} (lift term : Code Basis.standard r)
    (writer : Fin 56 → Fin r) (flag : Fin r) : Code Basis.standard r :=
  .seq lift (.seq (directFactorFlagCode (writer 27) flag) (wideSelectorRowWriterCode writer term))

open Classical in
private theorem direct_factor_flag_execBounded {r W L : ℕ} {target flag : Fin r}
    (hFlag : target ≠ flag) (hW : 0 < W) (a : Data r) :
    let consistent := decide (a.regs flag ≠ 0)
    ExecBounded W L (directFactorFlagCode target flag) a (a.set target consistent.toNat) 4 := by
  dsimp only
  let b := a.set target 0
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const target 0)) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hCond : (Cond.eq target flag).Holds b ↔ a.regs flag = 0 := by
    rw [Cond.holds_eq, Data.set_regs_self, Data.set_regs_of_ne hFlag.symm]
    exact eq_comm
  by_cases hz : a.regs flag = 0
  · have hc : ExecBounded (B := Basis.standard) W L (.op (.const target 0)) b (b.set target 0) 1 :=
      ExecBounded.const (fits_zero W)
    have hExec : ExecBounded W L (directFactorFlagCode target flag) a (b.set target 0) 3 :=
      hb.seq (hc.branch_pos (hCond.mpr hz))
    simpa [hz, b, Data.set_set] using hExec.mono (show 3 ≤ 4 by decide)
  · have hc : ExecBounded (B := Basis.standard) W L (.op (.const target 1)) b (b.set target 1) 1 :=
      ExecBounded.const (fits_one hW.ne')
    have hExec : ExecBounded W L (directFactorFlagCode target flag) a (b.set target 1) 4 :=
      hb.seq (hc.branch_neg (fun h => hz (hCond.mp h)))
    simpa [hz, b, Data.set_set] using hExec

set_option maxHeartbeats 1000000 in
open Classical in
/-- Use the lifted record to evaluate the genuine selected factor.
A compatible completion supplies the exact parent record to the term routine.
An incompatible terminal word writes a zero row and skips the term workspace. -/
theorem direct_genuine_selector_factor_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar m : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    {r N W L T out src workspace span scratch scratchWords liftTime termTime : ℕ}
    (position : SelectorTarget X e j ≃ Fin N)
    (terms : Fin T ≃ SelectorMatchingTerm jStar ((labels.path p.1).terminalAnswerSet ν))
    (letter : Alphabet ≃ Fin (2 ^ m)) (record : DirectParentRecordLayout r)
    (writer : Fin 56 → Fin r) (flag : Fin r) (lift term : Code Basis.standard r)
    (reached ready prepared : Data r → Prop) {ζ : StageField jStar} {x : Data r}
    (hWriter : writer.Injective) (hFlag : writer 27 ≠ flag) (hW : 0 < W)
    (hRecordFlag : ¬ record.UsesRegister (writer 27))
    (hWorkspace : scratch ≤ workspace ∧ workspace + span ≤ scratch + scratchWords)
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0) :
    let φ := (labels.path p.1).terminalEmbedding ν
    let C := maskLength N (2 ^ jStar)
    let completed (a : Data r) := DirectParentRecordLiftResult W L letter φ p.2 σ record flag a ∧ reached a
    let consistent (a : Data r) := decide (a.regs flag ≠ 0)
    let install (a : Data r) := a.set (writer 27) (consistent a).toNat
    (∃ a, ExecBounded W L lift x a liftTime ∧ completed a ∧ FrameWords x a scratch scratchWords) →
    (∀ a, completed a → SelectorWriterInput W L jStar C T out src workspace span
      (consistent a) ζ ((install a).comap writer)) →
    WideSelectorPreparedStable writer out C prepared →
    (∀ a z, completed a → DirectParentRecordAt W L letter z record (install a) →
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2 → z ∘ φ = σ →
      prepared (install a) ∧
      WideSelectorTermCallback writer W L src workspace span termTime
        (fun i => selectorTermRow position
          (fun u q => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u q) (terms i))
        prepared (install a) term) →
    (∀ a y, completed a → prepared y →
      (∀ k, SelectorWriterRegister k → y.regs (writer k) = (install a).regs (writer k)) → ready y) →
    (∀ a y, completed a → a.regs flag = 0 → FrameWords (install a) y out C →
      (∀ k, (∀ i, writer i ≠ k) → y.regs k = (install a).regs k) →
      (∀ k, SelectorWriterRegister k → y.regs (writer k) = (install a).regs (writer k)) → ready y) →
    ∃ y, ExecBounded W L (directGenuineSelectorFactorCode lift term writer flag) x y
        (liftTime + 4 + selectorRowWriterTime jStar C T termTime) ∧ ready y ∧
      BitsAt out y.mem (fun t => cubeCoeff
        (fun q => (TreeTasks.maskedChild task hD diamond hLabels S).selectors q (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
      (∀ addr, OutsideWords out C addr → OutsideWords scratch scratchWords addr →
        y.mem addr = x.mem addr) := by
  intro φ C completed consistent install hLift hInput hStable hTerms hFinish hSkip
  obtain ⟨a, ha, haLift, haFrame⟩ := hLift
  have hb : ExecBounded W L (directFactorFlagCode (writer 27) flag) a (install a) 4 :=
    direct_factor_flag_execBounded hFlag hW a
  have hbFlag : consistent a = true ↔ wordConsistent φ p.2 σ := by
    simpa only [consistent, decide_eq_true_eq] using haLift.1.consistent
  have hbTerm (h : consistent a = true) :
      prepared (install a) ∧
      WideSelectorTermCallback writer W L src workspace span termTime
        (fun i => selectorTermRow position
          (fun u q => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u q) (terms i))
        prepared (install a) term := by
    have hFlagOn : a.regs flag ≠ 0 := haLift.1.consistent.mpr (hbFlag.mp h)
    obtain ⟨z, hz, hzShared, hzTerminal⟩ := haLift.1.record hFlagOn
    have hKeep (k : Fin r) (hk : record.UsesRegister k) : (install a).regs k = a.regs k := by
      apply Data.set_regs_of_ne
      intro he
      exact hRecordFlag (he ▸ hk)
    have hz' : DirectParentRecordAt W L letter z record (install a) :=
      hz.frame hKeep (fun _ _ => rfl)
    exact hTerms a z haLift hz' hzShared hzTerminal
  obtain ⟨y, hy, hyRow, hyFrame, hyRegs, hyReady, hySkip⟩ :=
    wide_masked_child_selector_row_execBounded_with_skip task hD diamond hLabels S layout data κ p ν σ
      position terms writer hWriter hζ hEval hbFlag (hInput a haLift) prepared
      (fun h => (hbTerm h).1) hStable (fun h => (hbTerm h).2)
  have hyReady' : ready y := by
    cases h : consistent a
    · have haFlagZero : a.regs flag = 0 := by
        simpa only [consistent, decide_eq_false_iff_not, not_not] using h
      exact hSkip a y haLift haFlagZero (hySkip h).1 (hySkip h).2 hyRegs
    · exact hFinish a y haLift (hyReady h) hyRegs
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by simp [C, Nat.add_assoc]), hyReady', ?_, ?_⟩
  · intro i
    let s := (selectorOrdinal position (2 ^ jStar)).symm i
    have hi : (TreeBuild.maskCoord position 1 (2 ^ jStar) s).val = i.val :=
      congrArg Fin.val ((selectorOrdinal position (2 ^ jStar)).apply_symm_apply i)
    simpa only [hi] using hyRow s
  · intro addr hOut hScratch
    have hTerm : OutsideWords workspace span addr :=
      hScratch.imp (fun h => h.trans_le hWorkspace.1) (fun h => hWorkspace.2.trans h)
    exact (hyFrame addr hOut hTerm).trans (haFrame addr hScratch)

/-- Use the genuine direct factor at terminal positions and the constant row at padding. -/
def directSelectedFactorCode {r : ℕ} (slots : SelectedFactorRowSlots r)
    (arity len diamond : Fin r) (padding : Fin 8 → Fin r)
    (lift term : Code Basis.standard r) (writer : Fin 56 → Fin r) (flag : Fin r) :
    Code Basis.standard r :=
  selectedNonrootFactorCode slots arity len diamond padding
    (directGenuineSelectorFactorCode lift term writer flag)

set_option maxHeartbeats 800000 in
open Classical in
/-- A genuine selected-factor execution and the existing padding path supply each exact
coefficient row required by the array-backed nonroot selector product. -/
theorem direct_selected_factor_row_call
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar childStage r W L N field count cost : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (κ : I) (p : TabulationPair Alphabet labels)
    (hChild : truncationBlocks j jStar ≤ lagrangeWidth childStage)
    (pad : Fin (lagrangeWidth jStar) → Alphabet) (position : SelectorTarget X e j ≃ Fin N)
    (letterWord : (Fin (lagrangeWidth jStar) → Alphabet) → ℕ)
    (hLetter : Function.Injective letterWord)
    (regions : SelectorFactorRegions) (slots : SelectedFactorRowSlots r)
    (arity len padReg : Fin r) (padding : Fin 8 → Fin r) (hPadding : padding.Injective)
    (hPadRow : padding 0 = slots.row) (hPadLetter : padding 2 = slots.letter)
    (hPadReg : padReg ≠ padding 1)
    (lift term : Code Basis.standard r) (writer : Fin 56 → Fin r) (flag : Fin r)
    (ready : Data r → Prop) (hW : 0 < W) :
    let C := maskLength N (2 ^ jStar)
    (∀ (x : Data r) (q : Fin (lagrangeWidth childStage)) σ (row : ℕ), ready x →
      let a := slots.setInputs x q.val (letterWord σ) row
      a.regs slots.position = q.val ∧ a.regs slots.letter = letterWord σ ∧
        a.regs slots.row = row ∧ a.regs arity = truncationBlocks j jStar ∧
        a.regs len = C ∧ a.regs padReg = letterWord pad) →
    (∀ (x : Data r) (ν : Fin (truncationBlocks j jStar)) σ (row : ℕ), ready x →
      regions.rows ≤ row → row + C ≤ regions.rows + count * C →
      Fits W (row + C) → row + C ≤ L →
      ∃ y, ExecBounded W L (directGenuineSelectorFactorCode lift term writer flag)
        (slots.setInputs x ν.val (letterWord σ) row) y cost ∧ ready y ∧
        BitsAt row y.mem (fun t => cubeCoeff
          (fun q => (TreeTasks.maskedChild task hD diamond hLabels S).selectors q (κ, p) ν σ)
            (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
        (∀ addr, OutsideWords row C addr → OutsideWords regions.scratch regions.scratchWords addr →
          y.mem addr = x.mem addr)) →
    (∀ x y (q : Fin (lagrangeWidth childStage)) σ row, ready x → regions.rows ≤ row →
      FrameWords x y row C →
      (∀ k, (∀ i, padding i ≠ k) → y.regs k = (slots.setInputs x q.val (letterWord σ) row).regs k) →
      ready y) →
    (∀ x y, ready x → y.regs = x.regs →
      FrameWords x y regions.descriptors (2 * count) → ready y) →
    SelectedFactorRowCall W L (max cost (4 * C + 8) + 2) count regions
      (directSelectedFactorCode slots arity len padReg padding lift term writer flag)
      slots letterWord
      (fun q σ => (uniformPaddedSelectorFactor (TreeTasks.maskedChild task hD diamond hLabels S)
        hChild pad (κ, p) position 0 (2 ^ jStar) field q σ).coefficients) ready := by
  intro C hInput hActive hPadReady hDesc
  change SelectedFactorRowCall W L (max cost (4 * C + 8) + 2) count regions
    (directSelectedFactorCode slots arity len padReg padding lift term writer flag)
    slots letterWord (nonrootTableCoefficients task hD diamond hLabels S κ p hChild pad position field) ready
  have hLen : 0 < C := by
    have hZero : 0 ∈ range (min N (2 ^ jStar) + 1) := mem_range.mpr (Nat.zero_lt_succ _)
    have h : N.choose 0 ≤ C :=
      single_le_sum (f := N.choose) (fun _ _ => Nat.zero_le _) hZero
    rw [Nat.choose_zero_right] at h
    exact (by decide : 0 < 1).trans_le h
  refine selected_nonroot_factor_row_call (D := truncationBlocks j jStar) regions slots
    arity len padReg padding hPadding hPadRow hPadLetter hPadReg _ letterWord pad _ ready hW hLen
    hInput ?_ ?_ hPadReady hDesc
  · intro x q σ row hx hq hRow hEnd hFit hBound
    let ν : Fin (truncationBlocks j jStar) := ⟨q.val, hq⟩
    have hCast : Fin.castLE hChild ν = q := Fin.ext rfl
    obtain ⟨y, hy, hyReady, hyBits, hyFrame⟩ := hActive x ν σ row hx hRow hEnd hFit hBound
    refine ⟨y, hy, hyReady, fun t => ?_, hyFrame⟩
    rw [nonrootTableCoefficients, stage_word_algebra_map_bit, ← hCast,
      nonroot_table_factor_bits_active]
    exact hyBits t
  · intro q σ t hq
    rw [nonrootTableCoefficients, stage_word_algebra_map_bit,
      nonroot_table_factor_bits_padding _ _ _ _ _ _ _ _ _ _ _ _ hq]
    by_cases h : σ = pad
    · subst σ
      split <;> simp_all
      decide
    · have hne : letterWord σ ≠ letterWord pad := fun he => h (hLetter he)
      simp [h, hne]

end DesignPIR.Lib.RTreeTime
