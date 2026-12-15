import DesignPIR.Lib.RTreeTime.DirectFinalCoordinateEval

/-! Preserve fixed summary inputs while passing a completed coordinate to the entry evaluator. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTwoTime Summaries SummariesAlt Tables TreeServers
open private finalTerminalBranchZero from DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation

set_option autoImplicit false

abbrev directFinalPackedCoordinatesRegisters (level : ℕ) :=
  recursiveSelectorRegisters 7 level + 29 + 184

abbrev directFinalPackedCoordinateEntryBank (level : ℕ) :
    Fin (directFinalCoordinateRegisters level) → Fin (directFinalPackedCoordinatesRegisters level) :=
  finalTerminalEntryBank (recursiveSelectorRegisters 7 level + 29 + 14)

abbrev directFinalPackedCoordinatePrepBank (level : ℕ) :
    Fin 87 → Fin (directFinalPackedCoordinatesRegisters level) :=
  finalTerminalPrepareBank (recursiveSelectorRegisters 7 level + 29 + 14)

abbrev directFinalPackedCoordinateArgumentCount : ℕ → ℕ
  | 0 => 4
  | _ + 1 => 3

def directFinalPackedCoordinateSource : (level : ℕ) → Fin (directFinalPackedCoordinateArgumentCount level) → Fin 87
  | 0 => directRootEntryArgumentSources
  | _ + 1 => directNonrootEntryArgumentSources

def directFinalPackedCoordinateDestination : (level : ℕ) →
    Fin (directFinalPackedCoordinateArgumentCount level) → Fin (directFinalCoordinateRegisters level)
  | 0 => directRootFinalFieldArguments directFinalProviderRootRecordLow directFinalProviderStableHigh
  | d + 1 => directNonrootFinalFieldArguments (directFinalProviderNonrootRecord d)

def directFinalCompletedRecordLayout : ℕ → ℕ → DirectParentRecordLayout 87
  | 0, _ => .split 56 52
  | _ + 1, base => .array 56 base

private theorem directFinalPackedCoordinateDestination_injective (level : ℕ) :
    (directFinalPackedCoordinateDestination level).Injective := by
  cases level with
  | zero => exact direct_root_final_field_arguments_injective (by decide)
  | succ d => exact direct_nonroot_final_field_arguments_injective _

private theorem directPackedDestinationCases (level : ℕ) (i : Fin (directFinalPackedCoordinateArgumentCount level)) :
    let dest := directFinalPackedCoordinateDestination level i
    dest.val = 2 ∨ dest.val = 3 ∨ 96 ≤ dest.val := by
  cases level with
  | zero =>
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Nat.le_add_left ..))
    · exact Or.inr (Or.inr (Nat.le_add_left ..))
  | succ d =>
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Nat.le_add_left ..))

private theorem directPackedArgumentStages {level : ℕ}
    {x : Data (directFinalPackedCoordinatesRegisters level)} {a : Data (directFinalCoordinateRegisters level)}
    (hCopy : ∀ i, a.regs (directFinalPackedCoordinateDestination level i) =
      x.regs (directFinalPackedCoordinatePrepBank level (directFinalPackedCoordinateSource level i))) :
    let r := recursiveSelectorRegisters 7 level + 29
    a.regs (directSelectorUnitGeneratorBank r 2) = x.regs (directFinalPackedCoordinatePrepBank level 1) ∧
      a.regs (directSelectorUnitGeneratorBank r 3) = x.regs (directFinalPackedCoordinatePrepBank level 13) := by
  cases level with
  | zero => exact ⟨hCopy 0, hCopy 1⟩
  | succ d => exact ⟨hCopy 0, hCopy 1⟩

private theorem directPackedCompletedRecord {Alphabet : Type} {W L j m level base : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin (lagrangeWidth j) → Alphabet}
    {x : Data (directFinalPackedCoordinatesRegisters level)} {a : Data (directFinalCoordinateRegisters level)}
    (hCopy : ∀ i, a.regs (directFinalPackedCoordinateDestination level i) =
      x.regs (directFinalPackedCoordinatePrepBank level (directFinalPackedCoordinateSource level i)))
    (hMem : a.mem = x.mem)
    (hRecord : DirectParentRecordAt W L letter z (directFinalCompletedRecordLayout level base)
      (x.comap (directFinalPackedCoordinatePrepBank level))) :
    DirectParentRecordAt W L letter z (directFinalOracleRecordLayout level base)
      (a.comap (directSelectorUnitOracleBank (recursiveSelectorRegisters 7 level + 29))) := by
  cases level with
  | zero =>
    have hLo := hCopy 2
    have hHi := hCopy 3
    change a.regs (directSelectorUnitOracleBank _ directFinalProviderRootRecordLow) =
      x.regs (directFinalPackedCoordinatePrepBank 0 56) at hLo
    change a.regs (directSelectorUnitOracleBank _ directFinalProviderStableHigh) =
      x.regs (directFinalPackedCoordinatePrepBank 0 52) at hHi
    simp only [directFinalOracleRecordLayout, DirectParentRecordAt, Data.comap, Function.comp_apply]
    simp only [directSelectorUnitOracleBank, Function.comp_apply] at hLo hHi
    rwa [hLo, hHi]
  | succ d =>
    have hBase := hCopy 2
    change a.regs (directSelectorUnitOracleBank _ (directFinalProviderNonrootRecord d)) =
      x.regs (directFinalPackedCoordinatePrepBank (d + 1) 56) at hBase
    simp only [directFinalOracleRecordLayout, DirectParentRecordAt, Data.comap, Function.comp_apply]
    simp only [directSelectorUnitOracleBank, Function.comp_apply] at hBase
    rwa [hBase, hMem]

/-- Argument copies leave the oracle's seven header words and query metadata alone. -/
theorem direct_final_packed_argument_frame (level : ℕ) :
    let r := recursiveSelectorRegisters 7 level + 29
    let dest := directFinalPackedCoordinateDestination level
    let ob := directSelectorUnitOracleBank r
    let regs := directFinalProviderRegs level
    (∀ i k, dest i ≠ ob (directFinalOracleGlobal level k)) ∧
    (∀ i, dest i ≠ ob regs.width) ∧ (∀ i, dest i ≠ ob regs.cap) ∧
    (∀ i, dest i ≠ ob regs.query) ∧ (∀ i, dest i ≠ ob regs.length) := by
  cases level with
  | zero => decide
  | succ d =>
    dsimp only
    let level := d + 1
    let r := recursiveSelectorRegisters 7 level + 29
    let ob := directSelectorUnitOracleBank r
    let regs := directFinalProviderRegs level
    have hDest (i : Fin (directFinalPackedCoordinateArgumentCount level)) :
        (directFinalPackedCoordinateDestination level i).val = 2 ∨
          (directFinalPackedCoordinateDestination level i).val = 3 ∨
          (directFinalPackedCoordinateDestination level i).val = 160 := by
      change Fin 3 at i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hBeyond (a : Fin (directFinalCoordinateRegisters level)) (ha : 161 ≤ a.val)
        (i : Fin (directFinalPackedCoordinateArgumentCount level)) : directFinalPackedCoordinateDestination level i ≠ a := by
      intro eq
      have h := congrArg Fin.val eq
      rcases hDest i with hv | hv | hv <;> omega
    have hp : 76 ≤ recursiveSelectorRegisters 7 level := by
      change 76 ≤ recursiveSelectorChildRegisters 7 (recursiveSelectorRegisters 7 d)
      unfold recursiveSelectorChildRegisters
      omega
    refine ⟨fun i k => hBeyond (ob (directFinalOracleGlobal level k)) ?_ i,
      hBeyond (ob regs.width) ?_, hBeyond (ob regs.cap) ?_, hBeyond (ob regs.query) ?_, hBeyond (ob regs.length) ?_⟩
    · change 161 ≤ 32 + (76 + k.val) + 64
      omega
    · change 161 ≤ 32 + (recursiveSelectorRegisters 7 level + 2) + 64
      omega
    · change 161 ≤ 32 + (recursiveSelectorRegisters 7 level + 3) + 64
      omega
    · change 161 ≤ 32 + (recursiveSelectorRegisters 7 level + 4) + 64
      omega
    · change 161 ≤ 32 + (recursiveSelectorRegisters 7 level + 5) + 64
      omega

private theorem packed_coordinate_static_of_copy {N J jStar level H span W : ℕ}
    {query : Bits N} {reference : ℕ → ℕ}
    {x : Data (directFinalPackedCoordinatesRegisters level)} {a : Data (directFinalCoordinateRegisters level)}
    (hx : DirectFinalFieldStatic J jStar level H span W query reference
      (x.comap (directFinalPackedCoordinateEntryBank level)))
    (hMem : a.mem = x.mem)
    (hKeep : ∀ k, (∀ i, directFinalPackedCoordinateDestination level i ≠ k) →
      a.regs k = x.regs (directFinalPackedCoordinateEntryBank level k)) :
    let r := recursiveSelectorRegisters 7 level + 29
    let ob := directSelectorUnitOracleBank r
    let regs := directFinalProviderRegs level
    (∀ i k, directFinalPackedCoordinateDestination level i ≠ ob (directFinalOracleGlobal level k)) →
    (∀ i, directFinalPackedCoordinateDestination level i ≠ ob regs.width) →
    (∀ i, directFinalPackedCoordinateDestination level i ≠ ob regs.cap) →
    (∀ i, directFinalPackedCoordinateDestination level i ≠ ob regs.query) →
    (∀ i, directFinalPackedCoordinateDestination level i ≠ ob regs.length) →
    DirectFinalFieldStatic J jStar level H span W query reference a := by
  dsimp only
  intro hGlobal hWidth hCap hQuery hLength
  let r := recursiveSelectorRegisters 7 level + 29
  have hGen (i : Fin 64) (h2 : i ≠ 2) (h3 : i ≠ 3) :
      a.regs (directSelectorUnitGeneratorBank r i) =
        x.regs (directFinalPackedCoordinateEntryBank level (directSelectorUnitGeneratorBank r i)) := by
    apply hKeep
    intro k h
    have hv := congrArg Fin.val h
    change (directFinalPackedCoordinateDestination level k).val = i.val at hv
    have hLt := i.isLt
    have h2' : i.val ≠ 2 := fun h => h2 (Fin.ext h)
    have h3' : i.val ≠ 3 := fun h => h3 (Fin.ext h)
    rcases directPackedDestinationCases level k with hval | hval | hval <;> omega
  have hStack : a.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) =
      x.regs (directFinalPackedCoordinateEntryBank level (directSelectorUnitInterpreterBank r EntryRegs.stackBase)) := by
    apply hKeep
    intro k h
    have hv := congrArg Fin.val h
    change (directFinalPackedCoordinateDestination level k).val = 66 at hv
    rcases directPackedDestinationCases level k with hval | hval | hval <;> omega
  exact ⟨⟨fun i => (hKeep _ (fun k => hGlobal k i)).trans (hx.oracle.header i),
      (hKeep _ hWidth).trans hx.oracle.width, (hKeep _ hCap).trans hx.oracle.cap,
      ⟨(hKeep _ hQuery).trans hx.oracle.queryReady.base, (hKeep _ hLength).trans hx.oracle.queryReady.length,
        hMem.symm ▸ hx.oracle.queryReady.holds⟩, fun _ ha => (congrFun hMem _).trans (hx.oracle.memory _ ha)⟩,
    ⟨(hGen 0 (by decide) (by decide)).trans hx.generator.bottom_reg,
      (hGen 1 (by decide) (by decide)).trans hx.generator.top_reg, rfl, rfl,
      (hGen 4 (by decide) (by decide)).trans hx.generator.tree_reg,
      (hGen 5 (by decide) (by decide)).trans hx.generator.moduli_reg,
      (hGen 6 (by decide) (by decide)).trans hx.generator.descriptors_reg,
      (hGen 7 (by decide) (by decide)).trans hx.generator.frames_reg,
      (hGen 8 (by decide) (by decide)).trans hx.generator.stream_reg⟩,
    hStack.trans hx.stack, hMem.symm ▸ hx.stackFits⟩

/-- Pass one exact completed coordinate to the field evaluator, with the
original preparation state available again after the call. -/
theorem direct_final_packed_coordinate_execBounded {Alphabet : Type}
    {N n J jStar level H span W L m j : ℕ} {query : Bits N} {reference : ℕ → ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin (lagrangeWidth j) → Alphabet)
    (x : Data (directFinalPackedCoordinatesRegisters level)) (ordinal mask value : ℕ) :
    let r := recursiveSelectorRegisters 7 level + 29
    let ws := directFinalSummaryWorkspace H J jStar level span
    let entry := directFinalPackedCoordinateEntryBank level
    let prep := directFinalPackedCoordinatePrepBank level
    let ob := directSelectorUnitOracleBank r
    DirectFinalFieldStatic J jStar level H span W query reference (x.comap entry) →
    x.regs (prep 1) = ordinal → x.regs (prep 13) = mask →
    DirectParentRecordAt W L letter z (directFinalCompletedRecordLayout level ws.pairs) (x.comap prep) →
    (∀ a : Data (directFinalCoordinateRegisters level),
      DirectFinalFieldStatic J jStar level H span W query reference a →
      a.regs (directSelectorUnitGeneratorBank r 2) = ordinal →
      a.regs (directSelectorUnitGeneratorBank r 3) = mask →
      DirectParentRecordAt W L letter z (directFinalOracleRecordLayout level ws.pairs) (a.comap ob) →
      ∃ y, ExecBounded W L (directFinalCoordinateCode stages level) a y
          (directFinalCoordinateTime n J jStar level prepTime rowTime) ∧
        y.regs (selectorUnitInterpreterBank (r + 14) EntryRegs.result) = value ∧
        DirectFinalFieldStatic J jStar level H span W query reference y ∧
        FrameWords a y ws.pairs ws.scratchWords) →
    ∃ y, ExecBounded W L (directFinalPackedCoordinateCode stages level) x y
        (directFinalPackedCoordinateTime n J jStar level prepTime rowTime) ∧
      y.regs (finalTerminalPackedSummarySlots (r + 14)).result = value ∧
      DirectFinalFieldStatic J jStar level H span W query reference (y.comap entry) ∧
      FrameWords x y ws.pairs ws.scratchWords ∧
      (∀ i, y.regs (prep i) = x.regs (prep i)) ∧
      y.regs (finalTerminalBranchZero (r + 14)) = x.regs (finalTerminalBranchZero (r + 14)) := by
  dsimp only
  intro hx hOrdinal hMask hRecord hEval
  obtain ⟨hGlobal, hWidth, hCap, hQuery, hLength⟩ := direct_final_packed_argument_frame level
  have hMain := direct_packed_entry_evaluation_execBounded (W := W) (L := L)
    (directFinalPackedCoordinateSource level) (directFinalPackedCoordinateDestination level)
    (directFinalPackedCoordinateDestination_injective level) (directFinalCoordinateCode stages level) x
    (DirectFinalFieldStatic J jStar level H span W query reference)
    (fun a hMem hCopy hKeep => by
      obtain ⟨haOrd, haMask⟩ := directPackedArgumentStages hCopy
      exact hEval a (packed_coordinate_static_of_copy hx hMem hKeep hGlobal hWidth hCap hQuery hLength)
        (haOrd.trans hOrdinal) (haMask.trans hMask) (directPackedCompletedRecord hCopy hMem hRecord))
  cases level with
  | zero => exact hMain
  | succ d => exact hMain

end DesignPIR.Lib.RTreeTime
