import DesignPIR.Lib.SummariesAlt.SummaryLinearRows
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Compile and evaluate a terminal entry using the caller's unit-target oracle. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.Lib.SummariesAlt DesignPIR.Lib.Tables RamKit

/-- The generator keeps its native input registers at the front of the complete routine. -/
abbrev selectorUnitGeneratorBank (r : ℕ) : Fin 50 → Fin (r + 82) :=
  Fin.castLE (by omega)

/-- The interpreter uses a separate bank and retains the caller's ordinal through its oracle. -/
def selectorUnitInterpreterBank (r : ℕ) (i : Fin (r + 32)) : Fin (r + 82) :=
  ⟨i.val + 50, by have := i.isLt; omega⟩

abbrev selectorUnitOracleBank (r : ℕ) : Fin r → Fin (r + 82) :=
  selectorUnitInterpreterBank r ∘ entryOracleBank r

/-- The factor writer passes the ambient subset mask at this register. -/
abbrev selectorUnitMask (r : ℕ) : Fin (r + 82) :=
  selectorUnitGeneratorBank r EntryGeneratorRegs.inputMask

/-- The factor writer passes the target ordinal in the existing oracle bank. -/
def selectorUnitEntrySlots {r : ℕ} (ordinal : Fin r) : SummaryUnitSlots (r + 82) :=
  ⟨selectorUnitOracleBank r ordinal, selectorUnitInterpreterBank r EntryRegs.result⟩

private theorem selectorUnitInterpreterBank_inj (r : ℕ) :
    Function.Injective (selectorUnitInterpreterBank r) := by
  intro i k h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private theorem selectorUnitEntry_banks_disjoint (r : ℕ) (i : Fin 50) (k : Fin (r + 32)) :
    selectorUnitGeneratorBank r i ≠ selectorUnitInterpreterBank r k := by
  intro h
  have hi : i.val = k.val + 50 := congrArg Fin.val h
  have := i.isLt
  omega

private def selectorUnitEntryStart (r : ℕ) : Code Basis.standard (r + 82) :=
  .seq (.op (.copy (selectorUnitInterpreterBank r EntryRegs.cursor)
      (selectorUnitGeneratorBank r EntryGeneratorRegs.streamBase)))
    (.op (.copy (selectorUnitInterpreterBank r EntryRegs.streamEnd)
      (selectorUnitGeneratorBank r EntryGeneratorRegs.streamNext)))

/-- The caller presets generator inputs 0–8 and the interpreter's stack and oracle
state. Each call generates a fresh stream for the current ambient subset mask. -/
def selectorUnitEntryCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : EntryOracleRegs r) : Code Basis.standard (r + 82) :=
  .seq (entryGeneratorCode.rename (selectorUnitGeneratorBank r)) <|
  .seq (selectorUnitEntryStart r) ((entryInterpreterCode oracle slots).rename (selectorUnitInterpreterBank r))

/-- Workspace intervals owned by the entry generator. -/
structure SelectorUnitEntryWorkspace where
  descriptors : ℕ
  descriptorWords : ℕ
  frames : ℕ
  frameWords : ℕ
  stream : ℕ
  streamWords : ℕ

/-- Use the descriptor and frame lengths of the canonical preorder generator. -/
def SelectorUnitEntryWorkspace.forPath (j jStar descriptors frames stream streamWords : ℕ) :
    SelectorUnitEntryWorkspace :=
  let levels := entryLevelCount jStar (j - jStar)
  ⟨descriptors, 6 * levels, frames, 6 * (levels + 1), stream, streamWords⟩

/-- The generator's frame for the three workspace intervals. -/
def SelectorUnitEntryGenFrame {r : ℕ} (ws : SelectorUnitEntryWorkspace) (x y : Data r) : Prop :=
  ∀ a, OutsideWords ws.descriptors ws.descriptorWords a →
    OutsideWords ws.frames ws.frameWords a →
    OutsideWords ws.stream ws.streamWords a → y.mem a = x.mem a

/-- An input state with the selected terminal's entry stream emitted below the frontier. -/
def SelectorUnitEntryGenerated {top : ℕ} (W L : ℕ) (ws : SelectorUnitEntryWorkspace)
    (stream : List (EntryInstruction top)) (x y : Data 50) : Prop :=
  y.regs EntryGeneratorRegs.streamNext = ws.stream + 8 * stream.length ∧
  Fits W (ws.stream + 8 * stream.length) ∧ ws.stream + 8 * stream.length ≤ L ∧
  EntryStreamAt y ws.stream stream ∧
  (∀ k : Fin 50, k.val < 9 → y.regs k = x.regs k) ∧
  SelectorUnitEntryGenFrame ws x y

/-- Convert the checked generator output to the entry-call postcondition. -/
theorem selectorUnitEntryGenerated_of_exec {W L top genTime : ℕ}
    {ws : SelectorUnitEntryWorkspace} {stream : List (EntryInstruction top)}
    {x : Data 50}
    (hFit : Fits W (ws.stream + ws.streamWords)) (hBound : ws.stream + ws.streamWords ≤ L)
    (hSpace : 8 * stream.length ≤ ws.streamWords)
    (h : ∃ y, ExecBounded W L entryGeneratorCode x y genTime ∧
      y.regs EntryGeneratorRegs.streamNext = ws.stream + 8 * stream.length ∧
      EntryStreamAt y ws.stream stream ∧ SelectorUnitEntryGenFrame ws x y) :
    ∃ y, ExecBounded W L entryGeneratorCode x y genTime ∧
      SelectorUnitEntryGenerated W L ws stream x y := by
  obtain ⟨y, hy, hEnd, hStream, hFrame⟩ := h
  have hEndLe : ws.stream + 8 * stream.length ≤ ws.stream + ws.streamWords :=
    Nat.add_le_add_left hSpace _
  exact ⟨y, hy, hEnd, hFit.of_le hEndLe, hEndLe.trans hBound, hStream,
    fun k hk => hy.regs_eq (entry_generator_code_preserves_input k hk), hFrame⟩

/-- Run a fixed generator and interpreter for the current entry set. The oracle may
read any extension of the shared and active letters whose entry vector gives the
frozen summary. The selected mask and all generator inputs survive the call. -/
theorem selector_unit_entry_execBounded {r W L j jStar genTime cost oracleBase oracleWords stack stackWords : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar)))
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r}
    {values : StageEntries (jStar + (j - jStar))} {invariant : Data r → Prop}
    {ws : SelectorUnitEntryWorkspace} {x : Data (r + 82)}
    (hgen : ∃ y, ExecBounded W L entryGeneratorCode (x.comap (selectorUnitGeneratorBank r)) y genTime ∧
      SelectorUnitEntryGenerated W L ws (entryStream (pathEntryPlan construction η ν u) 0)
        (x.comap (selectorUnitGeneratorBank r)) y)
    (hpc : x.regs (selectorUnitGeneratorBank r EntryGeneratorRegs.streamBase) = ws.stream)
    (hStack : x.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack)
    (hjStar : 1 ≤ jStar) (hu : u.card ≤ lagrangeQueryCap jStar)
    (horacle : EntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost
      oracleBase oracleWords stack stackWords oracle slots values invariant)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W)
    (hsize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hStackFit : Fits W (stack + stackWords)) (hStackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hMemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hSepDesc : DisjointWords ws.descriptors ws.descriptorWords stack stackWords)
    (hSepFrames : DisjointWords ws.frames ws.frameWords stack stackWords)
    (hSepStream : DisjointWords ws.stream ws.streamWords stack stackWords)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ ws.streamWords)
    (hSepOracle : DisjointWords oracleBase oracleWords ws.stream
      (8 * (entryStream (pathEntryPlan construction η ν u) 0).length))
    (hInv : invariant (x.comap (selectorUnitOracleBank r)))
    (hInvGen : ∀ a b : Data r, invariant a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → invariant b) :
    ∃ y, ExecBounded W L (selectorUnitEntryCode oracle slots) x y
        (genTime + summaryUnitPathTime j jStar cost + 1) ∧
      y.regs (selectorUnitInterpreterBank r EntryRegs.result) =
        stageWord jStar ((pathEntryPlan construction η ν u).eval values) ∧
      invariant (y.comap (selectorUnitOracleBank r)) ∧
      (∀ k : Fin 50, k.val < 9 → y.regs (selectorUnitGeneratorBank r k) =
        x.regs (selectorUnitGeneratorBank r k)) ∧
      y.regs (selectorUnitInterpreterBank r EntryRegs.stackBase) = stack ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      (∀ p, OutsideWords ws.descriptors ws.descriptorWords p →
        OutsideWords ws.frames ws.frameWords p → OutsideWords ws.stream ws.streamWords p →
        OutsideWords stack stackWords p → OutsideWords oracleBase oracleWords p →
        y.mem p = x.mem p) := by
  let ib := selectorUnitInterpreterBank r
  let gb := selectorUnitGeneratorBank r
  let ob := selectorUnitOracleBank r
  let stream := entryStream (pathEntryPlan construction η ν u) 0
  let words := 8 * stream.length
  obtain ⟨a, ha, ⟨haEnd, haFit, haBound, haSrc, haInputs, haFrame⟩, haKeep⟩ :=
    TreeMain.execBounded_rename_post (x := x) (f := gb) (Fin.castLE_injective (by omega)) hgen
  have haInputs' (k : Fin 50) (hk : k.val < 9) : a.regs (gb k) = x.regs (gb k) := haInputs k hk
  have haPC := (haInputs' EntryGeneratorRegs.streamBase (by decide)).trans hpc
  have haStack : a.regs (ib EntryRegs.stackBase) = stack :=
    (haKeep _ (fun k => selectorUnitEntry_banks_disjoint r k _)).trans hStack
  have haInv : invariant (a.comap ob) := by
    apply hInvGen (x.comap ob) _ hInv
    · funext k
      exact haKeep _ (fun i => selectorUnitEntry_banks_disjoint r i (entryOracleBank r k))
    · exact haFrame
  let b := a.set (ib EntryRegs.cursor) (a.regs (gb EntryGeneratorRegs.streamBase))
  let c := b.set (ib EntryRegs.streamEnd) (b.regs (gb EntryGeneratorRegs.streamNext))
  have hb : ExecBounded (B := Basis.standard) W L
      (.op (.copy (ib EntryRegs.cursor) (gb EntryGeneratorRegs.streamBase))) a b 1 := ExecBounded.copy
  have hc : ExecBounded (B := Basis.standard) W L
      (.op (.copy (ib EntryRegs.streamEnd) (gb EntryGeneratorRegs.streamNext))) b c 1 := ExecBounded.copy
  have hcPC : (c.comap ib).regs EntryRegs.cursor = ws.stream := by
    change c.regs (ib EntryRegs.cursor) = _
    have hne : EntryRegs.cursor (r := r) ≠ EntryRegs.streamEnd := by
      intro he
      exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
    rw [Data.set_regs_of_ne ((selectorUnitInterpreterBank_inj r).ne hne), Data.set_regs_self, haPC]
  have hcEnd : (c.comap ib).regs EntryRegs.streamEnd = ws.stream + words := by
    change c.regs (ib EntryRegs.streamEnd) = _
    rw [Data.set_regs_self, Data.set_regs_of_ne (selectorUnitEntry_banks_disjoint r _ _)]
    exact haEnd
  have hcStack : (c.comap ib).regs EntryRegs.stackBase = stack := by
    change c.regs (ib EntryRegs.stackBase) = _
    have hEnd : EntryRegs.stackBase (r := r) ≠ EntryRegs.streamEnd := by
      intro he
      exact (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val he)
    have hCursor : EntryRegs.stackBase (r := r) ≠ EntryRegs.cursor := by
      intro he
      exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val he)
    rw [Data.set_regs_of_ne ((selectorUnitInterpreterBank_inj r).ne hEnd),
      Data.set_regs_of_ne ((selectorUnitInterpreterBank_inj r).ne hCursor), haStack]
  have hcGen (k : Fin 50) (hk : k.val < 9) : c.regs (gb k) = x.regs (gb k) := by
    rw [Data.set_regs_of_ne (selectorUnitEntry_banks_disjoint r k _),
      Data.set_regs_of_ne (selectorUnitEntry_banks_disjoint r k _), haInputs' k hk]
  have hcOracle : (c.comap ib).comap (entryOracleBank r) = a.comap ob := by
    apply Data.ext
    · funext k
      change c.regs (ib (entryOracleBank r k)) = a.regs (ib (entryOracleBank r k))
      have hEnd := entry_oracle_bank_ne (i := EntryRegs.streamEnd) (show (1 : ℕ) < 32 by decide) k
      have hCursor := entry_oracle_bank_ne (i := EntryRegs.cursor) (show (0 : ℕ) < 32 by decide) k
      rw [Data.set_regs_of_ne ((selectorUnitInterpreterBank_inj r).ne hEnd),
        Data.set_regs_of_ne ((selectorUnitInterpreterBank_inj r).ne hCursor)]
    · rfl
  have hcMemFit (k : ℕ) (hk : k < stackWords) : Fits W (c.mem (stack + k)) := by
    change Fits W (a.mem (stack + k))
    have hKeep : a.mem (stack + k) = x.mem (stack + k) :=
      haFrame _ (outside_words_of_disjoint hSepDesc hk) (outside_words_of_disjoint hSepFrames hk)
        (outside_words_of_disjoint hSepStream hk)
    exact hKeep.symm ▸ hMemFit k hk
  have hSepStream' : DisjointWords stack stackWords ws.stream words := by
    have h := hSepStream.symm
    unfold DisjointWords at h ⊢
    exact h.imp id (fun hb => (Nat.add_le_add_left hSpace _).trans hb)
  have hcSrc : EntryStreamAt (c.comap ib) ws.stream stream := haSrc
  obtain ⟨y, hy, ⟨hyResult, hyInv, hyMem, _, hyStack, hyFit⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := c) (f := ib) (selectorUnitInterpreterBank_inj r)
      (entry_path_plan_interpreter_execBounded construction η ν u hjStar hu horacle hW hsize
        hcPC hcStack hStackFit hStackBound hsep hcMemFit (hcOracle.symm ▸ haInv)
        ⟨hcEnd, haFit, haBound, hSepStream', hSepOracle, hcSrc⟩)
  refine ⟨y, (ha.seq ((hb.seq hc).seq hy)).mono ?_, hyResult, hyInv, ?_, hyStack.trans hcStack, hyFit, ?_⟩
  · simp only [summaryUnitPathTime]
    omega
  · intro k hk
    exact (hyKeep _ (fun i => (selectorUnitEntry_banks_disjoint r k i).symm)).trans (hcGen k hk)
  · intro p hd hf hs hst ho
    exact (hyMem p hst ho).trans (haFrame p hd hf hs)

end DesignPIR.Lib.Summaries
