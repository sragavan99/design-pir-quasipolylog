import DesignPIR.Lib.RTreeTime.DirectFinalSummary
import DesignPIR.Lib.RTreeTime.DirectSelectorUnitEntry

/-! Evaluate a completed terminal coordinate using its generated instruction stream. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTwoTime Summaries SummariesAlt Tables TreeServers

/-- The shared summary loop expects its result at the original terminal entry slot. -/
def directFinalFieldEntryCode {r : ℕ} (gen : Code Basis.standard 64) (oracle : Code Basis.standard r)
    (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 96) :=
  let result : Fin (r + 96) := selectorUnitInterpreterBank (r + 14) EntryRegs.result
  .seq (directSelectorUnitCode gen oracle slots)
    (.op (.copy result (directSelectorUnitInterpreterBank r EntryRegs.result)))

/-- The shared direct path interpreter computes the exact summary entry for a
completion of the shared and selected letters. -/
theorem direct_final_field_entry_execBounded
    {Alphabet : Type} [Fintype Alphabet]
    {r W L j jStar genTime cost oracleBase oracleWords stack stackWords : ℕ}
    {labels : TruncationLabels j jStar} {construction : TruncationConstruction labels}
    {data : TruncationData labels} {ψ : StageField j →ₗ[F2] F2}
    {S : BlockSummaryFamily Alphabet labels} {layout : BlockSummaryLayout Alphabet jStar}
    (hc : construction.Valid) (hd : construction.MatchesData data ψ) (hs : IsSummaryLayout data S layout)
    (diamond : Alphabet) (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (z : Fin (lagrangeWidth j) → Alphabet)
    (hShared : (fun i : (labels.path p.1).sharedPositions => z i) = p.2)
    (hActive : (fun i : c.1.val => z ((labels.path p.1).terminalEmbedding ν i)) = c.2)
    {gen : Code Basis.standard 64} {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r}
    {invariant : Data r → Prop} {ws : SelectorUnitEntryWorkspace} {x : Data (r + 96)}
    (hGen : ∃ y, ExecBounded W L gen (x.comap (directSelectorUnitGeneratorBank r)) y genTime ∧
      DirectSelectorUnitGenerated W L ws (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0)
        (x.comap (directSelectorUnitGeneratorBank r)) y)
    (hPc : x.regs (directSelectorUnitGeneratorBank r 8) = ws.stream)
    (hStack : x.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack)
    (hStar : 1 ≤ jStar)
    (hOracle : DirectEntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost
      oracleBase oracleWords stack stackWords oracle slots
      (cast (congrArg StageEntries construction.stage_eq.symm) (EntryVector.ofBinary (tableRead Y z))) invariant)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W)
    (hSize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hStackFit : Fits W (stack + stackWords)) (hStackBound : stack + stackWords ≤ L)
    (hSep : DisjointWords oracleBase oracleWords stack stackWords)
    (hMemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hSepDesc : DisjointWords ws.descriptors ws.descriptorWords stack stackWords)
    (hSepFrames : DisjointWords ws.frames ws.frameWords stack stackWords)
    (hSepStream : DisjointWords ws.stream ws.streamWords stack stackWords)
    (hSpace : 8 * (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0).length ≤ ws.streamWords)
    (hSepOracle : DisjointWords oracleBase oracleWords ws.stream
      (8 * (entryStream (pathEntryPlan construction p.1 ν c.1.val) 0).length))
    (hInv : invariant (x.comap (directSelectorUnitOracleBank r)))
    (hInvGen : ∀ a b : Data r, invariant a → b.regs = a.regs →
      SelectorUnitEntryGenFrame ws a b → invariant b) :
    ∃ y, ExecBounded W L (directFinalFieldEntryCode gen oracle slots) x y
        (directSelectorUnitTime j jStar genTime cost + 1) ∧
      y.regs (selectorUnitInterpreterBank (r + 14) EntryRegs.result) =
        stageWord jStar (summaryEntry diamond data p ν c Y) ∧
      invariant (y.comap (directSelectorUnitOracleBank r)) ∧
      (∀ k : Fin 64, k.val < 9 → y.regs (directSelectorUnitGeneratorBank r k) =
        x.regs (directSelectorUnitGeneratorBank r k)) ∧
      y.regs (directSelectorUnitInterpreterBank r EntryRegs.stackBase) = stack ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      (∀ a, OutsideWords ws.descriptors ws.descriptorWords a →
        OutsideWords ws.frames ws.frameWords a → OutsideWords ws.stream ws.streamWords a →
        OutsideWords stack stackWords a → OutsideWords oracleBase oracleWords a → y.mem a = x.mem a) := by
  have hCard : c.1.val.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp c.1.property).2
  obtain ⟨a, ha, haWord, haInv, haInputs, haStack, haFit, haFrame⟩ :=
    direct_selector_unit_execBounded construction p.1 ν c.1.val hGen hPc hStack hStar hCard
      hOracle hW hSize hStackFit hStackBound hSep hMemFit hSepDesc hSepFrames hSepStream hSpace hSepOracle
      hInv hInvGen
  let target : Fin (r + 96) := selectorUnitInterpreterBank (r + 14) EntryRegs.result
  let source := directSelectorUnitInterpreterBank r EntryRegs.result
  let y := a.set target (a.regs source)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy target source)) a y 1 :=
    ExecBounded.copy
  have hOracleReg (i : Fin r) : directSelectorUnitOracleBank r i ≠ target := by
    intro h
    have hi := congrArg Fin.val h
    change 32 + i.val + 64 = 3 + 50 at hi
    omega
  have hStackReg : directSelectorUnitInterpreterBank r EntryRegs.stackBase ≠ target := by
    intro h
    have hi := congrArg Fin.val h
    change 2 + 64 = 3 + 50 at hi
    omega
  refine ⟨y, ha.seq hy, ?_, ?_, ?_, (Data.set_regs_of_ne hStackReg _).trans haStack, haFit, haFrame⟩
  · rw [final_terminal_summary_entry_of_completion diamond hc hd hs p ν c Y z hShared hActive]
    exact (Data.set_regs_self ..).trans haWord
  · dsimp only [y]
    rwa [Data.comap_set_of_forall_ne _ _ _ hOracleReg]
  · intro k hk
    have hInput : directSelectorUnitGeneratorBank r k ≠ target := by
      intro h
      have hi := congrArg Fin.val h
      change k.val = 3 + 50 at hi
      omega
    exact (Data.set_regs_of_ne hInput _).trans (haInputs k hk)

/-- Transport a verified oracle from the typed stage to its entry-plan depth. -/
theorem direct_entry_oracle_stage_cast {r top j W L cap cost base words stack stackWords : ℕ}
    (e : top = j) {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r}
    {values : StageEntries j} {ready : Data r → Prop}
    (h : DirectEntryOracleSpecBounded W L cap cost base words stack stackWords oracle slots values ready) :
    DirectEntryOracleSpecBounded W L cap cost base words stack stackWords oracle slots
      (cast (congrArg StageEntries e.symm) values) ready := by
  cases e
  exact h

/-- The completed root record occupies two physical words. The selected terminal
ordinal and cutoff mask go to the generator, while the record goes to its oracle. -/
def directRootFinalFieldArguments {r : ℕ} (lo hi : Fin r) (i : Fin 4) : Fin (r + 96) :=
  match i.val with
  | 0 => directSelectorUnitGeneratorBank r 2
  | 1 => directSelectorUnitGeneratorBank r 3
  | 2 => directSelectorUnitOracleBank r lo
  | _ => directSelectorUnitOracleBank r hi

/-- The completed descendant record is stored as an array of field letters. -/
def directNonrootFinalFieldArguments {r : ℕ} (record : Fin r) (i : Fin 3) : Fin (r + 96) :=
  match i.val with
  | 0 => directSelectorUnitGeneratorBank r 2
  | 1 => directSelectorUnitGeneratorBank r 3
  | _ => directSelectorUnitOracleBank r record

theorem direct_root_final_field_arguments_injective {r : ℕ} {lo hi : Fin r} (hne : lo ≠ hi) :
    (directRootFinalFieldArguments lo hi).Injective := by
  have hVal (i : Fin 4) : (directRootFinalFieldArguments lo hi i).val =
      if i.val = 0 then 2 else if i.val = 1 then 3
      else if i.val = 2 then 32 + lo.val + 64 else 32 + hi.val + 64 := by
    have hi := i.isLt
    interval_cases h : i.val <;> simp [directRootFinalFieldArguments, h,
      directSelectorUnitInterpreterBank, entryOracleBank]
  intro a b h
  have hv := congrArg Fin.val h
  rw [hVal a, hVal b] at hv
  apply Fin.ext
  have haBound := a.isLt
  have hbBound := b.isLt
  interval_cases a.val <;> interval_cases b.val <;> simp_all
  all_goals omega

theorem direct_nonroot_final_field_arguments_injective {r : ℕ} (record : Fin r) :
    (directNonrootFinalFieldArguments record).Injective := by
  have hVal (i : Fin 3) : (directNonrootFinalFieldArguments record i).val =
      if i.val = 0 then 2 else if i.val = 1 then 3 else 32 + record.val + 64 := by
    have hi := i.isLt
    interval_cases h : i.val <;> simp [directNonrootFinalFieldArguments, h,
      directSelectorUnitInterpreterBank, entryOracleBank]
  intro a b h
  have hv := congrArg Fin.val h
  rw [hVal a, hVal b] at hv
  apply Fin.ext
  have haBound := a.isLt
  have hbBound := b.isLt
  interval_cases a.val <;> interval_cases b.val <;> simp_all

/-- Pass a split completed record to a direct field-entry call in the shared summary loop. -/
def directRootFinalPackedEvaluateCode {r : ℕ} (lo hi : Fin r) (gen : Code Basis.standard 64)
    (oracle : Code Basis.standard r) (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 184) :=
  directPackedEntryEvaluationCode (r := r + 14) directRootEntryArgumentSources
    (directRootFinalFieldArguments lo hi) (directFinalFieldEntryCode gen oracle slots)

/-- Pass the base address of a completed record array to the direct field-entry call. -/
def directNonrootFinalPackedEvaluateCode {r : ℕ} (record : Fin r) (gen : Code Basis.standard 64)
    (oracle : Code Basis.standard r) (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 184) :=
  directPackedEntryEvaluationCode (r := r + 14) directNonrootEntryArgumentSources
    (directNonrootFinalFieldArguments record) (directFinalFieldEntryCode gen oracle slots)

end DesignPIR.Lib.RTreeTime

