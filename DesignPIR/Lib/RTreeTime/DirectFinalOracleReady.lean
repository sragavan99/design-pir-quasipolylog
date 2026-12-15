import DesignPIR.Lib.RTreeTime.DirectFinalProvider
import DesignPIR.Lib.RTreeTime.DirectFinalQuerySetup

/-! Retain completed records across repeated final-entry coefficient lookups. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr RTwoTime Summaries SummariesAlt Tables TreeBuild TreeServers

private abbrev finalOracleR (d : ℕ) := recursiveSelectorRegisters 7 d + 29

/-- The root high limb is kept outside the coefficient provider's scratch bank. -/
def directFinalProviderStableHigh : Fin (finalOracleR 0) :=
  Fin.natAdd (recursiveSelectorRegisters 7 0) 0

/-- The native record register retained by an entry provider. -/
def directFinalProviderRecordReg : (d : ℕ) → Fin (recursiveSelectorRegisters 7 d)
  | 0 => recursiveSelectorRootBank 7 56
  | d + 1 => (decodingWeightProviderRegs (d + 1)).record

/-- The completed record stays mounted for the entire path interpreter. -/
def directFinalOracleRecordLayout : (d : ℕ) → ℕ → DirectParentRecordLayout (finalOracleR d)
  | 0, _ => .split directFinalProviderRootRecordLow directFinalProviderStableHigh
  | d + 1, base => .array (directFinalProviderNonrootRecord d) base

/-- Copy the retained root high limb to the native scratch register for each row. -/
def directFinalMountedProviderCode (stages : DirectSelectorStages) :
    (d : ℕ) → Code Basis.standard (finalOracleR d)
  | 0 => .seq (.op (.copy directFinalProviderRootRecordHigh directFinalProviderStableHigh))
      ((stages.code 0).rename (directFinalProviderBank _))
  | d + 1 => (stages.code (d + 1)).rename (directFinalProviderBank _)

def directFinalMountedProviderTime (n J jStar : ℕ) (prepTime rowTime : ℕ → ℕ) (d : ℕ) : ℕ :=
  directSelectorStageTime n J jStar prepTime rowTime d + if d = 0 then 1 else 0

def directFinalMountedOracleCode (stages : DirectSelectorStages) (d : ℕ) :
    Code Basis.standard (finalOracleR d) :=
  directFinalEntryOracleCode (directFinalProviderRegs d) (directFinalMountedProviderCode stages d)

abbrev directFinalOracleGlobal (d : ℕ) (i : Fin 7) : Fin (finalOracleR d) :=
  directFinalProviderBank _ ((recursiveSelectorProviderSlots 7 d).global i)

private theorem final_oracle_fixed {d : ℕ} {k : Fin (finalOracleR d)}
    (hLo : k ≠ (directFinalProviderRegs d).slots.maskLow)
    (hHi : k ≠ (directFinalProviderRegs d).slots.maskHigh)
    (hk : k.val ≤ recursiveSelectorRegisters 7 d ∨
      recursiveSelectorRegisters 7 d + 2 ≤ k.val ∧ k.val ≤ recursiveSelectorRegisters 7 d + 5) :
    (directFinalProviderRegs d).Fixed k := by
  have hResult : (directFinalProviderRegs d).slots.result.val = recursiveSelectorRegisters 7 d + 1 := rfl
  have hGuard (i : Fin 11) : ((directFinalProviderRegs d).guardBank i).val =
      recursiveSelectorRegisters 7 d + (6 + i.val) := rfl
  have hLookup (i : Fin 12) : ((directFinalProviderRegs d).lookupBank i).val =
      recursiveSelectorRegisters 7 d + (17 + i.val) := rfl
  refine ⟨hLo, hHi, ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    rw [hResult] at hv
    omega
  · intro i h
    have hv := congrArg Fin.val h
    rw [hGuard] at hv
    omega
  · intro i h
    have hv := congrArg Fin.val h
    rw [hLookup] at hv
    omega

private theorem final_oracle_fixed_extra {d : ℕ} (i : Fin 29) (hi : 2 ≤ i.val ∧ i.val ≤ 5) :
    (directFinalProviderRegs d).Fixed (Fin.natAdd (recursiveSelectorRegisters 7 d) i) := by
  have hLo : (directFinalProviderRegs d).slots.maskLow.val < recursiveSelectorRegisters 7 d :=
    (directFinalProviderMaskLow d).isLt
  have hHi : (directFinalProviderRegs d).slots.maskHigh.val ≤ recursiveSelectorRegisters 7 d := by
    cases d with
    | zero => decide
    | succ d => exact le_rfl
  apply final_oracle_fixed
  · intro h
    have hv := congrArg Fin.val h
    change recursiveSelectorRegisters 7 d + i.val = _ at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    change recursiveSelectorRegisters 7 d + i.val = _ at hv
    omega
  · exact Or.inr ⟨Nat.add_le_add_left hi.1 _, Nat.add_le_add_left hi.2 _⟩

theorem direct_final_oracle_global_fixed (d : ℕ) (i : Fin 7) :
    (directFinalProviderRegs d).Fixed (directFinalOracleGlobal d i) := by
  apply final_oracle_fixed
  · intro h
    cases d with
    | zero =>
      exact (recursive_selector_root_global_disjoint 7 i 57) ((Fin.castAdd_injective _ _ ) h)
    | succ d =>
      exact (recursiveSelectorProviderSlots 7 (d + 1)).global_ne_mask i ((Fin.castAdd_injective _ _) h)
  · intro h
    cases d with
    | zero =>
      exact (recursive_selector_root_global_disjoint 7 i 53) ((Fin.castAdd_injective _ _) h)
    | succ d =>
      have hv := congrArg Fin.val h
      have hi := ((recursiveSelectorProviderSlots 7 (d + 1)).global i).isLt
      change ((recursiveSelectorProviderSlots 7 (d + 1)).global i).val =
        recursiveSelectorRegisters 7 (d + 1) at hv
      omega
  · exact Or.inl ((recursiveSelectorProviderSlots 7 d).global i).isLt.le

theorem direct_final_oracle_record_fixed {d base : ℕ} {k : Fin (finalOracleR d)}
    (hk : (directFinalOracleRecordLayout d base).UsesRegister k) :
    (directFinalProviderRegs d).Fixed k := by
  cases d with
  | zero =>
    change k = directFinalProviderRootRecordLow ∨ k = directFinalProviderStableHigh at hk
    rcases hk with rfl | rfl <;> constructor <;> decide
  | succ d =>
    change k = directFinalProviderNonrootRecord d at hk
    subst k
    apply final_oracle_fixed
    · intro h
      exact (recursiveSelectorProviderSlots 7 (d + 1)).record_ne_mask ((Fin.castAdd_injective _ _) h)
    · intro h
      have hv := congrArg Fin.val h
      have hi := (directFinalProviderRecordReg (d + 1)).isLt
      change (directFinalProviderRecordReg (d + 1)).val = recursiveSelectorRegisters 7 (d + 1) at hv
      omega
    · exact Or.inl (directFinalProviderRecordReg (d + 1)).isLt.le

/-- All persistent query inputs, with a prefix reference that excludes writable workspaces. -/
structure DirectFinalOracleStatic {N : ℕ} (d J jStar j W H stride readOnlyEnd : ℕ)
    (query : Bits N) (reference : ℕ → ℕ) (x : Data (finalOracleR d)) : Prop where
  header : ∀ i, x.regs (directFinalOracleGlobal d i) =
    canonicalSelectorHeaderWords J jStar H stride H (H + stride) i
  width : x.regs (directFinalProviderRegs d).width = lagrangeWidth j
  cap : x.regs (directFinalProviderRegs d).cap = lagrangeQueryCap j
  queryReady : DirectFinalQueryReady W (directFinalProviderRegs d) query x
  memory : ∀ a < readOnlyEnd, x.mem a = reference a

/-- The final oracle also retains the record for the current coordinate. -/
def DirectFinalOracleReady {n J jStar d j N : ℕ} (u : TaskAt n J jStar d j)
    (W L H stride readOnlyEnd recordBase : ℕ) (query : Bits N) (reference : ℕ → ℕ)
    (z : Fin (lagrangeWidth j) → u.Alphabet) (x : Data (finalOracleR d)) : Prop :=
  DirectFinalOracleStatic d J jStar j W H stride readOnlyEnd query reference x ∧
    DirectParentRecordAt W L u.letterCoord z (directFinalOracleRecordLayout d recordBase) x

theorem DirectFinalOracleStatic.frame {d J jStar j W H stride readOnlyEnd N : ℕ}
    {query : Bits N} {reference : ℕ → ℕ} {x y : Data (finalOracleR d)}
    (hx : DirectFinalOracleStatic d J jStar j W H stride readOnlyEnd query reference x)
    (hEnd : 3 + (pack W query).length ≤ readOnlyEnd)
    (hRegs : ∀ k, (directFinalProviderRegs d).Fixed k → y.regs k = x.regs k)
    (hMem : ∀ a < readOnlyEnd, y.mem a = x.mem a) :
    DirectFinalOracleStatic d J jStar j W H stride readOnlyEnd query reference y := by
  have hFixed (i : Fin 29) (hi : 2 ≤ i.val ∧ i.val ≤ 5) :=
    final_oracle_fixed_extra (d := d) i hi
  exact ⟨fun i => (hRegs _ (direct_final_oracle_global_fixed d i)).trans (hx.header i),
    (hRegs _ (hFixed 2 (by decide))).trans hx.width, (hRegs _ (hFixed 3 (by decide))).trans hx.cap,
    hx.queryReady.frame_below (hRegs _ (hFixed 4 (by decide))) (hRegs _ (hFixed 5 (by decide))) hEnd hMem,
    fun a ha => (hMem a ha).trans (hx.memory a ha)⟩

/-- The record and metadata survive any operation framing their registers and memory. -/
theorem DirectFinalOracleReady.frame {n J jStar d j N W L H stride readOnlyEnd recordBase : ℕ}
    {u : TaskAt n J jStar d j} {query : Bits N} {reference : ℕ → ℕ}
    {z : Fin (lagrangeWidth j) → u.Alphabet} {x y : Data (finalOracleR d)}
    (hx : DirectFinalOracleReady u W L H stride readOnlyEnd recordBase query reference z x)
    (hEnd : 3 + (pack W query).length ≤ readOnlyEnd)
    (hRegs : ∀ k, (directFinalProviderRegs d).Fixed k → y.regs k = x.regs k)
    (hMem : ∀ a < readOnlyEnd, y.mem a = x.mem a)
    (hRecord : ∀ a, (directFinalOracleRecordLayout d recordBase).UsesWord (lagrangeWidth j) a →
      y.mem a = x.mem a) :
    DirectFinalOracleReady u W L H stride readOnlyEnd recordBase query reference z y :=
  ⟨hx.1.frame hEnd hRegs hMem, hx.2.frame (fun _ hk => hRegs _ (direct_final_oracle_record_fixed hk)) hRecord⟩

private theorem final_mounted_provider_preserves (stages : DirectSelectorStages) (d : ℕ)
    (k : Fin (finalOracleR d))
    (hRoot : d = 0 → k.val ≠ 52)
    (hNative : ∀ i, directFinalProviderBank (recursiveSelectorRegisters 7 d) i = k →
      (stages.code d).Preserves i) :
    (directFinalMountedProviderCode stages d).Preserves k := by
  have hRename := Code.preserves_rename_of_forall hNative
  cases d with
  | zero =>
    refine ⟨?_, hRename⟩
    show some directFinalProviderRootRecordHigh ≠ some k
    intro h
    exact hRoot rfl (congrArg Fin.val (Option.some.inj h)).symm
  | succ d => exact hRename

private theorem final_mounted_provider_preserves_extra (stages : DirectSelectorStages) (d : ℕ)
    (i : Fin 29) :
    (directFinalMountedProviderCode stages d).Preserves (Fin.natAdd (recursiveSelectorRegisters 7 d) i) := by
  apply final_mounted_provider_preserves
  · rintro rfl h
    change 74 + i.val = 52 at h
    omega
  · intro k h
    have hv := congrArg Fin.val h
    change k.val = recursiveSelectorRegisters 7 d + i.val at hv
    have := k.isLt
    omega

private theorem final_mounted_provider_preserves_global (stages : DirectSelectorStages) (d : ℕ)
    (i : Fin 7)
    (hPrepare : ∀ k, d = k + 1 →
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global i)) :
    (directFinalMountedProviderCode stages d).Preserves (directFinalOracleGlobal d i) := by
  apply final_mounted_provider_preserves
  · rintro rfl h
    change 67 + i.val = 52 at h
    omega
  · intro k hk
    have he := (Fin.castAdd_injective _ _) hk
    rw [he]
    exact stages.code_preserves_global d i hPrepare

private theorem final_mounted_provider_preserves_record (stages : DirectSelectorStages) (d base : ℕ)
    (hNative : (stages.code d).Preserves (directFinalProviderRecordReg d))
    {k : Fin (finalOracleR d)} (hk : (directFinalOracleRecordLayout d base).UsesRegister k) :
    (directFinalMountedProviderCode stages d).Preserves k := by
  cases d with
  | zero =>
    change k = directFinalProviderRootRecordLow ∨ k = directFinalProviderStableHigh at hk
    rcases hk with rfl | rfl
    · apply final_mounted_provider_preserves
      · exact fun _ => by decide
      · intro i hi
        rw [(Fin.castAdd_injective _ _) hi]
        exact hNative
    · exact final_mounted_provider_preserves_extra stages 0 0
  | succ d =>
    change k = directFinalProviderNonrootRecord d at hk
    subst k
    apply final_mounted_provider_preserves
    · simp
    · intro i hi
      rw [(Fin.castAdd_injective _ _) hi]
      exact hNative

private def FinalOracleMask (j d W : ℕ) (a : Finset (Fin (lagrangeWidth j))) (x : Data (finalOracleR d)) : Prop :=
  x.regs (directFinalProviderRegs d).slots.maskLow = entryMask a % 2 ^ W ∧
    x.regs (directFinalProviderRegs d).slots.maskHigh = entryMask a / 2 ^ W

open Classical in
private theorem direct_final_mounted_weight_provider
    {n J jStar d j W L H stride readOnlyEnd recordBase N : ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (u : TaskAt n J jStar d j) (κ : u.I) (query : Bits N) (reference : ℕ → ℕ)
    (hWidth : lagrangeWidth j ≤ 2 * W)
    (hDescWidth : 0 < d → lagrangeWidth j ≤ W)
    (hSep : DisjointWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d)
      recordBase (lagrangeWidth j))
    (hProvider : ∀ mem, (∀ a < readOnlyEnd, mem a = reference a) →
      DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H stride mem) :
    ∀ z, DirectWeightStageProvider (W := W) (L := L)
      (cost := directFinalMountedProviderTime n J jStar prepTime rowTime d)
      (base := canonicalSelectorProviderBase H stride) (span := canonicalSelectorProviderSpan stride d)
      u.task u.arity_le u.diamond κ u.queryCoord (directFinalProviderRegs d).row
      (directFinalMountedProviderCode stages d)
      (DirectFinalOracleReady u W L H stride readOnlyEnd recordBase query reference z)
      (fun a record x => record = z ∧ FinalOracleMask j d W a x) := by
  intro z x a ha record hx hm
  obtain ⟨he, hm⟩ := hm
  subst record
  let b := directFinalProviderBank (recursiveSelectorRegisters 7 d)
  have hExact := hProvider x.mem hx.1.memory
  have hNativeReady {y : Data (finalOracleR d)} (hMem : y.mem = x.mem)
      (hHeader : ∀ i, y.regs (directFinalOracleGlobal d i) = x.regs (directFinalOracleGlobal d i)) :
      DirectSelectorReady d J jStar H stride x.mem (y.comap b) :=
    ⟨fun i => (hHeader i).trans (hx.1.header i), fun addr _ => congrFun hMem addr⟩
  have hCall (y : Data (finalOracleR d)) (hyMem : y.mem = x.mem)
      (hHeader : ∀ i, y.regs (directFinalOracleGlobal d i) = x.regs (directFinalOracleGlobal d i))
      (hArg : DirectSelectorArguments u W L H stride a z (y.comap b)) :=
    direct_final_weight_provider_rename u.task u.arity_le u.diamond κ u.queryCoord
      (ready := fun x => x = y) (fun v h => h ▸ hNativeReady hyMem hHeader) hExact y a ha z rfl hArg
  cases d with
  | zero =>
    let y := x.set directFinalProviderRootRecordHigh (x.regs directFinalProviderStableHigh)
    have hCopy : ExecBounded (B := Basis.standard) W L (.op (.copy directFinalProviderRootRecordHigh directFinalProviderStableHigh))
        x y 1 := ExecBounded.copy
    have hyHead (i : Fin 7) : y.regs (directFinalOracleGlobal 0 i) = x.regs (directFinalOracleGlobal 0 i) := by
      apply Data.set_regs_of_ne
      intro h
      have hv := congrArg Fin.val h
      change 67 + i.val = 52 at hv
      omega
    have hRecord : DirectParentRecordAt W L u.letterCoord z (.root (recursiveSelectorRootBank 7))
        (y.comap b) := by
      have hLow : y.regs directFinalProviderRootRecordLow = x.regs directFinalProviderRootRecordLow :=
        Data.set_regs_of_ne (by decide) _
      have hHigh : y.regs directFinalProviderRootRecordHigh = x.regs directFinalProviderStableHigh :=
        Data.set_regs_self ..
      change twoWordValue W (y.regs directFinalProviderRootRecordLow) (y.regs directFinalProviderRootRecordHigh) =
        (recordCode u.letterCoord z).val ∧ Fits W (y.regs directFinalProviderRootRecordLow) ∧
          Fits W (y.regs directFinalProviderRootRecordHigh)
      rw [hLow, hHigh]
      exact hx.2
    have hyLo : y.regs (directFinalProviderRegs 0).slots.maskLow = entryMask a % 2 ^ W :=
      (Data.set_regs_of_ne (by decide) _).trans hm.1
    have hyHi : y.regs (directFinalProviderRegs 0).slots.maskHigh = entryMask a / 2 ^ W :=
      (Data.set_regs_of_ne (by decide) _).trans hm.2
    obtain ⟨v, hv, hvFrame, hPost⟩ := hCall y rfl hyHead
      (direct_final_root_selector_arguments u a z hRecord hWidth hyLo hyHi)
    refine ⟨v, (hCopy.seq hv).mono ?_, hvFrame, hPost⟩
    simp [directFinalMountedProviderTime, Nat.add_comm]
  | succ d =>
    obtain ⟨y, hy, hPost⟩ := hCall x rfl (fun _ => rfl)
      (direct_final_nonroot_selector_arguments u a z hx.2 (hDescWidth (Nat.succ_pos d)) hSep hm.1)
    exact ⟨y, hy, hPost⟩

set_option maxHeartbeats 600000 in
open Classical in
/-- The final masked-table lookup refreshes the provider's reference at each
call, while preserving the shared query, ancestry data and completed record. -/
theorem direct_final_mounted_oracle_specBounded
    {n J jStar d j W L cap H stride stack stackWords readOnlyEnd recordBase : ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (u : TaskAt n J jStar d j) (κ : u.I) (query : Bits (targetLength J jStar (d + 1)))
    (reference : ℕ → ℕ) (z : Fin (lagrangeWidth j) → u.Alphabet)
    (hProvider : ∀ mem, (∀ a < readOnlyEnd, mem a = reference a) →
      DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H stride mem)
    (hPrepare : ∀ k, d = k + 1 → ∀ i,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global i))
    (hNativeRecord : (stages.code d).Preserves (directFinalProviderRecordReg d))
    (hWidth : lagrangeWidth j ≤ 2 * W) (hDescWidth : 0 < d → lagrangeWidth j ≤ W)
    (hSep : DisjointWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d)
      recordBase (lagrangeWidth j))
    (hQueryFit : Fits W (3 + (pack W query).length)) (hQueryBound : 3 + (pack W query).length ≤ L)
    (hQueryEnd : 3 + (pack W query).length ≤ readOnlyEnd)
    (hStack : readOnlyEnd ≤ stack) (hProviderEnd : readOnlyEnd ≤ canonicalSelectorProviderBase H stride)
    (hRecordStack : ∀ a, (directFinalOracleRecordLayout d recordBase).UsesWord (lagrangeWidth j) a → a < stack)
    (hRecordProvider : ∀ a, (directFinalOracleRecordLayout d recordBase).UsesWord (lagrangeWidth j) a →
      a < canonicalSelectorProviderBase H stride) :
    let base := canonicalSelectorProviderBase H stride
    let span := canonicalSelectorProviderSpan stride d
    let cost := directFinalMountedProviderTime n J jStar prepTime rowTime d
    let Y := u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ (fun s => query (u.queryCoord s))
    DirectEntryOracleSpecBounded W L cap (directFinalEntryOracleTime j (targetLength J jStar (d + 1)) cost)
      base span stack stackWords (directFinalMountedOracleCode stages d) (directFinalProviderRegs d).slots
      (EntryVector.ofBinary (tableRead Y z)) (DirectFinalOracleReady u W L H stride readOnlyEnd recordBase query reference z) := by
  dsimp only
  let regs := directFinalProviderRegs d
  let ready := DirectFinalOracleReady u W L H stride readOnlyEnd recordBase query reference z
  obtain ⟨hGuard, hLookup, hMask, hLo, hHi, hWidthReg, hCapReg, hQueryReg, hLengthReg⟩ :=
    direct_final_provider_registers_separate d
  refine direct_final_entry_oracle_specBounded u.task u.arity_le u.diamond κ u.queryCoord query z regs
    (directFinalMountedProviderCode stages d) ready (fun a record x => record = z ∧ FinalOracleMask j d W a x)
    hGuard hLookup hMask hLo hHi hWidthReg hCapReg hQueryReg hLengthReg hWidth hQueryFit hQueryBound
    (fun _ hx => ⟨hx.1.width, hx.1.cap⟩) (DirectFinalQueryReady.oracle_query fun _ hx => hx.1.queryReady)
    ?_ ?_ (fun _ _ _ _ hl hh => ⟨rfl, hl, hh⟩) ?_
    (direct_final_mounted_weight_provider stages prepTime rowTime u κ query reference hWidth hDescWidth hSep hProvider z)
  · intro x y hx hm hr
    exact hx.frame hQueryEnd hr (fun a _ => congrFun hm a) (fun a _ => congrFun hm a)
  · intro x a v hx ha _ _
    exact hx.frame hQueryEnd (fun _ _ => rfl)
      (fun p hp => Data.write_mem_of_ne (hp.trans_le (hStack.trans ha)).ne v)
      (fun p hp => Data.write_mem_of_ne ((hRecordStack p hp).trans_le ha).ne v)
  · intro a x y _ hx _ hy hFrame
    have hMem (p : ℕ) (hp : p < canonicalSelectorProviderBase H stride) : y.mem p = x.mem p :=
      hFrame p (.inl hp)
    have hExtra (i : Fin 29) := hy.regs_eq (final_mounted_provider_preserves_extra stages d i)
    exact ⟨⟨fun i => (hy.regs_eq (final_mounted_provider_preserves_global stages d i
          (fun k hk => hPrepare k hk i))).trans (hx.1.header i),
        (hExtra 2).trans hx.1.width, (hExtra 3).trans hx.1.cap,
        hx.1.queryReady.frame_below (hExtra 4) (hExtra 5) (hQueryEnd.trans hProviderEnd) hMem,
        fun p hp => (hMem p (hp.trans_le hProviderEnd)).trans (hx.1.memory p hp)⟩,
      hx.2.frame (fun _ hk => hy.regs_eq (final_mounted_provider_preserves_record stages d recordBase hNativeRecord hk))
        (fun p hp => hMem p (hRecordProvider p hp))⟩

end DesignPIR.Lib.RTreeTime
