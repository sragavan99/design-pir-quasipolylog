import DesignPIR.Lib.RTreeTime.DirectSelectorAncestry

/-! Mount the preceding TREE selector stage as a two-word parent unit oracle. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Finset RAddr RTwoTime SummariesAlt Tables TreeBuild TreeClient TreeMain TreeServers

set_option autoImplicit false

private def directSelectorParentFixed (parent : ℕ) (i : Fin 31) : Fin (parent + 31) :=
  ⟨i.val, by have := i.isLt; omega⟩

/-- The native selector bank follows the oracle's input, guard and lookup registers. -/
def directSelectorParentBank (parent : ℕ) (i : Fin parent) : Fin (parent + 31) :=
  ⟨31 + i.val, by have := i.isLt; omega⟩

theorem direct_selector_parent_bank_injective (parent : ℕ) :
    (directSelectorParentBank parent).Injective :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem direct_selector_parent_bank_ne {parent : ℕ} (i : Fin parent)
    {k : Fin (parent + 31)} (hk : k.val < 31) : directSelectorParentBank parent i ≠ k := by
  intro h
  have hv : 31 + i.val = k.val := congrArg Fin.val h
  omega

/-- The runtime width register in the fixed oracle prefix. -/
def directSelectorParentWidth (parent : ℕ) : Fin (parent + 31) :=
  directSelectorParentFixed parent 4

/-- The runtime dictionary cap in the fixed oracle prefix. -/
def directSelectorParentCap (parent : ℕ) : Fin (parent + 31) :=
  directSelectorParentFixed parent 5

/-- The lookup reads the coefficient row directly from the native return register. -/
def directSelectorParentRegs {parent : ℕ} (row : Fin parent) : DirectParentUnitOracleRegs (parent + 31) where
  slots := ⟨directSelectorParentFixed parent 0, directSelectorParentFixed parent 1,
    directSelectorParentFixed parent 2⟩
  ordinal := directSelectorParentFixed parent 3
  row := directSelectorParentBank parent row
  guardBank i := directSelectorParentFixed parent ⟨8 + i.val, by have := i.isLt; omega⟩
  lookupBank i := directSelectorParentFixed parent ⟨19 + i.val, by have := i.isLt; omega⟩

/-- The caller retains the root's two record words or the descendant's array base. -/
def directSelectorParentRecordLayout (d arrayBase : ℕ) :
    DirectParentRecordLayout (recursiveSelectorRegisters 7 d + 31) :=
  match d with
  | 0 => .split (directSelectorParentFixed _ 6) (directSelectorParentFixed _ 7)
  | _ + 1 => .array (directSelectorParentFixed _ 6) arrayBase

/-- The header lives in the provider bank, and the completed record and guard operands
remain in the oracle prefix across calls. -/
structure DirectSelectorParentReady {n J jStar d j : ℕ}
    (W L H stride : ℕ) (u : TaskAt n J jStar d j) (z : Fin (lagrangeWidth j) → u.Alphabet)
    (arrayBase : ℕ) (memory : ℕ → ℕ) (x : Data (recursiveSelectorRegisters 7 d + 31)) : Prop where
  header : DirectSelectorReady d J jStar H stride memory
    (x.comap (directSelectorParentBank (recursiveSelectorRegisters 7 d)))
  record : DirectParentRecordAt W L u.letterCoord z (directSelectorParentRecordLayout d arrayBase) x
  width : x.regs (directSelectorParentWidth (recursiveSelectorRegisters 7 d)) = lagrangeWidth j
  cap : x.regs (directSelectorParentCap (recursiveSelectorRegisters 7 d)) = lagrangeQueryCap j

private abbrev rootProvider : ℕ := recursiveSelectorRegisters 7 0

private abbrev directSelectorRootInputSources : Fin 4 → Fin (rootProvider + 31) :=
  ![directSelectorParentFixed rootProvider 0, directSelectorParentFixed rootProvider 1,
    directSelectorParentFixed rootProvider 6, directSelectorParentFixed rootProvider 7]

private abbrev directSelectorRootInputDest : Fin 4 → Fin rootProvider :=
  recursiveSelectorRootBank 7 ∘ ![57, 53, 56, 52]

private abbrev directSelectorChildInputSources (d : ℕ) :
    Fin 2 → Fin (recursiveSelectorRegisters 7 (d + 1) + 31) :=
  ![directSelectorParentFixed _ 0, directSelectorParentFixed _ 6]

private abbrev directSelectorChildInputDest (d : ℕ) :
    Fin 2 → Fin (recursiveSelectorRegisters 7 (d + 1)) :=
  let slots := recursiveSelectorProviderSlots 7 (d + 1)
  ![slots.mask, slots.record]

private def directSelectorParentArgsCode :
    (d : ℕ) → Code Basis.standard (recursiveSelectorRegisters 7 d + 31)
  | 0 => copyBank directSelectorRootInputSources
      (directSelectorParentBank _ ∘ directSelectorRootInputDest) (directSelectorParentFixed _ 0)
  | d + 1 => copyBank (directSelectorChildInputSources d)
      (directSelectorParentBank _ ∘ directSelectorChildInputDest d) (directSelectorParentFixed _ 0)

/-- Copy the current mask and completed record into the mounted selector stage. -/
def directSelectorParentCallCode (d : ℕ)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d)) :
    Code Basis.standard (recursiveSelectorRegisters 7 d + 31) :=
  .seq (directSelectorParentArgsCode d) (provider.rename (directSelectorParentBank _))

/-- The root copies both halves of the mask and record. A descendant copies the
single-word mask and the record array's base. -/
def directSelectorParentCallTime (d cost : ℕ) : ℕ :=
  (if d = 0 then 5 else 3) + cost

private theorem direct_selector_parent_args_execBounded
    {n J jStar d j W L H stride arrayBase : ℕ} {memory : ℕ → ℕ}
    (u : TaskAt n J jStar d j) (z : Fin (lagrangeWidth j) → u.Alphabet)
    (mask : Finset (Fin (lagrangeWidth j))) {x : Data (recursiveSelectorRegisters 7 d + 31)}
    (hx : DirectSelectorParentReady W L H stride u z arrayBase memory x)
    (hLow : x.regs (directSelectorParentRegs (decodingWeightProviderRegs d).row).slots.maskLow =
      entryMask mask % 2 ^ W)
    (hHigh : x.regs (directSelectorParentRegs (decodingWeightProviderRegs d).row).slots.maskHigh =
      entryMask mask / 2 ^ W)
    (hWide : lagrangeWidth j ≤ 2 * W) (hNarrow : 0 < d → lagrangeWidth j ≤ W)
    (hPairSep : 0 < d → DisjointWords (canonicalNonrootRegions H stride d).factors.source
      (2 * lagrangeWidth j) arrayBase (lagrangeWidth j))
    (hRecordSep : ∀ addr, (directSelectorParentRecordLayout d arrayBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) addr) :
    let bank := directSelectorParentBank (recursiveSelectorRegisters 7 d)
    ∃ a, ExecBounded W L (directSelectorParentArgsCode d) x a (if d = 0 then 5 else 3) ∧
      DirectSelectorReady d J jStar H stride memory (a.comap bank) ∧
      DirectSelectorArguments u W L H stride mask z (a.comap bank) ∧ a.mem = x.mem ∧
      (∀ k, (∀ i, bank i ≠ k) → a.regs k = x.regs k) := by
  have hMaskEq : entryMask mask = recordPositionMask mask :=
    (entry_mask_eq_finset_position_mask mask).trans (finset_position_mask_eq_record_position_mask mask)
  cases d with
  | zero =>
    let bank := directSelectorParentBank rootProvider
    obtain ⟨a, ha, haMemory, haRegs, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
      directSelectorRootInputSources (bank ∘ directSelectorRootInputDest) (directSelectorParentFixed _ 0)
      ((direct_selector_parent_bank_injective _).comp (by decide : directSelectorRootInputDest.Injective))
      (fun i k => (direct_selector_parent_bank_ne _ (by fin_cases i <;> decide)).symm) W L x
    have hGlobal (i : Fin 7) :
        (a.comap bank).regs ((recursiveSelectorProviderSlots 7 0).global i) =
          (x.comap bank).regs ((recursiveSelectorProviderSlots 7 0).global i) :=
      haKeep _ (fun k => (direct_selector_parent_bank_injective _).ne
        (recursive_selector_root_global_disjoint 7 i _).symm)
    have hLo : (a.comap bank).regs (recursiveSelectorRootBank 7 57) = entryMask mask % 2 ^ W :=
      (haRegs 0).trans hLow
    have hHi : (a.comap bank).regs (recursiveSelectorRootBank 7 53) = entryMask mask / 2 ^ W :=
      (haRegs 1).trans hHigh
    have hRecordLo : (a.comap bank).regs (recursiveSelectorRootBank 7 56) =
        x.regs (directSelectorParentFixed rootProvider 6) := haRegs 2
    have hRecordHi : (a.comap bank).regs (recursiveSelectorRootBank 7 52) =
        x.regs (directSelectorParentFixed rootProvider 7) := haRegs 3
    refine ⟨a, ha, hx.header.of_frame hGlobal (fun addr _ => congrFun haMemory addr), ?_,
      haMemory, fun k hk => haKeep k (fun i => hk _)⟩
    change DirectParentRecordAt W L u.letterCoord z (.root (recursiveSelectorRootBank 7)) (a.comap bank) ∧
      twoWordValue W ((a.comap bank).regs (recursiveSelectorRootBank 7 57))
        ((a.comap bank).regs (recursiveSelectorRootBank 7 53)) = recordPositionMask mask ∧
      Fits W ((a.comap bank).regs (recursiveSelectorRootBank 7 57)) ∧
      Fits W ((a.comap bank).regs (recursiveSelectorRootBank 7 53))
    refine ⟨?_, ?_, hLo.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos W), ?_⟩
    · have hRecord := hx.record
      change twoWordValue W (x.regs (directSelectorParentFixed rootProvider 6))
        (x.regs (directSelectorParentFixed rootProvider 7)) = (recordCode u.letterCoord z).val ∧
        Fits W (x.regs (directSelectorParentFixed rootProvider 6)) ∧
        Fits W (x.regs (directSelectorParentFixed rootProvider 7)) at hRecord
      exact ⟨(congrArg₂ (twoWordValue W) hRecordLo hRecordHi).trans hRecord.1,
        hRecordLo.symm ▸ hRecord.2.1, hRecordHi.symm ▸ hRecord.2.2⟩
    · rw [hLo, hHi, twoWordValue_split, hMaskEq]
    · rw [hHi]
      change entryMask mask / 2 ^ W < 2 ^ W
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).2
      rw [← pow_add, ← two_mul]
      exact TwoServers.entry_mask_fits hWide mask
  | succ d =>
    let bank := directSelectorParentBank (recursiveSelectorRegisters 7 (d + 1))
    let slots := recursiveSelectorProviderSlots 7 (d + 1)
    have hDest : (directSelectorChildInputDest d).Injective := by
      intro i k h
      fin_cases i <;> fin_cases k
      · rfl
      · exact (slots.record_ne_mask h.symm).elim
      · exact (slots.record_ne_mask h).elim
      · rfl
    obtain ⟨a, ha, haMemory, haRegs, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
      (directSelectorChildInputSources d) (bank ∘ directSelectorChildInputDest d) (directSelectorParentFixed _ 0)
      ((direct_selector_parent_bank_injective _).comp hDest)
      (fun i k => (direct_selector_parent_bank_ne _ (by
        fin_cases i
        · exact (by decide : (0 : ℕ) < 31)
        · exact (by decide : (6 : ℕ) < 31))).symm) W L x
    have hGlobal (i : Fin 7) : (a.comap bank).regs (slots.global i) = (x.comap bank).regs (slots.global i) := by
      apply haKeep
      intro k
      apply (direct_selector_parent_bank_injective _).ne
      fin_cases k
      · exact (slots.global_ne_mask i).symm
      · exact (slots.global_ne_record i).symm
    have hMaskFit : Fits W (entryMask mask) := TwoServers.entry_mask_fits (hNarrow (Nat.succ_pos d)) mask
    have hMaskLow : (a.comap bank).regs slots.mask = entryMask mask % 2 ^ W :=
      (haRegs 0).trans hLow
    have hMaskReg : (a.comap bank).regs slots.mask = recordPositionMask mask := by
      rw [hMaskLow, Nat.mod_eq_of_lt hMaskFit, hMaskEq]
    have hRecord := hx.record
    change x.regs (directSelectorParentFixed (recursiveSelectorRegisters 7 (d + 1)) 6) = arrayBase ∧
      Fits W (arrayBase + lagrangeWidth j) ∧ arrayBase + lagrangeWidth j ≤ L ∧
      (∀ i, x.mem (arrayBase + i.val) = (u.letterCoord (z i)).val) at hRecord
    have hBase : (a.comap bank).regs slots.record = arrayBase := (haRegs 1).trans hRecord.1
    have hSeparate : DisjointWords (canonicalSelectorProviderBase H stride)
        (canonicalSelectorProviderSpan stride (d + 1)) arrayBase (lagrangeWidth j) := by
      by_cases hStride : stride = 0
      · subst stride
        have hPair := hPairSep (Nat.succ_pos d)
        simp only [canonicalNonrootRegions, nonrootSliceBase, canonicalSelectorProviderBase,
          canonicalSelectorProviderSpan, Nat.mul_zero, Nat.add_zero, DisjointWords] at hPair ⊢
        omega
      · have hSpan : 0 < canonicalSelectorProviderSpan stride (d + 1) :=
          Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hStride)
        have hWidth : 0 < lagrangeWidth j := by
          unfold lagrangeWidth
          exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero j))
        by_cases hAfter : canonicalSelectorProviderBase H stride ≤ arrayBase
        · have hOutside := hRecordSep arrayBase ⟨le_rfl, Nat.lt_add_of_pos_right hWidth⟩
          exact Or.inl (hOutside.resolve_left (Nat.not_lt_of_ge hAfter))
        · apply Or.inr
          by_contra! hEnd
          have hOutside := hRecordSep (canonicalSelectorProviderBase H stride)
            ⟨Nat.le_of_lt (Nat.lt_of_not_ge hAfter), hEnd⟩
          unfold OutsideWords at hOutside
          omega
    refine ⟨a, ha, hx.header.of_frame hGlobal (fun addr _ => congrFun haMemory addr), ?_,
      haMemory, fun k hk => haKeep k (fun i => hk _)⟩
    change DirectParentRecordAt W L u.letterCoord z
      (.array slots.record ((a.comap bank).regs slots.record)) (a.comap bank) ∧
      (a.comap bank).regs slots.mask = recordPositionMask mask ∧ Fits W (recordPositionMask mask) ∧
      DisjointWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride (d + 1))
        ((a.comap bank).regs slots.record) (lagrangeWidth j)
    rw [hBase]
    exact ⟨⟨hBase, hRecord.2.1, hRecord.2.2.1,
      fun i => (congrFun haMemory _).trans (hRecord.2.2.2 i)⟩,
      hMaskReg, hMaskEq ▸ hMaskFit, hSeparate⟩

private theorem direct_selector_parent_record_register {d arrayBase : ℕ}
    {k : Fin (recursiveSelectorRegisters 7 d + 31)}
    (hk : (directSelectorParentRecordLayout d arrayBase).UsesRegister k) :
    6 ≤ k.val ∧ k.val < 8 := by
  cases d with
  | zero =>
    change k = directSelectorParentFixed _ 6 ∨ k = directSelectorParentFixed _ 7 at hk
    rcases hk with rfl | rfl <;> decide
  | succ d =>
    change k = directSelectorParentFixed _ 6 at hk
    subst k
    exact (by decide : 6 ≤ (6 : ℕ) ∧ (6 : ℕ) < 8)

/-- The mounted stage computes the exact coefficient row and preserves the lifted
record, the selector header, and all words outside the preceding stage's work region. -/
theorem direct_selector_parent_call_provider
    {n J jStar d j W L H stride arrayBase : ℕ} {memory : ℕ → ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (u : TaskAt n J jStar d j) [DecidableEq u.Alphabet] (κ : u.I)
    (z : Fin (lagrangeWidth j) → u.Alphabet)
    (hWide : lagrangeWidth j ≤ 2 * W) (hNarrow : 0 < d → lagrangeWidth j ≤ W)
    (hPairSep : 0 < d → DisjointWords (canonicalNonrootRegions H stride d).factors.source
      (2 * lagrangeWidth j) arrayBase (lagrangeWidth j))
    (hRecordSep : ∀ addr, (directSelectorParentRecordLayout d arrayBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) addr)
    (hPrepare : ∀ k, d = k + 1 → ∀ i,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global i))
    (hProvider : DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H stride memory) :
    DirectParentUnitProvider (W := W) (L := L)
      (providerCost := directSelectorParentCallTime d (directSelectorStageTime n J jStar prepTime rowTime d))
      (oracleBase := canonicalSelectorProviderBase H stride) (oracleWords := canonicalSelectorProviderSpan stride d)
      u.task u.arity_le u.diamond κ u.queryCoord z (directSelectorParentRegs (decodingWeightProviderRegs d).row)
      (directSelectorParentCallCode d (stages.code d)) (DirectSelectorParentReady W L H stride u z arrayBase memory) := by
  intro x mask hMask hx hLow hHigh
  let bank := directSelectorParentBank (recursiveSelectorRegisters 7 d)
  obtain ⟨a, ha, haReady, haInput, haMem, haKeep⟩ :=
    direct_selector_parent_args_execBounded u z mask hx hLow hHigh hWide hNarrow hPairSep hRecordSep
  obtain ⟨b, hb, hbFrame, hbFit, hbBound, hbBits, _⟩ :=
    hProvider (a.comap bank) mask hMask z haReady haInput
  have hbReady := haReady.of_execution hb hbFrame hPrepare
  let P (b : Data (recursiveSelectorRegisters 7 d)) :=
    DirectSelectorReady d J jStar H stride memory b ∧
      FrameWords (a.comap bank) b (canonicalSelectorProviderBase H stride)
        (canonicalSelectorProviderSpan stride d) ∧
      Fits W (b.regs (decodingWeightProviderRegs d).row + targetLength J jStar (d + 1)) ∧
      b.regs (decodingWeightProviderRegs d).row + targetLength J jStar (d + 1) ≤ L ∧
      BitsAt (b.regs (decodingWeightProviderRegs d).row) b.mem
        (maskedTableCoefficientRow u.task u.arity_le u.diamond κ u.queryCoord ⟨⟨mask, hMask⟩, fun p => z p⟩)
  have hNative : ∃ b, ExecBounded W L (stages.code d) (a.comap bank) b
      (directSelectorStageTime n J jStar prepTime rowTime d) ∧ P b :=
    ⟨b, hb, hbReady, hbFrame, hbFit, hbBound, hbBits⟩
  obtain ⟨y, hy, ⟨hyReady, hyFrame, hyFit, hyBound, hyBits⟩, hyKeep⟩ :=
    execBounded_rename_post (direct_selector_parent_bank_injective _) hNative
  have hFrame : FrameWords x y (canonicalSelectorProviderBase H stride)
      (canonicalSelectorProviderSpan stride d) := fun addr hp => (hyFrame addr hp).trans (congrFun haMem addr)
  have hKeep (k : Fin (recursiveSelectorRegisters 7 d + 31)) (hk : k.val < 31) :
      y.regs k = x.regs k :=
    (hyKeep k (fun i => direct_selector_parent_bank_ne i hk)).trans
      (haKeep k (fun i => direct_selector_parent_bank_ne i hk))
  refine ⟨y, ha.seq hy, ⟨hyReady, hx.record.frameWords ?_ hFrame hRecordSep,
    (hKeep _ (by decide : (4 : ℕ) < 31)).trans hx.width, (hKeep _ (by decide : (5 : ℕ) < 31)).trans hx.cap⟩,
    hKeep _ (by decide : (3 : ℕ) < 31), hFrame, hyFit, hyBound, hyBits⟩
  intro k hk
  exact hKeep k ((direct_selector_parent_record_register hk).2.trans (by decide))

private theorem direct_selector_parent_fixed {parent : ℕ} (row : Fin parent)
    {k : Fin (parent + 31)} (hk : 3 ≤ k.val) (hRange : k.val < 8 ∨ 31 ≤ k.val) :
    (directSelectorParentRegs row).Fixed k := by
  constructor
  · intro h
    have hv : k.val = 0 := congrArg Fin.val h
    omega
  · intro h
    have hv : k.val = 1 := congrArg Fin.val h
    omega
  · intro h
    have hv : k.val = 2 := congrArg Fin.val h
    omega
  · intro i h
    have hv : 8 + i.val = k.val := congrArg Fin.val h
    have := i.isLt
    omega
  · intro i h
    have hv : 19 + i.val = k.val := congrArg Fin.val h
    have := i.isLt
    omega

/-- The two-word interpreter can call the preceding provider at the completed
record. Its own stack stores preserve the provider header and the record array. -/
theorem direct_selector_parent_oracle_specBounded
    {n J jStar d j W L H stride arrayBase cap stack stackWords : ℕ} {memory : ℕ → ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (u : TaskAt n J jStar d j) [DecidableEq u.Alphabet] (κ : u.I)
    (i : Fin (targetLength J jStar (d + 1))) (z : Fin (lagrangeWidth j) → u.Alphabet)
    (hWide : lagrangeWidth j ≤ 2 * W) (hNarrow : 0 < d → lagrangeWidth j ≤ W)
    (hPairSep : 0 < d → DisjointWords (canonicalNonrootRegions H stride d).factors.source
      (2 * lagrangeWidth j) arrayBase (lagrangeWidth j))
    (hRecordSep : ∀ addr, (directSelectorParentRecordLayout d arrayBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) addr)
    (hStack : canonicalSelectorProviderBase H stride ≤ stack)
    (hStackSep : ∀ addr, (directSelectorParentRecordLayout d arrayBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords stack stackWords addr)
    (hPrepare : ∀ k, d = k + 1 → ∀ l,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global l))
    (hProvider : DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H stride memory) :
    let parent := recursiveSelectorRegisters 7 d
    let regs := directSelectorParentRegs (decodingWeightProviderRegs d).row
    let provider := directSelectorParentCallCode d (stages.code d)
    let providerCost := directSelectorParentCallTime d (directSelectorStageTime n J jStar prepTime rowTime d)
    let Y := u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
      (Pi.single (u.queryCoord.symm i) 1)
    DirectEntryOracleSpecBounded W L cap (directParentUnitOracleTime j providerCost)
      (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) stack stackWords
      (directParentUnitOracleRuntimeCode regs (directSelectorParentWidth parent) (directSelectorParentCap parent) provider)
      regs.slots (EntryVector.ofBinary (tableRead Y z))
      (fun x => x.regs regs.ordinal = i.val ∧ DirectSelectorParentReady W L H stride u z arrayBase memory x) := by
  intro parent regs provider providerCost Y
  have hFixed {k : Fin (parent + 31)} (hk : 3 ≤ k.val) (hRange : k.val < 8 ∨ 31 ≤ k.val) :
      regs.Fixed k := direct_selector_parent_fixed _ hk hRange
  have hOrdinal : regs.Fixed regs.ordinal :=
    hFixed (by decide : (3 : ℕ) ≤ 3) (.inl (by decide : (3 : ℕ) < 8))
  have hWidth : regs.Fixed (directSelectorParentWidth parent) :=
    hFixed (by decide : (3 : ℕ) ≤ 4) (.inl (by decide : (4 : ℕ) < 8))
  have hCap : regs.Fixed (directSelectorParentCap parent) :=
    hFixed (by decide : (3 : ℕ) ≤ 5) (.inl (by decide : (5 : ℕ) < 8))
  apply direct_parent_unit_oracle_runtime_specBounded _ _ hWidth hCap
    (fun _ hx => ⟨hx.2.width, hx.2.cap⟩)
  refine direct_parent_unit_oracle_specBounded u.task u.arity_le u.diamond κ u.queryCoord i z regs provider _
    ?_ ?_ ?_ ?_ ?_ hOrdinal hWide ?_ ?_
    (direct_selector_parent_call_provider stages prepTime rowTime u κ z hWide hNarrow hPairSep hRecordSep hPrepare hProvider)
  · intro i k h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : 8 + i.val = 8 + k.val))
  · intro i k h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : 19 + i.val = 19 + k.val))
  · intro h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  · intro i h
    have hv : 8 + i.val = 0 := congrArg Fin.val h
    omega
  · intro i h
    have hv : 8 + i.val = 1 := congrArg Fin.val h
    omega
  · intro x y hx hm hr
    refine ⟨hx.header.of_frame (fun k => hr _ (hFixed (by
      change 3 ≤ 31 + _
      omega) (.inr (Nat.le_add_right ..)))) (fun addr _ => congrFun hm addr),
      hx.record.scratch (fun k hk => ?_) hm hr, (hr _ hWidth).trans hx.width, (hr _ hCap).trans hx.cap⟩
    obtain ⟨hlo, hhi⟩ := direct_selector_parent_record_register hk
    exact hFixed (by omega) (.inl hhi)
  · intro x p v hx hp hEnd _
    refine ⟨hx.header.of_frame (fun _ => rfl) (fun addr ha => ?_),
      hx.record.store hStackSep hp hEnd, hx.width, hx.cap⟩
    exact Data.write_mem_of_ne ((ha.trans_le (hStack.trans hp)).ne) v

end DesignPIR.Lib.RTreeTime
