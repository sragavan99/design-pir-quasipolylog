import DesignPIR.Lib.RTreeTime.DirectSelectorAncestry
import DesignPIR.Lib.RTreeTime.DirectFinalEntryOracle

/-! Place the recursive coefficient provider in the final packed-query oracle. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr RTwoTime SummariesAlt Tables TreeBuild TreeMain TreeServers

abbrev directFinalProviderBank (p : ℕ) : Fin p → Fin (p + 29) := Fin.castAdd 29
private abbrev directFinalProviderExtra (p : ℕ) : Fin 29 → Fin (p + 29) := Fin.natAdd p

/-- The root consumes both native mask words. A descendant consumes the low
word as its native mask, while the high mask remains in the query guard. -/
def directFinalProviderMaskLow : (d : ℕ) → Fin (recursiveSelectorRegisters 7 d)
  | 0 => recursiveSelectorRootBank 7 57
  | d + 1 => (decodingWeightProviderRegs (d + 1)).mask

def directFinalProviderMaskHigh : (d : ℕ) → Fin (recursiveSelectorRegisters 7 d + 29)
  | 0 => directFinalProviderBank _ (recursiveSelectorRootBank 7 53)
  | d + 1 => directFinalProviderExtra (recursiveSelectorRegisters 7 (d + 1)) 0

/-- Native provider slots occupy the first bank and immutable query metadata and
lookup scratch occupy the appended bank. -/
def directFinalProviderRegs (d : ℕ) : DirectFinalEntryOracleRegs (recursiveSelectorRegisters 7 d + 29) :=
  let p := recursiveSelectorRegisters 7 d
  let native := directFinalProviderBank p
  let extra := directFinalProviderExtra p
  { slots := ⟨native (directFinalProviderMaskLow d), directFinalProviderMaskHigh d, extra 1⟩
    width := extra 2
    cap := extra 3
    row := native (decodingWeightProviderRegs d).row
    query := extra 4
    length := extra 5
    guardBank := fun i => extra ⟨6 + i.val, by have := i.isLt; omega⟩
    lookupBank := fun i => extra ⟨17 + i.val, by have := i.isLt; omega⟩ }

def directFinalProviderRootRecordLow : Fin (recursiveSelectorRegisters 7 0 + 29) :=
  directFinalProviderBank _ (recursiveSelectorRootBank 7 56)

def directFinalProviderRootRecordHigh : Fin (recursiveSelectorRegisters 7 0 + 29) :=
  directFinalProviderBank _ (recursiveSelectorRootBank 7 52)

def directFinalProviderNonrootRecord (d : ℕ) : Fin (recursiveSelectorRegisters 7 (d + 1) + 29) :=
  directFinalProviderBank _ (decodingWeightProviderRegs (d + 1)).record

/-- Guard and lookup scratch cannot collide with the packed query or the native
mask registers. Width and cap survive both operations. -/
theorem direct_final_provider_registers_separate (d : ℕ) :
    let regs := directFinalProviderRegs d
    regs.guardBank.Injective ∧ regs.lookupBank.Injective ∧
      regs.slots.maskLow ≠ regs.slots.maskHigh ∧
      (∀ i, regs.guardBank i ≠ regs.slots.maskLow) ∧ (∀ i, regs.guardBank i ≠ regs.slots.maskHigh) ∧
      regs.Fixed regs.width ∧ regs.Fixed regs.cap ∧
      (∀ i, regs.lookupBank i ≠ regs.query) ∧ (∀ i, regs.lookupBank i ≠ regs.length) := by
  dsimp only
  let p := recursiveSelectorRegisters 7 d
  let regs := directFinalProviderRegs d
  have hLo : (regs.slots.maskLow).val < p := (directFinalProviderMaskLow d).isLt
  have hHi : (regs.slots.maskHigh).val ≤ p := by
    cases d with
    | zero => decide
    | succ d => exact le_rfl
  have hMask : regs.slots.maskLow ≠ regs.slots.maskHigh := by
    cases d with
    | zero => decide
    | succ d =>
      intro h
      have he : (regs.slots.maskLow).val = p := congrArg Fin.val h
      omega
  have hGuard (i : Fin 11) : (regs.guardBank i).val = p + (6 + i.val) := rfl
  have hLookup (i : Fin 12) : (regs.lookupBank i).val = p + (17 + i.val) := rfl
  have hResult : regs.slots.result.val = p + 1 := rfl
  have hWidth : regs.width.val = p + 2 := rfl
  have hCap : regs.cap.val = p + 3 := rfl
  have hQuery : regs.query.val = p + 4 := rfl
  have hLen : regs.length.val = p + 5 := rfl
  have hFixed (i : Fin (p + 29)) (hi : i.val = p + 2 ∨ i.val = p + 3) : regs.Fixed i := by
    constructor
    · intro he
      have hv := congrArg Fin.val he
      omega
    · intro he
      have hv := congrArg Fin.val he
      omega
    · intro he
      have hv := congrArg Fin.val he
      omega
    · intro k he
      have hv := congrArg Fin.val he
      rw [hGuard] at hv
      omega
    · intro k he
      have hv := congrArg Fin.val he
      rw [hLookup] at hv
      omega
  refine ⟨?_, ?_, hMask, ?_, ?_, hFixed _ (Or.inl hWidth), hFixed _ (Or.inr hCap), ?_, ?_⟩
  · intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    rw [hGuard, hGuard] at hv
    omega
  · intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    rw [hLookup, hLookup] at hv
    omega
  · intro i h
    have hv := congrArg Fin.val h
    change (regs.guardBank i).val = (regs.slots.maskLow).val at hv
    rw [hGuard] at hv
    omega
  · intro i h
    have hv := congrArg Fin.val h
    change (regs.guardBank i).val = (regs.slots.maskHigh).val at hv
    rw [hGuard] at hv
    omega
  · intro i h
    have hv := congrArg Fin.val h
    rw [hLookup, hQuery] at hv
    omega
  · intro i h
    have hv := congrArg Fin.val h
    rw [hLookup, hLen] at hv
    omega

/-- The split root mask supplied by the interpreter has exactly the selector's
native bit order. -/
theorem direct_final_root_selector_arguments {n J jStar j W L H stride : ℕ}
    (u : TaskAt n J jStar 0 j) (a : Finset (Fin (lagrangeWidth j)))
    (z : Fin (lagrangeWidth j) → u.Alphabet)
    {x : Data (recursiveSelectorRegisters 7 0 + 29)}
    (hRecord : DirectParentRecordAt W L u.letterCoord z (.root (recursiveSelectorRootBank 7))
      (x.comap (directFinalProviderBank _))) (hWidth : lagrangeWidth j ≤ 2 * W)
    (hLo : x.regs (directFinalProviderRegs 0).slots.maskLow = entryMask a % 2 ^ W)
    (hHi : x.regs (directFinalProviderRegs 0).slots.maskHigh = entryMask a / 2 ^ W) :
    DirectSelectorArguments u W L H stride a z (x.comap (directFinalProviderBank _)) := by
  refine ⟨hRecord, ?_, ?_, ?_⟩
  · change twoWordValue W (x.regs (directFinalProviderRegs 0).slots.maskLow)
        (x.regs (directFinalProviderRegs 0).slots.maskHigh) = _
    rw [hLo, hHi, twoWordValue_split, entry_mask_eq_finset_position_mask,
      finset_position_mask_eq_record_position_mask]
  · exact hLo.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos W)
  · rw [show (x.comap (directFinalProviderBank _)).regs (recursiveSelectorRootBank 7 53) =
      _ from hHi]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).mpr
    rw [← pow_add, ← two_mul]
    exact TwoServers.entry_mask_fits hWidth a

/-- The descendant mask fits the low word and the provider reads the prepared
field-letter array in place. -/
theorem direct_final_nonroot_selector_arguments {n J jStar d j W L H stride base : ℕ}
    (u : TaskAt n J jStar (d + 1) j) (a : Finset (Fin (lagrangeWidth j)))
    (z : Fin (lagrangeWidth j) → u.Alphabet)
    {x : Data (recursiveSelectorRegisters 7 (d + 1) + 29)}
    (hRecord : DirectParentRecordAt W L u.letterCoord z
      (.array (decodingWeightProviderRegs (d + 1)).record base) (x.comap (directFinalProviderBank _)))
    (hWidth : lagrangeWidth j ≤ W)
    (hSep : DisjointWords (canonicalSelectorProviderBase H stride)
      (canonicalSelectorProviderSpan stride (d + 1)) base (lagrangeWidth j))
    (hLo : x.regs (directFinalProviderRegs (d + 1)).slots.maskLow = entryMask a % 2 ^ W) :
    DirectSelectorArguments u W L H stride a z (x.comap (directFinalProviderBank _)) := by
  have hMask : Fits W (entryMask a) := TwoServers.entry_mask_fits hWidth a
  have hOrder := (entry_mask_eq_finset_position_mask a).trans (finset_position_mask_eq_record_position_mask a)
  have hBase : (x.comap (directFinalProviderBank _)).regs (decodingWeightProviderRegs (d + 1)).record = base :=
    hRecord.1
  refine ⟨hBase.symm ▸ hRecord, ?_, hOrder ▸ hMask, hBase.symm ▸ hSep⟩
  change x.regs (directFinalProviderRegs (d + 1)).slots.maskLow = _
  exact hLo.trans ((Nat.mod_eq_of_lt hMask).trans hOrder)

open Classical in
/-- Executing the recursive coefficient provider in its sub-bank leaves the
coefficient row and its address frame unchanged. -/
theorem direct_final_weight_provider_rename
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {W L cost base span D e k j N p : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : MaskCoordinate X e k ≃ Fin N)
    {row : Fin p} {code : Code Basis.standard p} {localReady : Data p → Prop}
    {ready : Data (p + 29) → Prop}
    {input : Finset (Fin (lagrangeWidth j)) → (Fin (lagrangeWidth j) → Alphabet) → Data p → Prop}
    (hReady : ∀ x, ready x → localReady (x.comap (directFinalProviderBank p)))
    (hCode : DirectWeightStageProvider (W := W) (L := L) (cost := cost) (base := base)
      (span := span) task hD diamond κ coord row code localReady input) :
    DirectWeightStageProvider (W := W) (L := L) (cost := cost) (base := base) (span := span)
      task hD diamond κ coord (directFinalProviderBank p row) (code.rename (directFinalProviderBank p)) ready
      (fun a z x => input a z (x.comap (directFinalProviderBank p))) := by
  intro x a ha z hx hArg
  obtain ⟨y, hy, ⟨hFrame, hFit, hBelow, hRow, hBase⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) (Fin.castAdd_injective p 29)
      (hCode (x.comap (directFinalProviderBank p)) a ha z (hReady x hx) hArg)
  exact ⟨y, hy, hFrame, hFit, hBelow, hRow, hBase⟩

/-- The final oracle uses the fixed recursive provider and this leaf's packed query. -/
def directCanonicalFinalOracleCode (stages : DirectSelectorStages) (d : ℕ) :
    Code Basis.standard (recursiveSelectorRegisters 7 d + 29) :=
  directFinalEntryOracleCode (directFinalProviderRegs d)
    ((stages.code d).rename (directFinalProviderBank _))

open Classical in
/-- Instantiate the final packed-query oracle on an exact recursive selector provider. -/
theorem direct_canonical_final_oracle_specBounded
    {n J jStar d j W L cap H stride stack stackWords queryBase : ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (u : TaskAt n J jStar d j) (κ : u.I) (query : Bits (targetLength J jStar (d + 1)))
    (z : Fin (lagrangeWidth j) → u.Alphabet)
    (ready : Data (recursiveSelectorRegisters 7 d + 29) → Prop)
    (memory : ℕ → ℕ)
    (hProvider : DirectCanonicalSelectorProvider stages prepTime rowTime u κ W L H stride memory)
    (hLocalReady : ∀ x, ready x → DirectSelectorReady d J jStar H stride memory
      (x.comap (directFinalProviderBank _)))
    (hWidth : lagrangeWidth j ≤ 2 * W)
    (hQueryFit : Fits W (queryBase + (pack W query).length))
    (hQueryBound : queryBase + (pack W query).length ≤ L) :
    let p := recursiveSelectorRegisters 7 d
    let regs := directFinalProviderRegs d
    let code := (stages.code d).rename (directFinalProviderBank p)
    let base := canonicalSelectorProviderBase H stride
    let span := canonicalSelectorProviderSpan stride d
    let cost := directSelectorStageTime n J jStar prepTime rowTime d
    (∀ x, ready x → x.regs regs.width = lagrangeWidth j ∧ x.regs regs.cap = lagrangeQueryCap j) →
    (∀ x, ready x → x.regs regs.query = queryBase ∧ x.regs regs.length = targetLength J jStar (d + 1) ∧
      Block.HoldsList queryBase (pack W query) x.mem) →
    (∀ x y, ready x → y.mem = x.mem → (∀ i, regs.Fixed i → y.regs i = x.regs i) → ready y) →
    (∀ (x : Data (p + 29)) {a v : ℕ}, ready x → stack ≤ a → a < stack + stackWords →
      Fits W v → ready (x.write a v)) →
    (∀ x a, a ∈ lagrangeQueryDictionary j → ready x →
      x.regs regs.slots.maskLow = entryMask a % 2 ^ W →
      x.regs regs.slots.maskHigh = entryMask a / 2 ^ W →
      DirectSelectorArguments u W L H stride a z (x.comap (directFinalProviderBank p))) →
    (∀ a x y, a ∈ lagrangeQueryDictionary j → ready x →
      DirectSelectorArguments u W L H stride a z (x.comap (directFinalProviderBank p)) →
      ExecBounded W L code x y cost → FrameWords x y base span → ready y) →
    let Y := u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ (fun s => query (u.queryCoord s))
    DirectEntryOracleSpecBounded W L cap
      (directFinalEntryOracleTime j (targetLength J jStar (d + 1)) cost) base span stack stackWords
      (directCanonicalFinalOracleCode stages d) regs.slots (EntryVector.ofBinary (tableRead Y z)) ready := by
  dsimp only
  intro hStageRegs hQuery hReadyScratch hReadyStore hInput hProviderReady
  obtain ⟨hGuard, hLookup, hMask, hLo, hHi, hWidthReg, hCapReg, hQueryReg, hLengthReg⟩ :=
    direct_final_provider_registers_separate d
  have hAlg := direct_final_weight_provider_rename u.task u.arity_le u.diamond κ u.queryCoord
    hLocalReady hProvider
  exact direct_final_entry_oracle_specBounded u.task u.arity_le u.diamond κ u.queryCoord query z
    (directFinalProviderRegs d) _ ready _ hGuard hLookup hMask hLo hHi hWidthReg hCapReg hQueryReg
    hLengthReg hWidth hQueryFit hQueryBound hStageRegs hQuery hReadyScratch hReadyStore hInput
    hProviderReady hAlg

end DesignPIR.Lib.RTreeTime

