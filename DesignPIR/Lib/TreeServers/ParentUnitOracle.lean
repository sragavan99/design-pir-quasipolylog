import DesignPIR.Lib.SummariesAlt.SummaryLinearRows
import DesignPIR.Lib.TreeServers.RecordEncoding
import DesignPIR.Lib.TreeServers.RecordShared
import DesignPIR.Lib.TreeServers.SelectorRowLookups

/-! Read a parent-table coefficient on an explicit unit target during entry interpretation. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient

set_option autoImplicit false

private def parentMaskCountStep : Code Basis.standard 7 :=
  .seq (.op (.bin .shiftRight 5 0 3)) <|
  .seq (.op (.bin .and 5 5 4)) <|
  .seq (.op (.bin .add 2 2 5)) (.op (.bin .add 3 3 4))

private def parentMaskCountInit (width cap : ℕ) : Code Basis.standard 7 :=
  .seq (.op (.const 1 width)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 1)) (.op (.const 6 cap))

private def parentMaskCountCode (width cap : ℕ) : Code Basis.standard 7 :=
  .seq (parentMaskCountInit width cap) (.loop (.lt 3 1) parentMaskCountStep)

private theorem parent_mask_count_step {W mask width cap i : ℕ} {x : Data 7}
    (hMask : x.regs 0 = mask) (hWidth : x.regs 1 = width)
    (hCount : x.regs 2 = sharedRank mask i) (hIndex : x.regs 3 = i)
    (hOne : x.regs 4 = 1) (hCap : x.regs 6 = cap)
    (hMaskFit : Fits W mask) (hWidthFit : Fits W width) (hi : i < width) :
    ∃ y, ExecWithin W parentMaskCountStep x y 4 ∧
      y.regs 0 = mask ∧ y.regs 1 = width ∧ y.regs 2 = sharedRank mask (i + 1) ∧
      y.regs 3 = i + 1 ∧ y.regs 4 = 1 ∧ y.regs 6 = cap ∧ y.mem = x.mem := by
  have hshift := hMaskFit.of_le (Nat.shiftRight_le mask i)
  have hindex := hWidthFit.of_le (Nat.succ_le_of_lt hi)
  have hbit : wordBit mask i = (mask.testBit i).toNat := by
    rw [test_bit_eq_decide_word_bit]
    by_cases h : wordBit mask i = 1
    · simp [h]
    · have hz : wordBit mask i = 0 := by have := word_bit_lt mask i; omega
      simp [hz]
  have hbitFit : Fits W ((mask >>> i) &&& 1) :=
    hWidthFit.of_le (show wordBit mask i ≤ width by have := word_bit_lt mask i; omega)
  have hnext : Fits W (sharedRank mask i + ((mask >>> i) &&& 1)) := by
    change Fits W (sharedRank mask i + wordBit mask i)
    rw [hbit, ← shared_rank_succ]
    exact hWidthFit.of_le ((shared_rank_le mask (i + 1)).trans (Nat.succ_le_of_lt hi))
  unfold parentMaskCountStep
  wram_exec (disch := assumption) [hMask, hWidth, hCount, hIndex, hOne, hCap]
  refine ⟨by wram_simp [hMask], by wram_simp [hWidth], ?_, rfl,
    by wram_simp [hOne], by wram_simp [hCap], rfl⟩
  change sharedRank mask i + wordBit mask i = sharedRank mask (i + 1)
  rw [hbit, shared_rank_succ]

private theorem parent_mask_count_execBounded {W L mask width cap : ℕ} {x : Data 7}
    (hMask : x.regs 0 = mask) (hMaskFit : Fits W mask) (hWidth : Fits W width)
    (hCap : Fits W cap) (hOne : Fits W 1) :
    ∃ y, ExecBounded W L (parentMaskCountCode width cap) x y (6 * width + 7) ∧
      y.regs 2 = sharedRank mask width ∧ y.regs 6 = cap ∧ y.mem = x.mem := by
  let P (i : ℕ) (y : Data 7) :=
    y.regs 0 = mask ∧ y.regs 1 = width ∧ y.regs 2 = sharedRank mask i ∧
    y.regs 3 = i ∧ y.regs 4 = 1 ∧ y.regs 6 = cap ∧ y.mem = x.mem
  obtain ⟨a, ha, haP⟩ : ∃ a, ExecWithin W (parentMaskCountInit width cap) x a 5 ∧ P 0 a := by
    have hZero := fits_zero W
    unfold parentMaskCountInit
    wram_exec (disch := assumption) [hMask]
    exact ⟨hMask, rfl, by simp [sharedRank], rfl, rfl, rfl, rfl⟩
  have haIndex := haP.2.2.2.1
  obtain ⟨y, hy, hyP, _⟩ := ExecWithin.loop_count (body := parentMaskCountStep)
    (index := 3) (limit := 1) (T := 4) P (fun _ h => h.2.1)
    (fun z hz hi => by
      obtain ⟨h0, h1, h2, h3, h4, h6, hm⟩ := hz
      obtain ⟨u, hu, hu0, hu1, hu2, hu3, hu4, hu6, huM⟩ :=
        parent_mask_count_step h0 h1 h2 h3 h4 h6 hMaskFit hWidth hi
      exact ⟨u, hu, ⟨hu0, hu1, hu2, hu3, hu4, hu6, huM.trans hm⟩, hu3⟩)
    (x := a) (by rw [haIndex]; exact Nat.zero_le _) (haIndex.symm ▸ haP)
  have he : ExecWithin W (parentMaskCountCode width cap) x y (6 * width + 7) := by
    apply (ha.seq hy).mono
    rw [haIndex, Nat.sub_zero]
    omega
  have hRegisters : IsRegOnlyCode (parentMaskCountCode width cap) := by
    simp [parentMaskCountCode, parentMaskCountInit, parentMaskCountStep, IsRegOnlyCode, IsRegOnlyOp,
      Op.bin]
  exact ⟨y, ExecBounded.of_execWithin_regOnly hRegisters he,
    hyP.2.2.1, hyP.2.2.2.2.2.1, hyP.2.2.2.2.2.2⟩

private theorem parent_entry_mask_count {j : ℕ} (u : Finset (Fin (lagrangeWidth j))) :
    sharedRank (entryMask u) (lagrangeWidth j) = u.card := by
  let emb : Fin (lagrangeWidth j) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hSet : (range (lagrangeWidth j)).filter (fun k => (entryMask u).testBit k) = u.map emb := by
    ext k
    rw [entry_mask_eq_finset_position_mask, finsetPositionMask]
    simp only [mem_filter, mem_range, positionMask_testBit, decide_eq_true_eq, List.mem_map,
      mem_sort, mem_map, emb, Function.Embedding.coeFn_mk]
    exact ⟨And.right, fun ⟨a, ha, he⟩ => ⟨he ▸ a.isLt, a, ha, he⟩⟩
  rw [sharedRank, hSet, card_map]

/-- The oracle reads the interpreter's mask, a completed parent record, and a unit ordinal.
The row provider returns its coefficient base in `row`. -/
structure ParentUnitOracleRegs (r : ℕ) where
  slots : EntryOracleRegs r
  record : Fin r
  ordinal : Fin r
  row : Fin r
  guardBank : Fin 7 → Fin r
  lookupBank : Fin 12 → Fin r

/-- Registers outside the interpreter input, result, and both adapter banks. -/
structure ParentUnitOracleRegs.Fixed {r : ℕ} (regs : ParentUnitOracleRegs r) (k : Fin r) : Prop where
  mask : k ≠ regs.slots.mask
  result : k ≠ regs.slots.result
  guard : ∀ i, regs.guardBank i ≠ k
  lookup : ∀ i, regs.lookupBank i ≠ k

private def parentUnitOracleAfterGuard {r : ℕ} (regs : ParentUnitOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard r :=
  .branch (.lt (regs.guardBank 6) (regs.guardBank 2)) (.op (.const regs.slots.result 0))
    (.seq provider (selectorUnitRowLookupCode regs.lookupBank regs.row regs.ordinal regs.slots.result))

/-- Count the interpreter mask before selecting the row. The provider runs only on dictionary
members and receives the original mask and completed record. -/
def parentUnitOracleCode {r : ℕ} (j : ℕ) (regs : ParentUnitOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.copy (regs.guardBank 0) regs.slots.mask)) <|
  .seq ((parentMaskCountCode (lagrangeWidth j) (lagrangeQueryCap j)).rename regs.guardBank)
    (parentUnitOracleAfterGuard regs provider)

/-- Per-entry instruction budget, including cardinality checking and the unit coefficient read. -/
def parentUnitOracleTime (j providerCost : ℕ) : ℕ :=
  providerCost + 6 * lagrangeWidth j + 15

private theorem entry_oracle_guard_word_bounds {W j : ℕ} (u : Finset (Fin (lagrangeWidth j)))
    (hWidth : lagrangeWidth j ≤ W) :
    Fits W (entryMask u) ∧ Fits W (lagrangeWidth j) ∧ Fits W (lagrangeQueryCap j) ∧ Fits W 1 := by
  have hMaskFit : Fits W (entryMask u) := by
    rw [entry_mask_eq_finset_position_mask]
    exact (finsetPositionMask_fits u).trans_le (Nat.pow_le_pow_right two_pos hWidth)
  have hWidthPos : 0 < lagrangeWidth j := by
    unfold lagrangeWidth
    have := Nat.one_lt_two_pow (n := j + 1) (by omega)
    omega
  have hOne : Fits W 1 := fits_one (hWidthPos.trans_le hWidth).ne'
  have hWidthFit : Fits W (lagrangeWidth j) := hWidth.trans_lt Nat.lt_two_pow_self
  have hCap : Fits W (lagrangeQueryCap j) := hWidthFit.of_le (by
    cases j with
    | zero => decide
    | succ j =>
      have hChoose := Nat.choose_lt_two_pow (j + 1) 2 (Nat.succ_pos j)
      unfold lagrangeQueryCap lagrangeWidth
      rw [pow_succ (2 : ℕ) (j + 1)]
      omega)
  exact ⟨hMaskFit, hWidthFit, hCap, hOne⟩

open Classical in
/-- Adapt a bounded provider of exact parent coefficient rows to the entry interpreter.
Masks outside the parent's dictionary return the frozen table's zero extension. -/
theorem parent_unit_oracle_specBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j top r m W L N cap providerCost oracleBase oracleWords stack stackWords : ℕ}
    (hStage : top = j) (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (κ : I)
    (coord : SelectorTarget X e j ≃ Fin N) (i : Fin N)
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin (lagrangeWidth j) → Alphabet)
    (regs : ParentUnitOracleRegs r) (provider : Code Basis.standard r) (ready : Data r → Prop)
    (hGuardBank : regs.guardBank.Injective) (hLookupBank : regs.lookupBank.Injective)
    (hGuardMask : ∀ k, regs.guardBank k ≠ regs.slots.mask)
    (hOrdinal : regs.Fixed regs.ordinal) (hRecord : regs.Fixed regs.record)
    (hProviderOrdinal : provider.Preserves regs.ordinal) (hProviderRecord : provider.Preserves regs.record)
    (hWidth : lagrangeWidth j ≤ W)
    (hReadyScratch : ∀ x y : Data r, ready x → y.mem = x.mem →
      (∀ k, regs.Fixed k → y.regs k = x.regs k) → ready y)
    (hReadyStore : ∀ (x : Data r) {p v : ℕ}, ready x → stack ≤ p → p < stack + stackWords →
      Fits W v → ready (x.write p v))
    (hProvider : ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth j)))
      (hu : u ∈ lagrangeQueryDictionary j), ready x → x.regs regs.slots.mask = entryMask u →
      x.regs regs.record = (recordCode letter z).val →
      ∃ y, ExecBounded W L provider x y providerCost ∧ ready y ∧
        FrameWords x y oracleBase oracleWords ∧ Fits W (y.regs regs.row + N) ∧
        y.regs regs.row + N ≤ L ∧ BitsAt (y.regs regs.row) y.mem
          (maskedTableCoefficientRow task hD diamond κ coord ⟨⟨u, hu⟩, fun p => z p⟩)) :
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)
    let values := cast (congrArg StageEntries hStage.symm) (EntryVector.ofBinary (tableRead Y z))
    EntryOracleSpecBounded W L cap (parentUnitOracleTime j providerCost) oracleBase oracleWords stack stackWords
      (parentUnitOracleCode j regs provider) regs.slots values
      (fun x => x.regs regs.ordinal = i.val ∧ x.regs regs.record = (recordCode letter z).val ∧ ready x) := by
  subst top
  constructor
  · intro x u hx _
    obtain ⟨hxOrdinal, hxRecord, hxReady⟩ := hx
    let input := x.set regs.slots.mask (entryMask u)
    let start := input.set (regs.guardBank 0) (entryMask u)
    have hCopy : ExecBounded (B := Basis.standard) W L
        (.op (.copy (regs.guardBank 0) regs.slots.mask)) input start 1 := by
      simpa only [input, start, Data.set_regs_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := input)
          (d := regs.guardBank 0) (s := regs.slots.mask))
    obtain ⟨hMaskFit, hWidthFit, hCap, hOne⟩ := entry_oracle_guard_word_bounds u hWidth
    obtain ⟨g, hg, ⟨hgCount, hgCap, hgMem⟩, hgOuter⟩ :=
      TreeMain.execBounded_rename_post (x := start) hGuardBank
        (parent_mask_count_execBounded (L := L) (x := start.comap regs.guardBank)
          (Data.set_regs_self ..) hMaskFit hWidthFit hCap hOne)
    have hgKeep (k : Fin r) (hk : regs.Fixed k) : g.regs k = x.regs k :=
      (hgOuter k hk.guard).trans ((Data.set_regs_of_ne (hk.guard 0).symm _).trans
        (Data.set_regs_of_ne hk.mask _))
    have hgReady : ready g := hReadyScratch x g hxReady hgMem hgKeep
    have hgMask : g.regs regs.slots.mask = entryMask u :=
      (hgOuter _ hGuardMask).trans ((Data.set_regs_of_ne (hGuardMask 0).symm _).trans (Data.set_regs_self ..))
    change g.regs (regs.guardBank 2) = sharedRank (entryMask u) (lagrangeWidth j) at hgCount
    change g.regs (regs.guardBank 6) = lagrangeQueryCap j at hgCap
    have hTest : (Cond.lt (regs.guardBank 6) (regs.guardBank 2)).Holds g ↔ lagrangeQueryCap j < u.card := by
      rw [Cond.holds_lt, hgCap, hgCount, parent_entry_mask_count]
    let branch : Code Basis.standard r :=
      .branch (.lt (regs.guardBank 6) (regs.guardBank 2)) (.op (.const regs.slots.result 0))
        (.seq provider (selectorUnitRowLookupCode regs.lookupBank regs.row regs.ordinal regs.slots.result))
    have hBranch : ∃ y, ExecBounded W L branch g y (providerCost + 7) ∧
        y.regs regs.slots.result = stageWord j (EntryVector.ofBinary (tableRead
          (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)) z) u) ∧
        (y.regs regs.ordinal = i.val ∧ y.regs regs.record = (recordCode letter z).val ∧ ready y) ∧
        FrameWords g y oracleBase oracleWords := by
      by_cases hOut : lagrangeQueryCap j < u.card
      · let y := g.set regs.slots.result 0
        have hy : ExecBounded (B := Basis.standard) W L (.op (.const regs.slots.result 0)) g y 1 :=
          ExecBounded.const (fits_zero W)
        have hNotMem : u ∉ lagrangeQueryDictionary j := by
          intro hu
          exact hOut.not_ge ((mem_filter.mp hu).2)
        have hKeep (k : Fin r) (hk : regs.Fixed k) : y.regs k = g.regs k :=
          Data.set_regs_of_ne hk.result _
        refine ⟨y, (hy.branch_pos (hTest.mpr hOut)).mono (by omega), ?_,
          ⟨(hKeep _ hOrdinal).trans ((hgKeep _ hOrdinal).trans hxOrdinal),
            (hKeep _ hRecord).trans ((hgKeep _ hRecord).trans hxRecord),
            hReadyScratch g y hgReady rfl hKeep⟩, fun _ _ => rfl⟩
        rw [show y.regs regs.slots.result = 0 from Data.set_regs_self .., EntryVector.ofBinary,
          stage_word_algebra_map_bit, tableRead, dite_eq_right hNotMem, ZMod.val_zero]
      · have hu : u ∈ lagrangeQueryDictionary j :=
          mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_gt hOut⟩
        let c : TableCoordinate Alphabet (lagrangeQueryDictionary j) := ⟨⟨u, hu⟩, fun p => z p⟩
        obtain ⟨a, ha, haReady, haFrame, haFit, haBound, haRow⟩ :=
          hProvider g u hu hgReady hgMask ((hgKeep _ hRecord).trans hxRecord)
        have haOrdinal := (ha.regs_eq hProviderOrdinal).trans ((hgKeep _ hOrdinal).trans hxOrdinal)
        have haRecord := (ha.regs_eq hProviderRecord).trans ((hgKeep _ hRecord).trans hxRecord)
        obtain ⟨y, hy, hyValue, hyMem, hyKeep⟩ :=
          selector_unit_row_lookup_execBounded regs.lookupBank hLookupBank regs.row regs.ordinal
            regs.slots.result hOrdinal.lookup i (maskedTableCoefficientRow task hD diamond κ coord c)
            haOrdinal haFit haBound haRow
        refine ⟨y, (ha.seq hy).branch_neg (fun h => hOut (hTest.mp h)), ?_,
          ⟨(hyKeep _ hOrdinal.result hOrdinal.lookup).trans haOrdinal,
            (hyKeep _ hRecord.result hRecord.lookup).trans haRecord,
            hReadyScratch a y haReady hyMem (fun k hk => hyKeep k hk.result hk.lookup)⟩, ?_⟩
        · rw [hyValue, EntryVector.ofBinary, stage_word_algebra_map_bit,
            tableRead, dite_eq_left hu, maskedTable_unit_eq_coefficient]
        · intro p hp
          exact (congrFun hyMem p).trans (haFrame p hp)
    obtain ⟨y, hy, hyValue, hyReady, hyFrame⟩ := hBranch
    refine ⟨y, (hCopy.seq (hg.seq hy)).mono ?_, hyValue, hyReady, ?_⟩
    · unfold parentUnitOracleTime
      omega
    · intro p hp
      exact (hyFrame p hp).trans (congrFun hgMem p)
  · intro x p v hx hp hlo hf
    exact ⟨hx.1, hx.2.1, hReadyStore x hx.2.2 hp hlo hf⟩

private def parentMaskCountRuntimeInit {r : ℕ} (bank : Fin 7 → Fin r)
    (widthReg capReg : Fin r) : Code Basis.standard r :=
  .seq (.op (.copy (bank 1) widthReg)) <|
  .seq (.op (.const (bank 2) 0)) <|
  .seq (.op (.const (bank 3) 0)) <|
  .seq (.op (.const (bank 4) 1)) (.op (.copy (bank 6) capReg))

/-- Count a mask in bank slot 0 using the caller's width and cap. Slots 2 and 6
receive the count and cap for the dictionary check. -/
def entryOracleRuntimeMaskCountCode {r : ℕ} (bank : Fin 7 → Fin r)
    (widthReg capReg : Fin r) : Code Basis.standard r :=
  .seq (parentMaskCountRuntimeInit bank widthReg capReg)
    ((Code.loop (.lt 3 1) parentMaskCountStep).rename bank)

/-- Use the caller's current parent width and query cap as inputs to the mask guard.
The code is independent of the current tower stage. -/
def parentUnitOracleRuntimeCode {r : ℕ} (regs : ParentUnitOracleRegs r)
    (widthReg capReg : Fin r) (provider : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.copy (regs.guardBank 0) regs.slots.mask)) <|
  .seq (entryOracleRuntimeMaskCountCode regs.guardBank widthReg capReg)
    (parentUnitOracleAfterGuard regs provider)

private theorem parent_const_to_copy {r W L n value : ℕ} {x y : Data r} {dest src : Fin r}
    (h : ExecBoundedExact W L (.op (.const dest value) : Code Basis.standard r) x y n)
    (hValue : x.regs src = value) :
    ExecBoundedExact W L (.op (.copy dest src) : Code Basis.standard r) x y n := by
  cases h with
  | op _ h =>
    rw [Op.eval_const, Data.put_eq_some] at h
    obtain ⟨_, rfl⟩ := h
    exact .op trivial (by simp only [Op.eval_copy, hValue])

private theorem parent_mask_count_runtime_init_execBoundedExact
    {r W L n width cap : ℕ} {x y : Data r} {bank : Fin 7 → Fin r} {widthReg capReg : Fin r}
    (h : ExecBoundedExact W L ((parentMaskCountInit width cap).rename bank) x y n)
    (hWidth : x.regs widthReg = width) (hCap : x.regs capReg = cap)
    (hCapBank : ∀ k, bank k ≠ capReg) :
    ExecBoundedExact W L (parentMaskCountRuntimeInit bank widthReg capReg) x y n := by
  simp only [parentMaskCountInit, Code.rename, Op.rename] at h
  cases h with
  | seq hWidthLoad h =>
    cases h with
    | seq hCount h =>
      cases h with
      | seq hIndex h =>
        cases h with
        | seq hOne hCapLoad =>
          have hKeeps (k : Fin 7) (value : ℕ) :
              (Code.op (.const (bank k) value) : Code Basis.standard r).Preserves capReg :=
            fun he => hCapBank k (Option.some.inj he)
          have hCapRead := (hOne.regs_eq (hKeeps 4 1)).trans
            ((hIndex.regs_eq (hKeeps 3 0)).trans
              ((hCount.regs_eq (hKeeps 2 0)).trans ((hWidthLoad.regs_eq (hKeeps 1 width)).trans hCap)))
          exact .seq (parent_const_to_copy hWidthLoad hWidth)
            (.seq hCount (.seq hIndex (.seq hOne (parent_const_to_copy hCapLoad hCapRead))))

private theorem entry_oracle_runtime_mask_count_replay
    {r W L n width cap : ℕ} {x y : Data r} {bank : Fin 7 → Fin r} {widthReg capReg : Fin r}
    (h : ExecBoundedExact W L ((parentMaskCountCode width cap).rename bank) x y n)
    (hWidth : x.regs widthReg = width) (hCap : x.regs capReg = cap)
    (hCapBank : ∀ k, bank k ≠ capReg) :
    ExecBoundedExact W L (entryOracleRuntimeMaskCountCode bank widthReg capReg) x y n := by
  change ExecBoundedExact W L
    (.seq ((parentMaskCountInit width cap).rename bank)
      ((Code.loop (.lt 3 1) parentMaskCountStep).rename bank)) x y n at h
  cases h with
  | seq hInit hLoop =>
    exact .seq (parent_mask_count_runtime_init_execBoundedExact hInit hWidth hCap hCapBank) hLoop

/-- The runtime mask guard reads no memory and preserves every register outside
its bank. Its count is exactly the cardinality of the interpreter's mask. -/
theorem entry_oracle_runtime_mask_count_execBounded {r W L j : ℕ} {x : Data r}
    (bank : Fin 7 → Fin r) (widthReg capReg : Fin r) (u : Finset (Fin (lagrangeWidth j)))
    (hBank : bank.Injective) (hCapBank : ∀ k, bank k ≠ capReg)
    (hMask : x.regs (bank 0) = entryMask u) (hWidth : x.regs widthReg = lagrangeWidth j)
    (hCap : x.regs capReg = lagrangeQueryCap j) (hW : lagrangeWidth j ≤ W) :
    ∃ y, ExecBounded W L (entryOracleRuntimeMaskCountCode bank widthReg capReg) x y
        (6 * lagrangeWidth j + 7) ∧
      y.regs (bank 2) = u.card ∧ y.regs (bank 6) = lagrangeQueryCap j ∧ y.mem = x.mem ∧
      ∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k := by
  obtain ⟨hMaskFit, hWidthFit, hCapFit, hOne⟩ := entry_oracle_guard_word_bounds u hW
  obtain ⟨y, ⟨n, hn, he⟩, ⟨hyCount, hyCap, hyMem⟩, hyOuter⟩ :=
    TreeMain.execBounded_rename_post (x := x) hBank
      (parent_mask_count_execBounded (L := L) (x := x.comap bank)
        hMask hMaskFit hWidthFit hCapFit hOne)
  exact ⟨y, ⟨n, hn, entry_oracle_runtime_mask_count_replay he hWidth hCap hCapBank⟩,
    hyCount.trans (parent_entry_mask_count u), hyCap, hyMem, hyOuter⟩

/-- Replacing the stage constants with copies of the same values preserves the
exact final state and instruction count under the same address frontier. -/
theorem parent_unit_oracle_runtime_execBoundedExact {r W L n j : ℕ} {x y : Data r}
    (regs : ParentUnitOracleRegs r) (widthReg capReg : Fin r) {provider : Code Basis.standard r}
    (hWidthBank : regs.guardBank 0 ≠ widthReg) (hCapBank : ∀ k, regs.guardBank k ≠ capReg)
    (hWidth : x.regs widthReg = lagrangeWidth j) (hCap : x.regs capReg = lagrangeQueryCap j)
    (h : ExecBoundedExact W L (parentUnitOracleCode j regs provider) x y n) :
    ExecBoundedExact W L (parentUnitOracleRuntimeCode regs widthReg capReg provider) x y n := by
  unfold parentUnitOracleCode at h
  cases h with
  | seq hMask hRest =>
    have hWidthRead := (hMask.regs_eq (fun he => hWidthBank (Option.some.inj he))).trans hWidth
    have hCapRead := (hMask.regs_eq (fun he => hCapBank 0 (Option.some.inj he))).trans hCap
    cases hRest with
    | seq hGuard hAfter =>
      exact .seq hMask (.seq
        (entry_oracle_runtime_mask_count_replay hGuard hWidthRead hCapRead hCapBank) hAfter)

/-- The runtime-width oracle satisfies the same interpreter contract when its
protected inputs are tied to the parent stage by the invariant. -/
theorem parent_unit_oracle_runtime_specBounded
    {r W L top j cap cost oracleBase oracleWords stack stackWords : ℕ}
    {regs : ParentUnitOracleRegs r} {provider : Code Basis.standard r}
    {values : StageEntries top} {invariant : Data r → Prop} (widthReg capReg : Fin r)
    (hWidth : regs.Fixed widthReg) (hCap : regs.Fixed capReg)
    (hStageRegs : ∀ x, invariant x → x.regs widthReg = lagrangeWidth j ∧
      x.regs capReg = lagrangeQueryCap j)
    (h : EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords
      (parentUnitOracleCode j regs provider) regs.slots values invariant) :
    EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords
      (parentUnitOracleRuntimeCode regs widthReg capReg provider) regs.slots values invariant := by
  refine ⟨?_, h.store⟩
  intro x u hx hu
  obtain ⟨hw, hk⟩ := hStageRegs x hx
  obtain ⟨y, ⟨n, hn, he⟩, hValue, hy, hFrame⟩ := h.exec x u hx hu
  exact ⟨y, ⟨n, hn, parent_unit_oracle_runtime_execBoundedExact regs widthReg capReg
    (hWidth.guard 0) hCap.guard ((Data.set_regs_of_ne hWidth.mask _).trans hw)
    ((Data.set_regs_of_ne hCap.mask _).trans hk) he⟩, hValue, hy, hFrame⟩

end DesignPIR.Lib.TreeServers
