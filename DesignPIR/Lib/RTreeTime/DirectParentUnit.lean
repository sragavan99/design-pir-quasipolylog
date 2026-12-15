import DesignPIR.Lib.TreeServers.ParentUnitOracle
import DesignPIR.Lib.RAddr.RootWorkspace
import DesignPIR.Lib.RTwoTime.DirectEntryInterpreter
import DesignPIR.Lib.TwoServers.QueryOracle

/-! Read an exact parent-table coefficient for a two-word entry mask. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr RTwoTime Summaries SummariesAlt
  Tables TreeClient TreeServers

open private parent_entry_mask_count parent_const_to_copy from DesignPIR.Lib.TreeServers.ParentUnitOracle

set_option autoImplicit false

private def parentMaskBitBank : Fin 7 → Fin 11 :=
  ![8, 0, 1, 3, 6, 9, 10]

private def parentWideMaskCountStep : Code Basis.standard 11 :=
  .seq (readTwoWordBitCode.rename parentMaskBitBank) <|
  .seq (.op (.bin .add 2 2 8)) (.op (.bin .add 3 3 7))

private def parentWideMaskCountReset : Code Basis.standard 11 :=
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 7 1)) (.op (.width 6))

private def parentWideMaskCountInit (width cap : ℕ) : Code Basis.standard 11 :=
  .seq (.op (.const 4 width)) <|
  .seq (.op (.const 5 cap)) parentWideMaskCountReset

private def parentWideMaskCountCode (width cap : ℕ) : Code Basis.standard 11 :=
  .seq (parentWideMaskCountInit width cap) (.loop (.lt 3 4) parentWideMaskCountStep)

private theorem parent_wide_mask_count_step {W lo hi width cap i : ℕ} {x : Data 11}
    (hW : 0 < W) (hLo : x.regs 0 = lo) (hHi : x.regs 1 = hi)
    (hCount : x.regs 2 = sharedRank (twoWordValue W lo hi) i) (hIndex : x.regs 3 = i)
    (hWidth : x.regs 4 = width) (hCap : x.regs 5 = cap)
    (hPhysical : x.regs 6 = W) (hOne : x.regs 7 = 1)
    (hLoFit : Fits W lo) (hHiFit : Fits W hi) (hWidthFit : Fits W width) (hiWidth : i < width) :
    ∃ y, ExecWithin W parentWideMaskCountStep x y 8 ∧
      y.regs 0 = lo ∧ y.regs 1 = hi ∧ y.regs 2 = sharedRank (twoWordValue W lo hi) (i + 1) ∧
      y.regs 3 = i + 1 ∧ y.regs 4 = width ∧ y.regs 5 = cap ∧
      y.regs 6 = W ∧ y.regs 7 = 1 ∧ y.mem = x.mem := by
  let mask := twoWordValue W lo hi
  have hIndexFit := hWidthFit.of_le (Nat.succ_le_of_lt hiWidth)
  obtain ⟨a, ha, ⟨haBit, _, haMem⟩, _⟩ := ExecWithin.rename_post
    (x := x) (by decide : parentMaskBitBank.Injective)
    (read_two_word_bit_code_exec (x.comap parentMaskBitBank) hW hPhysical
      (hLo.symm ▸ hLoFit) (hHi.symm ▸ hHiFit) (hIndex.symm ▸ (hWidthFit.of_le hiWidth.le)))
  change a.regs 8 = wordBit (twoWordValue W (x.regs 0) (x.regs 1)) (x.regs 3) at haBit
  rw [hLo, hHi, hIndex, word_bit_eq_div_mod, ← Nat.toNat_testBit] at haBit
  change a.regs 8 = (mask.testBit i).toNat at haBit
  have haCount := (ha.regs_eq (by decide : (readTwoWordBitCode.rename parentMaskBitBank).Preserves 2)).trans hCount
  have haIndex := (ha.regs_eq (by decide : (readTwoWordBitCode.rename parentMaskBitBank).Preserves 3)).trans hIndex
  have haOne := (ha.regs_eq (by decide : (readTwoWordBitCode.rename parentMaskBitBank).Preserves 7)).trans hOne
  have hNext : Fits W (sharedRank mask i + (mask.testBit i).toNat) := by
    rw [← shared_rank_succ]
    exact hWidthFit.of_le ((shared_rank_le mask (i + 1)).trans (Nat.succ_le_of_lt hiWidth))
  have hTail : ∃ y, ExecWithin W
      (.seq (.op (.bin .add 2 2 8)) (.op (.bin .add 3 3 7)) : Code Basis.standard 11) a y 2 ∧
      y.regs 2 = sharedRank mask (i + 1) ∧ y.regs 3 = i + 1 ∧ y.mem = a.mem := by
    wram_exec (disch := assumption) [haCount, haBit, haIndex, haOne]
    exact ⟨(shared_rank_succ mask i).symm, rfl, rfl⟩
  obtain ⟨y, hy, hyCount, hyIndex, hyMem⟩ := hTail
  have he := ha.seq hy
  refine ⟨y, he, ?_, ?_, hyCount, hyIndex, ?_, ?_, ?_, ?_, hyMem.trans haMem⟩
  · exact (he.regs_eq (by decide)).trans hLo
  · exact (he.regs_eq (by decide)).trans hHi
  · exact (he.regs_eq (by decide)).trans hWidth
  · exact (he.regs_eq (by decide)).trans hCap
  · exact (he.regs_eq (by decide)).trans hPhysical
  · exact (he.regs_eq (by decide)).trans hOne

private theorem parent_wide_mask_count_execBounded {W L lo hi width cap : ℕ} {x : Data 11}
    (hW : 0 < W) (hLo : x.regs 0 = lo) (hHi : x.regs 1 = hi)
    (hLoFit : Fits W lo) (hHiFit : Fits W hi) (hWidth : Fits W width) (hCap : Fits W cap) :
    ∃ y, ExecBounded W L (parentWideMaskCountCode width cap) x y (10 * width + 8) ∧
      y.regs 2 = sharedRank (twoWordValue W lo hi) width ∧ y.regs 5 = cap ∧ y.mem = x.mem := by
  let P (i : ℕ) (y : Data 11) :=
    y.regs 0 = lo ∧ y.regs 1 = hi ∧ y.regs 2 = sharedRank (twoWordValue W lo hi) i ∧
    y.regs 3 = i ∧ y.regs 4 = width ∧ y.regs 5 = cap ∧ y.regs 6 = W ∧
    y.regs 7 = 1 ∧ y.mem = x.mem
  obtain ⟨a, ha, haP⟩ : ∃ a, ExecWithin W (parentWideMaskCountInit width cap) x a 6 ∧ P 0 a := by
    have hZero := fits_zero W
    have hOne := fits_one hW.ne'
    unfold parentWideMaskCountInit parentWideMaskCountReset
    wram_exec (disch := assumption) [hLo, hHi]
    exact ⟨hLo, hHi, by simp [sharedRank], rfl, rfl, rfl, rfl, rfl, rfl⟩
  have haIndex := haP.2.2.2.1
  obtain ⟨y, hy, hyP, _⟩ := ExecWithin.loop_count (body := parentWideMaskCountStep)
    (index := 3) (limit := 4) (T := 8) P (fun _ h => h.2.2.2.2.1)
    (fun z hz hi => by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm⟩ := hz
      obtain ⟨b, hb, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hbMem⟩ :=
        parent_wide_mask_count_step hW h0 h1 h2 h3 h4 h5 h6 h7 hLoFit hHiFit hWidth hi
      exact ⟨b, hb, ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hbMem.trans hm⟩, hb3⟩)
    (x := a) (by rw [haIndex]; exact Nat.zero_le _) (haIndex.symm ▸ haP)
  have he : ExecWithin W (parentWideMaskCountCode width cap) x y (10 * width + 8) := by
    apply (ha.seq hy).mono
    rw [haIndex, Nat.sub_zero]
    omega
  have hRegisters : IsRegOnlyCode (parentWideMaskCountCode width cap) := by
    simp [parentWideMaskCountCode, parentWideMaskCountInit, parentWideMaskCountReset,
      parentWideMaskCountStep, readTwoWordBitCode, Code.rename, Op.rename,
      IsRegOnlyCode, IsRegOnlyOp, Op.bin, Op.width]
  obtain ⟨_, _, hCount, _, _, hCap, _, _, hMem⟩ := hyP
  exact ⟨y, ExecBounded.of_execWithin_regOnly hRegisters he, hCount, hCap, hMem⟩

/-- The input mask and result, unit ordinal, provider row base, and adapter scratch banks. -/
structure DirectParentUnitOracleRegs (r : ℕ) where
  slots : DirectEntryOracleRegs r
  ordinal : Fin r
  row : Fin r
  guardBank : Fin 11 → Fin r
  lookupBank : Fin 12 → Fin r

/-- Registers available for the invariant across mask loading, cardinality checking, and lookup. -/
structure DirectParentUnitOracleRegs.Fixed {r : ℕ} (regs : DirectParentUnitOracleRegs r)
    (k : Fin r) : Prop where
  maskLow : k ≠ regs.slots.maskLow
  maskHigh : k ≠ regs.slots.maskHigh
  result : k ≠ regs.slots.result
  guard : ∀ i, regs.guardBank i ≠ k
  lookup : ∀ i, regs.lookupBank i ≠ k

private def directParentUnitAfterGuard {r : ℕ} (regs : DirectParentUnitOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard r :=
  .branch (.lt (regs.guardBank 5) (regs.guardBank 2)) (.op (.const regs.slots.result 0))
    (.seq provider (selectorUnitRowLookupCode regs.lookupBank regs.row regs.ordinal regs.slots.result))

/-- Count the two-word entry mask and look up the unit coefficient for a dictionary member. -/
def directParentUnitOracleCode {r : ℕ} (j : ℕ) (regs : DirectParentUnitOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.copy (regs.guardBank 0) regs.slots.maskLow)) <|
  .seq (.op (.copy (regs.guardBank 1) regs.slots.maskHigh)) <|
  .seq ((parentWideMaskCountCode (lagrangeWidth j) (lagrangeQueryCap j)).rename regs.guardBank)
    (directParentUnitAfterGuard regs provider)

/-- Per-entry instruction budget for the cardinality check, row provider, and unit read. -/
def directParentUnitOracleTime (j providerCost : ℕ) : ℕ :=
  providerCost + 10 * lagrangeWidth j + 17

/-- An exact row provider for a dictionary mask and a completed record represented by `ready`. -/
def DirectParentUnitProvider {DB Alphabet X I O : Type}
    [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j N r W L providerCost oracleBase oracleWords : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : SelectorTarget X e j ≃ Fin N)
    (z : Fin (lagrangeWidth j) → Alphabet) (regs : DirectParentUnitOracleRegs r)
    (provider : Code Basis.standard r) (ready : Data r → Prop) : Prop :=
  ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth j))) (hu : u ∈ lagrangeQueryDictionary j),
    ready x → x.regs regs.slots.maskLow = entryMask u % 2 ^ W →
    x.regs regs.slots.maskHigh = entryMask u / 2 ^ W →
    ∃ y, ExecBounded W L provider x y providerCost ∧ ready y ∧
      y.regs regs.ordinal = x.regs regs.ordinal ∧ FrameWords x y oracleBase oracleWords ∧
      Fits W (y.regs regs.row + N) ∧ y.regs regs.row + N ≤ L ∧
      BitsAt (y.regs regs.row) y.mem
        (maskedTableCoefficientRow task hD diamond κ coord ⟨⟨u, hu⟩, fun p => z p⟩)

private theorem parent_wide_guard_fits {W j : ℕ} (hWidth : lagrangeWidth j ≤ 2 * W) :
    0 < W ∧ Fits W (lagrangeWidth j) ∧ Fits W (lagrangeQueryCap j) := by
  have hWidthPos : 0 < lagrangeWidth j := by
    unfold lagrangeWidth
    have := Nat.one_lt_two_pow (n := j + 1) (by omega)
    omega
  have hj : j + 1 ≤ W := by
    by_contra! h
    have hp := Nat.pow_le_pow_right two_pos (show W ≤ j by omega)
    have hW := Nat.lt_two_pow_self (n := W)
    unfold lagrangeWidth at hWidth
    rw [pow_succ] at hWidth
    omega
  have hWidthFit : Fits W (lagrangeWidth j) := by
    unfold lagrangeWidth Fits
    have hp := Nat.pow_le_pow_right two_pos hj
    have hPos := Nat.two_pow_pos (j + 1)
    omega
  refine ⟨by omega, hWidthFit, hWidthFit.of_le ?_⟩
  cases j with
  | zero => decide
  | succ j =>
    have hChoose := Nat.choose_lt_two_pow (j + 1) 2 (Nat.succ_pos j)
    unfold lagrangeQueryCap lagrangeWidth
    rw [pow_succ (2 : ℕ) (j + 1)]
    omega

open Classical in
/-- Run the bounded parent row provider on a dictionary member. A mask outside the dictionary
returns the frozen table's zero extension. The completed record stays in the caller invariant. -/
theorem direct_parent_unit_oracle_specBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j r W L N cap providerCost oracleBase oracleWords stack stackWords : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (κ : I)
    (coord : SelectorTarget X e j ≃ Fin N) (i : Fin N)
    (z : Fin (lagrangeWidth j) → Alphabet)
    (regs : DirectParentUnitOracleRegs r) (provider : Code Basis.standard r) (ready : Data r → Prop)
    (hGuardBank : regs.guardBank.Injective) (hLookupBank : regs.lookupBank.Injective)
    (hMask : regs.slots.maskLow ≠ regs.slots.maskHigh)
    (hGuardLow : ∀ k, regs.guardBank k ≠ regs.slots.maskLow)
    (hGuardHigh : ∀ k, regs.guardBank k ≠ regs.slots.maskHigh)
    (hOrdinal : regs.Fixed regs.ordinal) (hWidth : lagrangeWidth j ≤ 2 * W)
    (hReadyScratch : ∀ x y : Data r, ready x → y.mem = x.mem →
      (∀ k, regs.Fixed k → y.regs k = x.regs k) → ready y)
    (hReadyStore : ∀ (x : Data r) {p v : ℕ}, ready x → stack ≤ p → p < stack + stackWords →
      Fits W v → ready (x.write p v))
    (hProvider : DirectParentUnitProvider (W := W) (L := L) (providerCost := providerCost)
      (oracleBase := oracleBase) (oracleWords := oracleWords) task hD diamond κ coord z regs provider ready) :
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)
    let values := EntryVector.ofBinary (tableRead Y z)
    DirectEntryOracleSpecBounded W L cap (directParentUnitOracleTime j providerCost)
      oracleBase oracleWords stack stackWords (directParentUnitOracleCode j regs provider) regs.slots
      values (fun x => x.regs regs.ordinal = i.val ∧ ready x) := by
  constructor
  · intro x u hx _
    obtain ⟨hxOrdinal, hxReady⟩ := hx
    let lo := entryMask u % 2 ^ W
    let hi := entryMask u / 2 ^ W
    let input := (x.set regs.slots.maskLow lo).set regs.slots.maskHigh hi
    let low := input.set (regs.guardBank 0) lo
    let start := low.set (regs.guardBank 1) hi
    have hInputLow : input.regs regs.slots.maskLow = lo :=
      (Data.set_regs_of_ne hMask _).trans (Data.set_regs_self ..)
    have hInputHigh : input.regs regs.slots.maskHigh = hi := Data.set_regs_self ..
    have hCopyLow : ExecBounded (B := Basis.standard) W L
        (.op (.copy (regs.guardBank 0) regs.slots.maskLow)) input low 1 := by
      simpa only [low, ← hInputLow] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := input)
          (d := regs.guardBank 0) (s := regs.slots.maskLow))
    have hLowHigh : low.regs regs.slots.maskHigh = hi :=
      (Data.set_regs_of_ne (hGuardHigh 0).symm _).trans hInputHigh
    have hCopyHigh : ExecBounded (B := Basis.standard) W L
        (.op (.copy (regs.guardBank 1) regs.slots.maskHigh)) low start 1 := by
      simpa only [start, ← hLowHigh] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := low)
          (d := regs.guardBank 1) (s := regs.slots.maskHigh))
    obtain ⟨hW, hWidthFit, hCap⟩ := parent_wide_guard_fits hWidth
    have hLoFit : Fits W lo := Nat.mod_lt _ (Nat.two_pow_pos W)
    have hHiFit : Fits W hi := by
      change entryMask u / 2 ^ W < 2 ^ W
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).2
      rw [← pow_add, ← two_mul]
      exact TwoServers.entry_mask_fits hWidth u
    have hStartLow : start.regs (regs.guardBank 0) = lo :=
      (Data.set_regs_of_ne (fun h => (by decide : (0 : Fin 11) ≠ 1) (hGuardBank h)) _).trans
        (Data.set_regs_self ..)
    obtain ⟨g, hg, ⟨hgCount, hgCap, hgMem⟩, hgOuter⟩ :=
      TreeMain.execBounded_rename_post (x := start) hGuardBank
        (parent_wide_mask_count_execBounded (L := L) (x := start.comap regs.guardBank)
          hW hStartLow (Data.set_regs_self ..) hLoFit hHiFit hWidthFit hCap)
    have hgInput (k : Fin r) (hk : ∀ a, regs.guardBank a ≠ k) : g.regs k = input.regs k :=
      (hgOuter k hk).trans ((Data.set_regs_of_ne (hk 1).symm _).trans
        (Data.set_regs_of_ne (hk 0).symm _))
    have hgKeep (k : Fin r) (hk : regs.Fixed k) : g.regs k = x.regs k :=
      (hgInput k hk.guard).trans ((Data.set_regs_of_ne hk.maskHigh _).trans
        (Data.set_regs_of_ne hk.maskLow _))
    have hgReady : ready g := hReadyScratch x g hxReady hgMem hgKeep
    have hgLow : g.regs regs.slots.maskLow = lo :=
      (hgInput _ hGuardLow).trans hInputLow
    have hgHigh : g.regs regs.slots.maskHigh = hi :=
      (hgInput _ hGuardHigh).trans hInputHigh
    have hgOrdinal := (hgKeep _ hOrdinal).trans hxOrdinal
    change g.regs (regs.guardBank 2) = sharedRank (twoWordValue W lo hi) (lagrangeWidth j) at hgCount
    change g.regs (regs.guardBank 5) = lagrangeQueryCap j at hgCap
    have hTest : (Cond.lt (regs.guardBank 5) (regs.guardBank 2)).Holds g ↔ lagrangeQueryCap j < u.card := by
      rw [Cond.holds_lt, hgCap, hgCount, twoWordValue_split W (entryMask u), parent_entry_mask_count]
    have hBranch : ∃ y, ExecBounded W L (directParentUnitAfterGuard regs provider) g y (providerCost + 7) ∧
        y.regs regs.slots.result = stageWord j (EntryVector.ofBinary (tableRead
          (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)) z) u) ∧
        (y.regs regs.ordinal = i.val ∧ ready y) ∧ FrameWords g y oracleBase oracleWords := by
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
          ⟨(hKeep _ hOrdinal).trans hgOrdinal, hReadyScratch g y hgReady rfl hKeep⟩, fun _ _ => rfl⟩
        rw [show y.regs regs.slots.result = 0 from Data.set_regs_self .., EntryVector.ofBinary,
          stage_word_algebra_map_bit, tableRead, dite_eq_right hNotMem, ZMod.val_zero]
      · have hu : u ∈ lagrangeQueryDictionary j :=
          mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_gt hOut⟩
        let c : TableCoordinate Alphabet (lagrangeQueryDictionary j) := ⟨⟨u, hu⟩, fun p => z p⟩
        obtain ⟨a, ha, haReady, haOrdinal, haFrame, haFit, haBound, haRow⟩ :=
          hProvider g u hu hgReady hgLow hgHigh
        have haOrdinal' := haOrdinal.trans hgOrdinal
        obtain ⟨y, hy, hyValue, hyMem, hyKeep⟩ :=
          selector_unit_row_lookup_execBounded regs.lookupBank hLookupBank regs.row regs.ordinal
            regs.slots.result hOrdinal.lookup i (maskedTableCoefficientRow task hD diamond κ coord c)
            haOrdinal' haFit haBound haRow
        refine ⟨y, (ha.seq hy).branch_neg (fun h => hOut (hTest.mp h)), ?_,
          ⟨(hyKeep _ hOrdinal.result hOrdinal.lookup).trans haOrdinal',
            hReadyScratch a y haReady hyMem (fun k hk => hyKeep k hk.result hk.lookup)⟩, ?_⟩
        · rw [hyValue, EntryVector.ofBinary, stage_word_algebra_map_bit,
            tableRead, dite_eq_left hu, maskedTable_unit_eq_coefficient]
        · intro p hp
          exact (congrFun hyMem p).trans (haFrame p hp)
    obtain ⟨y, hy, hyValue, hyReady, hyFrame⟩ := hBranch
    refine ⟨y, (hCopyLow.seq (hCopyHigh.seq (hg.seq hy))).mono ?_, hyValue, hyReady, ?_⟩
    · unfold directParentUnitOracleTime
      omega
    · intro p hp
      exact (hyFrame p hp).trans (congrFun hgMem p)
  · intro x p v hx hp hlo hf
    exact ⟨hx.1, hReadyStore x hx.2 hp hlo hf⟩

private def parentWideMaskCountRuntimeCode {r : ℕ} (bank : Fin 11 → Fin r)
    (widthReg capReg : Fin r) : Code Basis.standard r :=
  .seq (.seq (.op (.copy (bank 4) widthReg))
    (.seq (.op (.copy (bank 5) capReg)) (parentWideMaskCountReset.rename bank)))
    ((Code.loop (.lt 3 4) parentWideMaskCountStep).rename bank)

/-- Read the parent width and dictionary cap from registers so the code is uniform in the stage. -/
def directParentUnitOracleRuntimeCode {r : ℕ} (regs : DirectParentUnitOracleRegs r)
    (widthReg capReg : Fin r) (provider : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.copy (regs.guardBank 0) regs.slots.maskLow)) <|
  .seq (.op (.copy (regs.guardBank 1) regs.slots.maskHigh)) <|
  .seq (parentWideMaskCountRuntimeCode regs.guardBank widthReg capReg)
    (directParentUnitAfterGuard regs provider)

private theorem parent_wide_mask_count_runtime_replay
    {r W L n width cap : ℕ} {x y : Data r} {bank : Fin 11 → Fin r} {widthReg capReg : Fin r}
    (h : ExecBoundedExact W L ((parentWideMaskCountCode width cap).rename bank) x y n)
    (hWidth : x.regs widthReg = width) (hCap : x.regs capReg = cap)
    (hCapBank : bank 4 ≠ capReg) :
    ExecBoundedExact W L (parentWideMaskCountRuntimeCode bank widthReg capReg) x y n := by
  change ExecBoundedExact W L
    (.seq (.seq (.op (.const (bank 4) width))
      (.seq (.op (.const (bank 5) cap)) (parentWideMaskCountReset.rename bank)))
      ((Code.loop (.lt 3 4) parentWideMaskCountStep).rename bank)) x y n at h
  cases h with
  | seq hInit hLoop =>
    cases hInit with
    | seq hWidthLoad hTail =>
      cases hTail with
      | seq hCapLoad hReset =>
        have hCapRead := (hWidthLoad.regs_eq (fun he => hCapBank (Option.some.inj he))).trans hCap
        exact .seq (.seq (parent_const_to_copy hWidthLoad hWidth)
          (.seq (parent_const_to_copy hCapLoad hCapRead) hReset)) hLoop

private theorem direct_parent_unit_oracle_runtime_replay
    {r W L n j : ℕ} {x y : Data r} (regs : DirectParentUnitOracleRegs r)
    (widthReg capReg : Fin r) {provider : Code Basis.standard r}
    (hWidthBank : ∀ a, regs.guardBank a ≠ widthReg) (hCapBank : ∀ a, regs.guardBank a ≠ capReg)
    (hWidth : x.regs widthReg = lagrangeWidth j) (hCap : x.regs capReg = lagrangeQueryCap j)
    (h : ExecBoundedExact W L (directParentUnitOracleCode j regs provider) x y n) :
    ExecBoundedExact W L (directParentUnitOracleRuntimeCode regs widthReg capReg provider) x y n := by
  unfold directParentUnitOracleCode at h
  cases h with
  | seq hLow hRest =>
    cases hRest with
    | seq hHigh hRest =>
      cases hRest with
      | seq hGuard hAfter =>
        have hKeep (k : Fin r) (hk : ∀ a, regs.guardBank a ≠ k) :
            (Code.seq (.op (.copy (regs.guardBank 0) regs.slots.maskLow))
              (.op (.copy (regs.guardBank 1) regs.slots.maskHigh)) : Code Basis.standard r).Preserves k :=
          ⟨fun he => hk 0 (Option.some.inj he), fun he => hk 1 (Option.some.inj he)⟩
        have hCopies := ExecBoundedExact.seq hLow hHigh
        have hWidthRead := (hCopies.regs_eq (hKeep widthReg hWidthBank)).trans hWidth
        have hCapRead := (hCopies.regs_eq (hKeep capReg hCapBank)).trans hCap
        exact .seq hLow (.seq hHigh (.seq
          (parent_wide_mask_count_runtime_replay hGuard hWidthRead hCapRead (hCapBank 4)) hAfter))

/-- The register-based oracle has the same cost and frame when the invariant supplies the stage
width and dictionary cap. -/
theorem direct_parent_unit_oracle_runtime_specBounded
    {r W L j cap cost oracleBase oracleWords stack stackWords : ℕ}
    {regs : DirectParentUnitOracleRegs r} {provider : Code Basis.standard r}
    {values : StageEntries j} {invariant : Data r → Prop} (widthReg capReg : Fin r)
    (hWidth : regs.Fixed widthReg) (hCap : regs.Fixed capReg)
    (hStageRegs : ∀ x, invariant x → x.regs widthReg = lagrangeWidth j ∧
      x.regs capReg = lagrangeQueryCap j)
    (h : DirectEntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords
      (directParentUnitOracleCode j regs provider) regs.slots values invariant) :
    DirectEntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords
      (directParentUnitOracleRuntimeCode regs widthReg capReg provider) regs.slots values invariant := by
  refine ⟨?_, h.store⟩
  intro x u hx hu
  obtain ⟨hw, hk⟩ := hStageRegs x hx
  obtain ⟨y, ⟨n, hn, he⟩, hValue, hy, hFrame⟩ := h.exec x u hx hu
  exact ⟨y, ⟨n, hn, direct_parent_unit_oracle_runtime_replay regs widthReg capReg hWidth.guard hCap.guard
    ((Data.set_regs_of_ne hWidth.maskHigh _).trans ((Data.set_regs_of_ne hWidth.maskLow _).trans hw))
    ((Data.set_regs_of_ne hCap.maskHigh _).trans ((Data.set_regs_of_ne hCap.maskLow _).trans hk))
    he⟩, hValue, hy, hFrame⟩

end DesignPIR.Lib.RTreeTime
