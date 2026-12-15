import DesignPIR.Lib.RTreeTime.DirectParentUnit
import DesignPIR.Lib.RTreeTime.DirectWeightStage

/-! Evaluate the final entry by applying its coefficient row to the packed query. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr RTwoTime Summaries SummariesAlt
  Tables TreeClient TreeServers

open private parentWideMaskCountRuntimeCode parent_wide_mask_count_execBounded
  parent_wide_mask_count_runtime_replay parent_wide_guard_fits
  from DesignPIR.Lib.RTreeTime.DirectParentUnit

open private parent_entry_mask_count from DesignPIR.Lib.TreeServers.ParentUnitOracle

set_option autoImplicit false

/-- The final oracle receives a split mask and the original packed query. The
selector provider returns the base of its coefficient row in `row`. -/
structure DirectFinalEntryOracleRegs (r : ℕ) where
  slots : DirectEntryOracleRegs r
  width : Fin r
  cap : Fin r
  row : Fin r
  query : Fin r
  length : Fin r
  guardBank : Fin 11 → Fin r
  lookupBank : Fin 12 → Fin r

/-- A register available to the invariant across the mask guard and packed lookup. -/
structure DirectFinalEntryOracleRegs.Fixed {r : ℕ} (regs : DirectFinalEntryOracleRegs r)
    (k : Fin r) : Prop where
  maskLow : k ≠ regs.slots.maskLow
  maskHigh : k ≠ regs.slots.maskHigh
  result : k ≠ regs.slots.result
  guard : ∀ i, regs.guardBank i ≠ k
  lookup : ∀ i, regs.lookupBank i ≠ k

private def directFinalEntryOracleAfterGuard {r : ℕ} (regs : DirectFinalEntryOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard r :=
  .branch (.lt (regs.guardBank 5) (regs.guardBank 2)) (.op (.const regs.slots.result 0))
    (.seq provider
      (selectorPackedRowLookupCode regs.lookupBank regs.row regs.query regs.length regs.slots.result))

/-- Check the dictionary cap at the runtime width. A member uses the provider's
coefficient row and takes its dot product with the original packed query. -/
def directFinalEntryOracleCode {r : ℕ} (regs : DirectFinalEntryOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.copy (regs.guardBank 0) regs.slots.maskLow)) <|
  .seq (.op (.copy (regs.guardBank 1) regs.slots.maskHigh)) <|
  .seq (parentWideMaskCountRuntimeCode regs.guardBank regs.width regs.cap)
    (directFinalEntryOracleAfterGuard regs provider)

/-- The cardinality check depends on logical width and the dot product on query length. -/
def directFinalEntryOracleTime (j N providerCost : ℕ) : ℕ :=
  providerCost + 10 * lagrangeWidth j + 15 * N + 21

open Classical in
/-- Implement the masked table at the typed completed record. The selector
provider supplies exact coefficients on dictionary members and the adapter frames
all memory outside the provider's declared interval. -/
theorem direct_final_entry_oracle_specBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e k j r W L N cap providerCost oracleBase oracleWords stack stackWords queryBase : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (κ : I)
    (coord : MaskCoordinate X e k ≃ Fin N) (packed : Bits N)
    (z : Fin (lagrangeWidth j) → Alphabet)
    (regs : DirectFinalEntryOracleRegs r) (provider : Code Basis.standard r) (ready : Data r → Prop)
    (input : Finset (Fin (lagrangeWidth j)) → (Fin (lagrangeWidth j) → Alphabet) → Data r → Prop)
    (hGuardBank : regs.guardBank.Injective) (hLookupBank : regs.lookupBank.Injective)
    (hMask : regs.slots.maskLow ≠ regs.slots.maskHigh)
    (hGuardLow : ∀ i, regs.guardBank i ≠ regs.slots.maskLow)
    (hGuardHigh : ∀ i, regs.guardBank i ≠ regs.slots.maskHigh)
    (hWidth : regs.Fixed regs.width) (hCap : regs.Fixed regs.cap)
    (hLookupQuery : ∀ i, regs.lookupBank i ≠ regs.query)
    (hLookupLength : ∀ i, regs.lookupBank i ≠ regs.length)
    (hLogicalWidth : lagrangeWidth j ≤ 2 * W)
    (hQueryFit : Fits W (queryBase + (pack W packed).length))
    (hQueryBound : queryBase + (pack W packed).length ≤ L)
    (hStageRegs : ∀ x, ready x →
      x.regs regs.width = lagrangeWidth j ∧ x.regs regs.cap = lagrangeQueryCap j)
    (hQuery : ∀ x, ready x →
      x.regs regs.query = queryBase ∧ x.regs regs.length = N ∧
        Block.HoldsList queryBase (pack W packed) x.mem)
    (hReadyScratch : ∀ x y, ready x → y.mem = x.mem →
      (∀ i, regs.Fixed i → y.regs i = x.regs i) → ready y)
    (hReadyStore : ∀ (x : Data r) {p v : ℕ}, ready x → stack ≤ p → p < stack + stackWords →
      Fits W v → ready (x.write p v))
    (hProviderInput : ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth j))),
      u ∈ lagrangeQueryDictionary j → ready x →
      x.regs regs.slots.maskLow = entryMask u % 2 ^ W →
      x.regs regs.slots.maskHigh = entryMask u / 2 ^ W → input u z x)
    (hProviderReady : ∀ (u : Finset (Fin (lagrangeWidth j))) x y,
      u ∈ lagrangeQueryDictionary j → ready x → input u z x →
      ExecBounded W L provider x y providerCost → FrameWords x y oracleBase oracleWords → ready y)
    (hProvider : DirectWeightStageProvider (W := W) (L := L) (cost := providerCost)
      (base := oracleBase) (span := oracleWords) task hD diamond κ coord regs.row provider ready input) :
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => packed (coord s))
    DirectEntryOracleSpecBounded W L cap (directFinalEntryOracleTime j N providerCost)
      oracleBase oracleWords stack stackWords (directFinalEntryOracleCode regs provider) regs.slots
      (EntryVector.ofBinary (tableRead Y z)) ready := by
  constructor
  · intro x u hxReady _
    let lo := entryMask u % 2 ^ W
    let hi := entryMask u / 2 ^ W
    let before := (x.set regs.slots.maskLow lo).set regs.slots.maskHigh hi
    let low := before.set (regs.guardBank 0) lo
    let start := low.set (regs.guardBank 1) hi
    have hBeforeLow : before.regs regs.slots.maskLow = lo :=
      (Data.set_regs_of_ne hMask _).trans (Data.set_regs_self ..)
    have hBeforeHigh : before.regs regs.slots.maskHigh = hi := Data.set_regs_self ..
    have hCopyLow : ExecBounded (B := Basis.standard) W L
        (.op (.copy (regs.guardBank 0) regs.slots.maskLow)) before low 1 := by
      simpa only [low, ← hBeforeLow] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := before)
          (d := regs.guardBank 0) (s := regs.slots.maskLow))
    have hLowHigh : low.regs regs.slots.maskHigh = hi :=
      (Data.set_regs_of_ne (hGuardHigh 0).symm _).trans hBeforeHigh
    have hCopyHigh : ExecBounded (B := Basis.standard) W L
        (.op (.copy (regs.guardBank 1) regs.slots.maskHigh)) low start 1 := by
      simpa only [start, ← hLowHigh] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := low)
          (d := regs.guardBank 1) (s := regs.slots.maskHigh))
    have hStartOutside (i : Fin r) (hi' : ∀ k, regs.guardBank k ≠ i) :
        start.regs i = before.regs i :=
      (Data.set_regs_of_ne (hi' 1).symm _).trans (Data.set_regs_of_ne (hi' 0).symm _)
    have hStartFixed (i : Fin r) (hi' : regs.Fixed i) : start.regs i = x.regs i :=
      (hStartOutside i hi'.guard).trans ((Data.set_regs_of_ne hi'.maskHigh _).trans
        (Data.set_regs_of_ne hi'.maskLow _))
    obtain ⟨hW, hWidthFit, hCapFit⟩ := parent_wide_guard_fits hLogicalWidth
    have hLoFit : Fits W lo := Nat.mod_lt _ (Nat.two_pow_pos W)
    have hHiFit : Fits W hi := by
      change entryMask u / 2 ^ W < 2 ^ W
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).2
      rw [← pow_add, ← two_mul]
      exact TwoServers.entry_mask_fits hLogicalWidth u
    have hStartLow : start.regs (regs.guardBank 0) = lo :=
      (Data.set_regs_of_ne (fun h => (by decide : (0 : Fin 11) ≠ 1) (hGuardBank h)) _).trans
        (Data.set_regs_self ..)
    obtain ⟨g, ⟨n, hn, hg⟩, ⟨hgCount, hgCap, hgMem⟩, hgRegs⟩ :=
      TreeMain.execBounded_rename_post (x := start) hGuardBank
        (parent_wide_mask_count_execBounded (L := L) (x := start.comap regs.guardBank)
          hW hStartLow (Data.set_regs_self ..) hLoFit hHiFit hWidthFit hCapFit)
    obtain ⟨hw, hk⟩ := hStageRegs x hxReady
    have hgRun : ExecBounded W L (parentWideMaskCountRuntimeCode regs.guardBank regs.width regs.cap)
        start g (10 * lagrangeWidth j + 8) :=
      ⟨n, hn, parent_wide_mask_count_runtime_replay hg
        ((hStartFixed _ hWidth).trans hw) ((hStartFixed _ hCap).trans hk) (hCap.guard 4)⟩
    have hgReady : ready g := hReadyScratch x g hxReady hgMem
      (fun i hi' => (hgRegs i hi'.guard).trans (hStartFixed i hi'))
    have hgLow : g.regs regs.slots.maskLow = lo :=
      (hgRegs _ hGuardLow).trans ((hStartOutside _ hGuardLow).trans hBeforeLow)
    have hgHigh : g.regs regs.slots.maskHigh = hi :=
      (hgRegs _ hGuardHigh).trans ((hStartOutside _ hGuardHigh).trans hBeforeHigh)
    change g.regs (regs.guardBank 2) = sharedRank (twoWordValue W lo hi) (lagrangeWidth j) at hgCount
    change g.regs (regs.guardBank 5) = lagrangeQueryCap j at hgCap
    have hTest : (Cond.lt (regs.guardBank 5) (regs.guardBank 2)).Holds g ↔ lagrangeQueryCap j < u.card := by
      rw [Cond.holds_lt, hgCap, hgCount, twoWordValue_split W (entryMask u), parent_entry_mask_count]
    have hBranch : ∃ y, ExecBounded W L (directFinalEntryOracleAfterGuard regs provider) g y
        (providerCost + 15 * N + 11) ∧
        y.regs regs.slots.result = stageWord j (EntryVector.ofBinary (tableRead
          (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => packed (coord s))) z) u) ∧
        ready y ∧ FrameWords g y oracleBase oracleWords := by
      by_cases hOut : lagrangeQueryCap j < u.card
      · let y := g.set regs.slots.result 0
        have hy : ExecBounded (B := Basis.standard) W L (.op (.const regs.slots.result 0)) g y 1 :=
          ExecBounded.const (fits_zero W)
        have hu : u ∉ lagrangeQueryDictionary j := fun h => hOut.not_ge (mem_filter.mp h).2
        refine ⟨y, (hy.branch_pos (hTest.mpr hOut)).mono (by omega), ?_,
          hReadyScratch g y hgReady rfl (fun i hi' => Data.set_regs_of_ne hi'.result _), fun _ _ => rfl⟩
        rw [show y.regs regs.slots.result = 0 from Data.set_regs_self .., EntryVector.ofBinary,
          stage_word_algebra_map_bit, tableRead, dite_eq_right hu, ZMod.val_zero]
      · have hu : u ∈ lagrangeQueryDictionary j :=
          mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_gt hOut⟩
        let c : TableCoordinate Alphabet (lagrangeQueryDictionary j) := ⟨⟨u, hu⟩, fun p => z p⟩
        have hgInput := hProviderInput g u hu hgReady hgLow hgHigh
        obtain ⟨a, ha, haFrame, haFit, haBound, haRow, _⟩ := hProvider g u hu z hgReady hgInput
        have haReady := hProviderReady u g a hu hgReady hgInput ha haFrame
        obtain ⟨haBase, haLen, haQuery⟩ := hQuery a haReady
        obtain ⟨y, hy, hyValue, hyMem, hyKeep⟩ :=
          selector_packed_row_lookup_execBounded regs.lookupBank hLookupBank regs.row regs.query
            regs.length regs.slots.result hLookupQuery hLookupLength
            (maskedTableCoefficientRow task hD diamond κ coord c) packed hW haLen haFit haBound
            (haBase.symm ▸ hQueryFit) (haBase.symm ▸ hQueryBound) haRow (haBase.symm ▸ haQuery)
        refine ⟨y, (ha.seq hy).branch_neg (fun h => hOut (hTest.mp h)), ?_,
          hReadyScratch a y haReady hyMem (fun i hi' => hyKeep i hi'.result hi'.lookup), ?_⟩
        · rw [hyValue, EntryVector.ofBinary, stage_word_algebra_map_bit,
            tableRead, dite_eq_left hu, maskedTable_eq_coefficient_dot task hD diamond κ coord c packed]
        · intro p hp
          exact (congrFun hyMem p).trans (haFrame p hp)
    obtain ⟨y, hy, hyValue, hyReady, hyFrame⟩ := hBranch
    refine ⟨y, (hCopyLow.seq (hCopyHigh.seq (hgRun.seq hy))).mono ?_, hyValue, hyReady, ?_⟩
    · unfold directFinalEntryOracleTime
      omega
    · intro p hp
      exact (hyFrame p hp).trans (congrFun hgMem p)
  · intro x p v hx hp hlo hf
    exact hReadyStore x hx hp hlo hf

end DesignPIR.Lib.RTreeTime
