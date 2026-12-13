import DesignPIR.Lib.TreeServers.ParentUnitOracle

/-! Evaluate an interpreter entry against the final packed query and a computed coefficient row. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit SummariesAlt Tables TreeClient

set_option autoImplicit false

/-- Inputs for the final entry oracle. The provider returns the coefficient row base
in `row`. The query base and logical length refer to the original packed query. -/
structure FinalPackedEntryOracleRegs (r : ℕ) where
  slots : EntryOracleRegs r
  record : Fin r
  width : Fin r
  cap : Fin r
  row : Fin r
  query : Fin r
  length : Fin r
  guardBank : Fin 7 → Fin r
  lookupBank : Fin 12 → Fin r

/-- A register outside the mask input, result, and both adapter banks. -/
structure FinalPackedEntryOracleRegs.Fixed {r : ℕ} (regs : FinalPackedEntryOracleRegs r)
    (k : Fin r) : Prop where
  mask : k ≠ regs.slots.mask
  result : k ≠ regs.slots.result
  guard : ∀ i, regs.guardBank i ≠ k
  lookup : ∀ i, regs.lookupBank i ≠ k

/-- Skip the row provider for masks outside the parent dictionary. For a dictionary
member, evaluate the provider's exact row on the packed query. -/
def finalPackedEntryOracleCode {r : ℕ} (regs : FinalPackedEntryOracleRegs r)
    (provider : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.copy (regs.guardBank 0) regs.slots.mask)) <|
  .seq (entryOracleRuntimeMaskCountCode regs.guardBank regs.width regs.cap) <|
  .branch (.lt (regs.guardBank 6) (regs.guardBank 2)) (.op (.const regs.slots.result 0))
    (.seq provider
      (selectorPackedRowLookupCode regs.lookupBank regs.row regs.query regs.length regs.slots.result))

/-- Instruction bound including the runtime dictionary check and the packed dot product. -/
def finalPackedEntryOracleTime (j N providerCost : ℕ) : ℕ :=
  providerCost + 6 * lagrangeWidth j + 15 * N + 19

open Classical in
/-- A bounded exact-row provider and the original packed query implement the entries
of the masked table at the completed record. The interpreter can reuse the invariant
between entries and retains its memory outside the provider's workspace. -/
theorem final_packed_entry_oracle_specBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e j top r m W L N cap providerCost oracleBase oracleWords stack stackWords queryBase : ℕ}
    (hStage : top = j) (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (κ : I)
    (coord : SelectorTarget X e j ≃ Fin N) (packed : Bits N)
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin (lagrangeWidth j) → Alphabet)
    (regs : FinalPackedEntryOracleRegs r) (provider : Code Basis.standard r) (ready : Data r → Prop)
    (hGuardBank : regs.guardBank.Injective) (hLookupBank : regs.lookupBank.Injective)
    (hGuardMask : ∀ k, regs.guardBank k ≠ regs.slots.mask)
    (hWidth : regs.Fixed regs.width) (hCap : regs.Fixed regs.cap) (hRecord : regs.Fixed regs.record)
    (hLookupQuery : ∀ k, regs.lookupBank k ≠ regs.query)
    (hLookupLength : ∀ k, regs.lookupBank k ≠ regs.length)
    (hProviderRecord : provider.Preserves regs.record) (hW : lagrangeWidth j ≤ W)
    (hQueryFit : Fits W (queryBase + (pack W packed).length))
    (hQueryBound : queryBase + (pack W packed).length ≤ L)
    (hStageRegs : ∀ x : Data r, ready x →
      x.regs regs.width = lagrangeWidth j ∧ x.regs regs.cap = lagrangeQueryCap j)
    (hQuery : ∀ x : Data r, ready x →
      x.regs regs.query = queryBase ∧ x.regs regs.length = N ∧
        Block.HoldsList queryBase (pack W packed) x.mem)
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
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => packed (coord s))
    let values := cast (congrArg StageEntries hStage.symm) (EntryVector.ofBinary (tableRead Y z))
    EntryOracleSpecBounded W L cap (finalPackedEntryOracleTime j N providerCost)
      oracleBase oracleWords stack stackWords (finalPackedEntryOracleCode regs provider) regs.slots values
      (fun x => x.regs regs.record = (recordCode letter z).val ∧ ready x) := by
  subst top
  constructor
  · intro x u hx _
    obtain ⟨hxRecord, hxReady⟩ := hx
    let input := x.set regs.slots.mask (entryMask u)
    let start := input.set (regs.guardBank 0) (entryMask u)
    have hCopy : ExecBounded (B := Basis.standard) W L
        (.op (.copy (regs.guardBank 0) regs.slots.mask)) input start 1 := by
      simpa only [input, start, Data.set_regs_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := input)
          (d := regs.guardBank 0) (s := regs.slots.mask))
    have hStartKeep (k : Fin r) (hk : regs.Fixed k) : start.regs k = x.regs k :=
      (Data.set_regs_of_ne (hk.guard 0).symm _).trans (Data.set_regs_of_ne hk.mask _)
    obtain ⟨hw, hk⟩ := hStageRegs x hxReady
    obtain ⟨g, hg, hgCount, hgCap, hgMem, hgOuter⟩ :=
      entry_oracle_runtime_mask_count_execBounded (L := L) (x := start) regs.guardBank regs.width
        regs.cap u hGuardBank hCap.guard (Data.set_regs_self ..)
        ((hStartKeep _ hWidth).trans hw) ((hStartKeep _ hCap).trans hk) hW
    have hgKeep (k : Fin r) (hk : regs.Fixed k) : g.regs k = x.regs k :=
      (hgOuter k hk.guard).trans (hStartKeep k hk)
    have hgReady := hReadyScratch x g hxReady hgMem hgKeep
    have hgMask : g.regs regs.slots.mask = entryMask u :=
      (hgOuter _ hGuardMask).trans ((Data.set_regs_of_ne (hGuardMask 0).symm _).trans (Data.set_regs_self ..))
    have hTest : (Cond.lt (regs.guardBank 6) (regs.guardBank 2)).Holds g ↔ lagrangeQueryCap j < u.card := by
      rw [Cond.holds_lt, hgCap, hgCount]
    let lookup := selectorPackedRowLookupCode regs.lookupBank regs.row regs.query regs.length regs.slots.result
    let branch : Code Basis.standard r := .branch (.lt (regs.guardBank 6) (regs.guardBank 2))
      (.op (.const regs.slots.result 0)) (.seq provider lookup)
    have hBranch : ∃ y, ExecBounded W L branch g y (providerCost + 15 * N + 11) ∧
        y.regs regs.slots.result = stageWord j (EntryVector.ofBinary (tableRead
          (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (fun s => packed (coord s))) z) u) ∧
        (y.regs regs.record = (recordCode letter z).val ∧ ready y) ∧ FrameWords g y oracleBase oracleWords := by
      by_cases hOut : lagrangeQueryCap j < u.card
      · let y := g.set regs.slots.result 0
        have hy : ExecBounded (B := Basis.standard) W L (.op (.const regs.slots.result 0)) g y 1 :=
          ExecBounded.const (fits_zero W)
        have hNotMem : u ∉ lagrangeQueryDictionary j := fun hu => hOut.not_ge (mem_filter.mp hu).2
        have hKeep (k : Fin r) (hk : regs.Fixed k) : y.regs k = g.regs k :=
          Data.set_regs_of_ne hk.result _
        refine ⟨y, (hy.branch_pos (hTest.mpr hOut)).mono (by omega), ?_,
          ⟨(hKeep _ hRecord).trans ((hgKeep _ hRecord).trans hxRecord),
            hReadyScratch g y hgReady rfl hKeep⟩, fun _ _ => rfl⟩
        rw [show y.regs regs.slots.result = 0 from Data.set_regs_self .., EntryVector.ofBinary,
          stage_word_algebra_map_bit, tableRead, dite_eq_right hNotMem, ZMod.val_zero]
      · have hu : u ∈ lagrangeQueryDictionary j :=
          mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_gt hOut⟩
        let c : TableCoordinate Alphabet (lagrangeQueryDictionary j) := ⟨⟨u, hu⟩, fun p => z p⟩
        obtain ⟨a, ha, haReady, haFrame, haFit, haBound, haRow⟩ :=
          hProvider g u hu hgReady hgMask ((hgKeep _ hRecord).trans hxRecord)
        have haRecord := (ha.regs_eq hProviderRecord).trans ((hgKeep _ hRecord).trans hxRecord)
        obtain ⟨haBase, haLen, haQuery⟩ := hQuery a haReady
        have hWPos : 0 < W := (show 0 < lagrangeWidth j by
          unfold lagrangeWidth
          have := Nat.one_lt_two_pow (n := j + 1) (by omega)
          omega).trans_le hW
        obtain ⟨y, hy, hyValue, hyMem, hyKeep⟩ :=
          selector_packed_row_lookup_execBounded regs.lookupBank hLookupBank regs.row regs.query regs.length
            regs.slots.result hLookupQuery hLookupLength (maskedTableCoefficientRow task hD diamond κ coord c)
            packed hWPos haLen haFit haBound (haBase.symm ▸ hQueryFit)
            (haBase.symm ▸ hQueryBound) haRow (haBase.symm ▸ haQuery)
        refine ⟨y, (ha.seq hy).branch_neg (fun h => hOut (hTest.mp h)), ?_,
          ⟨(hyKeep _ hRecord.result hRecord.lookup).trans haRecord,
            hReadyScratch a y haReady hyMem (fun k hk => hyKeep k hk.result hk.lookup)⟩, ?_⟩
        · rw [hyValue, EntryVector.ofBinary, stage_word_algebra_map_bit,
            tableRead, dite_eq_left hu, maskedTable_eq_coefficient_dot task hD diamond κ coord c packed]
        · intro p hp
          exact (congrFun hyMem p).trans (haFrame p hp)
    obtain ⟨y, hy, hyValue, hyReady, hyFrame⟩ := hBranch
    refine ⟨y, (hCopy.seq (hg.seq hy)).mono ?_, hyValue, hyReady, ?_⟩
    · unfold finalPackedEntryOracleTime
      omega
    · intro p hp
      exact (hyFrame p hp).trans (congrFun hgMem p)
  · intro x p v hx hp hlo hf
    exact ⟨hx.1, hReadyStore x hx.2 hp hlo hf⟩

end DesignPIR.Lib.TreeServers
