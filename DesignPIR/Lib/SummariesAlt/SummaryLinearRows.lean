import DesignPIR.Lib.SummariesAlt.EntryInterpreterBounded
import DesignPIR.Lib.SummariesAlt.MaskedTableOracle
import DesignPIR.Lib.SummariesAlt.SelectorRowWriter

/-! Write the field coefficient row of one terminal summary entry. -/

namespace DesignPIR.Lib.SummariesAlt

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Summaries DesignPIR.Lib.Tables Finset RamKit

section Coefficients

variable {Y : Type} [DecidableEq Y] {N jStar : ℕ}

/-- The cap-one dictionary has exactly the empty set and one row per target bit. -/
theorem selector_linear_length (N : ℕ) : TreeClient.maskLength N 1 = N + 1 := by
  cases N with
  | zero => simp [TreeClient.maskLength]
  | succ n => simp [TreeClient.maskLength, Finset.sum_range_succ, Nat.add_comm]

omit [DecidableEq Y] in
private theorem selector_dictionary_cases (coord : Y ≃ Fin N) (t : Fin (TreeClient.maskLength N 1)) :
    selectorDictionary coord 1 t = ∅ ∨ ∃ y, selectorDictionary coord 1 t = {y} := by
  have h := ((selectorOrdinal coord 1).symm t).property
  have hs : (selectorDictionary coord 1 t).card ≤ 1 := by
    simpa [selectorDictionary] using h
  rcases Nat.eq_zero_or_pos (selectorDictionary coord 1 t).card with hzero | hpos
  · exact Or.inl (Finset.card_eq_zero.mp hzero)
  · exact Or.inr (Finset.card_eq_one.mp (by omega))

/-- The row entries are the frozen multilinear coefficients on the cap-one dictionary. -/
theorem selector_linear_row_eq_cubeCoeff (coord : Y ≃ Fin N)
    (form : (Y → F2) →ₗ[F2] StageField jStar) (t : Fin (TreeClient.maskLength N 1)) :
    selectorLinearRow coord form t = cubeCoeff form (selectorDictionary coord 1 t) := by
  have hzero : (ind (∅ : Finset Y) : Y → F2) = 0 := by
    funext z
    simp [ind]
  rcases selector_dictionary_cases coord t with he | ⟨y, hy⟩
  · have ht : t = selectorOrdinal coord 1 ⟨∅, by simp⟩ :=
      (selectorDictionary coord 1).injective
        (he.trans (selectorDictionary_at coord 1 ⟨∅, by simp⟩).symm)
    rw [ht, selectorLinearRow_empty, selectorDictionary_at, cubeCoeff]
    simp [hzero]
  · have ht : t = selectorOrdinal coord 1 ⟨{y}, by simp⟩ :=
      (selectorDictionary coord 1).injective
        (hy.trans (selectorDictionary_at coord 1 ⟨{y}, by simp⟩).symm)
    rw [ht, selectorLinearRow_singleton, selectorDictionary_at, cubeCoeff]
    have hsingle : ind ({y} : Finset Y) = Pi.single y (1 : F2) := by
      funext z
      by_cases hzy : z = y <;> simp [ind, hzy]
    change form (Pi.single y 1) = ∑ s ∈ (insert y ∅ : Finset Y).powerset, form (ind s)
    rw [Finset.sum_powerset_insert (by simp)]
    simp [hzero, hsingle]

end Coefficients

section Summary

variable {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar : ℕ} {labels : TruncationLabels j jStar}

omit [Fintype Alphabet] in
open Classical in
/-- On a unit target, one masked-table access reads the coefficient at that ordinal.
A position set outside the dictionary reads zero. -/
theorem masked_table_read_unit
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (κ : I)
    {N : ℕ} (coord : SelectorTarget X e j ≃ Fin N) (i : Fin N)
    (z : Fin (lagrangeWidth j) → Alphabet) (u : Finset (Fin (lagrangeWidth j))) :
    tableRead (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)) z u =
      if hu : u ∈ lagrangeQueryDictionary j then
        maskedTableCoefficientRow task hD diamond κ coord ⟨⟨u, hu⟩, fun p => z p⟩ i
      else 0 := by
  unfold tableRead
  split
  · exact maskedTable_unit_eq_coefficient task hD diamond κ coord _ i
  · rfl

open Classical in
/-- The frozen field summary at a capped terminal set is the entry plan on
the completed word whenever the active letters agree with the shared word. -/
theorem masked_selector_entry_eq_path_plan
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) (hu : u ∈ lagrangeQueryDictionary jStar)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (hs : IsSummaryLayout data S layout) (x : SelectorTarget X e j → F2) :
    let φ := (Function.Embedding.subtype fun r => r ∈ u).trans
      ((labels.path p.1).terminalEmbedding ν)
    let active := fun r : u => σ r
    maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x =
      if wordConsistent φ p.2 active then
        let z := completeWord diamond p.2 φ active
        let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ x
        (pathEntryPlan construction p.1 ν u).eval
          (cast (congrArg StageEntries construction.stage_eq.symm)
            (EntryVector.ofBinary (tableRead Y z)))
      else 0 := by
  let c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) := ⟨⟨u, hu⟩, fun r => σ r⟩
  rw [maskedSelectorEntryLinear_apply, BlockSummaryLayout.entries, dite_eq_left hu]
  apply (stageFieldBasis jStar).equivFun.injective
  funext i
  change ((stageFieldBasis jStar).equivFun
    (layout.read ((S p ν).summarize
      (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ x)) c)) i = _
  rw [BlockSummaryLayout.read, LinearEquiv.apply_symm_apply]
  rw [summary_slot_eq_pathEntryPlan hc hd diamond hs p ν c]
  split <;> simp_all [c]

/-- An out-of-dictionary terminal set reads zero from every summary. -/
theorem masked_selector_entry_of_not_mem
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) (hu : u ∉ lagrangeQueryDictionary jStar)
    (x : SelectorTarget X e j → F2) :
    maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x = 0 := by
  simp [maskedSelectorEntryLinear_apply, BlockSummaryLayout.entries, hu]

end Summary

section Runtime

/-- Slots of a unit-target callback. Its ordinal is the position of the single nonzero
target bit. The result is one encoded terminal field element. -/
structure SummaryUnitSlots (r : ℕ) where
  ordinal : Fin r
  result : Fin r

/-- The row scan uses five registers in addition to its unit-target callback. -/
def summaryUnitBank (r : ℕ) (i : Fin r) : Fin (r + 5) :=
  ⟨i.val + 5, Nat.add_lt_add_right i.isLt 5⟩

theorem summary_unit_bank_injective (r : ℕ) : Function.Injective (summaryUnitBank r) := by
  intro i k h
  apply Fin.ext
  exact Nat.add_right_cancel (congrArg Fin.val h)

private theorem summary_unit_bank_ne {r : ℕ} {a : Fin (r + 5)} (ha : a.val < 5) (i : Fin r) :
    summaryUnitBank r i ≠ a := by
  intro h
  have h' : i.val + 5 = a.val := congrArg Fin.val h
  omega

private def scanReg (r : ℕ) (i : Fin 5) : Fin (r + 5) :=
  ⟨i.val, by have := i.isLt; omega⟩

private theorem scan_reg_lt (r : ℕ) (i : Fin 5) : (scanReg r i).val < 5 := i.isLt

private theorem scan_reg_set {r : ℕ} (x : Data (r + 5)) (i j : Fin 5) (v : ℕ) :
    (x.set (scanReg r i) v).regs (scanReg r j) = if j = i then v else x.regs (scanReg r j) := by
  split
  · rename_i h
    subst j
    exact Data.set_regs_self ..
  · rename_i h
    exact Data.set_regs_of_ne (i := scanReg r i) (j := scanReg r j)
      (fun e => h (Fin.ext (congrArg (fun a : Fin (r + 5) => a.val) e))) v

private abbrev rowBase {r : ℕ} : Fin (r + 5) := scanReg r 0
private abbrev rowCount {r : ℕ} : Fin (r + 5) := scanReg r 1
private abbrev rowIndex {r : ℕ} : Fin (r + 5) := scanReg r 2
private abbrev rowOne {r : ℕ} : Fin (r + 5) := scanReg r 3
private abbrev rowNext {r : ℕ} : Fin (r + 5) := scanReg r 4

private def summaryLinearRowInit {r : ℕ} : Code Basis.standard (r + 5) :=
  ram[rowOne ← #1; rowIndex ← #0; *rowBase ← rowIndex; rowNext ← rowBase + rowOne]

private def summaryLinearRowStep {r : ℕ} (call : Code Basis.standard r)
    (slots : SummaryUnitSlots r) : Code Basis.standard (r + 5) :=
  let ordinal := summaryUnitBank r slots.ordinal
  let result := summaryUnitBank r slots.result
  ram[ordinal ← rowIndex; ⟪call.rename (summaryUnitBank r)⟫; *rowNext ← result;
    rowNext ← rowNext + rowOne; rowIndex ← rowIndex + rowOne]

/-- Registers 0 and 1 contain the output base and target count. The output holds
the zero constant coefficient followed by the singleton coefficients in target order. -/
def summaryLinearRowCode {r : ℕ} (call : Code Basis.standard r)
    (slots : SummaryUnitSlots r) : Code Basis.standard (r + 5) :=
  .seq summaryLinearRowInit (.loop (.lt rowIndex rowCount) (summaryLinearRowStep call slots))

/-- The callback computes one exact unit-target value within its private scratch
interval. Its ready state survives the successive stores into the output row. -/
structure SummaryUnitSpec {r N jStar : ℕ} (W L cost base scratch scratchWords : ℕ)
    (call : Code Basis.standard r) (slots : SummaryUnitSlots r)
    (values : Fin N → StageField jStar) (ready : Data r → Prop) : Prop where
  exec : ∀ (x : Data r) (i : Fin N), ready x →
    ∃ y, ExecBounded W L call (x.set slots.ordinal i.val) y cost ∧ ready y ∧
      y.regs slots.result = stageWord jStar (values i) ∧ FrameWords x y scratch scratchWords
  store : ∀ (x : Data r) {a v : ℕ}, ready x →
    base ≤ a → a < base + (N + 1) → Fits W v → ready (x.write a v)

/-- The coefficient row and private scratch are the only modified memory. -/
def SummaryLinearRowFrame {r : ℕ} (x y : Data r) (base N scratch scratchWords : ℕ) : Prop :=
  ∀ a, OutsideWords base (N + 1) a → OutsideWords scratch scratchWords a → y.mem a = x.mem a

/-- The time includes the initial zero, one call per unit target, and loop control. -/
def summaryLinearRowTime (N cost : ℕ) : ℕ := N * (cost + 6) + 6

private theorem linear_row_add {r W L : ℕ} {x : Data r} {d a b : Fin r} {v : ℕ}
    (hv : x.regs a + x.regs b = v) (hfit : Fits W v) :
    ExecBounded W L (.op (.bin .add d a b)) x (x.set d v) 1 := by
  have h := ExecBounded.bin (L := L) (d := d) (i := a) (j := b) (f := BinOp.add) (hv.symm ▸ hfit)
  rw [show BinOp.add.eval (x.regs a) (x.regs b) = v from hv] at h
  exact h

private theorem summary_linear_row_init_exec {r W L base N : ℕ} {x : Data (r + 5)}
    (hb : x.regs rowBase = base) (hfit : Fits W (base + (N + 1))) (hbelow : base + (N + 1) ≤ L) :
    ∃ y, ExecBounded W L summaryLinearRowInit x y 4 ∧
      y.regs rowBase = base ∧ y.regs rowCount = x.regs rowCount ∧
      y.regs rowIndex = 0 ∧ y.regs rowOne = 1 ∧ y.regs rowNext = base + 1 ∧
      y.comap (summaryUnitBank r) = (x.comap (summaryUnitBank r)).write base 0 := by
  let a := x.set rowOne 1
  let b := a.set rowIndex 0
  let c := b.write base 0
  let y := c.set rowNext (base + 1)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const rowOne 1)) x a 1 :=
    ExecBounded.const (hfit.of_le (by omega))
  have hB : ExecBounded (B := Basis.standard) W L (.op (.const rowIndex 0)) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hbBase : b.regs rowBase = base := by simp [b, a, rowBase, rowIndex, rowOne, scan_reg_set, hb]
  have hbIndex : b.regs rowIndex = 0 := Data.set_regs_self ..
  have hbBelow : b.regs rowBase < L := by rw [hbBase]; omega
  have hc : ExecBounded (B := Basis.standard) W L (.op (.store rowBase rowIndex)) b c 1 := by
    simpa only [c, hbBase, hbIndex] using (ExecBounded.store (w := W) hbBelow (s := rowIndex))
  have hy : ExecBounded W L (.op (.bin .add rowNext rowBase rowOne)) c y 1 :=
    linear_row_add (by simp [c, b, a, rowBase, rowIndex, rowOne, scan_reg_set, hb]) (hfit.of_le (by omega))
  have hbank (z : Data (r + 5)) (i : Fin 5) (v : ℕ) :
      (z.set (scanReg r i) v).comap (summaryUnitBank r) = z.comap (summaryUnitBank r) :=
    Data.comap_set_of_forall_ne _ _ _ (summary_unit_bank_ne (scan_reg_lt r i))
  refine ⟨y, ha.seq (hB.seq (hc.seq hy)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [y, c, b, a, rowBase, rowCount, rowIndex, rowOne, rowNext, scan_reg_set, hb]
  rw [hbank, show c.comap (summaryUnitBank r) = (b.comap (summaryUnitBank r)).write base 0 from rfl]
  rw [show b = a.set rowIndex 0 from rfl, hbank, show a = x.set rowOne 1 from rfl, hbank]

private theorem summary_linear_row_step_exec {r W L base N jStar cost scratch scratchWords : ℕ}
    {x : Data (r + 5)} {call : Code Basis.standard r} {slots : SummaryUnitSlots r}
    {values : Fin N → StageField jStar} {ready : Data r → Prop}
    (h : SummaryUnitSpec W L cost base scratch scratchWords call slots values ready)
    (hW : stageFieldDegree jStar ≤ W) (hfit : Fits W (base + (N + 1))) (hbelow : base + (N + 1) ≤ L)
    (i : Fin N) (hx : ready (x.comap (summaryUnitBank r)))
    (hindex : x.regs rowIndex = i.val) (hone : x.regs rowOne = 1)
    (hnext : x.regs rowNext = base + 1 + i.val) :
    ∃ z y, ExecBounded W L (summaryLinearRowStep call slots) x y (cost + 4) ∧
      FrameWords x z scratch scratchWords ∧
      y.mem = (z.write (base + 1 + i.val) (stageWord jStar (values i))).mem ∧
      ready (y.comap (summaryUnitBank r)) ∧ y.regs rowIndex = i.val + 1 ∧
      y.regs rowNext = base + 1 + (i.val + 1) ∧ y.regs rowOne = 1 ∧
      y.regs rowBase = x.regs rowBase ∧ y.regs rowCount = x.regs rowCount := by
  let bank := summaryUnitBank r
  let a := x.set (bank slots.ordinal) i.val
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy (bank slots.ordinal) rowIndex)) x a 1 := by
    simpa only [a, hindex] using (ExecBounded.copy (w := W) (L := L) (d := bank slots.ordinal) (s := rowIndex) (x := x))
  have hcall : ∃ y, ExecBounded W L call (a.comap bank) y cost ∧ ready y ∧
      y.regs slots.result = stageWord jStar (values i) ∧ FrameWords (x.comap bank) y scratch scratchWords := by
    rw [show a.comap bank = (x.comap bank).set slots.ordinal i.val from
      Data.comap_set (summary_unit_bank_injective r) x slots.ordinal _]
    exact h.exec _ i hx
  obtain ⟨z, hz, ⟨hzReady, hzResult, hzFrame⟩, hzRegs⟩ :=
    TreeMain.execBounded_rename_post (summary_unit_bank_injective r) hcall
  have hkeep (k : Fin (r + 5)) (hk : k.val < 5) : z.regs k = x.regs k :=
    (hzRegs k (summary_unit_bank_ne hk)).trans
      (Data.set_regs_of_ne (Ne.symm (summary_unit_bank_ne hk _)) _)
  have hzNext := (hkeep rowNext (scan_reg_lt r 4)).trans hnext
  have hzIndex := (hkeep rowIndex (scan_reg_lt r 2)).trans hindex
  have hzOne := (hkeep rowOne (scan_reg_lt r 3)).trans hone
  have hzResult' : z.regs (bank slots.result) = stageWord jStar (values i) := hzResult
  have hi := i.isLt
  let b := z.write (base + 1 + i.val) (stageWord jStar (values i))
  let c := b.set rowNext (base + 1 + (i.val + 1))
  let y := c.set rowIndex (i.val + 1)
  have hzBelow : z.regs rowNext < L := by rw [hzNext]; omega
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store rowNext (bank slots.result))) z b 1 := by
    simpa only [b, hzNext, hzResult'] using (ExecBounded.store (w := W) hzBelow (s := bank slots.result))
  have hc : ExecBounded W L (.op (.bin .add rowNext rowNext rowOne)) b c 1 :=
    linear_row_add (by wram_simp [b, hzNext, hzOne, Nat.add_assoc]) (hfit.of_le (by omega))
  have hy : ExecBounded W L (.op (.bin .add rowIndex rowIndex rowOne)) c y 1 :=
    linear_row_add (by simp [c, b, rowNext, rowIndex, rowOne, scan_reg_set, hzIndex, hzOne]) (hfit.of_le (by omega))
  refine ⟨z, y, (ha.seq (hz.seq (hb.seq (hc.seq hy)))).mono (by omega), hzFrame, rfl, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [show y = c.set rowIndex (i.val + 1) from rfl,
      Data.comap_set_of_forall_ne _ _ _ (summary_unit_bank_ne (scan_reg_lt r 2)),
      show c = b.set rowNext (base + 1 + (i.val + 1)) from rfl,
      Data.comap_set_of_forall_ne _ _ _ (summary_unit_bank_ne (scan_reg_lt r 4))]
    exact h.store _ hzReady (by omega) (by omega)
      ((stage_word_lt _ _).trans_le (Nat.pow_le_pow_right two_pos hW))
  · exact Data.set_regs_self ..
  · simp [y, c, rowNext, rowIndex, scan_reg_set]
  · simp [y, c, b, rowNext, rowIndex, rowOne, scan_reg_set, hzOne]
  · exact (by simp [y, c, b, rowNext, rowIndex, rowBase, scan_reg_set] :
      y.regs rowBase = z.regs rowBase).trans (hkeep _ (scan_reg_lt r 0))
  · exact (by simp [y, c, b, rowNext, rowIndex, rowCount, scan_reg_set] :
      y.regs rowCount = z.regs rowCount).trans (hkeep _ (scan_reg_lt r 1))

/-- Evaluate every target in ordinal order and write the corresponding field coefficient. -/
theorem summary_linear_row_code_exec {Y : Type} [DecidableEq Y]
    {r W L base N jStar cost scratch scratchWords : ℕ}
    {x : Data (r + 5)} {call : Code Basis.standard r} {slots : SummaryUnitSlots r}
    (coord : Y ≃ Fin N) (form : (Y → F2) →ₗ[F2] StageField jStar) {ready : Data r → Prop}
    (h : SummaryUnitSpec W L cost base scratch scratchWords call slots
      (fun i => form (Pi.single (coord.symm i) 1)) ready)
    (hW : stageFieldDegree jStar ≤ W) (hfit : Fits W (base + (N + 1))) (hbelow : base + (N + 1) ≤ L)
    (hsep : DisjointWords scratch scratchWords base (N + 1))
    (hbase : x.regs rowBase = base) (hcount : x.regs rowCount = N)
    (hx : ready (x.comap (summaryUnitBank r))) :
    ∃ y, ExecBounded W L (summaryLinearRowCode call slots) x y (summaryLinearRowTime N cost) ∧
      (∀ t : Fin (TreeClient.maskLength N 1), y.mem (base + t.val) =
        stageWord jStar (cubeCoeff form (selectorDictionary coord 1 t))) ∧
      SummaryLinearRowFrame x y base N scratch scratchWords ∧ ready (y.comap (summaryUnitBank r)) ∧
      y.regs rowBase = base ∧ y.regs rowCount = N := by
  obtain ⟨a, ha, haBase, haCount, haIndex, haOne, haNext, haBank⟩ :=
    summary_linear_row_init_exec (N := N) hbase hfit hbelow
  let P (k : ℕ) (z : Data (r + 5)) :=
    ready (z.comap (summaryUnitBank r)) ∧ z.regs rowBase = base ∧ z.regs rowCount = N ∧
      z.regs rowOne = 1 ∧ z.regs rowNext = base + 1 + k ∧ z.mem base = 0 ∧
      (∀ i : Fin N, i.val < k →
        z.mem (base + 1 + i.val) = stageWord jStar (form (Pi.single (coord.symm i) 1))) ∧
      SummaryLinearRowFrame x z base N scratch scratchWords
  have haMem : a.mem = (x.write base 0).mem := congrArg (fun z : Data r => z.mem) haBank
  have hinit : P (a.regs rowIndex) a := by
    refine ⟨?_, haBase, haCount.trans hcount, haOne, ?_, ?_, ?_, ?_⟩
    · rw [haBank]
      exact h.store _ hx le_rfl (by omega) (fits_zero W)
    · simpa only [haIndex, Nat.add_zero] using haNext
    · rw [haMem, Data.write_mem_self]
    · intro i hi
      rw [haIndex] at hi
      omega
    · intro p hp _
      have hne : p ≠ base := by
        unfold OutsideWords at hp
        omega
      rw [haMem, Data.write_mem_of_ne hne]
  have hstep (z : Data (r + 5)) (hz : P (z.regs rowIndex) z) (hi : z.regs rowIndex < N) :
      ∃ y, ExecBounded W L (summaryLinearRowStep call slots) z y (cost + 4) ∧
        P (z.regs rowIndex + 1) y ∧ y.regs rowIndex = z.regs rowIndex + 1 := by
    let i : Fin N := ⟨z.regs rowIndex, hi⟩
    obtain ⟨hr, hb, hn, h1, hp, hzero, hprefix, hf⟩ := hz
    obtain ⟨b, y, hy, hbMem, hyMem, hyr, hyi, hyn, hy1, hyb, hyc⟩ :=
      summary_linear_row_step_exec h hW hfit hbelow i hr rfl h1 hp
    have hrow (k : ℕ) (hk : k < N + 1) : b.mem (base + k) = z.mem (base + k) :=
      hbMem _ (outside_words_of_disjoint hsep hk)
    refine ⟨y, hy, ⟨hyr, hyb.trans hb, hyc.trans hn, hy1, hyn, ?_, ?_, ?_⟩, hyi⟩
    · have hne : base ≠ base + 1 + i.val := by omega
      rw [hyMem, Data.write_mem_of_ne hne, show b.mem base = z.mem base from hrow 0 (by omega), hzero]
    · intro k hk
      by_cases he : k = i
      · subst k
        rw [hyMem, Data.write_mem_self]
      · have hne : k.val ≠ i.val := fun h' => he (Fin.ext h')
        have hlt : k.val < z.regs rowIndex := by
          change k.val < i.val
          change k.val < i.val + 1 at hk
          omega
        have haddr : base + 1 + k.val ≠ base + 1 + i.val := by omega
        rw [hyMem, Data.write_mem_of_ne haddr, Nat.add_assoc base 1, hrow (1 + k.val) (by have := k.isLt; omega),
          ← Nat.add_assoc base 1, hprefix k hlt]
    · intro p hp hps
      have hk := i.isLt
      have hne : p ≠ base + 1 + i.val := by unfold OutsideWords at hp; omega
      rw [hyMem, Data.write_mem_of_ne hne, hbMem p hps, hf p hp hps]
  obtain ⟨y, hy, hyr, _⟩ := TreeMain.execBounded_loop_count P (fun _ hz => hz.2.2.1) hstep
    (x := a) (by rw [haIndex]; omega) hinit
  obtain ⟨hready, hyb, hyc, _, _, hzero, hyRow, hyFrame⟩ := hyr
  have htime : 4 + ((N - a.regs rowIndex) * (cost + 4 + 2) + 2) = summaryLinearRowTime N cost := by
    rw [haIndex, Nat.sub_zero, summaryLinearRowTime, show cost + 4 + 2 = cost + 6 by omega]
    omega
  refine ⟨y, htime ▸ ha.seq hy, ?_, hyFrame, hready, hyb, hyc⟩
  intro t
  rw [← selector_linear_row_eq_cubeCoeff]
  rcases selector_dictionary_cases coord t with h0 | ⟨u, h1⟩
  · have ht : t = selectorOrdinal coord 1 ⟨∅, by simp⟩ :=
      (selectorDictionary coord 1).injective
        (h0.trans (selectorDictionary_at coord 1 ⟨∅, by simp⟩).symm)
    simpa only [ht, selectorOrdinal_empty_val, Nat.add_zero, selectorLinearRow_empty, stage_word_zero] using hzero
  · have ht : t = selectorOrdinal coord 1 ⟨{u}, by simp⟩ :=
      (selectorDictionary coord 1).injective
        (h1.trans (selectorDictionary_at coord 1 ⟨{u}, by simp⟩).symm)
    rw [ht, selectorOrdinal_singleton_val,
      show base + ((coord u).val + 1) = base + 1 + (coord u).val by omega,
      hyRow (coord u) (coord u).isLt, Equiv.symm_apply_apply, selectorLinearRow_singleton]

end Runtime

section Interpreter

/-- The interpreter sees the unit-target ordinal in the indicated oracle register. -/
def summaryUnitPathSlots {r : ℕ} (ordinal : Fin r) : SummaryUnitSlots (r + 32) :=
  ⟨entryOracleBank r ordinal, EntryRegs.result⟩

/-- Restart a reusable path entry stream at its saved start address, then evaluate it. -/
def summaryUnitPathCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : EntryOracleRegs r) (savedPc : Fin r) : Code Basis.standard (r + 32) :=
  .seq (.op (.copy EntryRegs.cursor (entryOracleBank r savedPc))) (entryInterpreterCode oracle slots)

/-- Per-target cost for a compiled path, including one stream-pointer reset. -/
def summaryUnitPathTime (j jStar cost : ℕ) : ℕ :=
  let top := jStar + (j - jStar)
  let branch := (j - jStar) + loweringCount jStar (j - jStar)
  let calls := (2 * top) ^ (top ^ 2 / 2)
  (branch + 1) * calls * entryInstructionCost top + calls * cost + 7

private theorem summary_unit_path_input_bank {r : ℕ} (savedPc : Fin r) (x : Data (r + 32)) :
    (x.set EntryRegs.cursor (x.regs (entryOracleBank r savedPc))).comap (entryOracleBank r) =
      x.comap (entryOracleBank r) := by
  apply Data.comap_set_of_forall_ne
  intro i h
  have he : 32 + i.val = 0 := congrArg (fun a : Fin (r + 32) => a.val) h
  omega

open Classical in
/-- A runnable path interpreter returns the frozen unit-target entry for the completed
word. The oracle supplies the top-stage masked-table values for that same unit target.
The prepared stream and stack lie below the address frontier. -/
theorem summary_unit_path_code_exec
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar r W L cost oracleBase oracleWords stack stackWords pc N : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) (hu : u ∈ lagrangeQueryDictionary jStar)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (hs : IsSummaryLayout data S layout) (coord : SelectorTarget X e j ≃ Fin N) (i : Fin N)
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r}
    (ordinal savedPc : Fin r) {invariant : Data r → Prop} {x : Data (r + 32)}
    (hword : wordConsistent (fun a : u => (labels.path p.1).terminalEmbedding ν a) p.2
      (fun a : u => σ a))
    (hjStar : 1 ≤ jStar) (hW : stageFieldDegree (jStar + (j - jStar)) < W)
    (hsize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hpc : x.regs (entryOracleBank r savedPc) = pc) (hstack : x.regs EntryRegs.stackBase = stack)
    (hstackFit : Fits W (stack + stackWords)) (hstackBelow : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hordinal : x.regs (summaryUnitPathSlots ordinal).ordinal = i.val)
    (hready : invariant (x.comap (entryOracleBank r)))
    (hstream : let stream := entryStream (pathEntryPlan construction p.1 ν u) 0
      let words := 8 * stream.length
      x.regs EntryRegs.streamEnd = pc + words ∧ Fits W (pc + words) ∧ pc + words ≤ L ∧
        DisjointWords stack stackWords pc words ∧ DisjointWords oracleBase oracleWords pc words ∧
        EntryStreamAt x pc stream)
    (horacle :
      let φ := (Function.Embedding.subtype fun q => q ∈ u).trans ((labels.path p.1).terminalEmbedding ν)
      let z := completeWord diamond p.2 φ (fun q : u => σ q)
      let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ (Pi.single (coord.symm i) 1)
      let values := cast (congrArg StageEntries construction.stage_eq.symm)
        (EntryVector.ofBinary (tableRead Y z))
      EntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost oracleBase oracleWords
        stack stackWords oracle slots values (fun a => a.regs ordinal = i.val ∧ invariant a)) :
    ∃ y, ExecBounded W L (summaryUnitPathCode oracle slots savedPc) x y
        (summaryUnitPathTime j jStar cost) ∧
      y.regs (summaryUnitPathSlots ordinal).result =
        stageWord jStar (maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u (Pi.single (coord.symm i) 1)) ∧
      y.regs (summaryUnitPathSlots ordinal).ordinal = i.val ∧
      invariant (y.comap (entryOracleBank r)) ∧ EntryFrame stack stackWords oracleBase oracleWords x y ∧
      y.regs EntryRegs.streamEnd = x.regs EntryRegs.streamEnd ∧ y.regs EntryRegs.stackBase = stack ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) := by
  let z := x.set EntryRegs.cursor pc
  have hz : ExecBounded (B := Basis.standard) W L
      (.op (.copy EntryRegs.cursor (entryOracleBank r savedPc))) x z 1 := by
    simpa only [z, hpc] using
      (ExecBounded.copy (w := W) (L := L) (d := EntryRegs.cursor)
        (s := entryOracleBank r savedPc) (x := x))
  have hzBank : z.comap (entryOracleBank r) = x.comap (entryOracleBank r) := by
    simpa only [z, hpc] using summary_unit_path_input_bank savedPc x
  have hzCursor : z.regs EntryRegs.cursor = pc := Data.set_regs_self ..
  have hzStack : z.regs EntryRegs.stackBase = stack :=
    (Data.set_regs_of_ne (by intro h; have he := congrArg Fin.val h; change 2 = 0 at he; omega) _).trans hstack
  have hzEnd : z.regs EntryRegs.streamEnd = x.regs EntryRegs.streamEnd :=
    Data.set_regs_of_ne (by intro h; have he := congrArg Fin.val h; change 1 = 0 at he; omega) _
  have hzSource : let stream := entryStream (pathEntryPlan construction p.1 ν u) 0
      let words := 8 * stream.length
      z.regs EntryRegs.streamEnd = pc + words ∧ Fits W (pc + words) ∧ pc + words ≤ L ∧
        DisjointWords stack stackWords pc words ∧ DisjointWords oracleBase oracleWords pc words ∧
        EntryStreamAt z pc stream := by
    obtain ⟨he, hf, hb, hss, hso, hsrc⟩ := hstream
    exact ⟨hzEnd.trans he, hf, hb, hss, hso, hsrc⟩
  have huCap : u.card ≤ lagrangeQueryCap jStar := by
    simpa [lagrangeQueryDictionary, cappedDictionary] using hu
  have hzReady : (z.comap (entryOracleBank r)).regs ordinal = i.val ∧
      invariant (z.comap (entryOracleBank r)) := hzBank.symm ▸ ⟨hordinal, hready⟩
  obtain ⟨y, hy, hval, ⟨hord, hinv⟩, hframe, hyEnd, hyStack, hyMemFit⟩ :=
    entry_path_plan_interpreter_execBounded construction p.1 ν u
      hjStar huCap horacle hW hsize hzCursor hzStack hstackFit hstackBelow hsep hmemFit hzReady hzSource
  refine ⟨y, (hz.seq hy).mono ?_, ?_, hord, hinv, hframe, hyEnd.trans hzEnd, hyStack.trans hzStack, hyMemFit⟩
  · simp only [summaryUnitPathTime]
    omega
  · have hsummary := masked_selector_entry_eq_path_plan task hD diamond S layout κ p ν σ u hu
        hc hd hs (Pi.single (coord.symm i) 1)
    dsimp only at hsummary
    have hw : wordConsistent
        ((Function.Embedding.subtype fun q => q ∈ u).trans
          ((labels.path p.1).terminalEmbedding ν)) p.2 (fun q : u => σ q) := hword
    rw [ite_eq_left hw] at hsummary
    rw [hsummary]
    exact hval

end Interpreter

end DesignPIR.Lib.SummariesAlt
