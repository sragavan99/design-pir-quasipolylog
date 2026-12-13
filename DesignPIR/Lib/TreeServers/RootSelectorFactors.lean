import DesignPIR.Lib.TreeServers.RootSelectorRows
import DesignPIR.Lib.TreeServers.FactorSelection

/-! Emit the ordered affine factors selected at the root of a TREE lookup. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild TreeClient SummariesAlt RamKit Tables TreeMain

abbrev RootSelectorPair (n : ℕ) := Fin (lagrangeWidth (firstTreeStage n)) × F2

/-- Pairs are represented as consecutive position and bit-letter words. -/
def rootSelectorPairWords {n : ℕ} (pairs : List (RootSelectorPair n)) : List ℕ :=
  pairs.flatMap fun pair => [pair.1.val, pair.2.val]

@[simp] theorem root_selector_pair_words_length {n : ℕ} (pairs : List (RootSelectorPair n)) :
    (rootSelectorPairWords pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
    change ([pair.1.val, pair.2.val] ++ rootSelectorPairWords tail).length = _
    rw [List.length_append, ih]
    simp
    omega

/-- The selected root pairs follow the increasing coordinate order of the prepared record. -/
def rootSelectorPairsOfRecord {n : ℕ} (record : Fin (lagrangeWidth (firstTreeStage n)) → F2)
    (answer : Finset (Fin (lagrangeWidth (firstTreeStage n)))) : List (RootSelectorPair n) :=
  (List.range (lagrangeWidth (firstTreeStage n))).filterMap fun i =>
    if hi : i < lagrangeWidth (firstTreeStage n) then
      let p : Fin (lagrangeWidth (firstTreeStage n)) := ⟨i, hi⟩
      if p ∈ answer then some (p, record p) else none
    else none

theorem root_selector_pair_words_of_record {n : ℕ}
    (letter : F2 ≃ Fin (2 ^ 1)) (hletter : ∀ a, (letter a).val = a.val)
    (record : Fin (lagrangeWidth (firstTreeStage n)) → F2)
    (answer : Finset (Fin (lagrangeWidth (firstTreeStage n)))) :
    rootSelectorPairWords (rootSelectorPairsOfRecord record answer) =
      selectedFactorWords (recordCode letter record).val (recordPositionMask answer) 1
        (lagrangeWidth (firstTreeStage n)) := by
  rw [selected_factor_words_eq_record]
  unfold rootSelectorPairWords rootSelectorPairsOfRecord
  rw [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_range.mp hi
  simp only [dite_eq_left h]
  by_cases hm : (⟨i, h⟩ : Fin (lagrangeWidth (firstTreeStage n))) ∈ answer
  · simp [hm, hletter]
  · simp [hm]

/-- The cap-one rows are in pair order, each occupying one coefficient for the
empty monomial and one for every singleton. -/
noncomputable def rootSelectorFactors (n j : ℕ) :
    ℕ → List (RootSelectorPair n) → List (SelectorFactor (lagrangeWidth (firstTreeStage n)) j)
  | _, [] => []
  | row, (p, a) :: tail =>
      realSelectorFactor (rootTask n) () (Equiv.refl _) row 1 j p a ::
        rootSelectorFactors n j (row + (lagrangeWidth (firstTreeStage n) + 1)) tail

@[simp] theorem root_selector_factors_length {n j row : ℕ} (pairs : List (RootSelectorPair n)) :
    (rootSelectorFactors n j row pairs).length = pairs.length := by
  induction pairs generalizing row with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨p, a⟩ := pair
    simp [rootSelectorFactors, ih]

theorem root_selector_factors_cap_sum_eq_length {n j row : ℕ} (pairs : List (RootSelectorPair n)) :
    ((rootSelectorFactors n j row pairs).map SelectorFactor.cap).sum = pairs.length := by
  induction pairs generalizing row with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨p, a⟩ := pair
    simp only [rootSelectorFactors, List.map_cons, List.sum_cons, List.length_cons, ih]
    change 1 + tail.length = tail.length + 1
    omega

private theorem mask_length_one (N : ℕ) : maskLength N 1 = N + 1 := by
  cases N with
  | zero => simp [maskLength]
  | succ k => simp [maskLength, Finset.sum_range_succ, Nat.add_comm]

private def rootSelectorBank (r : Fin 10) : Fin 21 := ⟨11 + r.val, by omega⟩

private theorem rootSelectorBank_injective : rootSelectorBank.Injective := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 11 + a.val = 11 + b.val at he
  omega

private theorem rootSelectorBank_outside {r : Fin 21} (hr : r.val < 11) :
    ∀ i, rootSelectorBank i ≠ r := by
  intro i he
  have h := congrArg Fin.val he
  change 11 + i.val = r.val at h
  omega

private def rootSelectorFactorsInit : Code Basis.standard 21 :=
  .seq (.op (.const 8 1)) <|
  .seq (.op (.bin .add 10 1 1)) <|
  .seq (.op (.bin .add 10 0 10)) <|
  .seq (.op (.copy 5 0)) <|
  .seq (.op (.copy 6 2)) <|
  .seq (.op (.copy 7 3)) (.op (.bin .add 9 4 8))

private def rootSelectorPairRegisters : Code Basis.standard 21 :=
  .seq (.op (.copy 11 4)) <|
  .seq (.op (.copy 14 6)) (.op (.bin .add 15 5 8))

private def rootSelectorReadPair : Code Basis.standard 21 :=
  .seq rootSelectorPairRegisters (.seq (.op (.load 12 5)) (.op (.load 13 15)))

private def rootSelectorAdvanceCursors : Code Basis.standard 21 :=
  .seq (.op (.bin .add 7 7 8)) <|
  .seq (.op (.bin .add 5 5 8)) <|
  .seq (.op (.bin .add 5 5 8)) (.op (.bin .add 6 6 9))

private def rootSelectorWriteDescriptor : Code Basis.standard 21 :=
  .seq (.op (.store 7 6)) <|
  .seq (.op (.bin .add 7 7 8)) <|
  .seq (.op (.store 7 8)) rootSelectorAdvanceCursors

private def rootSelectorFactorStep : Code Basis.standard 21 :=
  .seq rootSelectorReadPair <|
    .seq (rootSelectorRowCode.rename rootSelectorBank) rootSelectorWriteDescriptor

/-- Registers 0–4 supply pair base, pair count, row base, descriptor base, and
ambient target count. Each descriptor consists of the emitted row base and cap one. -/
def rootSelectorFactorsCode : Code Basis.standard 21 :=
  .seq rootSelectorFactorsInit (.loop (.lt 5 10) rootSelectorFactorStep)

def rootSelectorFactorsBudget (N count : ℕ) : ℕ :=
  count * (4 * (N + 1) + 26) + 9

private theorem rootSelectorFactors_preserves :
    ∀ r : Fin 21, r.val < 5 → rootSelectorFactorsCode.Preserves r := by decide

private structure RootSelectorFactorCursors (N pair row desc stop : ℕ) (x : Data 21) : Prop where
  ambient : x.regs 4 = N
  pairPtr : x.regs 5 = pair
  rowPtr : x.regs 6 = row
  descPtr : x.regs 7 = desc
  one : x.regs 8 = 1
  stride : x.regs 9 = N + 1
  stopPtr : x.regs 10 = stop

private theorem root_selector_init_exec {W L N pair count row desc : ℕ} {x : Data 21}
    (hW : 0 < W) (hp : x.regs 0 = pair) (hc : x.regs 1 = count)
    (hr : x.regs 2 = row) (hd : x.regs 3 = desc) (hN : x.regs 4 = N)
    (hPair : Fits W (pair + 2 * count)) (hStride : Fits W (N + 1)) :
    ∃ u, ExecBounded W L rootSelectorFactorsInit x u 7 ∧
      RootSelectorFactorCursors N pair row desc (pair + 2 * count) u ∧ u.mem = x.mem := by
  have hone := fits_one hW.ne'
  have hcount : Fits W (count + count) := hPair.of_le (by omega)
  have hstop : Fits W (pair + (count + count)) := hPair.of_le (by omega)
  let u := (((((((x.set 8 1).set 10 (count + count)).set 10 (pair + (count + count))).set 5 pair).set
    6 row).set 7 desc).set 9 (N + 1))
  have hu : ExecWithin W rootSelectorFactorsInit x u 7 := by
    unfold rootSelectorFactorsInit
    wram_exec [u, hp, hc, hr, hd, hN, hone, hcount, hstop, hStride]
  exact ⟨u, ExecBounded.of_execWithin_regOnly (by decide) hu,
    ⟨by simpa [u, Data.set_regs] using hN, by simp [u, Data.set_regs],
      by simp [u, Data.set_regs], by simp [u, Data.set_regs], by simp [u, Data.set_regs],
      by simp [u, Data.set_regs], by simp [u, Data.set_regs, two_mul]⟩, rfl⟩

private theorem root_selector_read_pair_exec {W L N pair row desc stop p a : ℕ} {x : Data 21}
    (h : RootSelectorFactorCursors N pair row desc stop x) (hfit : Fits W (pair + 1))
    (hL : pair + 2 ≤ L) (hp : x.mem pair = p) (ha : x.mem (pair + 1) = a) :
    ∃ u, ExecBounded W L rootSelectorReadPair x u 5 ∧
      RootSelectorFactorCursors N pair row desc stop u ∧
      u.regs 11 = N ∧ u.regs 12 = p ∧ u.regs 13 = a ∧ u.regs 14 = row ∧ u.mem = x.mem := by
  let v := ((x.set 11 N).set 14 row).set 15 (pair + 1)
  have hv : ExecWithin W rootSelectorPairRegisters x v 3 := by
    unfold rootSelectorPairRegisters
    wram_exec [v, h.ambient, h.rowPtr, h.pairPtr, h.one, hfit]
  let b := v.set 12 p
  let u := b.set 13 a
  have hv5 : v.regs 5 = pair := by simpa [v, Data.set_regs] using h.pairPtr
  have hb15 : b.regs 15 = pair + 1 := by simp [b, v, Data.set_regs]
  have hload1 : ExecBounded (B := Basis.standard) W L (.op (.load 12 5)) v b 1 := by
    have he := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := v) (a := 5) (d := 12)
      (by rw [hv5]; omega)
    simpa only [b, hv5, v, Data.set_mem_apply, hp] using he
  have hload2 : ExecBounded (B := Basis.standard) W L (.op (.load 13 15)) b u 1 := by
    have he := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := b) (a := 15) (d := 13)
      (by rw [hb15]; omega)
    simpa only [u, hb15, b, v, Data.set_mem_apply, ha] using he
  refine ⟨u, (ExecBounded.of_execWithin_regOnly (by decide) hv).seq (hload1.seq hload2), ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [u, b, v, Data.set_regs, h.ambient, h.pairPtr, h.rowPtr, h.descPtr, h.one, h.stride, h.stopPtr]
  all_goals simp [u, b, v, Data.set_regs]

private theorem root_selector_write_desc_exec {W L N pair row desc stop : ℕ} {x : Data 21}
    (h : RootSelectorFactorCursors N pair row desc stop x)
    (hPair : Fits W (pair + 2)) (hRow : Fits W (row + (N + 1))) (hDesc : Fits W (desc + 2))
    (hL : desc + 2 ≤ L) :
    ∃ u, ExecBounded W L rootSelectorWriteDescriptor x u 7 ∧
      RootSelectorFactorCursors N (pair + 2) (row + (N + 1)) (desc + 2) stop u ∧
      Block.HoldsList desc [row, 1] u.mem ∧ FrameWords x u desc 2 := by
  let v := x.write desc row
  let w := v.set 7 (desc + 1)
  let b := w.write (desc + 1) 1
  let u := ((((b.set 7 (desc + 2)).set 5 (pair + 1)).set 5 (pair + 2)).set 6 (row + (N + 1)))
  have hv : ExecBounded (B := Basis.standard) W L (.op (.store 7 6)) x v 1 := by
    have he := ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := x) (a := 7) (s := 6)
      (by rw [h.descPtr]; omega)
    simpa only [v, h.descPtr, h.rowPtr] using he
  have hfDesc : Fits W (desc + 1) := hDesc.of_le (by omega)
  have hfPair : Fits W (pair + 1) := hPair.of_le (by omega)
  have hw : ExecBounded W L (.op (.bin .add 7 7 8)) v w 1 := by
    have hv7 : v.regs 7 = desc := h.descPtr
    have hv8 : v.regs 8 = 1 := h.one
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [w, hv7, hv8, hfDesc]
  have hw7 : w.regs 7 = desc + 1 := Data.set_regs_self _ _ _
  have hw8 : w.regs 8 = 1 := by simpa [w, v, Data.set_regs, Data.write_regs] using h.one
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store 7 8)) w b 1 := by
    have he := ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := w) (a := 7) (s := 8)
      (by rw [hw7]; omega)
    simpa only [b, hw7, hw8] using he
  have hu : ExecWithin W rootSelectorAdvanceCursors b u 4 := by
    have hb5 : b.regs 5 = pair := by simpa [b, w, v, Data.set_regs, Data.write_regs] using h.pairPtr
    have hb6 : b.regs 6 = row := by simpa [b, w, v, Data.set_regs, Data.write_regs] using h.rowPtr
    have hb7 : b.regs 7 = desc + 1 := hw7
    have hb8 : b.regs 8 = 1 := hw8
    have hb9 : b.regs 9 = N + 1 := by simpa [b, w, v, Data.set_regs, Data.write_regs] using h.stride
    unfold rootSelectorAdvanceCursors
    wram_exec [u, hb5, hb6, hb7, hb8, hb9, hPair, hfPair, hRow, hDesc]
  refine ⟨u, hv.seq (hw.seq (hb.seq (ExecBounded.of_execWithin_regOnly (by decide) hu))), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [u, b, w, v, Data.set_regs, Data.write_regs, h.ambient, h.one, h.stride, h.stopPtr]
  · apply Block.holdsList_cons_iff.mpr
    refine ⟨?_, Block.holdsList_cons_iff.mpr ⟨?_, Block.holdsList_nil _ _⟩⟩
    · change b.mem desc = row
      simp [b, w, v, Data.write]
    · exact Data.write_mem_self _ _ _
  · intro addr hout
    have h0 : addr ≠ desc := by unfold OutsideWords at hout; omega
    have h1 : addr ≠ desc + 1 := by unfold OutsideWords at hout; omega
    change b.mem addr = x.mem addr
    simp [b, w, v, Data.write, h0, h1]

private theorem root_selector_factor_step_exec {W L n j pair row desc stop : ℕ} {x : Data 21}
    (p : Fin (lagrangeWidth (firstTreeStage n))) (a : F2) (hW : 0 < W)
    (hc : RootSelectorFactorCursors (lagrangeWidth (firstTreeStage n)) pair row desc stop x)
    (hFitPair : Fits W (pair + 2))
    (hFitRow : Fits W (row + (lagrangeWidth (firstTreeStage n) + 1)))
    (hFitDesc : Fits W (desc + 2))
    (hLPair : pair + 2 ≤ L) (hLRow : row + (lagrangeWidth (firstTreeStage n) + 1) ≤ L)
    (hLDesc : desc + 2 ≤ L)
    (hSep : DisjointWords desc 2 row (lagrangeWidth (firstTreeStage n) + 1))
    (hWords : Block.HoldsList pair [p.val, a.val] x.mem) :
    ∃ u, ExecBounded W L rootSelectorFactorStep x u (4 * (lagrangeWidth (firstTreeStage n) + 1) + 24) ∧
      RootSelectorFactorCursors (lagrangeWidth (firstTreeStage n)) (pair + 2)
        (row + (lagrangeWidth (firstTreeStage n) + 1)) (desc + 2) stop u ∧
      SelectorFactorsAt (rootSelectorFactors n j row [(p, a)]) u.mem ∧
      Block.HoldsList desc [row, 1] u.mem ∧
      ∀ addr, OutsideWords row (lagrangeWidth (firstTreeStage n) + 1) addr →
        OutsideWords desc 2 addr → u.mem addr = x.mem addr := by
  obtain ⟨v, hv, hvC, hv11, hv12, hv13, hv14, hvMem⟩ := root_selector_read_pair_exec
    hc (hFitPair.of_le (by omega)) hLPair
    (by simpa using hWords.get 0 (by simp)) (by simpa using hWords.get 1 (by simp))
  obtain ⟨w, hw, ⟨hwRows, hwMem⟩, hwRegs⟩ := execBounded_rename_post rootSelectorBank_injective
    (root_selector_factor_execBounded (j := j) (x := v.comap rootSelectorBank)
      p a hW hv11 hv12 hv13 hv14 hFitRow hLRow)
  have hwC : RootSelectorFactorCursors (lagrangeWidth (firstTreeStage n)) pair row desc stop w :=
    ⟨(hwRegs 4 (rootSelectorBank_outside (by decide))).trans hvC.ambient,
      (hwRegs 5 (rootSelectorBank_outside (by decide))).trans hvC.pairPtr,
      (hwRegs 6 (rootSelectorBank_outside (by decide))).trans hvC.rowPtr,
      (hwRegs 7 (rootSelectorBank_outside (by decide))).trans hvC.descPtr,
      (hwRegs 8 (rootSelectorBank_outside (by decide))).trans hvC.one,
      (hwRegs 9 (rootSelectorBank_outside (by decide))).trans hvC.stride,
      (hwRegs 10 (rootSelectorBank_outside (by decide))).trans hvC.stopPtr⟩
  obtain ⟨u, hu, huC, huWords, huFrame⟩ := root_selector_write_desc_exec hwC hFitPair hFitRow hFitDesc hLDesc
  refine ⟨u, (hv.seq (hw.seq hu)).mono (by omega), huC, ?_, huWords, ?_⟩
  · intro f hf i
    simp only [rootSelectorFactors, List.mem_singleton] at hf
    subst f
    have hi : i.val < lagrangeWidth (firstTreeStage n) + 1 := by
      have he := i.isLt
      change i.val < maskLength (lagrangeWidth (firstTreeStage n)) 1 at he
      rwa [mask_length_one] at he
    have hm := hwRows _ (List.mem_singleton_self _) i
    exact (huFrame _ (outside_words_of_disjoint hSep hi)).trans hm
  · intro addr hr hd
    exact (huFrame addr hd).trans ((hwMem addr hr).trans (congrFun hvMem addr))

private theorem outside_subrange {base span subBase subSpan addr : ℕ}
    (hbase : base ≤ subBase) (hspan : subBase + subSpan ≤ base + span)
    (h : OutsideWords base span addr) : OutsideWords subBase subSpan addr := by
  unfold OutsideWords at *
  omega

private theorem outside_of_separation {base span other otherSpan addr : ℕ}
    (h : DisjointWords base span other otherSpan) (hlo : other ≤ addr)
    (hhi : addr < other + otherSpan) : OutsideWords base span addr := by
  unfold DisjointWords OutsideWords at *
  omega

private theorem disjoint_subranges {base span other otherSpan subBase subSpan subOther subOtherSpan : ℕ}
    (h : DisjointWords base span other otherSpan)
    (hbase : base ≤ subBase) (hspan : subBase + subSpan ≤ base + span)
    (hother : other ≤ subOther) (hotherSpan : subOther + subOtherSpan ≤ other + otherSpan) :
    DisjointWords subBase subSpan subOther subOtherSpan := by
  unfold DisjointWords at *
  omega

private theorem root_selector_factor_loop_exec {W L n j : ℕ} (pairs : List (RootSelectorPair n))
    {pair row desc : ℕ} {x : Data 21} (hW : 0 < W)
    (hc : RootSelectorFactorCursors (lagrangeWidth (firstTreeStage n)) pair row desc
      (pair + 2 * pairs.length) x)
    (hFitPair : Fits W (pair + 2 * pairs.length))
    (hFitRow : Fits W (row + pairs.length * (lagrangeWidth (firstTreeStage n) + 1)))
    (hFitDesc : Fits W (desc + 2 * pairs.length))
    (hLPair : pair + 2 * pairs.length ≤ L)
    (hLRow : row + pairs.length * (lagrangeWidth (firstTreeStage n) + 1) ≤ L)
    (hLDesc : desc + 2 * pairs.length ≤ L)
    (hRowPair : DisjointWords row (pairs.length * (lagrangeWidth (firstTreeStage n) + 1))
      pair (2 * pairs.length))
    (hDescPair : DisjointWords desc (2 * pairs.length) pair (2 * pairs.length))
    (hDescRow : DisjointWords desc (2 * pairs.length)
      row (pairs.length * (lagrangeWidth (firstTreeStage n) + 1)))
    (hWords : Block.HoldsList pair (rootSelectorPairWords pairs) x.mem) :
    let factors := rootSelectorFactors n j row pairs
    ∃ y, ExecBounded W L (.loop (.lt 5 10) rootSelectorFactorStep) x y
      (pairs.length * (4 * (lagrangeWidth (firstTreeStage n) + 1) + 26) + 2) ∧
      SelectorFactorsAt factors y.mem ∧ Block.HoldsList desc (selectorFactorWords factors) y.mem ∧
      ∀ addr, OutsideWords row (pairs.length * (lagrangeWidth (firstTreeStage n) + 1)) addr →
        OutsideWords desc (2 * pairs.length) addr → y.mem addr = x.mem addr := by
  induction pairs generalizing pair row desc x with
  | nil =>
    have hstop : ¬ (Cond.lt 5 10).Holds x := by simp [Cond.holds_lt, hc.pairPtr, hc.stopPtr]
    refine ⟨x, ?_, ?_, Block.holdsList_nil _ _, fun _ _ _ => rfl⟩
    · simpa using (ExecBounded.loop_exit (w := W) (L := L) (body := rootSelectorFactorStep) hstop)
    · simp [rootSelectorFactors, SelectorFactorsAt]
  | cons head tail ih =>
    obtain ⟨p, a⟩ := head
    let stride := lagrangeWidth (firstTreeStage n) + 1
    let nextPair := pair + 2
    let nextRow := row + stride
    let nextDesc := desc + 2
    have hpEnd : nextPair + 2 * tail.length = pair + 2 * ((p, a) :: tail).length := by
      simp only [nextPair, List.length_cons]
      omega
    have hrEnd : nextRow + tail.length * stride = row + ((p, a) :: tail).length * stride := by
      simp only [nextRow, List.length_cons, Nat.succ_mul]
      omega
    have hdEnd : nextDesc + 2 * tail.length = desc + 2 * ((p, a) :: tail).length := by
      simp only [nextDesc, List.length_cons]
      omega
    have hpStep : nextPair ≤ pair + 2 * ((p, a) :: tail).length := by rw [← hpEnd]; omega
    have hrStep : nextRow ≤ row + ((p, a) :: tail).length * stride := by rw [← hrEnd]; omega
    have hdStep : nextDesc ≤ desc + 2 * ((p, a) :: tail).length := by rw [← hdEnd]; omega
    have hactive : (Cond.lt 5 10).Holds x := by
      rw [Cond.holds_lt, hc.pairPtr, hc.stopPtr, ← hpEnd]
      dsimp only [nextPair]
      omega
    have hPieces : Block.HoldsList pair [p.val, a.val] x.mem ∧
        Block.HoldsList nextPair (rootSelectorPairWords tail) x.mem :=
      Block.holdsList_append_iff.mp hWords
    have hSep : DisjointWords desc 2 row stride :=
      disjoint_subranges hDescRow le_rfl hdStep le_rfl hrStep
    obtain ⟨u, hu, huC, huRows, huDesc, huFrame⟩ := root_selector_factor_step_exec (j := j)
      p a hW hc (hFitPair.of_le hpStep) (hFitRow.of_le hrStep) (hFitDesc.of_le hdStep)
      (hpStep.trans hLPair) (hrStep.trans hLRow) (hdStep.trans hLDesc) hSep hPieces.1
    have hWords' : Block.HoldsList nextPair (rootSelectorPairWords tail) u.mem := by
      apply hPieces.2.frame
      intro addr hl hh
      rw [root_selector_pair_words_length] at hh
      exact huFrame addr
        (outside_subrange le_rfl hrStep
          (outside_of_separation hRowPair (by dsimp only [nextPair] at hl; omega) (by rwa [← hpEnd])))
        (outside_subrange le_rfl hdStep
          (outside_of_separation hDescPair (by dsimp only [nextPair] at hl; omega) (by rwa [← hpEnd])))
    have hPairBase : pair ≤ nextPair := Nat.le_add_right _ _
    have hRowBase : row ≤ nextRow := Nat.le_add_right _ _
    have hDescBase : desc ≤ nextDesc := Nat.le_add_right _ _
    have huC' : RootSelectorFactorCursors (lagrangeWidth (firstTreeStage n)) nextPair nextRow nextDesc
        (nextPair + 2 * tail.length) u := by rwa [hpEnd]
    obtain ⟨y, hy, hyRows, hyDesc, hyFrame⟩ := ih huC'
      (hpEnd.symm ▸ hFitPair) (hrEnd.symm ▸ hFitRow) (hdEnd.symm ▸ hFitDesc)
      (hpEnd.symm ▸ hLPair) (hrEnd.symm ▸ hLRow) (hdEnd.symm ▸ hLDesc)
      (disjoint_subranges hRowPair hRowBase hrEnd.le hPairBase hpEnd.le)
      (disjoint_subranges hDescPair hDescBase hdEnd.le hPairBase hpEnd.le)
      (disjoint_subranges hDescRow hDescBase hdEnd.le hRowBase hrEnd.le) hWords'
    let f := realSelectorFactor (rootTask n) () (Equiv.refl _) row 1 j p a
    refine ⟨y, (ExecBounded.loop_iter hactive hu hy).mono ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro g hg i
      change g ∈ f :: rootSelectorFactors n j nextRow tail at hg
      rcases List.mem_cons.mp hg with hgf | hgtail
      · subst g
        have hi : i.val < stride := by
          have he := i.isLt
          change i.val < maskLength (lagrangeWidth (firstTreeStage n)) 1 at he
          rwa [mask_length_one] at he
        change y.mem (row + i.val) = stageWord j (f.coefficients i)
        have hoRow : OutsideWords nextRow (tail.length * stride) (row + i.val) :=
          Or.inl (by dsimp only [nextRow]; omega)
        have hspan : stride ≤ ((p, a) :: tail).length * stride := by
          simp only [List.length_cons, Nat.succ_mul]
          omega
        have hindex : i.val < ((p, a) :: tail).length * stride := hi.trans_le hspan
        have hoDesc : OutsideWords nextDesc (2 * tail.length) (row + i.val) :=
          outside_subrange hDescBase hdEnd.le (outside_words_of_disjoint hDescRow hindex)
        exact (hyFrame _ hoRow hoDesc).trans (huRows _ (List.mem_singleton_self _) i)
      · exact hyRows g hgtail i
    · change Block.HoldsList desc ([row, 1] ++ selectorFactorWords (rootSelectorFactors n j nextRow tail)) y.mem
      have hh : Block.HoldsList desc [row, 1] y.mem := by
        apply huDesc.frame
        intro addr hl hh
        change addr < desc + 2 at hh
        have hoRow : OutsideWords nextRow (tail.length * stride) addr :=
          outside_subrange hRowBase hrEnd.le
            (outside_of_separation (Or.symm hDescRow) hl (hh.trans_le hdStep))
        exact hyFrame addr hoRow (Or.inl hh)
      exact hh.append hyDesc
    · intro addr hr hd
      exact (hyFrame addr (outside_subrange hRowBase hrEnd.le hr)
        (outside_subrange hDescBase hdEnd.le hd)).trans
        (huFrame addr (outside_subrange le_rfl hrStep hr) (outside_subrange le_rfl hdStep hd))

/-- Read the prepared root pairs, emit their exact affine rows and selector-product
descriptors, and preserve every address outside those two output regions. -/
theorem root_selector_factors_execBounded {W L n j pair row desc : ℕ} {x : Data 21}
    (pairs : List (RootSelectorPair n))
    (hW : 0 < W)
    (hp : x.regs 0 = pair) (hc : x.regs 1 = pairs.length)
    (hr : x.regs 2 = row) (hd : x.regs 3 = desc)
    (hN : x.regs 4 = lagrangeWidth (firstTreeStage n))
    (hStride : Fits W (lagrangeWidth (firstTreeStage n) + 1))
    (hFitPair : Fits W (pair + 2 * pairs.length))
    (hFitRow : Fits W (row + pairs.length * (lagrangeWidth (firstTreeStage n) + 1)))
    (hFitDesc : Fits W (desc + 2 * pairs.length))
    (hLPair : pair + 2 * pairs.length ≤ L)
    (hLRow : row + pairs.length * (lagrangeWidth (firstTreeStage n) + 1) ≤ L)
    (hLDesc : desc + 2 * pairs.length ≤ L)
    (hRowPair : DisjointWords row (pairs.length * (lagrangeWidth (firstTreeStage n) + 1))
      pair (2 * pairs.length))
    (hDescPair : DisjointWords desc (2 * pairs.length) pair (2 * pairs.length))
    (hDescRow : DisjointWords desc (2 * pairs.length)
      row (pairs.length * (lagrangeWidth (firstTreeStage n) + 1)))
    (hWords : Block.HoldsList pair (rootSelectorPairWords pairs) x.mem) :
    let factors := rootSelectorFactors n j row pairs
    ∃ y, ExecBounded W L rootSelectorFactorsCode x y
        (rootSelectorFactorsBudget (lagrangeWidth (firstTreeStage n)) pairs.length) ∧
      SelectorFactorsAt factors y.mem ∧ Block.HoldsList desc (selectorFactorWords factors) y.mem ∧
      (∀ r : Fin 21, r.val < 5 → y.regs r = x.regs r) ∧
      ∀ addr, OutsideWords row (pairs.length * (lagrangeWidth (firstTreeStage n) + 1)) addr →
        OutsideWords desc (2 * pairs.length) addr → y.mem addr = x.mem addr := by
  obtain ⟨u, hu, huC, huMem⟩ := root_selector_init_exec (L := L)
    hW hp hc hr hd hN hFitPair hStride
  obtain ⟨y, hy, hyRows, hyDesc, hyFrame⟩ := root_selector_factor_loop_exec (j := j) pairs hW
    huC hFitPair hFitRow hFitDesc hLPair hLRow hLDesc hRowPair hDescPair hDescRow
    (by rwa [huMem])
  have hRun : ExecBounded W L rootSelectorFactorsCode x y
      (rootSelectorFactorsBudget (lagrangeWidth (firstTreeStage n)) pairs.length) :=
    (hu.seq hy).mono (by unfold rootSelectorFactorsBudget; omega)
  exact ⟨y, hRun, hyRows, hyDesc, fun r hr => hRun.regs_eq (rootSelectorFactors_preserves r hr),
    fun addr ha hb => (hyFrame addr ha hb).trans (congrFun huMem addr)⟩

end DesignPIR.Lib.TreeServers
