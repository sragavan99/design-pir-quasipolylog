import DesignPIR.Lib.TreeServers.NonrootTableProduct

/-! Select nonroot factors from a record with one letter per word. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Finset RamKit SummariesAlt Tables TreeClient TreeMain TreeServers

open private factorSelectionSetup factorSelectionTest SelectionRegs
  selection_setup_exec selection_test_exec selection_advance_exec selected_factor_words_length_le
  SelectionRegs.record_reg SelectionRegs.mask_reg SelectionRegs.width_reg
  SelectionRegs.bits_reg SelectionRegs.output_reg SelectionRegs.cursor_reg
  SelectionRegs.one_reg SelectionRegs.zero_reg SelectionRegs.digit_mask
  from DesignPIR.Lib.TreeServers.FactorSelection
open private nonrootSourceRegister nonrootCountRegister nonrootTableProductCounts
  nonroot_table_product_counts_exec from DesignPIR.Lib.TreeServers.NonrootTableProduct

/-- The selection registers give the record array, answer mask, logical width, bits per
letter, and output cursor. The immutable record array is disjoint from the output. -/
structure NonrootArraySelection (W L record recordBase mask width bits base : ℕ) (x : Data 12) : Prop where
  record_eq : x.regs 0 = recordBase
  mask_eq : x.regs 1 = mask
  width_eq : x.regs 2 = width
  bits_eq : x.regs 3 = bits
  base_eq : x.regs 4 = base
  mask_fit : Fits W mask
  digit_fit : Fits W (2 ^ bits)
  record_fit : Fits W (recordBase + width)
  record_bound : recordBase + width ≤ L
  output_fit : Fits W (base + 2 * width)
  output_bound : base + 2 * width ≤ L
  record_output : DisjointWords base (2 * width) recordBase width
  record_mem : ∀ i < width, x.mem (recordBase + i) = recordDigit record bits i

private def nonrootArraySelectionDigit : Code Basis.standard 12 :=
  .seq (.op (.bin .add 10 0 5)) (.op (.load 11 10))

private def nonrootArraySelectionAppend : Code Basis.standard 12 :=
  .seq nonrootArraySelectionDigit <|
  .seq (.op (.store 4 5)) <|
  .seq (.op (.bin .add 4 4 6)) <|
  .seq (.op (.store 4 11)) (.op (.bin .add 4 4 6))

private def nonrootArraySelectionBody : Code Basis.standard 12 :=
  .seq factorSelectionTest <|
  .seq (.branch (.eq 9 7) (.op (.copy 4 4)) nonrootArraySelectionAppend)
    (.op (.bin .add 5 5 6))

/-- Emit selected position and letter pairs by reading the record array in register 0. -/
def nonrootArrayFactorSelectionCode : Code Basis.standard 12 :=
  .seq factorSelectionSetup (.loop (.lt 5 2) nonrootArraySelectionBody)

private theorem nonroot_array_selection_digit_exec {W L record recordBase mask width bits dest i : ℕ}
    {x : Data 12} (h : SelectionRegs recordBase mask width bits dest i x)
    (hRead : x.mem (recordBase + i) = recordDigit record bits i)
    (hAddr : Fits W (recordBase + i)) (hBound : recordBase + i < L) :
    ∃ y, ExecBounded W L nonrootArraySelectionDigit x y 2 ∧
      y.regs 11 = recordDigit record bits i ∧
      SelectionRegs recordBase mask width bits dest i y ∧ y.mem = x.mem := by
  let a := x.set 10 (recordBase + i)
  let y := a.set 11 (recordDigit record bits i)
  have he : BinOp.add.eval (x.regs 0) (x.regs 5) = recordBase + i := by
    rw [(SelectionRegs.record_reg h), (SelectionRegs.cursor_reg h)]
    rfl
  have ha : ExecBounded W L (.op (.bin .add 10 0 5)) x a 1 := by
    dsimp only [a]
    rw [← he]
    exact ExecBounded.bin (he.symm ▸ hAddr)
  have haAddr : a.regs 10 = recordBase + i := Data.set_regs_self ..
  have haRead : a.mem (a.regs 10) = recordDigit record bits i := by
    rw [haAddr, Data.set_mem, hRead]
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load 11 10)) a y 1 := by
    rw [show y = a.set 11 (a.mem (a.regs 10)) from congrArg (a.set 11) haRead.symm]
    exact ExecBounded.load (haAddr.symm ▸ hBound)
  refine ⟨y, ha.seq hy, Data.set_regs_self .., ?_, rfl⟩
  constructor <;> simp [y, a, Data.set, (SelectionRegs.record_reg h), (SelectionRegs.mask_reg h), (SelectionRegs.width_reg h), (SelectionRegs.bits_reg h),
    (SelectionRegs.output_reg h), (SelectionRegs.cursor_reg h), (SelectionRegs.one_reg h), (SelectionRegs.zero_reg h), (SelectionRegs.digit_mask h)]

private theorem nonroot_array_selection_append_exec {W L record recordBase mask width bits dest i : ℕ}
    {x : Data 12} (h : SelectionRegs recordBase mask width bits dest i x)
    (hRead : x.mem (recordBase + i) = recordDigit record bits i)
    (hReadFit : Fits W (recordBase + i)) (hReadBelow : recordBase + i < L)
    (hAddr : Fits W (dest + 2)) (hBound : dest + 2 ≤ L) :
    ∃ y, ExecBounded W L nonrootArraySelectionAppend x y 6 ∧ SelectionRegs recordBase mask width bits (dest + 2) i y ∧
      y.mem = Function.update (Function.update x.mem dest i) (dest + 1) (recordDigit record bits i) := by
  obtain ⟨a, ha, haDigit, haRegs, haMem⟩ :=
    nonroot_array_selection_digit_exec (L := L) h hRead hReadFit hReadBelow
  let b := a.write dest i
  let c := b.set 4 (dest + 1)
  let d := c.write (dest + 1) (recordDigit record bits i)
  let y := d.set 4 (dest + 2)
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store 4 5)) a b 1 := by
    simpa only [b, (SelectionRegs.output_reg haRegs), (SelectionRegs.cursor_reg haRegs)] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := a) (a := 4) (s := 5)
        ((SelectionRegs.output_reg haRegs).symm ▸ (by omega : dest < L)))
  have hc : ExecBounded W L (.op (.bin .add 4 4 6)) b c 1 := by
    have he : BinOp.add.eval (b.regs 4) (b.regs 6) = dest + 1 := by
      simp [b, Data.write, (SelectionRegs.output_reg haRegs), (SelectionRegs.one_reg haRegs), BinOp.eval]
    dsimp only [c]
    rw [← he]
    exact ExecBounded.bin (he.symm ▸ hAddr.of_le (by omega))
  have hd : ExecBounded (B := Basis.standard) W L (.op (.store 4 11)) c d 1 := by
    have hcAddr : c.regs 4 = dest + 1 := by simp [c, Data.set]
    have hcDigit : c.regs 11 = recordDigit record bits i := by simp [c, b, Data.write, Data.set, haDigit]
    simpa only [d, hcAddr, hcDigit] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := c) (a := 4) (s := 11)
        (hcAddr.symm ▸ (by omega : dest + 1 < L)))
  have hy : ExecBounded W L (.op (.bin .add 4 4 6)) d y 1 := by
    have he : BinOp.add.eval (d.regs 4) (d.regs 6) = dest + 2 := by
      simp [d, c, b, Data.set, Data.write, (SelectionRegs.one_reg haRegs), BinOp.eval]
    dsimp only [y]
    rw [← he]
    exact ExecBounded.bin (he.symm ▸ hAddr)
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), ?_, ?_⟩
  · constructor <;> simp [y, d, c, b, Data.set, Data.write, (SelectionRegs.record_reg haRegs), (SelectionRegs.mask_reg haRegs),
      (SelectionRegs.width_reg haRegs), (SelectionRegs.bits_reg haRegs), (SelectionRegs.cursor_reg haRegs), (SelectionRegs.one_reg haRegs), (SelectionRegs.zero_reg haRegs), (SelectionRegs.digit_mask haRegs)]
  · simp [y, d, c, b, Data.set, Data.write, haMem]

private theorem nonroot_array_selection_body_exec {W L record recordBase mask width bits dest i : ℕ}
    {x : Data 12} (h : SelectionRegs recordBase mask width bits dest i x) (hm : Fits W mask)
    (hRead : x.mem (recordBase + i) = recordDigit record bits i)
    (hReadFit : Fits W (recordBase + i)) (hReadBelow : recordBase + i < L)
    (hi : Fits W (i + 1)) (hf : Fits W (dest + 2)) (hL : dest + 2 ≤ L) :
    let extra := if mask.testBit i then 2 else 0
    ∃ y, ExecBounded W L nonrootArraySelectionBody x y 12 ∧
      SelectionRegs recordBase mask width bits (dest + extra) (i + 1) y ∧
      y.mem = if mask.testBit i then
        Function.update (Function.update x.mem dest i) (dest + 1) (recordDigit record bits i) else x.mem := by
  obtain ⟨a, ha, haTest, haRegs, haMem⟩ := selection_test_exec (L := L) h hm
  have haE : (Cond.eq (9 : Fin 12) 7).Holds a ↔ mask.testBit i = false := by
    rw [Cond.holds_eq, haTest, (SelectionRegs.zero_reg haRegs), test_bit_eq_decide_word_bit]
    have hbit := word_bit_lt mask i
    rcases (show wordBit mask i = 0 ∨ wordBit mask i = 1 by omega) with hb | hb <;> simp [hb]
  by_cases hs : mask.testBit i = true
  · obtain ⟨b, hb, hbRegs, hbMem⟩ := nonroot_array_selection_append_exec haRegs (haMem.symm ▸ hRead) hReadFit hReadBelow hf hL
    obtain ⟨y, hy, hyRegs, hyMem⟩ := selection_advance_exec (L := L) hbRegs hi
    have hbranch : ¬ (Cond.eq (9 : Fin 12) 7).Holds a := by simp [haE, hs]
    exact ⟨y, ha.seq ((hb.branch_neg hbranch).seq hy) |>.mono (by decide),
      by simpa only [hs, ite_true] using hyRegs, by simp only [hyMem, hbMem, haMem, hs, ite_true]⟩
  · have hs' : mask.testBit i = false := Bool.eq_false_iff.mpr hs
    have hcopy : ExecBounded (B := Basis.standard) W L (.op (.copy 4 4)) a a 1 := by
      simpa [Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a) (d := 4) (s := 4))
    obtain ⟨y, hy, hyRegs, hyMem⟩ := selection_advance_exec (L := L) haRegs hi
    exact ⟨y, (ha.seq ((hcopy.branch_pos (haE.mpr hs')).seq hy)).mono (by decide),
      by simpa [hs'] using hyRegs, by simp [hyMem, haMem, hs']⟩

/-- The array-backed selector emits the same ordered pairs and preserves every cell
outside the pairs actually emitted. -/
theorem nonroot_array_factor_selection_execBounded {W L record recordBase mask width bits base : ℕ}
    {x : Data 12} (hW : 0 < W) (h : NonrootArraySelection W L record recordBase mask width bits base x) :
    ∃ y, ExecBounded W L nonrootArrayFactorSelectionCode x y (14 * width + 7) ∧
      let row := selectedFactorWords record mask bits width
      y.regs 4 = base + row.length ∧ Block.HoldsList base row y.mem ∧
      FrameWords x y base row.length := by
  obtain ⟨a, ha, haRegs, haMem⟩ := selection_setup_exec (L := L) hW h.digit_fit
    h.record_eq h.mask_eq h.width_eq h.bits_eq h.base_eq
  let rows := selectedFactorWords record mask bits
  let P (i : ℕ) (s : Data 12) :=
    SelectionRegs recordBase mask width bits (base + (rows i).length) i s ∧
    Block.HoldsList base (rows i) s.mem ∧
    ∀ k, k < base ∨ base + (rows i).length ≤ k → s.mem k = x.mem k
  have hstart : P 0 a := by
    exact ⟨by simpa [rows, selectedFactorWords] using haRegs, Block.holdsList_nil base a.mem,
      fun k _ => congrFun haMem k⟩
  have hstep (i : ℕ) (s : Data 12) (hs : P i s) (hi : i < width) :
      ∃ y, ExecBounded W L nonrootArraySelectionBody s y 12 ∧ P (i + 1) y := by
    let dest := base + (rows i).length
    have hlen := selected_factor_words_length_le record mask bits i
    have hle : dest + 2 ≤ base + 2 * width := by dsimp [dest, rows]; omega
    have hRead : s.mem (recordBase + i) = recordDigit record bits i := by
      have hOutside := outside_words_of_disjoint h.record_output hi
      have hPrefix : (rows i).length ≤ 2 * width := by
        change (selectedFactorWords record mask bits i).length ≤ 2 * width
        omega
      have hReadFrame : OutsideWords base (rows i).length (recordBase + i) := by
        unfold OutsideWords at hOutside ⊢
        omega
      rw [hs.2.2 _ hReadFrame, h.record_mem _ hi]
    obtain ⟨y, hy, hyRegs, hyMem⟩ := nonroot_array_selection_body_exec hs.1 h.mask_fit hRead
      (h.record_fit.of_le (by omega)) (show recordBase + i < L from
        (Nat.add_lt_add_left hi _).trans_le h.record_bound)
      (h.output_fit.of_le (by omega)) (h.output_fit.of_le hle) (hle.trans h.output_bound)
    refine ⟨y, hy, ?_⟩
    have hrows : rows (i + 1) = rows i ++ if mask.testBit i then [i, recordDigit record bits i] else [] := rfl
    cases ht : mask.testBit i with
    | false =>
      simp only [ht, Bool.false_eq_true, ite_false, List.append_nil] at hrows hyRegs hyMem
      exact ⟨by simpa [hrows] using hyRegs, hrows.symm ▸ hyMem.symm ▸ hs.2.1,
        fun k hk => (congrFun hyMem k).trans (hs.2.2 k (by simpa [hrows] using hk))⟩
    | true =>
      simp only [ht, ite_true] at hrows hyRegs hyMem
      refine ⟨by simpa only [hrows, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using hyRegs,
        ?_, ?_⟩
      · rw [hrows, Block.holdsList_append_iff]
        refine ⟨?_, ?_⟩
        · intro p
          apply Eq.trans _ (hs.2.1 p)
          change y.mem (base + p.val) = s.mem (base + p.val)
          have hp : p.val < (rows i).length := p.isLt
          rw [hyMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · intro p
          fin_cases p <;> simp [hyMem, Block.read]
      · intro k hk
        have hlength : (rows (i + 1)).length = (rows i).length + 2 := by simp [hrows]
        rw [hlength] at hk
        rw [hyMem, Function.update_of_ne (by rcases hk with h | h <;> omega),
          Function.update_of_ne (by rcases hk with h | h <;> omega)]
        exact hs.2.2 k (hk.imp id (by omega))
  let I (remaining : ℕ) (_ : Unit) (s : Data 12) := remaining ≤ width ∧ P (width - remaining) s
  have hI : I width () a := ⟨le_rfl, by simpa using hstart⟩
  obtain ⟨y, hy, hyI⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt 5 2) (code := nonrootArraySelectionBody) (C := 0) (D := 12) I id (fun _ => 0)
    (by intro s z hz; simp [Cond.holds_lt, (SelectionRegs.cursor_reg hz.2.1), (SelectionRegs.width_reg hz.2.1)])
    (by
      intro rem s z hz
      have hrem := hz.1
      have hi : width - (rem + 1) < width := by omega
      refine ⟨Cond.holds_lt.mpr (by rw [(SelectionRegs.cursor_reg hz.2.1), (SelectionRegs.width_reg hz.2.1)]; exact hi), ?_⟩
      obtain ⟨u, hu, huI⟩ := hstep _ _ hz.2 hi
      exact ⟨u, by simpa using hu, ⟨by omega, by simpa only
        [show width - (rem + 1) + 1 = width - rem by omega] using huI⟩⟩)
    (s := ()) hI
  have hfinal : P width y := by simpa only [Nat.sub_zero] using hyI.2
  refine ⟨y, (ha.seq hy).mono (by simp; omega), (SelectionRegs.output_reg hfinal.1), hfinal.2⟩

/-- Use a record array to prepare the exact factor pairs, then run the selected table product. -/
def nonrootArrayTableProductCode {r s t : ℕ} (call : Code Basis.standard r)
    (callBank : Fin r → Fin (s + 12)) (slots : SelectedFactorRowSlots r)
    (selectionBank : Fin 12 → Fin t) (rowBank : Fin (s + 12) → Fin t)
    (productBank : Fin 64 → Fin t) : Code Basis.standard t :=
  .seq (nonrootArrayFactorSelectionCode.rename selectionBank) <|
    .seq (nonrootTableProductCounts selectionBank rowBank productBank)
      (selectedTableProductCode call callBank slots rowBank productBank)

/-- Array-backed nonroot selection supplies the same input to the bounded factor evaluator
and selected table product as the packed record. -/
theorem nonroot_array_table_product_execBounded
    {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D w N e j m W L target cap limit cost r s t recordBase : ℕ}
    {U : Finset (Finset (Fin w))} {x : Data t} {regions : SelectedTableProductRegions}
    {call : Code Basis.standard r} {callBank : Fin r → Fin (s + 12)} {slots : SelectedFactorRowSlots r}
    {selectionBank : Fin 12 → Fin t} {rowBank : Fin (s + 12) → Fin t} {productBank : Fin 64 → Fin t}
    {ready : Data r → Prop}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w)
    (diamond : Alphabet) (κ : I) (position : X ≃ Fin N) (a : TableCoordinate Alphabet U)
    (hDegree : task.hasSelectorDegree e)
    (letter : Alphabet ≃ Fin (2 ^ m)) (record : Fin w → Alphabet)
    (hRecord : ∀ p : a.1.val, record p = a.2 p)
    (hCallBank : callBank.Injective) (hCallOutside : ∀ i, 12 ≤ (callBank i).val)
    (hSelectionBank : selectionBank.Injective) (hRowBank : rowBank.Injective) (hProductBank : productBank.Injective)
    (hSelectionRow : ∀ i k, selectionBank i ≠ rowBank k)
    (hSelectionProduct : ∀ i k, selectionBank i ≠ productBank k)
    (hRowProduct : ∀ i k, rowBank i ≠ productBank k)
    (hW : stageFieldDegree j < W)
    (selection : NonrootArraySelection W L (recordCode letter record).val recordBase
      (recordPositionMask a.1.val) w m regions.factors.source (x.comap selectionBank)) :
    let pairs := selectorPairsOfRecord record a.1.val
    let coeff (p : Fin w) (letter : Alphabet) : Fin (maskLength N e) → StageField j :=
      (uniformPaddedSelectorFactor task hD diamond κ position 0 e j p letter).coefficients
    SelectedFactorRowCall W L cost pairs.length regions.factors call slots (fun a => (letter a).val) coeff ready →
    SelectedFactorRowsInput W L pairs.length (maskLength N e) e regions.factors
      (nonrootFactorCountInput (x.comap rowBank) pairs.length) →
    PreparedSelectorProductInputs N regions.scratch regions.descriptors
      regions.factors.descriptors pairs.length regions.identity regions.rank target j
      (nonrootProductCountInput (x.comap productBank) pairs.length) →
    SelectedTableProductLayout regions N e cap pairs.length limit →
    pairs.length ≤ limit → min N (pairs.length * e) ≤ target → target ≤ cap → pairs.length * e ≤ cap →
    Fits W (regions.rank + selectorProductRankBound N cap (limit + 1)) →
    regions.rank + selectorProductRankBound N cap (limit + 1) ≤ L →
    ready ((x.comap rowBank).comap callBank) →
    (∀ u v : Data r, ready u → v.regs = u.regs →
      FrameWords u v regions.factors.source (2 * pairs.length) → ready v) →
    (∀ u v : Data r, ready u → v.regs = u.regs →
      regions.ProductFrame N cap pairs.length limit u v → ready v) →
    ∃ y, ExecBounded W L (nonrootArrayTableProductCode call callBank slots selectionBank rowBank productBank) x y
        (nonrootTableProductTime w N cap limit cost (stageFieldDegree j)) ∧
      ready ((y.comap rowBank).comap callBank) ∧
      y.regs (productBank 35) = target ∧
      y.regs (productBank 36) = maskLength N target ∧
      regions.rank ≤ y.regs (productBank 34) ∧
      y.regs (productBank 34) + maskLength N target = y.regs (productBank 37) ∧
      y.regs (productBank 37) ≤ regions.rank + selectorProductRankBound N cap (limit + 1) ∧
      BitsAt (y.regs (productBank 34)) y.mem
        (maskedTableCoefficientRow task hD diamond κ (selectorOrdinal position target) a) ∧
      (∀ i : Fin 12, i.val < 4 → y.regs (selectionBank i) = x.regs (selectionBank i)) ∧
      (∀ i : Fin 64, 54 ≤ i.val →
        y.regs (productBank i) = (nonrootProductCountInput (x.comap productBank) pairs.length).regs i) ∧
      (∀ q, (∀ i, selectionBank i ≠ q) → (∀ i, rowBank i ≠ q) → (∀ i, productBank i ≠ q) →
        y.regs q = x.regs q) ∧
      NonrootTableProductFrame regions N e cap pairs.length limit x y := by
  intro pairs coeff rowCall hRows hProduct hLayout hCount hCap hTarget hCapSum hFit hBound hReady hPairFrame hReadyFrame
  let words := selectedFactorWords (recordCode letter record).val (recordPositionMask a.1.val) m w
  have hLength : words.length = 2 * pairs.length := by
    have h := congrArg List.length (selector_pair_words_of_record letter record a.1.val)
    simpa only [selector_pair_words_length] using h.symm
  have hWidth : pairs.length ≤ w := by
    have hWordCount := selected_factor_words_length (recordCode letter record).val (recordPositionMask a.1.val) m w
    change words.length = _ at hWordCount
    have hRank := shared_rank_le (recordPositionMask a.1.val) w
    omega
  have hW0 : 0 < W := Nat.zero_lt_of_lt hW
  obtain ⟨u, hu, ⟨huEnd, huWords, huFrame⟩, huRegs⟩ := execBounded_rename_post hSelectionBank
    (nonroot_array_factor_selection_execBounded hW0 selection)
  have huRowRegs : (u.comap rowBank).regs = (x.comap rowBank).regs := by
    funext i
    exact huRegs (rowBank i) (fun k => hSelectionRow k i)
  have huProductRegs : (u.comap productBank).regs = (x.comap productBank).regs := by
    funext i
    exact huRegs (productBank i) (fun k => hSelectionProduct k i)
  have huReady : ready ((u.comap rowBank).comap callBank) := by
    apply hPairFrame _ _ hReady
    · funext i
      exact congrFun huRowRegs (callBank i)
    · intro addr hout
      apply huFrame
      rwa [hLength]
  have hxSource : x.regs (rowBank (nonrootSourceRegister s)) = regions.factors.source := by
    have h := hRows.source
    change (nonrootFactorCountInput (x.comap rowBank) pairs.length).regs (nonrootSourceRegister s) = _ at h
    have hne : nonrootSourceRegister s ≠ nonrootCountRegister s := by
      intro he
      have hv : (0 : ℕ) = 1 := congrArg Fin.val he
      omega
    simpa [nonrootFactorCountInput, Data.set_regs, hne] using h
  have huSource : u.regs (rowBank (nonrootSourceRegister s)) = regions.factors.source :=
    (huRegs _ (fun k => hSelectionRow k _)).trans hxSource
  have huEnd' : u.regs (selectionBank 4) = u.regs (rowBank (nonrootSourceRegister s)) + 2 * pairs.length := by
    change u.regs (selectionBank 4) = regions.factors.source + words.length at huEnd
    rw [huEnd, huSource, hLength]
  have hTwo : Fits W 2 := by
    unfold Fits
    apply (show 2 < 2 ^ 2 by decide).trans_le
    apply Nat.pow_le_pow_right (by decide)
    unfold stageFieldDegree at hW
    omega
  have hDouble : Fits W (2 * pairs.length) := selection.output_fit.of_le (by omega)
  obtain ⟨z, hz, hzRows, hzProduct, hzMem, hzRegs⟩ := nonroot_table_product_counts_exec
    hRowBank hProductBank hSelectionRow hSelectionProduct hRowProduct huEnd' hTwo hDouble
  have hzRowRegs : (z.comap rowBank).regs = (nonrootFactorCountInput (x.comap rowBank) pairs.length).regs := by
    rw [hzRows]
    simp only [nonrootFactorCountInput, Data.set_regs, huRowRegs]
  have hzProductRegs : (z.comap productBank).regs = (nonrootProductCountInput (x.comap productBank) pairs.length).regs := by
    rw [hzProduct]
    simp only [nonrootProductCountInput, Data.set_regs, huProductRegs]
  have hRows' : SelectedFactorRowsInput W L pairs.length (maskLength N e) e regions.factors (z.comap rowBank) :=
    ⟨hzRowRegs.symm ▸ hRows.source, hzRowRegs.symm ▸ hRows.count_eq, hzRowRegs.symm ▸ hRows.row,
      hzRowRegs.symm ▸ hRows.descriptor, hzRowRegs.symm ▸ hRows.stride_eq, hzRowRegs.symm ▸ hRows.cap_eq,
      hRows.source_fit, hRows.rows_fit, hRows.descriptors_fit,
      hRows.source_bound, hRows.rows_bound, hRows.descriptors_bound,
      hRows.rows_source, hRows.descriptors_source, hRows.descriptors_rows,
      hRows.scratch_source, hRows.scratch_rows, hRows.scratch_descriptors⟩
  have hProduct' : PreparedSelectorProductInputs N regions.scratch regions.descriptors regions.factors.descriptors
      pairs.length regions.identity regions.rank target j (z.comap productBank) :=
    ⟨hzProductRegs.symm ▸ hProduct.ambient, hzProductRegs.symm ▸ hProduct.scratch_eq,
      hzProductRegs.symm ▸ hProduct.descriptor, hzProductRegs.symm ▸ hProduct.metadata,
      hzProductRegs.symm ▸ hProduct.count_eq, hzProductRegs.symm ▸ hProduct.identity, hzProductRegs.symm ▸ hProduct.rank,
      hzProductRegs.symm ▸ hProduct.target_eq, hzProductRegs.symm ▸ hProduct.modulus, hzProductRegs.symm ▸ hProduct.degree⟩
  have hzReady : ready ((z.comap rowBank).comap callBank) := by
    rw [hzRows]
    unfold nonrootFactorCountInput
    rw [Data.comap_set_of_forall_ne]
    · exact huReady
    · intro i he
      have hv : (callBank i).val = 1 := congrArg Fin.val he
      have hi := hCallOutside i
      omega
  have hzWords : Block.HoldsList regions.factors.source words z.mem := hzMem.symm ▸ huWords
  obtain ⟨y, hy, hyReady, hyCap, hySize, hyLo, hyEnd, hyBound, hyBits, hyInput, hyOuter, hyFrame⟩ :=
    selected_table_product_execBounded task hD diamond κ position a hDegree letter record hRecord
      hCallBank hCallOutside hRowBank hProductBank hRowProduct hW rowCall hRows' hProduct' hLayout
      hCount hCap hTarget hCapSum hFit hBound hzWords hzReady hReadyFrame
  have hRun : ExecBounded W L (nonrootArrayTableProductCode call callBank slots selectionBank rowBank productBank) x y
      (nonrootTableProductTime w N cap limit cost (stageFieldDegree j)) :=
    (hu.seq (hz.seq hy)).mono (by unfold nonrootTableProductTime; omega)
  refine ⟨y, hRun, hyReady, hyCap, hySize, hyLo, hyEnd, hyBound, hyBits, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hne : selectionBank i ≠ selectionBank 5 := by
      intro he
      have hv : i.val = 5 := congrArg Fin.val (hSelectionBank he)
      omega
    have hpres : nonrootArrayFactorSelectionCode.Preserves i :=
      (show ∀ i : Fin 12, i.val < 4 → nonrootArrayFactorSelectionCode.Preserves i by decide) i hi
    exact (hyOuter _ (fun k => (hSelectionRow i k).symm) (fun k => (hSelectionProduct i k).symm)).trans
      ((hzRegs _ (hSelectionRow i _) hne (hSelectionProduct i _)).trans
      (hu.regs_eq (Code.preserves_rename hSelectionBank hpres)))
  · intro i hi
    exact (hyInput i hi).trans (congrFun hzProductRegs i)
  · intro q hs hr hp
    exact (hyOuter q hr hp).trans ((hzRegs q (hr _).symm (hs _).symm (hp _).symm).trans (huRegs q hs))
  · intro addr hs hr hd hsc hi hw hp hk
    have hOut : addr < regions.factors.source ∨ regions.factors.source + words.length ≤ addr := by
      rwa [hLength]
    exact (hyFrame addr hr hd hsc hi hw hp hk).trans ((congrFun hzMem addr).trans (huFrame addr hOut))

end DesignPIR.Lib.RTreeTime
