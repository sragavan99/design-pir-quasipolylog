import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.RTreeTime.DirectWeightStage
import DesignPIR.Lib.TreeServers.CanonicalRootSelector

/-! The binary root's selected positions and letters can span two physical words. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr TreeBuild TreeClient TreeMain TreeServers Tables SummariesAlt

open private selected_factor_words_length_le from DesignPIR.Lib.TreeServers.FactorSelection

private def wideRootMaskBank : Fin 7 → Fin 67 := ![9, 57, 53, 5, 8, 10, 11]
private def wideRootRecordBank : Fin 7 → Fin 67 := ![11, 56, 52, 5, 8, 9, 10]

private def wideRootSelectionSetup : Code Basis.standard 67 :=
  .seq (.op (.copy 4 60)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (.const 7 0)) (.op (.width 8))

private def wideRootSelectionWrite : Code Basis.standard 67 :=
  .seq (.op (.store 4 5)) <|
  .seq (.op (.bin .add 4 4 6)) <|
  .seq (.op (.store 4 11)) (.op (.bin .add 4 4 6))

private def wideRootSelectionBody : Code Basis.standard 67 :=
  .seq (readTwoWordBitCode.rename wideRootMaskBank) <|
  .seq (.branch (.eq 9 7) (.op (.copy 4 4))
    (.seq (readTwoWordBitCode.rename wideRootRecordBank) wideRootSelectionWrite))
    (.op (.bin .add 5 5 6))

/-- Read two-word binary record and mask pairs and write the selected factors in ascending
position order. Input registers 56/52 and 57/53 are low/high limbs. Registers 58 and
60 hold the logical width and pair base. Register 4 returns the end of the array. -/
def wideRootSelectionCode : Code Basis.standard 67 :=
  .seq wideRootSelectionSetup (.loop (.lt 5 58) wideRootSelectionBody)

private structure WideRootSelectionState (W N out i : ℕ) (origin x : Data 67) : Prop where
  regs : ∀ k : Fin 67, k.val ∈ [52, 53, 56, 57, 58] → x.regs k = origin.regs k
  limit : x.regs 58 = N
  cursor : x.regs 5 = i
  destination : x.regs 4 = out
  one : x.regs 6 = 1
  zero : x.regs 7 = 0
  width : x.regs 8 = W

private theorem WideRootSelectionState.frame {W N out i : ℕ} {origin x y : Data 67}
    (hx : WideRootSelectionState W N out i origin x)
    (h : ∀ k : Fin 67, k.val ∈ [4, 5, 6, 7, 8, 52, 53, 56, 57, 58] → y.regs k = x.regs k) :
    WideRootSelectionState W N out i origin y := by
  refine ⟨fun k hk => (h k ?_).trans (hx.regs k hk),
    (h 58 (by decide)).trans hx.limit, (h 5 (by decide)).trans hx.cursor,
    (h 4 (by decide)).trans hx.destination, (h 6 (by decide)).trans hx.one,
    (h 7 (by decide)).trans hx.zero, (h 8 (by decide)).trans hx.width⟩
  simp only [List.mem_cons, List.not_mem_nil] at hk ⊢
  tauto

private theorem wide_root_selection_setup {W L N base : ℕ} (x : Data 67)
    (hW : 0 < W) (hN : x.regs 58 = N) (hBase : x.regs 60 = base) :
    ∃ y, ExecBounded W L wideRootSelectionSetup x y 5 ∧
      WideRootSelectionState W N base 0 x y ∧ y.mem = x.mem := by
  have h0 := fits_zero W
  have h1 := fits_one hW.ne'
  obtain ⟨y, hy, hy4, hy5, hy6, hy7, hy8, hMem⟩ : ∃ y, Exec W wideRootSelectionSetup x y 5 ∧
      y.regs 4 = base ∧ y.regs 5 = 0 ∧ y.regs 6 = 1 ∧ y.regs 7 = 0 ∧ y.regs 8 = W ∧
      y.mem = x.mem := by
    unfold wideRootSelectionSetup
    wram_exec [h0, h1, hBase]
    wram_simp [hBase]
  have hKeep : ∀ k : Fin 67, k.val ∈ [52, 53, 56, 57, 58] → wideRootSelectionSetup.Preserves k := by decide
  have hPreserve (k : Fin 67) (hk : k.val ∈ [52, 53, 56, 57, 58]) := hy.regs_eq (hKeep k hk)
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within,
    ⟨hPreserve, (hPreserve 58 (by decide)).trans hN, hy5, hy4, hy6, hy7, hy8⟩, hMem⟩

private theorem wide_root_selection_bit {W L N out i : ℕ} {origin x : Data 67}
    (record : Bool) (hx : WideRootSelectionState W N out i origin x) (hW : 0 < W) (hi : Fits W i)
    (hMaskLow : Fits W (origin.regs 57)) (hMaskHigh : Fits W (origin.regs 53))
    (hRecordLow : Fits W (origin.regs 56)) (hRecordHigh : Fits W (origin.regs 52)) :
    let bank := if record then wideRootRecordBank else wideRootMaskBank
    ∃ y, ExecBounded W L (readTwoWordBitCode.rename bank) x y 6 ∧
      y.regs (bank 0) = wordBit (twoWordValue W (origin.regs (bank 1)) (origin.regs (bank 2))) i ∧
      WideRootSelectionState W N out i origin y ∧ y.mem = x.mem := by
  dsimp only
  let bank := if record then wideRootRecordBank else wideRootMaskBank
  have hInjective : bank.Injective := by cases record <;> decide
  have hLow : Fits W ((x.comap bank).regs 1) := by
    cases record
    · exact (hx.regs 57 (by decide)).symm ▸ hMaskLow
    · exact (hx.regs 56 (by decide)).symm ▸ hRecordLow
  have hHigh : Fits W ((x.comap bank).regs 2) := by
    cases record
    · exact (hx.regs 53 (by decide)).symm ▸ hMaskHigh
    · exact (hx.regs 52 (by decide)).symm ▸ hRecordHigh
  have hWidth : (x.comap bank).regs 4 = W := by cases record <;> exact hx.width
  have hIndex : (x.comap bank).regs 3 = i := by cases record <;> exact hx.cursor
  have hPair (k : Fin 7) (hk : k = 1 ∨ k = 2) : x.regs (bank k) = origin.regs (bank k) := by
    cases record <;> rcases hk with rfl | rfl <;> apply hx.regs <;> decide
  obtain ⟨a, ha, hValue, _, hMem⟩ :=
    read_two_word_bit_code_exec (x.comap bank) hW hWidth hLow hHigh (hIndex.symm ▸ hi)
  have hRead : ∃ y, ExecBounded W L (readTwoWordBitCode.rename bank) x y 6 ∧
      y.regs (bank 0) = wordBit (twoWordValue W (origin.regs (bank 1)) (origin.regs (bank 2))) i ∧
      y.mem = x.mem := by
    let y := a.extend bank x
    refine ⟨y, ExecBounded.of_execWithin_regOnly ?_ (ha.rename hInjective), ?_, hMem⟩
    · cases record <;> decide
    · rw [show y.regs (bank 0) = a.regs 0 from hInjective.extend_apply .., hValue]
      rw [Data.comap_regs, Data.comap_regs, hPair 1 (.inl rfl), hPair 2 (.inr rfl), hIndex]
  obtain ⟨y, hy, hVal, hyMem⟩ := hRead
  have preserves : ∀ k : Fin 67, k.val ∈ [4, 5, 6, 7, 8, 52, 53, 56, 57, 58] →
      (readTwoWordBitCode.rename bank).Preserves k := by cases record <;> decide
  exact ⟨y, hy, hVal, hx.frame (fun k hk => hy.regs_eq (preserves k hk)), hyMem⟩

private theorem wide_root_selection_write {W L N out i value : ℕ} {origin x : Data 67}
    (hx : WideRootSelectionState W N out i origin x) (hValue : x.regs 11 = value)
    (hFits : Fits W (out + 2)) (hBelow : out + 2 ≤ L) :
    ∃ y, ExecBounded W L wideRootSelectionWrite x y 4 ∧
      WideRootSelectionState W N (out + 2) i origin y ∧
      y.mem = Function.update (Function.update x.mem out i) (out + 1) value := by
  let a := x.write out i
  let b := a.set 4 (out + 1)
  let c := b.write (out + 1) value
  let y := c.set 4 (out + 2)
  have ha : ExecBounded W L (.op (.store 4 5) : Code Basis.standard 67) x a 1 := by
    simpa only [a, hx.destination, hx.cursor] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := x) (a := 4) (s := 5)
        (hx.destination.symm ▸ (by omega : out < L)))
  have hb : ExecBounded W L (.op (.bin .add 4 4 6) : Code Basis.standard 67) a b 1 := by
    have hAdd : BinOp.add.eval (a.regs 4) (a.regs 6) = out + 1 := by
      simp [a, Data.write_regs, hx.destination, hx.one, BinOp.eval]
    dsimp only [b]
    rw [← hAdd]
    exact ExecBounded.bin (hAdd.symm ▸ hFits.of_le (by omega))
  have hAddr : b.regs 4 = out + 1 := Data.set_regs_self ..
  have hLetter : b.regs 11 = value := (Data.set_regs_of_ne (by decide) _).trans hValue
  have hc : ExecBounded W L (.op (.store 4 11) : Code Basis.standard 67) b c 1 := by
    simpa only [c, hAddr, hLetter] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := b) (a := 4) (s := 11)
        (hAddr.symm ▸ (by omega : out + 1 < L)))
  have hy : ExecBounded W L (.op (.bin .add 4 4 6) : Code Basis.standard 67) c y 1 := by
    have hAdd : BinOp.add.eval (c.regs 4) (c.regs 6) = out + 2 := by
      simp [c, b, a, Data.set, Data.write, BinOp.eval, hx.one, Nat.add_assoc]
    dsimp only [y]
    rw [← hAdd]
    exact ExecBounded.bin (hAdd.symm ▸ hFits)
  have hRun : ExecBounded W L wideRootSelectionWrite x y 4 := ha.seq (hb.seq (hc.seq hy))
  have hKeep : ∀ k : Fin 67, k.val ∈ [5, 6, 7, 8, 52, 53, 56, 57, 58] →
      wideRootSelectionWrite.Preserves k := by decide
  have hf (k : Fin 67) (hk : k.val ∈ [5, 6, 7, 8, 52, 53, 56, 57, 58]) :=
    hRun.regs_eq (hKeep k hk)
  refine ⟨y, hRun, ⟨fun k hk => (hf k ?_).trans (hx.regs k hk),
    (hf 58 (by decide)).trans hx.limit, (hf 5 (by decide)).trans hx.cursor,
    Data.set_regs_self .., (hf 6 (by decide)).trans hx.one, (hf 7 (by decide)).trans hx.zero,
    (hf 8 (by decide)).trans hx.width⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil] at hk ⊢
  tauto

private theorem wide_root_selection_advance {W L N out i : ℕ} {origin x : Data 67}
    (hx : WideRootSelectionState W N out i origin x) (hi : Fits W (i + 1)) :
    ∃ y, ExecBounded W L (.op (.bin .add 5 5 6) : Code Basis.standard 67) x y 1 ∧
      WideRootSelectionState W N out (i + 1) origin y ∧ y.mem = x.mem := by
  let y := x.set 5 (i + 1)
  have hAdd : BinOp.add.eval (x.regs 5) (x.regs 6) = i + 1 := by
    rw [hx.cursor, hx.one]
    rfl
  have hy : ExecBounded W L (.op (.bin .add 5 5 6) : Code Basis.standard 67) x y 1 := by
    dsimp only [y]
    rw [← hAdd]
    exact ExecBounded.bin (hAdd.symm ▸ hi)
  have hf (k : Fin 67) (hk : k ≠ 5) : y.regs k = x.regs k := Data.set_regs_of_ne hk _
  refine ⟨y, hy, ⟨fun k hk => (hf k ?_).trans (hx.regs k hk),
    (hf 58 (by decide)).trans hx.limit, Data.set_regs_self .., (hf 4 (by decide)).trans hx.destination,
    (hf 6 (by decide)).trans hx.one, (hf 7 (by decide)).trans hx.zero, (hf 8 (by decide)).trans hx.width⟩, rfl⟩
  rintro rfl
  contradiction

private theorem wide_root_selection_step {W L N out i : ℕ} {origin x : Data 67}
    (hx : WideRootSelectionState W N out i origin x) (hW : 0 < W) (hi : Fits W (i + 1))
    (hMaskLow : Fits W (origin.regs 57)) (hMaskHigh : Fits W (origin.regs 53))
    (hRecordLow : Fits W (origin.regs 56)) (hRecordHigh : Fits W (origin.regs 52))
    (hFits : Fits W (out + 2)) (hBelow : out + 2 ≤ L) :
    let mask := twoWordValue W (origin.regs 57) (origin.regs 53)
    let record := twoWordValue W (origin.regs 56) (origin.regs 52)
    let extra := if mask.testBit i then 2 else 0
    ∃ y, ExecBounded W L wideRootSelectionBody x y 19 ∧
      WideRootSelectionState W N (out + extra) (i + 1) origin y ∧
      y.mem = if mask.testBit i then
        Function.update (Function.update x.mem out i) (out + 1) (recordDigit record 1 i) else x.mem := by
  dsimp only
  let mask := twoWordValue W (origin.regs 57) (origin.regs 53)
  let record := twoWordValue W (origin.regs 56) (origin.regs 52)
  obtain ⟨a, ha, haTest, haState, haMem⟩ :=
    wide_root_selection_bit (L := L) false hx hW (hi.of_le (Nat.le_succ _))
      hMaskLow hMaskHigh hRecordLow hRecordHigh
  change a.regs 9 = wordBit mask i at haTest
  have hEq : (Cond.eq (9 : Fin 67) 7).Holds a ↔ mask.testBit i = false := by
    rw [Cond.holds_eq, haTest, haState.zero, test_bit_eq_decide_word_bit]
    have hBit := word_bit_lt mask i
    rcases (show wordBit mask i = 0 ∨ wordBit mask i = 1 by omega) with hb | hb <;> simp [hb]
  cases hTest : mask.testBit i with
  | false =>
    have hIdle : ExecBounded (B := Basis.standard) W L (.op (.copy 4 4)) a a 1 := by
      simpa [Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a) (d := 4) (s := 4))
    obtain ⟨y, hy, hyState, hyMem⟩ := wide_root_selection_advance (L := L) haState hi
    have hRun : ExecBounded W L wideRootSelectionBody x y (6 + (1 + 1) + 1) :=
      ha.seq ((hIdle.branch_pos (hEq.mpr hTest)).seq hy)
    exact ⟨y, hRun.mono (by decide), by simpa only [hTest, Bool.false_eq_true, ite_false, Nat.add_zero]
      using hyState, by simp only [Bool.false_eq_true, ite_false, hyMem, haMem]⟩
  | true =>
    obtain ⟨b, hb, hbValue, hbState, hbMem⟩ :=
      wide_root_selection_bit (L := L) true haState hW (hi.of_le (Nat.le_succ _))
        hMaskLow hMaskHigh hRecordLow hRecordHigh
    have hDigit : b.regs 11 = recordDigit record 1 i := by
      change b.regs 11 = wordBit record i at hbValue
      simpa [recordDigit, wordBit] using hbValue
    obtain ⟨c, hc, hcState, hcMem⟩ := wide_root_selection_write hbState hDigit hFits hBelow
    obtain ⟨y, hy, hyState, hyMem⟩ := wide_root_selection_advance (L := L) hcState hi
    have hUsed : ¬ (Cond.eq (9 : Fin 67) 7).Holds a := by simp [hEq, hTest]
    have hRun : ExecBounded W L wideRootSelectionBody x y (6 + (6 + 4 + 2) + 1) :=
      ha.seq (((hb.seq hc).branch_neg hUsed).seq hy)
    exact ⟨y, hRun, by simpa only [hTest, ite_true] using hyState,
      by simp only [ite_true, hyMem, hcMem, hbMem, haMem, record]⟩

/-- The root selection emits the same logical factor rows as the single-word selector. -/
theorem wide_root_selection_execBounded {W L N base : ℕ} {x : Data 67}
    (hW : 0 < W) (hN : x.regs 58 = N) (hBase : x.regs 60 = base)
    (hMaskLow : Fits W (x.regs 57)) (hMaskHigh : Fits W (x.regs 53))
    (hRecordLow : Fits W (x.regs 56)) (hRecordHigh : Fits W (x.regs 52))
    (hFit : Fits W (base + 2 * N)) (hBelow : base + 2 * N ≤ L) :
    let record := twoWordValue W (x.regs 56) (x.regs 52)
    let mask := twoWordValue W (x.regs 57) (x.regs 53)
    ∃ y, ExecBounded W L wideRootSelectionCode x y (21 * N + 7) ∧
      let row := selectedFactorWords record mask 1 N
      y.regs 4 = base + row.length ∧ Block.HoldsList base row y.mem ∧
      ∀ k, k < base ∨ base + row.length ≤ k → y.mem k = x.mem k := by
  dsimp only
  let record := twoWordValue W (x.regs 56) (x.regs 52)
  let mask := twoWordValue W (x.regs 57) (x.regs 53)
  let rows := selectedFactorWords record mask 1
  obtain ⟨a, ha, haState, haMem⟩ := wide_root_selection_setup (L := L) x hW hN hBase
  let P (i : ℕ) (s : Data 67) :=
    WideRootSelectionState W N (base + (rows i).length) i x s ∧
    Block.HoldsList base (rows i) s.mem ∧
    ∀ k, k < base ∨ base + (rows i).length ≤ k → s.mem k = x.mem k
  have hStart : P 0 a := ⟨haState, Block.holdsList_nil base a.mem, fun k _ => congrFun haMem k⟩
  have hStep (i : ℕ) (s : Data 67) (hs : P i s) (hi : i < N) :
      ∃ y, ExecBounded W L wideRootSelectionBody s y 19 ∧ P (i + 1) y := by
    have hLen := selected_factor_words_length_le record mask 1 i
    have hDest : base + (rows i).length + 2 ≤ base + 2 * N := by dsimp only [rows]; omega
    obtain ⟨y, hy, hyState, hyMem⟩ := wide_root_selection_step hs.1 hW (hFit.of_le (by omega))
      hMaskLow hMaskHigh hRecordLow hRecordHigh (hFit.of_le hDest) (hDest.trans hBelow)
    refine ⟨y, hy, ?_⟩
    have hRows : rows (i + 1) = rows i ++ if mask.testBit i then [i, recordDigit record 1 i] else [] := rfl
    change WideRootSelectionState W N (base + (rows i).length + if mask.testBit i then 2 else 0)
      (i + 1) x y at hyState
    change y.mem = if mask.testBit i then
      Function.update (Function.update s.mem (base + (rows i).length) i) (base + (rows i).length + 1)
        (recordDigit record 1 i) else s.mem at hyMem
    cases ht : mask.testBit i with
    | false =>
      simp only [ht, Bool.false_eq_true, ite_false, List.append_nil] at hRows hyState hyMem
      exact ⟨by simpa [hRows] using hyState, hRows.symm ▸ hyMem.symm ▸ hs.2.1,
        fun k hk => (congrFun hyMem k).trans (hs.2.2 k (by simpa [hRows] using hk))⟩
    | true =>
      simp only [ht, ite_true] at hRows hyState hyMem
      refine ⟨by simpa only [hRows, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
        using hyState, ?_, ?_⟩
      · rw [hRows, Block.holdsList_append_iff]
        refine ⟨?_, ?_⟩
        · intro p
          apply Eq.trans _ (hs.2.1 p)
          change y.mem (base + p.val) = s.mem (base + p.val)
          have hp : p.val < (rows i).length := p.isLt
          rw [hyMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · intro p
          fin_cases p <;> simp [hyMem, Block.read]
      · intro k hk
        have hLength : (rows (i + 1)).length = (rows i).length + 2 := by simp [hRows]
        rw [hLength] at hk
        rw [hyMem, Function.update_of_ne (by rcases hk with h | h <;> omega),
          Function.update_of_ne (by rcases hk with h | h <;> omega)]
        exact hs.2.2 k (hk.imp id (by omega))
  let I (remaining : ℕ) (_ : Unit) (s : Data 67) := remaining ≤ N ∧ P (N - remaining) s
  have hI : I N () a := ⟨le_rfl, by simpa using hStart⟩
  obtain ⟨y, hy, hyI⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt 5 58) (code := wideRootSelectionBody) (C := 0) (D := 19) I id (fun _ => 0)
    (by intro s z hz; simp [Cond.holds_lt, hz.2.1.cursor, hz.2.1.limit])
    (by
      intro rem s z hz
      have hRem := hz.1
      have hi : N - (rem + 1) < N := by omega
      refine ⟨Cond.holds_lt.mpr (by rw [hz.2.1.cursor, hz.2.1.limit]; exact hi), ?_⟩
      obtain ⟨u, hu, huI⟩ := hStep _ _ hz.2 hi
      have hNext : N - (rem + 1) + 1 = N - rem := by omega
      exact ⟨u, by simpa using hu, ⟨by omega, by simpa only [hNext] using huI⟩⟩)
    (s := ()) hI
  have hyFinal : P N y := by simpa only [Nat.sub_zero] using hyI.2
  exact ⟨y, (ha.seq hy).mono (by simp; omega), hyFinal.1.destination, hyFinal.2⟩


open private rootWidth root_pairs_length root_factor_span root_mask_zero root_factors_product
  rootFactorSetup rootProductSetup rootWriteIdentity rootFactorBank rootProductBank root_factor_setup_exec
  root_product_setup_exec root_write_identity_exec root_plan_output root_count_rank_bound root_count_time_bound
  from DesignPIR.Lib.TreeServers.RootSelectorProduct

/-- The original affine row and convolution stages operate on the wide selector's pairs. -/
def wideRootSelectorProductCode : Code Basis.standard 67 :=
  .seq wideRootSelectionCode <|
  .seq rootFactorSetup <|
  .seq (rootSelectorFactorsCode.rename rootFactorBank) <|
  .seq rootProductSetup <|
  .seq rootWriteIdentity (selectorProductCode.rename rootProductBank)

/-- The extra work is confined to reading the two physical limbs at each position. -/
def wideRootSelectorProductTime (N cap degree : ℕ) : ℕ :=
  21 * N + 7 + rootSelectorFactorsBudget N cap + selectorProductTimeBound N cap (cap + 1) degree + 23

/-- The root product uses the original scalar and workspace registers and two word pairs. -/
structure WideRootSelectorProductInputs (W record mask N cap pairBase rowBase metaBase oneBase scratch
    desc rankBase j : ℕ) (x : Data 67) : Prop where
  native : RootSelectorProductInputs (x.regs 56) (x.regs 57) N cap pairBase rowBase metaBase oneBase
    scratch desc rankBase j x
  record : twoWordValue W (x.regs 56) (x.regs 52) = record
  mask : twoWordValue W (x.regs 57) (x.regs 53) = mask
  recordLow : Fits W (x.regs 56)
  recordHigh : Fits W (x.regs 52)
  maskLow : Fits W (x.regs 57)
  maskHigh : Fits W (x.regs 53)

private theorem wide_root_selector_input_preserved (r : Fin 67) (hr : 56 ≤ r.val) :
    wideRootSelectorProductCode.Preserves r :=
  (show ∀ i : Fin 67, 56 ≤ i.val → wideRootSelectorProductCode.Preserves i from by decide) r hr

set_option maxHeartbeats 1100000 in
/-- The two-word record and mask produce the same frozen colex coefficient row. -/
theorem wide_root_selector_product_execBounded
    {n j W L cap pairBase rowBase metaBase oneBase scratch cells desc rankBase : ℕ}
    {U : Finset (Finset (Fin (rootWidth n)))} {x : Data 67}
    (record : Fin (rootWidth n) → F2) (a : TableCoordinate F2 U)
    (hAgree : ∀ p : a.1.val, record p = a.2 p) (hCard : a.1.val.card ≤ cap)
    (hW : stageFieldDegree j < W)
    (hLayout : RootSelectorProductWorkspace (rootWidth n) cap pairBase rowBase metaBase oneBase scratch cells desc rankBase)
    (hFit : Fits W (rootSelectorProductEnd (rootWidth n) cap rankBase))
    (hBound : rootSelectorProductEnd (rootWidth n) cap rankBase ≤ L)
    (hInput : WideRootSelectorProductInputs W (recordCode rootLetterCoord record).val (recordPositionMask a.1.val)
      (rootWidth n) cap pairBase rowBase metaBase oneBase scratch desc rankBase j x) :
    ∃ y, ExecBounded W L wideRootSelectorProductCode x y (wideRootSelectorProductTime (rootWidth n) cap (stageFieldDegree j)) ∧
      y.regs 35 = cap ∧ y.regs 36 = maskLength (rootWidth n) cap ∧
      rankBase ≤ y.regs 34 ∧ y.regs 34 + maskLength (rootWidth n) cap = y.regs 37 ∧
      y.regs 37 ≤ rootSelectorProductEnd (rootWidth n) cap rankBase ∧
      BitsAt (y.regs 34) y.mem (maskedTableCoefficientRow (rootTask n) le_rfl 0 ()
        (selectorOrdinal (Equiv.refl _) cap) a) ∧
      (∀ i : Fin 67, 56 ≤ i.val → y.regs i = x.regs i) ∧
      ∀ addr, addr < pairBase ∨ rootSelectorProductEnd (rootWidth n) cap rankBase ≤ addr → y.mem addr = x.mem addr := by
  let N := rootWidth n
  let pairs := rootSelectorPairsOfRecord record a.1.val
  let count := pairs.length
  let stop := metaBase + 2 * count
  let initial : List (SelectorFactor N j) := rootSelectorFactors n j rowBase pairs
  let factors := initial ++ [constantSelectorFactor oneBase 1]
  let finish := rootSelectorProductEnd N cap rankBase
  have hCountCard : count = a.1.val.card := root_pairs_length record a.1.val
  have hCount : count ≤ cap := hCountCard.trans_le hCard
  have hCountN : count ≤ N := hCountCard.trans_le (by simpa using Finset.card_le_univ a.1.val)
  have hInitLength : initial.length = count := root_selector_factors_length pairs
  have hFactorLen : factors.length = count + 1 := by
    rw [show factors = initial ++ [constantSelectorFactor oneBase 1] from rfl, List.length_append, hInitLength]
    rfl
  have hSum : (initial.map SelectorFactor.cap).sum = count := root_selector_factors_cap_sum_eq_length pairs
  have hTotal : 0 + (factors.map SelectorFactor.cap).sum ≤ cap := by
    simpa [factors, constantSelectorFactor, hSum] using hCount
  have hc : SelectorPrepCaps cap 0 factors := selector_prep_caps_append_one initial
    (by rw [Nat.zero_add, hSum]; exact (min_le_right N count).trans hCount)
  have hn : factors ≠ [] := by simp [factors]
  let product := selectorPrepPlan cap 0 oneBase rankBase factors hc
  change Fits W finish at hFit
  change finish ≤ L at hBound
  change RootSelectorProductWorkspace N cap pairBase rowBase metaBase oneBase scratch cells desc rankBase at hLayout
  obtain ⟨hPairsEnd, hRowsEnd, hMetaEnd, hOneEnd, hSpace, hScratchEnd, hDescEnd⟩ := hLayout
  have hRankFinish : rankBase ≤ finish := Nat.le_add_right ..
  have hPairEnd : pairBase + 2 * N ≤ finish := by omega
  have hRowEnd : rowBase + count * (N + 1) ≤ metaBase :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCount) _).trans hRowsEnd
  have hMetaStop : stop + 2 ≤ oneBase := by
    dsimp [stop]
    omega
  have hOneRank : oneBase + 1 ≤ finish := by omega
  have hStride : Fits W (N + 1) := hFit.of_le (show N + 1 ≤ finish by omega)
  have hFitTwo : Fits W 2 := by
    have hDegree : 4 ≤ stageFieldDegree j := by unfold stageFieldDegree; omega
    exact (show 2 < 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hFitOne : Fits W 1 := hFitTwo.of_le (by decide)
  obtain ⟨u, hu, huPtr, huWords, huFrame⟩ := wide_root_selection_execBounded (L := L)
    (Nat.zero_lt_of_lt hW) hInput.native.width_reg hInput.native.pair_reg hInput.maskLow hInput.maskHigh
    hInput.recordLow hInput.recordHigh (hFit.of_le hPairEnd) (hPairEnd.trans hBound)
  have hPairWords : rootSelectorPairWords pairs = selectedFactorWords
      (recordCode rootLetterCoord record).val (recordPositionMask a.1.val) 1 N :=
    root_selector_pair_words_of_record rootLetterCoord (fun _ => rfl) record a.1.val
  rw [hInput.record, hInput.mask, ← hPairWords] at huPtr huWords huFrame
  rw [root_selector_pair_words_length] at huPtr huFrame
  have huPair : u.regs 60 = pairBase := (hu.regs_eq (by decide)).trans hInput.native.pair_reg
  obtain ⟨v, hv, hvPair, hvCount, hvRow, hvMeta, hvN, hvMem⟩ := root_factor_setup_exec (count := count) u
    ((show u.regs 4 = pairBase + 2 * count from huPtr).trans (by rw [huPair])) hFitTwo
    (hFit.of_le (show 2 * count ≤ finish by omega))
  have hBeforeFactors := hu.seq hv
  have hvPair' : v.regs 0 = pairBase := hvPair.trans huPair
  have hvRow' : v.regs 2 = rowBase := hvRow.trans ((hu.regs_eq (by decide)).trans hInput.native.row_reg)
  have hvMeta' : v.regs 3 = metaBase := hvMeta.trans ((hu.regs_eq (by decide)).trans hInput.native.metadata_reg)
  have hvN' : v.regs 4 = N := hvN.trans ((hu.regs_eq (by decide)).trans hInput.native.width_reg)
  have hPairExact : pairBase + 2 * count ≤ rowBase := (Nat.add_le_add_left (Nat.mul_le_mul_left _ hCountN) _).trans hPairsEnd
  have hFitRow : Fits W (rowBase + count * (N + 1)) := hFit.of_le (show rowBase + count * (N + 1) ≤ finish by omega)
  have hFitMeta : Fits W (stop + 2) := hFit.of_le (show stop + 2 ≤ finish by omega)
  have hStopL : stop + 2 ≤ L := (show stop + 2 ≤ finish by omega).trans hBound
  have hPairFit : Fits W (pairBase + 2 * count) := hFit.of_le (show pairBase + 2 * count ≤ finish by omega)
  obtain ⟨w, hw, ⟨hwRows, hwMeta, hwReg, hwFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (Fin.castLE_injective (show 21 ≤ 67 by decide)) (x := v)
    (root_selector_factors_execBounded (j := j) (x := v.comap rootFactorBank) pairs (Nat.zero_lt_of_lt hW)
      hvPair' hvCount hvRow' hvMeta' hvN' hStride hPairFit hFitRow (hFitMeta.of_le (by omega))
      ((show pairBase + 2 * count ≤ finish by omega).trans hBound)
      ((show rowBase + count * (N + 1) ≤ finish by omega).trans hBound)
      ((show stop ≤ finish by omega).trans hBound)
      (Or.inr hPairExact) (Or.inr (hPairExact.trans (by omega))) (Or.inr hRowEnd) (by
        change Block.HoldsList pairBase (rootSelectorPairWords pairs) v.mem
        rw [hvMem]
        exact huWords))
  have hBeforeProduct := hBeforeFactors.seq hw
  have hwCount : w.regs 1 = count := (hwReg 1 (by decide)).trans hvCount
  obtain ⟨b, hb, hbRegs, hbOne, hbMem⟩ := root_product_setup_exec (N := N) (metaBase := metaBase)
    (one := oneBase) (scratch := scratch) (desc := desc) (rank := rankBase) (cap := cap) w hwCount
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.native.width_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.native.metadata_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.native.identity_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.native.scratch_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.native.desc_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.native.rank_reg)
    ((hBeforeProduct.regs_eq (by decide)).trans hInput.native.cap_reg) hFitOne (hFitMeta.of_le (by omega))
  obtain ⟨c, hwrite, hcStop, hcMem⟩ := root_write_identity_exec b
    hbRegs.factor_end_eq hbRegs.left_base_eq hbRegs.left_cap_eq hbOne hFitMeta hStopL
    (show oneBase < L by omega)
  have hBeforeRun := hBeforeProduct.seq (hb.seq hwrite)
  have hcRegs : SelectorPrepRegisters N scratch desc metaBase (metaBase + 2 * factors.length) oneBase 0 rankBase cap
      ((c.comap rootProductBank).comap selectorProductPrepBank) := by
    constructor
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.ambient_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.scratch_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.descriptor_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.factor_eq
    · rw [show ((c.comap rootProductBank).comap selectorProductPrepBank).regs 33 = c.regs 33 from rfl,
        hcStop, hFactorLen]
      omega
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.left_base_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.left_cap_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.left_size_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.frontier_eq
    · exact (hwrite.regs_eq (by decide)).trans hbRegs.target_eq
  have hcOne : c.mem oneBase = 1 := by rw [hcMem, Data.write_mem_self]
  have hcKeep (addr : ℕ) (h0 : addr ≠ stop) (h1 : addr ≠ stop + 1) (hOne : addr ≠ oneBase) :
      c.mem addr = w.mem addr := by
    rw [hcMem, Data.write_mem_of_ne hOne, Data.write_mem_of_ne h1, Data.write_mem_of_ne h0, hbMem]
  have hMaskZero := root_mask_zero N
  have hcRows : SelectorFactorsAt factors c.mem := by
    intro f hf i
    rcases List.mem_append.mp hf with h | h
    · have hend : f.base + maskLength N f.cap ≤ rowBase + count * (N + 1) :=
        (root_factor_span pairs rowBase f h).2
      have hAddr : f.base + i.val < metaBase := (Nat.add_lt_add_left i.isLt _).trans_le (hend.trans hRowEnd)
      exact (hcKeep _ (by omega) (by omega) (by omega)).trans (hwRows f h i)
    · rw [List.mem_singleton] at h
      subst f
      have hi : i.val < maskLength N 0 := i.isLt
      rw [hMaskZero] at hi
      have hz : i.val = 0 := by omega
      simpa [constantSelectorFactor, hz, stage_word_one] using hcOne
  have hFactorWords : selectorFactorWords factors = selectorFactorWords initial ++ [oneBase, 0] :=
    List.flatMap_append ..
  have hInitialWords : (selectorFactorWords initial).length = 2 * count := by
    rw [selectorFactorWords_length, hInitLength]
  have hcMeta : Block.HoldsList metaBase (selectorFactorWords factors) c.mem := by
    rw [hFactorWords, Block.holdsList_append_iff, hInitialWords]
    constructor
    · apply (show Block.HoldsList metaBase (selectorFactorWords initial) w.mem from hwMeta).frame
      intro addr _ haddr
      rw [hInitialWords] at haddr
      exact hcKeep _ (by omega) (by omega) (by omega)
    · change Block.HoldsList stop [oneBase, 0] c.mem
      intro i
      fin_cases i
      · change c.mem stop = oneBase
        rw [hcMem, Data.write_mem_of_ne (by omega), Data.write_mem_of_ne (by omega), Data.write_mem_self]
      · change c.mem (stop + 1) = 0
        rw [hcMem, Data.write_mem_of_ne (by omega), Data.write_mem_self]
  have hRight : ∀ f ∈ factors, f.base + maskLength N f.cap ≤ scratch := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact ((root_factor_span pairs rowBase f h).2.trans hRowEnd).trans (by omega)
    · rw [List.mem_singleton] at h
      subst f
      simpa [constantSelectorFactor, hMaskZero] using hOneEnd
  have hProductEnd : product.endAddr ≤ finish :=
    (selector_prep_plan_end_le (aBase := oneBase) (rankBase := rankBase) factors hc le_rfl hTotal).trans
      (Nat.add_le_add_left (root_count_rank_bound (by omega)) _)
  have hShape := root_plan_output (aBase := oneBase) (rankBase := rankBase) factors hc hn
  have hFinalCap : product.cap = cap := selectorPrepPlan_cap factors hc hn
  have hProductSize : product.base + maskLength N cap = product.endAddr := by
    rw [← hFinalCap]
    exact hShape.2
  have hCellsFit : Fits W cells := hFit.of_le (show cells ≤ finish by omega)
  have hWork := selector_prep_workspace_of_bound factors le_rfl hTotal hSpace hCellsFit
  have hAffine : ∀ bits, selectorPrepProduct factors bits = algebraMap F2 (StageField j)
      (selectorVector (padSelectors le_rfl 0 ((rootTask n).selectors (bits ∘ Equiv.refl _) ())) a) :=
    root_factors_product rowBase oneBase record a hAgree
  obtain ⟨y, hy, ⟨hyBase, hyCap, hyLen, hyEnd, hyRow, hyFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (Fin.castLE_injective (show 56 ≤ 67 by decide)) (x := c)
    (selectorProductFactors_execBounded (x := c.comap rootProductBank)
      (rootTask n) le_rfl 0 () (Equiv.refl _) a factors hc hn hAffine hW
      ((hBeforeRun.regs_eq (by decide)).trans hInput.native.modulus_reg)
      ((hBeforeRun.regs_eq (by decide)).trans hInput.native.degree_reg) hcOne hWork hScratchEnd
      (by omega) (by omega) (by rw [hMaskZero]; exact hOneEnd) hRight
      (hFit.of_le hProductEnd) (hProductEnd.trans hBound) hcRegs hcMeta hcRows)
  have hRunTime : selectorPrepTime cap 0 factors + product.plan.time + 8 ≤
      selectorProductTimeBound N cap (cap + 1) (stageFieldDegree j) :=
    (selector_prep_product_time_le (aBase := oneBase) (rankBase := rankBase) factors hc le_rfl hTotal).trans
      (root_count_time_bound (by omega))
  have hRowsTime : rootSelectorFactorsBudget N count ≤ rootSelectorFactorsBudget N cap := by
    unfold rootSelectorFactorsBudget
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hCount) _
  have hExec : ExecBounded W L wideRootSelectorProductCode x y (wideRootSelectorProductTime N cap (stageFieldDegree j)) := by
    apply (hu.seq (hv.seq (hw.seq (hb.seq (hwrite.seq hy))))).mono
    change (21 * N + 7) + (7 + (rootSelectorFactorsBudget N count +
      (11 + (5 + (selectorPrepTime cap 0 factors + product.plan.time + 8))))) ≤ _
    unfold wideRootSelectorProductTime
    omega
  change y.regs 34 = product.base at hyBase
  change y.regs 37 = product.endAddr at hyEnd
  refine ⟨y, hExec, hyCap, hyLen, hyBase.symm ▸ hShape.1, ?_, hyEnd.symm ▸ hProductEnd,
    hyBase.symm ▸ hyRow, fun i hi => hExec.regs_eq (wide_root_selector_input_preserved i hi), ?_⟩
  · rw [hyBase, hyEnd]
    exact hProductSize
  · intro addr ha
    change addr < pairBase ∨ finish ≤ addr at ha
    have hBaseEnd : product.base ≤ product.endAddr := hProductSize ▸ Nat.le_add_right ..
    have hSpan : rankBase + (product.endAddr - rankBase) = product.endAddr :=
      Nat.add_sub_of_le (hShape.1.trans hBaseEnd)
    have outside (base words : ℕ) (hStart : pairBase ≤ base) (hEnd : base + words ≤ finish) :
        OutsideWords base words addr := ha.imp (fun h => h.trans_le hStart) (fun h => hEnd.trans h)
    have hsOut := outside scratch cells (by omega) (by omega)
    have hdOut := outside desc (7 * factors.length) (by omega) (by omega)
    have hrOut := outside rankBase (product.endAddr - rankBase) (by omega) (by rwa [hSpan])
    have hRowOut := outside rowBase (count * (N + 1)) (by omega) (by omega)
    have hMetaOut := outside metaBase (2 * count) (by omega) (by omega)
    have hPairOut := outside pairBase (2 * count) le_rfl (by omega)
    have hAfterProduct : y.mem addr = c.mem addr := hyFrame addr hsOut hdOut hrOut
    have hAfterFactors : w.mem addr = v.mem addr := hwFrame addr hRowOut hMetaOut
    have hAfterSelect : u.mem addr = x.mem addr := huFrame addr hPairOut
    rw [hAfterProduct, hcKeep addr (by rcases ha with h | h <;> omega)
      (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega),
      hAfterFactors, hvMem, hAfterSelect]


open private rootLoadHeaderCode rootDimensionsCode rootSlicesCode
  from DesignPIR.Lib.TreeServers.CanonicalRootSelector

private theorem wide_root_selector_setup_keeps_pair {header : ℕ}
    (slots : CanonicalRootSelectorHeader header) (k : Fin 67)
    (hk : k.val ∈ [52, 53, 56, 57]) :
    (canonicalRootSelectorSetupCode slots).Preserves (recursiveSelectorRootBank header k) := by
  let bank := recursiveSelectorRootBank header
  have hLocal : ∀ k : Fin 67, k.val ∈ [52, 53, 56, 57] →
      (Code.seq rootDimensionsCode rootSlicesCode).Preserves k := by decide
  have hDisjoint : ∀ p k : Fin 67, p.val ∈ [0, 54, 55, 5, 6] → k.val ∈ [52, 53, 56, 57] → p ≠ k := by decide
  have hNe (p : Fin 67) (hp : p.val ∈ [0, 54, 55, 5, 6]) : some (bank p) ≠ some (bank k) :=
    fun h => (hDisjoint p k hp hk) (recursive_selector_root_bank_injective header (Option.some.inj h))
  change (rootLoadHeaderCode slots).Preserves (bank k) ∧
    ((Code.seq rootDimensionsCode rootSlicesCode).rename bank).Preserves (bank k)
  constructor
  · simp only [rootLoadHeaderCode, Code.Preserves, Op.dest]
    exact ⟨hNe 0 (by decide), hNe 54 (by decide), hNe 55 (by decide), hNe 5 (by decide), hNe 6 (by decide)⟩
  · exact Code.preserves_rename (recursive_selector_root_bank_injective header) (hLocal k hk)

/-- Retain both limbs of the record and selection mask across header installation. -/
structure WideRootSelectorArguments (W header n : ℕ)
    (mask : Finset (Fin (rootWidth n))) (record : Fin (rootWidth n) → F2)
    (x : Data (67 + header)) : Prop where
  record : twoWordValue W (x.regs (recursiveSelectorRootBank header 56))
    (x.regs (recursiveSelectorRootBank header 52)) = (recordCode rootLetterCoord record).val
  mask : twoWordValue W (x.regs (recursiveSelectorRootBank header 57))
    (x.regs (recursiveSelectorRootBank header 53)) = recordPositionMask mask
  recordLow : Fits W (x.regs (recursiveSelectorRootBank header 56))
  recordHigh : Fits W (x.regs (recursiveSelectorRootBank header 52))
  maskLow : Fits W (x.regs (recursiveSelectorRootBank header 57))
  maskHigh : Fits W (x.regs (recursiveSelectorRootBank header 53))

/-- The same root header and output pointer serve both the weighted read and decoding row. -/
def wideCanonicalRootSelectorCode {header : ℕ} (slots : CanonicalRootSelectorHeader header) :
    Code Basis.standard (67 + header) :=
  .seq (canonicalRootSelectorSetupCode slots) (recursiveSelectorRootCode header wideRootSelectorProductCode)

def wideCanonicalRootSelectorTime (n j : ℕ) : ℕ :=
  23 + wideRootSelectorProductTime (rootWidth n) (lagrangeQueryCap (firstTreeStage n)) (stageFieldDegree j)

/-- The wide selection costs at most one additional copy of the root routine's original bound. -/
theorem wide_canonical_root_selector_time_le (n j : ℕ) :
    wideCanonicalRootSelectorTime n j ≤ 2 * canonicalRootSelectorTime n j := by
  unfold wideCanonicalRootSelectorTime wideRootSelectorProductTime canonicalRootSelectorTime rootSelectorProductTime rootWidth
  omega

set_option maxHeartbeats 1000000 in
/-- A split root record and selected mask produce the exact coefficient row in the
canonical workspace, preserving the forwarded header and external memory. -/
theorem wide_canonical_root_selector_execBounded
    {W L header n j base maxDepth : ℕ} {slots : CanonicalRootSelectorHeader header} {x : Data (67 + header)}
    (mask : Finset (Fin (rootWidth n))) (hMask : mask ∈ lagrangeQueryDictionary (firstTreeStage n))
    (record : Fin (rootWidth n) → F2)
    (hx : CanonicalRootSelectorInput slots n j base maxDepth x)
    (hArgs : WideRootSelectorArguments W header n mask record x)
    (hW : stageFieldDegree j < W)
    (hRoom : rootSelectorProductWords (rootWidth n) (lagrangeQueryCap (firstTreeStage n)) ≤
      n / answerScratchSliceCount maxDepth)
    (hCaps : Fits W ((firstTreeStage n + 1) ^ 2)) (hFit : Fits W (base + n)) (hBound : base + n ≤ L) :
    let work := canonicalRootSlice base n maxDepth 0
    let span := canonicalRootSpan n maxDepth
    let row := canonicalRootSelectorRegs header |>.row
    let cap := lagrangeQueryCap (firstTreeStage n)
    ∃ y, ExecBounded W L (wideCanonicalRootSelectorCode slots) x y (wideCanonicalRootSelectorTime n j) ∧
      FrameWords x y work span ∧
      Fits W (y.regs row + maskLength (rootWidth n) cap) ∧ y.regs row + maskLength (rootWidth n) cap ≤ L ∧
      BitsAt (y.regs row) y.mem (maskedTableCoefficientRow (rootTask n) le_rfl 0 ()
        (selectorOrdinal (Equiv.refl _) cap) ⟨⟨mask, hMask⟩, fun p => record p⟩) ∧
      work ≤ y.regs row ∧
      (∀ i : Fin header, y.regs ((recursiveSelectorRootSlots header).global i) =
        x.regs ((recursiveSelectorRootSlots header).global i)) := by
  dsimp only
  let bank := recursiveSelectorRootBank header
  let A := canonicalRootSlice base n maxDepth
  let N := rootWidth n
  let cap := lagrangeQueryCap (firstTreeStage n)
  let span := canonicalRootSpan n maxDepth
  let a : TableCoordinate F2 (lagrangeQueryDictionary (firstTreeStage n)) := ⟨⟨mask, hMask⟩, fun p => record p⟩
  have hCard : mask.card ≤ cap := (Finset.mem_filter.mp hMask).2
  obtain ⟨v, hv, hvMem, hvHeader, hvInput⟩ := canonical_root_selector_setup_execBounded (L := L) hx
    (record := (x.comap bank).regs 56) (mask := (x.comap bank).regs 57) rfl rfl hRoom hCaps hFit
  have hvPair (k : Fin 67) (hk : k.val ∈ [52, 53, 56, 57]) :
      (v.comap bank).regs k = (x.comap bank).regs k :=
    hv.regs_eq (wide_root_selector_setup_keeps_pair slots k hk)
  have hvWide : WideRootSelectorProductInputs W (recordCode rootLetterCoord record).val
      (recordPositionMask mask) N cap (A 12) (A 13) (A 14) (A 15) (A 16) (A 17) (A 18) j (v.comap bank) := by
    refine ⟨⟨rfl, rfl, hvInput.width_reg, hvInput.cap_reg, hvInput.pair_reg, hvInput.row_reg,
      hvInput.metadata_reg, hvInput.identity_reg, hvInput.scratch_reg, hvInput.desc_reg, hvInput.rank_reg,
      hvInput.modulus_reg, hvInput.degree_reg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvPair 56 (by decide), hvPair 52 (by decide)]; exact hArgs.record
    · rw [hvPair 57 (by decide), hvPair 53 (by decide)]; exact hArgs.mask
    · exact (hvPair 56 (by decide)).symm ▸ hArgs.recordLow
    · exact (hvPair 52 (by decide)).symm ▸ hArgs.recordHigh
    · exact (hvPair 57 (by decide)).symm ▸ hArgs.maskLow
    · exact (hvPair 53 (by decide)).symm ▸ hArgs.maskHigh
  obtain ⟨hLayout, hStart, hFinish⟩ := canonical_root_selector_workspace N cap base n maxDepth hRoom
  have hEnd := canonical_root_frame_end_le base n maxDepth
  have hProduct := hFinish.trans hEnd
  obtain ⟨y, hy, ⟨_, _, hyBase, hyEnd, hyLimit, hyRow, _, hyMem⟩, hyRegs⟩ :=
    execBounded_rename_post (recursive_selector_root_bank_injective header)
      (wide_root_selector_product_execBounded (x := v.comap bank) record a (fun _ => rfl) hCard
        hW hLayout (hFit.of_le hProduct) (hProduct.trans hBound) hvWide)
  have hRow : y.regs (bank 34) + maskLength N cap ≤ base + n := hyEnd.le.trans (hyLimit.trans hProduct)
  have hWork : A 0 ≤ y.regs (bank 34) := by
    change RootSelectorProductWorkspace N cap (A 12) (A 13) (A 14) (A 15) (A 16)
      (n / answerScratchSliceCount maxDepth) (A 17) (A 18) at hLayout
    change A 0 ≤ A 12 at hStart
    have hPairs := hLayout.pairs_end
    have hRows := hLayout.rows_end
    have hMeta := hLayout.metadata_end
    have hOne := hLayout.identity_end
    have hScratch := hLayout.scratch_end
    have hDesc := hLayout.descriptor_end
    change A 18 ≤ y.regs (bank 34) at hyBase
    omega
  refine ⟨y, hv.seq hy, ?_, hFit.of_le hRow, hRow.trans hBound, hyRow, hWork, ?_⟩
  · intro addr hAddr
    exact (hyMem addr (hAddr.imp (fun h => h.trans_le hStart) (fun h => hFinish.trans h))).trans
      (congrFun hvMem addr)
  · intro i
    exact (hyRegs _ (fun k => (recursive_selector_root_global_disjoint header i k).symm)).trans (hvHeader i)


/-- Use the wide root as the exact-row provider for a direct decoding coefficient. -/
theorem wide_canonical_root_weight_provider {W L header n j base maxDepth : ℕ}
    (slots : CanonicalRootSelectorHeader header) (ready : Data (67 + header) → Prop)
    (hHeader : ∀ x, ready x → CanonicalRootSelectorInput slots n j base maxDepth x)
    (hW : stageFieldDegree j < W)
    (hRoom : rootSelectorProductWords (rootWidth n) (lagrangeQueryCap (firstTreeStage n)) ≤
      n / answerScratchSliceCount maxDepth)
    (hCaps : Fits W ((firstTreeStage n + 1) ^ 2)) (hFit : Fits W (base + n)) (hBound : base + n ≤ L) :
    DirectWeightStageProvider (W := W) (L := L) (cost := wideCanonicalRootSelectorTime n j)
      (base := canonicalRootSlice base n maxDepth 0) (span := canonicalRootSpan n maxDepth)
      (rootTask n) le_rfl 0 () (selectorOrdinal (Equiv.refl _) (lagrangeQueryCap (firstTreeStage n)))
      (canonicalRootSelectorRegs header).row (wideCanonicalRootSelectorCode slots) ready
      (WideRootSelectorArguments W header n) := by
  intro x mask hMask record hx hArgs
  obtain ⟨y, hy, hyFrame, hyFit, hyBound, hyRow, hyStart, _⟩ :=
    wide_canonical_root_selector_execBounded mask hMask record (hHeader x hx) hArgs hW hRoom hCaps hFit hBound
  exact ⟨y, hy, hyFrame, hyFit, hyBound, hyRow, hyStart⟩

end DesignPIR.Lib.RTreeTime
