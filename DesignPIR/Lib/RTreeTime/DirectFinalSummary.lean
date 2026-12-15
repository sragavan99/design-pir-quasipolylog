import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.RAddr.WideDirectRoot
import DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation

/-! Scatter a terminal coordinate's selected letters into two physical root words. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr TreeMain TreeServers TwoServers Summaries SummariesAlt Tables

private def scatterPrefix (source : ℕ) (position : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => scatterPrefix source position i ||| (wordBit source i <<< position i)

/-- A scatter row retains exactly the selected bits at their parent positions. -/
theorem scatterPrefix_testBit (source : ℕ) (position : ℕ → ℕ) (n p : ℕ) :
    (scatterPrefix source position n).testBit p = true ↔
      ∃ i < n, position i = p ∧ source.testBit i = true := by
  induction n with
  | zero => simp [scatterPrefix]
  | succ n ih =>
    have hOne (b : Bool) (k : ℕ) : b.toNat.testBit k = (b && decide (k = 0)) := by
      cases b <;> cases k <;> simp [Nat.testBit_succ]
    rw [scatterPrefix, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      word_bit_eq_div_mod, ← Nat.toNat_testBit, hOne]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, hp, hb⟩ | ⟨hle, hb, hdiff⟩)
      · exact ⟨i, by omega, hp, hb⟩
      · exact ⟨n, by omega, by omega, hb⟩
    · rintro ⟨i, hi, hpos, hb⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨i, h, hpos, hb⟩
      · exact Or.inr ⟨by omega, hb, by omega⟩

private def rootScatterBank : Fin 7 → Fin 12 := ![7, 8, 9, 6, 3, 10, 11]

private def rootScatterInit : Code Basis.standard 12 :=
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (.const 8 0)) (.op (.const 9 0))

private def rootScatterBody : Code Basis.standard 12 :=
  .seq (.op (.bin .add 6 0 4)) <|
  .seq (.op (.load 6 6)) <|
  .seq (.op (.bin .shiftRight 7 2 4)) <|
  .seq (.op (.bin .and 7 7 5)) <|
  .seq (insertTwoWordBitCode.rename rootScatterBank) (.op (.bin .add 4 4 5))

/-- Read parent positions from the row at r0, count r1. Scatter source r2 using physical
width r3. The low and high output words are in r8 and r9. -/
def directRootScatterCode : Code Basis.standard 12 :=
  .seq rootScatterInit (.loop (.lt 4 1) rootScatterBody)

private structure RootScatterState (W base count source : ℕ) (position : ℕ → ℕ)
    (origin : Data 12) (i : ℕ) (x : Data 12) : Prop where
  base_reg : x.regs 0 = base
  count_reg : x.regs 1 = count
  source_reg : x.regs 2 = source
  width_reg : x.regs 3 = W
  index_reg : x.regs 4 = i
  one_reg : x.regs 5 = 1
  lo : Fits W (x.regs 8)
  hi : Fits W (x.regs 9)
  result : twoWordValue W (x.regs 8) (x.regs 9) = scatterPrefix source position i
  memory : x.mem = origin.mem

private theorem rootScatterInit_exec {W L base count source : ℕ} {position : ℕ → ℕ} {x : Data 12}
    (hW : 0 < W) (hbase : x.regs 0 = base) (hcount : x.regs 1 = count)
    (hsource : x.regs 2 = source) (hw : x.regs 3 = W) :
    ∃ y, ExecBounded W L rootScatterInit x y 4 ∧
      RootScatterState W base count source position x 0 y := by
  let y := (((x.set 4 0).set 5 1).set 8 0).set 9 0
  have h0 := fits_zero W
  have h1 := fits_one hW.ne'
  refine ⟨y, (ExecBounded.const h0).seq ((ExecBounded.const h1).seq
    ((ExecBounded.const h0).seq (ExecBounded.const h0))), ?_⟩
  constructor <;> simp +decide [y, Data.set, hbase, hcount, hsource, hw, h0, twoWordValue, scatterPrefix]

private theorem rootScatterBody_exec {W L base count source i : ℕ}
    {position : ℕ → ℕ} {origin x : Data 12}
    (hx : RootScatterState W base count source position origin i x) (hi : i < count)
    (hW : 0 < W) (hsource : Fits W source) (hfit : Fits W (base + count)) (hbound : base + count ≤ L)
    (hpos : ∀ k < count, origin.mem (base + k) = position k)
    (hwidth : ∀ k < count, position k < 2 * W) :
    ∃ y, ExecBounded W L rootScatterBody x y 10 ∧
      RootScatterState W base count source position origin (i + 1) y ∧ y.regs 4 = x.regs 4 + 1 := by
  let a := x.set 6 (base + i)
  let b := a.set 6 (position i)
  let c := b.set 7 (source >>> i)
  let d := c.set 7 (wordBit source i)
  have hAddress : Fits W (base + i) := hfit.of_le (Nat.add_le_add_left hi.le _)
  have ha : ExecBounded W L (.op (.bin .add 6 0 4)) x a 1 := by
    have he : BinOp.add.eval (x.regs 0) (x.regs 4) = base + i := by rw [BinOp.eval, hx.base_reg, hx.index_reg]
    rw [show a = x.set 6 (BinOp.add.eval (x.regs 0) (x.regs 4)) from congrArg (x.set 6) he.symm]
    exact ExecBounded.bin (he.symm ▸ hAddress)
  have haAddress : a.regs 6 = base + i := Data.set_regs_self ..
  have haBelow : a.regs 6 < L := haAddress ▸ (Nat.add_lt_add_left hi base).trans_le hbound
  have hbValue : a.mem (a.regs 6) = position i := by rw [haAddress, show a.mem = x.mem from rfl, hx.memory, hpos _ hi]
  have hb : ExecBounded (B := Basis.standard) W L (.op (.load 6 6)) a b 1 := by
    rw [show b = a.set 6 (a.mem (a.regs 6)) from congrArg (a.set 6) hbValue.symm]
    exact ExecBounded.load haBelow
  have hcEval : BinOp.shiftRight.eval (b.regs 2) (b.regs 4) = source >>> i := by
    simp +decide [b, a, Data.set, BinOp.eval, hx.source_reg, hx.index_reg]
  have hc : ExecBounded W L (.op (.bin .shiftRight 7 2 4)) b c 1 := by
    rw [show c = b.set 7 (BinOp.shiftRight.eval (b.regs 2) (b.regs 4)) from congrArg (b.set 7) hcEval.symm]
    exact ExecBounded.bin (hcEval.symm ▸ hsource.of_le (Nat.shiftRight_le ..))
  have hdEval : BinOp.and.eval (c.regs 7) (c.regs 5) = wordBit source i := by
    simp +decide [c, b, a, Data.set, BinOp.eval, hx.one_reg, wordBit]
  have hBit : wordBit source i < 2 := by rw [word_bit_eq_div_mod]; exact Nat.mod_lt _ (by decide)
  have hd : ExecBounded W L (.op (.bin .and 7 7 5)) c d 1 := by
    rw [show d = c.set 7 (BinOp.and.eval (c.regs 7) (c.regs 5)) from congrArg (c.set 7) hdEval.symm]
    exact ExecBounded.bin (hdEval.symm ▸ (fits_one hW.ne').of_le (by omega))
  have hdKeep (k : Fin 12) (h6 : k ≠ 6) (h7 : k ≠ 7) : d.regs k = x.regs k := by
    simp [d, c, b, a, Data.set_regs_of_ne h6, Data.set_regs_of_ne h7]
  have hdW : (d.comap rootScatterBank).regs 4 = W := (hdKeep 3 (by decide) (by decide)).trans hx.width_reg
  have hdLo : Fits W ((d.comap rootScatterBank).regs 1) := (hdKeep 8 (by decide) (by decide)).symm ▸ hx.lo
  have hdHi : Fits W ((d.comap rootScatterBank).regs 2) := (hdKeep 9 (by decide) (by decide)).symm ▸ hx.hi
  have hdPos : (d.comap rootScatterBank).regs 3 = position i := by
    change d.regs 6 = position i
    simp +decide [d, c, b, Data.set]
  have hdBit : (d.comap rootScatterBank).regs 0 = wordBit source i := by
    change d.regs 7 = wordBit source i
    exact Data.set_regs_self ..
  have hStep := insert_two_word_bit_code_exec (d.comap rootScatterBank) hdW hdLo hdHi
    (hdBit.symm ▸ hBit) (hdPos.symm ▸ hwidth i hi)
  obtain ⟨v, hv, ⟨hvLo, hvHi, hvCode, hvMem⟩, hvKeep⟩ :=
    TreeMain.execBounded_rename_post (x := d) (by decide : rootScatterBank.Injective)
      (Q := fun v => Fits W (v.regs 1) ∧ Fits W (v.regs 2) ∧
        twoWordValue W (v.regs 1) (v.regs 2) = twoWordValue W (d.regs 8) (d.regs 9) |||
          (d.regs 7 <<< d.regs 6) ∧ v.mem = d.mem) (by
      obtain ⟨v, hv, hlo, hhi, hres, _, hmem⟩ := hStep
      exact ⟨v, ExecBounded.of_execWithin_regOnly insertTwoWordBitCode_isRegOnly hv,
        hlo, hhi, hres, hmem⟩)
  have hvCode' : twoWordValue W (v.regs 8) (v.regs 9) = scatterPrefix source position (i + 1) := by
    change twoWordValue W (v.regs 8) (v.regs 9) =
      twoWordValue W (d.regs 8) (d.regs 9) ||| (d.regs 7 <<< d.regs 6) at hvCode
    rw [hvCode, hdKeep 8 (by decide) (by decide), hdKeep 9 (by decide) (by decide), hx.result]
    exact congrArg (fun z => scatterPrefix source position i ||| z)
      (congrArg₂ (fun m p : ℕ => m <<< p) hdBit hdPos)
  have hvStable (k : Fin 12) (hk : k.val ≤ 5) (hk3 : k ≠ 3) : v.regs k = x.regs k := by
    refine (hvKeep k ?_).trans (hdKeep k (by rintro rfl; contradiction) (by rintro rfl; contradiction))
    intro j he
    have hBank : ∀ j, (rootScatterBank j).val ≤ 5 → rootScatterBank j = 3 := by decide
    exact hk3 (he.symm.trans (hBank j (he.symm ▸ hk)))
  have hvWidth : v.regs 3 = W := ((hv.regs_eq (by decide)).trans (hdKeep 3 (by decide) (by decide))).trans hx.width_reg
  have hvIndex := (hvStable 4 (by decide) (by decide)).trans hx.index_reg
  have hvOne := (hvStable 5 (by decide) (by decide)).trans hx.one_reg
  let y := v.set 4 (i + 1)
  have heval : BinOp.add.eval (v.regs 4) (v.regs 5) = i + 1 := by rw [BinOp.eval, hvIndex, hvOne]
  have hy : ExecBounded W L (.op (.bin .add 4 4 5)) v y 1 := by
    rw [show y = v.set 4 (BinOp.add.eval (v.regs 4) (v.regs 5)) from congrArg (v.set 4) heval.symm]
    exact ExecBounded.bin (heval.symm ▸ hfit.of_le (by omega))
  have hFrame (k : Fin 12) (h : k ≠ 4) : y.regs k = v.regs k := Data.set_regs_of_ne h _
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (hv.seq hy)))), ⟨?_, ?_, ?_, ?_, Data.set_regs_self ..,
    ?_, ?_, ?_, ?_, hvMem.trans hx.memory⟩, (Data.set_regs_self ..).trans (congrArg (· + 1) hx.index_reg.symm)⟩
  · exact (hFrame 0 (by decide)).trans ((hvStable 0 (by decide) (by decide)).trans hx.base_reg)
  · exact (hFrame 1 (by decide)).trans ((hvStable 1 (by decide) (by decide)).trans hx.count_reg)
  · exact (hFrame 2 (by decide)).trans ((hvStable 2 (by decide) (by decide)).trans hx.source_reg)
  · exact (hFrame 3 (by decide)).trans hvWidth
  · exact (hFrame 5 (by decide)).trans hvOne
  · exact (hFrame 8 (by decide)) ▸ hvLo
  · exact (hFrame 9 (by decide)) ▸ hvHi
  · rw [hFrame 8 (by decide), hFrame 9 (by decide)]; exact hvCode'

/-- The two output words encode the selected bits at the positions supplied by the row. -/
theorem direct_root_scatter_execBounded {W L base count source : ℕ} {position : ℕ → ℕ}
    {x : Data 12} (hW : 0 < W) (hbase : x.regs 0 = base) (hcount : x.regs 1 = count)
    (hsource : x.regs 2 = source) (hw : x.regs 3 = W) (hsourceFit : Fits W source)
    (hfit : Fits W (base + count)) (hbound : base + count ≤ L)
    (hpos : ∀ k < count, x.mem (base + k) = position k)
    (hwidth : ∀ k < count, position k < 2 * W) :
    ∃ y, ExecBounded W L directRootScatterCode x y (12 * count + 6) ∧
      Fits W (y.regs 8) ∧ Fits W (y.regs 9) ∧ y.mem = x.mem ∧
      ∀ p, (twoWordValue W (y.regs 8) (y.regs 9)).testBit p = true ↔
        ∃ i < count, position i = p ∧ source.testBit i = true := by
  obtain ⟨a, ha, hA⟩ := rootScatterInit_exec (L := L) (position := position) hW hbase hcount hsource hw
  let I := RootScatterState W base count source position x
  have hA' : I (a.regs 4) a := hA.index_reg.symm ▸ hA
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (index := 4) (limit := 1)
    I (fun _ h => h.count_reg) (fun _ h hi => rootScatterBody_exec h hi hW hsourceFit hfit hbound hpos hwidth)
    (by rw [hA.index_reg]; exact Nat.zero_le _) hA'
  refine ⟨y, (ha.seq hy).mono (by rw [hA.index_reg, Nat.sub_zero]; omega), hyI.lo, hyI.hi, hyI.memory, ?_⟩
  intro p
  rw [hyI.result, scatterPrefix_testBit]

private def rootMergeRegisters : Code Basis.standard 13 :=
  .seq (.op (.bin .and 10 0 4)) <|
  .seq (.op (.bin .and 11 1 5)) <|
  .seq (.op (.bin .xor 8 2 6)) <|
  .seq (.op (.bin .xor 9 3 7)) <|
  .seq (.op (.bin .and 10 10 8)) <|
  .seq (.op (.bin .and 11 11 9)) <|
  .seq (.op (.bin .or 10 10 11)) <|
  .seq (.op (.bin .or 8 2 6)) <|
  .seq (.op (.bin .or 9 3 7)) (.op (.const 12 0))

/-- Merge the two sparse assignments, with the shared mask and letters in r0–r3
and the terminal mask and letters in r4–r7. Return the completed record in r8–r9
and the consistency flag in r10. -/
def directRootMergeCode : Code Basis.standard 13 :=
  .seq rootMergeRegisters (.branch (.eq 10 12) (.op (.const 10 1)) (.op (.const 10 0)))

private theorem root_merge_consistent {W : ℕ} (x : Data 13)
    (hfit : ∀ i : Fin 8, Fits W (x.regs (i.castAdd 5))) :
    let sm := twoWordValue W (x.regs 0) (x.regs 1)
    let sw := twoWordValue W (x.regs 2) (x.regs 3)
    let tm := twoWordValue W (x.regs 4) (x.regs 5)
    let tw := twoWordValue W (x.regs 6) (x.regs 7)
    (((x.regs 0 &&& x.regs 4) &&& (x.regs 2 ^^^ x.regs 6)) |||
      ((x.regs 1 &&& x.regs 5) &&& (x.regs 3 ^^^ x.regs 7))) = 0 ↔
      ∀ i, sm.testBit i = true → tm.testBit i = true → sw.testBit i = tw.testBit i := by
  dsimp only
  let lo := (x.regs 0 &&& x.regs 4) &&& (x.regs 2 ^^^ x.regs 6)
  let hi := (x.regs 1 &&& x.regs 5) &&& (x.regs 3 ^^^ x.regs 7)
  have hlo : Fits W lo := (hfit 0).of_le (Nat.and_le_left.trans Nat.and_le_left)
  have hSplit : lo ||| hi = 0 ↔ twoWordValue W lo hi = 0 := by
    rw [twoWordValue_eq_add hlo]
    have hp : 0 < 2 ^ W := Nat.two_pow_pos _
    constructor
    · intro h
      have hl : lo = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.left_le_or)
      have hh : hi = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.right_le_or)
      simp [hl, hh]
    · intro h
      have hl : lo = 0 := by omega
      have hh : hi = 0 := by
        have hm : hi * 2 ^ W = 0 := by omega
        exact (Nat.mul_eq_zero.mp hm).resolve_right hp.ne'
      simp [hl, hh]
  have hBits (k : ℕ) : (twoWordValue W lo hi).testBit k = (
      ((twoWordValue W (x.regs 0) (x.regs 1)).testBit k &&
        (twoWordValue W (x.regs 4) (x.regs 5)).testBit k) &&
      Bool.xor ((twoWordValue W (x.regs 2) (x.regs 3)).testBit k)
        ((twoWordValue W (x.regs 6) (x.regs 7)).testBit k)) := by
    rw [twoWordValue_testBit hlo, twoWordValue_testBit (show Fits W (x.regs 0) from hfit 0),
      twoWordValue_testBit (show Fits W (x.regs 4) from hfit 4),
      twoWordValue_testBit (show Fits W (x.regs 2) from hfit 2),
      twoWordValue_testBit (show Fits W (x.regs 6) from hfit 6)]
    split <;> simp only [lo, hi, Nat.testBit_and, Nat.testBit_xor]
  change lo ||| hi = 0 ↔ _
  rw [hSplit]
  constructor
  · intro h i hsm htm
    have hb := hBits i
    rw [h, Nat.zero_testBit, hsm, htm] at hb
    generalize ha : (twoWordValue W (x.regs 2) (x.regs 3)).testBit i = u at hb ⊢
    generalize hb' : (twoWordValue W (x.regs 6) (x.regs 7)).testBit i = v at hb ⊢
    cases u <;> cases v <;> first | rfl | contradiction
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, hBits]
    by_cases hsm : (twoWordValue W (x.regs 0) (x.regs 1)).testBit i = true
    · by_cases htm : (twoWordValue W (x.regs 4) (x.regs 5)).testBit i = true
      · rw [h i hsm htm]
        simp
      · simp [hsm, Bool.eq_false_iff.mpr htm]
    · simp [Bool.eq_false_iff.mpr hsm]

/-- The root merge stays in physical words and rejects exactly the differing letters at
positions assigned both by the selected coordinate and the shared assignment. -/
theorem direct_root_merge_execBounded {W L : ℕ} {x : Data 13}
    (hW : 0 < W) (hfit : ∀ i : Fin 8, Fits W (x.regs (i.castAdd 5))) :
    let sm := twoWordValue W (x.regs 0) (x.regs 1)
    let sw := twoWordValue W (x.regs 2) (x.regs 3)
    let tm := twoWordValue W (x.regs 4) (x.regs 5)
    let tw := twoWordValue W (x.regs 6) (x.regs 7)
    ∃ y, ExecBounded W L directRootMergeCode x y 13 ∧
      Fits W (y.regs 8) ∧ Fits W (y.regs 9) ∧
      twoWordValue W (y.regs 8) (y.regs 9) = sw ||| tw ∧
      (y.regs 10 ≠ 0 ↔ ∀ i, sm.testBit i = true → tm.testBit i = true → sw.testBit i = tw.testBit i) ∧
      y.mem = x.mem := by
  dsimp only
  let lo := (x.regs 0 &&& x.regs 4) &&& (x.regs 2 ^^^ x.regs 6)
  let hi := (x.regs 1 &&& x.regs 5) &&& (x.regs 3 ^^^ x.regs 7)
  let mergedLow := x.regs 2 ||| x.regs 6
  let mergedHigh := x.regs 3 ||| x.regs 7
  have hf0 : Fits W (x.regs 0 &&& x.regs 4) := (hfit 0).of_le Nat.and_le_left
  have hf1 : Fits W (x.regs 1 &&& x.regs 5) := (hfit 1).of_le Nat.and_le_left
  have hf2 : Fits W (x.regs 2 ^^^ x.regs 6) := Nat.xor_lt_two_pow (hfit 2) (hfit 6)
  have hf3 : Fits W (x.regs 3 ^^^ x.regs 7) := Nat.xor_lt_two_pow (hfit 3) (hfit 7)
  have hf4 : Fits W lo := hf0.of_le Nat.and_le_left
  have hf5 : Fits W hi := hf1.of_le Nat.and_le_left
  have hf6 : Fits W (lo ||| hi) := Nat.or_lt_two_pow hf4 hf5
  have hf7 : Fits W mergedLow := Nat.or_lt_two_pow (hfit 2) (hfit 6)
  have hf8 : Fits W mergedHigh := Nat.or_lt_two_pow (hfit 3) (hfit 7)
  have hf9 := fits_zero W
  have hf10 := fits_one hW.ne'
  obtain ⟨a, ha, haLow, haHigh, haConflict, haZero, haMem⟩ :
      ∃ a, Exec W rootMergeRegisters x a 10 ∧ a.regs 8 = mergedLow ∧ a.regs 9 = mergedHigh ∧
        a.regs 10 = lo ||| hi ∧ a.regs 12 = 0 ∧ a.mem = x.mem := by
    unfold rootMergeRegisters
    wram_exec (disch := assumption) [lo, hi, mergedLow, mergedHigh]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ha' := ExecBounded.of_execWithin_regOnly (L := L) (by decide) ha.within
  have htest : (Cond.eq 10 12).Holds a ↔ lo ||| hi = 0 := by rw [Cond.holds_eq, haConflict, haZero]
  let flag := if lo ||| hi = 0 then 1 else 0
  let y := a.set 10 flag
  have hy : ExecBounded (B := Basis.standard) W L
      (.branch (.eq 10 12) (.op (.const 10 1)) (.op (.const 10 0))) a y 3 := by
    by_cases hf : lo ||| hi = 0
    · rw [show y = a.set 10 1 by simp [y, flag, hf]]
      exact ((ExecBounded.const hf10).branch_pos (htest.mpr hf)).mono (by decide)
    · rw [show y = a.set 10 0 by simp [y, flag, hf]]
      exact (ExecBounded.const hf9).branch_neg (fun h => hf (htest.mp h))
  have hyLow : y.regs 8 = mergedLow := (Data.set_regs_of_ne (by decide) _).trans haLow
  have hyHigh : y.regs 9 = mergedHigh := (Data.set_regs_of_ne (by decide) _).trans haHigh
  refine ⟨y, ha'.seq hy, hyLow.symm ▸ hf7, hyHigh.symm ▸ hf8, ?_, ?_, haMem⟩
  · rw [hyLow, hyHigh]
    simp only [mergedLow, mergedHigh, twoWordValue, Nat.shiftLeft_or_distrib]
    ac_rfl
  · rw [show y.regs 10 = flag from Data.set_regs_self ..]
    have hFlag : flag ≠ 0 ↔ lo ||| hi = 0 := by
      by_cases h : lo ||| hi = 0 <;> simp [flag, h]
    exact hFlag.trans (root_merge_consistent x hfit)

private abbrev rootCompleteScatterBank : Fin 12 → Fin 40 := fun i => (i.natAdd 13).castAdd 15
private abbrev rootCompleteMergeBank : Fin 13 → Fin 40 := Fin.castAdd 27
private abbrev rootFirstScatterSources : Fin 4 → Fin 40 := ![30, 31, 33, 32]
private abbrev rootFirstScatterTargets : Fin 4 → Fin 40 := ![13, 14, 15, 16]
private abbrev rootScatterResultSources : Fin 2 → Fin 40 := ![21, 22]
private abbrev rootMaskTargets : Fin 2 → Fin 40 := ![4, 5]
private abbrev rootWordTargets : Fin 2 → Fin 40 := ![6, 7]
private abbrev rootSharedSources : Fin 4 → Fin 40 := ![35, 36, 37, 38]
private abbrev rootSharedTargets : Fin 4 → Fin 40 := ![0, 1, 2, 3]

/-- Complete a binary root coordinate. The row base, terminal width, physical width,
selected terminal mask, and dense terminal letters are in r30–r34. The split shared
mask and letters are in r35–r38. The outputs are r8–r10, in the root merge order. -/
def directRootCompleteCode : Code Basis.standard 40 :=
  .seq (copyBank rootFirstScatterSources rootFirstScatterTargets 39) <|
  .seq (directRootScatterCode.rename rootCompleteScatterBank) <|
  .seq (copyBank rootScatterResultSources rootMaskTargets 39) <|
  .seq (.op (.copy 15 34)) <|
  .seq (directRootScatterCode.rename rootCompleteScatterBank) <|
  .seq (copyBank rootScatterResultSources rootWordTargets 39) <|
  .seq (copyBank rootSharedSources rootSharedTargets 39)
    (directRootMergeCode.rename rootCompleteMergeBank)

/-- Complete the selected root row and keep its output in two physical words. -/
theorem direct_root_complete_execBounded {W L base count : ℕ} {position : ℕ → ℕ} {x : Data 40}
    (hW : 0 < W) (hbase : x.regs 30 = base) (hcount : x.regs 31 = count) (hw : x.regs 32 = W)
    (hsourceFit : Fits W (x.regs 33)) (hdenseFit : Fits W (x.regs 34))
    (hsharedFit : ∀ i, Fits W (x.regs (rootSharedSources i)))
    (hfit : Fits W (base + count)) (hbound : base + count ≤ L)
    (hpos : ∀ k < count, x.mem (base + k) = position k)
    (hwidth : ∀ k < count, position k < 2 * W) :
    let sm := twoWordValue W (x.regs 35) (x.regs 36)
    let sw := twoWordValue W (x.regs 37) (x.regs 38)
    ∃ (y : Data 40) (tm tw : ℕ), ExecBounded W L directRootCompleteCode x y (24 * count + 42) ∧
      Fits W (y.regs 8) ∧ Fits W (y.regs 9) ∧ twoWordValue W (y.regs 8) (y.regs 9) = sw ||| tw ∧
      (y.regs 10 ≠ 0 ↔ ∀ i, sm.testBit i = true → tm.testBit i = true → sw.testBit i = tw.testBit i) ∧
      (∀ p, tm.testBit p = true ↔ ∃ i < count, position i = p ∧ (x.regs 33).testBit i = true) ∧
      (∀ p, tw.testBit p = true ↔ ∃ i < count, position i = p ∧ (x.regs 34).testBit i = true) ∧
      y.mem = x.mem ∧ (∀ i : Fin 40, 25 ≤ i.val → i.val < 39 → y.regs i = x.regs i) := by
  dsimp only
  have hScatterInj : rootCompleteScatterBank.Injective := by decide
  have hMergeInj : rootCompleteMergeBank.Injective := by decide
  obtain ⟨a, ha, haMem, haData, _⟩ := copyBank_execBounded (B := Basis.standard)
    rootFirstScatterSources rootFirstScatterTargets 39 (by decide) (by decide) W L x
  have hScat (s : Data 40) (word : ℕ) (h13 : s.regs 13 = base) (h14 : s.regs 14 = count)
      (h15 : s.regs 15 = word) (h16 : s.regs 16 = W) (hWord : Fits W word) (hMem : s.mem = x.mem) :
      ∃ y, ExecBounded W L (directRootScatterCode.rename rootCompleteScatterBank) s y (12 * count + 6) ∧
        Fits W (y.regs 21) ∧ Fits W (y.regs 22) ∧ y.mem = x.mem ∧
        ∀ p, (twoWordValue W (y.regs 21) (y.regs 22)).testBit p = true ↔
          ∃ i < count, position i = p ∧ word.testBit i = true := by
    obtain ⟨y, hy, ⟨hf1, hf2, hm, hb⟩, _⟩ := TreeMain.execBounded_rename_post (x := s) hScatterInj
      (direct_root_scatter_execBounded (x := s.comap rootCompleteScatterBank)
        hW h13 h14 h15 h16 hWord hfit hbound (fun k hk => (congrFun hMem _).trans (hpos k hk)) hwidth)
    exact ⟨y, hy, hf1, hf2, hm.trans hMem, hb⟩
  obtain ⟨b, hb, hbLo, hbHi, hbMem, hbBits⟩ := hScat a (x.regs 33)
    ((haData 0).trans hbase) ((haData 1).trans hcount) (haData 2) ((haData 3).trans hw) hsourceFit haMem
  obtain ⟨c, hc, hcMem, hcData, _⟩ := copyBank_execBounded (B := Basis.standard)
    rootScatterResultSources rootMaskTargets 39 (by decide) (by decide) W L b
  let ab := ha.seq hb
  let abc := ab.seq hc
  -- The first scatter keeps its four inputs as it runs. The copy into the merge bank is disjoint.
  have hStatic (k : Fin 40) (hk : k ∈ ({13, 14, 16} : Finset (Fin 40))) : c.regs k = a.regs k :=
    (hb.seq hc).regs_eq ((by decide : ∀ k ∈ ({13, 14, 16} : Finset (Fin 40)),
      ((directRootScatterCode.rename rootCompleteScatterBank).seq
        (copyBank rootScatterResultSources rootMaskTargets 39) : Code Basis.standard 40).Preserves k) k hk)
  let d := c.set 15 (c.regs 34)
  have hd : ExecBounded (B := Basis.standard) W L (.op (.copy 15 34)) c d 1 := ExecBounded.copy
  have hdSource : d.regs 15 = x.regs 34 :=
    (Data.set_regs_self ..).trans (abc.regs_eq (by decide))
  obtain ⟨e, he, heLo, heHi, heMem, heBits⟩ := hScat d (x.regs 34)
    ((Data.set_regs_of_ne (by decide) _).trans ((hStatic 13 (by decide)).trans ((haData 0).trans hbase)))
    ((Data.set_regs_of_ne (by decide) _).trans ((hStatic 14 (by decide)).trans ((haData 1).trans hcount)))
    hdSource ((Data.set_regs_of_ne (by decide) _).trans ((hStatic 16 (by decide)).trans ((haData 3).trans hw)))
    hdenseFit (hcMem.trans hbMem)
  obtain ⟨f, hf, hfMem, hfData, _⟩ := copyBank_execBounded (B := Basis.standard)
    rootScatterResultSources rootWordTargets 39 (by decide) (by decide) W L e
  obtain ⟨g, hg, hgMem, hgData, hgKeep⟩ := copyBank_execBounded (B := Basis.standard)
    rootSharedSources rootSharedTargets 39 (by decide) (by decide) W L f
  let hBeforeMerge := abc.seq (hd.seq (he.seq hf))
  have hgShared (i : Fin 4) : g.regs (rootSharedTargets i) = x.regs (rootSharedSources i) := by
    rw [hgData i]
    exact hBeforeMerge.regs_eq ((by decide : ∀ i : Fin 4, (Code.seq
      (Code.seq (Code.seq (copyBank rootFirstScatterSources rootFirstScatterTargets 39)
        (directRootScatterCode.rename rootCompleteScatterBank))
        (copyBank rootScatterResultSources rootMaskTargets 39))
      (Code.seq (.op (.copy 15 34)) (Code.seq (directRootScatterCode.rename rootCompleteScatterBank)
        (copyBank rootScatterResultSources rootWordTargets 39))) : Code Basis.standard 40).Preserves
      (rootSharedSources i)) i)
  have hgMask0 : g.regs 4 = b.regs 21 :=
    (hgKeep 4 (by decide)).trans (((hd.seq (he.seq hf)).regs_eq (by decide)).trans (hcData 0))
  have hgMask1 : g.regs 5 = b.regs 22 :=
    (hgKeep 5 (by decide)).trans (((hd.seq (he.seq hf)).regs_eq (by decide)).trans (hcData 1))
  have hgWord0 : g.regs 6 = e.regs 21 := (hgKeep 6 (by decide)).trans (hfData 0)
  have hgWord1 : g.regs 7 = e.regs 22 := (hgKeep 7 (by decide)).trans (hfData 1)
  have hgFit (i : Fin 8) : Fits W ((g.comap rootCompleteMergeBank).regs (i.castAdd 5)) := by
    fin_cases i
    · exact (hgShared 0).symm ▸ hsharedFit 0
    · exact (hgShared 1).symm ▸ hsharedFit 1
    · exact (hgShared 2).symm ▸ hsharedFit 2
    · exact (hgShared 3).symm ▸ hsharedFit 3
    · exact hgMask0.symm ▸ hbLo
    · exact hgMask1.symm ▸ hbHi
    · exact hgWord0.symm ▸ heLo
    · exact hgWord1.symm ▸ heHi
  obtain ⟨y, hy, ⟨hyLo, hyHi, hyRecord, hyFlag, hyMem⟩, _⟩ := TreeMain.execBounded_rename_post (x := g)
    hMergeInj (direct_root_merge_execBounded (x := g.comap rootCompleteMergeBank) hW hgFit)
  have hAll : ExecBounded W L directRootCompleteCode x y (24 * count + 42) := by
    have hRun := ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hy))))))
    exact hRun.mono (by omega)
  change twoWordValue W (y.regs 8) (y.regs 9) =
    twoWordValue W (g.regs 2) (g.regs 3) ||| twoWordValue W (g.regs 6) (g.regs 7) at hyRecord
  change y.regs 10 ≠ 0 ↔ ∀ i,
    (twoWordValue W (g.regs 0) (g.regs 1)).testBit i = true →
    (twoWordValue W (g.regs 4) (g.regs 5)).testBit i = true →
    (twoWordValue W (g.regs 2) (g.regs 3)).testBit i = (twoWordValue W (g.regs 6) (g.regs 7)).testBit i at hyFlag
  have hg0 : g.regs 0 = x.regs 35 := hgShared 0
  have hg1 : g.regs 1 = x.regs 36 := hgShared 1
  have hg2 : g.regs 2 = x.regs 37 := hgShared 2
  have hg3 : g.regs 3 = x.regs 38 := hgShared 3
  rw [hg2, hg3, hgWord0, hgWord1] at hyRecord
  rw [hg0, hg1, hgMask0, hgMask1, hg2, hg3, hgWord0, hgWord1] at hyFlag
  exact ⟨y, _, _, hAll, hyLo, hyHi, hyRecord, hyFlag, hbBits, heBits,
    hyMem.trans (hgMem.trans (hfMem.trans heMem)),
    fun k hk hk39 => hAll.regs_eq ((by decide : ∀ k : Fin 40, 25 ≤ k.val → k.val < 39 → directRootCompleteCode.Preserves k) k hk hk39)⟩

/-- A sparse root assignment records both its occupied positions and the bits set there. -/
structure DirectRootSparseAssignment {ι : Type} {w : ℕ} (position : ι ↪ Fin w)
    (values : ι → F2) (mask word : ℕ) : Prop where
  mask_bit : ∀ k, mask.testBit k = true ↔ ∃ i, (position i).val = k
  word_bit : ∀ k, word.testBit k = true ↔ ∃ i, (position i).val = k ∧ (values i).val = 1

private theorem root_sparse_word_bit {ι : Type} {w mask word : ℕ}
    {position : ι ↪ Fin w} {values : ι → F2}
    (h : DirectRootSparseAssignment position values mask word) (i : ι) :
    word.testBit (position i).val = true ↔ (values i).val = 1 := by
  rw [h.word_bit]
  constructor
  · rintro ⟨j, hj, hVal⟩
    have : j = i := position.injective (Fin.ext hj)
    simpa only [this] using hVal
  · exact fun hi => ⟨i, rfl, hi⟩

private theorem root_matched_values {ι ι' : Type} {w ma mb wa wb : ℕ}
    {a : ι ↪ Fin w} {b : ι' ↪ Fin w} {ga : ι → F2} {gb : ι' → F2}
    (ha : DirectRootSparseAssignment a ga ma wa) (hb : DirectRootSparseAssignment b gb mb wb) :
    (∀ k, ma.testBit k = true → mb.testBit k = true → wa.testBit k = wb.testBit k) ↔
      ∀ i j, a i = b j → ga i = gb j := by
  have hBool (i : ι) (j : ι') (he : a i = b j) :
      wa.testBit (a i).val = wb.testBit (a i).val ↔ ga i = gb j := by
    rw [Bool.eq_iff_iff, root_sparse_word_bit ha, he, root_sparse_word_bit hb]
    exact (by decide : ∀ s t : F2, ((s.val = 1 ↔ t.val = 1) ↔ s = t)) _ _
  constructor
  · intro h i j hij
    apply (hBool i j hij).mp
    exact h _ ((ha.mask_bit _).mpr ⟨i, rfl⟩)
      ((hb.mask_bit _).mpr ⟨j, congrArg Fin.val hij.symm⟩)
  · intro h k hma hmb
    obtain ⟨i, hi⟩ := (ha.mask_bit k).mp hma
    obtain ⟨j, hj⟩ := (hb.mask_bit k).mp hmb
    have he : a i = b j := Fin.ext (hi.trans hj.symm)
    exact hi ▸ (hBool i j he).mpr (h i j he)

/-- On agreement the union of the sparse assignments is the code of a single record
that obeys both sets of constraints. -/
theorem direct_root_complete_word {ι ι' : Type} {w ma mb wa wb : ℕ}
    {a : ι ↪ Fin w} {b : ι' ↪ Fin w} {ga : ι → F2} {gb : ι' → F2}
    (ha : DirectRootSparseAssignment a ga ma wa) (hb : DirectRootSparseAssignment b gb mb wb)
    (h : ∀ k, ma.testBit k = true → mb.testBit k = true → wa.testBit k = wb.testBit k) :
    ∃ z : Bits w, (recordCode (m := 1) TwoBuild.binaryLetter z).val = wa ||| wb ∧
      (∀ i, z (a i) = ga i) ∧ ∀ j, z (b j) = gb j := by
  have hBound : wa ||| wb < 2 ^ w := by
    by_contra! hLarge
    obtain ⟨i, hi, hSet⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hLarge
    rw [Nat.testBit_or, Bool.or_eq_true] at hSet
    rcases hSet with hSet | hSet
    · obtain ⟨j, hj, _⟩ := (ha.word_bit i).mp hSet
      exact (not_lt_of_ge hi) (hj ▸ (a j).isLt)
    · obtain ⟨j, hj, _⟩ := (hb.word_bit i).mp hSet
      exact (not_lt_of_ge hi) (hj ▸ (b j).isLt)
  let z := bitsOfWord w (wa ||| wb)
  have hCode : (recordCode (m := 1) TwoBuild.binaryLetter z).val = wa ||| wb := by
    rw [record_code_val]
    simp only [one_mul]
    exact word_of_bits_bits_of_word w (wa ||| wb) hBound
  have hz (i : Fin w) : (z i).val = 1 ↔ (wa ||| wb).testBit i.val = true := by
    rw [test_bit_eq_decide_word_bit, decide_eq_true_eq, bits_of_word_val]
  have hTest (i : Fin w) (d : F2) : z i = d ↔ ((wa ||| wb).testBit i.val = true ↔ d.val = 1) := by
    rw [← hz]
    exact (by decide : ∀ s t : F2, (s = t ↔ (s.val = 1 ↔ t.val = 1))) _ _
  refine ⟨z, hCode, fun i => (hTest _ _).mpr ?_, fun j => (hTest _ _).mpr ?_⟩
  · rw [Nat.testBit_or, Bool.or_eq_true, root_sparse_word_bit ha]
    constructor
    · rintro (hOne | hOther)
      · exact hOne
      · obtain ⟨j, hj, _⟩ := (hb.word_bit _).mp hOther
        rw [← (root_sparse_word_bit ha i), h _ ((ha.mask_bit _).mpr ⟨i, rfl⟩)
          ((hb.mask_bit _).mpr ⟨j, hj⟩)]
        exact hOther
    · exact Or.inl
  · rw [Nat.testBit_or, Bool.or_eq_true, root_sparse_word_bit hb]
    constructor
    · rintro (hOther | hOne)
      · obtain ⟨i, hi, _⟩ := (ha.word_bit _).mp hOther
        rw [← (root_sparse_word_bit hb j), ← h _ ((ha.mask_bit _).mpr ⟨i, hi⟩)
          ((hb.mask_bit _).mpr ⟨j, rfl⟩)]
        exact hOther
      · exact hOne
    · exact Or.inr

/-- The root coordinate is accepted exactly when its selected letters agree with the
shared letters. Its low and high words encode the witness sent to the field interpreter. -/
theorem direct_root_complete_coordinate_execBounded {W L base count w : ℕ}
    (S : Finset (Fin w)) (γ : S → F2) (selected : Finset (Fin count)) (σ : selected → F2)
    (φ : Fin count ↪ Fin w) {x : Data 40}
    (hW : 0 < W) (hbase : x.regs 30 = base) (hcount : x.regs 31 = count) (hw : x.regs 32 = W)
    (hsourceFit : Fits W (x.regs 33)) (hdenseFit : Fits W (x.regs 34))
    (hsharedFit : ∀ i, Fits W (x.regs (rootSharedSources i)))
    (hfit : Fits W (base + count)) (hbound : base + count ≤ L)
    (hpos : ∀ i : Fin count, x.mem (base + i.val) = (φ i).val) (hwidth : w ≤ 2 * W)
    (hShared : DirectRootSparseAssignment (Function.Embedding.subtype fun i => i ∈ S) γ
      (twoWordValue W (x.regs 35) (x.regs 36)) (twoWordValue W (x.regs 37) (x.regs 38)))
    (hMask : ∀ i : Fin count, (x.regs 33).testBit i.val = true ↔ i ∈ selected)
    (hLetters : ∀ i : Fin count, (x.regs 34).testBit i.val = true ↔
      ∃ hi : i ∈ selected, (σ ⟨i, hi⟩).val = 1) :
    let active := (Function.Embedding.subtype fun i => i ∈ selected).trans φ
    ∃ y, ExecBounded W L directRootCompleteCode x y (24 * count + 42) ∧
      Fits W (y.regs 8) ∧ Fits W (y.regs 9) ∧
      (y.regs 10 ≠ 0 ↔ wordConsistent active γ σ) ∧
      (y.regs 10 ≠ 0 → ∃ z : Bits w,
        twoWordValue W (y.regs 8) (y.regs 9) = (recordCode (m := 1) TwoBuild.binaryLetter z).val ∧
        (fun i : S => z i) = γ ∧ (fun i : selected => z (φ i)) = σ) ∧
      y.mem = x.mem ∧ (∀ i : Fin 40, 25 ≤ i.val → i.val < 39 → y.regs i = x.regs i) := by
  dsimp only
  let active := (Function.Embedding.subtype fun i => i ∈ selected).trans φ
  let position (i : ℕ) := if hi : i < count then (φ ⟨i, hi⟩).val else 0
  obtain ⟨y, tm, tw, hy, hylo, hyhi, hyword, hyflag, htm, htw, hymem, hyregs⟩ :=
    direct_root_complete_execBounded (position := position) hW hbase hcount hw hsourceFit hdenseFit
      hsharedFit hfit hbound (fun i hi => by simpa [position, hi] using hpos ⟨i, hi⟩)
      (fun i hi => by simpa [position, hi] using (φ ⟨i, hi⟩).isLt.trans_le hwidth)
  have hTerminal : DirectRootSparseAssignment active σ tm tw := by
    constructor
    · intro k
      rw [htm]
      constructor
      · rintro ⟨i, hi, hk, hs⟩
        let fi : Fin count := ⟨i, hi⟩
        exact ⟨⟨fi, (hMask fi).mp hs⟩, by simpa [active, position, fi, hi] using hk⟩
      · rintro ⟨i, hk⟩
        exact ⟨i.val.val, i.val.isLt, by simpa [active, position, i.val.isLt] using hk,
          (hMask i.val).mpr i.property⟩
    · intro k
      rw [htw]
      constructor
      · rintro ⟨i, hi, hk, hs⟩
        let fi : Fin count := ⟨i, hi⟩
        obtain ⟨hSel, hσ⟩ := (hLetters fi).mp hs
        exact ⟨⟨fi, hSel⟩, by simpa [active, position, fi, hi] using hk, hσ⟩
      · rintro ⟨i, hk, hσ⟩
        exact ⟨i.val.val, i.val.isLt, by simpa [active, position, i.val.isLt] using hk,
          (hLetters i.val).mpr ⟨i.property, hσ⟩⟩
  have hAgreement : (∀ (i : S) (j : selected), i.val = active j → γ i = σ j) ↔
      wordConsistent active γ σ := by
    constructor
    · intro h j hj
      exact (h ⟨active j, hj⟩ j rfl).symm
    · intro h i j hij
      have hj : active j ∈ S := hij ▸ i.property
      exact (congrArg γ (Subtype.ext hij)).trans (h j hj).symm
  refine ⟨y, hy, hylo, hyhi, hyflag.trans ((root_matched_values hShared hTerminal).trans hAgreement),
    ?_, hymem, hyregs⟩
  intro hOccupied
  obtain ⟨z, hz, hzShared, hzTerminal⟩ := direct_root_complete_word hShared hTerminal (hyflag.mp hOccupied)
  exact ⟨z, hyword.trans hz.symm, funext hzShared, funext hzTerminal⟩

private theorem root_binary_record_bit {w : ℕ} (z : Bits w) (i : Fin w) :
    ((recordCode (m := 1) TwoBuild.binaryLetter z).val).testBit i.val = true ↔ (z i).val = 1 := by
  rw [test_bit_eq_decide_word_bit, decide_eq_true_eq]
  have hb := record_digit_code (m := 1) TwoBuild.binaryLetter z i
  have he : wordBit (recordCode (m := 1) TwoBuild.binaryLetter z).val i.val = (z i).val := by
    simpa [recordDigit, wordBit, TwoBuild.binaryLetter_val] using hb
  rw [he]

open Classical in
/-- The decoder's expanded shared letters give the sparse binary assignment used by
coordinate completion. -/
theorem direct_root_sparse_shared_assignment {w : ℕ} (S : Finset (Fin w)) (γ : S → F2) :
    DirectRootSparseAssignment (Function.Embedding.subtype fun i => i ∈ S) γ (recordPositionMask S)
      (expandedSharedWord (recordPositionMask S) (packedSharedCode (m := 1) TwoBuild.binaryLetter S γ).val w) := by
  let z : Bits w := fun i => if hi : i ∈ S then γ ⟨i, hi⟩ else 0
  let code := (recordCode (m := 1) TwoBuild.binaryLetter z).val
  have hMaskLt : recordPositionMask S < 2 ^ w := word_of_bits_lt _
  have hCodeLt : code < 2 ^ w := by simpa only [code, one_mul] using (recordCode (m := 1) TwoBuild.binaryLetter z).isLt
  have hShared : (fun i : S => z i) = γ := by funext i; simp [z, i.property]
  have hExpanded : code &&& recordPositionMask S =
      expandedSharedWord (recordPositionMask S) (packedSharedCode (m := 1) TwoBuild.binaryLetter S γ).val w :=
    (record_mask_eq_expanded_iff_binary hMaskLt).mpr
      ((record_shared_matches_code_iff (m := 1) TwoBuild.binaryLetter S γ z).mpr hShared)
  constructor
  · intro k
    by_cases hk : k < w
    · rw [show k = (⟨k, hk⟩ : Fin w).val from rfl, record_position_mask_testBit]
      exact ⟨fun h => ⟨⟨⟨k, hk⟩, h⟩, rfl⟩, fun ⟨i, hi⟩ => (Fin.ext hi : i.val = ⟨k, hk⟩) ▸ i.property⟩
    · rw [Nat.testBit_lt_two_pow (hMaskLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
      exact ⟨by simp, fun ⟨i, hi⟩ => (hk (hi ▸ i.val.isLt)).elim⟩
  · intro k
    rw [← hExpanded, Nat.testBit_and, Bool.and_eq_true]
    by_cases hk : k < w
    · have hm := record_position_mask_testBit S ⟨k, hk⟩
      have hz := root_binary_record_bit z ⟨k, hk⟩
      constructor
      · rintro ⟨hCode, hMask⟩
        have hS := hm.mp hMask
        exact ⟨⟨⟨k, hk⟩, hS⟩, rfl, by simpa [z, hS] using hz.mp hCode⟩
      · rintro ⟨i, hi, hγ⟩
        have he : i.val = (⟨k, hk⟩ : Fin w) := Fin.ext hi
        have hS : (⟨k, hk⟩ : Fin w) ∈ S := he ▸ i.property
        have hζ : z ⟨k, hk⟩ = γ i := by
          rw [← he]
          exact congrFun hShared i
        exact ⟨hz.mpr (by rw [hζ]; exact hγ), hm.mpr hS⟩
    · have hlt := hCodeLt.trans_le (Nat.pow_le_pow_right two_pos (by omega : w ≤ k))
      rw [Nat.testBit_lt_two_pow hlt]
      exact ⟨by simp, fun ⟨i, hi, _⟩ => (hk (hi ▸ i.val.isLt)).elim⟩

open Classical in
/-- A selected cutoff coordinate's mask and dense word provide the bits sent to the
root geometry scatter. -/
theorem direct_root_dense_coordinate_bits {jStar : ℕ}
    (c : TableCoordinate F2 (lagrangeQueryDictionary jStar)) :
    let hCard : Fintype.card F2 = 2 ^ 1 := (Fintype.card_congr TwoBuild.binaryLetter).trans (Fintype.card_fin _)
    let typed := TwoBuild.binaryLetter.trans (finCongr hCard.symm)
    (∀ i : Fin (lagrangeWidth jStar), (entryMask c.1.val).testBit i.val = true ↔ i ∈ c.1.val) ∧
    (∀ i : Fin (lagrangeWidth jStar), (terminalSummaryDenseLetters typed c).testBit i.val = true ↔
      ∃ h : i ∈ c.1.val, (c.2 ⟨i, h⟩).val = 1) := by
  dsimp only
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [entry_mask_eq_finset_position_mask, TreeMain.finset_position_mask_eq_record_position_mask]
    exact record_position_mask_testBit _ _
  · rw [terminal_summary_dense_letters_eq_record_code (m := 1) TwoBuild.binaryLetter c]
    rw [root_binary_record_bit]
    by_cases hi : i ∈ c.1.val
    · simp [hi]
    · simp [hi]
      decide

open private terminalPrepareSelectBank terminalPrepareSlotBank from DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation

private abbrev rootCoordinateBank : Fin 40 → Fin 87 := fun i => (i.natAdd 43).castAdd 4
private abbrev rootCoordinateSources : Fin 4 → Fin 87 := ![4, 3, 13, 16]
private abbrev rootCoordinateTargets : Fin 4 → Fin 87 := ![73, 74, 76, 77]

/-- Root coordinate preparation keeps the legacy terminal index, coordinate mask and
validity slots. The completed record is split across r56 (low) and r52 (high).
The physical width is preinstalled in r75, with the shared assignments in r78–r81. -/
noncomputable def directRootCoordinatePrepareCode (jStar depth : ℕ) : Code Basis.standard 87 :=
  .seq (terminalSelectorInputsCode.rename terminalPrepareSelectBank) <|
  .seq ((finalTerminalSummarySlotCode jStar 1 depth).rename terminalPrepareSlotBank) <|
  .seq (copyBank rootCoordinateSources rootCoordinateTargets 86) <|
  .seq (directRootCompleteCode.rename rootCoordinateBank) <|
  .seq (.op (.copy 56 51)) (.op (.copy 67 53))

/-- Time allowance for root coordinate preparation and installation in the legacy slots. -/
def directRootCoordinatePrepareTime (jStar depth : ℕ) : ℕ :=
  18 * depth + 24 * lagrangeWidth jStar + 62

/-- The retained root geometry gives the two-word coordinate expected by a direct
entry interpreter, with the exact consistency branch used by the common summary loop. -/
theorem direct_root_coordinate_prepare_execBounded {W L j jStar geom depth : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels) (hValid : construction.Valid)
    (p : TabulationPair F2 labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate F2 (lagrangeQueryDictionary jStar)) {x : Data 87}
    (hGeom : x.regs 0 = geom) (hν : x.regs 1 = ν.val)
    (hCount : x.regs 2 = truncationBlocks j jStar) (hCut : x.regs 3 = lagrangeWidth jStar)
    (hGeometry : Block.HoldsList geom
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) x.mem)
    (hGeomFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hW : 0 < W) (hDegree : Fits W (stageFieldDegree jStar)) (hDepth : Fits W (2 ^ depth))
    (hCutWidth : lagrangeWidth jStar ≤ W) (hParent : lagrangeWidth j ≤ 2 * W)
    (hWidth : x.regs 75 = W) (hSharedFit : ∀ i : Fin 4, Fits W (x.regs (rootCoordinateBank (rootSharedSources i))))
    (hSharedMask : twoWordValue W (x.regs 78) (x.regs 79) = recordPositionMask (labels.path p.1).sharedPositions)
    (hSharedWord : twoWordValue W (x.regs 80) (x.regs 81) = expandedSharedWord
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode (m := 1) TwoBuild.binaryLetter (labels.path p.1).sharedPositions p.2).val
      (lagrangeWidth j)) :
    let hCard : Fintype.card F2 = 2 ^ 1 := (Fintype.card_congr TwoBuild.binaryLetter).trans (Fintype.card_fin _)
    let typed := TwoBuild.binaryLetter.trans (finCongr hCard.symm)
    let i := (TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed c).val
    let φ := (labels.path p.1).terminalEmbedding ν
    let active := (Function.Embedding.subtype fun t => t ∈ c.1.val).trans φ
    x.regs 17 = i → stageFieldDegree jStar * i < 2 ^ depth →
    ∃ y, ExecBounded W L (directRootCoordinatePrepareCode jStar depth) x y (directRootCoordinatePrepareTime jStar depth) ∧
      y.regs 1 = ν.val ∧ y.regs 13 = entryMask c.1.val ∧ Fits W (y.regs 56) ∧ Fits W (y.regs 52) ∧
      (y.regs 67 ≠ 0 ↔ wordConsistent active p.2 c.2) ∧
      (y.regs 67 ≠ 0 → ∃ z : Bits (lagrangeWidth j),
        twoWordValue W (y.regs 56) (y.regs 52) = (recordCode (m := 1) TwoBuild.binaryLetter z).val ∧
        (fun i : (labels.path p.1).sharedPositions => z i) = p.2 ∧ (fun i : c.1.val => z (φ i)) = c.2) ∧
      y.mem = x.mem ∧ (∀ k : Fin 87, k.val ∈ [0, 2, 3, 75, 78, 79, 80, 81] → y.regs k = x.regs k) := by
  dsimp only
  intro hi hRange
  let row := terminalSelectorPositionBase geom j jStar ν.val
  obtain ⟨a, ha, haRow, _, haPositions, haFit, haBound, haMem, haKeep⟩ :=
    terminal_selector_inputs_execBounded construction hValid p.1 ν terminalPrepareSelectBank
      (by decide) hGeom hν hCount hCut hGeometry hGeomFit hGeomBound
  obtain ⟨b, hb, ⟨hbMask, hbDense, _, hbMem⟩, hbKeep⟩ :=
    TreeMain.execBounded_rename_post (x := a) (by decide : terminalPrepareSlotBank.Injective)
      (final_terminal_summary_slot_execBounded (x := a.comap terminalPrepareSlotBank)
        (m := 1) TwoBuild.binaryLetter c hDegree hDepth hCutWidth (by simpa only [one_mul] using hCutWidth)
        ((haKeep 17 (by decide) (by decide)).trans hi) hRange)
  obtain ⟨d, hd, hdMem, hdData, hdKeep⟩ := copyBank_execBounded (B := Basis.standard)
    rootCoordinateSources rootCoordinateTargets 86 (by decide) (by decide) W L b
  have hSlotFrame (k : Fin 87) (hk : k.val < 10 ∨ 19 ≤ k.val) : b.regs k = a.regs k := by
    apply hbKeep k
    intro i he
    have hv := congrArg Fin.val he
    change 10 + i.val = k.val at hv
    have := i.isLt
    omega
  have hnStatic (k : Fin 87) (hk : k.val ∈ [0, 1, 2, 3, 75, 78, 79, 80, 81]) : d.regs k = x.regs k := by
    obtain ⟨hTargets, hSlot, h4, h5⟩ :=
      ((by decide : ∀ k : Fin 87, k.val ∈ [0, 1, 2, 3, 75, 78, 79, 80, 81] →
        (∀ i, rootCoordinateTargets i ≠ k) ∧ (k.val < 10 ∨ 19 ≤ k.val) ∧ k ≠ 4 ∧ k ≠ 5) k hk)
    exact (hdKeep k hTargets).trans ((hSlotFrame k hSlot).trans (haKeep k h4 h5))
  have hbMaskEq : b.regs 13 = entryMask c.1.val := hbMask
  have hMaskFit : Fits W (b.regs 13) := by
    rw [hbMaskEq, entry_mask_eq_finset_position_mask]
    exact (finsetPositionMask_fits c.1.val).trans_le (Nat.pow_le_pow_right two_pos hCutWidth)
  have hDenseFit : Fits W (b.regs 16) := by
    change Fits W ((b.comap terminalPrepareSlotBank).regs 6)
    rw [hbDense, terminal_summary_dense_letters_eq_record_code (m := 1) TwoBuild.binaryLetter c]
    exact (recordCode (m := 1) TwoBuild.binaryLetter _).isLt.trans_le
      (Nat.pow_le_pow_right two_pos (by simpa only [one_mul] using hCutWidth))
  have hMaskD : (d.comap rootCoordinateBank).regs 33 = entryMask c.1.val := (hdData 2).trans hbMask
  have hDenseD : (d.comap rootCoordinateBank).regs 34 = _ := (hdData 3).trans hbDense
  have hBit := direct_root_dense_coordinate_bits c
  have hShared : DirectRootSparseAssignment
      (Function.Embedding.subtype fun i => i ∈ (labels.path p.1).sharedPositions) p.2
      (twoWordValue W (d.regs 78) (d.regs 79)) (twoWordValue W (d.regs 80) (d.regs 81)) := by
    rw [hnStatic 78 (by decide), hnStatic 79 (by decide), hnStatic 80 (by decide), hnStatic 81 (by decide),
      hSharedMask, hSharedWord]
    exact direct_root_sparse_shared_assignment _ p.2
  have hdSharedFit (i : Fin 4) : Fits W ((d.comap rootCoordinateBank).regs (rootSharedSources i)) := by
    change Fits W (d.regs (rootCoordinateBank (rootSharedSources i)))
    rw [hnStatic _ ((by decide : ∀ i : Fin 4,
      (rootCoordinateBank (rootSharedSources i)).val ∈ [0, 1, 2, 3, 75, 78, 79, 80, 81]) i)]
    exact hSharedFit i
  obtain ⟨e, he, ⟨heLo, heHi, heFlag, heRecord, heMem, heStatic⟩, heOutside⟩ :=
    TreeMain.execBounded_rename_post (x := d) (by decide : rootCoordinateBank.Injective)
      (direct_root_complete_coordinate_execBounded (x := d.comap rootCoordinateBank)
        (labels.path p.1).sharedPositions p.2 c.1.val c.2 ((labels.path p.1).terminalEmbedding ν)
        hW ((hdData 0).trans ((hSlotFrame 4 (Or.inl (by decide))).trans haRow))
        ((hdData 1).trans ((hSlotFrame 3 (Or.inl (by decide))).trans ((haKeep 3 (by decide) (by decide)).trans hCut)))
        ((hnStatic 75 (by decide)).trans hWidth) ((hdData 2).symm ▸ hMaskFit) ((hdData 3).symm ▸ hDenseFit)
        hdSharedFit haFit haBound (fun i => (congrFun (hdMem.trans hbMem) _).trans (haPositions i))
        hParent hShared (hMaskD.symm ▸ hBit.1) (hDenseD.symm ▸ hBit.2))
  let y := (e.set 56 (e.regs 51)).set 67 (e.regs 53)
  have hy : ExecBounded (B := Basis.standard) W L (.seq (.op (.copy 56 51)) (.op (.copy 67 53))) e y 2 :=
    ExecBounded.copy.seq ExecBounded.copy
  have hy56 : y.regs 56 = e.regs 51 := (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self ..)
  have hy52 : y.regs 52 = e.regs 52 := by simp +decide [y, Data.set]
  have hy67 : y.regs 67 = e.regs 53 := Data.set_regs_self ..
  have yFrame (k : Fin 87) (h56 : k ≠ 56) (h67 : k ≠ 67) : y.regs k = e.regs k := by
    simp only [y, Data.set_regs_of_ne h56, Data.set_regs_of_ne h67]
  have yLowFrame (k : Fin 87) (hk : k.val < 43) : y.regs k = d.regs k := by
    exact (yFrame k (by rintro rfl; contradiction) (by rintro rfl; contradiction)).trans
      (heOutside _ (fun i heq => by have hv := congrArg Fin.val heq; change 43 + i.val = k.val at hv; omega))
  refine ⟨y, (ha.seq (hb.seq (hd.seq (he.seq hy)))).mono (by unfold directRootCoordinatePrepareTime; omega),
    (yLowFrame 1 (by decide)).trans ((hnStatic 1 (by decide)).trans hν), ?_, hy56.symm ▸ heLo,
    hy52.symm ▸ heHi, hy67.symm ▸ heFlag, ?_, heMem.trans (hdMem.trans (hbMem.trans haMem)), ?_⟩
  · exact (yLowFrame 13 (by decide)).trans ((hdKeep 13 (by decide)).trans hbMask)
  · intro hFlag
    obtain ⟨z, hz, hz1, hz2⟩ := heRecord (hy67 ▸ hFlag)
    exact ⟨z, by rw [hy56, hy52]; exact hz, hz1, hz2⟩
  · intro k hk
    have hk' := (by decide : ∀ k : Fin 87, k.val ∈ [0, 2, 3, 75, 78, 79, 80, 81] →
      k.val ∈ [0, 1, 2, 3, 75, 78, 79, 80, 81]) k hk
    by_cases hLow : k.val < 43
    · exact (yLowFrame k hLow).trans (hnStatic _ hk')
    · have hHigh := ((by decide : ∀ k : Fin 87, k.val ∈ [0, 2, 3, 75, 78, 79, 80, 81] →
          ¬ k.val < 43 → ∃ i : Fin 40, rootCoordinateBank i = k ∧ 25 ≤ i.val ∧ i.val < 39 ∧
            k ≠ 56 ∧ k ≠ 67) k hk hLow)
      obtain ⟨i, rfl, hi, hi39, h56, h67⟩ := hHigh
      exact (yFrame _ h56 h67).trans ((heStatic i hi hi39).trans (hnStatic _ hk'))

open private finalTerminalBranchZero from DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation

/-- Static inputs retained by every root coordinate call. -/
structure DirectRootCoordinateStatic {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (p : TabulationPair F2 labels) (W geom : ℕ) (x : Data 87) : Prop where
  geometry : x.regs 0 = geom
  count : x.regs 2 = truncationBlocks j jStar
  cutoff_width : x.regs 3 = lagrangeWidth jStar
  physical_width : x.regs 75 = W
  shared_fit : ∀ i : Fin 4, Fits W (x.regs (rootCoordinateBank (rootSharedSources i)))
  shared_mask : twoWordValue W (x.regs 78) (x.regs 79) = recordPositionMask (labels.path p.1).sharedPositions
  shared_word : twoWordValue W (x.regs 80) (x.regs 81) = expandedSharedWord
    (recordPositionMask (labels.path p.1).sharedPositions)
    (packedSharedCode (m := 1) TwoBuild.binaryLetter (labels.path p.1).sharedPositions p.2).val (lagrangeWidth j)

private theorem DirectRootCoordinateStatic.frame {j jStar W geom : ℕ}
    {labels : TruncationLabels j jStar} {p : TabulationPair F2 labels} {x y : Data 87}
    (hx : DirectRootCoordinateStatic p W geom x)
    (h : ∀ k : Fin 87, k.val ∈ [0, 2, 3, 75, 78, 79, 80, 81] → y.regs k = x.regs k) :
    DirectRootCoordinateStatic p W geom y := by
  refine ⟨(h 0 (by decide)).trans hx.geometry, (h 2 (by decide)).trans hx.count,
    (h 3 (by decide)).trans hx.cutoff_width, (h 75 (by decide)).trans hx.physical_width,
    ?_, ?_, ?_⟩
  · intro i
    rw [h _ ((by decide : ∀ i : Fin 4,
      (rootCoordinateBank (rootSharedSources i)).val ∈ [0, 2, 3, 75, 78, 79, 80, 81]) i)]
    exact hx.shared_fit i
  · rw [h 78 (by decide), h 79 (by decide)]; exact hx.shared_mask
  · rw [h 80 (by decide), h 81 (by decide)]; exact hx.shared_word

/-- The root summary uses the original summary loop and takes the bounded field
interpreter as its occupied-coordinate continuation. -/
noncomputable def directRootPackedSummaryCode {r : ℕ} (jStar depth : ℕ)
    (evaluate : Code Basis.standard (r + 170)) : Code Basis.standard (r + 180) :=
  finalTerminalSummaryPreparationCode
    ((directRootCoordinatePrepareCode jStar depth).rename (finalTerminalPrepareBank r)) evaluate
    (finalTerminalPackedSummarySlots r) (finalTerminalPrepareBank r 67) (finalTerminalBranchZero r)

/-- Connect the split binary root record to a field interpreter in the frozen
terminal-summary loop. The existing loop checks every padded coordinate and stores exactly
one summary word per terminal. -/
theorem direct_root_packed_coordinate_call {r W L j jStar depth geom base scratch scratchWords evalTime : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels) (hValid : construction.Valid)
    (p : TabulationPair F2 labels) (diamond : F2) (data : TruncationData labels)
    (Y : TableFamily F2 (lagrangeQueryDictionary j)) (ready : Data (r + 170) → Prop)
    (evaluate : Code Basis.standard (r + 170))
    (hW : 0 < W) (hDegree : Fits W (stageFieldDegree jStar)) (hDepth : Fits W (2 ^ depth))
    (hWidth : lagrangeWidth jStar ≤ W) (hParent : lagrangeWidth j ≤ 2 * W)
    (hGeomFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hGeomBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L) :
    let hCard : Fintype.card F2 = 2 ^ 1 := (Fintype.card_congr TwoBuild.binaryLetter).trans (Fintype.card_fin _)
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) (TwoBuild.binaryLetter.trans (finCongr hCard.symm))
    let prep := finalTerminalPrepareBank r
    let slots := finalTerminalPackedSummarySlots r
    let zero := finalTerminalBranchZero r
    (∀ x, ready x → Block.HoldsList geom
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) x.mem) →
    (∀ x, ready x → ∀ i k, DirectRootCoordinateStatic p W geom
      (((x.set slots.terminal i).set slots.coordinate k).comap prep)) →
    (∀ x a, ready x → DirectRootCoordinateStatic p W geom (a.comap prep) → a.mem = x.mem →
      (∀ k, a.regs (finalTerminalEntryBank r k) = x.regs (finalTerminalEntryBank r k)) → ready a) →
    (∀ x, ready x → ready (x.set zero 0) ∧ ready ((x.set zero 0).set slots.result 0)) →
    (∀ i : Fin (Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary jStar))),
      stageFieldDegree jStar * i.val < 2 ^ depth) →
    (∀ x (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate F2 (lagrangeQueryDictionary jStar))
      (z : Bits (lagrangeWidth j)), ready x → x.regs (prep 1) = ν.val → x.regs (prep 13) = entryMask c.1.val →
      Fits W (x.regs (prep 56)) → Fits W (x.regs (prep 52)) →
      twoWordValue W (x.regs (prep 56)) (x.regs (prep 52)) = (recordCode (m := 1) TwoBuild.binaryLetter z).val →
      (fun i : (labels.path p.1).sharedPositions => z i) = p.2 →
      (fun i : c.1.val => z ((labels.path p.1).terminalEmbedding ν i)) = c.2 →
      ∃ y, ExecBounded W L evaluate x y evalTime ∧ y.regs slots.result = stageWord jStar (summaryEntry diamond data p ν c Y) ∧
        ready y ∧ FrameWords x y scratch scratchWords) →
    (∀ x {a v : ℕ}, ready x → base ≤ a → a < base + truncationBlocks j jStar →
      Fits W v → ready (x.write a v)) →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := directRootCoordinatePrepareTime jStar depth)
      (evalTime := evalTime) p ((directRootCoordinatePrepareCode jStar depth).rename prep) evaluate slots
      (prep 67) zero coord diamond data Y ready := by
  dsimp only
  intro hGeometry hAt hReadyPrep hReadyZero hRange hEval hStore
  let prep := finalTerminalPrepareBank r
  let slots := finalTerminalPackedSummarySlots r
  let zero := finalTerminalBranchZero r
  have hPrep : prep.Injective := by
    intro a b he
    have hv := congrArg Fin.val he
    change r + 82 + a.val = r + 82 + b.val at hv
    exact Fin.ext (by omega)
  have hEntry (k : Fin (r + 82)) (i : Fin 87) : prep i ≠ finalTerminalEntryBank r k := by
    intro h
    have hv := congrArg Fin.val h
    change r + 82 + i.val = k.val at hv
    have := k.isLt
    omega
  have hZero (i : Fin 87) : prep i ≠ zero := by
    intro h
    have hv := congrArg Fin.val h
    change r + 82 + i.val = r + 169 at hv
    have := i.isLt
    omega
  refine ⟨hZero 67, ?_, hStore⟩
  intro x ν i hx
  let start := (x.set slots.terminal ν.val).set slots.coordinate i.val
  have hStartν : start.regs (prep 1) = ν.val :=
    (Data.set_regs_of_ne slots.arguments_distinct _).trans (Data.set_regs_self ..)
  let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar)
    (TwoBuild.binaryLetter.trans (finCongr ((Fintype.card_congr TwoBuild.binaryLetter).trans (Fintype.card_fin _)).symm))
  let c := coord.symm i
  have hCoord : (coord c).val = i.val := congrArg Fin.val (coord.apply_symm_apply i)
  have hStartCoord : start.regs (prep 17) = (coord c).val := (Data.set_regs_self ..).trans hCoord.symm
  have hStart := hAt x hx ν.val i.val
  obtain ⟨a, ha, ⟨haν, haMask, haLo, haHi, haFlag, haRecord, haMem, haStatic⟩, haRegs⟩ :=
    TreeMain.execBounded_rename_post (x := start) hPrep
      (direct_root_coordinate_prepare_execBounded construction hValid p ν c (x := start.comap prep)
        hStart.geometry hStartν hStart.count hStart.cutoff_width (hGeometry x hx) hGeomFit hGeomBound
        hW hDegree hDepth hWidth hParent hStart.physical_width hStart.shared_fit hStart.shared_mask hStart.shared_word
        hStartCoord (hCoord.symm ▸ hRange i))
  have haReady : ready a := hReadyPrep x a hx (hStart.frame haStatic) haMem fun k =>
    (haRegs _ (fun q => hEntry k q)).trans ((Data.set_regs_of_ne (hEntry k 17).symm _).trans
      (Data.set_regs_of_ne (hEntry k 1).symm _))
  refine ⟨a, ha, fun k _ => congrFun haMem k, haFlag, fun _ => (hReadyZero a haReady).2, ?_⟩
  intro hNonzero
  obtain ⟨z, hz, hz1, hz2⟩ := haRecord hNonzero
  exact hEval (a.set zero 0) ν c z (hReadyZero a haReady).1
    ((Data.set_regs_of_ne (hZero 1) _).trans haν) ((Data.set_regs_of_ne (hZero 13) _).trans haMask)
    ((Data.set_regs_of_ne (hZero 56) _).symm ▸ haLo) ((Data.set_regs_of_ne (hZero 52) _).symm ▸ haHi)
    (by rw [Data.set_regs_of_ne (hZero 56), Data.set_regs_of_ne (hZero 52)]; exact hz) hz1 hz2

/-- Roots pass both physical record words. Descendants pass the record-array base. -/
def directRootEntryArgumentSources : Fin 4 → Fin 87 := ![1, 13, 56, 52]

def directNonrootEntryArgumentSources : Fin 3 → Fin 87 := ![1, 13, 56]

/-- Install the prepared coordinate and its physical record representation in the
field interpreter. All entry destinations belong to the interpreter bank. -/
def directPackedEntryEvaluationCode {r k : ℕ} (source : Fin k → Fin 87)
    (destination : Fin k → Fin (r + 82)) (evaluate : Code Basis.standard (r + 82)) :
    Code Basis.standard (r + 170) :=
  .seq (copyBank (finalTerminalPrepareBank r ∘ source) (finalTerminalEntryBank r ∘ destination)
      (finalTerminalBranchZero r))
    (evaluate.rename (finalTerminalEntryBank r))

/-- A bounded interpreter call on the copied arguments returns the exact field word
while preserving the coordinate preparation bank and validity branch register. -/
theorem direct_packed_entry_evaluation_execBounded {r k W L cost scratch scratchWords value : ℕ}
    (source : Fin k → Fin 87) (destination : Fin k → Fin (r + 82)) (hDest : destination.Injective)
    (evaluate : Code Basis.standard (r + 82)) (x : Data (r + 170))
    (ready : Data (r + 82) → Prop) :
    let entry := finalTerminalEntryBank r
    let prep := finalTerminalPrepareBank r
    (∀ a : Data (r + 82), a.mem = x.mem →
      (∀ i, a.regs (destination i) = x.regs (prep (source i))) →
      (∀ i, (∀ j, destination j ≠ i) → a.regs i = x.regs (entry i)) →
      ∃ y, ExecBounded W L evaluate a y cost ∧
        y.regs (selectorUnitInterpreterBank r EntryRegs.result) = value ∧ ready y ∧
        FrameWords a y scratch scratchWords) →
    ∃ y, ExecBounded W L (directPackedEntryEvaluationCode source destination evaluate) x y (k + 1 + cost) ∧
      y.regs (finalTerminalPackedSummarySlots r).result = value ∧ ready (y.comap entry) ∧
      FrameWords x y scratch scratchWords ∧
      (∀ i : Fin 87, y.regs (prep i) = x.regs (prep i)) ∧
      y.regs (finalTerminalBranchZero r) = x.regs (finalTerminalBranchZero r) := by
  dsimp only
  intro hEval
  let entry := finalTerminalEntryBank r
  let prep := finalTerminalPrepareBank r
  have hEntry : entry.Injective := Fin.castAdd_injective (r + 82) 88
  have hOut (i : Fin (r + 82)) (q : Fin (r + 170)) (hq : r + 82 ≤ q.val) : entry i ≠ q := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = q.val at hv
    have := i.isLt
    omega
  have hSep (i j : Fin k) : prep (source i) ≠ entry (destination j) :=
    (hOut (destination j) (prep (source i)) (by change r + 82 ≤ _ + _; omega)).symm
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (prep ∘ source) (entry ∘ destination) (finalTerminalBranchZero r) (hEntry.comp hDest) hSep W L x
  obtain ⟨y, hy, ⟨hyValue, hyReady, hyMem⟩, hyFrame⟩ := TreeMain.execBounded_rename_post (x := a) hEntry
    (hEval (a.comap entry) haMem haCopy fun i hi => haFrame (entry i) (fun j => hEntry.ne (hi j)))
  have hyOutside (q : Fin (r + 170)) (hq : r + 82 ≤ q.val) : y.regs q = x.regs q :=
    (hyFrame q (fun i => hOut i q hq)).trans (haFrame q (fun i => hOut (destination i) q hq))
  refine ⟨y, ha.seq hy, hyValue, hyReady, ?_, fun i => hyOutside _ ?_, hyOutside _ ?_⟩
  · intro addr hd
    exact (hyMem addr hd).trans (congrFun haMem addr)
  · change r + 82 ≤ r + 82 + i.val
    omega
  · change r + 82 ≤ r + 169
    omega

/-- The direct root callback yields the exact summary array using the canonical
ordinal layout and the same frame as the shared summary writer. -/
theorem direct_root_packed_summary_execBounded {r W L j jStar depth base scratch scratchWords evalTime : ℕ}
    {labels : TruncationLabels j jStar} {x : Data (r + 180)}
    (p : TabulationPair F2 labels) (diamond : F2) (evaluate : Code Basis.standard (r + 170))
    {data : TruncationData labels} {S : BlockSummaryFamily F2 labels}
    (Y : TableFamily F2 (lagrangeQueryDictionary j)) (ready : Data (r + 170) → Prop) :
    let hCard : Fintype.card F2 = 2 ^ 1 := (Fintype.card_congr TwoBuild.binaryLetter).trans (Fintype.card_fin _)
    let typed := TwoBuild.binaryLetter.trans (finCongr hCard.symm)
    let hPos : 1 ≤ Fintype.card F2 := hCard.symm ▸ Nat.one_le_two_pow
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) typed
    let prepTime := directRootCoordinatePrepareTime jStar depth
    IsSummaryLayout data S (TwoBuild.summaryLayout jStar typed hPos) →
    FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := prepTime) (evalTime := evalTime)
      p ((directRootCoordinatePrepareCode jStar depth).rename (finalTerminalPrepareBank r))
      evaluate (finalTerminalPackedSummarySlots r) (finalTerminalPrepareBank r 67) (finalTerminalBranchZero r)
      coord diamond data Y ready →
    0 < W → summaryLength jStar (Fintype.card F2) ≤ W →
    Fits W (base + truncationBlocks j jStar) → base + truncationBlocks j jStar ≤ L →
    DisjointWords scratch scratchWords base (truncationBlocks j jStar) →
    x.regs 0 = base → x.regs 1 = truncationBlocks j jStar → x.regs 2 = Fintype.card
      (TableCoordinate F2 (lagrangeQueryDictionary jStar)) → x.regs 3 = stageFieldDegree jStar →
    ready (x.comap (summaryWordsBank (r + 170))) →
    ∃ y, ExecBounded W L (directRootPackedSummaryCode jStar depth evaluate) x y
        (summaryWordsTime (truncationBlocks j jStar) (Fintype.card
          (TableCoordinate F2 (lagrangeQueryDictionary jStar))) (prepTime + evalTime + 4)) ∧
      (∀ ν : Fin (truncationBlocks j jStar), y.mem (base + ν.val) = wordOfBits ((S p ν).summarize Y)) ∧
      SummaryWordsFrame x y base (truncationBlocks j jStar) scratch scratchWords ∧
      ready (y.comap (summaryWordsBank (r + 170))) ∧
      y.regs 0 = base ∧ y.regs 1 = truncationBlocks j jStar ∧
      y.regs 2 = Fintype.card (TableCoordinate F2 (lagrangeQueryDictionary jStar)) ∧ y.regs 3 = stageFieldDegree jStar := by
  dsimp only
  intro hs hCallback hW hWidth hFit hBound hSep hBase hCount hCoord hDegree hReady
  exact final_terminal_summary_preparation_execBounded p _ _ _ _ _ _ diamond hs
    (fun c b => TwoBuild.summaryLayout_val jStar _ _ c b) Y ready hCallback
    hW hWidth hFit hBound hSep hBase hCount hCoord hDegree hReady

end DesignPIR.Lib.RTreeTime
