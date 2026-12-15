import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.TwoServers.SharedCode
import CslibFrontier.Computability.WordRAM.Call

open private shared_prefix_count_le expanded_shared_word_lt projected_shared_word_lt
  from DesignPIR.Lib.TwoServers.SharedCode

/-! Expand and project a compact shared word at the physical word lengths admitted by the RAM. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM RamKit TwoServers

private def sharedBitBank (bit lo hi pos : Fin 21) : Fin 7 → Fin 21 :=
  ![bit, lo, hi, pos, 14, 19, 20]

private def wideSharedReadCode : Code Basis.standard 21 :=
  .seq (readTwoWordBitCode.rename (sharedBitBank 16 1 2 13)) <|
  .seq (readTwoWordBitCode.rename (sharedBitBank 17 3 4 13))
    (readTwoWordBitCode.rename (sharedBitBank 18 5 6 11))

private def wideSharedInsertCode (lo hi pos maskBit : Fin 21) : Code Basis.standard 21 :=
  .seq (.op (.bin .and 18 18 maskBit))
    (insertTwoWordBitCode.rename (sharedBitBank 18 lo hi pos))

private def wideSharedAdvanceCode : Code Basis.standard 21 :=
  .seq (.op (.bin .add 11 11 16)) <|
  .seq (.op (.bin .add 12 12 17))
    (.op (.bin .add 13 13 15))

private def wideSharedBody : Code Basis.standard 21 :=
  .seq wideSharedReadCode <|
  .seq (wideSharedInsertCode 7 8 13 16) <|
  .seq (wideSharedInsertCode 9 10 12 17) wideSharedAdvanceCode

private def wideSharedSetup : Code Basis.standard 21 :=
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 8 0)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (.const 10 0)) <|
  .seq (.op (.const 11 0)) <|
  .seq (.op (.const 12 0)) <|
  .seq (.op (.const 13 0)) <|
  .seq (.op (.width 14)) (.op (.const 15 1))

/-- Register 0 holds the logical width. Registers 1–2, 3–4, and 5–6 hold the
shared mask, answer mask, and compact shared word respectively, low word first.
Registers 7–8 and 9–10 return the expanded and projected words. Registers 11 and 12
return the shared and answer counts. -/
def wideSharedCode : Code Basis.standard 21 :=
  .seq wideSharedSetup (.loop (.lt 13 0) wideSharedBody)

theorem wideSharedCode_isRegOnly : IsRegOnlyCode wideSharedCode := by decide

private theorem wideSharedReadCode_exec {W : ℕ} (x : Data 21) (hW : 0 < W)
    (hwidth : x.regs 14 = W) (hinputs : ∀ r : Fin 21, r.val < 7 → Fits W (x.regs r))
    (hpos : Fits W (x.regs 13)) (hseen : Fits W (x.regs 11)) :
    ∃ y, ExecWithin W wideSharedReadCode x y 18 ∧
      y.regs 16 = wordBit (twoWordValue W (x.regs 1) (x.regs 2)) (x.regs 13) ∧
      y.regs 17 = wordBit (twoWordValue W (x.regs 3) (x.regs 4)) (x.regs 13) ∧
      y.regs 18 = wordBit (twoWordValue W (x.regs 5) (x.regs 6)) (x.regs 11) ∧
      y.mem = x.mem := by
  let sharedBank := sharedBitBank 16 1 2 13
  let answerBank := sharedBitBank 17 3 4 13
  let compactBank := sharedBitBank 18 5 6 11
  obtain ⟨a, ha, ⟨haBit, _, haMem⟩, _⟩ := ExecWithin.rename_post
    (by decide : Function.Injective sharedBank)
    (read_two_word_bit_code_exec (x.comap sharedBank) hW hwidth
      (hinputs 1 (by decide)) (hinputs 2 (by decide)) hpos)
  have haKeep (r : Fin 21) (hr : (readTwoWordBitCode.rename sharedBank).Preserves r) :
      a.regs r = x.regs r := ha.regs_eq hr
  obtain ⟨b, hb, ⟨hbBit, _, hbMem⟩, _⟩ := ExecWithin.rename_post
    (by decide : Function.Injective answerBank)
    (read_two_word_bit_code_exec (a.comap answerBank) hW
      (show a.regs 14 = W from (haKeep 14 (by decide)).trans hwidth)
      (show Fits W (a.regs 3) by rw [haKeep 3 (by decide)]; exact hinputs 3 (by decide))
      (show Fits W (a.regs 4) by rw [haKeep 4 (by decide)]; exact hinputs 4 (by decide))
      (show Fits W (a.regs 13) by rwa [haKeep 13 (by decide)]))
  have hab := ha.seq hb
  have hbKeep (r : Fin 21)
      (hr : ((readTwoWordBitCode.rename sharedBank).seq
        (readTwoWordBitCode.rename answerBank)).Preserves r) : b.regs r = x.regs r := hab.regs_eq hr
  obtain ⟨y, hy, ⟨hyBit, _, hyMem⟩, _⟩ := ExecWithin.rename_post
    (by decide : Function.Injective compactBank)
    (read_two_word_bit_code_exec (b.comap compactBank) hW
      (show b.regs 14 = W from (hbKeep 14 (by decide)).trans hwidth)
      (show Fits W (b.regs 5) by rw [hbKeep 5 (by decide)]; exact hinputs 5 (by decide))
      (show Fits W (b.regs 6) by rw [hbKeep 6 (by decide)]; exact hinputs 6 (by decide))
      (show Fits W (b.regs 11) by rwa [hbKeep 11 (by decide)]))
  change a.regs 16 = _ at haBit
  change b.regs 17 = wordBit (twoWordValue W (a.regs 3) (a.regs 4)) (a.regs 13) at hbBit
  change y.regs 18 = wordBit (twoWordValue W (b.regs 5) (b.regs 6)) (b.regs 11) at hyBit
  refine ⟨y, ha.seq (hb.seq hy), ?_, ?_, ?_, hyMem.trans (hbMem.trans haMem)⟩
  · exact (((hb.seq hy).regs_eq (by decide)).trans haBit)
  · rw [hy.regs_eq (by decide), hbBit, haKeep 3 (by decide), haKeep 4 (by decide),
      haKeep 13 (by decide)]
  · rwa [hbKeep 5 (by decide), hbKeep 6 (by decide), hbKeep 11 (by decide)] at hyBit

private theorem wideSharedInsertCode_exec {W : ℕ} (x : Data 21)
    {lo hi pos maskBit : Fin 21}
    (hbank : Function.Injective (sharedBitBank 18 lo hi pos)) (hwidth : x.regs 14 = W)
    (hlo : Fits W (x.regs lo)) (hhi : Fits W (x.regs hi))
    (hbit : x.regs maskBit < 2) (hW : 0 < W) (hpos : x.regs pos < 2 * W) :
    ∃ y, ExecWithin W (wideSharedInsertCode lo hi pos maskBit) x y 6 ∧
      Fits W (y.regs lo) ∧ Fits W (y.regs hi) ∧
      twoWordValue W (y.regs lo) (y.regs hi) = twoWordValue W (x.regs lo) (x.regs hi) |||
        ((x.regs 18 &&& x.regs maskBit) <<< x.regs pos) ∧
      y.regs 18 = x.regs 18 &&& x.regs maskBit ∧ y.mem = x.mem := by
  let digit := x.regs 18 &&& x.regs maskBit
  let a := x.set 18 digit
  have hdigit : digit < 2 := Nat.and_le_right.trans_lt hbit
  have ha : ExecWithin W (.op (.bin .and 18 18 maskBit)) x a 1 :=
    ExecWithin.bin (by change Fits W digit; exact (fits_one hW.ne').of_le (by omega))
  have hne (r : Fin 7) (hr : r ≠ 0) : sharedBitBank 18 lo hi pos r ≠ 18 :=
    fun he => hr (hbank he)
  have hal : a.regs lo = x.regs lo := Data.set_regs_of_ne (hne 1 (by decide)) _
  have hah : a.regs hi = x.regs hi := Data.set_regs_of_ne (hne 2 (by decide)) _
  have hap : a.regs pos = x.regs pos := Data.set_regs_of_ne (hne 3 (by decide)) _
  obtain ⟨y, hy, ⟨hyLo, hyHi, hyWord, hyFrame, hyMem⟩, _⟩ := ExecWithin.rename_post hbank
    (insert_two_word_bit_code_exec (a.comap (sharedBitBank 18 lo hi pos))
      (show a.regs 14 = W from (Data.set_regs_of_ne (by decide : (14 : Fin 21) ≠ 18) _).trans hwidth)
      (show Fits W (a.regs lo) by rwa [hal])
      (show Fits W (a.regs hi) by rwa [hah])
      (show a.regs 18 < 2 from hdigit)
      (show a.regs pos < 2 * W by rwa [hap]))
  change twoWordValue W (y.regs lo) (y.regs hi) =
    twoWordValue W (a.regs lo) (a.regs hi) ||| (a.regs 18 <<< a.regs pos) at hyWord
  have hyDigit : y.regs 18 = a.regs 18 := hyFrame 0 (by decide) (by decide) (by decide)
  exact ⟨y, ha.seq hy, hyLo, hyHi,
    by simpa only [hal, hah, hap, show a.regs 18 = digit from rfl] using hyWord, hyDigit, hyMem⟩

private theorem or_shift_eq_add {acc bit pos : ℕ} (hacc : acc < 2 ^ pos) (hbit : bit < 2) :
    acc ||| (bit <<< pos) = acc + bit * 2 ^ pos := by
  have h : bit = 0 ∨ bit = 1 := by omega
  rcases h with rfl | rfl
  · simp
  · simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_one, Nat.or_comm, Nat.add_comm] using
      (Nat.two_pow_add_eq_or_of_lt hacc 1).symm

private structure WideSharedScan (W : ℕ) (initial : Data 21) (i : ℕ) (x : Data 21) : Prop where
  inputs : ∀ r : Fin 21, r.val < 7 → x.regs r = initial.regs r
  physicalWidth : x.regs 14 = W
  one : x.regs 15 = 1
  expandedFits : Fits W (x.regs 7) ∧ Fits W (x.regs 8)
  projectedFits : Fits W (x.regs 9) ∧ Fits W (x.regs 10)
  expanded : twoWordValue W (x.regs 7) (x.regs 8) =
    expandedSharedWord (twoWordValue W (initial.regs 1) (initial.regs 2))
      (twoWordValue W (initial.regs 5) (initial.regs 6)) i
  projected : twoWordValue W (x.regs 9) (x.regs 10) =
    projectedSharedWord (twoWordValue W (initial.regs 1) (initial.regs 2))
      (twoWordValue W (initial.regs 3) (initial.regs 4))
      (twoWordValue W (initial.regs 5) (initial.regs 6)) i
  sharedCount : x.regs 11 = sharedPrefixCount (twoWordValue W (initial.regs 1) (initial.regs 2)) i
  answerCount : x.regs 12 = sharedPrefixCount (twoWordValue W (initial.regs 3) (initial.regs 4)) i
  memory : x.mem = initial.mem

private theorem wideSharedBody_exec {W : ℕ} {initial x : Data 21}
    (hW : 0 < W) (hwidth : initial.regs 0 ≤ 2 * W)
    (hinput : ∀ r : Fin 21, r.val < 7 → Fits W (initial.regs r))
    (hx : WideSharedScan W initial (x.regs 13) x) (hi : x.regs 13 < initial.regs 0) :
    ∃ y, ExecWithin W wideSharedBody x y 33 ∧
      WideSharedScan W initial (x.regs 13 + 1) y ∧ y.regs 13 = x.regs 13 + 1 := by
  let i := x.regs 13
  let mask := twoWordValue W (initial.regs 1) (initial.regs 2)
  let answer := twoWordValue W (initial.regs 3) (initial.regs 4)
  let compact := twoWordValue W (initial.regs 5) (initial.regs 6)
  let digit := sharedDigit mask compact i
  have hpos : Fits W i := (hinput 0 (by decide)).of_le hi.le
  have hseen : Fits W (x.regs 11) := by rw [hx.sharedCount]; exact hpos.of_le (shared_prefix_count_le _ _)
  have hanswerPos : sharedPrefixCount answer i < 2 * W := (shared_prefix_count_le _ _).trans_lt (hi.trans_le hwidth)
  have hinput' (r : Fin 21) (hr : r.val < 7) : Fits W (x.regs r) := by
    rw [hx.inputs r hr]
    exact hinput r hr
  obtain ⟨a, ha, haShared, haAnswer, haCompact, haMem⟩ :=
    wideSharedReadCode_exec x hW hx.physicalWidth hinput' hpos hseen
  have haKeep (r : Fin 21) (hr : wideSharedReadCode.Preserves r) :
      a.regs r = x.regs r := ha.regs_eq hr
  have haShared' : a.regs 16 = wordBit mask i := by
    simpa only [mask, i, hx.inputs 1 (by decide), hx.inputs 2 (by decide)] using haShared
  have haAnswer' : a.regs 17 = wordBit answer i := by
    simpa only [answer, i, hx.inputs 3 (by decide), hx.inputs 4 (by decide)] using haAnswer
  have haCompact' : a.regs 18 = wordBit compact (sharedPrefixCount mask i) := by
    simpa only [compact, mask, i, hx.inputs 5 (by decide), hx.inputs 6 (by decide), hx.sharedCount] using haCompact
  have haDigit : a.regs 18 &&& a.regs 16 = digit := by
    rw [haCompact', haShared']
    have h := word_bit_lt mask i
    have hb : wordBit mask i = 0 ∨ wordBit mask i = 1 := by omega
    rcases hb with hb | hb
    · simp [digit, sharedDigit, hb]
    · unfold digit sharedDigit
      rw [hb]
      change ((compact >>> sharedPrefixCount mask i) &&& 1) &&& 1 =
        (compact >>> sharedPrefixCount mask i) &&& 1
      rw [Nat.and_assoc, Nat.and_self]
  have hDigit : digit < 2 := haDigit ▸ Nat.and_le_right.trans_lt (haShared'.symm ▸ word_bit_lt mask i)
  obtain ⟨b, hb, hbLo, hbHi, hbExpanded, hbDigit, hbMem⟩ :=
    wideSharedInsertCode_exec a (lo := 7) (hi := 8) (pos := 13) (maskBit := 16)
      (by decide) ((haKeep 14 (by decide)).trans hx.physicalWidth)
      (by rw [haKeep 7 (by decide)]; exact hx.expandedFits.1)
      (by rw [haKeep 8 (by decide)]; exact hx.expandedFits.2)
      (by rw [haShared']; exact word_bit_lt _ _) hW
      (by rw [haKeep 13 (by decide)]; exact hi.trans_le hwidth)
  have hbKeep (r : Fin 21)
      (hr : (wideSharedReadCode.seq (wideSharedInsertCode 7 8 13 16)).Preserves r) :
      b.regs r = x.regs r := (ha.seq hb).regs_eq hr
  have hbAnswer : b.regs 17 = wordBit answer i := (hb.regs_eq (by decide)).trans haAnswer'
  have hbDigit' : b.regs 18 = digit := hbDigit.trans haDigit
  obtain ⟨c, hc, hcLo, hcHi, hcProjected, _, hcMem⟩ :=
    wideSharedInsertCode_exec b (lo := 9) (hi := 10) (pos := 12) (maskBit := 17)
      (by decide) ((hbKeep 14 (by decide)).trans hx.physicalWidth)
      (by rw [hbKeep 9 (by decide)]; exact hx.projectedFits.1)
      (by rw [hbKeep 10 (by decide)]; exact hx.projectedFits.2)
      (by rw [hbAnswer]; exact word_bit_lt _ _) hW
      (by rw [hbKeep 12 (by decide), hx.answerCount]; exact hanswerPos)
  have hcKeep (r : Fin 21)
      (hr : (wideSharedReadCode.seq
        ((wideSharedInsertCode 7 8 13 16).seq (wideSharedInsertCode 9 10 12 17))).Preserves r) :
      c.regs r = x.regs r := (ha.seq (hb.seq hc)).regs_eq hr
  have hcShared : c.regs 16 = wordBit mask i := ((hb.seq hc).regs_eq (by decide)).trans haShared'
  have hcAnswer : c.regs 17 = wordBit answer i := (hc.regs_eq (by decide)).trans hbAnswer
  have hnext : Fits W (i + 1) := (hinput 0 (by decide)).of_le hi
  have hsNext : Fits W (sharedPrefixCount mask (i + 1)) := hnext.of_le (shared_prefix_count_le _ _)
  have haNext : Fits W (sharedPrefixCount answer (i + 1)) := hnext.of_le (shared_prefix_count_le _ _)
  let y := (((c.set 11 (sharedPrefixCount mask (i + 1))).set 12
    (sharedPrefixCount answer (i + 1))).set 13 (i + 1))
  have hy : ExecWithin W wideSharedAdvanceCode c y 3 := by
    have hs : c.regs 11 + c.regs 16 = sharedPrefixCount mask (i + 1) := by
      rw [hcKeep 11 (by decide), hx.sharedCount, hcShared]
      rfl
    have hA : c.regs 12 + c.regs 17 = sharedPrefixCount answer (i + 1) := by
      rw [hcKeep 12 (by decide), hx.answerCount, hcAnswer]
      rfl
    have hI : c.regs 13 + c.regs 15 = i + 1 := by
      rw [hcKeep 13 (by decide), hcKeep 15 (by decide), hx.one]
    unfold wideSharedAdvanceCode
    wram_exec [hs, hA, hI, hsNext, haNext, hnext]
  have he : ExecWithin W wideSharedBody x y 33 := ha.seq (hb.seq (hc.seq hy))
  refine ⟨y, he, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩, rfl⟩
  · intro r hr
    refine (he.regs_eq ?_).trans (hx.inputs r hr)
    fin_cases r <;> first | decide | contradiction
  · exact (he.regs_eq (by decide)).trans hx.physicalWidth
  · exact (he.regs_eq (by decide)).trans hx.one
  · rw [(hc.seq hy).regs_eq (by decide : ((wideSharedInsertCode 9 10 12 17).seq
      wideSharedAdvanceCode).Preserves 7), (hc.seq hy).regs_eq (by decide : ((wideSharedInsertCode 9 10 12 17).seq
      wideSharedAdvanceCode).Preserves 8)]
    exact ⟨hbLo, hbHi⟩
  · exact ⟨(hy.regs_eq (by decide : wideSharedAdvanceCode.Preserves 9)).symm ▸ hcLo,
      (hy.regs_eq (by decide : wideSharedAdvanceCode.Preserves 10)).symm ▸ hcHi⟩
  · rw [(hc.seq hy).regs_eq (by decide : ((wideSharedInsertCode 9 10 12 17).seq
      wideSharedAdvanceCode).Preserves 7), (hc.seq hy).regs_eq (by decide : ((wideSharedInsertCode 9 10 12 17).seq
      wideSharedAdvanceCode).Preserves 8), hbExpanded, haKeep 7 (by decide),
      haKeep 8 (by decide), hx.expanded, haDigit, haKeep 13 (by decide)]
    rw [or_shift_eq_add (expanded_shared_word_lt mask compact i) hDigit]
    rfl
  · rw [hy.regs_eq (by decide : wideSharedAdvanceCode.Preserves 9),
      hy.regs_eq (by decide : wideSharedAdvanceCode.Preserves 10), hcProjected,
      hbKeep 9 (by decide), hbKeep 10 (by decide), hx.projected, hbDigit', hbAnswer,
      hbKeep 12 (by decide), hx.answerCount]
    rw [or_shift_eq_add (projected_shared_word_lt mask answer compact i)
      (Nat.and_le_right.trans_lt (word_bit_lt answer i))]
    rfl
  · exact hcMem.trans (hbMem.trans (haMem.trans hx.memory))

/-- Scan the logical width with a fixed number of register operations per bit. -/
theorem wideSharedCode_exec {W : ℕ} (x : Data 21)
    (hW : 0 < W) (hwidth : x.regs 0 ≤ 2 * W)
    (hinput : ∀ r : Fin 21, r.val < 7 → Fits W (x.regs r)) :
    let shared := twoWordValue W (x.regs 1) (x.regs 2)
    let answer := twoWordValue W (x.regs 3) (x.regs 4)
    let compact := twoWordValue W (x.regs 5) (x.regs 6)
    ∃ y, ExecWithin W wideSharedCode x y (35 * x.regs 0 + 11) ∧
      twoWordValue W (y.regs 7) (y.regs 8) = expandedSharedWord shared compact (x.regs 0) ∧
      twoWordValue W (y.regs 9) (y.regs 10) = projectedSharedWord shared answer compact (x.regs 0) ∧
      y.regs 11 = sharedPrefixCount shared (x.regs 0) ∧
      y.regs 12 = sharedPrefixCount answer (x.regs 0) ∧
      Fits W (y.regs 7) ∧ Fits W (y.regs 8) ∧ Fits W (y.regs 9) ∧ Fits W (y.regs 10) ∧
      (∀ r : Fin 21, r.val < 7 → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  dsimp only
  let a := ((((((((x.set 7 0).set 8 0).set 9 0).set 10 0).set 11 0).set 12 0).set 13 0).set 14 W).set 15 1
  have a0 : a.regs 13 = 0 := rfl
  have ha : ExecWithin W wideSharedSetup x a 9 := by
    unfold wideSharedSetup
    wram_exec [fits_zero W, fits_one hW.ne']
  have hx : WideSharedScan W x (a.regs 13) a := by
    refine ⟨?_, rfl, rfl, ⟨fits_zero W, fits_zero W⟩, ⟨fits_zero W, fits_zero W⟩, ?_, ?_, rfl, rfl, rfl⟩
    · intro r hr
      fin_cases r <;> first | rfl | contradiction
    · simp [a, Data.set, twoWordValue, expandedSharedWord]
    · simp [a, Data.set, twoWordValue, projectedSharedWord]
  obtain ⟨y, hy, h, _⟩ := ExecWithin.loop_count (index := 13) (limit := 0)
    (body := wideSharedBody) (N := x.regs 0) (T := 33) (WideSharedScan W x)
    (fun _ h => h.inputs 0 (by decide))
    (fun _ h hi => wideSharedBody_exec hW hwidth hinput h hi) (x := a) (by rw [a0]; omega) hx
  rw [a0, Nat.sub_zero] at hy
  exact ⟨y, (ha.seq hy).mono (by omega), h.expanded, h.projected, h.sharedCount, h.answerCount,
    h.expandedFits.1, h.expandedFits.2, h.projectedFits.1, h.projectedFits.2, h.inputs, h.memory⟩

end DesignPIR.Lib.RAddr
