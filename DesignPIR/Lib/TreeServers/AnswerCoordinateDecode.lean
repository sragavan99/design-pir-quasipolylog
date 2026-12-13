import DesignPIR.Lib.TreeBuild.ClientSetup
import DesignPIR.Lib.TreeServers.DecodingWeight

/-! Recover each stage's colex monomial index from the frozen packed answer coordinate. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild TreeClient

/-- The final colex monomial is the low digit of the latest output coordinate. -/
def answerMonomialDigit (J jStar : ℕ) : (depth : ℕ) → ℕ → Fin depth → ℕ
  | 0, _, i => Fin.elim0 i
  | depth + 1, ordinal, i =>
    let radix := answerWeightCount J jStar depth
    Fin.lastCases (ordinal % radix) (answerMonomialDigit J jStar depth (ordinal / radix)) i

/-- Row-major order uses the parent's output coordinate, then the current colex digit. -/
theorem task_answer_coord_val {n J jStar j level : ℕ} (u : TaskAt n J jStar level j)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) :
    (u.answerCoord (o, s)).val = (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar level) j s).val +
      TreeClient.maskLength (targetLength J jStar level) (selectorDegree jStar level * j) *
        (u.outputCoord o).val := rfl

/-- In range, the low digit and quotient recover the current mask and parent coordinate. -/
theorem task_answer_coord_split {n J jStar j level : ℕ} (u : TaskAt n J jStar level j)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) :
    (u.answerCoord (o, s)).val % answerWeightCount J jStar level =
        (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar level) j s).val ∧
      (u.answerCoord (o, s)).val / answerWeightCount J jStar level = (u.outputCoord o).val := by
  rw [task_answer_coord_val]
  let r := TreeClient.maskLength (targetLength J jStar level) (selectorDegree jStar level * j)
  have hr : r = answerWeightCount J jStar level := by simp only [r, answerWeightCount, u.stage_eq, answerCap]
  let i := TreeBuild.maskCoord u.targetCoord (selectorDegree jStar level) j s
  have hp : 0 < r := i.isLt.pos
  rw [← hr, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp, Nat.mod_eq_of_lt i.isLt,
    Nat.div_eq_of_lt i.isLt, zero_add]
  exact ⟨rfl, rfl⟩

private def answerDigitReadCode (level : ℕ) : Code Basis.standard 6 :=
  .seq (.op (.const 3 (7 * level + 3))) <|
  .seq (.op (.bin .add 3 1 3)) (.op (.load 4 3))

private def answerDigitFinishCode (level : ℕ) : Code Basis.standard 6 :=
  .seq (.op (.bin .mod 5 0 4)) <|
  .seq (.op (.bin .div 0 0 4)) <|
  .seq (.op (.const 3 level)) (.op (.bin .add 3 2 3))

private def answerDigitCode (level : ℕ) : Code Basis.standard 6 :=
  .seq (answerDigitReadCode level) <|
  .seq (answerDigitFinishCode level) (.op (.store 3 5))

/-- From answer ordinal 0 and dimension-table base 1, write the successive colex digits
at destination base 2 in top-to-bottom order. The degree and radix use the width-independent
client dimensions already available for each level. -/
def answerCoordinateDecodeCode : ℕ → Code Basis.standard 6
  | 0 => .op (.copy 0 0)
  | level + 1 => .seq (answerDigitCode level) (answerCoordinateDecodeCode level)

private theorem answer_digit_read_exec {W L table level radix : ℕ} {x : Data 6}
    (hbase : x.regs 1 = table) (haddr : Fits W (table + (7 * level + 3)))
    (hbelow : table + (7 * level + 3) < L) (hword : x.mem (table + (7 * level + 3)) = radix) :
    ∃ y, ExecBounded W L (answerDigitReadCode level) x y 3 ∧ y.regs 4 = radix ∧
      y.mem = x.mem ∧ ∀ r : Fin 6, r ≠ 3 → r ≠ 4 → y.regs r = x.regs r := by
  let a := x.set 3 (7 * level + 3)
  let b := a.set 3 (table + (7 * level + 3))
  let y := b.set 4 radix
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 3 (7 * level + 3))) x a 1 :=
    ExecBounded.const (haddr.of_le (Nat.le_add_left _ _))
  have hbase' : a.regs 1 = table := by simp [a, Data.set, hbase]
  have hadd : BinOp.add.eval (a.regs 1) (a.regs 3) = table + (7 * level + 3) := by
    simp [a, Data.set, hbase, BinOp.eval]
  have hb : ExecBounded W L (.op (.bin .add 3 1 3)) a b 1 := by
    dsimp only [b]
    rw [← hadd]
    exact ExecBounded.bin (hadd.symm ▸ haddr)
  have hload : ExecBounded (B := Basis.standard) W L (.op (.load 4 3)) b y 1 := by
    have hb3 : b.regs 3 = table + (7 * level + 3) := by simp [b, Data.set]
    simpa only [y, hb3, show b.mem = x.mem from rfl, hword] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (d := 4) (a := 3) (hb3.symm ▸ hbelow))
  exact ⟨y, ha.seq (hb.seq hload), by simp [y, Data.set], rfl,
    fun r h₃ h₄ => by simp [y, b, a, Data.set, h₃, h₄]⟩

private theorem answer_digit_finish_exec {W L out level value radix : ℕ} {x : Data 6}
    (hbase : x.regs 2 = out) (hval : x.regs 0 = value) (hrad : x.regs 4 = radix)
    (hfit : Fits W value) (haddr : Fits W (out + level)) :
    ∃ y, ExecBounded W L (answerDigitFinishCode level) x y 4 ∧
      y.regs 0 = value / radix ∧ y.regs 3 = out + level ∧ y.regs 5 = value % radix ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = out ∧ y.mem = x.mem := by
  have hdiv := hfit.of_le (Nat.div_le_self value radix)
  have hmod := hfit.of_le (Nat.mod_le value radix)
  have hlevel := haddr.of_le (Nat.le_add_left level out)
  obtain ⟨y, he, hp⟩ : ∃ y, Exec W (answerDigitFinishCode level) x y 4 ∧
      y.regs 0 = value / radix ∧ y.regs 3 = out + level ∧ y.regs 5 = value % radix ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = out ∧ y.mem = x.mem := by
    unfold answerDigitFinishCode
    wram_exec [hbase, hval, hrad, hdiv, hmod, hlevel, haddr]
    wram_simp [hbase, hval, hrad]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold answerDigitFinishCode; repeat' constructor)
    he.within, hp⟩

private theorem answer_digit_exec {W L table out level value radix : ℕ} {x : Data 6}
    (hval : x.regs 0 = value) (ht : x.regs 1 = table) (ho : x.regs 2 = out)
    (hfit : Fits W value) (htfit : Fits W (table + (7 * level + 3))) (hofit : Fits W (out + level))
    (htL : table + (7 * level + 3) < L) (hoL : out + level < L)
    (hword : x.mem (table + (7 * level + 3)) = radix) :
    ∃ y, ExecBounded W L (answerDigitCode level) x y 8 ∧
      y.regs 0 = value / radix ∧ y.regs 1 = table ∧ y.regs 2 = out ∧
      y.mem = Function.update x.mem (out + level) (value % radix) := by
  obtain ⟨a, ha, haRadix, haMem, haFrame⟩ := answer_digit_read_exec ht htfit htL hword
  obtain ⟨b, hb, hbVal, hbDest, hbBit, hbTable, hbOut, hbMem⟩ :=
    answer_digit_finish_exec (L := L) ((haFrame 2 (by decide) (by decide)).trans ho)
      ((haFrame 0 (by decide) (by decide)).trans hval) haRadix hfit hofit
  let y := b.write (out + level) (value % radix)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.store 3 5)) b y 1 := by
    simpa only [y, hbDest, hbBit] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := b) (a := 3) (s := 5) (hbDest.symm ▸ hoL))
  exact ⟨y, ha.seq (hb.seq hy), hbVal, hbTable.trans ((haFrame 1 (by decide) (by decide)).trans ht),
    hbOut, by simp [y, Data.write, hbMem, haMem]⟩

/-- The answer transmits one output number. This bounded splitter obtains the local colex
index for each selector coefficient extraction while preserving the dimension table. -/
theorem answer_coordinate_decode_execBounded {W L J jStar depth table out value : ℕ}
    {x : Data 6} (hval : x.regs 0 = value) (ht : x.regs 1 = table) (ho : x.regs 2 = out)
    (hvalue : value < outputCount J jStar depth) (hfit : Fits W value)
    (hAddr : Fits W (table + 7 * depth)) (hAddr' : Fits W (out + depth))
    (hL : table + 7 * depth ≤ L) (hL' : out + depth ≤ L)
    (hsep : table + 7 * depth ≤ out ∨ out + depth ≤ table)
    (hradix : ∀ i < depth, x.mem (table + (7 * i + 3)) = answerWeightCount J jStar i) :
    ∃ y, ExecBounded W L (answerCoordinateDecodeCode depth) x y (8 * depth + 1) ∧
      y.regs 0 = 0 ∧ y.regs 1 = table ∧ y.regs 2 = out ∧
      (∀ i : Fin depth, y.mem (out + i.val) = answerMonomialDigit J jStar depth value i) ∧
      ∀ a, a < out ∨ out + depth ≤ a → y.mem a = x.mem a := by
  induction depth generalizing value x with
  | zero =>
    have hv : value = 0 := by simpa [outputCount] using hvalue
    exact ⟨x, by simpa [answerCoordinateDecodeCode, Data.set] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 0) (s := 0)),
      hval.trans hv, ht, ho, fun i => i.elim0, fun _ _ => rfl⟩
  | succ depth ih =>
    let r := answerWeightCount J jStar depth
    have hmul : outputCount J jStar (depth + 1) = outputCount J jStar depth * r := rfl
    have hr : 0 < r := by
      by_contra h
      have hr : r = 0 := by omega
      rw [hmul, hr, mul_zero] at hvalue
      omega
    have hval' : value / r < outputCount J jStar depth := by
      rw [Nat.div_lt_iff_lt_mul hr, ← hmul]
      exact hvalue
    obtain ⟨a, ha, haVal, haTable, haOut, haMem⟩ :=
      answer_digit_exec (L := L) (level := depth) (radix := r) hval ht ho hfit
      (hAddr.of_le (by omega)) (hAddr'.of_le (by omega)) (by omega) (by omega)
      (hradix depth (Nat.lt_succ_self _))
    have hrest (i : ℕ) (hi : i < depth) :
        a.mem (table + (7 * i + 3)) = answerWeightCount J jStar i := by
      rw [haMem, Function.update_of_ne (by rcases hsep with h | h <;> omega)]
      exact hradix i (hi.trans (Nat.lt_succ_self _))
    have hsep' : table + 7 * depth ≤ out ∨ out + depth ≤ table := by rcases hsep with h | h <;> omega
    obtain ⟨y, hy, hyVal, hyTable, hyOut, hyDigits, hyFrame⟩ := ih (x := a) (value := value / r)
      haVal haTable haOut hval' (hfit.of_le (Nat.div_le_self ..))
      (hAddr.of_le (by omega)) (hAddr'.of_le (by omega)) (by omega) (by omega) hsep' hrest
    refine ⟨y, (ha.seq hy).mono (show 8 + (8 * depth + 1) ≤ 8 * (depth + 1) + 1 by omega),
      hyVal, hyTable, hyOut, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [hyFrame (out + (Fin.last depth).val) (Or.inr (by simp)), haMem, Fin.val_last, Function.update_self]
        simp [answerMonomialDigit, r]
      | cast i => simpa [answerMonomialDigit] using hyDigits i
    · intro addr h
      rw [hyFrame addr (by rcases h with h | h <;> omega), haMem,
        Function.update_of_ne (by rcases h with h | h <;> omega)]

end DesignPIR.Lib.TreeServers
