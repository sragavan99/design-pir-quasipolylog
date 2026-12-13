import DesignPIR.Lib.TreeServers.OnlineProbe

/-! Pack the terminal summary words into the low-first offset of a stored leaf probe. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset TreeBuild

private def summaryOffsetPrefix (width : ℕ) (digit : ℕ → ℕ) (count : ℕ) : ℕ :=
  ∑ ν ∈ range count, digit ν * 2 ^ (width * ν)

private theorem summary_offset_prefix_lt {width count : ℕ} {digit : ℕ → ℕ}
    (h : ∀ ν < count, digit ν < 2 ^ width) : summaryOffsetPrefix width digit count < 2 ^ (width * count) := by
  induction count with
  | zero => simp [summaryOffsetPrefix]
  | succ count ih =>
    simp only [summaryOffsetPrefix, sum_range_succ]
    calc
      _ < 2 ^ (width * count) + digit count * 2 ^ (width * count) :=
        Nat.add_lt_add_right (ih (fun ν hν => h ν (by omega))) _
      _ = (digit count + 1) * 2 ^ (width * count) := by ring
      _ ≤ 2 ^ width * 2 ^ (width * count) := Nat.mul_le_mul_right _ (h count (by omega))
      _ = _ := by rw [Nat.mul_succ, pow_add, Nat.mul_comm]

private def summaryOffsetSetup : Code Basis.standard 8 :=
  .seq (.op (.const 3 0)) <| .seq (.op (.const 4 0)) (.op (.const 5 1))

private def summaryOffsetAddress : Code Basis.standard 8 := .op (.bin .add 6 0 4)

private def summaryOffsetAppend : Code Basis.standard 8 :=
  .seq (.op (.bin .mul 7 2 4)) <|
  .seq (.op (.bin .shiftLeft 6 6 7)) <|
  .seq (.op (.bin .add 3 3 6)) (.op (.bin .add 4 4 5))

private def summaryOffsetBody : Code Basis.standard 8 :=
  .seq summaryOffsetAddress <| .seq (.op (.load 6 6)) summaryOffsetAppend

/-- Read summary words from base 0 in terminal order. Registers 1 and 2 hold their
count and bit width. Register 3 returns the packed offset. -/
def summaryOffsetCode : Code Basis.standard 8 :=
  .seq summaryOffsetSetup (.loop (.lt 4 1) summaryOffsetBody)

private structure SummaryOffsetInvariant (base count width : ℕ) (digit mem : ℕ → ℕ)
    (i : ℕ) (x : Data 8) : Prop where
  base_reg : x.regs 0 = base
  count_reg : x.regs 1 = count
  width_reg : x.regs 2 = width
  offset_reg : x.regs 3 = summaryOffsetPrefix width digit i
  cursor_reg : x.regs 4 = i
  one_reg : x.regs 5 = 1
  memory : x.mem = mem

private theorem summary_offset_setup_exec {W L base count width : ℕ} {digit : ℕ → ℕ} {x : Data 8}
    (hW : 0 < W) (hb : x.regs 0 = base) (hc : x.regs 1 = count) (hw : x.regs 2 = width) :
    ∃ y, ExecBounded W L summaryOffsetSetup x y 3 ∧
      SummaryOffsetInvariant base count width digit x.mem 0 y := by
  have hzero := fits_zero W
  have hone := fits_one hW.ne'
  obtain ⟨y, he, hy⟩ : ∃ y, Exec W summaryOffsetSetup x y 3 ∧
      SummaryOffsetInvariant base count width digit x.mem 0 y := by
    unfold summaryOffsetSetup
    wram_exec (disch := assumption) []
    constructor <;> wram_simp [hb, hc, hw, summaryOffsetPrefix]
    simp
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) he.within, hy⟩

private theorem summary_offset_body_exec {W L base count width i : ℕ} {digit mem : ℕ → ℕ}
    {x : Data 8} (hx : SummaryOffsetInvariant base count width digit mem i x) (hi : i < count)
    (hfAddr : Fits W (base + count)) (hAddr : base + count ≤ L)
    (hfSize : Fits W (width * count)) (hfTotal : width * count ≤ W)
    (hmem : ∀ ν < count, mem (base + ν) = digit ν)
    (hdigit : ∀ ν < count, digit ν < 2 ^ width) :
    ∃ y, ExecBounded W L summaryOffsetBody x y 6 ∧
      SummaryOffsetInvariant base count width digit mem (i + 1) y := by
  let a := x.set 6 (base + i)
  let b := a.set 6 (digit i)
  have haddrFit := hfAddr.of_le (show base + i ≤ base + count by omega)
  have hiFit := hfAddr.of_le (show i + 1 ≤ base + count by omega)
  have hshiftFit := hfSize.of_le (Nat.mul_le_mul_left width hi.le)
  have hnextFit : Fits W (summaryOffsetPrefix width digit (i + 1)) :=
    (summary_offset_prefix_lt (fun ν hν => hdigit ν (by omega))).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left width (by omega : i + 1 ≤ count)).trans hfTotal))
  have hnext : summaryOffsetPrefix width digit i + (digit i <<< (width * i)) =
      summaryOffsetPrefix width digit (i + 1) := by
    simp only [summaryOffsetPrefix, sum_range_succ, Nat.shiftLeft_eq]
  have htermFit : Fits W (digit i <<< (width * i)) := hnextFit.of_le (by omega)
  have hsumFit : Fits W (summaryOffsetPrefix width digit i + (digit i <<< (width * i))) := hnext ▸ hnextFit
  have ha : ExecBounded (B := Basis.standard) W L summaryOffsetAddress x a 1 := by
    unfold summaryOffsetAddress
    simpa [a, hx.base_reg, hx.cursor_reg, BinOp.eval] using
      (ExecBounded.bin (w := W) (L := L) (x := x) (f := .add)
        (d := 6) (i := 0) (j := 4)
        (show Fits W (BinOp.add.eval (x.regs 0) (x.regs 4)) by
          simpa [hx.base_reg, hx.cursor_reg, BinOp.eval] using haddrFit))
  have ha6 : a.regs 6 = base + i := by simp [a, Data.set]
  have ham : a.mem (a.regs 6) = digit i := by
    rw [ha6, show a.mem = x.mem from rfl, hx.memory, hmem i hi]
  have hb : ExecBounded (B := Basis.standard) W L (.op (.load 6 6)) a b 1 := by
    simpa only [b, ham] using (ExecBounded.load (B := Basis.standard) (w := W) (L := L)
      (x := a) (d := 6) (a := 6) (by rw [ha6]; omega))
  obtain ⟨y, hy, hI⟩ : ∃ y, Exec W summaryOffsetAppend b y 4 ∧
      SummaryOffsetInvariant base count width digit mem (i + 1) y := by
    have b0 : b.regs 0 = base := by simp [b, a, Data.set, hx.base_reg]
    have b1 : b.regs 1 = count := by simp [b, a, Data.set, hx.count_reg]
    have b2 : b.regs 2 = width := by simp [b, a, Data.set, hx.width_reg]
    have b3 : b.regs 3 = summaryOffsetPrefix width digit i := by simp [b, a, Data.set, hx.offset_reg]
    have b4 : b.regs 4 = i := by simp [b, a, Data.set, hx.cursor_reg]
    have b5 : b.regs 5 = 1 := by simp [b, a, Data.set, hx.one_reg]
    have b6 : b.regs 6 = digit i := by simp [b, Data.set]
    unfold summaryOffsetAppend
    wram_exec (disch := assumption) [b2, b3, b4, b5, b6]
    constructor <;> wram_simp [b0, b1, b2, b3, b4, b5, b6, hnext, b, a, hx.memory]
  exact ⟨y, ha.seq (hb.seq (ExecBounded.of_execWithin_regOnly (by decide) hy.within)), hI⟩

/-- Reading the per-terminal summary codes yields the exact frozen leaf address offset.
The loop's bound depends on the number of terminals and all reads are inside the given frontier. -/
theorem summary_offset_code_execBounded {W L base count width : ℕ} {x : Data 8}
    (h : Fin count → Bits width) (hW : 0 < W)
    (hb : x.regs 0 = base) (hc : x.regs 1 = count) (hw : x.regs 2 = width)
    (hfAddr : Fits W (base + count)) (hAddr : base + count ≤ L)
    (hfSize : Fits W (width * count)) (hfTotal : width * count ≤ W)
    (hmem : ∀ ν : Fin count, x.mem (base + ν.val) = (leafSummaryCode (h ν)).val) :
    ∃ y, ExecBounded W L summaryOffsetCode x y (8 * count + 5) ∧
      y.regs 3 = (leafSummaryTupleCode h).val ∧ y.mem = x.mem := by
  let digit (ν : ℕ) := if hν : ν < count then (leafSummaryCode (h ⟨ν, hν⟩)).val else 0
  have hwords (ν : ℕ) (hν : ν < count) : x.mem (base + ν) = digit ν := by
    simpa only [digit, dite_eq_left hν] using hmem ⟨ν, hν⟩
  have hwidth (ν : ℕ) (hν : ν < count) : digit ν < 2 ^ width := by
    simpa only [digit, dite_eq_left hν] using (leafSummaryCode (h ⟨ν, hν⟩)).isLt
  obtain ⟨a, ha, haI⟩ := summary_offset_setup_exec (L := L) (digit := digit) hW hb hc hw
  let I (remaining : ℕ) (_ : Unit) (s : Data 8) :=
    remaining ≤ count ∧ SummaryOffsetInvariant base count width digit x.mem (count - remaining) s
  have hI : I count () a := ⟨le_rfl, by simpa using haI⟩
  obtain ⟨y, hy, hyI⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt 4 1) (code := summaryOffsetBody) (C := 0) (D := 6) I id (fun _ => 0)
    (by intro s z hz; simp [Cond.holds_lt, hz.2.cursor_reg, hz.2.count_reg])
    (by
      intro rem s z hz
      have hr := hz.1
      have hk : count - (rem + 1) < count := by omega
      refine ⟨Cond.holds_lt.mpr (by rw [hz.2.cursor_reg, hz.2.count_reg]; exact hk), ?_⟩
      obtain ⟨u, hu, huI⟩ := summary_offset_body_exec hz.2 hk hfAddr hAddr hfSize hfTotal hwords hwidth
      exact ⟨u, by simpa using hu, by refine ⟨by omega, ?_⟩; convert huI using 1; omega⟩)
    (s := ()) hI
  refine ⟨y, (ha.seq hy).mono (by simp; omega), ?_, hyI.2.memory⟩
  rw [hyI.2.offset_reg, Nat.sub_zero, leafSummaryTupleCode_val, summaryOffsetPrefix,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun ν _ => ?_
  simp only [digit, dite_eq_left ν.isLt, Fin.eta, ← pow_mul]

end DesignPIR.Lib.TreeServers
