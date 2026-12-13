import DesignPIR.Lib.RamKit.Encoding
import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Read terminal geometry and gather the corresponding packed record letters. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset

/-- The letters of a record occupy consecutive fields, in increasing position order. -/
def recordDigit (record letterBits position : ℕ) : ℕ :=
  (record >>> (letterBits * position)) &&& (2 ^ letterBits - 1)

theorem record_digit_eq_div_mod (record letterBits position : ℕ) :
    recordDigit record letterBits position = record / (2 ^ letterBits) ^ position % 2 ^ letterBits := by
  simp only [recordDigit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

theorem record_digit_lt (record letterBits position : ℕ) :
    recordDigit record letterBits position < 2 ^ letterBits := by
  rw [record_digit_eq_div_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The selected letters, concatenated low first in the given order. -/
def projectRecord (record letterBits : ℕ) (positions : ℕ → ℕ) (count : ℕ) : ℕ :=
  ∑ i ∈ range count, recordDigit record letterBits (positions i) * 2 ^ (letterBits * i)

theorem project_record_lt (record letterBits : ℕ) (positions : ℕ → ℕ) (count : ℕ) :
    projectRecord record letterBits positions count < 2 ^ (letterBits * count) := by
  induction count with
  | zero => simp [projectRecord]
  | succ i ih =>
    have hd := record_digit_lt record letterBits (positions i)
    simp only [projectRecord, sum_range_succ] at ih ⊢
    calc
      _ < 2 ^ (letterBits * i) +
          recordDigit record letterBits (positions i) * 2 ^ (letterBits * i) :=
        Nat.add_lt_add_right ih _
      _ = (recordDigit record letterBits (positions i) + 1) * 2 ^ (letterBits * i) := by ring
      _ ≤ 2 ^ letterBits * 2 ^ (letterBits * i) :=
        Nat.mul_le_mul_right _ hd
      _ = _ := by rw [Nat.mul_succ, pow_add, Nat.mul_comm]

private def gatherAddressCode : Code Basis.standard 11 :=
  .op (.bin .add 8 1 5)

private def gatherDigitCode : Code Basis.standard 11 :=
  .seq (.op (.bin .mul 9 3 8)) <|
  .seq (.op (.bin .shiftRight 10 0 9)) <|
  .seq (.op (.bin .and 10 10 6)) <|
  .seq (.op (.bin .mul 9 3 5)) <|
  .seq (.op (.bin .shiftLeft 10 10 9)) <|
  .seq (.op (.bin .add 4 4 10)) <|
       (.op (.bin .add 5 5 7))

private def gatherBodyCode : Code Basis.standard 11 :=
  .seq gatherAddressCode (.seq (.op (.load 8 8)) gatherDigitCode)

private def gatherSetupCode : Code Basis.standard 11 :=
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 7 1)) <|
  .seq (.op (.bin .shiftLeft 6 7 3)) <|
       (.op (.bin .sub 6 6 7))

/-- Copy the letters at the positions given by consecutive memory words.
Registers 0–3 hold the packed input record, positions base, count and letter width.
Register 4 returns the selected letters and the remaining registers are scratch. -/
def projectRecordCode : Code Basis.standard 11 :=
  .seq gatherSetupCode (.loop (.lt 5 2) gatherBodyCode)

/-- Input and fitting requirements for the packed letter projection. -/
structure RecordProjectCall (W L record base count letterBits : ℕ) (positions : ℕ → ℕ)
    (x : Data 11) : Prop where
  record_reg : x.regs 0 = record
  base_reg : x.regs 1 = base
  count_reg : x.regs 2 = count
  width_reg : x.regs 3 = letterBits
  geometry : ∀ i < count, x.mem (base + i) = positions i
  record_fits : Fits W record
  cursor_fits : Fits W count
  address_fits : Fits W (base + count)
  address_bound : base + count ≤ L
  mask_fits : Fits W (2 ^ letterBits)
  shift_fits : ∀ i < count, Fits W (letterBits * positions i)
  word_width : letterBits * count ≤ W

private structure GatherInvariant (record base count letterBits : ℕ) (positions mem : ℕ → ℕ)
    (i : ℕ) (x : Data 11) : Prop where
  record_reg : x.regs 0 = record
  base_reg : x.regs 1 = base
  count_reg : x.regs 2 = count
  width_reg : x.regs 3 = letterBits
  result_reg : x.regs 4 = projectRecord record letterBits positions i
  cursor_reg : x.regs 5 = i
  mask_reg : x.regs 6 = 2 ^ letterBits - 1
  one_reg : x.regs 7 = 1
  memory : x.mem = mem

private theorem setup_gather_exec {W L record base count letterBits : ℕ} {positions : ℕ → ℕ}
    {x : Data 11} (call : RecordProjectCall W L record base count letterBits positions x) :
    ∃ a, ExecBounded W L gatherSetupCode x a 5 ∧
      GatherInvariant record base count letterBits positions x.mem 0 a := by
  have hzero := fits_zero W
  have hone : Fits W 1 := call.mask_fits.of_le Nat.one_le_two_pow
  have hmask : Fits W (2 ^ letterBits - 1) := call.mask_fits.of_le (Nat.sub_le ..)
  have hpow : Fits W (2 ^ letterBits) := call.mask_fits
  obtain ⟨a, he, ha⟩ : ∃ a, Exec W gatherSetupCode x a 5 ∧
      GatherInvariant record base count letterBits positions x.mem 0 a := by
    unfold gatherSetupCode
    wram_exec (disch := assumption) [call.width_reg, Nat.shiftLeft_eq, one_mul]
    constructor <;> wram_simp [call.record_reg, call.base_reg, call.count_reg,
      call.width_reg, projectRecord, Nat.shiftLeft_eq, one_mul]
    simp
  exact ⟨a, ExecBounded.of_execWithin_regOnly (by decide) he.within, ha⟩

private theorem gather_body_exec {W L record base count letterBits i : ℕ} {positions : ℕ → ℕ}
    {initial x : Data 11} (call : RecordProjectCall W L record base count letterBits positions initial)
    (hx : GatherInvariant record base count letterBits positions initial.mem i x) (hi : i < count) :
    ∃ y, ExecBounded W L gatherBodyCode x y 9 ∧
      GatherInvariant record base count letterBits positions initial.mem (i + 1) y := by
  let addr := base + i
  let a := x.set 8 addr
  let b := a.set 8 (positions i)
  have haddr : Fits W addr := call.address_fits.of_le (Nat.add_le_add_left hi.le _)
  have hp : addr < L := (Nat.add_lt_add_left hi _).trans_le call.address_bound
  have ha : ExecBounded W L gatherAddressCode x a 1 := by
    have hvalue : BinOp.add.eval (x.regs 1) (x.regs 5) = addr := by simp [hx.base_reg, hx.cursor_reg, addr]
    have hb := ExecBounded.bin (d := (8 : Fin 11)) (L := L) (x := x) (f := .add)
      (i := 1) (j := 5) (hvalue ▸ haddr)
    simpa only [a, gatherAddressCode, hvalue] using hb
  have hb : ExecBounded W L (.op (.load 8 8) : Code Basis.standard 11) a b 1 := by
    simpa only [a, b, addr, Data.set_regs, Function.update_self, Data.set_mem, hx.memory, call.geometry i hi]
      using (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := a) (d := 8) (a := 8)
        (by simpa [a, Data.set] using hp))
  have hf₀ := call.shift_fits i hi
  have hf₁ : Fits W (record >>> (letterBits * positions i)) :=
    call.record_fits.of_le (Nat.shiftRight_le _ _)
  have hf₂ : Fits W (recordDigit record letterBits (positions i)) :=
    (record_digit_lt ..).trans call.mask_fits
  have hiexp : letterBits * (i + 1) ≤ W :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)).trans call.word_width
  have hf₃ : Fits W (letterBits * i) :=
    (show Fits W W from Nat.lt_two_pow_self).of_le
      ((Nat.mul_le_mul_left _ (Nat.le_succ i)).trans hiexp)
  have hf₄ : Fits W (projectRecord record letterBits positions (i + 1)) :=
    (project_record_lt ..).trans_le (Nat.pow_le_pow_right two_pos hiexp)
  have hsum : projectRecord record letterBits positions i +
      (recordDigit record letterBits (positions i) <<< (letterBits * i)) =
      projectRecord record letterBits positions (i + 1) := by
    simp only [projectRecord, sum_range_succ, Nat.shiftLeft_eq]
  have hf₅ : Fits W (recordDigit record letterBits (positions i) <<< (letterBits * i)) :=
    hf₄.of_le (by omega)
  have hf₆ : Fits W (i + 1) := call.cursor_fits.of_le (Nat.succ_le_of_lt hi)
  have hf₇ : Fits W (projectRecord record letterBits positions i +
      (recordDigit record letterBits (positions i) <<< (letterBits * i))) := hsum ▸ hf₄
  have b0 : b.regs 0 = record := by wram_simp [b, a, hx.record_reg]
  have b3 : b.regs 3 = letterBits := by wram_simp [b, a, hx.width_reg]
  have b4 : b.regs 4 = projectRecord record letterBits positions i := by wram_simp [b, a, hx.result_reg]
  have b5 : b.regs 5 = i := by wram_simp [b, a, hx.cursor_reg]
  have b6 : b.regs 6 = 2 ^ letterBits - 1 := by wram_simp [b, a, hx.mask_reg]
  have b7 : b.regs 7 = 1 := by wram_simp [b, a, hx.one_reg]
  have b8 : b.regs 8 = positions i := by wram_simp [b]
  have hf₂' := hf₂
  have hf₅' := hf₅
  have hf₇' := hf₇
  simp only [recordDigit] at hf₂' hf₅' hf₇'
  obtain ⟨y, hy, hydata⟩ : ∃ y, Exec W gatherDigitCode b y 7 ∧
      GatherInvariant record base count letterBits positions initial.mem (i + 1) y := by
    unfold gatherDigitCode
    wram_exec (disch := assumption) [b0, b3, b4, b5, b6, b7, b8]
    constructor <;>
      wram_simp [b, a, hx.base_reg, hx.count_reg, hx.memory, b0, b3, b4, b5, b6, b7, b8,
        hsum]
    exact hsum
  exact ⟨y, ha.seq (hb.seq (ExecBounded.of_execWithin_regOnly (by decide) hy.within)), hydata⟩

/-- The packed gather reads exactly the indicated positions and preserves every memory word.
Its loop counts positions, so admitting a larger word width adds no iterations. -/
theorem project_record_code_execBounded {W L record base count letterBits : ℕ}
    {positions : ℕ → ℕ} {x : Data 11}
    (call : RecordProjectCall W L record base count letterBits positions x) :
    ∃ y, ExecBounded W L projectRecordCode x y (11 * count + 7) ∧
      y.regs 4 = projectRecord record letterBits positions count ∧ y.mem = x.mem := by
  obtain ⟨a, ha, haI⟩ := setup_gather_exec call
  let I (r : ℕ) (_ : Unit) (b : Data 11) :=
    r ≤ count ∧ GatherInvariant record base count letterBits positions x.mem (count - r) b
  have hI : I count () a := ⟨le_rfl, by simpa using haI⟩
  have hloop : ∃ b, ExecBounded W L (.loop (.lt 5 2) gatherBodyCode) a b (11 * count + 2) ∧
      I 0 () b := by
    obtain ⟨b, hb, hIb⟩ := ExecBounded.loop_invariant_state_additive
      (cond := .lt 5 2) (code := gatherBodyCode) (C := 0) (D := 9) I id (fun _ => 0)
      (by intro s z hz; simp [Cond.holds_lt, hz.2.cursor_reg, hz.2.count_reg])
      (by
        intro r s z hz
        have hr := hz.1
        have hr' : count - (r + 1) < count := by omega
        refine ⟨Cond.holds_lt.mpr (by rw [hz.2.cursor_reg, hz.2.count_reg]; exact hr'), ?_⟩
        obtain ⟨y, hy, hdata⟩ := gather_body_exec call hz.2 hr'
        exact ⟨y, by simpa using hy, by
          refine ⟨by omega, ?_⟩
          simpa only [show count - (r + 1) + 1 = count - r by omega] using hdata⟩)
      (s := ()) hI
    exact ⟨b, hb.mono (by simp), hIb⟩
  obtain ⟨y, hy, hyI⟩ := hloop
  refine ⟨y, (ha.seq hy).mono (by omega), ?_, hyI.2.memory⟩
  simpa only [Nat.sub_zero] using hyI.2.result_reg

end DesignPIR.Lib.TreeServers
