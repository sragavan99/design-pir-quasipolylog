import DesignPIR.Lib.TreeServers.RecordShared
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Emit position-letter pairs for the inverse of one component transition. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit

/-- Terminal letters appear in terminal-major order, paired with the geometry row. -/
def terminalAssignments (positions : ℕ → ℕ) (terminal m count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun i => (positions i, recordDigit terminal m i)

/-- Shared letters appear at the selected positions, in ascending position order. -/
def sharedAssignments (mask shared m width : ℕ) : List (ℕ × ℕ) :=
  ((List.range width).filter fun i => mask.testBit i).map fun i =>
    (i, recordDigit shared m (sharedRank mask i))

@[simp] theorem terminal_assignments_length (positions : ℕ → ℕ) (terminal m count : ℕ) :
    (terminalAssignments positions terminal m count).length = count := by
  simp [terminalAssignments]

@[simp] theorem terminal_assignments_succ (positions : ℕ → ℕ) (terminal m count : ℕ) :
    terminalAssignments positions terminal m (count + 1) =
      terminalAssignments positions terminal m count ++ [(positions count, recordDigit terminal m count)] := by
  simp [terminalAssignments, List.range_succ]

theorem shared_assignments_succ (mask shared m width : ℕ) :
    sharedAssignments mask shared m (width + 1) = sharedAssignments mask shared m width ++
      (if mask.testBit width then [(width, recordDigit shared m (sharedRank mask width))] else []) := by
  by_cases h : mask.testBit width = true <;> simp [sharedAssignments, List.range_succ, h]

@[simp] theorem shared_assignments_length (mask shared m width : ℕ) :
    (sharedAssignments mask shared m width).length = sharedRank mask width := by
  induction width with
  | zero => simp [sharedAssignments, sharedRank]
  | succ i ih =>
    rw [shared_assignments_succ, shared_rank_succ, List.length_append, ih]
    cases mask.testBit i <;> simp

/-- The pairs returned by the assignment routine. -/
def regionAssignments (positions : ℕ → ℕ) (terminal mask shared m count width : ℕ) : List (ℕ × ℕ) :=
  terminalAssignments positions terminal m count ++ sharedAssignments mask shared m width

/-- Exact adjacent pairs and the frame of all words beyond the emitted interval. -/
structure RegionAssignmentsAt (base : ℕ) (pairs : List (ℕ × ℕ)) (before after : ℕ → ℕ) : Prop where
  position : ∀ i < pairs.length, after (base + 2 * i) = (pairs.getD i (0, 0)).1
  letter : ∀ i < pairs.length, after (base + 2 * i + 1) = (pairs.getD i (0, 0)).2
  frame : ∀ a, a < base ∨ base + 2 * pairs.length ≤ a → after a = before a

private theorem RegionAssignmentsAt.empty (base : ℕ) (mem : ℕ → ℕ) :
    RegionAssignmentsAt base [] mem mem :=
  ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩

private theorem RegionAssignmentsAt.append {base : ℕ} {pairs : List (ℕ × ℕ)}
    {before mem : ℕ → ℕ} (h : RegionAssignmentsAt base pairs before mem) (p a : ℕ) :
    RegionAssignmentsAt base (pairs ++ [(p, a)]) before
      (Function.update (Function.update mem (base + 2 * pairs.length) p) (base + 2 * pairs.length + 1) a) := by
  constructor
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hnow : i < pairs.length
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        List.getD_append _ _ _ _ hnow, h.position _ hnow]
    · have he : i = pairs.length := by omega
      subst i
      rw [Function.update_of_ne (by omega), Function.update_self,
        List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hnow : i < pairs.length
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        List.getD_append _ _ _ _ hnow, h.letter _ hnow]
    · have he : i = pairs.length := by omega
      subst i
      rw [Function.update_self, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
  · intro w hw
    simp only [List.length_append, List.length_singleton] at hw
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h.frame w (by omega)

private def emitPairCode : Code Basis.standard 18 :=
  .seq (.op (.bin .add 17 8 8)) <|
  .seq (.op (.bin .add 17 0 17)) <|
  .seq (.op (.store 17 14)) <|
  .seq (.op (.bin .add 17 17 11)) <|
  .seq (.op (.store 17 15)) <|
       (.op (.bin .add 8 8 11))

private def terminalDigitCode : Code Basis.standard 18 :=
  .seq (.op (.bin .mul 15 4 9)) <|
  .seq (.op (.bin .shiftRight 15 5 15)) <|
       (.op (.bin .and 15 15 13))

private def terminalPrepareCode : Code Basis.standard 18 :=
  .seq (.op (.bin .add 14 1 9)) <|
  .seq (.op (.load 14 14)) terminalDigitCode

private def terminalAssignmentBody : Code Basis.standard 18 :=
  .seq terminalPrepareCode <|
  .seq emitPairCode (.op (.bin .add 9 9 11))

private def sharedDigitCode : Code Basis.standard 18 :=
  .seq (.op (.bin .mul 15 4 10)) <|
  .seq (.op (.bin .shiftRight 15 7 15)) <|
  .seq (.op (.bin .and 15 15 13)) <|
       (.op (.copy 14 9))

private def sharedAssignmentWrite : Code Basis.standard 18 :=
  .seq sharedDigitCode <|
  .seq emitPairCode (.op (.bin .add 10 10 11))

private def sharedTestCode : Code Basis.standard 18 :=
  .seq (.op (.bin .shiftRight 16 6 9)) (.op (.bin .and 16 16 11))

private def sharedAssignmentBody : Code Basis.standard 18 :=
  .seq sharedTestCode <|
  .seq (.branch (.eq 16 12) (.op (.copy 12 12)) sharedAssignmentWrite) <|
       (.op (.bin .add 9 9 11))

private def regionAssignmentsInitCode : Code Basis.standard 18 :=
  .seq (.op (.const 8 0)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (.const 10 0)) <|
  .seq (.op (.const 11 1)) <|
  .seq (.op (.const 12 0)) <|
  .seq (.op (.bin .shiftLeft 13 11 4)) <|
       (.op (.bin .sub 13 13 11))

/-- Slots 0 through 7 hold the output pair base, terminal position base and count,
parent width, letter width, packed terminal word, shared mask and packed shared word.
Slot 8 returns the total number of pairs. Slots 9 through 17 are scratch. -/
def regionAssignmentsCode : Code Basis.standard 18 :=
  .seq regionAssignmentsInitCode <|
  .seq (.loop (.lt 9 2) terminalAssignmentBody) <|
  .seq (.op (.const 9 0)) <|
       (.loop (.lt 9 3) sharedAssignmentBody)

/-- Fitting and geometry for the terminal row and the reserved assignment list. -/
structure RegionAssignmentsCall (W pairBase geom count width m terminal mask shared : ℕ)
    (positions : ℕ → ℕ) (x : Data 18) : Prop where
  pairBase_reg : x.regs 0 = pairBase
  geom_reg : x.regs 1 = geom
  count_reg : x.regs 2 = count
  width_reg : x.regs 3 = width
  letterBits_reg : x.regs 4 = m
  terminal_reg : x.regs 5 = terminal
  mask_reg : x.regs 6 = mask
  shared_reg : x.regs 7 = shared
  geometry : ∀ i < count, x.mem (geom + i) = positions i
  geom_fits : Fits W (geom + count)
  pair_fits : Fits W (pairBase + 2 * (count + width))
  terminal_fits : Fits W terminal
  mask_fits : Fits W mask
  shared_fits : Fits W shared
  digit_fits : Fits W (2 ^ m)
  total_bits : m * max count width ≤ W
  disjoint : ∀ i < count, geom + i < pairBase ∨ pairBase + 2 * (count + width) ≤ geom + i

private structure AssignmentsInvariant (origin : Data 18) (base m : ℕ)
    (pairs : List (ℕ × ℕ)) (cursor rank : ℕ) (x : Data 18) : Prop where
  inputs : ∀ j : Fin 8, x.regs (j.castAdd 10) = origin.regs (j.castAdd 10)
  count : x.regs 8 = pairs.length
  cursor : x.regs 9 = cursor
  rank : x.regs 10 = rank
  one : x.regs 11 = 1
  zero : x.regs 12 = 0
  digitMask : x.regs 13 = 2 ^ m - 1
  memory : RegionAssignmentsAt base pairs origin.mem x.mem

set_option maxHeartbeats 800000 in
private theorem emit_pair_code_exec {W L base m cursor rank p a : ℕ} {origin x : Data 18}
    {pairs : List (ℕ × ℕ)} (hx : AssignmentsInvariant origin base m pairs cursor rank x)
    (hbase : origin.regs 0 = base) (hp : x.regs 14 = p) (ha : x.regs 15 = a)
    (hAddr : Fits W (base + 2 * pairs.length + 1)) (hnext : Fits W (pairs.length + 1))
    (hL : base + 2 * pairs.length + 1 < L) :
    ∃ y, ExecBounded W L emitPairCode x y 6 ∧
      AssignmentsInvariant origin base m (pairs ++ [(p, a)]) cursor rank y := by
  have hs : Fits W (pairs.length + pairs.length) := hAddr.of_le (by omega)
  have ht : Fits W (base + (pairs.length + pairs.length)) := hAddr.of_le (by omega)
  have hu : Fits W (base + (pairs.length + pairs.length) + 1) := by convert hAddr using 1; omega
  have hxbase : x.regs 0 = base := (hx.inputs 0).trans hbase
  let offset := x.set 17 (x.regs 8 + x.regs 8)
  let address := offset.set 17 (offset.regs 0 + offset.regs 17)
  let position := address.write (address.regs 17) (address.regs 14)
  let letterAddress := position.set 17 (position.regs 17 + position.regs 11)
  let letter := letterAddress.write (letterAddress.regs 17) (letterAddress.regs 15)
  let y := letter.set 8 (letter.regs 8 + letter.regs 11)
  have hOffset : ExecBounded W L (.op (.bin .add 17 8 8)) x offset 1 :=
    ExecBounded.bin (by simpa only [BinOp.eval, hx.count] using hs)
  have hAddress : ExecBounded W L (.op (.bin .add 17 0 17)) offset address 1 :=
    ExecBounded.bin (by simpa +decide [offset, Data.set, BinOp.eval, hxbase, hx.count] using ht)
  have hPosition : ExecBounded (B := Basis.standard) W L (.op (.store 17 14)) address position 1 :=
    ExecBounded.store (by
      simpa +decide [address, offset, Data.set, hxbase, hx.count, Nat.two_mul] using
        (show base + 2 * pairs.length < L by omega))
  have hLetterAddress : ExecBounded W L (.op (.bin .add 17 17 11)) position letterAddress 1 :=
    ExecBounded.bin (by
      simpa +decide [position, address, offset, Data.write, Data.set, BinOp.eval, hxbase, hx.count,
        hx.one] using hu)
  have hLetter : ExecBounded (B := Basis.standard) W L (.op (.store 17 15)) letterAddress letter 1 :=
    ExecBounded.store (by
      simpa +decide [letterAddress, position, address, offset, Data.write, Data.set, hxbase,
        hx.count, hx.one, Nat.two_mul] using hL)
  have hCount : ExecBounded W L (.op (.bin .add 8 8 11)) letter y 1 :=
    ExecBounded.bin (by
      simpa +decide [letter, letterAddress, position, address, offset, Data.write, Data.set,
        BinOp.eval, hx.count, hx.one] using hnext)
  refine ⟨y, hOffset.seq (hAddress.seq (hPosition.seq (hLetterAddress.seq (hLetter.seq hCount)))),
    ?_⟩
  dsimp only [y, letter, letterAddress, position, address, offset]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h₈ : j.castAdd 10 ≠ (8 : Fin 18) := by
      intro he
      have hh := congrArg Fin.val he
      exact (Nat.not_lt_of_ge (show 8 ≤ j.val from hh.symm.le)) j.isLt
    have h₁₇ : j.castAdd 10 ≠ (17 : Fin 18) := by
      intro he
      have hh := congrArg Fin.val he
      exact (Nat.not_lt_of_ge (show 8 ≤ j.val from by change j.val = 17 at hh; omega)) j.isLt
    wram_simp [h₈, h₁₇, hx.inputs j]
  · wram_simp [hx.count, hx.one]
    simp
  · wram_simp [hx.cursor]
  · wram_simp [hx.rank]
  · wram_simp [hx.one]
  · wram_simp [hx.zero]
  · wram_simp [hx.digitMask]
  · have h := hx.memory.append p a
    simpa +decide [Data.set, Data.write, hxbase, hx.count, hx.one, hp, ha, Nat.two_mul] using h

private theorem AssignmentsInvariant.scratch {origin x y : Data 18} {base m cursor rank : ℕ}
    {pairs : List (ℕ × ℕ)} (h : AssignmentsInvariant origin base m pairs cursor rank x)
    (hf : ∀ j : Fin 14, y.regs (j.castAdd 4) = x.regs (j.castAdd 4)) (hm : y.mem = x.mem) :
    AssignmentsInvariant origin base m pairs cursor rank y :=
  ⟨fun j => (hf (j.castAdd 6)).trans (h.inputs j), (hf 8).trans h.count,
    (hf 9).trans h.cursor, (hf 10).trans h.rank, (hf 11).trans h.one,
    (hf 12).trans h.zero, (hf 13).trans h.digitMask, hm.symm ▸ h.memory⟩

private theorem AssignmentsInvariant.set_cursor {origin x : Data 18} {base m cursor rank : ℕ}
    {pairs : List (ℕ × ℕ)} (h : AssignmentsInvariant origin base m pairs cursor rank x) (v : ℕ) :
    AssignmentsInvariant origin base m pairs v rank (x.set 9 v) := by
  refine ⟨?_, ?_, by simp [Data.set], ?_, ?_, ?_, ?_, h.memory⟩
  · intro j
    have hj : (j.castAdd 10 : Fin 18) < 9 := by change j.val < 9; omega
    exact (Function.update_of_ne hj.ne v x.regs).trans (h.inputs j)
  all_goals simp +decide [Data.set, h.count, h.rank, h.one, h.zero, h.digitMask]

private theorem AssignmentsInvariant.set_rank {origin x : Data 18} {base m cursor rank : ℕ}
    {pairs : List (ℕ × ℕ)} (h : AssignmentsInvariant origin base m pairs cursor rank x) (v : ℕ) :
    AssignmentsInvariant origin base m pairs cursor v (x.set 10 v) := by
  refine ⟨?_, ?_, ?_, by simp [Data.set], ?_, ?_, ?_, h.memory⟩
  · intro j
    have hj : (j.castAdd 10 : Fin 18) < 10 := by change j.val < 10; omega
    exact (Function.update_of_ne hj.ne v x.regs).trans (h.inputs j)
  all_goals simp +decide [Data.set, h.count, h.cursor, h.one, h.zero, h.digitMask]

private theorem assignments_init_exec {W base m : ℕ} {x : Data 18} (hwidth : x.regs 4 = m)
    (hfit : Fits W (2 ^ m)) :
    ∃ y, ExecWithin W regionAssignmentsInitCode x y 7 ∧ AssignmentsInvariant x base m [] 0 0 y := by
  have hzero := fits_zero W
  have hone := hfit.of_le Nat.one_le_two_pow
  have hmask := hfit.of_le (Nat.sub_le (2 ^ m) 1)
  unfold regionAssignmentsInitCode
  wram_exec (disch := assumption) [hwidth, Nat.shiftLeft_eq, one_mul]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, RegionAssignmentsAt.empty base x.mem⟩
  intro j
  fin_cases j <;> rfl

set_option maxHeartbeats 800000 in
private theorem terminal_assignment_body_exec {W L base geom count width m terminal mask shared i : ℕ}
    {positions : ℕ → ℕ} {origin x : Data 18}
    (call : RegionAssignmentsCall W base geom count width m terminal mask shared positions origin)
    (hx : AssignmentsInvariant origin base m (terminalAssignments positions terminal m i) i 0 x)
    (hi : i < count) (hGeom : geom + count ≤ L) (hPairs : base + 2 * (count + width) ≤ L) :
    ∃ y, ExecBounded W L terminalAssignmentBody x y 12 ∧
      AssignmentsInvariant origin base m (terminalAssignments positions terminal m (i + 1)) (i + 1) 0 y := by
  let p := positions i
  let a := recordDigit terminal m i
  have hgeom : x.regs 1 = geom := (hx.inputs 1).trans call.geom_reg
  have hm : x.regs 4 = m := (hx.inputs 4).trans call.letterBits_reg
  have hterm : x.regs 5 = terminal := (hx.inputs 5).trans call.terminal_reg
  have hread : x.mem (geom + i) = positions i := by
    rw [hx.memory.frame _ ?_, call.geometry _ hi]
    simpa using (call.disjoint i hi).imp_right
      (fun hb => (show base + 2 * i ≤ base + 2 * (count + width) by omega).trans hb)
  have haddr := call.geom_fits.of_le (Nat.add_le_add_left hi.le geom)
  have hshiftExp : Fits W (m * i) := (show Fits W W from Nat.lt_two_pow_self).of_le
    ((Nat.mul_le_mul_left _ ((hi.le).trans (le_max_left ..))).trans call.total_bits)
  have hshift := call.terminal_fits.of_le (Nat.shiftRight_le terminal (m * i))
  have hletter : Fits W ((terminal >>> (m * i)) &&& (2 ^ m - 1)) :=
    (record_digit_lt terminal m i).trans call.digit_fits
  let address := x.set 14 (geom + i)
  let position := address.set 14 p
  have hAddress : ExecBounded W L (.op (.bin .add 14 1 9)) x address 1 := by
    simpa only [address, BinOp.eval, hgeom, hx.cursor] using
      (ExecBounded.bin (L := L) (x := x) (d := 14) (i := 1) (j := 9) (f := .add)
        (by simpa only [BinOp.eval, hgeom, hx.cursor] using haddr))
  have hPos : ExecBounded (B := Basis.standard) W L (.op (.load 14 14)) address position 1 := by
    have hAddressReg : address.regs 14 = geom + i := by simp [address, Data.set]
    simpa only [position, p, hAddressReg, show address.mem = x.mem from rfl, hread] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := address) (d := 14) (a := 14)
        (by rw [hAddressReg]; omega))
  obtain ⟨b, hbDigit, hbPos, hbLetter, hbMem⟩ : ∃ y, Exec W terminalDigitCode position y 3 ∧
      y.regs 14 = p ∧ y.regs 15 = a ∧ y.mem = x.mem := by
    have hm' : position.regs 4 = m := hm
    have hterm' : position.regs 5 = terminal := hterm
    have hcur' : position.regs 9 = i := hx.cursor
    have hmask' : position.regs 13 = 2 ^ m - 1 := hx.digitMask
    unfold terminalDigitCode
    wram_exec (disch := assumption) [hcur', hm', hterm', hmask']
    exact ⟨rfl, rfl, rfl⟩
  have hb : ExecBounded W L terminalPrepareCode x b 5 :=
    hAddress.seq (hPos.seq ((ExecBoundedExact.of_exec_regOnly (by decide) hbDigit).within))
  have hbI := hx.scratch (fun j => hb.regs_eq ((by decide : ∀ k : Fin 14,
    terminalPrepareCode.Preserves (k.castAdd 4)) j)) hbMem
  have hpairAddr : Fits W (base + 2 * (terminalAssignments positions terminal m i).length + 1) :=
    call.pair_fits.of_le (by simp; omega)
  have hnext : Fits W (i + 1) := call.pair_fits.of_le (by omega)
  have hpairNext : Fits W ((terminalAssignments positions terminal m i).length + 1) := by
    simpa using hnext
  obtain ⟨c, hc, hcI⟩ := emit_pair_code_exec (L := L) hbI call.pairBase_reg hbPos hbLetter hpairAddr hpairNext
    (by simp; omega)
  let y := c.set 9 (i + 1)
  have hy : ExecBounded W L (.op (.bin .add 9 9 11) : Code Basis.standard 18) c y 1 := by
    simpa only [y, hcI.cursor, hcI.one, BinOp.eval] using
      (ExecBounded.bin (w := W) (L := L) (x := c) (d := 9) (i := 9) (j := 11) (f := .add)
        (by simpa only [BinOp.eval, hcI.cursor, hcI.one] using hnext))
  refine ⟨y, hb.seq (hc.seq hy), ?_⟩
  simpa only [terminal_assignments_succ] using hcI.set_cursor (i + 1)

private theorem word_bit_eq_bool_toNat (mask i : ℕ) : wordBit mask i = (mask.testBit i).toNat := by
  rw [test_bit_eq_decide_word_bit]
  by_cases h : wordBit mask i = 1
  · simp [h]
  · have hz : wordBit mask i = 0 := by
      have hlt := word_bit_lt mask i
      omega
    simp [hz]

set_option maxHeartbeats 800000 in
private theorem shared_assignment_write_exec {W L base geom count width m terminal mask shared i : ℕ}
    {positions : ℕ → ℕ} {origin x : Data 18}
    (call : RegionAssignmentsCall W base geom count width m terminal mask shared positions origin)
    (hx : AssignmentsInvariant origin base m (regionAssignments positions terminal mask shared m count i)
      i (sharedRank mask i) x) (hi : i < width) (hbit : mask.testBit i = true)
    (hPairs : base + 2 * (count + width) ≤ L) :
    ∃ y, ExecBounded W L sharedAssignmentWrite x y 11 ∧
      AssignmentsInvariant origin base m (regionAssignments positions terminal mask shared m count (i + 1))
        i (sharedRank mask (i + 1)) y := by
  let rank := sharedRank mask i
  let a := recordDigit shared m rank
  have hm : x.regs 4 = m := (hx.inputs 4).trans call.letterBits_reg
  have hshared : x.regs 7 = shared := (hx.inputs 7).trans call.shared_reg
  have hRank := shared_rank_le mask i
  have hshiftExp : Fits W (m * rank) := (show Fits W W from Nat.lt_two_pow_self).of_le
    ((Nat.mul_le_mul_left _ (hRank.trans (hi.le.trans (le_max_right ..)))).trans call.total_bits)
  have hshift := call.shared_fits.of_le (Nat.shiftRight_le shared (m * rank))
  have hletter : Fits W ((shared >>> (m * rank)) &&& (2 ^ m - 1)) :=
    (record_digit_lt shared m rank).trans call.digit_fits
  obtain ⟨b, hb, hbPos, hbLetter, hbMem⟩ : ∃ y, Exec W sharedDigitCode x y 4 ∧
      y.regs 14 = i ∧ y.regs 15 = a ∧ y.mem = x.mem := by
    unfold sharedDigitCode
    wram_exec (disch := assumption) [hx.rank, hx.cursor, hm, hshared, hx.digitMask]
    exact ⟨rfl, rfl, rfl⟩
  have hbI := hx.scratch (fun j => hb.regs_eq ((by decide : ∀ k : Fin 14,
    sharedDigitCode.Preserves (k.castAdd 4)) j)) hbMem
  have hlen : (regionAssignments positions terminal mask shared m count i).length = count + rank := by
    simp [regionAssignments, rank]
  have hpairAddr : Fits W (base + 2 * (regionAssignments positions terminal mask shared m count i).length + 1) :=
    call.pair_fits.of_le (by rw [hlen]; omega)
  have hpairNext : Fits W ((regionAssignments positions terminal mask shared m count i).length + 1) :=
    call.pair_fits.of_le (by rw [hlen]; omega)
  have hnext : Fits W (rank + 1) := call.pair_fits.of_le (by omega)
  obtain ⟨c, hc, hcI⟩ := emit_pair_code_exec (L := L) hbI call.pairBase_reg hbPos hbLetter hpairAddr hpairNext
    (by rw [hlen]; omega)
  let y := c.set 10 (rank + 1)
  have hy : ExecBounded W L (.op (.bin .add 10 10 11) : Code Basis.standard 18) c y 1 := by
    simpa only [y, hcI.rank, hcI.one, BinOp.eval] using
      (ExecBounded.bin (w := W) (L := L) (x := c) (d := 10) (i := 10) (j := 11) (f := .add)
        (by simpa only [BinOp.eval, hcI.rank, hcI.one] using hnext))
  have hsucc : sharedRank mask (i + 1) = rank + 1 := by simp [shared_rank_succ, hbit, rank]
  have hlist : regionAssignments positions terminal mask shared m count (i + 1) =
      regionAssignments positions terminal mask shared m count i ++ [(i, a)] := by
    simp [regionAssignments, shared_assignments_succ, hbit, List.append_assoc, a, rank]
  refine ⟨y, (ExecBoundedExact.of_exec_regOnly (by decide) hb).within.seq (hc.seq hy), ?_⟩
  rw [hlist, hsucc]
  exact hcI.set_rank (rank + 1)

set_option maxHeartbeats 800000 in
private theorem shared_assignment_body_exec {W L base geom count width m terminal mask shared i : ℕ}
    {positions : ℕ → ℕ} {origin x : Data 18}
    (call : RegionAssignmentsCall W base geom count width m terminal mask shared positions origin)
    (hx : AssignmentsInvariant origin base m (regionAssignments positions terminal mask shared m count i)
      i (sharedRank mask i) x) (hi : i < width) (hPairs : base + 2 * (count + width) ≤ L) :
    ∃ y, ExecBounded W L sharedAssignmentBody x y 16 ∧
      AssignmentsInvariant origin base m (regionAssignments positions terminal mask shared m count (i + 1))
        (i + 1) (sharedRank mask (i + 1)) y := by
  have hmask : x.regs 6 = mask := (hx.inputs 6).trans call.mask_reg
  have hshift : Fits W (mask >>> i) := call.mask_fits.of_le (Nat.shiftRight_le ..)
  have hbit : Fits W ((mask >>> i) &&& 1) :=
    (call.digit_fits.of_le Nat.one_le_two_pow).of_le (Nat.le_of_lt_succ (word_bit_lt mask i))
  obtain ⟨b, hb, hbBit, hbMem⟩ : ∃ y, Exec W sharedTestCode x y 2 ∧
      y.regs 16 = (mask.testBit i).toNat ∧ y.mem = x.mem := by
    unfold sharedTestCode
    wram_exec (disch := assumption) [hmask, hx.cursor, hx.one]
    exact ⟨word_bit_eq_bool_toNat mask i, rfl⟩
  have hbI := hx.scratch (fun j => hb.regs_eq ((by decide : ∀ k : Fin 14,
    sharedTestCode.Preserves (k.castAdd 4)) j)) hbMem
  let branch : Code Basis.standard 18 :=
    .branch (.eq 16 12) (.op (.copy 12 12)) sharedAssignmentWrite
  obtain ⟨c, hc, hcI⟩ : ∃ y, ExecBounded W L branch b y 13 ∧
      AssignmentsInvariant origin base m (regionAssignments positions terminal mask shared m count (i + 1))
        i (sharedRank mask (i + 1)) y := by
    by_cases hbSel : mask.testBit i = true
    · have hcond : ¬ (Cond.eq 16 12).Holds b := by simp [Cond.holds_eq, hbBit, hbI.zero, hbSel]
      obtain ⟨c, hc, hcI⟩ := shared_assignment_write_exec call hbI hi hbSel hPairs
      exact ⟨c, hc.branch_neg hcond, hcI⟩
    · have hfalse := Bool.eq_false_of_not_eq_true hbSel
      have hcond : (Cond.eq 16 12).Holds b := by simp [Cond.holds_eq, hbBit, hbI.zero, hfalse]
      have hskip : ExecBounded W L (.op (.copy 12 12) : Code Basis.standard 18) b b 1 := by
        have he : b.set 12 (b.regs 12) = b := by cases b; simp [Data.set]
        simpa only [he] using
          (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := b) (d := 12) (s := 12))
      refine ⟨b, (hskip.branch_pos hcond).mono (by decide), ?_⟩
      have hsucc : sharedRank mask (i + 1) = sharedRank mask i := by simp [shared_rank_succ, hfalse]
      have hlist : regionAssignments positions terminal mask shared m count (i + 1) =
          regionAssignments positions terminal mask shared m count i := by
        simp [regionAssignments, shared_assignments_succ, hfalse]
      rw [hsucc, hlist]
      exact hbI
  let y := c.set 9 (i + 1)
  have hnext : Fits W (i + 1) := call.pair_fits.of_le (by omega)
  have hy : ExecBounded W L (.op (.bin .add 9 9 11) : Code Basis.standard 18) c y 1 := by
    simpa only [y, hcI.cursor, hcI.one, BinOp.eval] using
      (ExecBounded.bin (w := W) (L := L) (x := c) (d := 9) (i := 9) (j := 11) (f := .add)
        (by simpa only [BinOp.eval, hcI.cursor, hcI.one] using hnext))
  exact ⟨y, (ExecBoundedExact.of_exec_regOnly (by decide) hb).within.seq (hc.seq hy),
    hcI.set_cursor (i + 1)⟩

private theorem assignment_loop_exec {W L r N T : ℕ} {index limit : Fin r}
    {body : Code Basis.standard r} (P : ℕ → Data r → Prop)
    (hLimit : ∀ z, P (z.regs index) z → z.regs limit = N)
    (hStep : ∀ z, P (z.regs index) z → z.regs index < N →
      ∃ u, ExecBounded W L body z u T ∧ P (z.regs index + 1) u ∧
        u.regs index = z.regs index + 1)
    {x : Data r} (hLe : x.regs index ≤ N) (hx : P (x.regs index) x) :
    ∃ y, ExecBounded W L (.loop (.lt index limit) body) x y
      ((N - x.regs index) * (T + 2) + 2) ∧ P N y := by
  let I (n : ℕ) (_ : Unit) (z : Data r) :=
    z.regs index + n = N ∧ P (z.regs index) z
  have hInit : I (N - x.regs index) () x := ⟨by omega, hx⟩
  obtain ⟨y, hy, hPost⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt index limit) (code := body) (C := 0) (D := T) (s := ())
    I id (fun _ => 0)
    (fun _ z hz => by
      have hEnd : z.regs index = N := by simpa using hz.1
      simp [Cond.holds_lt, hLimit z hz.2, hEnd])
    (fun n _ z hz => by
      have hLt : z.regs index < N := by have := hz.1; omega
      obtain ⟨u, hu, hP, hIndex⟩ := hStep z hz.2 hLt
      refine ⟨by simpa [Cond.holds_lt, hLimit z hz.2] using hLt, u,
        by simpa using hu, ?_, hIndex.symm ▸ hP⟩
      have := hz.1
      omega)
    hInit
  have hEnd : y.regs index = N := by simpa using hPost.1
  exact ⟨y, by simpa only [Nat.zero_mul, Nat.zero_add, Nat.mul_comm (T + 2)] using hy,
    hEnd ▸ hPost.2⟩

/-- The two loops count logical positions and are independent of machine width. -/
def regionAssignmentsTime (count width : ℕ) : ℕ := 14 * count + 18 * width + 12

/-- Emit the terminal and shared pairs with every memory access below the exclusive address
frontier. Input registers and all memory outside the emitted pairs are preserved. -/
theorem region_assignments_code_execBounded {W L base geom count width m terminal mask shared : ℕ}
    {positions : ℕ → ℕ} {x : Data 18}
    (call : RegionAssignmentsCall W base geom count width m terminal mask shared positions x)
    (hGeom : geom + count ≤ L) (hPairs : base + 2 * (count + width) ≤ L) :
    let pairs := regionAssignments positions terminal mask shared m count width
    ∃ y, ExecBounded W L regionAssignmentsCode x y (regionAssignmentsTime count width) ∧
      y.regs 8 = pairs.length ∧ RegionAssignmentsAt base pairs x.mem y.mem ∧
      (∀ i : Fin 8, y.regs (i.castAdd 10) = x.regs (i.castAdd 10)) := by
  obtain ⟨a, ha, haI⟩ := assignments_init_exec call.letterBits_reg call.digit_fits (base := base)
  let P (i : ℕ) (z : Data 18) :=
    AssignmentsInvariant x base m (terminalAssignments positions terminal m i) i 0 z
  have haP : P (a.regs 9) a := by rw [haI.cursor]; exact haI
  obtain ⟨b, hb, hbI⟩ := assignment_loop_exec (body := terminalAssignmentBody) (index := 9)
    (limit := 2) (T := 12) P (fun z hz => (hz.inputs 2).trans call.count_reg)
    (fun z hz hi => by
      obtain ⟨u, hu, hI⟩ := terminal_assignment_body_exec call hz hi hGeom hPairs
      exact ⟨u, hu, hI, hI.cursor⟩)
    (x := a) (by rw [haI.cursor]; exact Nat.zero_le _) haP
  let c := b.set 9 0
  have hc : ExecBounded W L (.op (.const 9 0) : Code Basis.standard 18) b c 1 :=
    ExecBounded.const (fits_zero W)
  have hcI := hbI.set_cursor 0
  let Q (i : ℕ) (z : Data 18) := AssignmentsInvariant x base m
    (regionAssignments positions terminal mask shared m count i) i (sharedRank mask i) z
  have hcQ : Q (c.regs 9) c := by
    rw [hcI.cursor]
    simpa only [Q, regionAssignments, sharedAssignments, List.range_zero, List.filter_nil,
      List.map_nil, List.append_nil, sharedRank, Finset.range_zero, Finset.filter_empty, Finset.card_empty] using hcI
  obtain ⟨y, hy, hyI⟩ := assignment_loop_exec (body := sharedAssignmentBody) (index := 9)
    (limit := 3) (T := 16) Q (fun z hz => (hz.inputs 3).trans call.width_reg)
    (fun z hz hi => by
      obtain ⟨u, hu, hI⟩ := shared_assignment_body_exec call hz hi hPairs
      exact ⟨u, hu, hI, hI.cursor⟩)
    (x := c) (by rw [hcI.cursor]; exact Nat.zero_le _) hcQ
  have haBounded : ExecBounded W L regionAssignmentsInitCode x a 7 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha
  refine ⟨y, (haBounded.seq (hb.seq (hc.seq hy))).mono ?_, hyI.count, hyI.memory, hyI.inputs⟩
  rw [haI.cursor, hcI.cursor, Nat.sub_zero, Nat.sub_zero]
  unfold regionAssignmentsTime
  omega

/-- Execute the terminal-major and ascending shared write passes and return the exact adjacent
pairs. Input registers and all memory outside these pairs are preserved. -/
theorem region_assignments_code_execWithin {W base geom count width m terminal mask shared : ℕ}
    {positions : ℕ → ℕ} {x : Data 18}
    (call : RegionAssignmentsCall W base geom count width m terminal mask shared positions x) :
    let pairs := regionAssignments positions terminal mask shared m count width
    ∃ y, ExecWithin W regionAssignmentsCode x y (regionAssignmentsTime count width) ∧
      y.regs 8 = pairs.length ∧ RegionAssignmentsAt base pairs x.mem y.mem ∧
      (∀ i : Fin 8, y.regs (i.castAdd 10) = x.regs (i.castAdd 10)) := by
  obtain ⟨y, hy, hCount, hMemory, hInputs⟩ := region_assignments_code_execBounded call
    (le_max_left (geom + count) (base + 2 * (count + width)))
    (le_max_right (geom + count) (base + 2 * (count + width)))
  exact ⟨y, hy.toExecWithin, hCount, hMemory, hInputs⟩

end DesignPIR.Lib.TreeServers
