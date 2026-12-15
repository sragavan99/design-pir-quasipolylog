import DesignPIR.Lib.TreeServers.DirectPath

/-! Forward a record whose letters fit physical words, even when its packed form does not. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM TreeServers RamKit Finset
open scoped Classical

/-- Geometry and input words for a grouped record projection. The flat position row
supplies the positions for the active child letters. The remaining child letters are zero. -/
structure LetterArrayProjectCall (W L : ℕ) (x : Data 21) (positions : ℕ → ℕ) (record : ℕ) : Prop where
  width_pos : 0 < W
  active_le : x.regs 5 ≤ x.regs 8
  letter_width : x.regs 7 * x.regs 6 ≤ W
  group_fits : Fits W (x.regs 6)
  input_fit : Fits W (x.regs 0 + x.regs 1)
  input_bound : x.regs 0 + x.regs 1 ≤ L
  geometry_fit : Fits W (x.regs 4 + x.regs 5 * x.regs 6)
  geometry_bound : x.regs 4 + x.regs 5 * x.regs 6 ≤ L
  output_fit : Fits W (x.regs 9 + x.regs 8)
  output_bound : x.regs 9 + x.regs 8 ≤ L
  input_disjoint : x.regs 0 + x.regs 1 ≤ x.regs 9 ∨ x.regs 9 + x.regs 8 ≤ x.regs 0
  geometry_disjoint : x.regs 4 + x.regs 5 * x.regs 6 ≤ x.regs 9 ∨
    x.regs 9 + x.regs 8 ≤ x.regs 4
  input_mem : ∀ i < x.regs 1, x.mem (x.regs 0 + i) = recordDigit record (x.regs 7) i
  geometry_mem : ∀ i < x.regs 5 * x.regs 6, x.mem (x.regs 4 + i) = positions i
  positions_lt : ∀ i < x.regs 5 * x.regs 6, positions i < x.regs 1

/-- Word-array representation of a normalized descriptor and its input record. -/
structure WideDirectTransitionCall (W L : ℕ) (x : Data 21) (step : ForwardRecordStep)
    (record : ℕ) : Prop where
  width : x.regs 1 = step.descriptor.recordWidth
  mask : x.regs 2 = step.descriptor.sharedMask
  geometry : x.regs 4 = step.descriptor.geometry
  count : x.regs 5 * x.regs 6 = step.descriptor.positionCount
  letterBits : x.regs 7 = step.descriptor.letterBits
  mask_fit : Fits W (x.regs 2)
  shared_fit : Fits W (x.regs 3 + x.regs 1)
  shared_bound : x.regs 3 + x.regs 1 ≤ L
  shared_mem : ∀ p < x.regs 1, (x.regs 2).testBit p = true →
    x.mem (x.regs 3 + sharedRank (x.regs 2) p) =
      recordDigit step.descriptor.sharedWord (x.regs 7) (sharedRank (x.regs 2) p)
  project : LetterArrayProjectCall W L x step.positions record

private def childLetterPrefix (record m groupWidth group cursor : ℕ) (positions : ℕ → ℕ) : ℕ :=
  projectRecord record m (fun p => positions (group * groupWidth + p)) cursor

private def projectedLetter (record m total groupWidth group : ℕ) (positions : ℕ → ℕ) : ℕ :=
  if group < total then childLetterPrefix record m groupWidth group groupWidth positions else 0

private theorem projectedLetter_lt (record m total groupWidth group : ℕ) (positions : ℕ → ℕ) :
    projectedLetter record m total groupWidth group positions < 2 ^ (m * groupWidth) := by
  unfold projectedLetter childLetterPrefix
  split
  · exact project_record_lt ..
  · exact Nat.two_pow_pos _

/-- The grouped physical output contains the base-`2^(m*k)` digits of exactly the same
logical projection as the legacy bit-packed routine. -/
private theorem recordDigit_projectRecord_mul (record m g k out : ℕ) (positions : ℕ → ℕ) (hgo : g ≤ out)
    (i : Fin out) :
    recordDigit (projectRecord record m positions (g * k)) (m * k) i.val =
      projectedLetter record m g k i.val positions := by
  let alphabet := Fin (2 ^ (m * k))
  let letter : alphabet ≃ Fin (2 ^ (m * k)) := Equiv.refl _
  let z (ν : Fin out) : alphabet := ⟨projectedLetter record m g k ν.val positions, projectedLetter_lt ..⟩
  have hcode : (recordCode letter z).val = projectRecord record m positions (g * k) := by
    rw [record_code_val]
    change ∑ ν : Fin out, projectedLetter record m g k ν.val positions * 2 ^ (m * k * ν.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun ν => projectedLetter record m g k ν positions * 2 ^ (m * k * ν))]
    have hs : (∑ ν ∈ range out, projectedLetter record m g k ν positions * 2 ^ (m * k * ν)) =
        ∑ ν ∈ range g, childLetterPrefix record m k ν k positions * 2 ^ (m * k * ν) := by
      calc
        _ = ∑ ν ∈ range g, projectedLetter record m g k ν positions * 2 ^ (m * k * ν) := by
          symm
          refine sum_subset (range_mono hgo) ?_
          intro ν _ hν
          simp [projectedLetter, show ¬ ν < g from fun hh => hν (mem_range.mpr hh)]
        _ = _ := by
          apply sum_congr rfl
          intro ν hν
          simp [projectedLetter, mem_range.mp hν]
    rw [hs, ← Fin.sum_univ_eq_sum_range]
    unfold projectRecord
    rw [← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun ν _ => ?_
    unfold childLetterPrefix projectRecord
    rw [← Fin.sum_univ_eq_sum_range, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have hpos : (finProdFinEquiv (ν, j)).val = ν.val * k + j.val := by
      change j.val + k * ν.val = _
      rw [Nat.add_comm (j.val), Nat.mul_comm k]
    rw [hpos, mul_assoc, ← pow_add]
    congr 2
    ring
  rw [← hcode, record_digit_code letter z i]
  rfl

private def letterGatherCode : Code Basis.standard 21 :=
  .seq (.op (.bin .add 15 19 12)) <|
  .seq (.op (.bin .add 15 4 15)) <|
  .seq (.op (.load 16 15)) <|
  .seq (.op (.bin .add 15 0 16)) <|
  .seq (.op (.load 17 15)) <|
  .seq (.op (.bin .mul 15 7 12)) <|
  .seq (.op (.bin .shiftLeft 17 17 15)) <|
  .seq (.op (.bin .add 18 18 17)) (.op (.bin .add 12 12 13))

private def letterGatherStart : Code Basis.standard 21 :=
  .seq (.op (.const 12 0)) <|
  .seq (.op (.const 18 0)) (.op (.bin .mul 19 11 6))

private def letterGatherActive : Code Basis.standard 21 :=
  .seq letterGatherStart (.loop (.lt 12 6) letterGatherCode)

private def letterProjectStep : Code Basis.standard 21 :=
  .seq (.branch (.lt 11 5) letterGatherActive (.op (.const 18 0))) <|
  .seq (.op (.bin .add 15 9 11)) <|
  .seq (.op (.store 15 18)) (.op (.bin .add 11 11 13))

private def letterProjectStart : Code Basis.standard 21 :=
  .seq (.op (.const 11 0)) (.op (.const 13 1))

/-- Gather fixed-size groups from the position row and store one child letter per word.
The output tail is set to zero. r0–r9 contain the arguments in `LetterArrayProjectCall`. -/
def letterArrayProjectCode : Code Basis.standard 21 :=
  .seq letterProjectStart (.loop (.lt 11 8) letterProjectStep)

def letterArrayProjectTime (x : Data 21) : ℕ :=
  x.regs 8 * (11 * x.regs 6 + 12) + 4

private structure LetterGatherInvariant (x : Data 21) (record group : ℕ) (positions : ℕ → ℕ)
    (i : ℕ) (y : Data 21) : Prop where
  args : ∀ k : Fin 21, k.val < 10 → y.regs k = x.regs k
  one : y.regs 13 = 1
  cursor : y.regs 12 = i
  offset : y.regs 19 = group * x.regs 6
  accum : y.regs 18 = childLetterPrefix record (x.regs 7) (x.regs 6) group i positions
  memory : y.mem = x.mem

private theorem letterGather_exec {W L record group i : ℕ} {x y : Data 21} {positions : ℕ → ℕ}
    (call : LetterArrayProjectCall W L x positions record) (hg : group < x.regs 5)
    (hi : i < x.regs 6) (h : LetterGatherInvariant x record group positions i y) :
    ∃ z, ExecBounded W L letterGatherCode y z 9 ∧ LetterGatherInvariant x record group positions (i + 1) z := by
  let n := group * x.regs 6 + i
  let addr := x.regs 4 + n
  let position := positions n
  let inAddr := x.regs 0 + position
  let digit := recordDigit record (x.regs 7) position
  let shift := x.regs 7 * i
  let shifted := digit <<< shift
  let value := childLetterPrefix record (x.regs 7) (x.regs 6) group (i + 1) positions
  have hn : n < x.regs 5 * x.regs 6 := by
    have hp := Nat.mul_le_mul_right (x.regs 6) hg
    rw [Nat.succ_mul] at hp
    dsimp [n]
    omega
  have haddr : Fits W addr := call.geometry_fit.of_le (by dsimp [addr]; omega)
  have haddrLt : addr < L := by have := call.geometry_bound; dsimp [addr]; omega
  have hp := call.positions_lt n hn
  have hinAddr : Fits W inAddr := call.input_fit.of_le (by dsimp [inAddr]; omega)
  have hinAddrLt : inAddr < L := by have := call.input_bound; dsimp [inAddr]; omega
  have hshift : Fits W shift :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul_left _ hi.le).trans call.letter_width))
  have hval : Fits W value :=
    (project_record_lt ..).trans_le (Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul_left _ hi).trans call.letter_width))
  have hadd : y.regs 18 + shifted = value := by
    rw [h.accum]
    simp only [value, childLetterPrefix, projectRecord, sum_range_succ, shifted, Nat.shiftLeft_eq,
      shift, digit, position, n]
  have hs : Fits W shifted := hval.of_le (by rw [← hadd]; omega)
  have hnext : Fits W (i + 1) := call.group_fits.of_le hi
  let a := y.set 15 n
  have ha : ExecBounded W L (.op (.bin .add 15 19 12)) y a 1 := by
    simpa only [a, n, BinOp.eval, h.offset, h.cursor] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := y) (d := 15) (i := 19) (j := 12)
        (by simpa only [n, BinOp.eval, h.offset, h.cursor] using call.geometry_fit.of_le (by omega : n ≤ _)))
  let b := y.set 15 addr
  have hb : ExecBounded W L (.op (.bin .add 15 4 15)) a b 1 := by
    have ha4 : a.regs 4 = x.regs 4 := by simpa [a, Data.set_regs] using h.args 4 (by decide)
    have ha15 : a.regs 15 = n := by simp [a, Data.set_regs]
    simpa [b, a, addr, BinOp.eval, ha4, ha15, Data.set_set] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := a) (d := 15) (i := 4) (j := 15)
        (by simpa only [addr, BinOp.eval, ha4, ha15] using haddr))
  let c := b.set 16 position
  have hb15 : b.regs 15 = addr := by simp [b, Data.set_regs]
  have hmem₁ : b.mem addr = position := h.memory ▸ call.geometry_mem n hn
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load 16 15)) b c 1 := by
    simpa only [c, hb15, hmem₁] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (d := 16) (a := 15) (hb15.symm ▸ haddrLt))
  let d := c.set 15 inAddr
  have hc0 : c.regs 0 = x.regs 0 := by simpa [c, b, Data.set_regs] using h.args 0 (by decide)
  have hc16 : c.regs 16 = position := by simp [c, Data.set_regs]
  have hd : ExecBounded W L (.op (.bin .add 15 0 16)) c d 1 := by
    simpa only [d, inAddr, BinOp.eval, hc0, hc16] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := c) (d := 15) (i := 0) (j := 16)
        (by simpa only [inAddr, BinOp.eval, hc0, hc16] using hinAddr))
  let e := d.set 17 digit
  have hd15 : d.regs 15 = inAddr := by simp [d, Data.set_regs]
  have hmem₂ : d.mem inAddr = digit := h.memory ▸ call.input_mem position hp
  have he : ExecBounded (B := Basis.standard) W L (.op (.load 17 15)) d e 1 := by
    simpa only [e, hd15, hmem₂] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := d) (d := 17) (a := 15) (hd15.symm ▸ hinAddrLt))
  let f := e.set 15 shift
  have he7 : e.regs 7 = x.regs 7 := by simpa [e, d, c, b, Data.set_regs] using h.args 7 (by decide)
  have he12 : e.regs 12 = i := by simpa [e, d, c, b, Data.set_regs] using h.cursor
  have hf : ExecBounded W L (.op (.bin .mul 15 7 12)) e f 1 := by
    simpa only [f, shift, BinOp.eval, he7, he12] using
      (ExecBounded.bin (f := .mul) (w := W) (L := L) (x := e) (d := 15) (i := 7) (j := 12)
        (by simpa only [shift, BinOp.eval, he7, he12] using hshift))
  let v := f.set 17 shifted
  have hf15 : f.regs 15 = shift := by simp [f, Data.set_regs]
  have hf17 : f.regs 17 = digit := by simp [f, e, Data.set_regs]
  have hv : ExecBounded W L (.op (.bin .shiftLeft 17 17 15)) f v 1 := by
    simpa only [v, shifted, BinOp.eval, hf15, hf17] using
      (ExecBounded.bin (f := .shiftLeft) (w := W) (L := L) (x := f) (d := 17) (i := 17) (j := 15)
        (by simpa only [shifted, BinOp.eval, hf15, hf17] using hs))
  let u := v.set 18 value
  have hv17 : v.regs 17 = shifted := by simp [v, Data.set_regs]
  have hv18 : v.regs 18 = y.regs 18 := by simp [v, f, e, d, c, b, Data.set_regs]
  have hu : ExecBounded W L (.op (.bin .add 18 18 17)) v u 1 := by
    simpa only [u, BinOp.eval, hv17, hv18, hadd] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := v) (d := 18) (i := 18) (j := 17)
        (by simpa only [BinOp.eval, hv17, hv18, hadd] using hval))
  let z := u.set 12 (i + 1)
  have hu12 : u.regs 12 = i := by simp [u, v, f, e, d, c, b, Data.set_regs, h.cursor]
  have hu13 : u.regs 13 = 1 := by simp [u, v, f, e, d, c, b, Data.set_regs, h.one]
  have hz : ExecBounded W L (.op (.bin .add 12 12 13)) u z 1 := by
    simpa only [z, BinOp.eval, hu12, hu13] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := u) (d := 12) (i := 12) (j := 13)
        (by simpa only [BinOp.eval, hu12, hu13] using hnext))
  have hRun : ExecBounded W L letterGatherCode y z 9 :=
    ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hv.seq (hu.seq hz)))))))
  have hkeep : ∀ q : Fin 21, q.val < 10 → letterGatherCode.Preserves q := by decide
  refine ⟨z, hRun, ⟨fun q hq => (hRun.regs_eq (hkeep q hq)).trans (h.args q hq),
    (hRun.regs_eq (by decide)).trans h.one, by simp [z, Data.set_regs],
    (hRun.regs_eq (by decide)).trans h.offset, by simp [z, u, Data.set_regs, value], h.memory⟩⟩

private theorem letterGatherActive_exec {W L record : ℕ} {x : Data 21} {positions : ℕ → ℕ}
    (call : LetterArrayProjectCall W L x positions record) (hone : x.regs 13 = 1)
    (hg : x.regs 11 < x.regs 5) :
    ∃ y, ExecBounded W L letterGatherActive x y (11 * x.regs 6 + 5) ∧
      y.regs 18 = childLetterPrefix record (x.regs 7) (x.regs 6) (x.regs 11) (x.regs 6) positions ∧
      y.mem = x.mem := by
  let a := ((x.set 12 0).set 18 0).set 19 (x.regs 11 * x.regs 6)
  have hagFit : Fits W (x.regs 11 * x.regs 6) :=
    call.geometry_fit.of_le ((Nat.mul_le_mul_right _ hg.le).trans (Nat.le_add_left _ _))
  have ha : ExecWithin W letterGatherStart x a 3 := by
    have hzero : Fits W 0 := fits_zero W
    unfold letterGatherStart a
    wram_exec [hzero, hagFit]
  let P := LetterGatherInvariant x record (x.regs 11) positions
  have ha12 : a.regs 12 = 0 := by simp [a, Data.set_regs]
  have haI : P 0 a := by
    refine ⟨?_, ?_, ha12, ?_, ?_, rfl⟩
    · intro q hq
      exact ha.regs_eq ((by decide : ∀ r : Fin 21, r.val < 10 → letterGatherStart.Preserves r) q hq)
    · simp [a, Data.set_regs, hone]
    · simp [a, Data.set_regs]
    · simp [a, Data.set_regs, childLetterPrefix, projectRecord]
  have hstep (b : Data 21) (hb : P (b.regs 12) b) (hi : b.regs 12 < x.regs 6) :
      ∃ y, ExecBounded W L letterGatherCode b y 9 ∧ P (b.regs 12 + 1) y ∧
        y.regs 12 = b.regs 12 + 1 := by
    obtain ⟨y, hy, hI⟩ := letterGather_exec call hg hi hb
    exact ⟨y, hy, hI, hI.cursor⟩
  have hini : P (a.regs 12) a := ha12.symm ▸ haI
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (index := 12) (limit := 6) P
    (fun _ h => h.args 6 (by decide)) hstep (by omega) hini
  refine ⟨y, ?_, hyI.accum, hyI.memory⟩
  unfold letterGatherActive
  rw [ha12, Nat.sub_zero] at hy
  exact ((ExecBounded.of_execWithin_regOnly (by decide) ha).seq hy).mono (by omega)

private structure LetterProjectInvariant (x : Data 21) (record : ℕ) (positions : ℕ → ℕ) (i : ℕ)
    (a : Data 21) : Prop where
  args : ∀ k : Fin 21, k.val < 10 → a.regs k = x.regs k
  flag : a.regs 10 = x.regs 10
  cursor : a.regs 11 = i
  one : a.regs 13 = 1
  written : ∀ g < i, a.mem (x.regs 9 + g) =
    projectedLetter record (x.regs 7) (x.regs 5) (x.regs 6) g positions
  outside : ∀ p, p < x.regs 9 ∨ x.regs 9 + i ≤ p → a.mem p = x.mem p

private theorem letterProjectStep_exec {W L record i : ℕ} {x a : Data 21} {positions : ℕ → ℕ}
    (call : LetterArrayProjectCall W L x positions record)
    (ha : LetterProjectInvariant x record positions i a) (hi : i < x.regs 8) :
    ∃ y, ExecBounded W L letterProjectStep a y (11 * x.regs 6 + 10) ∧
      LetterProjectInvariant x record positions (i + 1) y := by
  let head := Code.branch (.lt (11 : Fin 21) 5) letterGatherActive (.op (.const 18 0))
  have hargs0 := ha.args 0 (by decide)
  have hargs1 := ha.args 1 (by decide)
  have hargs4 := ha.args 4 (by decide)
  have hargs5 := ha.args 5 (by decide)
  have hargs6 := ha.args 6 (by decide)
  have hargs7 := ha.args 7 (by decide)
  have hargs8 := ha.args 8 (by decide)
  have hargs9 := ha.args 9 (by decide)
  have hlocal : LetterArrayProjectCall W L a positions record := by
    refine ⟨call.width_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hargs5, hargs8] using call.active_le
    · simpa [hargs7, hargs6] using call.letter_width
    · simpa [hargs6] using call.group_fits
    · simpa [hargs0, hargs1] using call.input_fit
    · simpa [hargs0, hargs1] using call.input_bound
    · simpa [hargs4, hargs5, hargs6] using call.geometry_fit
    · simpa [hargs4, hargs5, hargs6] using call.geometry_bound
    · simpa [hargs9, hargs8] using call.output_fit
    · simpa [hargs9, hargs8] using call.output_bound
    · simpa [hargs0, hargs1, hargs9, hargs8] using call.input_disjoint
    · simpa [hargs4, hargs5, hargs6, hargs9, hargs8] using call.geometry_disjoint
    · intro q hq
      rw [hargs1] at hq
      rw [hargs0, hargs7, ha.outside, call.input_mem q hq]
      rcases call.input_disjoint with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro q hq
      rw [hargs5, hargs6] at hq
      rw [hargs4, ha.outside, call.geometry_mem q hq]
      rcases call.geometry_disjoint with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · simpa [hargs5, hargs6, hargs1] using call.positions_lt
  obtain ⟨b, hb, hb18, hbm⟩ :
      ∃ b, ExecBounded W L head a b (11 * x.regs 6 + 7) ∧
        b.regs 18 = projectedLetter record (x.regs 7) (x.regs 5) (x.regs 6) i positions ∧ b.mem = a.mem := by
    by_cases h : i < x.regs 5
    · have hcond : (Cond.lt (11 : Fin 21) 5).Holds a := by rw [Cond.holds_lt, ha.cursor, hargs5]; exact h
      obtain ⟨b, hb, hb18, hbm⟩ := letterGatherActive_exec hlocal ha.one hcond
      rw [hargs6] at hb
      exact ⟨b, (hb.branch_pos hcond).mono (by omega),
        by simpa [projectedLetter, h, ha.cursor, hargs6, hargs7] using hb18, hbm⟩
    · have hcond : ¬ (Cond.lt (11 : Fin 21) 5).Holds a := by rwa [Cond.holds_lt, ha.cursor, hargs5]
      let b := a.set 18 0
      have hb : ExecBounded (B := Basis.standard) W L (.op (.const 18 0)) a b 1 := ExecBounded.const (fits_zero W)
      exact ⟨b, (hb.branch_neg hcond).mono (by omega), by simp [b, Data.set_regs, projectedLetter, h], rfl⟩
  have hb9 := (hb.regs_eq (show head.Preserves 9 by decide)).trans hargs9
  have hb11 := (hb.regs_eq (show head.Preserves 11 by decide)).trans ha.cursor
  have hb13 := (hb.regs_eq (show head.Preserves 13 by decide)).trans ha.one
  let addr := x.regs 9 + i
  let c := b.set 15 addr
  have haddrFit : Fits W addr := call.output_fit.of_le (by dsimp [addr]; omega)
  have haddrLt : addr < L := by have := call.output_bound; dsimp [addr]; omega
  have hc : ExecBounded W L (.op (.bin .add 15 9 11)) b c 1 := by
    simpa only [c, addr, BinOp.eval, hb9, hb11] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := b) (d := 15) (i := 9) (j := 11)
        (by simpa only [addr, BinOp.eval, hb9, hb11] using haddrFit))
  let value := projectedLetter record (x.regs 7) (x.regs 5) (x.regs 6) i positions
  let d := c.write addr value
  have hc15 : c.regs 15 = addr := by simp [c, Data.set_regs]
  have hc18 : c.regs 18 = value := by simpa [c, Data.set_regs, value] using hb18
  have hd : ExecBounded (B := Basis.standard) W L (.op (.store 15 18)) c d 1 := by
    simpa only [d, hc15, hc18] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := c) (a := 15) (s := 18) (hc15.symm ▸ haddrLt))
  have hd11 : d.regs 11 = i := by simpa [d, c, Data.set_regs] using hb11
  have hd13 : d.regs 13 = 1 := by simpa [d, c, Data.set_regs] using hb13
  let y := d.set 11 (i + 1)
  have hinc : Fits W (i + 1) := call.output_fit.of_le (by omega)
  have hy : ExecBounded W L (.op (.bin .add 11 11 13)) d y 1 := by
    simpa only [y, BinOp.eval, hd11, hd13] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := d) (d := 11) (i := 11) (j := 13)
        (by simpa only [BinOp.eval, hd11, hd13] using hinc))
  have he : ExecBounded W L letterProjectStep a y (11 * x.regs 6 + 10) :=
    (hb.seq (hc.seq (hd.seq hy))).mono (by omega)
  have hkeep : ∀ k : Fin 21, k.val < 10 → letterProjectStep.Preserves k := by decide
  refine ⟨y, he, ⟨fun k hk => (he.regs_eq (hkeep k hk)).trans (ha.args k hk),
    (he.regs_eq (by decide)).trans ha.flag, by simp [y, Data.set_regs],
    (he.regs_eq (by decide)).trans ha.one, ?_, ?_⟩⟩
  · intro q hq
    by_cases hqi : q = i
    · subst q
      simp [y, d, Data.write, addr, value]
    · have hne : x.regs 9 + q ≠ addr := by dsimp [addr]; omega
      change Function.update c.mem addr value (x.regs 9 + q) = _
      rw [Function.update_of_ne hne]
      exact (congrFun hbm _).trans (ha.written q (by omega))
  · intro p hp
    have hne : p ≠ addr := by dsimp [addr]; omega
    change Function.update c.mem addr value p = _
    rw [Function.update_of_ne hne]
    exact (congrFun hbm _).trans (ha.outside p (hp.imp id (fun h => by omega)))

/-- Project the letter array and preserve the flag and every memory cell outside the output. -/
theorem letterArrayProjectCode_bounded {W L record : ℕ} {x : Data 21} {positions : ℕ → ℕ}
    (call : LetterArrayProjectCall W L x positions record) :
    ∃ y, ExecBounded W L letterArrayProjectCode x y (letterArrayProjectTime x) ∧
      y.regs 10 = x.regs 10 ∧
      (∀ g < x.regs 8, y.mem (x.regs 9 + g) =
        recordDigit (projectRecord record (x.regs 7) positions (x.regs 5 * x.regs 6))
          (x.regs 7 * x.regs 6) g) ∧
      ∀ p, p < x.regs 9 ∨ x.regs 9 + x.regs 8 ≤ p → y.mem p = x.mem p := by
  let a := (x.set 11 0).set 13 1
  have ha : ExecBounded W L letterProjectStart x a 2 :=
    (ExecBounded.const (fits_zero W)).seq (ExecBounded.const (fits_one call.width_pos.ne'))
  let P := LetterProjectInvariant x record positions
  have ha11 : a.regs 11 = 0 := by simp [a, Data.set_regs]
  have haI : P 0 a := by
    refine ⟨?_, by simp [a, Data.set_regs], ha11, by simp [a, Data.set_regs],
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
    intro q hq
    exact ha.regs_eq ((by decide : ∀ r : Fin 21, r.val < 10 → letterProjectStart.Preserves r) q hq)
  have hstep (b : Data 21) (hb : P (b.regs 11) b) (hi : b.regs 11 < x.regs 8) :
      ∃ y, ExecBounded W L letterProjectStep b y (11 * x.regs 6 + 10) ∧
        P (b.regs 11 + 1) y ∧ y.regs 11 = b.regs 11 + 1 := by
    obtain ⟨y, hy, hI⟩ := letterProjectStep_exec call hb hi
    exact ⟨y, hy, hI, hI.cursor⟩
  have hini : P (a.regs 11) a := ha11.symm ▸ haI
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (index := 11) (limit := 8) P
    (fun _ h => h.args 8 (by decide)) hstep (by omega) hini
  refine ⟨y, ?_, hyI.flag, ?_, hyI.outside⟩
  · unfold letterArrayProjectCode letterArrayProjectTime
    rw [ha11, Nat.sub_zero, Nat.add_assoc, show 10 + 2 = 12 by decide] at hy
    exact (ha.seq hy).mono (by omega)
  · intro g hg
    rw [hyI.written g hg]
    exact (recordDigit_projectRecord_mul record (x.regs 7) (x.regs 5) (x.regs 6) (x.regs 8)
      positions call.active_le ⟨g, hg⟩).symm


private def letterMatchCompare : Code Basis.standard 21 :=
  .seq (.op (.bin .add 15 0 11)) <|
  .seq (.op (.load 16 15)) <|
  .seq (.op (.bin .add 15 3 12)) <|
  .seq (.op (.load 17 15)) <|
  .seq (.branch (.eq 16 17) (.op (.copy 10 10)) (.op (.const 10 0)))
    (.op (.bin .add 12 12 13))

private def letterMatchCheck : Code Basis.standard 21 :=
  .seq (.op (.bin .shiftRight 15 2 11)) (.op (.bin .and 15 15 13))

private def letterMatchStep : Code Basis.standard 21 :=
  .seq letterMatchCheck <|
  .seq (.branch (.eq 15 13) letterMatchCompare (.op (.copy 10 10)))
    (.op (.bin .add 11 11 13))

private def letterMatchStart : Code Basis.standard 21 :=
  .seq (.op (.const 10 1)) <|
  .seq (.op (.const 11 0)) <|
  .seq (.op (.const 12 0)) <|
  .op (.const 13 1)

/-- Check the compact shared-letter restriction of an unpacked descendant record.
The compatibility flag is written to r10. -/
def letterArrayMatchCode : Code Basis.standard 21 :=
  .seq letterMatchStart (.loop (.lt 11 1) letterMatchStep)

private structure LetterMatchInvariant (x : Data 21) (step : ForwardRecordStep)
    (record i : ℕ) (a : Data 21) : Prop where
  args : ∀ k : Fin 21, k.val < 10 → a.regs k = x.regs k
  cursor : a.regs 11 = i
  rank : a.regs 12 = sharedRank (x.regs 2) i
  one : a.regs 13 = 1
  flag : a.regs 10 = if recordSharedMatches record (x.regs 2) step.descriptor.sharedWord (x.regs 7) i then 1 else 0
  memory : a.mem = x.mem

private theorem recordSharedMatches_step (record mask shared m i : ℕ) :
    recordSharedMatches record mask shared m (i + 1) ↔
      recordSharedMatches record mask shared m i ∧
        (mask.testBit i = true → recordDigit record m i = recordDigit shared m (sharedRank mask i)) := by
  unfold recordSharedMatches
  constructor
  · intro h
    exact ⟨fun p hp => h p (by omega), h i (by omega)⟩
  · rintro ⟨h, hi⟩ p hp hm
    by_cases he : p = i
    · exact he ▸ hi (he ▸ hm)
    · exact h p (by omega) hm

private theorem letterMatchCompare_exec {W L record i : ℕ} {x a : Data 21} {step : ForwardRecordStep}
    (call : WideDirectTransitionCall W L x step record) (hI : LetterMatchInvariant x step record i a)
    (hi : i < x.regs 1) (hmask : (x.regs 2).testBit i = true) :
    ∃ y, ExecBounded W L letterMatchCompare a y 8 ∧ y.regs 12 = sharedRank (x.regs 2) i + 1 ∧
      y.regs 10 = (if recordDigit record (x.regs 7) i =
        recordDigit step.descriptor.sharedWord (x.regs 7) (sharedRank (x.regs 2) i) then a.regs 10 else 0) ∧
      y.mem = a.mem := by
  let p := x.regs 0 + i
  let q := x.regs 3 + sharedRank (x.regs 2) i
  let source := recordDigit record (x.regs 7) i
  let shared := recordDigit step.descriptor.sharedWord (x.regs 7) (sharedRank (x.regs 2) i)
  let b := a.set 15 p
  let c := b.set 16 source
  let d := c.set 15 q
  let e := d.set 17 shared
  have hrank := shared_rank_le (x.regs 2) i
  have hp : Fits W p := call.project.input_fit.of_le (by dsimp [p]; omega)
  have hpL : p < L := by have := call.project.input_bound; dsimp [p]; omega
  have hq : Fits W q := call.shared_fit.of_le (by dsimp [q]; omega)
  have hqL : q < L := by have := call.shared_bound; dsimp [q]; omega
  have hb : ExecBounded W L (.op (.bin .add 15 0 11)) a b 1 := by
    have ha0 := hI.args 0 (by decide)
    simpa only [b, p, BinOp.eval, ha0, hI.cursor] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := a) (d := 15) (i := 0) (j := 11)
        (by simpa only [p, BinOp.eval, ha0, hI.cursor] using hp))
  have hb15 : b.regs 15 = p := by simp [b, Data.set_regs]
  have hmem₁ : b.mem p = source := hI.memory ▸ call.project.input_mem i hi
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load 16 15)) b c 1 := by
    simpa only [c, hb15, hmem₁] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (d := 16) (a := 15) (hb15.symm ▸ hpL))
  have hc3 : c.regs 3 = x.regs 3 := by simpa [b, c, Data.set_regs] using hI.args 3 (by decide)
  have hc12 : c.regs 12 = sharedRank (x.regs 2) i := by simpa [b, c, Data.set_regs] using hI.rank
  have hd : ExecBounded W L (.op (.bin .add 15 3 12)) c d 1 := by
    simpa only [d, q, BinOp.eval, hc3, hc12] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := c) (d := 15) (i := 3) (j := 12)
        (by simpa only [q, BinOp.eval, hc3, hc12] using hq))
  have hd15 : d.regs 15 = q := by simp [d, Data.set_regs]
  have hmem₂ : d.mem q = shared := hI.memory ▸ call.shared_mem i hi hmask
  have he : ExecBounded (B := Basis.standard) W L (.op (.load 17 15)) d e 1 := by
    simpa only [e, hd15, hmem₂] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := d) (d := 17) (a := 15) (hd15.symm ▸ hqL))
  let flag := if source = shared then a.regs 10 else 0
  let middle : Code Basis.standard 21 := Code.branch (.eq 16 17) (.op (.copy 10 10)) (.op (.const 10 0))
  have hcond : (Cond.eq (16 : Fin 21) 17).Holds e ↔ source = shared := by
    simp [Cond.holds_eq, e, d, c, Data.set_regs]
  obtain ⟨f, hf, hf10, hfm⟩ :
      ∃ f, ExecBounded W L middle e f 3 ∧ f.regs 10 = flag ∧ f.mem = e.mem := by
    by_cases hs : source = shared
    · have hc : ExecBounded (B := Basis.standard) W L (.op (.copy 10 10)) e e 1 := by
        simpa [Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := e) (d := 10) (s := 10))
      exact ⟨e, (hc.branch_pos (hcond.mpr hs)).mono (by decide), by simp [flag, hs, e, d, c, b, Data.set_regs], rfl⟩
    · let f := e.set 10 0
      have hf : ExecBounded (B := Basis.standard) W L (.op (.const 10 0)) e f 1 := ExecBounded.const (fits_zero W)
      exact ⟨f, hf.branch_neg (fun h => hs (hcond.mp h)), by simp [f, Data.set_regs, flag, hs], rfl⟩
  have hf12 : f.regs 12 = sharedRank (x.regs 2) i := by
    rw [hf.regs_eq (show middle.Preserves 12 by decide)]
    simpa [e, d, c, b, Data.set_regs] using hI.rank
  have hf13 : f.regs 13 = 1 := by
    rw [hf.regs_eq (show middle.Preserves 13 by decide)]
    simpa [e, d, c, b, Data.set_regs] using hI.one
  let y := f.set 12 (sharedRank (x.regs 2) i + 1)
  have hyFit : Fits W (sharedRank (x.regs 2) i + 1) := call.shared_fit.of_le (by omega)
  have hy : ExecBounded W L (.op (.bin .add 12 12 13)) f y 1 := by
    simpa only [y, BinOp.eval, hf12, hf13] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := f) (d := 12) (i := 12) (j := 13)
        (by simpa only [BinOp.eval, hf12, hf13] using hyFit))
  exact ⟨y, hb.seq (hc.seq (hd.seq (he.seq (hf.seq hy)))),
    by simp [y, Data.set_regs], by simpa [y, Data.set_regs] using hf10, hfm⟩

private theorem letterMatchStep_exec {W L record i : ℕ} {x a : Data 21} {step : ForwardRecordStep}
    (call : WideDirectTransitionCall W L x step record) (hI : LetterMatchInvariant x step record i a)
    (hi : i < x.regs 1) :
    ∃ y, ExecBounded W L letterMatchStep a y 12 ∧ LetterMatchInvariant x step record (i + 1) y := by
  let shifted := x.regs 2 >>> i
  let bit := wordBit (x.regs 2) i
  let b := a.set 15 shifted
  let c := a.set 15 bit
  have hshift : Fits W shifted := call.mask_fit.of_le (Nat.shiftRight_le ..)
  have ha2 := hI.args 2 (by decide)
  have hb : ExecBounded W L (.op (.bin .shiftRight 15 2 11)) a b 1 := by
    simpa only [b, shifted, BinOp.eval, ha2, hI.cursor] using
      (ExecBounded.bin (f := .shiftRight) (w := W) (L := L) (x := a) (d := 15) (i := 2) (j := 11)
        (by simpa only [shifted, BinOp.eval, ha2, hI.cursor] using hshift))
  have hbit : Fits W bit :=
    (fits_one call.project.width_pos.ne').of_le (Nat.le_of_lt_succ (word_bit_lt ..))
  have hb15 : b.regs 15 = shifted := by simp [b, Data.set_regs]
  have hb13 : b.regs 13 = 1 := by simpa [b, Data.set_regs] using hI.one
  have hc : ExecBounded W L (.op (.bin .and 15 15 13)) b c 1 := by
    simpa [b, c, bit, wordBit, shifted, BinOp.eval, hb15, hb13, Data.set_set] using
      (ExecBounded.bin (f := .and) (w := W) (L := L) (x := b) (d := 15) (i := 15) (j := 13)
        (by simpa only [bit, wordBit, shifted, BinOp.eval, hb15, hb13] using hbit))
  have hrel : bit = ((x.regs 2).testBit i).toNat := by
    dsimp only [bit]
    rw [word_bit_eq_div_mod, Nat.toNat_testBit]
  have hcond : (Cond.eq (15 : Fin 21) 13).Holds c ↔ (x.regs 2).testBit i = true := by
    simp [Cond.holds_eq, c, Data.set_regs, hI.one, hrel]
  have hcI : LetterMatchInvariant x step record i c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hI.memory⟩
    · intro q hq
      have hne : q ≠ 15 := by intro h; rw [h] at hq; omega
      simpa [c, Data.set_regs, hne] using hI.args q hq
    · simpa [c, Data.set_regs] using hI.cursor
    · simpa [c, Data.set_regs] using hI.rank
    · simpa [c, Data.set_regs] using hI.one
    · simpa [c, Data.set_regs] using hI.flag
  let middle := Code.branch (.eq (15 : Fin 21) 13) letterMatchCompare (.op (.copy 10 10))
  obtain ⟨d, hd, hd12, hd10, hdm⟩ :
    ∃ d, ExecBounded W L middle c d 9 ∧ d.regs 12 = sharedRank (x.regs 2) (i + 1) ∧
      d.regs 10 = (if recordSharedMatches record (x.regs 2) step.descriptor.sharedWord (x.regs 7) (i + 1)
        then 1 else 0) ∧ d.mem = c.mem := by
    cases hm : (x.regs 2).testBit i
    · have he : ExecBounded (B := Basis.standard) W L (.op (.copy 10 10)) c c 1 := by
        simpa [Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := c) (d := 10) (s := 10))
      refine ⟨c, (he.branch_neg (fun he => Bool.noConfusion (hm.symm.trans (hcond.mp he)))).mono (by decide), ?_, ?_, rfl⟩
      · rw [shared_rank_succ, hm, Bool.toNat_false, Nat.add_zero, hcI.rank]
      · rw [recordSharedMatches_step, hcI.flag]
        simp [hm]
    · obtain ⟨d, hd, hr, hflag, hdm⟩ := letterMatchCompare_exec call hcI hi hm
      refine ⟨d, hd.branch_pos (hcond.mpr hm), ?_, ?_, hdm⟩
      · rw [shared_rank_succ, hm, Bool.toNat_true, hr]
      · rw [recordSharedMatches_step, hflag, hcI.flag]
        by_cases h : recordDigit record (x.regs 7) i =
            recordDigit step.descriptor.sharedWord (x.regs 7) (sharedRank (x.regs 2) i) <;>
          simp [hm, h]
  have hkeep : ∀ q : Fin 21, q.val < 10 → middle.Preserves q := by decide
  have hd11 := (hd.regs_eq (show middle.Preserves 11 by decide)).trans hcI.cursor
  have hd13 := (hd.regs_eq (show middle.Preserves 13 by decide)).trans hcI.one
  let y := d.set 11 (i + 1)
  have hf : Fits W (i + 1) := call.project.input_fit.of_le (by omega)
  have hy : ExecBounded W L (.op (.bin .add 11 11 13)) d y 1 := by
    simpa only [y, BinOp.eval, hd11, hd13] using
      (ExecBounded.bin (f := .add) (w := W) (L := L) (x := d) (d := 11) (i := 11) (j := 13)
        (by simpa only [BinOp.eval, hd11, hd13] using hf))
  have hRun : ExecBounded W L letterMatchStep a y 12 := (hb.seq hc).seq (hd.seq hy)
  refine ⟨y, hRun, ⟨?_, by simp [y, Data.set_regs],
    by simpa [y, Data.set_regs] using hd12, by simpa [y, Data.set_regs] using hd13,
    by simpa [y, Data.set_regs] using hd10, hdm.trans hcI.memory⟩⟩
  · intro q hq
    have hne : q ≠ 11 := by intro h; rw [h] at hq; omega
    simpa [y, Data.set_regs, hne] using (hd.regs_eq (hkeep q hq)).trans (hcI.args q hq)

/-- The array comparison produces precisely the legacy compact shared match. -/
theorem letterArrayMatchCode_bounded {W L record : ℕ} {x : Data 21} {step : ForwardRecordStep}
    (call : WideDirectTransitionCall W L x step record) :
    ∃ y, ExecBounded W L letterArrayMatchCode x y (14 * x.regs 1 + 7) ∧
      y.regs 10 = (if recordSharedMatches record step.descriptor.sharedMask step.descriptor.sharedWord
        step.descriptor.letterBits step.descriptor.recordWidth then 1 else 0) ∧ y.mem = x.mem := by
  let a := (((x.set 10 1).set 11 0).set 12 0).set 13 1
  have hzero : Fits W 0 := fits_zero W
  have hone : Fits W 1 := fits_one call.project.width_pos.ne'
  have ha : ExecBounded W L letterMatchStart x a 4 :=
    (ExecBounded.const hone).seq ((ExecBounded.const hzero).seq ((ExecBounded.const hzero).seq
      (ExecBounded.const hone)))
  have ha11 : a.regs 11 = 0 := by simp [a, Data.set_regs]
  let P := LetterMatchInvariant x step record
  have haI : P 0 a := by
    refine ⟨?_, ha11, ?_, ?_, ?_, rfl⟩
    · intro q hq
      exact ha.regs_eq ((by decide : ∀ r : Fin 21, r.val < 10 → letterMatchStart.Preserves r) q hq)
    · simp [a, Data.set_regs, sharedRank]
    · simp [a, Data.set_regs]
    · simp [a, Data.set_regs, recordSharedMatches]
  have hstep (b : Data 21) (hb : P (b.regs 11) b) (hi : b.regs 11 < x.regs 1) :
      ∃ y, ExecBounded W L letterMatchStep b y 12 ∧ P (b.regs 11 + 1) y ∧
        y.regs 11 = b.regs 11 + 1 := by
    obtain ⟨y, hy, hI⟩ := letterMatchStep_exec call hb hi
    exact ⟨y, hy, hI, hI.cursor⟩
  have hini : P (a.regs 11) a := ha11.symm ▸ haI
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (index := 11) (limit := 1) P
    (fun _ h => h.args 1 (by decide)) hstep (by omega) hini
  refine ⟨y, ?_, ?_, hyI.memory⟩
  · unfold letterArrayMatchCode
    rw [ha11, Nat.sub_zero] at hy
    exact (ha.seq hy).mono (by omega)
  · simpa [call.mask, call.letterBits, call.width] using hyI.flag

/-- Follow one ordinary descendant of the wide binary root. The input/output arrays
can alternate between two scratch intervals. The record stays in logical packed form
in the specification and occupies one physical word per letter at runtime. -/
def wideDirectTransitionCode : Code Basis.standard 21 :=
  .seq letterArrayMatchCode <|
  .seq (.op (.const 20 1)) <|
  .branch (.eq 10 20) letterArrayProjectCode (.op (.copy 11 11))

def wideDirectTransitionTime (x : Data 21) : ℕ :=
  14 * x.regs 1 + x.regs 8 * (11 * x.regs 6 + 12) + 13

/-- One framed transition agrees with `ForwardRecordStep.apply` and preserves the
descriptor arguments. Every scan and gather address lies below the same frontier. -/
theorem wideDirectTransitionCode_bounded {W L record : ℕ} {x : Data 21} {step : ForwardRecordStep}
    (call : WideDirectTransitionCall W L x step record) :
    ∃ y, ExecBounded W L wideDirectTransitionCode x y (wideDirectTransitionTime x) ∧
      y.regs 10 = (step.apply (some record)).isSome.toNat ∧
      (∀ child, step.apply (some record) = some child → ∀ g < x.regs 8,
        y.mem (x.regs 9 + g) = recordDigit child (x.regs 7 * x.regs 6) g) ∧
      (∀ k : Fin 21, k.val < 10 → y.regs k = x.regs k) ∧
      (∀ p, p < x.regs 9 ∨ x.regs 9 + x.regs 8 ≤ p → y.mem p = x.mem p) := by
  obtain ⟨a, ha, ha10, ham⟩ := letterArrayMatchCode_bounded call
  let b := a.set 20 1
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const 20 1)) a b 1 :=
    ExecBounded.const (fits_one call.project.width_pos.ne')
  have hb10 : b.regs 10 = a.regs 10 := by simp [b, Data.set_regs]
  have hb20 : b.regs 20 = 1 := by simp [b, Data.set_regs]
  have hkeep : ∀ k : Fin 21, k.val < 10 → letterArrayMatchCode.Preserves k := by decide
  have hbArgs (k : Fin 21) (hk : k.val < 10) : b.regs k = x.regs k := by
    have h20 : k ≠ 20 := by intro h; rw [h] at hk; omega
    simpa [b, Data.set_regs, h20] using ha.regs_eq (hkeep k hk)
  have hbMem : b.mem = x.mem := ham
  have hyArgs : ∀ k : Fin 21, k.val < 10 → wideDirectTransitionCode.Preserves k := by decide
  have hcond : (Cond.eq (10 : Fin 21) 20).Holds b ↔
      recordSharedMatches record step.descriptor.sharedMask step.descriptor.sharedWord
        step.descriptor.letterBits step.descriptor.recordWidth := by
    rw [Cond.holds_eq, hb20, hb10, ha10]
    split <;> simp_all
  let result := projectRecord record step.descriptor.letterBits step.positions step.descriptor.positionCount
  by_cases h : recordSharedMatches record step.descriptor.sharedMask step.descriptor.sharedWord
      step.descriptor.letterBits step.descriptor.recordWidth
  · have hpost : step.apply (some record) = some result := by simp [ForwardRecordStep.apply, h, result]
    have hr (i : Fin 21) (hi : i.val < 10) := hbArgs i hi
    have hproj : LetterArrayProjectCall W L b step.positions record := by
      refine ⟨call.project.width_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hr 5 (by decide), hr 8 (by decide)] using call.project.active_le
      · simpa [hr 7 (by decide), hr 6 (by decide)] using call.project.letter_width
      · simpa [hr 6 (by decide)] using call.project.group_fits
      · simpa [hr 0 (by decide), hr 1 (by decide)] using call.project.input_fit
      · simpa [hr 0 (by decide), hr 1 (by decide)] using call.project.input_bound
      · simpa [hr 4 (by decide), hr 5 (by decide), hr 6 (by decide)] using call.project.geometry_fit
      · simpa [hr 4 (by decide), hr 5 (by decide), hr 6 (by decide)] using call.project.geometry_bound
      · simpa [hr 9 (by decide), hr 8 (by decide)] using call.project.output_fit
      · simpa [hr 9 (by decide), hr 8 (by decide)] using call.project.output_bound
      · simpa [hr 0 (by decide), hr 1 (by decide), hr 9 (by decide), hr 8 (by decide)] using
          call.project.input_disjoint
      · simpa [hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hr 9 (by decide), hr 8 (by decide)] using
          call.project.geometry_disjoint
      · simpa [hr 0 (by decide), hr 1 (by decide), hr 7 (by decide), hbMem] using call.project.input_mem
      · simpa [hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hbMem] using call.project.geometry_mem
      · simpa [hr 5 (by decide), hr 6 (by decide), hr 1 (by decide)] using call.project.positions_lt
    obtain ⟨y, hy, hy10, hyMem, hyOutside⟩ := letterArrayProjectCode_bounded hproj
    have he : ExecBounded W L wideDirectTransitionCode x y (wideDirectTransitionTime x) := by
      unfold wideDirectTransitionCode wideDirectTransitionTime
      refine (ha.seq (hb.seq (hy.branch_pos (hcond.mpr h)))).mono ?_
      unfold letterArrayProjectTime
      rw [hr 8 (by decide), hr 6 (by decide)]
      omega
    refine ⟨y, he, ?_, ?_, fun k hk => he.regs_eq (hyArgs k hk), ?_⟩
    · simp [hpost, hy10, hb10, ha10, h]
    · intro child hc g hg
      rw [hpost, Option.some.injEq] at hc
      subst child
      have hz := hyMem g (by rwa [hr 8 (by decide)])
      rw [hr 9 (by decide), hr 7 (by decide), hr 5 (by decide), hr 6 (by decide), call.count] at hz
      simpa [result, ← call.letterBits] using hz
    · intro p hp
      exact (hyOutside p (by rwa [hr 9 (by decide), hr 8 (by decide)])).trans (congrFun hbMem p)
  · have hpost : step.apply (some record) = none := by simp [ForwardRecordStep.apply, h]
    have hskip : ExecBounded (B := Basis.standard) W L (.op (.copy 11 11)) b b 1 := by
      simpa [Data.set] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := b) (d := 11) (s := 11))
    have he : ExecBounded W L wideDirectTransitionCode x b (wideDirectTransitionTime x) := by
      unfold wideDirectTransitionCode wideDirectTransitionTime
      exact (ha.seq (hb.seq (hskip.branch_neg (fun hc => h (hcond.mp hc))))).mono (by omega)
    refine ⟨b, he, ?_, ?_, hbArgs, fun p _ => congrFun hbMem p⟩
    · simp [hpost, hb10, ha10, h]
    · intro child hc
      simp [hpost] at hc

end DesignPIR.Lib.RAddr
