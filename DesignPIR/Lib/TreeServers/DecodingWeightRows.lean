import DesignPIR.Lib.TreeServers.DecodingWeight
import DesignPIR.Lib.SummariesAlt.MaskedTableOracle

/-! Read one stage's decoding weight from its selector row at the frozen answer coordinate. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM SummariesAlt TreeClient

/-- The same prepared selector row supplies masked-table entries and decoding weights.
At an answer monomial, the row word is the unweighted factor for this stage. -/
theorem bare_decoding_weight_eq_row {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X]
    [DecidableEq Alphabet] {D w e cap N : ℕ} {U : Finset (Finset (Fin w))}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet)
    (κ : I) (position : MaskCoordinate X e cap ≃ Fin N) (c : TableCoordinate Alphabet U)
    (s : MaskCoordinate X e cap) :
    bareDecodingWeight task hD diamond κ c s.val =
      maskedTableCoefficientRow task hD diamond κ position c (position s) := by
  rw [maskedTableCoefficientRow, Equiv.symm_apply_apply]
  rfl

/-- Registers 1 and 5 specify the prepared coefficient row and answer monomial.
The existing one-word lookup returns the exact decoding weight in register 0. -/
theorem decoding_weight_row_execBounded {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X]
    [DecidableEq Alphabet] {D w e cap N W L : ℕ} {U : Finset (Finset (Fin w))} {x : Data 12}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet)
    (κ : I) (position : MaskCoordinate X e cap ≃ Fin N) (c : TableCoordinate Alphabet U)
    (s : MaskCoordinate X e cap) (hi : x.regs 5 = (position s).val)
    (hfit : Fits W (x.regs 1 + N)) (hbound : x.regs 1 + N ≤ L)
    (hrow : BitsAt (x.regs 1) x.mem (maskedTableCoefficientRow task hD diamond κ position c)) :
    ∃ y, ExecBounded W L maskedTableUnitCode x y 2 ∧
      y.regs 0 = (bareDecodingWeight task hD diamond κ c s.val).val ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hb, hm, _⟩ := masked_table_unit_execBounded _ (position s) hi hfit hbound hrow
  exact ⟨y, hy, by rwa [bare_decoding_weight_eq_row task hD diamond κ position c s], hm⟩

/-- One colex coefficient to gather from a row prepared during the callback. -/
structure DecodingRowPick where
  base : ℕ
  ordinal : ℕ
  bit : F2

private def gatherDecodingWeightStep : Code Basis.standard 7 :=
  .seq (.op (.load 3 0)) <|
  .seq (.op (.load 4 1)) <|
  .seq (.op (.bin .add 3 3 4)) <|
  .seq (.op (.load 5 3)) <|
  .seq (.op (.bin .mul 2 2 5)) <|
  .seq (.op (.bin .add 0 0 6)) (.op (.bin .add 1 1 6))

private def gatherDecodingWeightBody : ℕ → Code Basis.standard 7
  | 0 => .op (.copy 2 2)
  | count + 1 => .seq gatherDecodingWeightStep (gatherDecodingWeightBody count)

/-- Register 0 points to one prepared row base per stage. Register 1 points to its
colex digits in the same order. Register 2 returns their product. -/
def gatherDecodingWeightCode (count : ℕ) : Code Basis.standard 7 :=
  .seq (.op (.const 6 1)) (.seq (.op (.const 2 1)) (gatherDecodingWeightBody count))

/-- The metadata and every coefficient read by the decoding product are bounded. -/
structure DecodingRowsAt (W L left right : ℕ) (picks : List DecodingRowPick) (mem : ℕ → ℕ) : Prop where
  left_fit : Fits W (left + picks.length)
  right_fit : Fits W (right + picks.length)
  left_bound : left + picks.length ≤ L
  right_bound : right + picks.length ≤ L
  bases : Block.HoldsList left (picks.map DecodingRowPick.base) mem
  ordinals : Block.HoldsList right (picks.map DecodingRowPick.ordinal) mem
  selected : ∀ p ∈ picks, Fits W (p.base + p.ordinal) ∧ p.base + p.ordinal < L ∧
    mem (p.base + p.ordinal) = p.bit.val

private theorem gather_decoding_weight_step_exec {W L left right : ℕ} {x : Data 7}
    {p : DecodingRowPick} {tail : List DecodingRowPick} (bit : F2) (hW : 0 < W)
    (hleft : x.regs 0 = left) (hright : x.regs 1 = right) (hbit : x.regs 2 = bit.val)
    (hone : x.regs 6 = 1) (h : DecodingRowsAt W L left right (p :: tail) x.mem) :
    ∃ y, ExecBounded W L gatherDecodingWeightStep x y 7 ∧
      y.regs 0 = left + 1 ∧ y.regs 1 = right + 1 ∧ y.regs 2 = (bit * p.bit).val ∧
      y.regs 6 = 1 ∧ y.mem = x.mem := by
  obtain ⟨haddrFit, haddr, hread⟩ := h.selected p (by simp)
  have hleftL : left < L := by have := h.left_bound; simp only [List.length_cons] at this; omega
  have hrightL : right < L := by have := h.right_bound; simp only [List.length_cons] at this; omega
  have hbase : x.mem left = p.base := by simpa using h.bases.get 0 (by simp)
  have hord : x.mem right = p.ordinal := by simpa using h.ordinals.get 0 (by simp)
  let a := x.set 3 p.base
  let b := a.set 4 p.ordinal
  let c := b.set 3 (p.base + p.ordinal)
  let d := c.set 5 p.bit.val
  let e := d.set 2 (bit * p.bit).val
  let f := e.set 0 (left + 1)
  let y := f.set 1 (right + 1)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.load 3 0)) x a 1 := by
    simpa only [a, hleft, hbase] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := x) (d := 3) (a := 0) (hleft.symm ▸ hleftL))
  have haRight : a.regs 1 = right := by simp [a, Data.set, hright]
  have hb : ExecBounded (B := Basis.standard) W L (.op (.load 4 1)) a b 1 := by
    simpa only [b, haRight, show a.mem = x.mem from rfl, hord] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := a) (d := 4) (a := 1) (haRight.symm ▸ hrightL))
  have hcEval : BinOp.add.eval (b.regs 3) (b.regs 4) = p.base + p.ordinal := by
    simp [b, a, Data.set, BinOp.eval]
  have hc : ExecBounded (B := Basis.standard) W L (.op (.bin .add 3 3 4)) b c 1 := by
    dsimp only [c]
    rw [← hcEval]
    exact ExecBounded.bin (hcEval.symm ▸ haddrFit)
  have hcAddr : c.regs 3 = p.base + p.ordinal := by simp [c, Data.set]
  have hd : ExecBounded (B := Basis.standard) W L (.op (.load 5 3)) c d 1 := by
    simpa only [d, hcAddr, show c.mem = x.mem from rfl, hread] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := c) (d := 5) (a := 3) (hcAddr.symm ▸ haddr))
  have hval : ∀ u v : F2, (u * v).val = u.val * v.val := by decide
  have heEval : BinOp.mul.eval (d.regs 2) (d.regs 5) = (bit * p.bit).val := by
    simp [d, c, b, a, Data.set, hbit, BinOp.eval, hval]
  have heFit : Fits W (bit * p.bit).val := (fits_one hW.ne').of_le
    (Nat.le_of_lt_succ (ZMod.val_lt _))
  have he : ExecBounded (B := Basis.standard) W L (.op (.bin .mul 2 2 5)) d e 1 := by
    dsimp only [e]
    rw [← heEval]
    exact ExecBounded.bin (heEval.symm ▸ heFit)
  have hfEval : BinOp.add.eval (e.regs 0) (e.regs 6) = left + 1 := by
    simp [e, d, c, b, a, Data.set, hleft, hone, BinOp.eval]
  have hfFit : Fits W (left + 1) := h.left_fit.of_le (by simp only [List.length_cons]; omega)
  have hf : ExecBounded (B := Basis.standard) W L (.op (.bin .add 0 0 6)) e f 1 := by
    dsimp only [f]
    rw [← hfEval]
    exact ExecBounded.bin (hfEval.symm ▸ hfFit)
  have hyEval : BinOp.add.eval (f.regs 1) (f.regs 6) = right + 1 := by
    simp [f, e, d, c, b, a, Data.set, hright, hone, BinOp.eval]
  have hyFit : Fits W (right + 1) := h.right_fit.of_le (by simp only [List.length_cons]; omega)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.bin .add 1 1 6)) f y 1 := by
    dsimp only [y]
    rw [← hyEval]
    exact ExecBounded.bin (hyEval.symm ▸ hyFit)
  exact ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq hy))))),
    by simp [y, f, Data.set], by simp [y, Data.set], by simp [y, f, e, Data.set],
    by simp [y, f, e, d, c, b, a, Data.set, hone], rfl⟩

private theorem decoding_rows_tail {W L left right : ℕ} {mem : ℕ → ℕ}
    {p : DecodingRowPick} {tail : List DecodingRowPick}
    (h : DecodingRowsAt W L left right (p :: tail) mem) :
    DecodingRowsAt W L (left + 1) (right + 1) tail mem := by
  have hEnd (base : ℕ) : base + 1 + tail.length = base + (p :: tail).length := by
    simp only [List.length_cons]
    omega
  have hShift (f : DecodingRowPick → ℕ) (base : ℕ)
      (hm : Block.HoldsList base ((p :: tail).map f) mem) :
      Block.HoldsList (base + 1) (tail.map f) mem := by
    intro i
    have hi := i.isLt
    simp only [List.length_map] at hi
    have hh := hm.get (i.val + 1) (by simp only [List.length_map, List.length_cons]; omega)
    change mem (base + 1 + i.val) = (tail.map f)[i.val]'(i.isLt)
    simpa only [Nat.add_assoc base 1 i.val, Nat.add_comm 1 i.val, List.map_cons, List.getElem_cons_succ]
      using hh
  exact ⟨hEnd left ▸ h.left_fit, hEnd right ▸ h.right_fit, hEnd left ▸ h.left_bound,
    hEnd right ▸ h.right_bound, hShift _ _ h.bases, hShift _ _ h.ordinals,
    fun q hq => h.selected q (List.mem_cons_of_mem _ hq)⟩

private theorem gather_decoding_weight_body_exec {W L left right : ℕ} {x : Data 7}
    (picks : List DecodingRowPick) (bit : F2) (hW : 0 < W)
    (hleft : x.regs 0 = left) (hright : x.regs 1 = right) (hbit : x.regs 2 = bit.val)
    (hone : x.regs 6 = 1) (h : DecodingRowsAt W L left right picks x.mem) :
    ∃ y, ExecBounded W L (gatherDecodingWeightBody picks.length) x y (7 * picks.length + 1) ∧
      y.regs 2 = (bit * (picks.map DecodingRowPick.bit).prod).val ∧ y.mem = x.mem := by
  induction picks generalizing x left right bit with
  | nil =>
    exact ⟨x, by simpa [gatherDecodingWeightBody, Data.set] using (ExecBounded.copy
      (B := Basis.standard) (w := W) (L := L) (x := x) (d := 2) (s := 2)),
      by simpa using hbit, rfl⟩
  | cons p ps ih =>
    obtain ⟨a, ha, haLeft, haRight, haBit, haOne, haMem⟩ :=
      gather_decoding_weight_step_exec bit hW hleft hright hbit hone h
    obtain ⟨y, hy, hyBit, hyMem⟩ := ih (bit * p.bit) haLeft haRight haBit haOne
      (haMem.symm ▸ decoding_rows_tail h)
    exact ⟨y, (ha.seq hy).mono (by simp only [List.length_cons]; omega),
      by simpa only [List.map_cons, List.prod_cons, mul_assoc] using hyBit, hyMem.trans haMem⟩

/-- Gather one coefficient per stage from the prepared rows and the decoded answer digits. -/
theorem gather_decoding_weight_execBounded {W L left right : ℕ} {x : Data 7}
    (picks : List DecodingRowPick) (hW : 0 < W) (hleft : x.regs 0 = left)
    (hright : x.regs 1 = right) (h : DecodingRowsAt W L left right picks x.mem) :
    ∃ y, ExecBounded W L (gatherDecodingWeightCode picks.length) x y (7 * picks.length + 3) ∧
      y.regs 2 = (picks.map DecodingRowPick.bit).prod.val ∧ y.mem = x.mem := by
  let a := x.set 6 1
  let b := a.set 2 1
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 6 1)) x a 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const 2 1)) a b 1 :=
    ExecBounded.const (fits_one hW.ne')
  obtain ⟨y, hy, hyBit, hyMem⟩ := gather_decoding_weight_body_exec picks 1 hW
    (show b.regs 0 = left by simp [b, a, Data.set, hleft])
    (show b.regs 1 = right by simp [b, a, Data.set, hright])
    (show b.regs 2 = (1 : F2).val by simp [b, Data.set, show (1 : F2).val = 1 from rfl])
    (show b.regs 6 = 1 by simp [b, a, Data.set]) h
  exact ⟨y, (ha.seq (hb.seq hy)).mono (by omega), by simpa using hyBit, hyMem⟩

end DesignPIR.Lib.TreeServers
