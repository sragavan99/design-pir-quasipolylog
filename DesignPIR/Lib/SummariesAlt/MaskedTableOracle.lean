import DesignPIR.Lib.RamKit.PackedLayout
import DesignPIR.Lib.TreeClient.Monomial
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! One masked table entry from a prepared coefficient row and packed query. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM Finset RamKit TreeClient DesignPIR.WordRAM

private abbrev result : Fin 12 := 0
private abbrev coefficientBase : Fin 12 := 1
private abbrev packedBase : Fin 12 := 2
private abbrev rowLength : Fin 12 := 3
private abbrev cursor : Fin 12 := 5
private abbrev one : Fin 12 := 6
private abbrev queryBit : Fin 12 := 7
private abbrev readWidth : Fin 12 := 8
private abbrev address : Fin 12 := 9
private abbrev bitOffset : Fin 12 := 10
private abbrev coefficient : Fin 12 := 11

private theorem oracle_bin {W L r : ℕ} {x : Data r} {f : BinOp} {dst a b : Fin r} {v : ℕ}
    (he : f.eval (x.regs a) (x.regs b) = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin f dst a b)) x (x.set dst v) 1 := by
  have h := ExecBounded.bin (d := dst) (L := L) (he.symm ▸ hf)
  rw [he] at h
  exact h

private theorem packedRead_execBounded {W L : ℕ} {x : Data 12}
    (hW : 0 < W) (hi : Fits W (x.regs cursor))
    (ha : Fits W (x.regs packedBase + x.regs cursor / W))
    (hm : Fits W (x.mem (x.regs packedBase + x.regs cursor / W)))
    (hlimit : x.regs packedBase + x.regs cursor / W < L) :
    ∃ y, ExecBounded W L (readBitCode queryBit packedBase cursor readWidth address bitOffset) x y 8 ∧
      y.regs queryBit = readBit W (x.regs packedBase) (x.regs cursor) x.mem ∧ y.mem = x.mem := by
  let addr := x.regs packedBase + x.regs cursor / W
  let word := x.mem addr
  let offset := x.regs cursor % W
  let a := x.set readWidth W
  let b := a.set address (x.regs cursor / W)
  let c := b.set bitOffset offset
  let d := c.set address addr
  let e := d.set queryBit word
  let f := e.set queryBit (word >>> offset)
  let g := f.set readWidth 1
  let y := g.set queryBit ((word >>> offset) &&& 1)
  have hₐ : ExecBounded (B := Basis.standard) W L (.op (.width readWidth)) x a 1 := ExecBounded.width
  have hb : ExecBounded W L (.op (.bin .div address cursor readWidth)) a b 1 :=
    oracle_bin (by wram_simp [a]) (hi.of_le (Nat.div_le_self _ _))
  have hc : ExecBounded W L (.op (.bin .mod bitOffset cursor readWidth)) b c 1 :=
    oracle_bin (by wram_simp [b, a, offset]) (hi.of_le (Nat.mod_le _ _))
  have hd : ExecBounded W L (.op (.bin .add address packedBase address)) c d 1 :=
    oracle_bin (by wram_simp [c, b, a, addr]) ha
  have he : ExecBounded (B := Basis.standard) W L (.op (.load queryBit address)) d e 1 := by
    have h : d.regs address < L := by wram_simp [d, addr]; exact hlimit
    simpa only [e, d, c, b, a, word, Data.set_regs_self, Data.set_mem] using
      (ExecBounded.load (w := W) h (d := queryBit))
  have hf : ExecBounded W L (.op (.bin .shiftRight queryBit queryBit bitOffset)) e f 1 :=
    oracle_bin (by wram_simp [e, d, c]) (hm.of_le (Nat.shiftRight_le _ _))
  have hg : ExecBounded (B := Basis.standard) W L (.op (.const readWidth 1)) f g 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hy : ExecBounded W L (.op (.bin .and queryBit queryBit readWidth)) g y 1 :=
    oracle_bin (by wram_simp [g, f]) ((fits_one hW.ne').of_le
      (Nat.le_of_lt_succ (read_bit_lt W (x.regs packedBase) (x.regs cursor) x.mem)))
  have hCode : readBitCode queryBit packedBase cursor readWidth address bitOffset =
      (.seq (.op (.width readWidth)) <|
      .seq (.op (.bin .div address cursor readWidth)) <|
      .seq (.op (.bin .mod bitOffset cursor readWidth)) <|
      .seq (.op (.bin .add address packedBase address)) <|
      .seq (.op (.load queryBit address)) <|
      .seq (.op (.bin .shiftRight queryBit queryBit bitOffset)) <|
      .seq (.op (.const readWidth 1)) (.op (.bin .and queryBit queryBit readWidth))) := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 2 3)) <|
      .seq (.op (.bin .mod 5 2 3)) <|
      .seq (.op (.bin .add 4 1 4)) <|
      .seq (.op (.load 0 4)) <|
      .seq (.op (.bin .shiftRight 0 0 5)) <|
      .seq (.op (.const 3 1)) (.op (.bin .and 0 0 3))).rename
        ![queryBit, packedBase, cursor, readWidth, address, bitOffset] = _
    simp only [Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  rw [hCode]
  exact ⟨y, hₐ.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hy)))))), Data.set_regs_self _ _ _, rfl⟩

private def loadCoefficient (dst : Fin 12) : Code Basis.standard 12 :=
  ram[address ← coefficientBase + cursor; dst ← *address]

private theorem loadCoefficient_execBounded {W L N : ℕ} {x : Data 12} {dst : Fin 12}
    (row : Bits N) (i : Fin N) (hindex : x.regs cursor = i.val)
    (hfit : Fits W (x.regs coefficientBase + N)) (hbound : x.regs coefficientBase + N ≤ L)
    (hrow : BitsAt (x.regs coefficientBase) x.mem row) :
    ∃ y, ExecBounded W L (loadCoefficient dst) x y 2 ∧
      y.regs dst = (row i).val ∧ y.mem = x.mem := by
  let addr := x.regs coefficientBase + i.val
  let a := x.set address addr
  let y := a.set dst (row i).val
  have ha : ExecBounded W L (.op (.bin .add address coefficientBase cursor)) x a 1 :=
    oracle_bin (f := .add) (by simp [BinOp.eval, addr, hindex])
      (hfit.of_le (Nat.add_le_add_left i.isLt.le _))
  have hb : ExecBounded (B := Basis.standard) W L (.op (.load dst address)) a y 1 := by
    have hab : a.regs address < L := by
      rw [Data.set_regs_self]
      exact (Nat.add_lt_add_left i.isLt _).trans_le hbound
    simpa only [a, y, addr, Data.set_regs_self, Data.set_mem, hrow i] using
      (ExecBounded.load (w := W) hab (d := dst))
  exact ⟨y, ha.seq hb, Data.set_regs_self _ _ _, rfl⟩

private def maskedTableDotStep : Code Basis.standard 12 :=
  ram[
    ⟪readBitCode queryBit packedBase cursor readWidth address bitOffset⟫;
    ⟪loadCoefficient coefficient⟫;
    coefficient ← queryBit * coefficient; result ← result ^^^ coefficient; cursor ← cursor + one
  ]

/-- Read the dot product of an unpacked binary coefficient row and a packed query.
Slots 1, 2, and 3 give the coefficient base, query base and common logical length.
Slot 0 receives the bit. Slots 1–4 and all memory are preserved. -/
def maskedTableDotCode : Code Basis.standard 12 :=
  ram[result ← #0; cursor ← #0; one ← #1; while cursor < rowLength do [⟪maskedTableDotStep⟫]]

/-- Querying with one unit target reads its coefficient in two steps. Slots 1 and 5
hold the coefficient base and unit ordinal. Slot 0 receives the bit. -/
def maskedTableUnitCode : Code Basis.standard 12 := loadCoefficient result

private def maskedDotPrefix {N : ℕ} (query row : Bits N) (i : ℕ) : F2 :=
  ∑ j ∈ range i, if h : j < N then query ⟨j, h⟩ * row ⟨j, h⟩ else 0

private theorem maskedDotPrefix_succ {N : ℕ} (query row : Bits N) (i : Fin N) :
    maskedDotPrefix query row (i.val + 1) = maskedDotPrefix query row i.val + query i * row i := by
  simp only [maskedDotPrefix, sum_range_succ, dite_eq_left i.isLt]

private theorem maskedDotPrefix_full {N : ℕ} (query row : Bits N) :
    maskedDotPrefix query row N = ∑ t : Fin N, query t * row t := by
  rw [maskedDotPrefix, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => dite_eq_left i.isLt

private theorem maskedTableDotStep_exec {W L N : ℕ} {x : Data 12} (query row : Bits N)
    (hW : 0 < W) (i : Fin N) (hindex : x.regs cursor = i.val) (hone : x.regs one = 1)
    (hacc : x.regs result = (maskedDotPrefix query row i.val).val)
    (hrowFit : Fits W (x.regs coefficientBase + N))
    (hrowBelow : x.regs coefficientBase + N ≤ L)
    (hqueryFit : Fits W (x.regs packedBase + (pack W query).length))
    (hqueryBelow : x.regs packedBase + (pack W query).length ≤ L)
    (hrow : BitsAt (x.regs coefficientBase) x.mem row)
    (hpacked : Block.HoldsList (x.regs packedBase) (pack W query) x.mem) :
    ∃ y, ExecBounded W L maskedTableDotStep x y 13 ∧
      y.regs cursor = i.val + 1 ∧ y.regs result = (maskedDotPrefix query row (i.val + 1)).val ∧
      y.mem = x.mem := by
  have hdiv := div_lt_pack_length hW query i
  have hreadFit : Fits W (x.regs packedBase + x.regs cursor / W) := by
    rw [hindex]
    exact hqueryFit.of_le (Nat.add_le_add_left hdiv.le _)
  have hreadBelow : x.regs packedBase + x.regs cursor / W < L := by
    rw [hindex]
    exact (Nat.add_lt_add_left hdiv _).trans_le hqueryBelow
  have hword : Fits W (x.mem (x.regs packedBase + x.regs cursor / W)) := by
    rw [hindex, hpacked.get _ hdiv]
    exact pack_fits query (List.getElem_mem _)
  obtain ⟨a, ha, haBit, haMem⟩ := packedRead_execBounded hW
    (hindex ▸ hrowFit.of_le (by omega : i.val ≤ x.regs coefficientBase + N)) hreadFit hword hreadBelow
  have haKeep : ∀ r : Fin 12, r = result ∨ r = coefficientBase ∨ r = cursor ∨ r = one →
      a.regs r = x.regs r := fun r hr => ha.regs_eq
        ((by decide : ∀ r : Fin 12, r = result ∨ r = coefficientBase ∨ r = cursor ∨ r = one →
          (readBitCode queryBit packedBase cursor readWidth address bitOffset).Preserves r) r hr)
  have haRow : BitsAt (a.regs coefficientBase) a.mem row := by
    rwa [haKeep _ (by decide), haMem]
  have han : a.regs cursor = i.val := (haKeep _ (by decide)).trans hindex
  have haBase := haKeep coefficientBase (by decide)
  obtain ⟨b, hb, hbCoeff, hbMem⟩ := loadCoefficient_execBounded (dst := coefficient) row i han
    (haBase.symm ▸ hrowFit) (haBase.symm ▸ hrowBelow) haRow
  have hbKeep : ∀ r : Fin 12, r ≠ address → r ≠ coefficient → b.regs r = a.regs r :=
    fun r haddr hcoeff => hb.regs_eq (show (loadCoefficient coefficient).Preserves r from
      ⟨fun h => haddr (Option.some.inj h.symm), fun h => hcoeff (Option.some.inj h.symm)⟩)
  have hbBit : b.regs queryBit = (query i).val := by
    rw [hbKeep _ (by decide) (by decide), haBit, hindex, read_bit_of_pack hW hpacked i]
  have hcVal : BinOp.mul.eval (b.regs queryBit) (b.regs coefficient) = (query i * row i).val := by
    rw [BinOp.eval, hbBit, hbCoeff, bit_val_mul]
  have bitFit (v : F2) : Fits W v.val := (fits_one hW.ne').of_le (Nat.le_of_lt_succ (ZMod.val_lt v))
  let c := b.set coefficient ((query i * row i).val)
  have hc : ExecBounded W L (.op (.bin .mul coefficient queryBit coefficient)) b c 1 :=
    oracle_bin hcVal (bitFit _)
  have hcAcc : c.regs result = (maskedDotPrefix query row i.val).val := by
    rw [Data.set_regs_of_ne (by decide : result ≠ coefficient), hbKeep _ (by decide) (by decide),
      haKeep _ (by decide), hacc]
  let d := c.set result (maskedDotPrefix query row (i.val + 1)).val
  have hd : ExecBounded W L (.op (.bin .xor result result coefficient)) c d 1 :=
    oracle_bin (by rw [BinOp.eval, hcAcc, Data.set_regs_self, maskedDotPrefix_succ, bit_val_add]) (bitFit _)
  have hdb (r : Fin 12) (hresult : r ≠ result) (hcoeff : r ≠ coefficient) (haddr : r ≠ address) :
      d.regs r = a.regs r :=
    (Data.set_regs_of_ne hresult _).trans ((Data.set_regs_of_ne hcoeff _).trans (hbKeep r haddr hcoeff))
  have hdIdx := (hdb cursor (by decide) (by decide) (by decide)).trans han
  have hdOne := (hdb one (by decide) (by decide) (by decide)).trans ((haKeep _ (by decide)).trans hone)
  let y := d.set cursor (i.val + 1)
  have hy : ExecBounded W L (.op (.bin .add cursor cursor one)) d y 1 :=
    oracle_bin (by rw [BinOp.eval, hdIdx, hdOne]) (hrowFit.of_le (by omega))
  exact ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), Data.set_regs_self _ _ _,
    (Data.set_regs_of_ne (by decide : result ≠ cursor) _).trans (Data.set_regs_self _ _ _), hbMem.trans haMem⟩

/-- The bounded dot product for any prepared coefficient row. -/
theorem masked_table_dot_execBounded {W L N : ℕ} {x : Data 12} (query row : Bits N)
    (hW : 0 < W) (hlen : x.regs 3 = N)
    (hrowFit : Fits W (x.regs 1 + N)) (hrowBelow : x.regs 1 + N ≤ L)
    (hqueryFit : Fits W (x.regs 2 + (pack W query).length))
    (hqueryBelow : x.regs 2 + (pack W query).length ≤ L)
    (hrow : BitsAt (x.regs 1) x.mem row)
    (hpacked : Block.HoldsList (x.regs 2) (pack W query) x.mem) :
    ∃ y, ExecBounded W L maskedTableDotCode x y (15 * N + 5) ∧
      y.regs 0 = (∑ t : Fin N, query t * row t).val ∧ y.mem = x.mem ∧
      ∀ r : Fin 12, 1 ≤ r.val → r.val ≤ 4 → y.regs r = x.regs r := by
  let a := x.set result 0
  let b := a.set cursor 0
  let c := b.set one 1
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const result 0)) x a 1 :=
    ExecBounded.const (fits_zero W)
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const cursor 0)) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hc : ExecBounded (B := Basis.standard) W L (.op (.const one 1)) b c 1 :=
    ExecBounded.const (fits_one hW.ne')
  let keep (r : Fin 12) := r = coefficientBase ∨ r = packedBase ∨ r = rowLength ∨ r = one
  let P i (z : Data 12) :=
    (∀ r, keep r → z.regs r = c.regs r) ∧
    z.regs result = (maskedDotPrefix query row i).val ∧ z.mem = x.mem
  have hcIdx : c.regs cursor = 0 := by wram_simp [c, b]
  have hstart : P (c.regs cursor) c := by
    refine ⟨fun _ _ => rfl, ?_, rfl⟩
    wram_simp [c, b, a, maskedDotPrefix]
    simp
  have hlim (z : Data 12) (hz : P (z.regs cursor) z) : z.regs rowLength = N := by
    rw [hz.1 _ (by decide)]
    wram_simp [c, b, a, hlen]
  have hbody : ∀ z, P (z.regs cursor) z → z.regs cursor < N →
      ∃ y, ExecBounded W L maskedTableDotStep z y 13 ∧
        P (z.regs cursor + 1) y ∧ y.regs cursor = z.regs cursor + 1 := by
    intro z hz hi
    have hbase : z.regs coefficientBase = x.regs 1 := by
      rw [hz.1 _ (by decide)]
      wram_simp [c, b, a]
    have hquery : z.regs packedBase = x.regs 2 := by
      rw [hz.1 _ (by decide)]
      wram_simp [c, b, a]
    have hOne : z.regs one = 1 := (hz.1 _ (by decide)).trans (Data.set_regs_self _ _ _)
    have hrow' : BitsAt (z.regs coefficientBase) z.mem row := by rwa [hbase, hz.2.2]
    have hpacked' : Block.HoldsList (z.regs packedBase) (pack W query) z.mem := by rwa [hquery, hz.2.2]
    obtain ⟨y, hy, hyIdx, hyVal, hyMem⟩ := maskedTableDotStep_exec query row hW
      (⟨z.regs cursor, hi⟩ : Fin N) rfl hOne hz.2.1 (hbase.symm ▸ hrowFit) (hbase.symm ▸ hrowBelow)
      (hquery.symm ▸ hqueryFit) (hquery.symm ▸ hqueryBelow) hrow' hpacked'
    have hKeep : ∀ r, keep r → maskedTableDotStep.Preserves r := by decide
    exact ⟨y, hy, ⟨fun r hr => (hy.regs_eq (hKeep r hr)).trans (hz.1 r hr), hyVal, hyMem.trans hz.2.2⟩, hyIdx⟩
  obtain ⟨y, hy, hyP, _⟩ := TreeMain.execBounded_loop_count P hlim hbody
    (x := c) (by rw [hcIdx]; exact Nat.zero_le _) hstart
  have hrun : ExecBounded W L maskedTableDotCode x y (15 * N + 5) :=
    (ha.seq (hb.seq (hc.seq hy))).mono (by rw [hcIdx, Nat.sub_zero]; omega)
  have hKeep : ∀ r : Fin 12, 1 ≤ r.val → r.val ≤ 4 → maskedTableDotCode.Preserves r := by decide
  exact ⟨y, hrun, by simpa only [maskedDotPrefix_full] using hyP.2.1, hyP.2.2,
    fun r hlow hhigh => hrun.regs_eq (hKeep r hlow hhigh)⟩

/-- The unit query uses the same coefficient row and preserves the query inputs. -/
theorem masked_table_unit_execBounded {W L N : ℕ} {x : Data 12} (row : Bits N)
    (i : Fin N) (hi : x.regs 5 = i.val) (hrowFit : Fits W (x.regs 1 + N))
    (hrowBelow : x.regs 1 + N ≤ L) (hrow : BitsAt (x.regs 1) x.mem row) :
    ∃ y, ExecBounded W L maskedTableUnitCode x y 2 ∧ y.regs 0 = (row i).val ∧ y.mem = x.mem ∧
      ∀ r : Fin 12, 1 ≤ r.val → r.val ≤ 5 → y.regs r = x.regs r := by
  obtain ⟨y, hy, hval, hmem⟩ := loadCoefficient_execBounded (dst := result) row i hi hrowFit hrowBelow hrow
  have hKeep : ∀ r : Fin 12, 1 ≤ r.val → r.val ≤ 5 → maskedTableUnitCode.Preserves r := by decide
  exact ⟨y, hy, hval, hmem, fun r hlo hhi => hy.regs_eq (hKeep r hlo hhi)⟩

section Frozen

variable {DB Alphabet X I O : Type} [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
  {D w e k N : ℕ} {U : Finset (Finset (Fin w))}

/-- Exact parent selector coefficients for one padded table coordinate, ordered by the
same masked coordinates as the packed query. -/
noncomputable def maskedTableCoefficientRow
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet) (κ : I)
    (position : MaskCoordinate X e k ≃ Fin N) (c : TableCoordinate Alphabet U) : Bits N :=
  fun t => cubeCoeff (fun x => selectorVector (padSelectors hD diamond (task.selectors x κ)) c)
    (position.symm t).val

/-- Changing to the colex coordinates gives the ordinary dot product of the
coefficient row with the query string. -/
theorem maskedTable_eq_coefficient_dot
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet) (κ : I)
    (position : MaskCoordinate X e k ≃ Fin N) (c : TableCoordinate Alphabet U) (query : Bits N) :
    task.maskedTable hD diamond U κ (fun s => query (position s)) c =
      ∑ t : Fin N, query t * maskedTableCoefficientRow task hD diamond κ position c t := by
  classical
  unfold PolynomialSelectorTask.maskedTable
  symm
  let f (s : MaskCoordinate X e k) :=
    query (position s) *
      cubeCoeff (fun x => selectorVector (padSelectors hD diamond (task.selectors x κ)) c) s.val
  simpa only [f, Equiv.apply_symm_apply, maskedTableCoefficientRow] using position.symm.sum_comp f

/-- The scan returns the frozen masked table bit for the coordinate whose exact
coefficient row is supplied. The packed query and the coefficient row can share memory. -/
theorem masked_table_oracle_execBounded {W L : ℕ} {x : Data 12}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet) (κ : I)
    (position : MaskCoordinate X e k ≃ Fin N) (c : TableCoordinate Alphabet U) (query : Bits N)
    (hW : 0 < W) (hlen : x.regs 3 = N)
    (hrowFit : Fits W (x.regs 1 + N)) (hrowBelow : x.regs 1 + N ≤ L)
    (hqueryFit : Fits W (x.regs 2 + (pack W query).length))
    (hqueryBelow : x.regs 2 + (pack W query).length ≤ L)
    (hrow : BitsAt (x.regs 1) x.mem (maskedTableCoefficientRow task hD diamond κ position c))
    (hpacked : Block.HoldsList (x.regs 2) (pack W query) x.mem) :
    ∃ y, ExecBounded W L maskedTableDotCode x y (15 * N + 5) ∧
      y.regs 0 = (task.maskedTable hD diamond U κ (fun s => query (position s)) c).val ∧ y.mem = x.mem ∧
      ∀ r : Fin 12, 1 ≤ r.val → r.val ≤ 4 → y.regs r = x.regs r := by
  rw [maskedTable_eq_coefficient_dot task hD diamond κ position c query]
  exact masked_table_dot_execBounded query _ hW hlen hrowFit hrowBelow hqueryFit hqueryBelow hrow hpacked

/-- At a unit target, exactly one ordered coefficient contributes. -/
theorem maskedTable_unit_eq_coefficient
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet) (κ : I)
    (position : MaskCoordinate X e k ≃ Fin N) (c : TableCoordinate Alphabet U) (i : Fin N) :
    task.maskedTable hD diamond U κ (Pi.single (position.symm i) 1) c =
      maskedTableCoefficientRow task hD diamond κ position c i := by
  classical
  unfold PolynomialSelectorTask.maskedTable
  rw [sum_eq_single (position.symm i)]
  · simp [maskedTableCoefficientRow]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, zero_mul]
  · simp

/-- The bounded unit-target oracle needs only the chosen row word and no packed query. -/
theorem masked_table_unit_oracle_execBounded {W L : ℕ} {x : Data 12}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ w) (diamond : Alphabet) (κ : I)
    (position : MaskCoordinate X e k ≃ Fin N) (c : TableCoordinate Alphabet U) (i : Fin N)
    (hi : x.regs 5 = i.val) (hrowFit : Fits W (x.regs 1 + N)) (hrowBelow : x.regs 1 + N ≤ L)
    (hrow : BitsAt (x.regs 1) x.mem (maskedTableCoefficientRow task hD diamond κ position c)) :
    ∃ y, ExecBounded W L maskedTableUnitCode x y 2 ∧
      y.regs 0 = (task.maskedTable hD diamond U κ (Pi.single (position.symm i) 1) c).val ∧ y.mem = x.mem ∧
      ∀ r : Fin 12, 1 ≤ r.val → r.val ≤ 5 → y.regs r = x.regs r := by
  rw [maskedTable_unit_eq_coefficient task hD diamond κ position c i]
  exact masked_table_unit_execBounded _ i hi hrowFit hrowBelow hrow

end Frozen

end DesignPIR.Lib.SummariesAlt
