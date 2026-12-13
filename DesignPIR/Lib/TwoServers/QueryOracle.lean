import DesignPIR.Lib.TwoServers.AnswerCoordinate
import DesignPIR.Lib.TwoServers.SharedCode
import DesignPIR.Lib.SummariesAlt.EntryInterpreterBounded
import DesignPIR.Lib.RamKit.PackedLayout
import DesignPIR.Lib.RamKit.FieldOps

/-! # Read a top-stage entry from the packed query -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM Finset RamKit SummariesAlt

/-- The entry interpreter supplies a mask in register 2 and reads the stage word in register 5. -/
def queryOracleSlots : EntryOracleRegs 32 := ⟨2, 5⟩

private def queryOracleBank (i : Fin 24) : Fin 32 :=
  ⟨7 + i.val, by have := i.isLt; omega⟩

private theorem query_oracle_bank_injective : Function.Injective queryOracleBank := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 7 + i.val = 7 + j.val at he
  omega

private def queryOracleSetup : Code Basis.standard 32 :=
  .seq (.op (.copy 7 0)) <|
  .seq (.op (.const 8 1)) <|
  .seq (.op (.bin .sub 8 0 8)) <|
  .seq (.op (.const 9 1)) <|
  .seq (.op (.bin .shiftLeft 8 9 8)) <|
  .seq (.op (.bin .sub 9 8 9)) <|
  .seq (.op (.bin .add 8 8 9)) <|
  .seq (.op (.copy 9 2)) <|
  .op (.copy 10 3)

private def queryCoordinateSetup : Code Basis.standard 32 :=
  .seq (.op (.copy 8 1)) (.op (.copy 10 12))

private def queryOracleRead : Code Basis.standard 32 :=
  readBitCode 5 4 11 6 7 8

/-- The fixed query oracle reads width, cap, subset mask, root record and query base in
registers 0–4. The packed query bit is the stage word returned in register 5.
Register 31 is reserved for a caller value. -/
def queryOracleCode : Code Basis.standard 32 :=
  .seq queryOracleSetup <|
  .seq (sharedCode.rename queryOracleBank) <|
  .branch (.lt 1 16) (.op (.const 5 0))
    (.seq queryCoordinateSetup (.seq (answerCoordinateCode.rename queryOracleBank) queryOracleRead))

/-- Bound for one entry-oracle evaluation, including projection, ranking and packed read. -/
def queryOracleCost (width cap : ℕ) : ℕ :=
  width * (6 * cap + 14) + 16 * width + 9 * cap + 57

private theorem query_oracle_setup_exec {W w : ℕ} (x : Data 32) (hw : x.regs 0 = w)
    (hwpos : 0 < w) (hwidth : w ≤ W) :
    ∃ y, ExecWithin W queryOracleSetup x y 9 ∧
      y.regs 7 = w ∧ y.regs 8 = 2 ^ w - 1 ∧ y.regs 9 = x.regs 2 ∧
      y.regs 10 = x.regs 3 ∧ y.mem = x.mem := by
  let top := 2 ^ (w - 1)
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hcounter : Fits W w := hwidth.trans_lt Nat.lt_two_pow_self
  have hpred : Fits W (w - 1) := hcounter.of_le (Nat.sub_le _ _)
  have ht : Fits W top := Nat.pow_lt_pow_right (by decide) (show w - 1 < W by omega)
  have ht' : Fits W (top - 1) := ht.of_le (Nat.sub_le _ _)
  have hmask : Fits W (2 ^ w - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right two_pos hwidth)
  have hshift : 1 <<< (w - 1) = top := by rw [Nat.shiftLeft_eq, one_mul]
  have he : top + (top - 1) = 2 ^ w - 1 := by
    have ht0 : 0 < top := Nat.two_pow_pos _
    have hp : 2 ^ w = top * 2 := by
      change 2 ^ w = 2 ^ (w - 1) * 2
      rw [← pow_succ, Nat.sub_add_cancel hwpos]
    omega
  let y := (((x.set 7 w).set 8 (2 ^ w - 1)).set 9 (x.regs 2)).set 10 (x.regs 3)
  refine ⟨y, ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold queryOracleSetup
  wram_exec [hw, h1, hpred, ht, ht', hmask, hshift, he]
  ext r
  · fin_cases r <;> rfl
  · rfl

private theorem entry_mask_positions {J : ℕ} (u : Finset (Fin (lagrangeWidth J))) :
    IsPositionMask (entryMask u) u := by
  let positions := u.sort.map Fin.val
  have hmask : entryMask u = Summaries.positionMask positions := by
    simp only [entryMask, Summaries.positionMask, positions, List.foldl_map]
  rw [hmask]
  apply is_position_mask_of_list
  intro p
  simp only [positions, List.mem_map, mem_sort]
  exact ⟨fun ⟨r, hr, he⟩ => (Fin.ext he : r = p) ▸ hr, fun hp => ⟨p, hp, rfl⟩⟩

private theorem query_oracle_bin {W L : ℕ} {x : Data 32}
    {op : BinOp} {d a b : Fin 32} {v : ℕ}
    (he : op.eval (x.regs a) (x.regs b) = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin op d a b)) x (x.set d v) 1 := by
  have h := ExecBounded.bin (L := L) (d := d) (f := op) (i := a) (j := b) (he.symm ▸ hf)
  rw [he] at h
  exact h

private theorem query_oracle_read_execBounded {W L : ℕ} {x : Data 32}
    (hW : 0 < W) (hi : Fits W (x.regs 11))
    (ha : Fits W (x.regs 4 + x.regs 11 / W))
    (hm : Fits W (x.mem (x.regs 4 + x.regs 11 / W)))
    (hbelow : x.regs 4 + x.regs 11 / W < L) :
    ∃ y, ExecBounded W L queryOracleRead x y 8 ∧
      y.regs 5 = readBit W (x.regs 4) (x.regs 11) x.mem ∧ y.mem = x.mem := by
  let addr := x.regs 4 + x.regs 11 / W
  let word := x.mem addr
  let offset := x.regs 11 % W
  let a := x.set 6 W
  let b := a.set 7 (x.regs 11 / W)
  let c := b.set 8 offset
  let d := c.set 7 addr
  let e := d.set 5 word
  let f := e.set 5 (word >>> offset)
  let g := f.set 6 1
  let y := g.set 5 ((word >>> offset) &&& 1)
  have h₁ : ExecBounded W L (.op (.width 6)) x a 1 := ExecBounded.width
  have h₂ : ExecBounded W L (.op (.bin .div 7 11 6)) a b 1 :=
    query_oracle_bin (by wram_simp [a]) (hi.of_le (Nat.div_le_self _ _))
  have h₃ : ExecBounded W L (.op (.bin .mod 8 11 6)) b c 1 :=
    query_oracle_bin (by wram_simp [b, a, offset]) (hi.of_le (Nat.mod_le _ _))
  have h₄ : ExecBounded W L (.op (.bin .add 7 4 7)) c d 1 :=
    query_oracle_bin (by wram_simp [c, b, a, addr]) ha
  have h₅ : ExecBounded (B := Basis.standard) W L (.op (.load 5 7)) d e 1 := by
    have h : d.regs 7 < L := by rw [Data.set_regs_self]; exact hbelow
    simpa only [e, d, c, b, a, word, Data.set_regs_self, Data.set_mem] using
      (ExecBounded.load (w := W) h (d := 5))
  have h₆ : ExecBounded W L (.op (.bin .shiftRight 5 5 8)) e f 1 :=
    query_oracle_bin (by wram_simp [e, d, c]) (hm.of_le (Nat.shiftRight_le _ _))
  have h₇ : ExecBounded (B := Basis.standard) W L (.op (.const 6 1)) f g 1 :=
    ExecBounded.const (fits_one hW.ne')
  have h₈ : ExecBounded W L (.op (.bin .and 5 5 6)) g y 1 :=
    query_oracle_bin (by wram_simp [g, f]) ((fits_one hW.ne').of_le
      (Nat.le_of_lt_succ (read_bit_lt W (x.regs 4) (x.regs 11) x.mem)))
  have hCode : queryOracleRead = (.seq (.op (.width 6)) <|
      .seq (.op (.bin .div 7 11 6)) <| .seq (.op (.bin .mod 8 11 6)) <|
      .seq (.op (.bin .add 7 4 7)) <| .seq (.op (.load 5 7)) <|
      .seq (.op (.bin .shiftRight 5 5 8)) <| .seq (.op (.const 6 1)) (.op (.bin .and 5 5 6))) := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 2 3)) <| .seq (.op (.bin .mod 5 2 3)) <|
      .seq (.op (.bin .add 4 1 4)) <| .seq (.op (.load 0 4)) <|
      .seq (.op (.bin .shiftRight 0 0 5)) <| .seq (.op (.const 3 1)) (.op (.bin .and 0 0 3))).rename
        (![5, 4, 11, 6, 7, 8] : Fin 6 → Fin 32) = _
    simp only [Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  rw [hCode]
  exact ⟨y, h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq h₈)))))),
    Data.set_regs_self .., rfl⟩

/-- A call implements the frozen query entry on its capped dictionary. The fixed register
inputs and caller's register 31 survive the call. The packed query lies below the
exclusive address frontier and is read only. -/
theorem query_oracle_code_execBounded {W L J : ℕ} (x : Data 32)
    (u : Finset (Fin (lagrangeWidth J)))
    (z : Bits (lagrangeWidth J)) (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hw : x.regs 0 = lagrangeWidth J) (hk : x.regs 1 = lagrangeQueryCap J)
    (hmask : x.regs 2 = entryMask u) (hz : x.regs 3 = (TwoBuild.bitCode z).val)
    (hW : lagrangeWidth J ≤ W) (hmaskFit : Fits W (x.regs 2))
    (hcapFit : Fits W (lagrangeQueryCap J))
    (htableFit : Fits W (2 * (lagrangeWidth J + 1) *
      TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J)))
    (hpack : Block.HoldsList (x.regs 4) (WordRAM.pack W q) x.mem)
    (haddress : Fits W (x.regs 4 + (WordRAM.pack W q).length))
    (hbelow : x.regs 4 + (WordRAM.pack W q).length ≤ L) :
    ∃ y, ExecBounded W L queryOracleCode x y (queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J)) ∧
      y.regs 5 = stageWord J (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z) u) ∧
      y.mem = x.mem ∧ (∀ i : Fin 32, i.val < 5 → y.regs i = x.regs i) ∧ y.regs 31 = x.regs 31 := by
  let w := lagrangeWidth J
  let k := lagrangeQueryCap J
  have hwpos : 0 < w := by
    unfold w lagrangeWidth
    have h := Nat.one_lt_two_pow (n := J + 1) (by omega)
    omega
  have hWpos : 0 < W := hwpos.trans_le hW
  have h1 : Fits W 1 := Nat.one_lt_two_pow hWpos.ne'
  have hwFit : Fits W w := hW.trans_lt Nat.lt_two_pow_self
  have hfullFit : Fits W (2 ^ w - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right two_pos hW)
  have hrootFit : Fits W (x.regs 3) := hz ▸ (TwoBuild.bitCode z).isLt.trans_le
    (Nat.pow_le_pow_right two_pos hW)
  have hmaskBits : IsPositionMask (x.regs 2) u := hmask ▸ entry_mask_positions u
  obtain ⟨a, ha, ha7, ha8, ha9, ha10, ham⟩ := query_oracle_setup_exec x hw hwpos hW
  have haB : ExecBounded W L queryOracleSetup x a 9 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha
  have hshared := shared_code_exec_with_count (a.comap queryOracleBank) (w := w) ha7 hW hwFit h1
    (ha8 ▸ hfullFit) (ha9 ▸ hmaskFit) (ha10 ▸ hrootFit)
  obtain ⟨b, hb, ⟨_, hprojected, _, hbm, _, hcount⟩, _⟩ :=
    ExecWithin.rename_post query_oracle_bank_injective hshared
  have hbB : ExecBounded W L (sharedCode.rename queryOracleBank) a b (16 * w + 13) :=
    ExecBounded.of_execWithin_regOnly (by decide) hb
  have hb12 : b.regs 12 = (TwoBuild.wordCode TwoBuild.binaryLetter u (fun p => z p)).val := by
    change b.regs 12 = projectedSharedWord (a.regs 8) (a.regs 9) (a.regs 10) w at hprojected
    rw [hprojected, ha8, ha9, ha10, hz]
    exact projected_shared_word_of_ambient_word hmaskBits z
  have hb7 : b.regs 7 = w := by
    exact ((hb.regs_eq (by decide)).trans ha7)
  have hb9 : b.regs 9 = x.regs 2 := (hb.regs_eq (by decide)).trans ha9
  have hb1 : b.regs 1 = k := (hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hk)
  have hcount' : b.regs 16 = u.card := by
    change b.regs 16 = sharedPrefixCount (a.regs 9) w at hcount
    rw [hcount, ha9]
    exact shared_prefix_count_eq_card_of_mask hmaskBits
  have htest : (Cond.lt 1 16).Holds b ↔ k < u.card := by
    rw [Cond.holds_lt, hb1, hcount']
  have hbranch : ∃ y, ExecBounded W L
      (.branch (.lt 1 16) (.op (.const 5 0))
        (.seq queryCoordinateSetup (.seq (answerCoordinateCode.rename queryOracleBank) queryOracleRead)))
      b y (w * (6 * k + 14) + 9 * k + 35) ∧
      y.regs 5 = stageWord J (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z) u) ∧
      y.mem = x.mem := by
    by_cases hu : u.card ≤ k
    · have hn : ¬(Cond.lt 1 16).Holds b := fun h => (htest.mp h).not_ge hu
      have hu' : u ∈ lagrangeQueryDictionary J := mem_filter.mpr ⟨mem_univ _, hu⟩
      let c : TwoBuild.QueryCoord J := ⟨⟨u, hu'⟩, fun p => z p⟩
      let idx := TwoBuild.queryCoord J c
      let d := (b.set 8 k).set 10 (TwoBuild.wordCode TwoBuild.binaryLetter u (fun p => z p)).val
      have hd : ExecWithin W queryCoordinateSetup b d 2 := by
        unfold queryCoordinateSetup
        wram_exec [hb1, hb12]
      have hdB : ExecBounded W L queryCoordinateSetup b d 2 :=
        ExecBounded.of_execWithin_regOnly (by decide) hd
      have hcoord := answer_coordinate_code_exec (d.comap queryOracleBank) c
        (w := w) (k := k) hb7 rfl rfl (fun p => hb9 ▸ hmaskBits p) hcapFit (hb9 ▸ hmaskFit) htableFit
      obtain ⟨e, he, ⟨heindex, hem, _, _, _, _⟩, _⟩ :=
        ExecWithin.rename_post query_oracle_bank_injective hcoord
      have heB := ExecBounded.of_execWithin_regOnly (L := L)
        (show IsRegOnlyCode (answerCoordinateCode.rename queryOracleBank) from by decide) he
      have he11 : e.regs 11 = idx.val := heindex
      have he4 : e.regs 4 = x.regs 4 := (he.regs_eq (by decide)).trans ((hd.regs_eq (by decide)).trans
        ((hb.regs_eq (by decide)).trans (ha.regs_eq (by decide))))
      have hemx : e.mem = x.mem := hem.trans (hbm.trans ham)
      have hifit : Fits W idx.val := htableFit.of_le (by
        have hi := idx.isLt
        change idx.val < Fintype.card (TableCoordinate F2 (cappedDictionary (X := Fin w) k)) at hi
        rw [TwoClient.card_table_coordinate] at hi
        exact hi.le.trans (Nat.le_mul_of_pos_left _ (by omega)))
      have hpack' : Block.HoldsList (e.regs 4) (WordRAM.pack W q) e.mem := by rwa [he4, hemx]
      have haddr' : Fits W (e.regs 4 + idx.val / W) := by
        rw [he4]
        exact haddress.of_le (Nat.add_le_add_left (div_lt_pack_length hWpos q idx).le _)
      have hbIndex := div_lt_pack_length hWpos q idx
      have heLower : e.regs 4 + e.regs 11 / W < L := by
        rw [he4, he11]
        exact (Nat.add_lt_add_left hbIndex _).trans_le hbelow
      have hWord : Fits W (e.mem (e.regs 4 + e.regs 11 / W)) := by
        rw [he11, hpack'.get _ hbIndex]
        exact pack_fits q (List.getElem_mem _)
      obtain ⟨y, hy, hybit, hym⟩ := query_oracle_read_execBounded hWpos
        (he11 ▸ hifit) (he11 ▸ haddr') hWord heLower
      refine ⟨y, (ExecBounded.branch_neg hn (hdB.seq (heB.seq hy))).mono (by omega),
        ?_, hym.trans hemx⟩
      unfold EntryVector.ofBinary
      rw [stage_word_algebra_map_bit, tableRead, dite_eq_left hu']
      exact hybit.trans (by rw [he11]; exact read_bit_of_pack hWpos hpack' idx)
    · have hp : (Cond.lt 1 16).Holds b := htest.mpr (Nat.lt_of_not_ge hu)
      have hu' : u ∉ lagrangeQueryDictionary J := fun h => hu (mem_filter.mp h).2
      have hzero : Fits W 0 := h1.of_le (by decide)
      have hc : ExecBounded (B := Basis.standard) W L (.op (.const 5 0)) b (b.set 5 0) 1 :=
        ExecBounded.const hzero
      refine ⟨b.set 5 0, (ExecBounded.branch_pos hp hc).mono (by omega), ?_, hbm.trans ham⟩
      unfold EntryVector.ofBinary
      rw [tableRead, dite_eq_right hu', map_zero, stage_word_zero]
      rfl
  obtain ⟨y, hy, hyval, hym⟩ := hbranch
  have hrun : ExecBounded W L queryOracleCode x y (queryOracleCost w k) :=
    (haB.seq (hbB.seq hy)).mono (by unfold queryOracleCost; omega)
  refine ⟨y, hrun, hyval, hym, ?_, hrun.regs_eq (by decide)⟩
  intro i hi
  fin_cases i <;> first | exact hrun.regs_eq (by decide) | contradiction

/-- A call implements the frozen query entry on its capped dictionary. The fixed register
inputs and caller's register 31 survive the call, and the query memory is read only. -/
theorem query_oracle_code_exec {W J : ℕ} (x : Data 32)
    (u : Finset (Fin (lagrangeWidth J)))
    (z : Bits (lagrangeWidth J)) (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hw : x.regs 0 = lagrangeWidth J) (hk : x.regs 1 = lagrangeQueryCap J)
    (hmask : x.regs 2 = entryMask u) (hz : x.regs 3 = (TwoBuild.bitCode z).val)
    (hW : lagrangeWidth J ≤ W) (hmaskFit : Fits W (x.regs 2))
    (hcapFit : Fits W (lagrangeQueryCap J))
    (htableFit : Fits W (2 * (lagrangeWidth J + 1) *
      TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J)))
    (hpack : Block.HoldsList (x.regs 4) (WordRAM.pack W q) x.mem)
    (haddress : Fits W (x.regs 4 + (WordRAM.pack W q).length)) :
    ∃ y, ExecWithin W queryOracleCode x y (queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J)) ∧
      y.regs 5 = stageWord J (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z) u) ∧
      y.mem = x.mem ∧ (∀ i : Fin 32, i.val < 5 → y.regs i = x.regs i) ∧ y.regs 31 = x.regs 31 := by
  obtain ⟨y, hy, hyValue, hyMem, hyRegs, hySaved⟩ :=
    query_oracle_code_execBounded x u z q hw hk hmask hz hW hmaskFit hcapFit htableFit hpack haddress le_rfl
  exact ⟨y, hy.toExecWithin, hyValue, hyMem, hyRegs, hySaved⟩

/-- Every interpreter entry mask fits as long as the ambient root positions fit in a word. -/
theorem entry_mask_fits {W J : ℕ} (hW : lagrangeWidth J ≤ W)
    (u : Finset (Fin (lagrangeWidth J))) : Fits W (entryMask u) := by
  have h (positions : List (Fin (lagrangeWidth J))) (acc : ℕ) (ha : Fits W acc) :
      Fits W (positions.foldl (fun mask i => mask ||| (1 <<< i.val)) acc) := by
    induction positions generalizing acc with
    | nil => exact ha
    | cons p rest ih =>
      rw [List.foldl_cons]
      apply ih
      apply Nat.or_lt_two_pow ha
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) (p.isLt.trans_le hW)
  exact h u.sort 0 (Nat.two_pow_pos W)

/-- The caller's fixed record and packed-query data during the entry interpreter's stack stores. -/
structure QueryOracleState (W J base saved : ℕ) (z : Bits (lagrangeWidth J))
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) (x : Data 32) : Prop where
  width : x.regs 0 = lagrangeWidth J
  cap : x.regs 1 = lagrangeQueryCap J
  recordWord : x.regs 3 = (TwoBuild.bitCode z).val
  queryBase : x.regs 4 = base
  packed : Block.HoldsList base (WordRAM.pack W q) x.mem
  caller : x.regs 31 = saved

/-- Package the packed oracle for a stack interpreter. Its stack may be placed anywhere disjoint
from the query words. It accesses only the fitting packed query interval below the supplied frontier
and preserves all memory, including the interpreter stack. -/
theorem query_oracle_specBounded {W L J cap base saved oracleBase oracleWords stack stackWords : ℕ}
    (z : Bits (lagrangeWidth J)) (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hW : lagrangeWidth J ≤ W) (hcapFit : Fits W (lagrangeQueryCap J))
    (htableFit : Fits W (2 * (lagrangeWidth J + 1) *
      TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J)))
    (haddress : Fits W (base + (WordRAM.pack W q).length))
    (hbelow : base + (WordRAM.pack W q).length ≤ L)
    (hsep : Tables.DisjointWords base (WordRAM.pack W q).length stack stackWords) :
    EntryOracleSpecBounded W L cap (queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J))
      oracleBase oracleWords stack stackWords queryOracleCode queryOracleSlots
      (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z))
      (QueryOracleState W J base saved z q) := by
  constructor
  · intro x u h _
    let a := x.set queryOracleSlots.mask (entryMask u)
    have ha4 : a.regs 4 = base := h.queryBase
    have hp : Block.HoldsList (a.regs 4) (WordRAM.pack W q) a.mem := by
      rw [ha4]
      exact h.packed
    obtain ⟨y, hy, hv, hm, hregs, h31⟩ :=
      query_oracle_code_execBounded (L := L) a u z q h.width h.cap rfl h.recordWord hW
        (entry_mask_fits hW u) hcapFit htableFit hp (by rwa [ha4]) (by rwa [ha4])
    refine ⟨y, hy, hv, ⟨(hregs 0 (by decide)).trans h.width, (hregs 1 (by decide)).trans h.cap,
      (hregs 3 (by decide)).trans h.recordWord, (hregs 4 (by decide)).trans h.queryBase,
      ?_, h31.trans h.caller⟩, fun p _ => congrFun hm p⟩
    rw [hm]
    exact h.packed
  · intro x p v hx hstart hend _
    refine ⟨hx.width, hx.cap, hx.recordWord, hx.queryBase, hx.packed.frame ?_, hx.caller⟩
    intro a ha henda
    apply Data.write_mem_of_ne
    unfold Tables.DisjointWords at hsep
    omega

/-- Package the packed oracle for a stack interpreter. Its stack may be placed anywhere disjoint
from the query words. The oracle itself preserves all memory, including the interpreter stack. -/
theorem query_oracle_spec {W J cap base saved oracleBase oracleWords stack stackWords : ℕ}
    (z : Bits (lagrangeWidth J)) (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hW : lagrangeWidth J ≤ W) (hcapFit : Fits W (lagrangeQueryCap J))
    (htableFit : Fits W (2 * (lagrangeWidth J + 1) *
      TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J)))
    (haddress : Fits W (base + (WordRAM.pack W q).length))
    (hsep : Tables.DisjointWords base (WordRAM.pack W q).length stack stackWords) :
    EntryOracleSpec W cap (queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J))
      oracleBase oracleWords stack stackWords queryOracleCode queryOracleSlots
      (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z))
      (QueryOracleState W J base saved z q) := by
  have hbounded := query_oracle_specBounded (cap := cap) (saved := saved)
    (oracleBase := oracleBase) (oracleWords := oracleWords)
    z q hW hcapFit htableFit haddress le_rfl hsep
  refine ⟨?_, hbounded.store⟩
  intro x u hx hu
  obtain ⟨y, hy, hpost⟩ := hbounded.exec x u hx hu
  exact ⟨y, hy.toExecWithin, hpost⟩

end DesignPIR.Lib.TwoServers
