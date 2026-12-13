import DesignPIR.Lib.Summaries.LoweringRowsModel
import DesignPIR.Lib.Summaries.StoreRegisters

/-! Run and store all scheduled lowering rows of a stage label. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

def loweringRowsBank : Fin 32 → Fin 40 := Fin.castLE (by decide)
theorem loweringRowsBank_inj : loweringRowsBank.Injective := by decide

def loweringRowsPrepare : Code Basis.standard 40 :=
  .seq (.op (.copy 17 35)) <|
  .seq (.op (.copy 18 36)) <|
  .seq (.op (.copy 19 37)) <|
  .seq (.op (Op.bin .sub 6 5 35)) <|
  .seq (.op (Op.bin .mul 6 6 38)) <|
  .op (Op.bin .add 6 6 35)

def loweringRowsFinish : Code Basis.standard 40 :=
  .seq (.op (Op.bin .and 34 34 0)) <|
  .seq (.op (.copy 3 1)) <|
  .seq (.op (Op.bin .add 33 33 35)) <|
  .op (Op.bin .sub 5 5 35)

def loweringRowsStores : List (Fin 40) := [4, 3, 1, 2, 9]

def loweringRowsBody : Code Basis.standard 40 :=
  .seq loweringRowsPrepare <|
  .seq (readLoweringCode.rename loweringRowsBank) <|
  .seq (storeRegistersCode 39 35 loweringRowsStores) loweringRowsFinish

def loweringRowsInit : Code Basis.standard 40 :=
  .seq (.op (.const 33 0)) <|
  .seq (.op (.const 34 1)) <|
  .op (.const 35 1)

/-- The initial answer mask, scheduled size, and ambient width are in registers
`3`, `5` and `16`. The read-only packed base and bit cursor are `30` and `31`.
Inputs `32`, `36`, `37` and `38` are the preceding stage, indicator width,
index width, and interpolation node count multiplier. Register `39` points to
the first lowering workspace word. The routine emits validity (`34`) and the final
answer mask (`3`), and advances both cursors. -/
def readLoweringRowsCode : Code Basis.standard 40 :=
  .seq loweringRowsInit (.loop (.lt 33 32) loweringRowsBody)

private theorem loweringRowsPrepare_exec {W j : ℕ} (x : Data 40)
    (hone : x.regs 35 = 1) (hsmall : x.regs 36 = 2 * j + 1) (hindex : x.regs 37 = 2 * j + 3)
    (hfactor : x.regs 38 = 2 ^ (j + 1) + 1) (hindexFit : 2 * j + 3 < W)
    (hsize : x.regs 5 ≤ 2 * (j + 1) - 1) :
    ∃ y, Exec W loweringRowsPrepare x y 6 ∧ y.regs 17 = 1 ∧
      y.regs 18 = 2 * j + 1 ∧ y.regs 19 = 2 * j + 3 ∧
      y.regs 6 = loweringNodeCount (j + 1) (x.regs 5) ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 6 → y.regs i = x.regs i := by
  have hnode := loweringNodeCount_le (j + 1) (x.regs 5) hsize
  have hfinal : Fits W (1 + (2 ^ (j + 1) + 1) * (x.regs 5 - 1)) := by
    exact hnode.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmul : Fits W ((x.regs 5 - 1) * (2 ^ (j + 1) + 1)) := by
    rw [Nat.mul_comm]
    exact hfinal.of_le (by omega)
  have hsub : Fits W (x.regs 5 - 1) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hadd : Fits W ((x.regs 5 - 1) * (2 ^ (j + 1) + 1) + 1) := by
    simpa only [Nat.mul_comm, Nat.add_comm] using hfinal
  unfold loweringRowsPrepare
  wram_exec [hone, hsmall, hindex, hfactor, hsub, hmul, hadd]
  wram_simp [hone, hsmall, hindex, loweringNodeCount, Nat.mul_comm, Nat.add_comm]
  intro i h17 h18 h19 h6
  simp [Data.set_regs, h17, h18, h19, h6]

private theorem loweringRowsFinish_exec {W : ℕ} (x : Data 40)
    (hW : 0 < W) (hone : x.regs 35 = 1) (hnext : Fits W (x.regs 33 + 1))
    (hsize : Fits W (x.regs 5)) (oldValid newValid : Bool)
    (hold : x.regs 34 = oldValid.toNat) (hnew : x.regs 0 = newValid.toNat) :
    ∃ y, Exec W loweringRowsFinish x y 4 ∧
      y.regs 34 = (oldValid && newValid).toNat ∧ y.regs 3 = x.regs 1 ∧
      y.regs 33 = x.regs 33 + 1 ∧ y.regs 5 = x.regs 5 - 1 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 34 → i ≠ 3 → i ≠ 33 → i ≠ 5 → y.regs i = x.regs i := by
  have hand : x.regs 34 &&& x.regs 0 = (oldValid && newValid).toNat := by
    rw [hold, hnew]
    cases oldValid <;> cases newValid <;> rfl
  have hflag : Fits W (x.regs 34 &&& x.regs 0) := by
    rw [hand]
    have honeFit : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hW)
    exact honeFit.of_le (by cases oldValid <;> cases newValid <;> decide)
  have hsub : Fits W (x.regs 5 - 1) := hsize.of_le (Nat.sub_le _ _)
  unfold loweringRowsFinish
  wram_exec [hflag, hone, hnext, hsub]
  wram_simp [hand]
  intro i h34 h3 h33 h5
  simp [Data.set_regs, h34, h3, h33, h5]

private theorem loweringRowsInit_exec {W : ℕ} (hW : 0 < W) (x : Data 40) :
    ∃ y, Exec W loweringRowsInit x y 3 ∧
      y.regs 33 = 0 ∧ y.regs 34 = 1 ∧ y.regs 35 = 1 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 33 → i ≠ 34 → i ≠ 35 → y.regs i = x.regs i := by
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hone : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hW)
  unfold loweringRowsInit
  wram_exec [hzero, hone]
  wram_simp
  intro i h33 h34 h35
  simp [Data.set_regs, h33, h34, h35]

/-- Inputs for the bounded scan of one stage's lowering rows. The output workspace
does not overlap the words that contain the packed lowering fields. -/
structure LoweringRowsInput (W j : ℕ) (x : Data 40) : Prop where
  index_width : 2 * j + 3 < W
  stage_width : lagrangeWidth (j + 1) ≤ W
  stage_reg : x.regs 32 = j
  ambient_reg : x.regs 16 = lagrangeWidth (j + 1)
  size_reg : x.regs 5 = 2 * (j + 1) - 1
  small_reg : x.regs 36 = 2 * j + 1
  index_reg : x.regs 37 = 2 * j + 3
  factor_reg : x.regs 38 = 2 ^ (j + 1) + 1
  current_fits : x.regs 3 < 2 ^ lagrangeWidth (j + 1)
  end_bits_fit : Fits W (x.regs 31 + j * (6 * (j + 1)))
  end_words_fit : Fits W (x.regs 39 + 5 * j)
  input_fits : ∀ i < j * (6 * (j + 1)),
    Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧ Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))
  input_disjoint : ∀ i < j * (6 * (j + 1)),
    x.regs 30 + (x.regs 31 + i) / W < x.regs 39 ∨
      x.regs 39 + 5 * j ≤ x.regs 30 + (x.regs 31 + i) / W

private def loweringPrefix (W j : ℕ) (x : Data 40) (i : ℕ) : Option (List DecodedLowering × ℕ) :=
  decodeLoweringRows (fun p c => readField W (x.regs 30) p c x.mem) j (x.regs 31) 0 i (x.regs 3)

private structure LoweringRowsInvariant (W j : ℕ) (x : Data 40) (i : ℕ) (y : Data 40) : Prop where
  step : y.regs 33 = i
  stage : y.regs 32 = j
  ambient : y.regs 16 = lagrangeWidth (j + 1)
  size : y.regs 5 = 2 * (j + 1) - 1 - i
  small : y.regs 36 = 2 * j + 1
  index : y.regs 37 = 2 * j + 3
  factor : y.regs 38 = 2 ^ (j + 1) + 1
  one : y.regs 35 = 1
  base : y.regs 30 = x.regs 30
  cursor : y.regs 31 = x.regs 31 + i * (6 * (j + 1))
  output : y.regs 39 = x.regs 39 + 5 * i
  current : y.regs 3 < 2 ^ lagrangeWidth (j + 1)
  valid : y.regs 34 = (loweringPrefix W j x i).isSome.toNat
  rows : ∀ rows answer, loweringPrefix W j x i = some (rows, answer) →
    y.regs 3 = answer ∧ Block.HoldsList (x.regs 39) (rows.flatMap DecodedLowering.words) y.mem
  outside : ∀ a, a < x.regs 39 ∨ x.regs 39 + 5 * i ≤ a → y.mem a = x.mem a

private theorem length_loweringWords (rows : List DecodedLowering) :
    (rows.flatMap DecodedLowering.words).length = 5 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm]

private theorem loweringRowsBody_exec {W j i : ℕ} {x : Data 40}
    (call : LoweringRowsInput W j x) (a : Data 40) (ha : LoweringRowsInvariant W j x i a)
    (hi : i < j) :
    ∃ y, ExecWithin W loweringRowsBody a y (84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 80) ∧
      LoweringRowsInvariant W j x (i + 1) y := by
  let bits := 6 * (j + 1)
  let start := x.regs 31 + i * bits
  let addr := x.regs 39 + 5 * i
  let read := fun p c => readField W (x.regs 30) p c x.mem
  let localRow := decodeLoweringRow read j i start (a.regs 3)
  have hW : 0 < W := by have := call.index_width; omega
  have hnextBits : i * bits + bits ≤ j * bits := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
  have hnextCursor : Fits W (start + bits) :=
    call.end_bits_fit.of_le (show start + bits ≤ x.regs 31 + j * bits by dsimp [start]; omega)
  have hnextAddr : Fits W (addr + 5) := call.end_words_fit.of_le (by dsimp [addr]; omega)
  have hnextIndex : Fits W (i + 1) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos (by have := call.index_width; omega))
  have hslotSize : Fits W (2 * (j + 1) - 1 - i) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos (by have := call.index_width; omega))
  have hpacked q (hq : q < bits) :
      Fits W (x.regs 30 + (start + q) / W) ∧ Fits W (x.mem (x.regs 30 + (start + q) / W)) := by
    have hq' : i * bits + q < j * bits := by omega
    simpa only [start, Nat.add_assoc] using call.input_fits (i * bits + q) hq'
  obtain ⟨b, hb, hb17, hb18, hb19, hb6, hbm, hbf⟩ :=
    loweringRowsPrepare_exec a ha.one ha.small ha.index ha.factor call.index_width
      (by rw [ha.size]; exact Nat.sub_le _ _)
  have hb3 := hbf 3 (by decide) (by decide) (by decide) (by decide)
  have hb5 := (hbf 5 (by decide) (by decide) (by decide) (by decide)).trans ha.size
  rw [ha.size] at hb6
  have hb16 := (hbf 16 (by decide) (by decide) (by decide) (by decide)).trans ha.ambient
  have hb30 := (hbf 30 (by decide) (by decide) (by decide) (by decide)).trans ha.base
  have hb31 : b.regs 31 = start := (hbf 31 (by decide) (by decide) (by decide) (by decide)).trans ha.cursor
  have hreadEq (q : ℕ) (hq : q < bits) :
      b.mem (x.regs 30 + (start + q) / W) = x.mem (x.regs 30 + (start + q) / W) := by
    rw [hbm]
    apply ha.outside
    have hq' : i * bits + q < j * bits := by omega
    have h := call.input_disjoint (i * bits + q) hq'
    rw [← Nat.add_assoc] at h
    change x.regs 30 + (start + q) / W < x.regs 39 ∨
      x.regs 39 + 5 * j ≤ x.regs 30 + (start + q) / W at h
    exact h.imp id (fun h' => by omega)
  have hreadFit : ∀ q < bits, Fits W (b.regs 30 + (b.regs 31 + q) / W) ∧
      Fits W (b.mem (b.regs 30 + (b.regs 31 + q) / W)) := by
    intro q hq
    rw [hb30, hb31, hreadEq q hq]
    exact hpacked q hq
  have hcurrent : Fits W (b.regs 3) := by
    rw [hb3]
    exact ha.current.trans_le (Nat.pow_le_pow_right two_pos call.stage_width)
  obtain ⟨c, hc, hpost, hcf⟩ := ExecWithin.rename_post loweringRowsBank_inj
    (readLoweringCode_exec (j := j) (step := i) (b.comap loweringRowsBank)
      call.index_width.le call.stage_width hcurrent hb5 hb6 hb16 hb17 hb18 hb19
      (by change Fits W (b.regs 31 + bits); rwa [hb31]) hreadFit)
  obtain ⟨hc0, hcrow, hc3, hc5, _, hc16, hc4, hc9, hc30, hc31, hcm, hcFit⟩ := hpost
  change c.regs 0 = (decodeLoweringRow (fun p k => readField W (b.regs 30) p k b.mem)
    j i (b.regs 31) (b.regs 3)).isSome.toNat at hc0
  change ∀ row, decodeLoweringRow (fun p k => readField W (b.regs 30) p k b.mem)
    j i (b.regs 31) (b.regs 3) = some row → c.regs 1 = row.next ∧ c.regs 2 = row.subset at hcrow
  change c.regs 4 = readField W (b.regs 30) (b.regs 31) 1 b.mem at hc4
  change c.regs 9 = readField W (b.regs 30) (b.regs 31 + 1 + 2 * (2 * j + 1)) (2 * j + 3) b.mem at hc9
  change c.regs 31 = b.regs 31 + bits at hc31
  change c.regs 30 = b.regs 30 at hc30
  change c.regs 16 = b.regs 16 at hc16
  change c.regs 5 = b.regs 5 at hc5
  change c.regs 3 = b.regs 3 at hc3
  change c.mem = b.mem at hcm
  change (b.regs 3 < 2 ^ lagrangeWidth (j + 1) → c.regs 1 < 2 ^ lagrangeWidth (j + 1)) at hcFit
  rw [hb30, hb31, hb3, decodeLoweringRow_congr_mem hreadEq] at hc0 hcrow
  change c.regs 0 = localRow.isSome.toNat at hc0
  change ∀ row, localRow = some row → c.regs 1 = row.next ∧ c.regs 2 = row.subset at hcrow
  rw [hb30, hb31, readField_congr_mem (fun q hq => hreadEq q (by dsimp [bits]; omega))] at hc4
  rw [hb30, hb31, readField_congr_mem (fun q hq => by
    simpa only [Nat.add_assoc] using hreadEq (1 + 2 * (2 * j + 1) + q) (by dsimp [bits]; omega))] at hc9
  rw [hb3] at hcFit hc3
  have hcf' (r : Fin 40) (hr : ∀ k, loweringRowsBank k ≠ r)
      (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19) (h6 : r ≠ 6) :
      c.regs r = a.regs r := (hcf r hr).trans (hbf r h17 h18 h19 h6)
  have hc32 := (hcf' 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.stage
  have hc33 := (hcf' 33 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.step
  have hc34 := (hcf' 34 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.valid
  have hc35 := (hcf' 35 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.one
  have hc36 := (hcf' 36 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.small
  have hc37 := (hcf' 37 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.index
  have hc38 := (hcf' 38 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.factor
  have hc39 : c.regs 39 = addr :=
    (hcf' 39 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha.output
  obtain ⟨d, hd, hd39, hdf, hdwords, hdmem⟩ := storeRegistersCode_exec
    39 35 loweringRowsStores c (by decide) hc35 (by decide) (by rwa [hc39])
  rw [hc39] at hd39 hdwords hdmem
  change d.regs 39 = addr + 5 at hd39
  change ∀ p, p < addr ∨ addr + 5 ≤ p → d.mem p = c.mem p at hdmem
  obtain ⟨y, hy, hy34, hy3, hy33, hy5, hym, hyf⟩ := loweringRowsFinish_exec d hW
    (by rw [hdf 35 (by decide), hc35])
    (by rwa [hdf 33 (by decide), hc33])
    (by rwa [hdf 5 (by decide), hc5, hb5])
    (loweringPrefix W j x i).isSome localRow.isSome
    (by rw [hdf 34 (by decide), hc34]) (by rw [hdf 0 (by decide), hc0])
  have hfinish (r : Fin 40) (h39 : r ≠ 39) (h34 : r ≠ 34) (h3 : r ≠ 3) (h33 : r ≠ 33) (h5 : r ≠ 5) :
      y.regs r = c.regs r := (hyf r h34 h3 h33 h5).trans (hdf r h39)
  have hpre : loweringPrefix W j x (i + 1) =
      (loweringPrefix W j x i).bind fun r =>
        (decodeLoweringRow read j i start r.2).bind fun row => some (r.1 ++ [row], row.next) := by
    unfold loweringPrefix
    rw [decodeLoweringRows_snoc]
    simp only [Nat.zero_add]
    rfl
  rw [hdf 1 (by decide)] at hy3
  rw [hdf 33 (by decide), hc33] at hy33
  rw [hdf 5 (by decide), hc5, hb5] at hy5
  refine ⟨y, (hb.within.seq (hc.seq (hd.within.seq hy.within))).mono ?_, ?_⟩
  · simp [loweringRowsStores]
    omega
  refine {
    step := hy33
    stage := (hfinish 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc32
    ambient := (hfinish 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hc16.trans hb16)
    size := by omega
    small := (hfinish 36 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc36
    index := (hfinish 37 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc37
    factor := (hfinish 38 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc38
    one := (hfinish 35 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc35
    base := (hfinish 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hc30.trans hb30)
    cursor := by rw [hfinish 31 (by decide) (by decide) (by decide) (by decide) (by decide),
      hc31, hb31, Nat.succ_mul]; simp only [start, bits, Nat.add_assoc]
    output := by rw [hyf 39 (by decide) (by decide) (by decide) (by decide), hd39]; dsimp [addr]; omega
    current := by rw [hy3]; exact hcFit ha.current
    valid := ?_
    rows := ?_
    outside := ?_ }
  · rw [hy34, hpre]
    cases hp : loweringPrefix W j x i with
    | none => rfl
    | some r =>
      obtain ⟨rows, answer⟩ := r
      obtain ⟨hanswer, _⟩ := ha.rows _ _ hp
      simp [localRow, hanswer]
      cases decodeLoweringRow read j i start answer <;> rfl
  · intro rows answer hrows
    rw [hpre] at hrows
    cases hp : loweringPrefix W j x i with
    | none => simp [hp] at hrows
    | some r =>
      obtain ⟨prior, previousAnswer⟩ := r
      obtain ⟨hanswer, hprior⟩ := ha.rows _ _ hp
      have hlen : prior.length = i := length_decodeLoweringRows hp
      rw [hp, Option.bind_some, ← hanswer] at hrows
      change localRow.bind _ = _ at hrows
      cases hr : localRow with
      | none => simp [hr] at hrows
      | some row =>
        simp only [hr, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hrows
        obtain ⟨rfl, rfl⟩ := hrows
        have hkeep : read start 1 < 2 := readField_lt _ _ _ _ _
        obtain ⟨hcur, hk, hn⟩ := decodeLoweringRow_fields hkeep hr
        obtain ⟨hnext, hsubset⟩ := hcrow row hr
        have hbefore : Block.HoldsList (x.regs 39) (prior.flatMap DecodedLowering.words) y.mem :=
          hprior.frame fun a' _ hhi => by
            rw [length_loweringWords, hlen] at hhi
            rw [hym, hdmem a' (Or.inl hhi), hcm, hbm]
        have hlast : Block.HoldsList (x.regs 39 + (prior.flatMap DecodedLowering.words).length) row.words y.mem := by
          rw [length_loweringWords, hlen, hym]
          simpa [addr, loweringRowsStores, DecodedLowering.words, hc4, hc3, hc9, hnext, hsubset, hcur, hk, hn, read] using hdwords
        refine ⟨hy3.trans hnext, ?_⟩
        simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hbefore.append hlast
  · intro a' hout
    rw [hym, hdmem a' (by dsimp [addr]; omega), hcm, hbm]
    exact ha.outside a' (by omega)

/-- Decode the lowering rows and write their five-word records in order on acceptance.
Only the lowering workspace may change. -/
theorem readLoweringRowsCode_exec {W j : ℕ} (x : Data 40) (call : LoweringRowsInput W j x) :
    let result := decodeLoweringRows (fun p c => readField W (x.regs 30) p c x.mem)
      j (x.regs 31) 0 j (x.regs 3)
    ∃ y, ExecWithin W readLoweringRowsCode x y
        (j * (84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 82) + 5) ∧
      y.regs 34 = result.isSome.toNat ∧
      (∀ rows answer, result = some (rows, answer) →
        y.regs 3 = answer ∧ Block.HoldsList (x.regs 39) (rows.flatMap DecodedLowering.words) y.mem) ∧
      y.regs 30 = x.regs 30 ∧ y.regs 31 = x.regs 31 + j * (6 * (j + 1)) ∧
      y.regs 39 = x.regs 39 + 5 * j ∧
      (∀ a, a < x.regs 39 ∨ x.regs 39 + 5 * j ≤ a → y.mem a = x.mem a) := by
  have hW : 0 < W := by have := call.index_width; omega
  obtain ⟨a, ha, ha33, ha34, ha35, ham, haf⟩ := loweringRowsInit_exec hW x
  have hinit : LoweringRowsInvariant W j x 0 a := by
    refine {
      step := ha33
      stage := (haf 32 (by decide) (by decide) (by decide)).trans call.stage_reg
      ambient := (haf 16 (by decide) (by decide) (by decide)).trans call.ambient_reg
      size := by rw [haf 5 (by decide) (by decide) (by decide), call.size_reg, Nat.sub_zero]
      small := (haf 36 (by decide) (by decide) (by decide)).trans call.small_reg
      index := (haf 37 (by decide) (by decide) (by decide)).trans call.index_reg
      factor := (haf 38 (by decide) (by decide) (by decide)).trans call.factor_reg
      one := ha35
      base := haf 30 (by decide) (by decide) (by decide)
      cursor := by simp [haf 31 (by decide) (by decide) (by decide)]
      output := by simp [haf 39 (by decide) (by decide) (by decide)]
      current := by rw [haf 3 (by decide) (by decide) (by decide)]; exact call.current_fits
      valid := ha34
      rows := ?_
      outside := fun b _ => congrFun ham b }
    intro rows answer h
    simp only [loweringPrefix, decodeLoweringRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨haf 3 (by decide) (by decide) (by decide), Block.holdsList_nil _ _⟩
  let P := LoweringRowsInvariant W j x
  have hstep (b : Data 40) (hb : P (b.regs 33) b) (hi : b.regs 33 < j) :
      ∃ y, ExecWithin W loweringRowsBody b y (84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 80) ∧
        P (b.regs 33 + 1) y ∧ y.regs 33 = b.regs 33 + 1 := by
    obtain ⟨y, hy, hI⟩ := loweringRowsBody_exec call b hb hi
    exact ⟨y, hy, hI, hI.step⟩
  have hini : P (a.regs 33) a := by rwa [ha33]
  obtain ⟨y, hy, hlast, _⟩ := ExecWithin.loop_count (index := 33) (limit := 32) P
    (fun _ h => h.stage) hstep (by omega) hini
  have he : ExecWithin W readLoweringRowsCode x y
      (j * (84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 82) + 5) := by
    unfold readLoweringRowsCode
    have htime : 84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 80 + 2 =
        84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 82 := by omega
    rw [ha33, Nat.sub_zero, htime] at hy
    exact (ha.within.seq hy).mono (by omega)
  exact ⟨y, he, hlast.valid, hlast.rows, hlast.base, hlast.cursor, hlast.output, hlast.outside⟩

end DesignPIR.Lib.Summaries
