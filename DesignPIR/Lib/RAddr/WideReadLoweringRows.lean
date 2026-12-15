import DesignPIR.Lib.RAddr.WideReadLowering
import DesignPIR.Lib.RAddr.WideLoweringStores

/-! Decode the root's lowering rows with separate low-word and high-word cursors. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries

open private loweringRowsPrepare_exec loweringRowsFinish_exec loweringRowsInit_exec from
  DesignPIR.Lib.Summaries.ReadLoweringRows

private def wideRowsBank : Fin 32 → Fin 41 := Fin.castLE (by decide)
private def narrowRowsBank : Fin 40 → Fin 41 := Fin.castLE (by decide)
private def wideRowsLowStores : List (Fin 41) := [4, 3, 1, 2, 9]
private def wideRowsHighStores : List (Fin 41) := [22, 20, 21]

private def wideRowsBody : Code Basis.standard 41 :=
  .seq (loweringRowsPrepare.rename narrowRowsBank) <|
  .seq (wideReadLoweringCode.rename wideRowsBank) <|
  .seq (storeRegistersCode 39 35 wideRowsLowStores) <|
  .seq (storeRegistersCode 40 35 wideRowsHighStores) <|
  .seq (loweringRowsFinish.rename narrowRowsBank) (.op (.copy 22 20))

/-- Decode all lowering rows. The low and high output cursors are r39 and r40.
The current mask is in r3 and r22, and the validity flag is in r34. -/
def wideReadLoweringRowsCode : Code Basis.standard 41 :=
  .seq (loweringRowsInit.rename narrowRowsBank) (.loop (.lt 33 32) wideRowsBody)

def wideReadLoweringRowsTime (j : ℕ) : ℕ :=
  j * (wideReadLoweringTime j + 31) + 5

structure WideLoweringRowsInput (W L j : ℕ) (x : Data 41) : Prop where
  index_width : 2 * j + 3 < W
  stage_width : lagrangeWidth (j + 1) ≤ 2 * W
  stage_width_fit : Fits W (lagrangeWidth (j + 1))
  stage_reg : x.regs 32 = j
  ambient_reg : x.regs 16 = lagrangeWidth (j + 1)
  size_reg : x.regs 5 = 2 * (j + 1) - 1
  small_reg : x.regs 36 = 2 * j + 1
  index_reg : x.regs 37 = 2 * j + 3
  factor_reg : x.regs 38 = 2 ^ (j + 1) + 1
  current_low_fits : Fits W (x.regs 3)
  current_high_fits : Fits W (x.regs 22)
  end_bits_fit : Fits W (x.regs 31 + j * (6 * (j + 1)))
  end_low_fit : Fits W (x.regs 39 + 5 * j)
  end_high_fit : Fits W (x.regs 40 + 3 * j)
  end_low_bounded : x.regs 39 + 5 * j ≤ L
  end_high_bounded : x.regs 40 + 3 * j ≤ L
  low_before_high : x.regs 39 + 5 * j ≤ x.regs 40
  input_fits : ∀ i < j * (6 * (j + 1)),
    Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧ Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))
  input_bounded : ∀ i < j * (6 * (j + 1)), x.regs 30 + (x.regs 31 + i) / W < L
  input_disjoint_low : ∀ i < j * (6 * (j + 1)),
    x.regs 30 + (x.regs 31 + i) / W < x.regs 39 ∨
      x.regs 39 + 5 * j ≤ x.regs 30 + (x.regs 31 + i) / W
  input_disjoint_high : ∀ i < j * (6 * (j + 1)),
    x.regs 30 + (x.regs 31 + i) / W < x.regs 40 ∨
      x.regs 40 + 3 * j ≤ x.regs 30 + (x.regs 31 + i) / W

private def wideLoweringPrefix (W j : ℕ) (x : Data 41) (i : ℕ) : Option (List DecodedLowering × ℕ) :=
  decodeLoweringRows (fun p c => readField W (x.regs 30) p c x.mem) j (x.regs 31) 0 i
    (twoWordValue W (x.regs 3) (x.regs 22))

private structure WideRowsInvariant (W j : ℕ) (x : Data 41) (i : ℕ) (y : Data 41) : Prop where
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
  low : y.regs 39 = x.regs 39 + 5 * i
  high : y.regs 40 = x.regs 40 + 3 * i
  currentLow : Fits W (y.regs 3)
  currentHigh : Fits W (y.regs 22)
  valid : y.regs 34 = (wideLoweringPrefix W j x i).isSome.toNat
  rows : ∀ rows answer, wideLoweringPrefix W j x i = some (rows, answer) →
    twoWordValue W (y.regs 3) (y.regs 22) = answer ∧
    Block.HoldsList (x.regs 39) (rows.flatMap (wideLoweringLowWords W)) y.mem ∧
    Block.HoldsList (x.regs 40) (rows.flatMap (wideLoweringHighWords W)) y.mem
  outside : ∀ a, (a < x.regs 39 ∨ x.regs 39 + 5 * i ≤ a) →
    (a < x.regs 40 ∨ x.regs 40 + 3 * i ≤ a) → y.mem a = x.mem a

set_option maxHeartbeats 1800000 in
private theorem wideRowsBody_bounded {W L j i : ℕ} {x : Data 41}
    (call : WideLoweringRowsInput W L j x) (a : Data 41)
    (ha : WideRowsInvariant W j x i a) (hi : i < j) :
    ∃ y, ExecBounded W L wideRowsBody a y (wideReadLoweringTime j + 29) ∧
      WideRowsInvariant W j x (i + 1) y := by
  let bits := 6 * (j + 1)
  let start := x.regs 31 + i * bits
  let lo := x.regs 39 + 5 * i
  let high := x.regs 40 + 3 * i
  let read := fun p c => readField W (x.regs 30) p c x.mem
  let current := twoWordValue W (a.regs 3) (a.regs 22)
  let localRow := decodeLoweringRow read j i start current
  have hW : 0 < W := by have := call.index_width; omega
  have hnextBits : i * bits + bits ≤ j * bits := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
  have hnextCursor : Fits W (start + bits) := call.end_bits_fit.of_le (show start + bits ≤ x.regs 31 + j * bits by dsimp only [start]; omega)
  have hnextIndex : Fits W (i + 1) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos (by have := call.index_width; omega))
  have hslotSize : Fits W (2 * (j + 1) - 1 - i) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos (by have := call.index_width; omega))
  have hloHigh : lo + 5 ≤ high := by have := call.low_before_high; dsimp [lo, high]; omega
  obtain ⟨b, hb, ⟨hb17, hb18, hb19, hb6, hbm, hbf⟩, hbframe⟩ :=
    ExecWithin.rename_post (by decide : narrowRowsBank.Injective)
      (show ∃ b, ExecWithin W loweringRowsPrepare (a.comap narrowRowsBank) b 6 ∧ _ from by
        obtain ⟨b, he, hpost⟩ := loweringRowsPrepare_exec (a.comap narrowRowsBank) ha.one ha.small
          ha.index ha.factor call.index_width (by change a.regs 5 ≤ _; rw [ha.size]; exact Nat.sub_le _ _)
        exact ⟨b, he.within, hpost⟩)
  change b.mem = a.mem at hbm
  have hbKeep : ∀ k ∈ ([3, 5, 16, 22, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List (Fin 41)),
      (loweringRowsPrepare.rename narrowRowsBank).Preserves k := by decide
  have hbReg (k : Fin 41) (hk : k ∈ _) := hb.regs_eq (hbKeep k hk)
  have hb3 := hbReg 3 (by decide)
  have hb22 := hbReg 22 (by decide)
  have hb5 := (hbReg 5 (by decide)).trans ha.size
  have hb16 := (hbReg 16 (by decide)).trans ha.ambient
  have hb30 := (hbReg 30 (by decide)).trans ha.base
  have hb31 : b.regs 31 = start := (hbReg 31 (by decide)).trans ha.cursor
  have hb6' : b.regs 6 = loweringNodeCount (j + 1) (2 * (j + 1) - 1 - i) := by
    change b.regs 6 = loweringNodeCount (j + 1) (a.regs 5) at hb6
    rwa [ha.size] at hb6
  have hpackedEq (q : ℕ) (hq : q < bits) :
      b.mem (x.regs 30 + (start + q) / W) = x.mem (x.regs 30 + (start + q) / W) := by
    have htotal : i * bits + q < j * bits := by omega
    have hLow := call.input_disjoint_low (i * bits + q) htotal
    have hHigh := call.input_disjoint_high (i * bits + q) htotal
    rw [← Nat.add_assoc] at hLow hHigh
    change x.regs 30 + (start + q) / W < x.regs 39 ∨
      x.regs 39 + 5 * j ≤ x.regs 30 + (start + q) / W at hLow
    change x.regs 30 + (start + q) / W < x.regs 40 ∨
      x.regs 40 + 3 * j ≤ x.regs 30 + (start + q) / W at hHigh
    rw [hbm]
    exact ha.outside _ (hLow.imp id (fun v => by omega)) (hHigh.imp id (fun v => by omega))
  have hpackedFit : ∀ q < bits, Fits W (b.regs 30 + (b.regs 31 + q) / W) ∧
      Fits W (b.mem (b.regs 30 + (b.regs 31 + q) / W)) := by
    intro q hq
    rw [hb30, hb31, hpackedEq q hq]
    have hq' : i * bits + q < j * bits := by omega
    simpa only [start, Nat.add_assoc] using call.input_fits (i * bits + q) hq'
  have hpackedBound : ∀ q < bits, b.regs 30 + (b.regs 31 + q) / W < L := by
    intro q hq
    rw [hb30, hb31]
    have hq' : i * bits + q < j * bits := by omega
    simpa only [start, Nat.add_assoc] using call.input_bounded (i * bits + q) hq'
  obtain ⟨c, hc, ⟨hc0, hcrow, hc1, hc20, hc2, hc21, hc4, hc9, hc30, hc31, hcm⟩, _⟩ :=
    TreeMain.execBounded_rename_post (by decide : wideRowsBank.Injective)
      (wideReadLoweringCode_bounded (j := j) (step := i) (b.comap wideRowsBank) call.index_width.le
        call.stage_width call.stage_width_fit (show Fits W (b.regs 3) by rw [hb3]; exact ha.currentLow)
        (show Fits W (b.regs 22) by rw [hb22]; exact ha.currentHigh) hb5 hb6' hb16 hb17 hb18 hb19
        (show Fits W (b.regs 31 + bits) by rwa [hb31]) hpackedFit hpackedBound)
  change c.regs 0 = (decodeLoweringRow (fun p k => readField W (b.regs 30) p k b.mem)
    j i (b.regs 31) (twoWordValue W (b.regs 3) (b.regs 22))).isSome.toNat at hc0
  change ∀ row, decodeLoweringRow (fun p k => readField W (b.regs 30) p k b.mem)
    j i (b.regs 31) (twoWordValue W (b.regs 3) (b.regs 22)) = some row →
      twoWordValue W (c.regs 1) (c.regs 20) = row.next ∧
      twoWordValue W (c.regs 2) (c.regs 21) = row.subset at hcrow
  change c.regs 4 = readField W (b.regs 30) (b.regs 31) 1 b.mem at hc4
  change c.regs 9 = readField W (b.regs 30) (b.regs 31 + 1 + 2 * (2 * j + 1)) (2 * j + 3) b.mem at hc9
  change c.regs 30 = b.regs 30 at hc30
  change c.regs 31 = b.regs 31 + bits at hc31
  change c.mem = b.mem at hcm
  change Fits W (c.regs 1) at hc1
  change Fits W (c.regs 20) at hc20
  change Fits W (c.regs 2) at hc2
  change Fits W (c.regs 21) at hc21
  rw [hb30, hb31, hb3, hb22, decodeLoweringRow_congr_mem hpackedEq] at hc0 hcrow
  change c.regs 0 = localRow.isSome.toNat at hc0
  change ∀ row, localRow = some row → _ at hcrow
  rw [hb30, hb31, readField_congr_mem (fun q hq => hpackedEq q (by dsimp [bits]; omega))] at hc4
  rw [hb30, hb31, readField_congr_mem (fun q hq => by
    simpa only [Nat.add_assoc] using hpackedEq (1 + 2 * (2 * j + 1) + q) (by dsimp [bits]; omega))] at hc9
  have hcKeep : ∀ k ∈ ([3, 5, 16, 22, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List (Fin 41)),
      (wideReadLoweringCode.rename wideRowsBank).Preserves k := by decide
  have hcReg (k : Fin 41) (hk : k ∈ ([3, 5, 16, 22, 32, 33, 34, 35, 36, 37, 38, 39, 40] :
      List (Fin 41))) : c.regs k = a.regs k :=
    (hc.regs_eq (hcKeep k hk)).trans (hbReg k (by
      have hs : ([3, 5, 16, 22, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List (Fin 41)) ⊆
        [3, 5, 16, 22, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] := by decide
      exact hs hk))
  have hc39 : c.regs 39 = lo := (hcReg 39 (by decide)).trans ha.low
  have hc40 : c.regs 40 = high := (hcReg 40 (by decide)).trans ha.high
  have hc35 := (hcReg 35 (by decide)).trans ha.one
  obtain ⟨d, hd, hd39, hdf, hdwords, hdmem⟩ :=
    wideStoreRegisters_bounded 39 35 wideRowsLowStores c (by decide) hc35 (by decide)
      (by change Fits W (c.regs 39 + 5); rw [hc39]; exact call.end_low_fit.of_le (by dsimp [lo]; omega))
      (by change c.regs 39 + 5 ≤ L; rw [hc39]; have := call.end_low_bounded; dsimp [lo]; omega)
  change d.regs 39 = c.regs 39 + 5 at hd39
  rw [hc39] at hd39 hdwords hdmem
  have hd40 := (hdf 40 (by decide)).trans hc40
  obtain ⟨e, he, he40, hef, hewords, hemem⟩ :=
    wideStoreRegisters_bounded 40 35 wideRowsHighStores d (by decide)
      ((hdf 35 (by decide)).trans hc35) (by decide)
      (by change Fits W (d.regs 40 + 3); rw [hd40]; exact call.end_high_fit.of_le (by dsimp [high]; omega))
      (by change d.regs 40 + 3 ≤ L; rw [hd40]; have := call.end_high_bounded; dsimp [high]; omega)
  change e.regs 40 = d.regs 40 + 3 at he40
  rw [hd40] at he40 hewords hemem
  change ∀ p, p < lo ∨ lo + 5 ≤ p → d.mem p = c.mem p at hdmem
  change ∀ p, p < high ∨ high + 3 ≤ p → e.mem p = d.mem p at hemem
  have heReg (k : Fin 41) (h39 : k ≠ 39) (h40 : k ≠ 40) : e.regs k = c.regs k :=
    (hef k h40).trans (hdf k h39)
  obtain ⟨f, hf, ⟨hf34, hf3, hf33, hf5, hfm, _⟩, _⟩ :=
    ExecWithin.rename_post (by decide : narrowRowsBank.Injective)
      (show ∃ f, ExecWithin W loweringRowsFinish (e.comap narrowRowsBank) f 4 ∧ _ from by
        obtain ⟨f, he, hpost⟩ := loweringRowsFinish_exec (e.comap narrowRowsBank) hW
          (show e.regs 35 = 1 by rw [heReg 35 (by decide) (by decide), hc35])
          (show Fits W (e.regs 33 + 1) by rwa [heReg 33 (by decide) (by decide), hcReg 33 (by decide), ha.step])
          (show Fits W (e.regs 5) by rwa [heReg 5 (by decide) (by decide), hcReg 5 (by decide), ha.size])
          (wideLoweringPrefix W j x i).isSome localRow.isSome
          (show e.regs 34 = _ by rw [heReg 34 (by decide) (by decide), hcReg 34 (by decide), ha.valid])
          (show e.regs 0 = _ by rw [heReg 0 (by decide) (by decide), hc0])
        exact ⟨f, he.within, hpost⟩)
  change f.regs 33 = e.regs 33 + 1 at hf33
  rw [heReg 33 (by decide) (by decide), hcReg 33 (by decide), ha.step] at hf33
  change f.regs 5 = e.regs 5 - 1 at hf5
  rw [heReg 5 (by decide) (by decide), hcReg 5 (by decide), ha.size] at hf5
  change f.regs 3 = e.regs 1 at hf3
  rw [heReg 1 (by decide) (by decide)] at hf3
  have hfKeep : ∀ k ∈ ([16, 20, 30, 31, 32, 35, 36, 37, 38, 39, 40] : List (Fin 41)),
      (loweringRowsFinish.rename narrowRowsBank).Preserves k := by decide
  have hf20 := (hf.regs_eq (hfKeep 20 (by decide))).trans (heReg 20 (by decide) (by decide))
  let y := f.set 22 (c.regs 20)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 22 20)) f y 1 := by simpa only [y, hf20] using
    (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := f) (d := 22) (s := 20))
  have hyReg (k : Fin 41) (hk : k ∈ ([16, 20, 30, 31, 32, 35, 36, 37, 38, 39, 40] : List (Fin 41)))
      (h22 : k ≠ 22) :
      y.regs k = e.regs k := by
    dsimp only [y]
    rw [Data.set_regs_of_ne h22, hf.regs_eq (hfKeep k hk)]
  have hyMem : y.mem = e.mem := hfm
  have hy3 : y.regs 3 = c.regs 1 := by simpa [y, Data.set_regs] using hf3
  have hy22 : y.regs 22 = c.regs 20 := by simp [y, Data.set_regs]
  have hpre : wideLoweringPrefix W j x (i + 1) = (wideLoweringPrefix W j x i).bind fun r =>
      (decodeLoweringRow read j i start r.2).bind fun row => some (r.1 ++ [row], row.next) := by
    unfold wideLoweringPrefix
    rw [decodeLoweringRows_snoc]
    simp only [Nat.zero_add]
    rfl
  have hwhole : ExecBounded W L wideRowsBody a y (wideReadLoweringTime j + 29) := by
    unfold wideRowsBody
    refine ((ExecBounded.of_execWithin_regOnly (by decide) hb).seq
      (hc.seq (hd.seq (he.seq ((ExecBounded.of_execWithin_regOnly (by decide) hf).seq hy))))).mono ?_
    simp [wideRowsHighStores, wideRowsLowStores]; omega
  refine ⟨y, hwhole, {
    step := by simpa [y, Data.set_regs] using hf33
    stage := by rw [hyReg 32 (by decide) (by decide), heReg 32 (by decide) (by decide), hcReg 32 (by decide), ha.stage]
    ambient := by rw [hyReg 16 (by decide) (by decide), heReg 16 (by decide) (by decide), hcReg 16 (by decide), ha.ambient]
    size := by simpa [y, Data.set_regs, Nat.sub_sub, Nat.add_assoc] using hf5
    small := by rw [hyReg 36 (by decide) (by decide), heReg 36 (by decide) (by decide), hcReg 36 (by decide), ha.small]
    index := by rw [hyReg 37 (by decide) (by decide), heReg 37 (by decide) (by decide), hcReg 37 (by decide), ha.index]
    factor := by rw [hyReg 38 (by decide) (by decide), heReg 38 (by decide) (by decide), hcReg 38 (by decide), ha.factor]
    one := by rw [hyReg 35 (by decide) (by decide), heReg 35 (by decide) (by decide), hc35]
    base := by rw [hyReg 30 (by decide) (by decide), heReg 30 (by decide) (by decide), hc30, hb30]
    cursor := by rw [hyReg 31 (by decide) (by decide), heReg 31 (by decide) (by decide), hc31, hb31,
      Nat.succ_mul]; exact Nat.add_assoc _ _ _
    low := by rw [hyReg 39 (by decide) (by decide), hef 39 (by decide), hd39]; dsimp [lo]; omega
    high := by rw [hyReg 40 (by decide) (by decide), he40]; dsimp [high]; omega
    currentLow := by rwa [hy3]
    currentHigh := by rwa [hy22]
    valid := ?_
    rows := ?_
    outside := ?_ }⟩
  · change f.regs 34 = _ at hf34
    rw [show y.regs 34 = f.regs 34 by simp [y, Data.set_regs], hf34, hpre]
    cases hp : wideLoweringPrefix W j x i with
    | none => rfl
    | some r =>
      obtain ⟨rows, answer⟩ := r
      obtain ⟨hanswer, _, _⟩ := ha.rows _ _ hp
      simp only [Option.bind_some, Option.isSome_some, Bool.true_and, localRow]
      change current = answer at hanswer
      rw [hanswer]
      cases decodeLoweringRow read j i start answer <;> rfl
  · intro rows answer hrows
    rw [hpre] at hrows
    cases hp : wideLoweringPrefix W j x i with
    | none => simp [hp] at hrows
    | some r =>
      obtain ⟨prior, previousAnswer⟩ := r
      obtain ⟨hanswer, hpriorLo, hpriorHi⟩ := ha.rows _ _ hp
      have hlen : prior.length = i := length_decodeLoweringRows hp
      change current = previousAnswer at hanswer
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
        have hcur' : twoWordValue W (c.regs 3) (c.regs 22) = row.current := by
          rw [hcReg 3 (by decide), hcReg 22 (by decide)]
          exact hcur.symm
        have hc3Fit : Fits W (c.regs 3) := by rw [hcReg 3 (by decide)]; exact ha.currentLow
        have hkfit : Fits W row.keep.toNat := by
          rw [hk]; exact hkeep.trans_le (Nat.pow_le_pow_right two_pos hW)
        have hnfit : Fits W row.node := by
          rw [hn]
          exact (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos call.index_width.le)
        have hkmod : read start 1 % 2 ^ W = read start 1 := by
          rw [← hk]
          exact Nat.mod_eq_of_lt hkfit
        have hnmod : read (start + 1 + 2 * (2 * j + 1)) (2 * j + 3) % 2 ^ W =
            read (start + 1 + 2 * (2 * j + 1)) (2 * j + 3) := by
          rw [← hn]
          exact Nat.mod_eq_of_lt hnfit
        change readField W (x.regs 30) start 1 x.mem % 2 ^ W = _ at hkmod
        change readField W (x.regs 30) (start + 1 + 2 * (2 * j + 1)) (2 * j + 3) x.mem % 2 ^ W = _ at hnmod
        have hbeforeLo : Block.HoldsList (x.regs 39) (prior.flatMap (wideLoweringLowWords W)) y.mem :=
          hpriorLo.frame fun p _ hhi => by
            rw [wideLoweringLowWords_length, hlen] at hhi
            rw [hyMem, hemem p (Or.inl (by dsimp [lo, high] at hloHigh ⊢; omega)),
              hdmem p (Or.inl hhi), hcm, hbm]
        have hbeforeHi : Block.HoldsList (x.regs 40) (prior.flatMap (wideLoweringHighWords W)) y.mem :=
          hpriorHi.frame fun p hlo' hhi => by
            rw [wideLoweringHighWords_length, hlen] at hhi
            rw [hyMem, hemem p (Or.inl hhi), hdmem p (Or.inr (by
              dsimp [lo]; have := call.low_before_high; omega)), hcm, hbm]
        have hlastLo : Block.HoldsList (x.regs 39 + (prior.flatMap (wideLoweringLowWords W)).length)
            (wideLoweringLowWords W row) y.mem := by
          rw [wideLoweringLowWords_length, hlen]
          have hw : Block.HoldsList lo (wideLoweringLowWords W row) d.mem := by
            simpa [wideRowsLowStores, wideLoweringLowWords, DecodedLowering.words, ← hcur', ← hnext,
              ← hsubset, twoWordValue_low hc3Fit, twoWordValue_low hc1, twoWordValue_low hc2,
              hc4, hc9, hk, hn, hkmod, hnmod, read] using hdwords
          exact hw.frame fun p _ hp => by
            rw [hyMem, hemem p (Or.inl (by
              have hp' : p < lo + 5 := hp
              omega))]
        have hlastHi : Block.HoldsList (x.regs 40 + (prior.flatMap (wideLoweringHighWords W)).length)
            (wideLoweringHighWords W row) y.mem := by
          rw [wideLoweringHighWords_length, hlen, hyMem]
          simpa [wideRowsHighStores, wideLoweringHighWords,
            hdf 22 (by decide), hdf 20 (by decide), hdf 21 (by decide),
            ← hcur', ← hnext, ← hsubset, twoWordValue_high hc3Fit, twoWordValue_high hc1,
            twoWordValue_high hc2] using hewords
        refine ⟨by rwa [hy3, hy22], ?_, ?_⟩
        · simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
            hbeforeLo.append hlastLo
        · simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
            hbeforeHi.append hlastHi
  · intro p hlo' hhi'
    rw [hyMem, hemem p (by dsimp [high]; omega), hdmem p (by dsimp [lo]; omega), hcm, hbm]
    exact ha.outside p (hlo'.imp id (fun h => by omega)) (hhi'.imp id (fun h => by omega))

/-- The lowering scan writes both physical representations of each accepted row. -/
theorem wideReadLoweringRowsCode_bounded {W L j : ℕ} (x : Data 41)
    (call : WideLoweringRowsInput W L j x) :
    let result := decodeLoweringRows (fun p c => readField W (x.regs 30) p c x.mem) j (x.regs 31) 0 j
      (twoWordValue W (x.regs 3) (x.regs 22))
    ∃ y, ExecBounded W L wideReadLoweringRowsCode x y (wideReadLoweringRowsTime j) ∧
      y.regs 34 = result.isSome.toNat ∧
      (∀ rows answer, result = some (rows, answer) →
        twoWordValue W (y.regs 3) (y.regs 22) = answer ∧
        Block.HoldsList (x.regs 39) (rows.flatMap (wideLoweringLowWords W)) y.mem ∧
        Block.HoldsList (x.regs 40) (rows.flatMap (wideLoweringHighWords W)) y.mem) ∧
      Fits W (y.regs 3) ∧ Fits W (y.regs 22) ∧
      y.regs 30 = x.regs 30 ∧ y.regs 31 = x.regs 31 + j * (6 * (j + 1)) ∧
      y.regs 39 = x.regs 39 + 5 * j ∧ y.regs 40 = x.regs 40 + 3 * j ∧
      (∀ a, (a < x.regs 39 ∨ x.regs 39 + 5 * j ≤ a) →
        (a < x.regs 40 ∨ x.regs 40 + 3 * j ≤ a) → y.mem a = x.mem a) := by
  dsimp only
  have hW : 0 < W := by have := call.index_width; omega
  obtain ⟨a, ha, ⟨ha33, ha34, ha35, ham, _⟩, _⟩ :=
    ExecWithin.rename_post (by decide : narrowRowsBank.Injective)
      (show ∃ a, ExecWithin W loweringRowsInit (x.comap narrowRowsBank) a 3 ∧ _ from by
        obtain ⟨a, he, hpost⟩ := loweringRowsInit_exec hW (x.comap narrowRowsBank)
        exact ⟨a, he.within, hpost⟩)
  change a.regs 33 = 0 at ha33
  have haKeep : ∀ k ∈ ([3, 5, 16, 22, 30, 31, 32, 36, 37, 38, 39, 40] : List (Fin 41)),
      (loweringRowsInit.rename narrowRowsBank).Preserves k := by decide
  have haReg (k : Fin 41) (hk : k ∈ _) := ha.regs_eq (haKeep k hk)
  have hinit : WideRowsInvariant W j x 0 a := by
    refine {
      step := ha33
      stage := (haReg 32 (by decide)).trans call.stage_reg
      ambient := (haReg 16 (by decide)).trans call.ambient_reg
      size := by rw [haReg 5 (by decide), call.size_reg, Nat.sub_zero]
      small := (haReg 36 (by decide)).trans call.small_reg
      index := (haReg 37 (by decide)).trans call.index_reg
      factor := (haReg 38 (by decide)).trans call.factor_reg
      one := ha35
      base := haReg 30 (by decide)
      cursor := by simp [haReg 31 (by decide)]
      low := by simp [haReg 39 (by decide)]
      high := by simp [haReg 40 (by decide)]
      currentLow := by rw [haReg 3 (by decide)]; exact call.current_low_fits
      currentHigh := by rw [haReg 22 (by decide)]; exact call.current_high_fits
      valid := ha34
      rows := ?_
      outside := fun p _ _ => congrFun ham p }
    intro rows answer h
    simp only [wideLoweringPrefix, decodeLoweringRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by rw [haReg 3 (by decide), haReg 22 (by decide)],
      Block.holdsList_nil _ _, Block.holdsList_nil _ _⟩
  let P := WideRowsInvariant W j x
  have hstep (b : Data 41) (hb : P (b.regs 33) b) (hi : b.regs 33 < j) :
      ∃ y, ExecBounded W L wideRowsBody b y (wideReadLoweringTime j + 29) ∧
        P (b.regs 33 + 1) y ∧ y.regs 33 = b.regs 33 + 1 := by
    obtain ⟨y, hy, hI⟩ := wideRowsBody_bounded call b hb hi
    exact ⟨y, hy, hI, hI.step⟩
  have hini : P (a.regs 33) a := by rwa [ha33]
  obtain ⟨y, hy, hlast, _⟩ := TreeMain.execBounded_loop_count (index := 33) (limit := 32) P
    (fun _ h => h.stage) hstep (by omega) hini
  refine ⟨y, ?_, hlast.valid, hlast.rows, hlast.currentLow, hlast.currentHigh, hlast.base,
    hlast.cursor, hlast.low, hlast.high, hlast.outside⟩
  unfold wideReadLoweringRowsCode wideReadLoweringRowsTime
  rw [ha33, Nat.sub_zero, Nat.add_assoc, show 29 + 2 = 31 by decide] at hy
  exact ((ExecBounded.of_execWithin_regOnly (by decide) ha).seq hy).mono (by omega)

end DesignPIR.Lib.RAddr
