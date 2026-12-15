import DesignPIR.Lib.RAddr.WideMasks
import DesignPIR.Lib.RAddr.WideLiftMasks
import DesignPIR.Lib.RAddr.WideLoweringStores
import DesignPIR.Lib.RAddr.WideLoweringCheck
import DesignPIR.Lib.TwoServers.SummaryPrepare
import DesignPIR.Lib.RTwoTime.DirectSummaryPrepare
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Scatter cutoff letters into a terminal's two-word root coordinate. -/

namespace DesignPIR.Lib.RTwoTime

set_option autoImplicit false

open Cslib.WordRAM Finset RamKit Summaries Tables TwoServers RAddr

open private summaryScatterInit summaryScatterInit_exec summaryScatterFinish
  summaryScatterFinish_exec summaryLetters scatterMask scatterOnes
  summaryScatter_conflict summaryScatter_word from DesignPIR.Lib.TwoServers.SummaryPrepare
open private twoWordValue_or from DesignPIR.Lib.RAddr.WideLiftMasks
open private twoWordValue_and from DesignPIR.Lib.RAddr.WideLoweringCheck

private theorem directSummaryLegacyBank_injective : directSummaryLegacyBank.Injective :=
  Fin.castLE_injective (by decide)

private def directSummaryMaskBank : Fin 7 → Fin 83 := ![13, 11, 22, 15, 20, 21, 24]
private def directSummaryOnesBank : Fin 7 → Fin 83 := ![16, 12, 23, 15, 20, 21, 24]

private def directScatterHighInit : Code Basis.standard 83 :=
  .seq (.op (.width 20)) (.seq (.op (.const 22 0)) (.op (.const 23 0)))

private def directScatterFetch (offset : ℕ) : Code Basis.standard 83 :=
  .seq (.op (.const 14 offset)) <| .seq (.op (.bin .add 14 10 14)) (.op (.load 15 14))

private def directScatterLetter (offset letter : ℕ) : Code Basis.standard 83 :=
  .seq (directScatterFetch offset) <|
  .seq (insertTwoWordBitCode.rename directSummaryMaskBank) <|
  .seq (.op (.const 16 letter)) (insertTwoWordBitCode.rename directSummaryOnesBank)

private def directScatterLetters {k : ℕ} (letters : List (Fin k × F2)) : Code Basis.standard 83 :=
  (letters.map fun (p, a) => directScatterLetter p.val a.val).foldr Code.seq (.op (.copy 13 13))

private def directScatterHighFinish : Code Basis.standard 83 :=
  .seq (.op (.bin .xor 21 81 23)) <|
  .seq (.op (.bin .and 21 21 80)) <|
  .seq (.op (.bin .and 21 21 22)) <|
  .seq (.op (.bin .or 17 17 21)) (.op (.bin .or 82 81 23))

/-- Scatter the same cutoff coordinate as the one-word callback. Slot 82 holds the high
completed word, and the branch condition comparing slots 17 and 19 tests consistency. -/
noncomputable def directSummaryScatter (jStar : ℕ) (c : TwoSummaryCoordinate jStar) :
    Code Basis.standard 83 :=
  .seq ((summaryScatterInit jStar).rename directSummaryLegacyBank) <|
  .seq directScatterHighInit <|
  .seq (directScatterLetters (summaryLetters c)) <|
  .seq ((summaryScatterFinish (finsetPositionMask c.1.val)).rename directSummaryLegacyBank)
    directScatterHighFinish

private theorem directScatterInsert_exec {W L : ℕ} {bank : Fin 7 → Fin 83} {x : Data 83}
    (hbank : bank.Injective) (hW : x.regs (bank 4) = W)
    (hlo : Fits W (x.regs (bank 1))) (hhi : Fits W (x.regs (bank 2)))
    (hb : x.regs (bank 0) < 2) (hp : x.regs (bank 3) < 2 * W) :
    ∃ y, ExecBounded W L (insertTwoWordBitCode.rename bank) x y 5 ∧
      Fits W (y.regs (bank 1)) ∧ Fits W (y.regs (bank 2)) ∧
      twoWordValue W (y.regs (bank 1)) (y.regs (bank 2)) =
        twoWordValue W (x.regs (bank 1)) (x.regs (bank 2)) |||
          (x.regs (bank 0) <<< x.regs (bank 3)) ∧ y.mem = x.mem := by
  let P (y : Data 7) := Fits W (y.regs 1) ∧ Fits W (y.regs 2) ∧
    twoWordValue W (y.regs 1) (y.regs 2) =
      twoWordValue W (x.regs (bank 1)) (x.regs (bank 2)) |||
        (x.regs (bank 0) <<< x.regs (bank 3)) ∧ y.mem = x.mem
  have hRun : ∃ y, ExecBounded W L insertTwoWordBitCode (x.comap bank) y 5 ∧ P y := by
    obtain ⟨y, he, hlo', hhi', hv, _, hm⟩ :=
      insert_two_word_bit_code_exec (x.comap bank) hW hlo hhi hb hp
    exact ⟨y, .of_execWithin_regOnly insertTwoWordBitCode_isRegOnly he, hlo', hhi', hv, hm⟩
  obtain ⟨y, hy, hPost, _⟩ := TreeMain.execBounded_rename_post hbank hRun
  exact ⟨y, hy, hPost⟩

private theorem directScatterInsert_preserves {bank : Fin 7 → Fin 83} {i : Fin 83}
    (hlo : i ≠ bank 1) (hhi : i ≠ bank 2) (hs : i ≠ bank 5) :
    (insertTwoWordBitCode.rename bank).Preserves i := by
  have hn (j : Fin 7) (hj : i ≠ bank j) : some (bank j) ≠ some i :=
    fun h => hj (Option.some.inj h).symm
  exact ⟨⟨hn 5 hs, hn 1 hlo⟩, hn 5 hs, hn 5 hs, hn 2 hhi⟩

private theorem directScatterFetch_exec {W L offset row pos : ℕ} {x : Data 83}
    (hr : x.regs 10 = row) (hp : x.mem (row + offset) = pos)
    (hfit : Fits W (row + offset)) (haddr : row + offset < L) :
    ExecBounded W L (directScatterFetch offset) x
      (((x.set 14 offset).set 14 (row + offset)).set 15 pos) 3 := by
  let a := x.set 14 offset
  let b := a.set 14 (row + offset)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 14 offset)) x a 1 :=
    ExecBounded.const (hfit.of_le (Nat.le_add_left ..))
  have hb : ExecBounded W L (.op (.bin .add 14 10 14)) a b 1 := by
    simpa [a, b, Data.set, BinOp.eval, hr] using
      (ExecBounded.bin (L := L) (f := .add) (d := 14) (i := 10) (j := 14) (x := a)
        (by simpa [a, Data.set, BinOp.eval, hr] using hfit))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load 15 14)) b (b.set 15 pos) 1 := by
    simpa only [b, a, Data.set_regs_self, Data.set_mem, hp] using
      (ExecBounded.load (B := Basis.standard) (w := W) (d := 15) (x := b)
        (show b.regs 14 < L from haddr))
  exact ha.seq (hb.seq hc)

private def directScatterLetterWrites : List (Fin 83) := [11, 12, 14, 15, 16, 21, 22, 23]

private theorem directScatterLetter_preserves {offset letter : ℕ} {i : Fin 83}
    (hi : i ∉ directScatterLetterWrites) : (directScatterLetter offset letter).Preserves i := by
  have hn (k : Fin 83) (hk : k ∈ directScatterLetterWrites) : i ≠ k :=
    fun h => hi (h.symm ▸ hk)
  have hop (k : Fin 83) (hk : k ∈ directScatterLetterWrites) : some k ≠ some i :=
    fun h => hn k hk (Option.some.inj h).symm
  exact ⟨⟨hop 14 (by decide), hop 14 (by decide), hop 15 (by decide)⟩,
    directScatterInsert_preserves (hn 11 (by decide)) (hn 22 (by decide)) (hn 21 (by decide)),
    hop 16 (by decide),
    directScatterInsert_preserves (hn 12 (by decide)) (hn 23 (by decide)) (hn 21 (by decide))⟩

private theorem directScatterLetter_keep {i : Fin 83} (hi : 64 ≤ i.val) :
    i ∉ directScatterLetterWrites := by
  simp only [directScatterLetterWrites, List.mem_cons, List.not_mem_nil, or_false, not_or]
  repeat' constructor
  all_goals intro h; subst i; contradiction

private def DirectScatterFits (W : ℕ) (x : Data 83) : Prop :=
  Fits W (x.regs 11) ∧ Fits W (x.regs 22) ∧ Fits W (x.regs 12) ∧ Fits W (x.regs 23)

private theorem directScatterLetter_exec {W L offset row pos : ℕ} {letter : F2} {x : Data 83}
    (hW : 0 < W) (hr : x.regs 10 = row) (hone : x.regs 13 = 1) (hw : x.regs 20 = W)
    (hp : x.mem (row + offset) = pos) (hpos : pos < 2 * W)
    (hfit : Fits W (row + offset)) (haddr : row + offset < L)
    (hf : DirectScatterFits W x) :
    ∃ y, ExecBounded W L (directScatterLetter offset letter.val) x y 14 ∧
      y.mem = x.mem ∧ DirectScatterFits W y ∧
      twoWordValue W (y.regs 11) (y.regs 22) =
        twoWordValue W (x.regs 11) (x.regs 22) ||| (1 <<< pos) ∧
      twoWordValue W (y.regs 12) (y.regs 23) =
        twoWordValue W (x.regs 12) (x.regs 23) ||| (letter.val <<< pos) := by
  let a := ((x.set 14 offset).set 14 (row + offset)).set 15 pos
  have ha := directScatterFetch_exec (L := L) hr hp hfit haddr
  have hFrame (i : Fin 83) (h14 : i ≠ 14) (h15 : i ≠ 15) : a.regs i = x.regs i := by
    simp only [a, Data.set_regs_of_ne h14, Data.set_regs_of_ne h15]
  have ha13 : a.regs 13 = 1 := (hFrame 13 (by decide) (by decide)).trans hone
  have ha20 : a.regs 20 = W := (hFrame 20 (by decide) (by decide)).trans hw
  have ha15 : a.regs 15 = pos := rfl
  have ha11 := hFrame 11 (by decide) (by decide)
  have ha22 := hFrame 22 (by decide) (by decide)
  obtain ⟨b, hb, hb11, hb22, hbMask, hbm⟩ := directScatterInsert_exec (W := W) (L := L)
    (x := a) (bank := directSummaryMaskBank) (by decide) ha20
    (ha11.symm ▸ hf.1) (ha22.symm ▸ hf.2.1) (by change a.regs 13 < 2; rw [ha13]; decide) hpos
  change twoWordValue W (b.regs 11) (b.regs 22) =
    twoWordValue W (a.regs 11) (a.regs 22) ||| (a.regs 13 <<< a.regs 15) at hbMask
  rw [ha11, ha22, ha13, ha15] at hbMask
  let s := b.set 16 letter.val
  have hs : ExecBounded (B := Basis.standard) W L (.op (.const 16 letter.val)) b s 1 :=
    ExecBounded.const (letter.val_lt.trans_le (Nat.pow_le_pow_right two_pos hW))
  have hPass (i : Fin 83) (h11 : i ≠ 11) (h22 : i ≠ 22) (h21 : i ≠ 21) (h16 : i ≠ 16) :
      s.regs i = a.regs i :=
    (Data.set_regs_of_ne h16 _).trans (hb.regs_eq (directScatterInsert_preserves h11 h22 h21))
  have hs12 := (hPass 12 (by decide) (by decide) (by decide) (by decide)).trans
    (hFrame 12 (by decide) (by decide))
  have hs23 := (hPass 23 (by decide) (by decide) (by decide) (by decide)).trans
    (hFrame 23 (by decide) (by decide))
  have hs20 := (hPass 20 (by decide) (by decide) (by decide) (by decide)).trans ha20
  have hs15 := (hPass 15 (by decide) (by decide) (by decide) (by decide)).trans ha15
  obtain ⟨y, hy, hy12, hy23, hyOnes, hym⟩ := directScatterInsert_exec (W := W) (L := L)
    (x := s) (bank := directSummaryOnesBank) (by decide) hs20
    (hs12.symm ▸ hf.2.2.1) (hs23.symm ▸ hf.2.2.2) letter.val_lt (hs15.symm ▸ hpos)
  have hy11 : y.regs 11 = b.regs 11 :=
    (hy.regs_eq (directScatterInsert_preserves (by decide) (by decide) (by decide))).trans rfl
  have hy22 : y.regs 22 = b.regs 22 :=
    (hy.regs_eq (directScatterInsert_preserves (by decide) (by decide) (by decide))).trans rfl
  change twoWordValue W (y.regs 12) (y.regs 23) =
    twoWordValue W (s.regs 12) (s.regs 23) ||| (s.regs 16 <<< s.regs 15) at hyOnes
  rw [hs12, hs23, hs15, show s.regs 16 = letter.val from rfl] at hyOnes
  exact ⟨y, ha.seq (hb.seq (hs.seq hy)), hym.trans hbm, ⟨hy11.symm ▸ hb11, hy22.symm ▸ hb22, hy12, hy23⟩,
    by rwa [hy11, hy22], hyOnes⟩

private theorem directScatterLetters_exec {W L k m row : ℕ} {embed : Fin k ↪ Fin m}
    (letters : List (Fin k × F2)) (hW : 0 < W) (hw : m ≤ 2 * W)
    (hfit : Fits W (row + k)) (hbelow : row + k ≤ L)
    {x : Data 83} (hr : x.regs 10 = row) (hone : x.regs 13 = 1) (hwidth : x.regs 20 = W)
    (hf : DirectScatterFits W x) (hmem : ∀ p, x.mem (row + p.val) = (embed p).val) :
    ∃ y, ExecBounded W L (directScatterLetters letters) x y (14 * letters.length + 1) ∧
      y.mem = x.mem ∧ DirectScatterFits W y ∧
      twoWordValue W (y.regs 11) (y.regs 22) =
        scatterMask embed letters (twoWordValue W (x.regs 11) (x.regs 22)) ∧
      twoWordValue W (y.regs 12) (y.regs 23) =
        scatterOnes embed letters (twoWordValue W (x.regs 12) (x.regs 23)) ∧
      (∀ i : Fin 83, i ∉ directScatterLetterWrites → y.regs i = x.regs i) := by
  induction letters generalizing x with
  | nil =>
    have hx : x.set 13 (x.regs 13) = x := Data.ext (Function.update_eq_self _ _) rfl
    refine ⟨x, ?_, rfl, hf, rfl, rfl, fun _ _ => rfl⟩
    simpa only [directScatterLetters, List.map_nil, List.foldr_nil, List.length_nil, Nat.mul_zero,
      Nat.zero_add, hx] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L)
        (d := 13) (s := 13) (x := x))
  | cons a tail ih =>
    obtain ⟨p, digit⟩ := a
    have hpk := p.isLt
    have haddr : row + p.val < L := (Nat.add_lt_add_left hpk row).trans_le hbelow
    obtain ⟨z, hz, hzm, hzFits, hzMask, hzOnes⟩ :=
      directScatterLetter_exec (L := L) (row := row) (offset := p.val) (pos := (embed p).val)
        (letter := digit) hW hr hone hwidth (hmem p)
        ((embed p).isLt.trans_le hw) (hfit.of_le (Nat.add_le_add_left hpk.le row)) haddr hf
    have hKeep (i : Fin 83) (hi : i ∉ directScatterLetterWrites) : z.regs i = x.regs i :=
      hz.regs_eq (directScatterLetter_preserves hi)
    obtain ⟨y, hy, hym, hyFits, hyMask, hyOnes, hyKeep⟩ :=
      ih ((hKeep 10 (by decide)).trans hr) ((hKeep 13 (by decide)).trans hone)
        ((hKeep 20 (by decide)).trans hwidth) hzFits (fun i => hzm.symm ▸ hmem i)
    have hTime : 14 + (14 * tail.length + 1) ≤ 14 * ((p, digit) :: tail).length + 1 := by
      simp only [List.length_cons]
      omega
    refine ⟨y, (hz.seq hy).mono hTime, hym.trans hzm, hyFits, ?_, ?_,
      fun i hi => (hyKeep i hi).trans (hKeep i hi)⟩
    · simpa only [scatterMask, List.foldl_cons, hzMask] using hyMask
    · simpa only [scatterOnes, List.foldl_cons, hzOnes] using hyOnes

private theorem directScatterHighInit_exec {W L : ℕ} {x : Data 83} :
    ExecBounded W L directScatterHighInit x (((x.set 20 W).set 22 0).set 23 0) 3 :=
  ExecBounded.width.seq ((ExecBounded.const (Nat.two_pow_pos W)).seq
    (ExecBounded.const (Nat.two_pow_pos W)))

private theorem directScatterInit_preserves {jStar : ℕ} {i : Fin 83} (hi : 64 ≤ i.val) :
    ((summaryScatterInit jStar).rename directSummaryLegacyBank).Preserves i := by
  have hn (j : Fin 83) (hj : j.val < 64) : some j ≠ some i := by
    intro h
    have hv := congrArg Fin.val (Option.some.inj h)
    omega
  exact ⟨hn 10 (by decide), hn 10 (by decide), hn 10 (by decide), hn 11 (by decide), hn 12 (by decide),
    hn 13 (by decide), hn 19 (by decide)⟩

private theorem directScatterLowFinish_preserves {mask : ℕ} {i : Fin 83}
    (h17 : i ≠ 17) (h65 : i ≠ 65) (h79 : i ≠ 79) :
    ((summaryScatterFinish mask).rename directSummaryLegacyBank).Preserves i := by
  exact ⟨fun h => h79 (Option.some.inj h).symm, fun h => h17 (Option.some.inj h).symm,
    fun h => h17 (Option.some.inj h).symm, fun h => h17 (Option.some.inj h).symm,
    fun h => h65 (Option.some.inj h).symm⟩

private theorem directScatterHighFinish_exec {W L : ℕ} {x : Data 83}
    (hs : Fits W (x.regs 81)) (ho : Fits W (x.regs 23)) (hl : Fits W (x.regs 17)) :
    ∃ y, ExecBounded W L directScatterHighFinish x y 5 ∧ y.mem = x.mem ∧
      y.regs 17 = x.regs 17 ||| (((x.regs 81 ^^^ x.regs 23) &&& x.regs 80) &&& x.regs 22) ∧
      y.regs 82 = x.regs 81 ||| x.regs 23 := by
  let a := x.regs 81 ^^^ x.regs 23
  let b := a &&& x.regs 80
  let c := b &&& x.regs 22
  let y := ((x.set 21 c).set 17 (x.regs 17 ||| c)).set 82 (x.regs 81 ||| x.regs 23)
  have ha : Fits W a := Nat.xor_lt_two_pow hs ho
  have hb : Fits W b := ha.of_le Nat.and_le_left
  have hc : Fits W c := hb.of_le Nat.and_le_left
  have h17 := Nat.or_lt_two_pow hl hc
  have h82 := Nat.or_lt_two_pow hs ho
  refine ⟨y, ?_, rfl, rfl, rfl⟩
  apply ExecBounded.of_execWithin_regOnly
    (by simp [directScatterHighFinish, IsRegOnlyCode, IsRegOnlyOp, Op.bin])
  unfold directScatterHighFinish
  wram_exec [ha, hb, hc, h17, h82]
  ext i <;> simp [y, a, b, c, Data.set, Function.update_idem]

private theorem directScatterHighFinish_preserves {i : Fin 83} (h17 : i ≠ 17) (h21 : i ≠ 21)
    (h82 : i ≠ 82) : directScatterHighFinish.Preserves i := by
  have hn (j : Fin 83) (hj : i ≠ j) : some j ≠ some i := fun h => hj (Option.some.inj h).symm
  exact ⟨hn 21 h21, hn 21 h21, hn 21 h21, hn 17 h17, hn 82 h82⟩

private theorem twoWordValue_xor {W a b c d : ℕ} (ha : Fits W a) (hc : Fits W c) :
    twoWordValue W (a ^^^ c) (b ^^^ d) = twoWordValue W a b ^^^ twoWordValue W c d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [twoWordValue_testBit (Nat.xor_lt_two_pow ha hc)]
  simp only [Nat.testBit_xor, twoWordValue_testBit ha, twoWordValue_testBit hc]
  by_cases hi : i < W <;> simp [hi]

private theorem twoWordValue_split (W value : ℕ) :
    twoWordValue W (value % 2 ^ W) (value / 2 ^ W) = value := by
  rw [twoWordValue_eq_add (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.mul_comm, Nat.mod_add_div]

private theorem twoWordValue_eq_zero {W a b : ℕ} :
    twoWordValue W a b = 0 ↔ a ||| b = 0 := by
  simp [twoWordValue, Nat.or_eq_zero_iff, Nat.shiftLeft_eq]

private theorem highWord_fits {W m v : ℕ} (hw : m ≤ 2 * W) (hv : v < 2 ^ m) :
    Fits W (v / 2 ^ W) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).mpr
  rw [← pow_add, ← two_mul]
  exact hv.trans_le (Nat.pow_le_pow_right two_pos hw)

set_option maxHeartbeats 1000000 in
/-- The two-word scatter retains the position array and the original scratch addresses.
The consistency flag and completed word have the same meaning as in the one-word callback. -/
theorem directSummaryScatter_exec {W L J jStar : ℕ} {ws : TwoSummaryWorkspace}
    {path : TruncationPath J jStar} {x : Data 83} {γ : path.sharedPositions → F2}
    (ν : Fin (truncationBlocks J jStar)) (c : TwoSummaryCoordinate jStar)
    (hW : 0 < W) (hw : lagrangeWidth J ≤ 2 * W) (hcutWidth : lagrangeWidth jStar ≤ W)
    (hfit : Fits W (ws.positions + TwoSummaryPositionWords J jStar))
    (hbelow : ws.positions + TwoSummaryPositionWords J jStar ≤ L)
    (hν : x.regs 64 = ν.val)
    (hfixed : DirectSummaryFixed (J := J) W ws (finsetPositionMask path.sharedPositions)
      (wordOfBits (summarySharedBits γ)) x)
    (hpositions : TwoSummaryPositionsAt ws.positions path x.mem) :
    ∃ y, ExecBounded W L (directSummaryScatter jStar c) x y (14 * c.1.val.card + 21) ∧
      y.mem = x.mem ∧ y.regs 64 = ν.val ∧ y.regs 79 = finsetPositionMask c.1.val ∧
      DirectSummaryFixed (J := J) W ws (finsetPositionMask path.sharedPositions)
        (wordOfBits (summarySharedBits γ)) y ∧
      ((Cond.eq (17 : Fin 83) 19).Holds y ↔
        wordConsistent (directSummaryActiveEmbedding (path.terminalEmbedding ν) c) γ c.2) ∧
      (wordConsistent (directSummaryActiveEmbedding (path.terminalEmbedding ν) c) γ c.2 →
        let complete := (TwoBuild.bitCode
          (completeWord 0 γ (directSummaryActiveEmbedding (path.terminalEmbedding ν) c) c.2)).val
        y.regs 65 = complete % 2 ^ W ∧ y.regs 82 = complete / 2 ^ W) := by
  let row := ws.positions + ν.val * lagrangeWidth jStar
  let e := path.terminalEmbedding ν
  let mask := finsetPositionMask path.sharedPositions
  let word := wordOfBits (summarySharedBits γ)
  have hR : row + lagrangeWidth jStar ≤ ws.positions + TwoSummaryPositionWords J jStar := by
    have h := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
    rw [Nat.succ_mul] at h
    unfold row TwoSummaryPositionWords
    omega
  have hf := hfit.of_le hR
  have h72 : x.regs 72 = ws.positions := hfixed.legacy.2.2.2.2.2.2.1
  have h73 : x.regs 73 = mask % 2 ^ W := hfixed.legacy.2.2.2.2.2.2.2.1
  have h74 : x.regs 74 = word % 2 ^ W := hfixed.legacy.2.2.2.2.2.2.2.2.1
  have hInit := summaryScatterInit_exec (L := L) (x := x.comap directSummaryLegacyBank)
    (row := row) (jStar := jStar)
    (by change x.regs 72 + x.regs 64 * lagrangeWidth jStar = row; rw [h72, hν])
    (hf.of_le (Nat.le_add_right _ _)) (hcutWidth.trans_lt Nat.lt_two_pow_self) hW
  obtain ⟨a, ha, ⟨ham, haRow, haMask, haOnes, haOne, haZero⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) directSummaryLegacyBank_injective hInit
  let b := ((a.set 20 W).set 22 0).set 23 0
  have hb := directScatterHighInit_exec (W := W) (L := L) (x := a)
  have hb10 : b.regs 10 = row := haRow
  have hb13 : b.regs 13 = 1 := haOne
  have hb19 : b.regs 19 = 0 := haZero
  have hbFlush : DirectScatterFits W b :=
    ⟨(show b.regs 11 = 0 from haMask).symm ▸ Nat.two_pow_pos W,
      Nat.two_pow_pos W, (show b.regs 12 = 0 from haOnes).symm ▸ Nat.two_pow_pos W, Nat.two_pow_pos W⟩
  obtain ⟨t, ht, htm, htFits, htMask, htOnes, htKeep⟩ := directScatterLetters_exec
    (embed := e) (summaryLetters c) hW hw hf (hR.trans hbelow) hb10 hb13 rfl hbFlush
    (fun p => by show a.mem (row + p.val) = _; rw [show a.mem = x.mem from ham]; exact hpositions ν p)
  have htFrame (i : Fin 83) (hi : 64 ≤ i.val) : t.regs i = x.regs i := by
    have hn (j : Fin 83) (hj : j.val < 64) : i ≠ j := by rintro rfl; omega
    exact (htKeep i (directScatterLetter_keep hi)).trans
      ((by simp only [b, Data.set_regs_of_ne (hn 20 (by decide)), Data.set_regs_of_ne (hn 22 (by decide)),
        Data.set_regs_of_ne (hn 23 (by decide))] : b.regs i = a.regs i).trans
        (ha.regs_eq (directScatterInit_preserves hi)))
  have ht19 : t.regs 19 = 0 := (htKeep 19 (by decide)).trans hb19
  have ht73 := (htFrame 73 (by decide)).trans h73
  have ht74 := (htFrame 74 (by decide)).trans h74
  have ht80 : t.regs 80 = mask / 2 ^ W := (htFrame 80 (by decide)).trans hfixed.maskHigh
  have ht81 : t.regs 81 = word / 2 ^ W := (htFrame 81 (by decide)).trans hfixed.wordHigh
  have htSharedMask : twoWordValue W (t.regs 73) (t.regs 80) = mask := by
    rw [ht73, ht80, twoWordValue_split]
  have htSharedWord : twoWordValue W (t.regs 74) (t.regs 81) = word := by
    rw [ht74, ht81, twoWordValue_split]
  have ht73Fit : Fits W (t.regs 73) := ht73.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have ht74Fit : Fits W (t.regs 74) := ht74.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have ht81Fit : Fits W (t.regs 81) := ht81.symm ▸ highWord_fits hw (word_of_bits_lt _)
  rw [show b.regs 11 = 0 from haMask, show b.regs 22 = 0 from rfl, show twoWordValue W 0 0 = 0 from
    by simp [twoWordValue]] at htMask
  rw [show b.regs 12 = 0 from haOnes, show b.regs 23 = 0 from rfl, show twoWordValue W 0 0 = 0 from
    by simp [twoWordValue]] at htOnes
  have hCutFit : Fits W (finsetPositionMask c.1.val) :=
    (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hcutWidth)
  have hFinish := summaryScatterFinish_exec (L := L) (m := W) (x := t.comap directSummaryLegacyBank)
    le_rfl hCutFit ht74Fit htFits.2.2.1
  obtain ⟨s, hs, ⟨hsm, hs79, hs65, hs17, _, _, _⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := t) directSummaryLegacyBank_injective hFinish
  have hsFrame (i : Fin 83) (h17 : i ≠ 17) (h65 : i ≠ 65) (h79 : i ≠ 79) :
      s.regs i = t.regs i := hs.regs_eq (directScatterLowFinish_preserves h17 h65 h79)
  let lo := (((t.regs 74 ^^^ t.regs 12) &&& t.regs 73) &&& t.regs 11)
  let hi := (((t.regs 81 ^^^ t.regs 23) &&& t.regs 80) &&& t.regs 22)
  have hsLo : s.regs 17 = lo := hs17
  have hx : Fits W (t.regs 74 ^^^ t.regs 12) := Nat.xor_lt_two_pow ht74Fit htFits.2.2.1
  have hloFit : Fits W lo := (hx.of_le Nat.and_le_left).of_le Nat.and_le_left
  have hs81 := hsFrame 81 (by decide) (by decide) (by decide)
  have hs23 := hsFrame 23 (by decide) (by decide) (by decide)
  have hs80 := hsFrame 80 (by decide) (by decide) (by decide)
  have hs22 := hsFrame 22 (by decide) (by decide) (by decide)
  obtain ⟨y, hy, hym, hy17, hy82⟩ :=
    directScatterHighFinish_exec (L := L) (hs81.symm ▸ ht81Fit) (hs23.symm ▸ htFits.2.2.2)
      (hsLo.symm ▸ hloFit)
  rw [hsLo, hs81, hs23, hs80, hs22] at hy17
  rw [hs81, hs23] at hy82
  have hyFrame (i : Fin 83) (h17 : i ≠ 17) (h21 : i ≠ 21) (h82 : i ≠ 82) :
      y.regs i = s.regs i := hy.regs_eq (directScatterHighFinish_preserves h17 h21 h82)
  have hy19 := (hyFrame 19 (by decide) (by decide) (by decide)).trans
    ((hsFrame 19 (by decide) (by decide) (by decide)).trans ht19)
  have hkeep (i : Fin 83) (h64 : 64 ≤ i.val) (h79 : i ≠ 79) (h65 : i ≠ 65) (h82 : i ≠ 82) :
      y.regs i = x.regs i := by
    have hn (j : Fin 83) (hj : j.val < 64) : i ≠ j := by rintro rfl; omega
    exact (hyFrame i (hn 17 (by decide)) (hn 21 (by decide)) h82).trans
      ((hsFrame i (hn 17 (by decide)) h65 h79).trans (htFrame i h64))
  have hfixed' : DirectSummaryFixed (J := J) W ws mask word y := by
    refine ⟨?_, (hkeep 80 (by decide) (by decide) (by decide) (by decide)).trans hfixed.maskHigh,
      (hkeep 81 (by decide) (by decide) (by decide) (by decide)).trans hfixed.wordHigh⟩
    have hf (i : Fin 80) (h66 : 66 ≤ i.val) (h79 : i ≠ 79) :
        (y.comap directSummaryLegacyBank).regs i = (x.comap directSummaryLegacyBank).regs i := by
      apply hkeep (directSummaryLegacyBank i) (by exact (by omega : 64 ≤ i.val))
      · intro h
        apply h79
        exact Fin.ext (congrArg (fun r : Fin 83 => r.val) h)
      · intro h
        have he : i.val = 65 := congrArg Fin.val h
        omega
      · intro h
        have he : i.val = 82 := congrArg Fin.val h
        omega
    simpa only [TwoSummaryFixed, hf 66 (by decide) (by decide), hf 67 (by decide) (by decide),
      hf 68 (by decide) (by decide), hf 69 (by decide) (by decide), hf 70 (by decide) (by decide),
      hf 71 (by decide) (by decide), hf 72 (by decide) (by decide), hf 73 (by decide) (by decide),
      hf 74 (by decide) (by decide), hf 75 (by decide) (by decide), hf 76 (by decide) (by decide),
      hf 77 (by decide) (by decide), hf 78 (by decide) (by decide)] using hfixed.legacy
  have hsMask : s.regs 79 = finsetPositionMask c.1.val := hs79
  refine ⟨y, (ha.seq (hb.seq (ht.seq (hs.seq hy)))).mono ?_,
    hym.trans ((show s.mem = t.mem from hsm).trans (htm.trans ham)),
    (hkeep 64 (by decide) (by decide) (by decide) (by decide)).trans hν,
    (hyFrame 79 (by decide) (by decide) (by decide)).trans hsMask, hfixed', ?_, ?_⟩
  · rw [summaryLetters, List.length_ofFn]
    omega
  · rw [Cond.holds_eq, hy17, hy19, ← twoWordValue_eq_zero (W := W)]
    dsimp only [lo, hi]
    rw [twoWordValue_and (hx.of_le Nat.and_le_left) htFits.1, twoWordValue_and hx ht73Fit,
      twoWordValue_xor ht74Fit htFits.2.2.1, htSharedMask, htSharedWord, htMask, htOnes]
    exact summaryScatter_conflict e c γ
  · intro hc
    have hsLow : s.regs 65 = t.regs 74 ||| t.regs 12 := hs65
    have hy65 := (hyFrame 65 (by decide) (by decide) (by decide)).trans hsLow
    have hyWord : twoWordValue W (y.regs 65) (y.regs 82) =
        (TwoBuild.bitCode (completeWord 0 γ (directSummaryActiveEmbedding e c) c.2)).val := by
      rw [hy65, hy82, twoWordValue_or, htSharedWord, htOnes]
      exact summaryScatter_word e c γ hc
    have hy65Fit : Fits W (y.regs 65) := hy65.symm ▸ Nat.or_lt_two_pow ht74Fit htFits.2.2.1
    exact ⟨hyWord ▸ (twoWordValue_low hy65Fit).symm, hyWord ▸ (twoWordValue_high hy65Fit).symm⟩

/-- Supply the scatter premise of the direct summary producer from its workspace bounds. -/
theorem directSummaryScatterSpec_of_bounds {W L J jStar base : ℕ} {ws : TwoSummaryWorkspace}
    {labels : TruncationLabels J jStar} (p : TabulationPair F2 labels)
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))}
    (hb : DirectSummaryBounds W L J jStar base ws q) :
    DirectSummaryScatterSpec W L ws p (directSummaryScatter jStar) := by
  constructor
  intro x ν c hν hfixed hpositions
  exact directSummaryScatter_exec ν c hb.positive hb.width hb.cutoffWidth hb.positionsFit
    hb.positionsBelow hν hfixed hpositions

end DesignPIR.Lib.RTwoTime
