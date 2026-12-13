import DesignPIR.Lib.RamKit.PackedUpdate
import DesignPIR.Lib.Summaries.DepositMask
import DesignPIR.Lib.TwoServers.TabulateOrder
import DesignPIR.Lib.TwoBuild.Binary
import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Fill the binary input array of a TWO tabulation region in high-first order. -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit

/-- Bit offset in an array index for a terminal-major coordinate. The last terminal
occupies the least significant digit. -/
def regionArrayDigitOffset (d wStar k : ℕ) : ℕ :=
  (d - 1 - k / wStar) * wStar + k % wStar

private structure ArrayRecord where
  word : ℕ
  seen : ℕ
  good : ℕ

private def assignArrayLetter (r : ArrayRecord) (position letter : ℕ) : ArrayRecord :=
  if wordBit r.seen position = 0 then
    ⟨r.word ||| (letter <<< position), r.seen ||| (1 <<< position), r.good⟩
  else if wordBit r.word position = letter then r else { r with good := 0 }

private def scanArrayRecord (position : ℕ → ℕ) (d wStar i sharedWord sharedMask : ℕ) :
    ℕ → ArrayRecord
  | 0 => ⟨sharedWord, sharedMask, 1⟩
  | k + 1 => assignArrayLetter (scanArrayRecord position d wStar i sharedWord sharedMask k)
      (position k) (wordBit i (regionArrayDigitOffset d wStar k))

private def regionArrayReadBank : Fin 6 → Fin 32 := ![28, 0, 11, 20, 21, 22]
private def regionArrayWriteBank : Fin 8 → Fin 32 := ![8, 10, 28, 20, 21, 22, 23, 24]
private def regionArrayDepositBank : Fin 11 → Fin 32 := ![26, 7, 1, 2, 20, 21, 22, 23, 24, 25, 27]

private def regionArrayScanCode : Code Basis.standard 32 :=
  .seq (.op (.bin .add 20 18 15)) <|
  .seq (.op (.load 21 20)) <|
  .seq (.op (.bin .div 22 15 5)) <|
  .seq (.op (.bin .mod 23 15 5)) <|
  .seq (.op (.bin .sub 22 19 22)) <|
  .seq (.op (.bin .mul 22 22 5)) <|
  .seq (.op (.bin .add 22 22 23)) <|
  .seq (.op (.bin .shiftRight 23 10 22)) <|
  .seq (.op (.bin .and 23 23 16)) <|
  .seq (.op (.bin .shiftRight 24 12 21)) <|
  .seq (.op (.bin .and 24 24 16)) <|
  .seq (.branch (.eq 24 17)
    (.seq (.op (.bin .shiftLeft 24 16 21)) <|
     .seq (.op (.bin .or 12 12 24)) <|
     .seq (.op (.bin .shiftLeft 23 23 21)) <|
     .op (.bin .or 11 11 23))
    (.seq (.op (.bin .shiftRight 24 11 21)) <|
     .seq (.op (.bin .and 24 24 16)) <|
     .branch (.eq 24 23) (.op (.copy 13 13)) (.op (.const 13 0)))) <|
  .op (.bin .add 15 15 16)

private def regionArrayStartScanCode : Code Basis.standard 32 :=
  .seq (.op (.copy 11 26)) <|
  .seq (.op (.copy 12 1)) <|
  .seq (.op (.const 13 1)) <|
  .op (.const 15 0)

private def regionArrayReadCode : Code Basis.standard 32 :=
  .branch (.eq 13 16)
    (.branch (.lt 11 6)
      (readBitCode (regionArrayReadBank 0) (regionArrayReadBank 1) (regionArrayReadBank 2)
        (regionArrayReadBank 3) (regionArrayReadBank 4) (regionArrayReadBank 5))
      (.op (.const 28 0)))
    (.op (.const 28 0))

private def regionArrayWriteCode : Code Basis.standard 32 :=
  writeBitCode (regionArrayWriteBank 0) (regionArrayWriteBank 1) (regionArrayWriteBank 2)
    (regionArrayWriteBank 3) (regionArrayWriteBank 4) (regionArrayWriteBank 5)
    (regionArrayWriteBank 6) (regionArrayWriteBank 7)

private def regionArrayScanAllCode : Code Basis.standard 32 :=
  .seq regionArrayStartScanCode (.loop (.lt 15 14) regionArrayScanCode)

private def regionArrayEntryCode : Code Basis.standard 32 :=
  .seq regionArrayScanAllCode <|
  .seq regionArrayReadCode <|
  .seq regionArrayWriteCode <|
  .op (.bin .add 10 10 16)

private def regionArraySetupCode : Code Basis.standard 32 :=
  .seq (.op (.const 10 0)) <|
  .seq (.op (.const 16 1)) <|
  .seq (.op (.const 17 0)) <|
  .seq (.op (.bin .mul 14 4 5)) <|
  .seq (.op (.bin .add 18 3 4)) <|
  .op (.bin .sub 19 4 16)

private def regionArrayClearSetupCode : Code Basis.standard 32 :=
  .seq (packedWordCountCode 20 9 21 22 23) <|
  .seq (.op (.bin .add 20 8 20)) <|
  .op (.copy 21 8)

private def regionArrayPrepareCode : Code Basis.standard 32 :=
  .seq (Summaries.depositMaskCode.rename regionArrayDepositBank) regionArraySetupCode

private def regionArrayClearCode : Code Basis.standard 32 :=
  .seq regionArrayClearSetupCode (zeroFill 21 20 17 16)

/-- Construct the packed binary array. Registers 0–9 are the database base, shared mask,
compact shared word, geometry base, terminal count, terminal width, database length, root
width, output base, and entry count. Geometry holds the terminal masks first, followed
by the position words in terminal-major order. The routine preserves the inputs. -/
def regionArrayCode : Code Basis.standard 32 :=
  .seq regionArrayPrepareCode <|
  .seq regionArrayClearCode <|
  .loop (.lt 10 9) regionArrayEntryCode

private theorem regionArrayDigitOffset_lt {d wStar k : ℕ} (hk : k < d * wStar) :
    regionArrayDigitOffset d wStar k < d * wStar := by
  have hw : 0 < wStar := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
  have hd : k / wStar < d := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hk)
  calc
    _ < (d - 1 - k / wStar) * wStar + wStar :=
      Nat.add_lt_add_left (Nat.mod_lt _ hw) _
    _ = (d - 1 - k / wStar + 1) * wStar := by rw [Nat.add_mul, one_mul]
    _ ≤ d * wStar := Nat.mul_le_mul_right wStar (Nat.succ_le_of_lt
      ((Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hd) Nat.one_pos)))

private theorem regionArrayScanCode_exec {W : ℕ} {x : Data 32} {r : ArrayRecord}
    (hW : 0 < W) (hd : x.regs 19 = x.regs 4 - 1) (hsize : x.regs 14 = x.regs 4 * x.regs 5)
    (hk : x.regs 15 < x.regs 14) (hsizeFit : Fits W (x.regs 14))
    (haddr : Fits W (x.regs 18 + x.regs 15))
    (hposition : x.mem (x.regs 18 + x.regs 15) < W)
    (hindex : Fits W (x.regs 10)) (hone : x.regs 16 = 1) (hzero : x.regs 17 = 0)
    (hrecord : x.regs 11 = r.word) (hseen : x.regs 12 = r.seen) (hgood : x.regs 13 = r.good)
    (hrecordFit : Fits W r.word) (hseenFit : Fits W r.seen) :
    let a := assignArrayLetter r (x.mem (x.regs 18 + x.regs 15))
      (wordBit (x.regs 10) (regionArrayDigitOffset (x.regs 4) (x.regs 5) (x.regs 15)))
    ∃ y, ExecWithin W regionArrayScanCode x y 24 ∧ y.regs 15 = x.regs 15 + 1 ∧
      y.regs 11 = a.word ∧ y.regs 12 = a.seen ∧ y.regs 13 = a.good ∧ y.mem = x.mem := by
  let k := x.regs 15
  let p := x.mem (x.regs 18 + k)
  let d := x.regs 4
  let b := x.regs 5
  let offset := regionArrayDigitOffset d b k
  have h1 : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hbit (j i : ℕ) : Fits W (wordBit j i) :=
    h1.of_le (Nat.le_of_lt_succ (word_bit_lt j i))
  have hpositionFit : Fits W p := hposition.trans (Nat.lt_two_pow_self (n := W))
  have hrem : Fits W (k % b) := hsizeFit.of_le ((Nat.mod_le ..).trans hk.le)
  have hdiv : Fits W (k / b) := hsizeFit.of_le ((Nat.div_le_self ..).trans hk.le)
  have hsub : Fits W (d - 1 - k / b) := by
    have hdb : d ≤ x.regs 14 := by
      have hb : 1 ≤ b := by
        by_contra! hb
        have hb0 : x.regs 5 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hb)
        rw [hsize, hb0, mul_zero] at hk
        omega
      rw [hsize]
      change d ≤ d * b
      simpa only [mul_one] using Nat.mul_le_mul_left d hb
    exact hsizeFit.of_le ((Nat.sub_le _ _).trans ((Nat.sub_le d 1).trans hdb))
  have hoffset : Fits W offset := hsizeFit.of_le (by rw [hsize]; exact (regionArrayDigitOffset_lt (hsize ▸ hk)).le)
  have hprod : Fits W ((d - 1 - k / b) * b) := hoffset.of_le (Nat.le_add_right ..)
  have hshift (v : ℕ) (hv : v < 2) : Fits W (v <<< p) := by
    rw [Fits, Nat.shiftLeft_eq]
    calc
      _ < 2 * 2 ^ p := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
      _ = 2 ^ (p + 1) := (pow_succ' _ _).symm
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hposition
  have hnext : Fits W (k + 1) := hsizeFit.of_le (by omega)
  have hindexShift := hindex.of_le (Nat.shiftRight_le (x.regs 10) offset)
  have hseenShift := hseenFit.of_le (Nat.shiftRight_le r.seen p)
  have hrecordShift := hrecordFit.of_le (Nat.shiftRight_le r.word p)
  have hletter := hbit (x.regs 10) offset
  have hseenBit := hbit r.seen p
  have hrecordBit := hbit r.word p
  have hmarkFit := hshift 1 (by decide)
  have hsetFit := hshift (wordBit (x.regs 10) offset) (word_bit_lt ..)
  have hnewMask := Nat.or_lt_two_pow hseenFit hmarkFit
  have hnewWord := Nat.or_lt_two_pow hrecordFit hsetFit
  have hz : Fits W 0 := Nat.two_pow_pos W
  dsimp only [offset, regionArrayDigitOffset, d, b, k, p] at hoffset hindexShift hletter hsetFit hnewWord
  unfold regionArrayScanCode
  dsimp only
  by_cases hnew : wordBit r.seen p = 0
  · dsimp only [p, k] at hnew
    unfold wordBit at hnew hletter hseenBit hsetFit hnewWord
    wram_exec [hone, hzero, hd, haddr, hrecord, hseen, hgood, hrem, hdiv, hsub, hprod,
      hoffset, hpositionFit, hindexShift, hseenShift, hletter, hseenBit, hnew, hmarkFit,
      hsetFit, hnewMask, hnewWord, hnext, k, p, d, b, offset, regionArrayDigitOffset]
    wram_simp [hone, hzero, hd, hrecord, hseen, hgood, assignArrayLetter, wordBit,
      hnew, offset, regionArrayDigitOffset, k, p, d, b]
  · by_cases hsame : wordBit r.word p = wordBit (x.regs 10) offset
    · dsimp only [p, k, offset, regionArrayDigitOffset, d, b] at hnew hsame
      unfold wordBit at hnew hsame hletter hseenBit hrecordBit
      wram_exec [hone, hzero, hd, haddr, hrecord, hseen, hgood, hrem, hdiv, hsub, hprod,
        hoffset, hpositionFit, hindexShift, hseenShift, hrecordShift, hletter, hseenBit,
        hrecordBit, hnew, hsame, hnext, k, p, d, b, offset, regionArrayDigitOffset]
      wram_simp [hone, hzero, hd, hrecord, hseen, hgood, assignArrayLetter, wordBit,
        hnew, hsame, offset, regionArrayDigitOffset, k, p, d, b]
    · dsimp only [p, k, offset, regionArrayDigitOffset, d, b] at hnew hsame
      unfold wordBit at hnew hsame hletter hseenBit hrecordBit
      wram_exec [hone, hzero, hd, haddr, hrecord, hseen, hgood, hrem, hdiv, hsub, hprod,
        hoffset, hpositionFit, hindexShift, hseenShift, hrecordShift, hletter, hseenBit,
        hrecordBit, hnew, hsame, hz, hnext, k, p, d, b, offset, regionArrayDigitOffset]
      wram_simp [hone, hzero, hd, hrecord, hseen, hgood, assignArrayLetter, wordBit,
        hnew, hsame, offset, regionArrayDigitOffset, k, p, d, b]


private theorem fits_shift_bit {W p v : ℕ} (hp : p < W) (hv : v < 2) : Fits W (v <<< p) := by
  rw [Fits, Nat.shiftLeft_eq]
  calc
    _ < 2 * 2 ^ p := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    _ = 2 ^ (p + 1) := (pow_succ' _ _).symm
    _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hp

private theorem scanArrayRecord_fits {W d wStar i sharedWord sharedMask : ℕ}
    {position : ℕ → ℕ} (hword : Fits W sharedWord) (hmask : Fits W sharedMask) :
    ∀ k, (∀ j < k, position j < W) →
      let r := scanArrayRecord position d wStar i sharedWord sharedMask k
      Fits W r.word ∧ Fits W r.seen := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨hword, hmask⟩
  | succ k ih =>
    intro h
    obtain ⟨hw, hm⟩ := ih (fun j hj => h j (by omega))
    have hp := h k (by omega)
    simp only [scanArrayRecord, assignArrayLetter]
    split
    · exact ⟨Nat.or_lt_two_pow hw (fits_shift_bit hp (word_bit_lt ..)),
        Nat.or_lt_two_pow hm (fits_shift_bit hp (by decide))⟩
    · split <;> exact ⟨hw, hm⟩

private abbrev ScanPreserved (j : Fin 32) : Prop :=
  j.val ≤ 10 ∨ j = 14 ∨ (16 ≤ j.val ∧ j.val ≤ 19) ∨ j = 26

private theorem regionArrayScan_preserves {j : Fin 32} (hj : ScanPreserved j) :
    regionArrayScanCode.Preserves j := by
  revert hj
  fin_cases j <;> decide

private theorem regionArrayStartScan_preserves {j : Fin 32} (hj : ScanPreserved j) :
    regionArrayStartScanCode.Preserves j := by
  revert hj
  fin_cases j <;> decide

private theorem regionArrayScanAllCode_exec {W : ℕ} {x : Data 32}
    (hW : 0 < W) (hd : x.regs 19 = x.regs 4 - 1) (hsize : x.regs 14 = x.regs 4 * x.regs 5)
    (hsizeFit : Fits W (x.regs 14)) (hindex : Fits W (x.regs 10))
    (hone : x.regs 16 = 1) (hzero : x.regs 17 = 0)
    (hshared : Fits W (x.regs 26)) (hmask : Fits W (x.regs 1))
    (hpositions : ∀ k < x.regs 14, Fits W (x.regs 18 + k) ∧ x.mem (x.regs 18 + k) < W) :
    let a := scanArrayRecord (fun k => x.mem (x.regs 18 + k)) (x.regs 4) (x.regs 5)
      (x.regs 10) (x.regs 26) (x.regs 1) (x.regs 14)
    ∃ y, ExecWithin W regionArrayScanAllCode x y (26 * x.regs 14 + 6) ∧
      y.regs 11 = a.word ∧ y.regs 12 = a.seen ∧ y.regs 13 = a.good ∧ y.mem = x.mem ∧
      ∀ j, ScanPreserved j → y.regs j = x.regs j := by
  let position := fun k => x.mem (x.regs 18 + k)
  let record := scanArrayRecord position (x.regs 4) (x.regs 5) (x.regs 10) (x.regs 26) (x.regs 1)
  let P (k : ℕ) (s : Data 32) :=
    s.regs 11 = (record k).word ∧ s.regs 12 = (record k).seen ∧ s.regs 13 = (record k).good ∧
    s.mem = x.mem ∧ (∀ j, ScanPreserved j → s.regs j = x.regs j)
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  let z := (((x.set 11 (x.regs 26)).set 12 (x.regs 1)).set 13 1).set 15 0
  have hz : ExecWithin W regionArrayStartScanCode x z 4 := by
    unfold regionArrayStartScanCode
    wram_exec [h0, h1]
  have hp : P (z.regs 15) z :=
    ⟨rfl, rfl, rfl, rfl, fun j hj => hz.regs_eq (regionArrayStartScan_preserves hj)⟩
  have hlimit (s : Data 32) (hs : P (s.regs 15) s) : s.regs 14 = x.regs 14 :=
    hs.2.2.2.2 14 (Or.inr (Or.inl rfl))
  have hstep (s : Data 32) (hs : P (s.regs 15) s) (hk : s.regs 15 < x.regs 14) :
      ∃ t, ExecWithin W regionArrayScanCode s t 24 ∧ P (s.regs 15 + 1) t ∧
        t.regs 15 = s.regs 15 + 1 := by
    obtain ⟨hs11, hs12, hs13, hmem, hregs⟩ := hs
    have h4 := hregs 4 (by decide)
    have h5 := hregs 5 (by decide)
    have h10 := hregs 10 (by decide)
    have h14 := hregs 14 (by decide)
    have h16 := hregs 16 (by decide)
    have h17 := hregs 17 (by decide)
    have h18 := hregs 18 (by decide)
    have h19 := hregs 19 (by decide)
    obtain ⟨haddr, hpos⟩ := hpositions _ hk
    obtain ⟨hw, hm⟩ := scanArrayRecord_fits hshared hmask (s.regs 15)
      (fun j hj => (hpositions j (hj.trans hk)).2)
    obtain ⟨t, ht, ht15, ht11, ht12, ht13, htmem⟩ :=
      regionArrayScanCode_exec hW (by rwa [h19, h4]) (by rwa [h14, h4, h5])
        (by rwa [h14]) (by rwa [h14]) (by rwa [h18]) (by rwa [h18, hmem])
        (by rwa [h10]) (h16.trans hone) (h17.trans hzero) hs11 hs12 hs13 hw hm
    rw [h18, hmem, h4, h5, h10] at ht11 ht12 ht13
    exact ⟨t, ht, ⟨ht11, ht12, ht13, htmem.trans hmem,
      fun j hj => (ht.regs_eq (regionArrayScan_preserves hj)).trans (hregs j hj)⟩, ht15⟩
  obtain ⟨y, hy, ⟨hy11, hy12, hy13, hymem, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (index := 15) (limit := 14) P hlimit hstep
      (x := z) (Nat.zero_le _) hp
  exact ⟨y, (hz.seq hy).mono (by change 4 + ((x.regs 14 - 0) * (24 + 2) + 2) ≤ _; omega),
    hy11, hy12, hy13, hymem, hyregs⟩


private theorem regionArrayReadCode_exec {W : ℕ} {x : Data 32} (hW : 0 < W)
    (hone : x.regs 16 = 1)
    (hread : x.regs 11 < x.regs 6 → Fits W (x.regs 11) ∧
      Fits W (x.regs 0 + x.regs 11 / W) ∧ Fits W (x.mem (x.regs 0 + x.regs 11 / W))) :
    ∃ y, ExecWithin W regionArrayReadCode x y 10 ∧ y.mem = x.mem ∧
      y.regs 28 = (if x.regs 13 = 1 ∧ x.regs 11 < x.regs 6 then
        readBit W (x.regs 0) (x.regs 11) x.mem else 0) := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  unfold regionArrayReadCode
  by_cases hg : x.regs 13 = 1
  · have hg' : (Cond.eq (13 : Fin 32) 16).Holds x := by simpa only [Cond.holds_eq, hone] using hg
    by_cases hi : x.regs 11 < x.regs 6
    · obtain ⟨hiFit, ha, hm⟩ := hread hi
      obtain ⟨y, he, ho, _, _, hmem, _⟩ :=
        read_bit_code_exec (dst := 28) (base := 0) (index := 11) (width := 20) (addr := 21)
          (offset := 22) (by decide) hW hiFit ha hm
      exact ⟨y, (Exec.branch_pos hg' (Exec.branch_pos (c := .lt 11 6) hi he)).within, hmem, by simpa [hg, hi] using ho⟩
    · exact ⟨x.set 28 0, (Exec.branch_pos hg' (Exec.branch_neg (c := .lt 11 6) hi (Exec.const h0))).within.mono (by decide),
        rfl, by simp [Data.set_regs, hi]⟩
  · have hg' : ¬ (Cond.eq (13 : Fin 32) 16).Holds x := by simpa only [Cond.holds_eq, hone] using hg
    exact ⟨x.set 28 0, (Exec.branch_neg hg' (Exec.const h0)).within.mono (by decide),
      rfl, by simp [Data.set_regs, hg]⟩

private abbrev RegionLoopPreserves (j : Fin 32) : Prop := ScanPreserved j ∧ j ≠ 10

private theorem regionArrayEntry_preserves {j : Fin 32} (hj : RegionLoopPreserves j) :
    regionArrayEntryCode.Preserves j := by
  revert hj
  fin_cases j <;> decide

private theorem regionArrayRead_preserves {j : Fin 32} (hj : ScanPreserved j) :
    regionArrayReadCode.Preserves j := by
  revert hj
  fin_cases j <;> decide

private theorem regionArrayWrite_preserves {j : Fin 32} (hj : ScanPreserved j) :
    regionArrayWriteCode.Preserves j := by
  revert hj
  fin_cases j <;> decide

/-- Input array entries read the reconstructed record when it is consistent and present. -/
def regionArrayValue (d wStar n sharedWord sharedMask : ℕ) (position : ℕ → ℕ)
    (database : ℕ → F2) (i : ℕ) : F2 :=
  let r := scanArrayRecord position d wStar i sharedWord sharedMask (d * wStar)
  if r.good = 1 ∧ r.word < n then database r.word else 0

private theorem regionArrayEntryCode_exec {W : ℕ} {x : Data 32}
    (hW : 0 < W) (hd : x.regs 19 = x.regs 4 - 1) (hsize : x.regs 14 = x.regs 4 * x.regs 5)
    (hsizeFit : Fits W (x.regs 14)) (hnext : Fits W (x.regs 10 + 1))
    (hone : x.regs 16 = 1) (hzero : x.regs 17 = 0)
    (hshared : Fits W (x.regs 26)) (hmask : Fits W (x.regs 1))
    (hpositions : ∀ k < x.regs 14, Fits W (x.regs 18 + k) ∧ x.mem (x.regs 18 + k) < W)
    (hdb : ∀ j < x.regs 6, Fits W j ∧ Fits W (x.regs 0 + j / W) ∧ Fits W (x.mem (x.regs 0 + j / W)))
    (houtAddr : Fits W (x.regs 8 + x.regs 10 / W)) (houtMem : Fits W (x.mem (x.regs 8 + x.regs 10 / W))) :
    let value := regionArrayValue (x.regs 4) (x.regs 5) (x.regs 6) (x.regs 26) (x.regs 1)
      (fun k => x.mem (x.regs 18 + k)) (fun j => (readBit W (x.regs 0) j x.mem : F2)) (x.regs 10)
    ∃ y, ExecWithin W regionArrayEntryCode x y (26 * x.regs 14 + 29) ∧
      y.regs 10 = x.regs 10 + 1 ∧ y.mem = writeBit W (x.regs 8) (x.regs 10) x.mem value.val ∧
      ∀ j, RegionLoopPreserves j → y.regs j = x.regs j := by
  have hindex := hnext.of_le (Nat.le_succ _)
  obtain ⟨s, hs, hs11, _, hs13, hsmem, hsregs⟩ :=
    regionArrayScanAllCode_exec hW hd hsize hsizeFit hindex hone hzero hshared hmask hpositions
  have hs0 := hsregs 0 (by decide)
  have hs6 := hsregs 6 (by decide)
  have hs16 := hsregs 16 (by decide)
  obtain ⟨t, ht, htmem, ht28⟩ := regionArrayReadCode_exec hW (hs16.trans hone) (by
    rw [hs6, hs0, hsmem]
    exact hdb (s.regs 11))
  rw [hs0, hs6, hsmem, hs11, hs13, hsize] at ht28
  have hvalue : t.regs 28 = (regionArrayValue (x.regs 4) (x.regs 5) (x.regs 6) (x.regs 26)
      (x.regs 1) (fun k => x.mem (x.regs 18 + k))
      (fun j => (readBit W (x.regs 0) j x.mem : F2)) (x.regs 10)).val := by
    rw [ht28, regionArrayValue]
    split <;> simp only [ZMod.val_zero, ZMod.val_natCast_of_lt (read_bit_lt ..)]
  have ht8 := (ht.regs_eq (regionArrayRead_preserves (j := 8) (by decide))).trans (hsregs 8 (by decide))
  have ht10 := (ht.regs_eq (regionArrayRead_preserves (j := 10) (by decide))).trans (hsregs 10 (by decide))
  have hbit : t.regs 28 < 2 := by rw [hvalue]; exact ZMod.val_lt _
  obtain ⟨u, hu, humem, _, _, _, _⟩ :=
    write_bit_code_exec (base := 8) (index := 10) (src := 28) (width := 20) (addr := 21)
      (offset := 22) (mask := 23) (word := 24) (by decide) hW (by rwa [ht10])
      (by rwa [ht8, ht10]) (by rwa [ht8, ht10, htmem, hsmem]) hbit
  change Exec W regionArrayWriteCode t u 12 at hu
  have hu10 := (hu.regs_eq (regionArrayWrite_preserves (j := 10) (by decide))).trans ht10
  have hu16 := (hu.regs_eq (regionArrayWrite_preserves (j := 16) (by decide))).trans
    ((ht.regs_eq (regionArrayRead_preserves (j := 16) (by decide))).trans (hs16.trans hone))
  let y := u.set 10 (x.regs 10 + 1)
  have hy : ExecWithin W (.op (.bin .add 10 10 16)) u y 1 := by wram_exec [hu10, hu16, hnext]
  have he : ExecWithin W regionArrayEntryCode x y (26 * x.regs 14 + 29) := by
    exact (hs.seq (ht.seq (hu.within.seq hy))).mono (by omega)
  rw [ht8, ht10, htmem, hsmem, hvalue] at humem
  exact ⟨y, he, rfl, humem, fun _ hj => he.regs_eq (regionArrayEntry_preserves hj)⟩


private theorem expandedSharedWord_lt (mask compact width : ℕ) :
    (Summaries.depositMask mask compact width).1 < 2 ^ width := by
  induction width with
  | zero => simp [Summaries.depositMask]
  | succ width ih =>
    simp only [Summaries.depositMask]
    split
    · exact ih.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
    · exact Nat.or_lt_two_pow (ih.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
        (fits_shift_bit (W := width + 1) (Nat.lt_succ_self _) (word_bit_lt ..))

private abbrev InputRegister (j : Fin 32) : Prop := j.val ≤ 9

private theorem regionArrayPrepare_preserves {j : Fin 32} (hj : InputRegister j) :
    regionArrayPrepareCode.Preserves j := by
  revert hj
  fin_cases j <;> decide

private theorem regionArrayClear_preserves {j : Fin 32} (hj : ScanPreserved j) :
    regionArrayClearCode.Preserves j := by
  revert hj
  fin_cases j <;> decide

/-- Word and address bounds for an array build. The database and geometry positions stay
outside the packed destination, which can start with arbitrary contents. -/
structure RegionArrayBounds (W : ℕ) (x : Data 32) : Prop where
  wordWidth : 0 < W
  rootWidth : x.regs 7 ≤ W
  rootWidthFit : Fits W (x.regs 7)
  sharedMaskFit : Fits W (x.regs 1)
  sharedWordFit : Fits W (x.regs 2)
  terminalCountFit : Fits W (x.regs 4)
  terminalSizeFit : Fits W (x.regs 4 * x.regs 5)
  entryCountFit : Fits W (x.regs 9)
  databaseLengthFit : Fits W (x.regs 6)
  databaseEndFit : Fits W (x.regs 0 + packedWordCount W (x.regs 6))
  geometryEndFit : Fits W (x.regs 3 + x.regs 4 + x.regs 4 * x.regs 5)
  outputEndFit : Fits W (x.regs 8 + packedWordCount W (x.regs 9))
  positionLt : ∀ k < x.regs 4 * x.regs 5, x.mem (x.regs 3 + x.regs 4 + k) < x.regs 7
  geometryOutside : ∀ k < x.regs 4 * x.regs 5,
    ¬ (Block.mk (x.regs 8) (packedWordCount W (x.regs 9))).Owns (x.regs 3 + x.regs 4 + k)
  databaseOutside : ∀ k < packedWordCount W (x.regs 6),
    ¬ (Block.mk (x.regs 8) (packedWordCount W (x.regs 9))).Owns (x.regs 0 + k)

private theorem regionArrayPrepareCode_exec {W : ℕ} {x : Data 32} (h : RegionArrayBounds W x) :
    ∃ z, ExecWithin W regionArrayPrepareCode x z (12 * x.regs 7 + 13) ∧
      z.regs 10 = 0 ∧ z.regs 14 = x.regs 4 * x.regs 5 ∧ z.regs 16 = 1 ∧ z.regs 17 = 0 ∧
      z.regs 18 = x.regs 3 + x.regs 4 ∧ z.regs 19 = x.regs 4 - 1 ∧
      z.regs 26 = (Summaries.depositMask (x.regs 1) (x.regs 2) (x.regs 7)).1 ∧ z.mem = x.mem ∧
      ∀ j, InputRegister j → z.regs j = x.regs j := by
  have hbank : Function.Injective regionArrayDepositBank := by decide
  have hex := Summaries.depositMaskCode_exec h.wordWidth (x.comap regionArrayDepositBank)
    h.rootWidth h.rootWidthFit h.sharedMaskFit h.sharedWordFit
  obtain ⟨s, hs, ⟨hs26, _, _, _, _, hsmem⟩, hframe⟩ := ExecWithin.rename_post hbank hex
  change ExecWithin W (Summaries.depositMaskCode.rename regionArrayDepositBank) x s (x.regs 7 * 12 + 7) at hs
  change s.regs 26 = (Summaries.depositMask (x.regs 1) (x.regs 2) (x.regs 7)).1 at hs26
  change s.mem = x.mem at hsmem
  have hs4 : s.regs 4 = x.regs 4 := hframe 4 (by decide)
  have hs5 : s.regs 5 = x.regs 5 := hframe 5 (by decide)
  have hs3 : s.regs 3 = x.regs 3 := hframe 3 (by decide)
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 : Fits W 1 := Nat.one_lt_two_pow h.wordWidth.ne'
  have h18 : Fits W (x.regs 3 + x.regs 4) := h.geometryEndFit.of_le (Nat.le_add_right ..)
  have h19 : Fits W (x.regs 4 - 1) := h.terminalCountFit.of_le (Nat.sub_le ..)
  have h14 := h.terminalSizeFit
  let z := (((((s.set 10 0).set 16 1).set 17 0).set 14 (x.regs 4 * x.regs 5)).set 18
    (x.regs 3 + x.regs 4)).set 19 (x.regs 4 - 1)
  have hz : ExecWithin W regionArraySetupCode s z 6 := by
    unfold regionArraySetupCode
    wram_exec [hs4, hs5, hs3, h0, h1, h14, h18, h19]
  have he : ExecWithin W regionArrayPrepareCode x z (12 * x.regs 7 + 13) :=
    (hs.seq hz).mono (by omega)
  exact ⟨z, he, rfl, rfl, rfl, rfl, rfl, rfl, hs26, hsmem,
    fun j hj => he.regs_eq (regionArrayPrepare_preserves hj)⟩

private theorem regionArrayClearCode_exec {W : ℕ} {x : Data 32}
    (hW : 0 < W) (hone : x.regs 16 = 1) (hzero : x.regs 17 = 0)
    (hcount : Fits W (x.regs 9)) (hend : Fits W (x.regs 8 + packedWordCount W (x.regs 9))) :
    ∃ z, ExecWithin W regionArrayClearCode x z (4 * packedWordCount W (x.regs 9) + 12) ∧
      z.mem = clear x.mem (x.regs 8) (packedWordCount W (x.regs 9)) ∧
      ∀ j, ScanPreserved j → z.regs j = x.regs j := by
  obtain ⟨s, hs, hs20, _, hsmem, hsregs⟩ :=
    packed_word_count_code_exec_within (dst := 20) (len := 9) (width := 21) (rem := 22)
      (scratch := 23) (by decide) hW hcount
  have hs8 : s.regs 8 = x.regs 8 := hsregs 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs16 : s.regs 16 = 1 := (hsregs 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
  have hs17 : s.regs 17 = 0 := (hsregs 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero
  let t := (s.set 20 (x.regs 8 + packedWordCount W (x.regs 9))).set 21 (x.regs 8)
  have ht : ExecWithin W (.seq (.op (.bin .add 20 8 20)) (.op (.copy 21 8))) s t 2 := by
    wram_exec [hs8, hs20, hend]
  have hstop : t.regs 20 = x.regs 8 + packedWordCount W (x.regs 9) := rfl
  have hstart : t.regs 21 = x.regs 8 := rfl
  obtain hclear := zeroFill_exec (cur := 21) (stop := 20) (zero := 17) (one := 16)
    (x := t) (by decide) (by decide) (by decide) hs17 hs16
    (by rw [hstop, hstart]; omega) (hstop.symm ▸ hend)
  rw [hstart, hstop, Nat.add_sub_cancel_left] at hclear
  let z : Data 32 := ⟨Function.update t.regs 21 (x.regs 8 + packedWordCount W (x.regs 9)),
    clear t.mem (x.regs 8) (packedWordCount W (x.regs 9))⟩
  have he : ExecWithin W regionArrayClearCode x z (4 * packedWordCount W (x.regs 9) + 12) :=
    ((hs.seq ht).seq hclear.within).mono (by omega)
  exact ⟨z, he, congrArg (fun mem => clear mem (x.regs 8) (packedWordCount W (x.regs 9))) hsmem,
    fun j hj => he.regs_eq (regionArrayClear_preserves hj)⟩


private theorem scanArrayRecord_congr {position position' : ℕ → ℕ} {d wStar i sw sm k : ℕ}
    (h : ∀ j < k, position j = position' j) :
    scanArrayRecord position d wStar i sw sm k = scanArrayRecord position' d wStar i sw sm k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scanArrayRecord]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem regionArrayValue_congr {position position' : ℕ → ℕ} {database database' : ℕ → F2}
    {d wStar n sw sm i : ℕ}
    (hposition : ∀ k < d * wStar, position k = position' k)
    (hdb : ∀ j < n, database j = database' j) :
    regionArrayValue d wStar n sw sm position database i =
      regionArrayValue d wStar n sw sm position' database' i := by
  unfold regionArrayValue
  dsimp only
  rw [scanArrayRecord_congr hposition]
  split
  · rename_i h
    exact hdb _ h.2
  · rfl

private def arrayWrittenPrefix {n : ℕ} (value : Bits n) (count : ℕ) : Bits n :=
  fun i => if i.val < count then value i else 0

private theorem arrayWrittenPrefix_succ {n : ℕ} (value : Bits n) (i : Fin n) :
    Function.update (arrayWrittenPrefix value i.val) i (value i) = arrayWrittenPrefix value (i.val + 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [arrayWrittenPrefix]
  · rw [Function.update_of_ne h]
    have := Fin.val_ne_of_ne h
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [arrayWrittenPrefix, hlt]

private theorem pack_zero_get {W length : ℕ} (k : ℕ) (hk : k < (pack W (0 : Bits length)).length) :
    (pack W (0 : Bits length))[k] = 0 := by
  rw [get_elem_pack _ _ hk]
  unfold wordOfBits
  apply Finset.sum_eq_zero
  intro i _
  simp [chunkBits]

/-- The reference array for the position words that begin after the terminal masks. -/
def regionArrayBits (x : Data 32) (database : Bits (x.regs 6)) : Bits (x.regs 9) :=
  fun i => regionArrayValue (x.regs 4) (x.regs 5) (x.regs 6)
    (Summaries.depositMask (x.regs 1) (x.regs 2) (x.regs 7)).1 (x.regs 1)
    (fun k => x.mem (x.regs 3 + x.regs 4 + k))
    (fun j => if hj : j < x.regs 6 then database ⟨j, hj⟩ else 0) i.val

/-- Construct the entire packed input array and preserve every word outside its span. -/
theorem regionArrayCode_execWithin {W : ℕ} {x : Data 32} {database : Bits (x.regs 6)}
    (h : RegionArrayBounds W x) (hdb : Block.HoldsList (x.regs 0) (pack W database) x.mem) :
    ∃ y, ExecWithin W regionArrayCode x y
        (12 * x.regs 7 + 4 * packedWordCount W (x.regs 9) +
          x.regs 9 * (26 * (x.regs 4 * x.regs 5) + 31) + 27) ∧
      Block.HoldsList (x.regs 8) (pack W (regionArrayBits x database)) y.mem ∧
      (∀ a, ¬(Block.mk (x.regs 8) (packedWordCount W (x.regs 9))).Owns a → y.mem a = x.mem a) ∧
      ∀ j : Fin 32, j.val ≤ 9 → y.regs j = x.regs j := by
  let size := x.regs 4 * x.regs 5
  let count := x.regs 9
  let base := x.regs 8
  let value := regionArrayBits x database
  let block := Block.mk base (packedWordCount W count)
  let shared := (Summaries.depositMask (x.regs 1) (x.regs 2) (x.regs 7)).1
  obtain ⟨z, hz, hz10, hz14, hz16, hz17, hz18, hz19, hz26, hzmem, hzregs⟩ := regionArrayPrepareCode_exec h
  have hz8 := hzregs 8 (by decide)
  have hz9 := hzregs 9 (by decide)
  obtain ⟨c, hc, hcmem, hcregs⟩ := regionArrayClearCode_exec h.wordWidth hz16 hz17
    (by rw [hz9]; exact h.entryCountFit) (by rw [hz8, hz9]; exact h.outputEndFit)
  have hc10 := (hcregs 10 (by decide)).trans hz10
  have hc14 := (hcregs 14 (by decide)).trans hz14
  have hc16 := (hcregs 16 (by decide)).trans hz16
  have hc17 := (hcregs 17 (by decide)).trans hz17
  have hc18 := (hcregs 18 (by decide)).trans hz18
  have hc19 := (hcregs 19 (by decide)).trans hz19
  have hc26 := (hcregs 26 (by decide)).trans hz26
  have hcin (j : Fin 32) (hj : InputRegister j) : c.regs j = x.regs j :=
    (hcregs j (Or.inl (hj.trans (by decide)))).trans (hzregs j hj)
  rw [hzmem, hz8, hz9] at hcmem
  let P (i : ℕ) (s : Data 32) :=
    Block.HoldsList base (pack W (arrayWrittenPrefix value i)) s.mem ∧
    (∀ a, ¬block.Owns a → s.mem a = x.mem a) ∧
    (∀ j, RegionLoopPreserves j → s.regs j = c.regs j)
  have hstart : P (c.regs 10) c := by
    rw [hc10]
    refine ⟨?_, fun a ha => (congrFun hcmem a).trans (clear_of_not_owns ha), fun _ _ => rfl⟩
    have hp : arrayWrittenPrefix value 0 = 0 := by funext i; simp [arrayWrittenPrefix]
    rw [hp]
    intro i
    have hi : i.val < packedWordCount W count := by
      have hi := i.isLt
      exact hi.trans_le (length_pack h.wordWidth (0 : Bits count)).le
    change c.mem (base + i.val) = (pack W (0 : Bits count))[i.val]
    rw [hcmem, pack_zero_get]
    exact clear_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  have hlimit (s : Data 32) (hs : P (s.regs 10) s) : s.regs 9 = count :=
    (hs.2.2 9 (by decide)).trans (hcin 9 (by decide))
  have hbody (s : Data 32) (hs : P (s.regs 10) s) (hi : s.regs 10 < count) :
      ∃ t, ExecWithin W regionArrayEntryCode s t (26 * size + 29) ∧ P (s.regs 10 + 1) t ∧
        t.regs 10 = s.regs 10 + 1 := by
    obtain ⟨hpack, hmem, hregs⟩ := hs
    let i : Fin count := ⟨s.regs 10, hi⟩
    have hs0 := (hregs 0 (by decide)).trans (hcin 0 (by decide))
    have hs1 := (hregs 1 (by decide)).trans (hcin 1 (by decide))
    have hs4 := (hregs 4 (by decide)).trans (hcin 4 (by decide))
    have hs5 := (hregs 5 (by decide)).trans (hcin 5 (by decide))
    have hs6 := (hregs 6 (by decide)).trans (hcin 6 (by decide))
    have hs8 := (hregs 8 (by decide)).trans (hcin 8 (by decide))
    have hs14 := (hregs 14 (by decide)).trans hc14
    have hs16 := (hregs 16 (by decide)).trans hc16
    have hs17 := (hregs 17 (by decide)).trans hc17
    have hs18 := (hregs 18 (by decide)).trans hc18
    have hs19 := (hregs 19 (by decide)).trans hc19
    have hs26 := (hregs 26 (by decide)).trans hc26
    have hposition (k : ℕ) (hk : k < size) :
        s.mem (x.regs 3 + x.regs 4 + k) = x.mem (x.regs 3 + x.regs 4 + k) :=
      hmem _ (h.geometryOutside k hk)
    have hdbIndex (j : ℕ) (hj : j < x.regs 6) : j / W < (pack W database).length :=
      div_lt_pack_length h.wordWidth database ⟨j, hj⟩
    have hdbMem (j : ℕ) (hj : j < x.regs 6) :
        s.mem (x.regs 0 + j / W) = x.mem (x.regs 0 + j / W) :=
      hmem _ (h.databaseOutside _ ((hdbIndex j hj).trans_le (length_pack h.wordWidth database).le))
    have hindex : i.val / W < (pack W (arrayWrittenPrefix value i.val)).length :=
      div_lt_pack_length h.wordWidth (arrayWrittenPrefix value i.val) i
    have hindex' := hindex.trans_le (length_pack h.wordWidth (arrayWrittenPrefix value i.val)).le
    have haddr : Fits W (base + i.val / W) := h.outputEndFit.of_le (Nat.add_le_add_left hindex'.le _)
    have hword : Fits W (s.mem (base + i.val / W)) := by
      rw [hpack.get _ hindex]
      exact pack_fits _ (List.getElem_mem hindex)
    have hshared : Fits W shared := (expandedSharedWord_lt ..).trans_le (Nat.pow_le_pow_right two_pos h.rootWidth)
    obtain ⟨t, ht, ht10, htmem, htregs⟩ := regionArrayEntryCode_exec h.wordWidth
      (by rw [hs19, hs4]) (by rw [hs14, hs4, hs5]) (by rw [hs14]; exact h.terminalSizeFit)
      (h.entryCountFit.of_le (Nat.succ_le_of_lt hi)) hs16 hs17 (by rwa [hs26]) (by rw [hs1]; exact h.sharedMaskFit)
      (by
        intro k hk
        rw [hs14] at hk
        rw [hs18, hposition k hk]
        exact ⟨h.geometryEndFit.of_le (Nat.add_le_add_left hk.le _), (h.positionLt k hk).trans_le h.rootWidth⟩)
      (by
        intro j hj
        rw [hs6] at hj
        rw [hs0, hdbMem j hj]
        have hj' := hdbIndex j hj
        refine ⟨h.databaseLengthFit.of_le hj.le, h.databaseEndFit.of_le (Nat.add_le_add_left
          (hj'.le.trans (length_pack h.wordWidth database).le) _), ?_⟩
        rw [hdb.get _ hj']
        exact pack_fits _ (List.getElem_mem hj'))
      (by rwa [hs8]) (by rwa [hs8])
    rw [hs14] at ht
    rw [hs8, hs4, hs5, hs6, hs26, hs1, hs18, hs0] at htmem
    have hvalue : regionArrayValue (x.regs 4) (x.regs 5) (x.regs 6) shared (x.regs 1)
        (fun k => s.mem (x.regs 3 + x.regs 4 + k))
        (fun j => (readBit W (x.regs 0) j s.mem : F2)) i.val = value i := by
      apply regionArrayValue_congr hposition
      intro j hj
      have hread : readBit W (x.regs 0) j s.mem = readBit W (x.regs 0) j x.mem := by
        unfold readBit
        rw [hdbMem j hj]
      rw [hread, read_bit_of_pack h.wordWidth hdb ⟨j, hj⟩, dite_eq_left hj, ZMod.natCast_zmod_val]
    rw [show s.regs 10 = i.val from rfl, hvalue] at htmem
    refine ⟨t, ht, ⟨?_, ?_, fun j hj => (htregs j hj).trans (hregs j hj)⟩, ht10⟩
    · rw [htmem, ← arrayWrittenPrefix_succ value i]
      exact holds_pack_write_bit h.wordWidth hpack i (value i)
    · intro a ha
      rw [htmem, write_bit_outside_word _ (fun he => ha (by
        rw [he]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hindex' _⟩))]
      exact hmem a ha
  obtain ⟨y, hy, ⟨hresult, hframe, hyregs⟩, _⟩ :=
    ExecWithin.loop_count (index := 10) (limit := 9) P hlimit hbody (x := c)
      (by rw [hc10]; exact Nat.zero_le _) hstart
  refine ⟨y, ?_, ?_, hframe, ?_⟩
  · apply (hz.seq (hc.seq hy)).mono
    rw [hz9, hc10, Nat.sub_zero]
    change 12 * x.regs 7 + 13 + (4 * packedWordCount W count + 12 +
      (count * (26 * size + 29 + 2) + 2)) ≤ _
    simp only [count, size, Nat.add_assoc, Nat.reduceAdd]
    omega
  · have heq : arrayWrittenPrefix value count = value := by
      funext i
      exact ite_eq_left i.isLt
    rwa [heq] at hresult
  · intro j hj
    exact (hyregs j ⟨Or.inl (hj.trans (by decide)), by
      intro he; subst j; exact (by decide : ¬(10 : Fin 32).val ≤ 9) hj⟩).trans (hcin j hj)


private theorem wordBit_of_testBit (v i : ℕ) :
    wordBit v i = if v.testBit i then 1 else 0 := by
  rw [test_bit_eq_decide_word_bit]
  have h := word_bit_lt v i
  by_cases h1 : wordBit v i = 1
  · simp [h1]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem wordBit_or_shift_other {a v p j : ℕ} (hv : v < 2) (hjp : j ≠ p) :
    wordBit (a ||| (v <<< p)) j = wordBit a j := by
  rw [wordBit_of_testBit, wordBit_of_testBit a, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : p ≤ j
  · have hzero : v.testBit (j - p) = false := by
      exact Nat.testBit_lt_two_pow (hv.trans_le (by
        simpa only [pow_one] using Nat.pow_le_pow_right two_pos (show 1 ≤ j - p by omega)))
    simp [hzero]
  · simp [h]

private theorem wordBit_or_shift_same {a v p : ℕ} (hv : v < 2) (ha : wordBit a p = 0) :
    wordBit (a ||| (v <<< p)) p = v := by
  have ha' : a.testBit p = false := by simp [test_bit_eq_decide_word_bit, ha]
  rw [wordBit_of_testBit, Nat.testBit_or, Nat.testBit_shiftLeft, ha']
  simp only [Bool.false_or, le_refl, decide_true, Nat.sub_self, Bool.true_and, Nat.testBit_zero,
    Nat.mod_eq_of_lt hv, decide_eq_true_eq]
  split <;> omega

private theorem wordBit_lt_width {a width j : ℕ} (ha : a < 2 ^ width) (hj : width ≤ j) :
    wordBit a j = 0 := by
  rw [wordBit_of_testBit, Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos hj))]
  rfl

private theorem expandedSharedWord_zero (mask compact width p : ℕ) (hp : wordBit mask p = 0) :
    wordBit (Summaries.depositMask mask compact width).1 p = 0 := by
  induction width with
  | zero => simp [Summaries.depositMask, wordBit]
  | succ width ih =>
    simp only [Summaries.depositMask]
    split
    · exact ih
    · rename_i h
      have hne : p ≠ width := fun he => h (he ▸ hp)
      rw [wordBit_or_shift_other (word_bit_lt ..) hne]
      exact ih

private def ArrayCovered (position : ℕ → ℕ) (sharedMask k p : ℕ) : Prop :=
  wordBit sharedMask p = 1 ∨ ∃ j < k, position j = p

private def ArrayAgrees (position letter : ℕ → ℕ) (sharedWord sharedMask k z : ℕ) : Prop :=
  (∀ p, wordBit sharedMask p = 1 → wordBit z p = wordBit sharedWord p) ∧
    ∀ j < k, wordBit z (position j) = letter j

private structure ScanCorrect (position letter : ℕ → ℕ) (sharedWord sharedMask k : ℕ)
    (r : ArrayRecord) : Prop where
  coverage : ∀ p, wordBit r.seen p = 1 ↔ ArrayCovered position sharedMask k p
  unset : ∀ p, ¬ArrayCovered position sharedMask k p → wordBit r.word p = 0
  agrees : ∀ z, ArrayAgrees position letter sharedWord sharedMask k z ↔
    r.good = 1 ∧ ∀ p, ArrayCovered position sharedMask k p → wordBit z p = wordBit r.word p

private theorem arrayCovered_succ {position : ℕ → ℕ} {sm k p : ℕ} :
    ArrayCovered position sm (k + 1) p ↔ ArrayCovered position sm k p ∨ position k = p := by
  unfold ArrayCovered
  constructor
  · rintro (h | ⟨j, hj, he⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hj' : j < k
      · exact Or.inl (Or.inr ⟨j, hj', he⟩)
      · exact Or.inr ((show j = k by omega) ▸ he)
  · rintro ((h | ⟨j, hj, he⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, by omega, he⟩
    · exact Or.inr ⟨k, by omega, h⟩

private theorem arrayAgrees_succ {position letter : ℕ → ℕ} {sw sm k z : ℕ} :
    ArrayAgrees position letter sw sm (k + 1) z ↔
      ArrayAgrees position letter sw sm k z ∧ wordBit z (position k) = letter k := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun j hj => h.2 j (by omega)⟩, h.2 k (Nat.lt_succ_self k)⟩
  · rintro ⟨h, hlast⟩
    refine ⟨h.1, fun j hj => ?_⟩
    by_cases hj' : j < k
    · exact h.2 j hj'
    · rwa [show j = k by omega]

private theorem ScanCorrect.step {position letter : ℕ → ℕ} {sw sm k : ℕ} {r : ArrayRecord}
    (h : ScanCorrect position letter sw sm k r) (hl : letter k < 2) :
    ScanCorrect position letter sw sm (k + 1) (assignArrayLetter r (position k) (letter k)) := by
  let p := position k
  change ScanCorrect position letter sw sm (k + 1) (assignArrayLetter r p (letter k))
  have hvisited : wordBit r.seen p = 0 ↔ ¬ArrayCovered position sm k p := by
    rw [← h.coverage p]
    have hbit := word_bit_lt r.seen p
    omega
  by_cases hnew : wordBit r.seen p = 0
  · have hn := hvisited.mp hnew
    have hp := h.unset p hn
    unfold assignArrayLetter
    simp only [ite_eq_left hnew]
    have hbitAt : wordBit (r.word ||| (letter k <<< p)) p = letter k := wordBit_or_shift_same hl hp
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [arrayCovered_succ]
      by_cases hj : j = p
      · subst j
        simp [wordBit_or_shift_same (a := r.seen) (v := 1) (by decide) hnew, p]
      · exact (by
          rw [wordBit_or_shift_other (by decide : (1 : ℕ) < 2) hj, h.coverage]
          simp [show position k ≠ j from Ne.symm hj])
    · intro j hj
      have hj' := not_or.mp (mt arrayCovered_succ.mpr hj)
      rw [wordBit_or_shift_other hl (Ne.symm hj'.2)]
      exact h.unset j hj'.1
    · intro z
      rw [arrayAgrees_succ, h.agrees]
      constructor
      · rintro ⟨⟨hg, hz⟩, hlast⟩
        refine ⟨hg, fun j hj => ?_⟩
        by_cases hq : j = p
        · subst j
          exact hlast.trans hbitAt.symm
        · rw [wordBit_or_shift_other hl hq]
          exact hz j ((arrayCovered_succ.mp hj).resolve_right (Ne.symm hq))
      · rintro ⟨hg, hz⟩
        refine ⟨⟨hg, fun j hj => ?_⟩, ?_⟩
        · have hq : j ≠ p := fun he => hn (he ▸ hj)
          have hz' := hz j (arrayCovered_succ.mpr (Or.inl hj))
          rwa [wordBit_or_shift_other hl hq] at hz'
        · exact (hz p (arrayCovered_succ.mpr (Or.inr rfl))).trans hbitAt
  · have hprev := not_not.mp (mt hvisited.mpr hnew)
    have hcover (j : ℕ) : ArrayCovered position sm (k + 1) j ↔ ArrayCovered position sm k j := by
      rw [arrayCovered_succ]
      exact or_iff_left_of_imp (fun he => he ▸ hprev)
    unfold assignArrayLetter
    simp only [ite_eq_right hnew]
    by_cases hsame : wordBit r.word p = letter k
    · simp only [ite_eq_left hsame]
      refine ⟨fun j => (h.coverage j).trans (hcover j).symm,
        fun j hj => h.unset j (mt (hcover j).mpr hj), ?_⟩
      intro z
      rw [arrayAgrees_succ, h.agrees]
      simp only [hcover]
      constructor
      · exact And.left
      · intro hz
        exact ⟨hz, (hz.2 p hprev).trans hsame⟩
    · simp only [ite_eq_right hsame]
      refine ⟨fun j => (h.coverage j).trans (hcover j).symm,
        fun j hj => h.unset j (mt (hcover j).mpr hj), ?_⟩
      intro z
      rw [arrayAgrees_succ, h.agrees]
      simp only [hcover]
      constructor
      · rintro ⟨⟨_, hz⟩, hlast⟩
        exact (hsame ((hz p hprev).symm.trans hlast)).elim
      · intro hz
        exact (Nat.zero_ne_one hz.1).elim

private theorem scanArrayRecord_correct {position : ℕ → ℕ} {d wStar i sw sm : ℕ}
    (hzero : ∀ p, wordBit sm p = 0 → wordBit sw p = 0) (k : ℕ) :
    ScanCorrect position (fun j => wordBit i (regionArrayDigitOffset d wStar j)) sw sm k
      (scanArrayRecord position d wStar i sw sm k) := by
  induction k with
  | zero =>
    refine ⟨fun p => ?_, fun p hp => ?_, fun z => ?_⟩
    · simp [ArrayCovered, scanArrayRecord]
    · apply hzero
      have h := word_bit_lt sm p
      have h' : wordBit sm p ≠ 1 := fun he => hp (Or.inl he)
      omega
    · simp [ArrayAgrees, scanArrayRecord, ArrayCovered]
  | succ k ih => exact ih.step (word_bit_lt ..)

private theorem terminalMajorCoordinate {d wStar : ℕ} (ν : Fin d) (u : Fin wStar) :
    ν.val * wStar + u.val < d * wStar := by
  calc
    _ < ν.val * wStar + wStar := Nat.add_lt_add_left u.isLt _
    _ = (ν.val + 1) * wStar := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ d * wStar := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ν.isLt)

private theorem regionArrayDigitOffset_apply {d wStar : ℕ} (ν : Fin d) (u : Fin wStar) :
    regionArrayDigitOffset d wStar (ν.val * wStar + u.val) = (Fin.rev ν).val * wStar + u.val := by
  have hw := Nat.zero_lt_of_lt u.isLt
  unfold regionArrayDigitOffset
  rw [Nat.add_comm (ν.val * wStar) u.val, Nat.add_mul_div_right _ _ hw,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt u.isLt, Nat.mod_eq_of_lt u.isLt, zero_add,
    Nat.sub_sub, Nat.add_comm 1 ν.val, Fin.val_rev]

private theorem terminalDigit_bit {d wStar : ℕ} (i : Fin ((2 ^ wStar) ^ d))
    (ν : Fin d) (u : Fin wStar) :
    (TwoBuild.bitCode.symm (finFunctionFinEquiv.symm i (Fin.rev ν)) u).val =
      wordBit i.val (regionArrayDigitOffset d wStar (ν.val * wStar + u.val)) := by
  let a := i.val / (2 ^ wStar) ^ (Fin.rev ν).val
  have hcode : (finFunctionFinEquiv.symm i (Fin.rev ν)).val = a % 2 ^ wStar := rfl
  have hval : (TwoBuild.bitCode.symm (finFunctionFinEquiv.symm i (Fin.rev ν)) u).val =
      wordBit (a % 2 ^ wStar) u.val := by
    rw [TwoBuild.bitCode_symm_apply, hcode, wordBit_of_testBit]
    split <;> rfl
  have hmod : wordBit (a % 2 ^ wStar) u.val = wordBit a u.val := by
    rw [wordBit_of_testBit, wordBit_of_testBit a, Nat.testBit_mod_two_pow]
    simp [u.isLt]
  rw [hval, hmod, regionArrayDigitOffset_apply, word_bit_eq_div_mod, word_bit_eq_div_mod]
  unfold a
  have hpow : (2 ^ wStar) ^ (Fin.rev ν).val * 2 ^ u.val = 2 ^ ((Fin.rev ν).val * wStar + u.val) := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm wStar]
  rw [Nat.div_div_eq_div_mul, hpow]

private theorem extendDatabase_bitsOfWord {n val : ℕ} (db : Bits n)
    (h : val < 2 ^ lagrangeWidth (firstTreeStage n)) :
    DepirTwo.extendDatabase (TwoBuild.record n) db (bitsOfWord (lagrangeWidth (firstTreeStage n)) val) =
      if hv : val < n then db ⟨val, hv⟩ else 0 := by
  classical
  let z := bitsOfWord (lagrangeWidth (firstTreeStage n)) val
  have hcode : (TwoBuild.bitCode z).val = val := by
    rw [TwoBuild.bitCode_val]
    exact word_of_bits_bits_of_word _ _ h
  have heq (i : Fin n) : TwoBuild.record n i = z ↔ i.val = val := by
    constructor
    · intro hi
      rw [← TwoBuild.bitCode_record_val i, hi, hcode]
    · intro hi
      apply TwoBuild.bitCode.injective
      exact Fin.ext (by rw [TwoBuild.bitCode_record_val i, hcode, hi])
  unfold DepirTwo.extendDatabase
  change (∑ i : Fin n, if TwoBuild.record n i = z then db i else 0) = _
  by_cases hv : val < n
  · rw [dite_eq_left hv]
    let i : Fin n := ⟨val, hv⟩
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left ((heq i).mpr rfl)
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext ((heq j).mp h)))
    · simp
  · rw [dite_eq_right hv]
    exact Finset.sum_eq_zero (fun i _ => ite_eq_right (fun h => hv ((heq i).mp h ▸ i.isLt)))

/-- The decoded root mask and terminal positions for the accepted tabulation pair. -/
structure RegionArrayGeometry (x : Data 32) {jStar : ℕ}
    {labels : TruncationLabels (firstTreeStage (x.regs 6)) jStar}
    (p : TabulationPair F2 labels) : Prop where
  terminalCount : x.regs 4 = truncationBlocks (firstTreeStage (x.regs 6)) jStar
  terminalWidth : x.regs 5 = lagrangeWidth jStar
  rootWidth : x.regs 7 = lagrangeWidth (firstTreeStage (x.regs 6))
  entryCount : x.regs 9 = (2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage (x.regs 6)) jStar
  sharedMaskFits : x.regs 1 < 2 ^ lagrangeWidth (firstTreeStage (x.regs 6))
  sharedMaskBit : ∀ a : Fin (lagrangeWidth (firstTreeStage (x.regs 6))),
    wordBit (x.regs 1) a.val = 1 ↔ a ∈ (labels.path p.1).sharedPositions
  sharedLetterBit : ∀ a : (labels.path p.1).sharedPositions,
    wordBit (Summaries.depositMask (x.regs 1) (x.regs 2) (x.regs 7)).1 a.val.val = (p.2 a).val
  terminalPosition : ∀ (ν : Fin (truncationBlocks (firstTreeStage (x.regs 6)) jStar))
    (u : Fin (lagrangeWidth jStar)), x.mem (x.regs 3 + x.regs 4 + (ν.val * lagrangeWidth jStar + u.val)) =
      ((labels.path p.1).terminalEmbedding ν u).val

/-- The constructed array is the frozen high-first tabulation input. The path's validity
makes the fiber a singleton when the shared and terminal letters agree. -/
theorem regionArrayBits_eq_regionTablesHigh {x : Data 32} {jStar : ℕ}
    {labels : TruncationLabels (firstTreeStage (x.regs 6)) jStar}
    (S : BlockSummaryFamily F2 labels) (p : TabulationPair F2 labels)
    (hpath : (labels.path p.1).Valid) (hg : RegionArrayGeometry x p)
    (db : Bits (x.regs 6)) (i : Fin (x.regs 9)) :
    regionArrayBits x db i =
      (regionTablesHigh S p (DepirTwo.extendDatabase (TwoBuild.record (x.regs 6)) db)
        TwoBuild.bitCode).1 (Fin.cast hg.entryCount i) := by
  let n := x.regs 6
  let width := lagrangeWidth (firstTreeStage n)
  let wStar := lagrangeWidth jStar
  let d := truncationBlocks (firstTreeStage n) jStar
  let path := labels.path p.1
  let index := Fin.cast hg.entryCount i
  let words : Fin d → Bits wStar := fun ν => TwoBuild.bitCode.symm (finFunctionFinEquiv.symm index (Fin.rev ν))
  let position := fun k => x.mem (x.regs 3 + d + k)
  let sw := (Summaries.depositMask (x.regs 1) (x.regs 2) (x.regs 7)).1
  let sm := x.regs 1
  let letter := fun k => wordBit i.val (regionArrayDigitOffset d wStar k)
  let r := scanArrayRecord position d wStar i.val sw sm (d * wStar)
  have hw : 0 < wStar := by
    change 0 < 2 ^ (jStar + 1) - 1
    have hp := Nat.one_lt_two_pow (n := jStar + 1) (by omega)
    omega
  have hcoordinates (k : ℕ) (hk : k < d * wStar) :
      ∃ (ν : Fin d) (u : Fin wStar), k = ν.val * wStar + u.val := by
    have hν : k / wStar < d := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hk)
    exact ⟨⟨k / wStar, hν⟩, ⟨k % wStar, Nat.mod_lt _ hw⟩, (Nat.div_add_mod' _ _).symm⟩
  have hposition (ν : Fin d) (u : Fin wStar) : position (ν.val * wStar + u.val) =
      (path.terminalEmbedding ν u).val := by
    simpa only [position, d, hg.terminalCount] using hg.terminalPosition ν u
  have hletter (ν : Fin d) (u : Fin wStar) : letter (ν.val * wStar + u.val) = (words ν u).val :=
    (terminalDigit_bit index ν u).symm
  have hagrees (z : Bits width) : ArrayAgrees position letter sw sm (d * wStar) (wordOfBits z) ↔
      (fun a : path.sharedPositions => z a.val) = p.2 ∧ TreeServers.terminalRecord path z = words := by
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · funext a
        apply ZMod.val_injective 2
        have h := hz.1 a.val.val ((hg.sharedMaskBit a.val).mpr a.property)
        rwa [word_bit_word_of_bits, dite_eq_left a.val.isLt, hg.sharedLetterBit a] at h
      · funext ν u
        apply ZMod.val_injective 2
        have h := hz.2 _ (terminalMajorCoordinate ν u)
        rwa [hposition, hletter, word_bit_word_of_bits, dite_eq_left (path.terminalEmbedding ν u).isLt] at h
    · rintro ⟨hs, ht⟩
      constructor
      · intro a ha
        have hal : a < width := by
          by_contra! h
          exact Nat.zero_ne_one ((wordBit_lt_width hg.sharedMaskFits h).symm.trans ha)
        let b : path.sharedPositions := ⟨⟨a, hal⟩, (hg.sharedMaskBit ⟨a, hal⟩).mp ha⟩
        rw [word_bit_word_of_bits, dite_eq_left hal]
        exact (congrArg ZMod.val (congrFun hs b)).trans (hg.sharedLetterBit b).symm
      · intro k hk
        obtain ⟨ν, u, rfl⟩ := hcoordinates k hk
        rw [hposition, hletter, word_bit_word_of_bits, dite_eq_left (path.terminalEmbedding ν u).isLt]
        exact congrArg ZMod.val (congrFun (congrFun ht ν) u)
  have hr := scanArrayRecord_correct (position := position) (d := d) (wStar := wStar) (i := i.val)
    (expandedSharedWord_zero (x.regs 1) (x.regs 2) (x.regs 7)) (d * wStar)
  have hrword : r.word < 2 ^ width := by
    have hsw : Fits width sw := by
      unfold sw
      rw [hg.rootWidth]
      exact expandedSharedWord_lt ..
    exact (scanArrayRecord_fits hsw hg.sharedMaskFits (d * wStar) (by
      intro k hk
      obtain ⟨ν, u, rfl⟩ := hcoordinates k hk
      rw [hposition]
      exact (path.terminalEmbedding ν u).isLt)).1
  rw [regionTablesHigh_array]
  unfold regionArrayBits
  rw [hg.terminalCount, hg.terminalWidth]
  change regionArrayValue d wStar n sw sm position (fun j => if hj : j < n then db ⟨j, hj⟩ else 0) i.val =
    TreeServers.fiberArray p (DepirTwo.extendDatabase (TwoBuild.record n) db) words
  unfold regionArrayValue
  change (if r.good = 1 ∧ r.word < n then (if hj : r.word < n then db ⟨r.word, hj⟩ else 0) else 0) = _
  by_cases hgood : r.good = 1
  · let z := bitsOfWord width r.word
    have hzcode : wordOfBits z = r.word := word_of_bits_bits_of_word _ _ hrword
    have hzMatch : ArrayAgrees position letter sw sm (d * wStar) (wordOfBits z) := by
      rw [hzcode]
      exact (hr.agrees _).mpr ⟨hgood, fun _ _ => rfl⟩
    obtain ⟨hzShared, hzTerminal⟩ := (hagrees z).mp hzMatch
    rw [← hzTerminal, TreeServers.fiber_array_eq_of_record p hpath _ hzShared]
    rw [extendDatabase_bitsOfWord db hrword]
    by_cases hn : r.word < n
    · rw [ite_eq_left ⟨hgood, hn⟩]
    · rw [ite_eq_right (fun h => hn h.2), dite_eq_right hn]
  · rw [ite_eq_right (fun h => hgood h.1), TreeServers.fiber_array_eq_zero_of_no_record p _ words]
    rintro ⟨z, hzShared, hzTerminal⟩
    exact hgood ((hr.agrees _).mp ((hagrees z).mpr ⟨hzShared, hzTerminal⟩)).1

end DesignPIR.Lib.TwoServers
