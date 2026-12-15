import DesignPIR.Lib.RAddr.WideLiftMasks
import DesignPIR.Lib.SummariesAlt.ReadNodeBounded

/-! # Parse a root node prefix when its lifted mask takes two words -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries

open private nodePrefixSetup_exec nodePrefixChildCode_exec from DesignPIR.Lib.Summaries.ReadNodePrefix
open private bound_renamed exec_comap bound_readField bound_nodeChild from
  DesignPIR.Lib.SummariesAlt.ReadNodeBounded

private def wideNodePrefixLiftBank : Fin 17 → Fin 38 :=
  ![3, 11, 5, 4, 1, 2, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

private theorem wideNodePrefixLiftBank_inj : wideNodePrefixLiftBank.Injective := by decide

private def wideNodePrefixCheckCode : Code Basis.standard 38 :=
  .seq (.op (Op.bin .and 0 20 36)) <|
  .branch (.lt 4 6) (wideLiftMasksCode.rename wideNodePrefixLiftBank) (.op (.const 0 0))

/-- The pivot and the one-word child masks retain the original prefix representation.
The lifted mask occupies r3 and r11, low word first. The cursor in r10 advances to
the first lowering row. -/
def wideReadNodePrefixCode : Code Basis.standard 38 :=
  .seq (readFieldCode.rename nodePrefixPivotBank) <|
  .seq nodePrefixSetupCode <|
  .seq (nodePrefixChildCode false) <|
  .seq (nodePrefixChildCode true) wideNodePrefixCheckCode

/-- The prefix decoder's bound is quadratic in the stage. -/
def wideReadNodePrefixTime (j : ℕ) : ℕ :=
  14 * (j + 2) + 2 * (j * (14 * (j + 1) + 19)) + 71

private theorem wideNodePrefixCheck_exec {W : ℕ} (x : Data 38)
    (w : ℕ) (hprev : x.regs 5 = w) (hwidth : x.regs 6 = 2 * w + 1) (hW : w < W)
    (hleft : x.regs 1 < 2 ^ w) (hright : x.regs 2 < 2 ^ w)
    (validLeft validRight : Bool) (hl : x.regs 20 = validLeft.toNat) (hr : x.regs 36 = validRight.toNat) :
    ∃ y, ExecWithin W wideNodePrefixCheckCode x y 42 ∧
      y.regs 0 = (if x.regs 4 < x.regs 6 then (validLeft && validRight).toNat else 0) ∧
      (x.regs 4 < x.regs 6 →
        twoWordValue W (y.regs 3) (y.regs 11) = liftedPositionMask w (x.regs 4) (x.regs 1) (x.regs 2) ∧
        Fits W (y.regs 3) ∧ Fits W (y.regs 11)) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 4 = x.regs 4 ∧
      y.regs 5 = x.regs 5 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 0 → (∀ k, wideNodePrefixLiftBank k ≠ i) → y.regs i = x.regs i := by
  let flags := (validLeft && validRight).toNat
  have hflag : x.regs 20 &&& x.regs 36 = flags := by
    rw [hl, hr]
    cases validLeft <;> cases validRight <;> rfl
  have hflagFit : Fits W (x.regs 20 &&& x.regs 36) := by
    rw [hflag]
    have hone : Fits W 1 := Nat.one_lt_two_pow (by omega)
    exact hone.of_le (by cases validLeft <;> cases validRight <;> decide)
  let a := x.set 0 flags
  have ha : Exec W (.op (Op.bin .and 0 20 36)) x a 1 := by
    simpa only [a, BinOp.eval, hflag] using
      (Exec.bin (f := .and) (x := x) (d := 0) (i := 20) (j := 36) hflagFit)
  by_cases hp : x.regs 4 < x.regs 6
  · have hcond : (Cond.lt (4 : Fin 38) 6).Holds a := by simpa [a, Cond.Holds, Data.set_regs] using hp
    have hpow : (2 : ℕ) ^ W = 2 ^ (W - 1) * 2 := by
      rw [← pow_succ, show W - 1 + 1 = W by omega]
    have hfit : Fits W (2 * w + 1) := by
      rw [Fits, hpow]
      have hw := Nat.lt_two_pow_self (n := W - 1)
      omega
    obtain ⟨b, hb, hpost, hframe⟩ := ExecWithin.rename_post wideNodePrefixLiftBank_inj
      (wideLiftMasksCode_exec (a.comap wideNodePrefixLiftBank)
        (by change Fits W (2 * a.regs 5 + 1); simpa [a, Data.set_regs, hprev] using hfit)
        (by change 2 * a.regs 5 + 1 ≤ 2 * W; simp [a, Data.set_regs, hprev]; omega)
        (by change a.regs 4 < 2 * a.regs 5 + 1; simpa [a, Data.set_regs, hprev, ← hwidth] using hp)
        (by change a.regs 1 < 2 ^ a.regs 5; simpa [a, Data.set_regs, hprev] using hleft)
        (by change a.regs 2 < 2 ^ a.regs 5; simpa [a, Data.set_regs, hprev] using hright))
    obtain ⟨hbLo, hbHi, hbMask, hb5, hb4, hb1, hb2, hbm⟩ := hpost
    change twoWordValue W (b.regs 3) (b.regs 11) =
      liftedPositionMask (a.regs 5) (a.regs 4) (a.regs 1) (a.regs 2) at hbMask
    change b.regs 1 = a.regs 1 at hb1
    change b.regs 2 = a.regs 2 at hb2
    change b.regs 4 = a.regs 4 at hb4
    change b.regs 5 = a.regs 5 at hb5
    refine ⟨b, ha.within.seq (hb.branch_pos hcond), ?_, ?_, ?_, ?_, ?_, ?_, hbm, ?_⟩
    · simpa [a, Data.set_regs, flags, hp] using hframe 0 (by decide)
    · intro _
      exact ⟨by simpa [a, Data.set_regs, hprev] using hbMask, hbLo, hbHi⟩
    · simpa [a, Data.set_regs] using hb1
    · simpa [a, Data.set_regs] using hb2
    · simpa [a, Data.set_regs] using hb4
    · simpa [a, Data.set_regs] using hb5
    · intro i hi hn
      simpa [a, Data.set_regs, hi] using hframe i hn
  · have hcond : ¬ (Cond.lt (4 : Fin 38) 6).Holds a := by simpa [a, Cond.Holds, Data.set_regs] using hp
    let b := a.set 0 0
    have hset : Exec (B := Basis.standard) W (.op (.const 0 0)) a b 1 := Exec.const (Nat.two_pow_pos _)
    refine ⟨b, (ha.within.seq (hset.within.branch_neg hcond)).mono (by decide), ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp [b, Data.set_regs, hp]
    · intro h
      exact (hp h).elim
    · simp [b, a, Data.set_regs]
    · simp [b, a, Data.set_regs]
    · simp [b, a, Data.set_regs]
    · simp [b, a, Data.set_regs]
    · intro i hi _
      simp [b, a, Data.set_regs, hi]

set_option maxHeartbeats 1000000 in
/-- On valid input the two-word lift agrees with the logical prefix decoder. The
only memory operations read addresses belonging to the original prefix. -/
theorem wideReadNodePrefixCode_bounded {W L j : ℕ} (x : Data 38)
    (hpWidth : j + 2 ≤ W) (hwidth : lagrangeWidth j < W)
    (h5 : x.regs 5 = lagrangeWidth j) (h6 : x.regs 6 = lagrangeWidth (j + 1))
    (h7 : x.regs 7 = j + 1) (h8 : x.regs 8 = j) (h12 : x.regs 12 = j + 2)
    (hEnd : Fits W (x.regs 10 + (j + 2) + 2 * (j * (j + 1))))
    (hmem : ∀ i < (j + 2) + 2 * (j * (j + 1)),
      Fits W (x.regs 9 + (x.regs 10 + i) / W) ∧
      Fits W (x.mem (x.regs 9 + (x.regs 10 + i) / W)))
    (hbound : ∀ i < (j + 2) + 2 * (j * (j + 1)), x.regs 9 + (x.regs 10 + i) / W < L) :
    let result := decodeNodePrefix (fun p c => readField W (x.regs 9) p c x.mem) j (x.regs 10)
    ∃ y, ExecBounded W L wideReadNodePrefixCode x y (wideReadNodePrefixTime j) ∧
      y.regs 0 = result.isSome.toNat ∧
      (∀ row, result = some row → y.regs 4 = row.pivot ∧ y.regs 1 = row.leftAnswer ∧
        y.regs 2 = row.rightAnswer ∧ twoWordValue W (y.regs 3) (y.regs 11) = row.liftedAnswer ∧
        Fits W (y.regs 3) ∧ Fits W (y.regs 11)) ∧
      y.regs 5 = x.regs 5 ∧ y.regs 6 = x.regs 6 ∧ y.regs 7 = x.regs 7 ∧ y.regs 8 = x.regs 8 ∧
      y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 + (j + 2) + 2 * (j * (j + 1)) ∧ y.mem = x.mem := by
  let size := j * (j + 1)
  let startL := x.regs 10 + (j + 2)
  let startR := startL + size
  let left := readChildState W (x.regs 9) startL (j + 1) (lagrangeWidth j) x.mem j
  let right := readChildState W (x.regs 9) startR (j + 1) (lagrangeWidth j) x.mem j
  let pivot := readField W (x.regs 9) (x.regs 10) (j + 2) x.mem
  have hW : 0 < W := by omega
  have hw : lagrangeWidth j ≤ W := hwidth.le
  have hj : Fits W j :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hpl : Fits W startL := hEnd.of_le (by dsimp [startL]; omega)
  have hpr : Fits W startR := hEnd.of_le (by dsimp [startR, startL, size]; omega)
  have hsize : Fits W size := hEnd.of_le (by dsimp [size]; omega)
  have hpMem : ∀ i < j + 2, Fits W (x.regs 9 + (x.regs 10 + i) / W) ∧
      Fits W (x.mem (x.regs 9 + (x.regs 10 + i) / W)) := by
    intro i hi
    exact hmem i (by omega)
  have hlMem : ∀ i < size, Fits W (x.regs 9 + (startL + i) / W) ∧
      Fits W (x.mem (x.regs 9 + (startL + i) / W)) := by
    intro i hi
    simpa only [startL, Nat.add_assoc] using hmem (j + 2 + i) (by dsimp [size] at hi; omega)
  have hrMem : ∀ i < size, Fits W (x.regs 9 + (startR + i) / W) ∧
      Fits W (x.mem (x.regs 9 + (startR + i) / W)) := by
    intro i hi
    simpa only [startR, startL, Nat.add_assoc] using
      hmem (j + 2 + size + i) (by dsimp [size] at hi ⊢; omega)
  obtain ⟨a, ha, hpost, hfa⟩ := ExecWithin.rename_post nodePrefixPivotBank_inj
    (readFieldCode_exec hW (x.comap nodePrefixPivotBank)
      (by change x.regs 12 ≤ W; rwa [h12])
      (by change Fits W (x.regs 10 + x.regs 12); rwa [h12])
      (by change ∀ i < x.regs 12, _; rwa [h12]))
  obtain ⟨ha4, ha9, ha10, ha12, ham⟩ := hpost
  change a.regs 4 = readField W (x.regs 9) (x.regs 10) (x.regs 12) x.mem at ha4
  rw [h12] at ha4
  change a.regs 4 = pivot at ha4
  change a.regs 9 = x.regs 9 at ha9
  change a.regs 10 = x.regs 10 at ha10
  change a.regs 12 = x.regs 12 at ha12
  have ha5 := hfa 5 (by decide)
  have ha6 := hfa 6 (by decide)
  have ha7 := hfa 7 (by decide)
  have ha8 := hfa 8 (by decide)
  obtain ⟨b, hb, hb37, hb10, hbm, hfb⟩ := nodePrefixSetup_exec a
    (by rwa [ha8, ha7, h8, h7]) (by rwa [ha10, ha12, h12])
  rw [ha8, ha7, h8, h7] at hb37
  change b.regs 37 = size at hb37
  rw [ha10, ha12, h12] at hb10
  change b.regs 10 = startL at hb10
  have hb4 := (hfb 4 (by decide) (by decide)).trans ha4
  have hb5 := (hfb 5 (by decide) (by decide)).trans (ha5.trans h5)
  have hb6 := (hfb 6 (by decide) (by decide)).trans (ha6.trans h6)
  have hb7 := (hfb 7 (by decide) (by decide)).trans (ha7.trans h7)
  have hb8 := (hfb 8 (by decide) (by decide)).trans (ha8.trans h8)
  have hb9 := (hfb 9 (by decide) (by decide)).trans ha9
  have hbmem := hbm.trans ham
  obtain ⟨c, hc, hc20, hc1, hc10, hcm, hc5, hc7, hc8, hc9, hfc⟩ :=
    nodePrefixChildCode_exec hW false b (by rwa [hb5]) (by rw [hb7]; omega) (by rwa [hb8])
      (by rw [hb37, hb8, hb7]) (by rwa [hb10, hb37])
      (by rwa [hb37, hb10, hb9, hbmem])
  change c.regs 20 = _ at hc20
  change c.regs 1 = _ at hc1
  rw [hb9, hb10, hb7, hb5, hbmem, hb8] at hc20 hc1
  change c.regs 20 = left.valid.toNat at hc20
  change c.regs 1 = left.mask at hc1
  rw [hb10, hb37] at hc10
  change c.regs 10 = startR at hc10
  have hc4 := (hfc 4 (by decide) (by decide)).trans hb4
  have hc6 := (hfc 6 (by decide) (by decide)).trans hb6
  have hc37 := (hfc 37 (by decide) (by decide)).trans hb37
  rw [hb5] at hc5
  rw [hb7] at hc7
  rw [hb8] at hc8
  rw [hb9] at hc9
  have hcmem := hcm.trans hbmem
  obtain ⟨d, hd, hd36, hd2, hd10, hdm, hd5, hd7, hd8, hd9, hfd⟩ :=
    nodePrefixChildCode_exec hW true c (by rwa [hc5]) (by rw [hc7]; omega) (by rwa [hc8])
      (by rw [hc37, hc8, hc7]) (by rw [hc10, hc37]; exact hEnd.of_le (by dsimp [startR, startL, size]; omega))
      (by rwa [hc37, hc10, hc9, hcmem])
  change d.regs 36 = _ at hd36
  change d.regs 2 = _ at hd2
  rw [hc9, hc10, hc7, hc5, hcmem, hc8] at hd36 hd2
  change d.regs 36 = right.valid.toNat at hd36
  change d.regs 2 = right.mask at hd2
  rw [hc10, hc37] at hd10
  have hd10' : d.regs 10 = x.regs 10 + (j + 2) + 2 * size := by dsimp [startR, startL] at hd10; omega
  have hd4 := (hfd 4 (by decide) (by decide)).trans hc4
  have hd6 := (hfd 6 (by decide) (by decide)).trans hc6
  have hd20 := (hfd 20 (by decide) (by decide)).trans hc20
  have hd1 := (hfd 1 (by decide) (by decide)).trans hc1
  rw [hc5] at hd5
  rw [hc7] at hd7
  rw [hc8] at hd8
  rw [hc9] at hd9
  have hdmem := hdm.trans hcmem
  obtain ⟨y, hy, hy0, hy3, hy1, hy2, hy4, hy5, hym, hfy⟩ :=
    wideNodePrefixCheck_exec d (lagrangeWidth j) hd5 (hd6.trans (lagrangeWidth_successor j))
      hwidth (by rw [hd1]; exact readChildState_mask_lt ..)
      (by rw [hd2]; exact readChildState_mask_lt ..) left.valid right.valid hd20 hd36
  rw [hd4, hd6] at hy0 hy3
  rw [hd1, hd2] at hy3
  rw [hd1] at hy1
  rw [hd2] at hy2
  rw [hd4] at hy4
  have haBound : ExecBounded W L (readFieldCode.rename nodePrefixPivotBank) x a (14 * x.regs 12 + 5) := by
    obtain ⟨steps, hSteps, hExec⟩ := ha
    refine ⟨steps, hSteps, bound_renamed nodePrefixPivotBank_inj hExec ?_⟩
    apply bound_readField (exec_comap nodePrefixPivotBank_inj hExec)
    intro i hi
    change i < x.regs 12 at hi
    rw [h12] at hi
    exact hbound i (by omega)
  have hcBound : ExecBounded W L (nodePrefixChildCode false) b c (b.regs 8 * (14 * b.regs 7 + 19) + 11) := by
    obtain ⟨steps, hSteps, hExec⟩ := hc
    refine ⟨steps, hSteps, (bound_nodeChild false hExec ?_).1⟩
    intro i hi
    rw [hb8, hb7] at hi
    rw [hb9, hb10]
    simpa only [startL, Nat.add_assoc] using hbound (j + 2 + i) (by omega)
  have hdBound : ExecBounded W L (nodePrefixChildCode true) c d (c.regs 8 * (14 * c.regs 7 + 19) + 11) := by
    obtain ⟨steps, hSteps, hExec⟩ := hd
    refine ⟨steps, hSteps, (bound_nodeChild true hExec ?_).1⟩
    intro i hi
    rw [hc8, hc7] at hi
    rw [hc9, hc10]
    simpa only [startR, startL, Nat.add_assoc] using
      hbound (j + 2 + size + i) (by dsimp [size] at *; omega)
  have htotal : ExecBounded W L wideReadNodePrefixCode x y (wideReadNodePrefixTime j) := by
    unfold wideReadNodePrefixCode wideReadNodePrefixTime
    have hsetup : ExecBounded W L nodePrefixSetupCode a b 2 :=
      ExecBounded.of_execWithin_regOnly (by decide) hb.within
    have hcheck : ExecBounded W L wideNodePrefixCheckCode d y 42 :=
      ExecBounded.of_execWithin_regOnly (by decide) hy
    refine (haBound.seq (hsetup.seq (hcBound.seq (hdBound.seq hcheck)))).mono ?_
    rw [h12, hb8, hb7, hc8, hc7]
    omega
  refine ⟨y, htotal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hym.trans hdmem⟩
  · rw [decodeNodePrefix_readChildState, hy0]
    change (if pivot < lagrangeWidth (j + 1) then (left.valid && right.valid).toNat else 0) =
      (if pivot < lagrangeWidth (j + 1) ∧ left.valid ∧ right.valid then some _ else none).isSome.toNat
    by_cases hp : pivot < lagrangeWidth (j + 1)
    · cases left.valid <;> cases right.valid <;> simp [hp]
    · simp [hp]
  · intro row hrow
    rw [decodeNodePrefix_readChildState] at hrow
    change (if pivot < lagrangeWidth (j + 1) ∧ left.valid ∧ right.valid then
      some (⟨pivot, left.mask, right.mask, liftedPositionMask (lagrangeWidth j) pivot left.mask right.mask⟩ : DecodedNodePrefix)
      else none) = some row at hrow
    split at hrow
    · rename_i hp
      cases hrow
      exact ⟨hy4, hy1, hy2, (hy3 hp.1).1, (hy3 hp.1).2.1, (hy3 hp.1).2.2⟩
    · contradiction
  · exact (hy5.trans hd5).trans h5.symm
  · exact ((hfy 6 (by decide) (by decide)).trans hd6).trans h6.symm
  · exact ((hfy 7 (by decide) (by decide)).trans hd7).trans h7.symm
  · exact ((hfy 8 (by decide) (by decide)).trans hd8).trans h8.symm
  · exact (hfy 9 (by decide) (by decide)).trans hd9
  · exact (hfy 10 (by decide) (by decide)).trans hd10'

/-- The same prefix execution with just the word-fitting hypotheses on the reads. -/
theorem wideReadNodePrefixCode_exec {W j : ℕ} (x : Data 38)
    (hpWidth : j + 2 ≤ W) (hwidth : lagrangeWidth j < W)
    (h5 : x.regs 5 = lagrangeWidth j) (h6 : x.regs 6 = lagrangeWidth (j + 1))
    (h7 : x.regs 7 = j + 1) (h8 : x.regs 8 = j) (h12 : x.regs 12 = j + 2)
    (hEnd : Fits W (x.regs 10 + (j + 2) + 2 * (j * (j + 1))))
    (hmem : ∀ i < (j + 2) + 2 * (j * (j + 1)),
      Fits W (x.regs 9 + (x.regs 10 + i) / W) ∧
      Fits W (x.mem (x.regs 9 + (x.regs 10 + i) / W))) :
    let result := decodeNodePrefix (fun p c => readField W (x.regs 9) p c x.mem) j (x.regs 10)
    ∃ y, ExecWithin W wideReadNodePrefixCode x y (wideReadNodePrefixTime j) ∧
      y.regs 0 = result.isSome.toNat ∧
      (∀ row, result = some row → y.regs 4 = row.pivot ∧ y.regs 1 = row.leftAnswer ∧
        y.regs 2 = row.rightAnswer ∧ twoWordValue W (y.regs 3) (y.regs 11) = row.liftedAnswer ∧
        Fits W (y.regs 3) ∧ Fits W (y.regs 11)) ∧
      y.regs 5 = x.regs 5 ∧ y.regs 6 = x.regs 6 ∧ y.regs 7 = x.regs 7 ∧ y.regs 8 = x.regs 8 ∧
      y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 + (j + 2) + 2 * (j * (j + 1)) ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hpost⟩ := wideReadNodePrefixCode_bounded (L := 2 ^ W) x
    hpWidth hwidth h5 h6 h7 h8 h12 hEnd hmem (fun i hi => (hmem i hi).1)
  exact ⟨y, hy.toExecWithin, hpost⟩

end DesignPIR.Lib.RAddr
