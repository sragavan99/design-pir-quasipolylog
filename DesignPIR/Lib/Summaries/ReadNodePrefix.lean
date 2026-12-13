import DesignPIR.Lib.Summaries.LiftMasks

/-! Read the pivot and both child position lists of a packed stage label. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- The data from the packed pivot and child-position fields. -/
structure DecodedNodePrefix where
  pivot : ℕ
  leftAnswer : ℕ
  rightAnswer : ℕ
  liftedAnswer : ℕ

/-- The logical prefix parser forms the initial current answer set. -/
def decodeNodePrefix (read : TraceFieldReader) (j start : ℕ) : Option DecodedNodePrefix := do
  let pivot := read start (j + 2)
  if pivot ≥ lagrangeWidth (j + 1) then none else do
    let leftStart := start + (j + 2)
    let leftFields := List.ofFn fun i : Fin j => read (leftStart + i.val * (j + 1)) (j + 1)
    let left ← decodeChildSlots (lagrangeWidth j) leftFields
    let rightStart := leftStart + j * (j + 1)
    let rightFields := List.ofFn fun i : Fin j => read (rightStart + i.val * (j + 1)) (j + 1)
    let right ← decodeChildSlots (lagrangeWidth j) rightFields
    let w := lagrangeWidth j
    let lifted := positionMask (pivot :: (left.map (cyclePosition w pivot 0)) ++
      (right.map (cyclePosition w pivot 1)))
    return ⟨pivot, positionMask left, positionMask right, lifted⟩

theorem lagrangeWidth_successor (j : ℕ) : lagrangeWidth (j + 1) = 2 * lagrangeWidth j + 1 := by
  unfold lagrangeWidth
  rw [pow_succ]
  have := Nat.two_pow_pos (j + 1)
  omega

/-- The prefix parser can be run using the packed scan masks without storing position lists. -/
theorem decodeNodePrefix_readChildState (W base start j : ℕ) (mem : ℕ → ℕ) :
    let leftStart := start + (j + 2)
    let rightStart := leftStart + j * (j + 1)
    let pivot := readField W base start (j + 2) mem
    let left := readChildState W base leftStart (j + 1) (lagrangeWidth j) mem j
    let right := readChildState W base rightStart (j + 1) (lagrangeWidth j) mem j
    decodeNodePrefix (fun p c => readField W base p c mem) j start =
      if pivot < lagrangeWidth (j + 1) ∧ left.valid ∧ right.valid then
        some (⟨pivot, left.mask, right.mask, liftedPositionMask (lagrangeWidth j) pivot left.mask right.mask⟩ : DecodedNodePrefix)
      else none := by
  dsimp only
  let leftStart := start + (j + 2)
  let rightStart := leftStart + j * (j + 1)
  let pivot := readField W base start (j + 2) mem
  let leftFields := List.ofFn fun i : Fin j => readField W base (leftStart + i.val * (j + 1)) (j + 1) mem
  let rightFields := List.ofFn fun i : Fin j => readField W base (rightStart + i.val * (j + 1)) (j + 1) mem
  let left := readChildState W base leftStart (j + 1) (lagrangeWidth j) mem j
  let right := readChildState W base rightStart (j + 1) (lagrangeWidth j) mem j
  have hl : left.valid = (decodeChildSlots (lagrangeWidth j) leftFields).isSome ∧
      ∀ ps, decodeChildSlots (lagrangeWidth j) leftFields = some ps → left.mask = positionMask ps :=
    readChildState_agrees W base leftStart (j + 1) (lagrangeWidth j) j mem
  have hr : right.valid = (decodeChildSlots (lagrangeWidth j) rightFields).isSome ∧
      ∀ ps, decodeChildSlots (lagrangeWidth j) rightFields = some ps → right.mask = positionMask ps :=
    readChildState_agrees W base rightStart (j + 1) (lagrangeWidth j) j mem
  change _ = if pivot < lagrangeWidth (j + 1) ∧ left.valid ∧ right.valid then
    some (⟨pivot, left.mask, right.mask, liftedPositionMask (lagrangeWidth j) pivot left.mask right.mask⟩ : DecodedNodePrefix)
    else none
  unfold decodeNodePrefix
  change (if lagrangeWidth (j + 1) ≤ pivot then none else
      (decodeChildSlots (lagrangeWidth j) leftFields).bind fun ps =>
        (decodeChildSlots (lagrangeWidth j) rightFields).bind fun qs => some
          (⟨pivot, positionMask ps, positionMask qs,
          positionMask (pivot :: (ps.map (cyclePosition (lagrangeWidth j) pivot 0)) ++
            (qs.map (cyclePosition (lagrangeWidth j) pivot 1)))⟩ : DecodedNodePrefix)) = _
  by_cases hp : pivot < lagrangeWidth (j + 1)
  · rw [ite_eq_right (Nat.not_le_of_lt hp), hl.1, hr.1]
    cases hleft : decodeChildSlots (lagrangeWidth j) leftFields with
    | none => simp
    | some ps =>
      cases hright : decodeChildSlots (lagrangeWidth j) rightFields with
      | none => simp
      | some qs =>
        have hps := (decodeChildSlots_sound hleft).2.1
        have hqs := (decodeChildSlots_sound hright).2.1
        rw [hl.2 _ hleft, hr.2 _ hright, liftedPositionMask_eq _ _ _ _ hps hqs]
        simp [hp]
  · simp [Nat.le_of_not_gt hp, hp]

def nodePrefixPivotBank : Fin 11 → Fin 38 := ![4, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19]
private def nodePrefixFlag (right : Bool) : Fin 38 := if right then 36 else 20
private def nodePrefixMask (right : Bool) : Fin 38 := if right then 2 else 1

def nodePrefixChildBank (right : Bool) : Fin 22 → Fin 38 :=
  ![nodePrefixFlag right, 21, 22, nodePrefixMask right, 23, 5, 24, 25, 26, 9, 10,
    7, 8, 27, 28, 29, 30, 31, 32, 33, 34, 35]

private def nodePrefixLiftBank : Fin 14 → Fin 38 :=
  ![3, 5, 4, 1, 2, 20, 21, 22, 23, 24, 25, 26, 27, 28]

theorem nodePrefixPivotBank_inj : nodePrefixPivotBank.Injective := by decide
theorem nodePrefixChildBank_inj (right : Bool) : (nodePrefixChildBank right).Injective := by
  cases right <;> decide
private theorem nodePrefixLiftBank_inj : nodePrefixLiftBank.Injective := by decide

def nodePrefixSetupCode : Code Basis.standard 38 :=
  .seq (.op (Op.bin .mul 37 8 7)) (.op (Op.bin .add 10 10 12))

def nodePrefixChildCode (right : Bool) : Code Basis.standard 38 :=
  .seq (readChildSlotsCode.rename (nodePrefixChildBank right)) (.op (Op.bin .add 10 10 37))

def nodePrefixCheckCode : Code Basis.standard 38 :=
  .seq (.op (Op.bin .and 0 20 36)) <|
  .branch (.lt 4 6) (liftMasksCode.rename nodePrefixLiftBank) (.op (.const 0 0))

/-- Registers `5` and `6` hold preceding and current widths, `7` is the child-slot
width, `8` is the slot count, `9` and `10` are the packed base and bit cursor, and
`12` is the pivot width. The outputs are validity (`0`), both child masks (`1`, `2`),
the lifted mask (`3`) and pivot (`4`). The cursor advances to the lowering rows. -/
def readNodePrefixCode : Code Basis.standard 38 :=
  .seq (readFieldCode.rename nodePrefixPivotBank) <|
  .seq nodePrefixSetupCode <|
  .seq (nodePrefixChildCode false) <|
  .seq (nodePrefixChildCode true) nodePrefixCheckCode

private theorem nodePrefixSetup_exec {W : ℕ} (x : Data 38)
    (hmul : Fits W (x.regs 8 * x.regs 7)) (hadd : Fits W (x.regs 10 + x.regs 12)) :
    ∃ y, Exec W nodePrefixSetupCode x y 2 ∧ y.regs 37 = x.regs 8 * x.regs 7 ∧
      y.regs 10 = x.regs 10 + x.regs 12 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 10 → i ≠ 37 → y.regs i = x.regs i := by
  unfold nodePrefixSetupCode
  wram_exec [hmul, hadd]
  wram_simp
  intro i hi hj
  simp [Data.set_regs, hi, hj]

private theorem nodePrefixChildCode_exec {W : ℕ} (hW : 0 < W) (right : Bool) (x : Data 38)
    (hbound : x.regs 5 ≤ W) (hwidth : x.regs 7 ≤ W) (hcnt : Fits W (x.regs 8))
    (hsize : x.regs 37 = x.regs 8 * x.regs 7) (hEnd : Fits W (x.regs 10 + x.regs 37))
    (hmem : ∀ i < x.regs 37, Fits W (x.regs 9 + (x.regs 10 + i) / W) ∧
      Fits W (x.mem (x.regs 9 + (x.regs 10 + i) / W))) :
    let result := readChildState W (x.regs 9) (x.regs 10) (x.regs 7) (x.regs 5) x.mem (x.regs 8)
    ∃ y, ExecWithin W (nodePrefixChildCode right) x y (x.regs 8 * (14 * x.regs 7 + 19) + 11) ∧
      y.regs (nodePrefixFlag right) = result.valid.toNat ∧ y.regs (nodePrefixMask right) = result.mask ∧
      y.regs 10 = x.regs 10 + x.regs 37 ∧ y.mem = x.mem ∧
      y.regs 5 = x.regs 5 ∧ y.regs 7 = x.regs 7 ∧ y.regs 8 = x.regs 8 ∧ y.regs 9 = x.regs 9 ∧
      ∀ i, i ≠ 10 → (∀ k, nodePrefixChildBank right k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨a, ha, hpost, hframe⟩ := ExecWithin.rename_post (nodePrefixChildBank_inj right)
    (readChildSlotsCode_exec hW (x.comap (nodePrefixChildBank right)) hbound hwidth hcnt
      (by change Fits W (x.regs 10 + x.regs 8 * x.regs 7); rwa [← hsize])
      (by change ∀ i < x.regs 8 * x.regs 7, _; rwa [← hsize]))
  obtain ⟨haFlag, haMask, ha5, ha9, ha10, ha7, ha8, ham⟩ := hpost
  change a.regs (nodePrefixFlag right) =
    (readChildState W (x.regs 9) (x.regs 10) (x.regs 7) (x.regs 5) x.mem (x.regs 8)).valid.toNat at haFlag
  change a.regs (nodePrefixMask right) =
    (readChildState W (x.regs 9) (x.regs 10) (x.regs 7) (x.regs 5) x.mem (x.regs 8)).mask at haMask
  change a.regs 5 = x.regs 5 at ha5
  change a.regs 7 = x.regs 7 at ha7
  change a.regs 8 = x.regs 8 at ha8
  change a.regs 9 = x.regs 9 at ha9
  change a.regs 10 = x.regs 10 at ha10
  have ha37 : a.regs 37 = x.regs 37 := hframe 37 (by cases right <;> decide)
  have hnext : Fits W (a.regs 10 + a.regs 37) := by rwa [ha10, ha37]
  let y := a.set 10 (x.regs 10 + x.regs 37)
  have he : Exec W (.op (Op.bin .add 10 10 37)) a y 1 := by
    simpa only [y, BinOp.eval, ha10, ha37] using (Exec.bin (f := .add) (x := a) (d := 10) (i := 10) (j := 37) hnext)
  have hf : nodePrefixFlag right ≠ 10 := by cases right <;> decide
  have hg : nodePrefixMask right ≠ 10 := by cases right <;> decide
  refine ⟨y, ha.seq he.within, ?_, ?_, by simp [y, Data.set_regs], ham, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [y, Data.set_regs, Function.update_of_ne hf] using haFlag
  · simpa only [y, Data.set_regs, Function.update_of_ne hg] using haMask
  · simpa [y, Data.set_regs] using ha5
  · simpa [y, Data.set_regs] using ha7
  · simpa [y, Data.set_regs] using ha8
  · simpa [y, Data.set_regs] using ha9
  · intro i hi haway
    simpa [y, Data.set_regs, hi] using hframe i haway

private theorem nodePrefixCheck_exec {W : ℕ} (hW : 0 < W) (x : Data 38)
    (w : ℕ) (hprev : x.regs 5 = w) (hwidth : x.regs 6 = 2 * w + 1) (hW' : x.regs 6 < W)
    (hleft : x.regs 1 < 2 ^ w) (hright : x.regs 2 < 2 ^ w)
    (validLeft validRight : Bool) (hl : x.regs 20 = validLeft.toNat) (hr : x.regs 36 = validRight.toNat) :
    ∃ y, ExecWithin W nodePrefixCheckCode x y 26 ∧
      y.regs 0 = (if x.regs 4 < x.regs 6 then (validLeft && validRight).toNat else 0) ∧
      (x.regs 4 < x.regs 6 → y.regs 3 = liftedPositionMask w (x.regs 4) (x.regs 1) (x.regs 2)) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 4 = x.regs 4 ∧
      y.regs 5 = x.regs 5 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 0 → (∀ k, nodePrefixLiftBank k ≠ i) → y.regs i = x.regs i := by
  let flags := (validLeft && validRight).toNat
  have hflag : x.regs 20 &&& x.regs 36 = flags := by
    rw [hl, hr]
    cases validLeft <;> cases validRight <;> rfl
  have hflagFit : Fits W (x.regs 20 &&& x.regs 36) := by
    rw [hflag]
    have hone : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hW)
    exact hone.of_le (by cases validLeft <;> cases validRight <;> decide)
  let a := x.set 0 flags
  have ha : Exec W (.op (Op.bin .and 0 20 36)) x a 1 := by
    simpa only [a, BinOp.eval, hflag] using
      (Exec.bin (f := .and) (x := x) (d := 0) (i := 20) (j := 36) hflagFit)
  by_cases hp : x.regs 4 < x.regs 6
  · have hcond : (Cond.lt (4 : Fin 38) 6).Holds a := by simpa [a, Cond.Holds, Data.set_regs] using hp
    have hsum : Fits W (x.regs 4 + w + 1) := by
      have hf := Nat.lt_two_pow_self (n := x.regs 6)
      exact (calc
        x.regs 4 + w + 1 ≤ 2 * x.regs 6 := by omega
        _ < 2 ^ (x.regs 6 + 1) := by rw [pow_succ]; omega
        _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega))
    obtain ⟨b, hb, hpost, hframe⟩ := Exec.rename_post nodePrefixLiftBank_inj
      (liftMasksCode_exec (a.comap nodePrefixLiftBank)
        (by change 2 * a.regs 5 + 1 < W; simpa [a, Data.set_regs, hprev, ← hwidth] using hW')
        (by change a.regs 4 < 2 * a.regs 5 + 1; simpa [a, Data.set_regs, hprev, ← hwidth] using hp)
        (by change Fits W (a.regs 4 + a.regs 5 + 1); simpa [a, Data.set_regs, hprev] using hsum)
        (by change a.regs 1 < 2 ^ a.regs 5; simpa [a, Data.set_regs, hprev] using hleft)
        (by change a.regs 2 < 2 ^ a.regs 5; simpa [a, Data.set_regs, hprev] using hright))
    obtain ⟨hb3, hb5, hb4, hb1, hb2, hbm⟩ := hpost
    change b.regs 3 = liftedPositionMask (a.regs 5) (a.regs 4) (a.regs 1) (a.regs 2) at hb3
    change b.regs 1 = a.regs 1 at hb1
    change b.regs 2 = a.regs 2 at hb2
    change b.regs 4 = a.regs 4 at hb4
    change b.regs 5 = a.regs 5 at hb5
    refine ⟨b, ha.within.seq (hb.within.branch_pos hcond), ?_, ?_, ?_, ?_, ?_, ?_, hbm, ?_⟩
    · simpa [a, Data.set_regs, flags, hp] using hframe 0 (by decide)
    · intro _
      simpa [a, Data.set_regs, hprev] using hb3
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

/-- The pivot and child-position prefix takes polynomially many steps in the logical
stage. The cursor always reaches the lowering region, and the input remains read-only. -/
theorem readNodePrefixCode_exec {W j : ℕ} (x : Data 38)
    (hpWidth : j + 2 ≤ W) (hwidth : lagrangeWidth (j + 1) < W)
    (h5 : x.regs 5 = lagrangeWidth j) (h6 : x.regs 6 = lagrangeWidth (j + 1))
    (h7 : x.regs 7 = j + 1) (h8 : x.regs 8 = j) (h12 : x.regs 12 = j + 2)
    (hEnd : Fits W (x.regs 10 + (j + 2) + 2 * (j * (j + 1))))
    (hmem : ∀ i < (j + 2) + 2 * (j * (j + 1)),
      Fits W (x.regs 9 + (x.regs 10 + i) / W) ∧
      Fits W (x.mem (x.regs 9 + (x.regs 10 + i) / W))) :
    let result := decodeNodePrefix (fun p c => readField W (x.regs 9) p c x.mem) j (x.regs 10)
    ∃ y, ExecWithin W readNodePrefixCode x y (14 * (j + 2) + 2 * (j * (14 * (j + 1) + 19)) + 55) ∧
      y.regs 0 = result.isSome.toNat ∧
      (∀ row, result = some row → y.regs 4 = row.pivot ∧ y.regs 1 = row.leftAnswer ∧
        y.regs 2 = row.rightAnswer ∧ y.regs 3 = row.liftedAnswer) ∧
      y.regs 5 = x.regs 5 ∧ y.regs 6 = x.regs 6 ∧ y.regs 7 = x.regs 7 ∧ y.regs 8 = x.regs 8 ∧
      y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 + (j + 2) + 2 * (j * (j + 1)) ∧ y.mem = x.mem := by
  let size := j * (j + 1)
  let startL := x.regs 10 + (j + 2)
  let startR := startL + size
  let left := readChildState W (x.regs 9) startL (j + 1) (lagrangeWidth j) x.mem j
  let right := readChildState W (x.regs 9) startR (j + 1) (lagrangeWidth j) x.mem j
  let pivot := readField W (x.regs 9) (x.regs 10) (j + 2) x.mem
  have hW : 0 < W := by omega
  have hw : lagrangeWidth j ≤ W := by rw [lagrangeWidth_successor] at hwidth; omega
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
    nodePrefixCheck_exec hW d (lagrangeWidth j) hd5 (hd6.trans (lagrangeWidth_successor j))
      (by rwa [hd6]) (by rw [hd1]; exact readChildState_mask_lt ..)
      (by rw [hd2]; exact readChildState_mask_lt ..) left.valid right.valid hd20 hd36
  rw [hd4, hd6] at hy0 hy3
  rw [hd1, hd2] at hy3
  rw [hd1] at hy1
  rw [hd2] at hy2
  rw [hd4] at hy4
  have htotal : ExecWithin W readNodePrefixCode x y
      (14 * (j + 2) + 2 * (j * (14 * (j + 1) + 19)) + 55) := by
    unfold readNodePrefixCode
    refine (ha.seq (hb.within.seq (hc.seq (hd.seq hy)))).mono ?_
    change 14 * x.regs 12 + 5 + (2 + (b.regs 8 * (14 * b.regs 7 + 19) + 11 +
      (c.regs 8 * (14 * c.regs 7 + 19) + 11 + 26))) ≤ _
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
      exact ⟨hy4, hy1, hy2, hy3 hp.1⟩
    · contradiction
  · exact (hy5.trans hd5).trans h5.symm
  · exact ((hfy 6 (by decide) (by decide)).trans hd6).trans h6.symm
  · exact ((hfy 7 (by decide) (by decide)).trans hd7).trans h7.symm
  · exact ((hfy 8 (by decide) (by decide)).trans hd8).trans h8.symm
  · exact (hfy 9 (by decide) (by decide)).trans hd9
  · exact (hfy 10 (by decide) (by decide)).trans hd10'

end DesignPIR.Lib.Summaries
