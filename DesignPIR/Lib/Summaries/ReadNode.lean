import DesignPIR.Lib.Summaries.NodeSetup
import DesignPIR.Lib.Summaries.NodeParts
import DesignPIR.Lib.Summaries.ReadLoweringRows

/-! Decode one stage label and write its arithmetic workspace. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

def nodePrefixBank : Fin 38 → Fin 80 := Fin.castLE (by decide)
def nodeRowsBank : Fin 40 → Fin 80 := Fin.castLE (by decide)
def nodeSuffixBank : Fin 32 → Fin 80 := Fin.castLE (by decide)
theorem nodePrefixBank_inj : nodePrefixBank.Injective := by decide
theorem nodeRowsBank_inj : nodeRowsBank.Injective := by decide
theorem nodeSuffixBank_inj : nodeSuffixBank.Injective := by decide

def nodePrepareRows : Code Basis.standard 80 :=
  .seq (.op (.copy 54 4)) <|
  .seq (.op (.copy 55 1)) <|
  .seq (.op (.copy 56 2)) <|
  .seq (.op (.copy 57 3)) <|
  .seq (.op (.copy 16 6)) <|
  .seq (.op (.copy 30 65)) <|
  .seq (.op (.copy 31 10)) <|
  .seq (.op (.copy 32 64)) <|
  .seq (.op (.copy 5 43)) <|
  .seq (.op (.copy 36 43)) <|
  .seq (.op (.copy 37 44)) <|
  .seq (.op (.copy 38 45)) <|
  .op (Op.bin .add 39 67 71)

def nodePrepareSuffix : Code Basis.standard 80 :=
  .seq (.op (.copy 58 3)) <|
  .seq (.op (.copy 53 34)) <|
  .seq (.op (.copy 60 39)) <|
  .seq (.op (.copy 17 46)) <|
  .seq (.op (.copy 18 47)) <|
  .seq (.op (.copy 10 48)) <|
  .op (.copy 11 49)

def nodeHeaderRegisters : List (Fin 80) := [64, 54, 55, 56, 58, 57, 0, 1, 2]

def nodeWriteHeader : Code Basis.standard 80 :=
  .seq (.op (Op.bin .and 53 53 3)) <|
  .seq (.op (.copy 59 31)) <|
  .seq (.op (.copy 61 67)) <|
  storeRegistersCode 61 69 nodeHeaderRegisters

def nodeAfterPrefix : Code Basis.standard 80 :=
  .seq nodePrepareRows <|
  .seq (readLoweringRowsCode.rename nodeRowsBank) <|
  .seq nodePrepareSuffix <|
  .seq (readNodeSuffixCode.rename nodeSuffixBank) nodeWriteHeader

/-- Decode a node from packed base `65` and bit offset `66`, given preceding stage `64`.
Workspace starts at register `67`. The validity flag is `53`. On success the pivot,
left and right answer masks, lifted answer mask and final answer mask use
registers `54`–`58`. The advanced bit cursor and workspace pointer are `59` and `60`. -/
def readNodeCode : Code Basis.standard 80 :=
  .seq nodeSetupCode <|
  .seq (readNodePrefixCode.rename nodePrefixBank) <|
  .branch (.eq 0 69) nodeAfterPrefix (.op (.const 53 0))

theorem nodePrepareRows_exec {W : ℕ} (x : Data 80)
    (hfit : Fits W (x.regs 67 + x.regs 71)) :
    ∃ y, Exec W nodePrepareRows x y 13 ∧
      y.regs 54 = x.regs 4 ∧ y.regs 55 = x.regs 1 ∧ y.regs 56 = x.regs 2 ∧ y.regs 57 = x.regs 3 ∧
      y.regs 16 = x.regs 6 ∧ y.regs 30 = x.regs 65 ∧ y.regs 31 = x.regs 10 ∧ y.regs 32 = x.regs 64 ∧
      y.regs 5 = x.regs 43 ∧ y.regs 36 = x.regs 43 ∧ y.regs 37 = x.regs 44 ∧ y.regs 38 = x.regs 45 ∧
      y.regs 39 = x.regs 67 + x.regs 71 ∧ y.regs 3 = x.regs 3 ∧
      y.regs 46 = x.regs 46 ∧ y.regs 47 = x.regs 47 ∧ y.regs 48 = x.regs 48 ∧ y.regs 49 = x.regs 49 ∧
      y.regs 64 = x.regs 64 ∧ y.regs 65 = x.regs 65 ∧ y.regs 66 = x.regs 66 ∧
      y.regs 67 = x.regs 67 ∧ y.regs 69 = x.regs 69 ∧ y.mem = x.mem := by
  unfold nodePrepareRows
  wram_exec [hfit]
  wram_simp

theorem nodePrepareSuffix_exec {W : ℕ} (x : Data 80) :
    ∃ y, Exec W nodePrepareSuffix x y 7 ∧
      y.regs 58 = x.regs 3 ∧ y.regs 53 = x.regs 34 ∧ y.regs 60 = x.regs 39 ∧
      y.regs 17 = x.regs 46 ∧ y.regs 18 = x.regs 47 ∧ y.regs 10 = x.regs 48 ∧ y.regs 11 = x.regs 49 ∧
      y.regs 30 = x.regs 30 ∧ y.regs 31 = x.regs 31 ∧
      y.regs 54 = x.regs 54 ∧ y.regs 55 = x.regs 55 ∧ y.regs 56 = x.regs 56 ∧ y.regs 57 = x.regs 57 ∧
      y.regs 64 = x.regs 64 ∧ y.regs 65 = x.regs 65 ∧ y.regs 66 = x.regs 66 ∧
      y.regs 67 = x.regs 67 ∧ y.regs 69 = x.regs 69 ∧ y.mem = x.mem := by
  unfold nodePrepareSuffix
  wram_exec
  wram_simp

private theorem nodeWriteHeader_exec {W : ℕ} (hW : 0 < W) (x : Data 80)
    (hone : x.regs 69 = 1) (hend : Fits W (x.regs 67 + 9))
    (lowerValid suffixValid : Bool) (hl : x.regs 53 = lowerValid.toNat) (hs : x.regs 3 = suffixValid.toNat) :
    ∃ y, ExecWithin W nodeWriteHeader x y 22 ∧
      y.regs 53 = (lowerValid && suffixValid).toNat ∧ y.regs 59 = x.regs 31 ∧
      y.regs 54 = x.regs 54 ∧ y.regs 55 = x.regs 55 ∧ y.regs 56 = x.regs 56 ∧
      y.regs 57 = x.regs 57 ∧ y.regs 58 = x.regs 58 ∧ y.regs 60 = x.regs 60 ∧
      y.regs 64 = x.regs 64 ∧ y.regs 65 = x.regs 65 ∧ y.regs 66 = x.regs 66 ∧
      y.regs 67 = x.regs 67 ∧ Block.HoldsList (x.regs 67) (nodeHeaderRegisters.map x.regs) y.mem ∧
      ∀ a, a < x.regs 67 ∨ x.regs 67 + 9 ≤ a → y.mem a = x.mem a := by
  have hand : x.regs 53 &&& x.regs 3 = (lowerValid && suffixValid).toNat := by
    rw [hl, hs]
    cases lowerValid <;> cases suffixValid <;> rfl
  have hflag : Fits W (x.regs 53 &&& x.regs 3) := by
    rw [hand]
    have h1 : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hW)
    exact h1.of_le (by cases lowerValid <;> cases suffixValid <;> decide)
  let a := (((x.set 53 (lowerValid && suffixValid).toNat).set 59 (x.regs 31)).set 61 (x.regs 67))
  have hflagExec : Exec W (.op (Op.bin .and 53 53 3)) x
      (x.set 53 (lowerValid && suffixValid).toNat) 1 := by
    simpa only [BinOp.eval, hand] using (Exec.bin (x := x) (d := 53) (i := 53) (j := 3) (f := .and) hflag)
  have hc59 : Exec (B := Basis.standard) W (.op (.copy 59 31)) (x.set 53 (lowerValid && suffixValid).toNat)
      ((x.set 53 (lowerValid && suffixValid).toNat).set 59 (x.regs 31)) 1 := by
    simpa [Data.set_regs] using
      (Exec.copy (B := Basis.standard) (x := x.set 53 (lowerValid && suffixValid).toNat) (d := 59) (s := 31))
  have hc61 : Exec (B := Basis.standard) W (.op (.copy 61 67))
      ((x.set 53 (lowerValid && suffixValid).toNat).set 59 (x.regs 31)) a 1 := by
    simpa [a, Data.set_regs] using (Exec.copy (B := Basis.standard)
      (x := (x.set 53 (lowerValid && suffixValid).toNat).set 59 (x.regs 31)) (d := 61) (s := 67))
  obtain ⟨y, hy, _, hyf, hp, hf⟩ := storeRegistersCode_exec 61 69 nodeHeaderRegisters a
    (by decide) (by simp [a, Data.set_regs, hone]) (by decide) (by simpa [a, Data.set_regs, nodeHeaderRegisters] using hend)
  refine ⟨y, hflagExec.within.seq (hc59.within.seq (hc61.within.seq hy.within)), ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hyf 53 (by decide), a, Data.set_regs]
  · simp [hyf 59 (by decide), a, Data.set_regs]
  · simp [hyf 54 (by decide), a, Data.set_regs]
  · simp [hyf 55 (by decide), a, Data.set_regs]
  · simp [hyf 56 (by decide), a, Data.set_regs]
  · simp [hyf 57 (by decide), a, Data.set_regs]
  · simp [hyf 58 (by decide), a, Data.set_regs]
  · simp [hyf 60 (by decide), a, Data.set_regs]
  · simp [hyf 64 (by decide), a, Data.set_regs]
  · simp [hyf 65 (by decide), a, Data.set_regs]
  · simp [hyf 66 (by decide), a, Data.set_regs]
  · simp [hyf 67 (by decide), a, Data.set_regs]
  · simpa [a, nodeHeaderRegisters, Data.set_regs] using hp
  · simpa [a, nodeHeaderRegisters, Data.set_regs] using hf

/-- Word-fit and disjointness requirements for decoding one node into its workspace. -/
structure ReadNodeInput (W j : ℕ) (x : Data 80) : Prop where
  stage : x.regs 64 = j
  field_width : 2 * j + 4 < W
  position_width : lagrangeWidth (j + 1) < W
  end_bits_fit : Fits W (x.regs 66 + stageCodeLength (j + 1))
  end_words_fit : Fits W (x.regs 67 + (9 + 5 * j))
  input_fits : ∀ i < stageCodeLength (j + 1),
    Fits W (x.regs 65 + (x.regs 66 + i) / W) ∧ Fits W (x.mem (x.regs 65 + (x.regs 66 + i) / W))
  input_disjoint : ∀ i < stageCodeLength (j + 1),
    x.regs 65 + (x.regs 66 + i) / W < x.regs 67 ∨
      x.regs 67 + (9 + 5 * j) ≤ x.regs 65 + (x.regs 66 + i) / W

/-- Uniform stage-label decoder allowance. -/
def readNodeBudget (j : ℕ) : ℕ :=
  (14 * (j + 2) + 2 * (j * (14 * (j + 1) + 19)) + 55) +
    (j * (84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 82) + 5) +
    (14 * (5 * j + 12) + 26) + 67

/-- Field reader for the packed base register of the node bank. -/
def nodeReader (W : ℕ) (x : Data 80) : TraceFieldReader :=
  fun p c => readField W (x.regs 65) p c x.mem

/-- Execution represents the logical parser and writes the same nine header words
and lowering rows on acceptance. -/
structure ReadNodeResult (W j : ℕ) (x y : Data 80) : Prop where
  valid : y.regs 53 = (decodeNode (nodeReader W x) j (x.regs 66)).isSome.toNat
  decoded : ∀ row, decodeNode (nodeReader W x) j (x.regs 66) = some row →
    y.regs 54 = row.pivot ∧ y.regs 55 = row.leftAnswer ∧ y.regs 56 = row.rightAnswer ∧
    y.regs 57 = row.liftedAnswer ∧ y.regs 58 = row.finalAnswer ∧
    y.regs 59 = x.regs 66 + stageCodeLength (j + 1) ∧ y.regs 60 = x.regs 67 + (9 + 5 * j) ∧
    Block.HoldsList (x.regs 67) row.words y.mem
  stage : y.regs 64 = j
  packed : y.regs 65 = x.regs 65
  start : y.regs 66 = x.regs 66
  workspace : y.regs 67 = x.regs 67
  outside : ∀ a, a < x.regs 67 ∨ x.regs 67 + (9 + 5 * j) ≤ a → y.mem a = x.mem a

private structure NodePrefixResult (W j : ℕ) (x b : Data 80) (front : DecodedNodePrefix) : Prop where
  parsed : decodeNodePrefix (nodeReader W x) j (x.regs 66) = some front
  pivot : b.regs 4 = front.pivot
  left : b.regs 1 = front.leftAnswer
  right : b.regs 2 = front.rightAnswer
  lifted : b.regs 3 = front.liftedAnswer
  ambient : b.regs 6 = lagrangeWidth (j + 1)
  cursor : b.regs 10 = x.regs 66 + nodePrefixBits j
  small : b.regs 43 = 2 * j + 1
  nodeWidth : b.regs 44 = 2 * j + 3
  factor : b.regs 45 = 2 ^ (j + 1) + 1
  basisWidth : b.regs 46 = j + 4
  pointWidth : b.regs 47 = 2 * j + 4
  degree : b.regs 48 = stageFieldDegree (j + 1)
  count : b.regs 49 = childNodeCount j
  stage : b.regs 64 = j
  packed : b.regs 65 = x.regs 65
  start : b.regs 66 = x.regs 66
  workspace : b.regs 67 = x.regs 67
  one : b.regs 69 = 1
  nine : b.regs 71 = 9
  memory : b.mem = x.mem

private theorem nodeAfterPrefix_exec {W j : ℕ} {x : Data 80} (call : ReadNodeInput W j x)
    (b : Data 80) (front : DecodedNodePrefix) (hb : NodePrefixResult W j x b front) :
    ∃ y, ExecWithin W nodeAfterPrefix b y
      ((j * (84 * (j + 1) + 24 * lagrangeWidth (j + 1) + 82) + 5) + (14 * (5 * j + 12) + 26) + 42) ∧
      ReadNodeResult W j x y := by
  let prefixEnd := x.regs 66 + nodePrefixBits j
  let rowsEnd := prefixEnd + nodeLoweringBits j
  let headerEnd := x.regs 67 + 9
  let workspaceEnd := headerEnd + 5 * j
  let resultRows := decodeLoweringRows (nodeReader W x) j prefixEnd 0 j front.liftedAnswer
  let resultSuffix := decodeNodeSuffix (nodeReader W x) j rowsEnd
  have hW : 0 < W := by have := call.field_width; omega
  have hEnd : Fits W (rowsEnd + nodeSuffixBits j) := by
    have h := call.end_bits_fit
    rw [nodeCodeLength_eq_fields] at h
    simpa only [rowsEnd, prefixEnd, Nat.add_assoc] using h
  have hHead : Fits W headerEnd := call.end_words_fit.of_le (by dsimp [headerEnd]; omega)
  have hWork : Fits W workspaceEnd := by
    simpa only [workspaceEnd, headerEnd, Nat.add_assoc] using call.end_words_fit
  obtain ⟨c, hc, hc54, hc55, hc56, hc57, hc16, hc30, hc31, hc32, hc5, hc36, hc37, hc38,
    hc39, hc3, hc46, hc47, hc48, hc49, hc64, hc65, hc66, hc67, hc69, hcm⟩ :=
    nodePrepareRows_exec b (by rwa [hb.workspace, hb.nine])
  rw [hb.packed] at hc30 hc65
  rw [hb.cursor] at hc31
  rw [hb.workspace, hb.nine] at hc39
  rw [hb.workspace] at hc67
  rw [hb.lifted] at hc3 hc57
  rw [hb.pivot] at hc54
  rw [hb.left] at hc55
  rw [hb.right] at hc56
  rw [hb.ambient] at hc16
  rw [hb.stage] at hc32 hc64
  rw [hb.small] at hc5 hc36
  rw [hb.nodeWidth] at hc37
  rw [hb.factor] at hc38
  rw [hb.start] at hc66
  rw [hb.one] at hc69
  have hcmem := hcm.trans hb.memory
  have hwindowFits (p : ℕ) (hp : p < nodeLoweringBits j) :
      Fits W (x.regs 65 + (prefixEnd + p) / W) ∧ Fits W (x.mem (x.regs 65 + (prefixEnd + p) / W)) := by
    have hbit : nodePrefixBits j + p < stageCodeLength (j + 1) := by rw [nodeCodeLength_eq_fields]; omega
    simpa only [prefixEnd, Nat.add_assoc] using call.input_fits _ hbit
  have hwindowAway (p : ℕ) (hp : p < nodeLoweringBits j) :
      x.regs 65 + (prefixEnd + p) / W < headerEnd ∨
        workspaceEnd ≤ x.regs 65 + (prefixEnd + p) / W := by
    have hbit : nodePrefixBits j + p < stageCodeLength (j + 1) := by rw [nodeCodeLength_eq_fields]; omega
    have he := call.input_disjoint _ hbit
    rw [← Nat.add_assoc] at he
    change x.regs 65 + (prefixEnd + p) / W < x.regs 67 ∨
      x.regs 67 + (9 + 5 * j) ≤ x.regs 65 + (prefixEnd + p) / W at he
    exact he.imp (fun h => by dsimp [headerEnd]; omega) (fun h => by dsimp [workspaceEnd, headerEnd]; omega)
  have hrowsInput : LoweringRowsInput W j (c.comap nodeRowsBank) := by
    refine ⟨by have := call.field_width; omega, call.position_width.le, hc32, hc16, ?_, hc36,
      hc37, hc38, ?_, ?_, ?_, ?_, ?_⟩
    · exact hc5.trans (by omega)
    · change c.regs 3 < 2 ^ lagrangeWidth (j + 1)
      rw [hc3]
      exact decodeNodePrefix_lifted_lt hb.parsed
    · change Fits W (c.regs 31 + nodeLoweringBits j)
      rw [hc31]
      exact hEnd.of_le (show rowsEnd ≤ rowsEnd + nodeSuffixBits j by omega)
    · change Fits W (c.regs 39 + 5 * j)
      rw [hc39]
      exact hWork
    · intro p hp
      change Fits W (c.regs 30 + (c.regs 31 + p) / W) ∧ Fits W (c.mem (c.regs 30 + (c.regs 31 + p) / W))
      rw [hc30, hc31, hcmem]
      exact hwindowFits p hp
    · intro p hp
      change c.regs 30 + (c.regs 31 + p) / W < c.regs 39 ∨
        c.regs 39 + 5 * j ≤ c.regs 30 + (c.regs 31 + p) / W
      rw [hc30, hc31, hc39]
      exact hwindowAway p hp
  obtain ⟨d, hd, hdp, hdf⟩ := ExecWithin.rename_post nodeRowsBank_inj
    (readLoweringRowsCode_exec (c.comap nodeRowsBank) hrowsInput)
  obtain ⟨hd34, hdrows, hd30, hd31, hd39, hdm⟩ := hdp
  change d.regs 34 = (decodeLoweringRows (fun p k => readField W (c.regs 30) p k c.mem)
    j (c.regs 31) 0 j (c.regs 3)).isSome.toNat at hd34
  change ∀ rows answer, decodeLoweringRows (fun p k => readField W (c.regs 30) p k c.mem)
    j (c.regs 31) 0 j (c.regs 3) = some (rows, answer) →
      d.regs 3 = answer ∧ Block.HoldsList (c.regs 39) (rows.flatMap DecodedLowering.words) d.mem at hdrows
  change d.regs 30 = c.regs 30 at hd30
  change d.regs 31 = c.regs 31 + nodeLoweringBits j at hd31
  change d.regs 39 = c.regs 39 + 5 * j at hd39
  change ∀ p, p < c.regs 39 ∨ c.regs 39 + 5 * j ≤ p → d.mem p = c.mem p at hdm
  rw [hc30, hc31, hc3, hcmem] at hd34 hdrows
  rw [hc39] at hdrows hd39 hdm
  have hd31' : d.regs 31 = rowsEnd := hd31.trans (by rw [hc31])
  have hd30' := hd30.trans hc30
  have hd39' : d.regs 39 = workspaceEnd := hd39
  have hd54 := (hdf 54 (by decide)).trans hc54
  have hd55 := (hdf 55 (by decide)).trans hc55
  have hd56 := (hdf 56 (by decide)).trans hc56
  have hd57 := (hdf 57 (by decide)).trans hc57
  have hd64 := (hdf 64 (by decide)).trans hc64
  have hd65 := (hdf 65 (by decide)).trans hc65
  have hd66 := (hdf 66 (by decide)).trans hc66
  have hd67 := (hdf 67 (by decide)).trans hc67
  have hd69 := (hdf 69 (by decide)).trans hc69
  change d.regs 34 = resultRows.isSome.toNat at hd34
  change ∀ rows answer, resultRows = some (rows, answer) →
    d.regs 3 = answer ∧ Block.HoldsList headerEnd (rows.flatMap DecodedLowering.words) d.mem at hdrows
  have hwindowSuffix (p : ℕ) (hp : p < nodeSuffixBits j) :
      d.mem (x.regs 65 + (rowsEnd + p) / W) = x.mem (x.regs 65 + (rowsEnd + p) / W) := by
    have hbit : nodePrefixBits j + nodeLoweringBits j + p < stageCodeLength (j + 1) := by
      rw [nodeCodeLength_eq_fields]
      omega
    have ha := call.input_disjoint _ hbit
    rw [← Nat.add_assoc, ← Nat.add_assoc] at ha
    change x.regs 65 + (rowsEnd + p) / W < x.regs 67 ∨
      x.regs 67 + (9 + 5 * j) ≤ x.regs 65 + (rowsEnd + p) / W at ha
    rw [hdm _ (ha.imp (fun h => by omega) (fun h => by omega)), hcmem]
  have hfitsSuffix (p : ℕ) (hp : p < nodeSuffixBits j) :
      Fits W (x.regs 65 + (rowsEnd + p) / W) ∧ Fits W (x.mem (x.regs 65 + (rowsEnd + p) / W)) := by
    have hbit : nodePrefixBits j + nodeLoweringBits j + p < stageCodeLength (j + 1) := by
      rw [nodeCodeLength_eq_fields]
      omega
    simpa only [rowsEnd, prefixEnd, Nat.add_assoc] using call.input_fits _ hbit
  obtain ⟨e, he, he58, he53, he60, he17, he18, he10, he11, he30, he31,
    he54, he55, he56, he57, he64, he65, he66, he67, he69, hem⟩ := nodePrepareSuffix_exec (W := W) d
  rw [hd34] at he53
  rw [hd39'] at he60
  rw [(hdf 46 (by decide)).trans (hc46.trans hb.basisWidth)] at he17
  rw [(hdf 47 (by decide)).trans (hc47.trans hb.pointWidth)] at he18
  rw [(hdf 48 (by decide)).trans (hc48.trans hb.degree)] at he10
  rw [(hdf 49 (by decide)).trans (hc49.trans hb.count)] at he11
  rw [hd30'] at he30
  rw [hd31'] at he31
  rw [hd54] at he54
  rw [hd55] at he55
  rw [hd56] at he56
  rw [hd57] at he57
  rw [hd64] at he64
  rw [hd65] at he65
  rw [hd66] at he66
  rw [hd67] at he67
  rw [hd69] at he69
  have heFit : ∀ p < nodeSuffixBits j, Fits W (e.regs 30 + (e.regs 31 + p) / W) ∧
      Fits W (e.mem (e.regs 30 + (e.regs 31 + p) / W)) := by
    intro p hp
    rw [he30, he31, hem, hwindowSuffix p hp]
    exact hfitsSuffix p hp
  obtain ⟨f, hf, hfp, hff⟩ := ExecWithin.rename_post nodeSuffixBank_inj
    (readNodeSuffixCode_exec (e.comap nodeSuffixBank) call.field_width.le he17 he18 he10 he11
      (by change Fits W (e.regs 31 + nodeSuffixBits j); rwa [he31]) heFit)
  obtain ⟨hf3, hfwords, _, hf31, hfm⟩ := hfp
  change f.regs 3 = (decodeNodeSuffix (fun p k => readField W (e.regs 30) p k e.mem) j (e.regs 31)).isSome.toNat at hf3
  change ∀ row, decodeNodeSuffix (fun p k => readField W (e.regs 30) p k e.mem) j (e.regs 31) = some row →
    f.regs 0 = row.basisIndex ∧ f.regs 1 = row.leftPoint ∧ f.regs 2 = row.rightPoint at hfwords
  change f.regs 31 = e.regs 31 + nodeSuffixBits j at hf31
  change f.mem = e.mem at hfm
  rw [he30, he31, hem, decodeNodeSuffix_congr_mem hwindowSuffix] at hf3 hfwords
  change f.regs 3 = resultSuffix.isSome.toNat at hf3
  change ∀ row, resultSuffix = some row → f.regs 0 = row.basisIndex ∧ f.regs 1 = row.leftPoint ∧
    f.regs 2 = row.rightPoint at hfwords
  have hf53 := (hff 53 (by decide)).trans he53
  have hf54 := (hff 54 (by decide)).trans he54
  have hf55 := (hff 55 (by decide)).trans he55
  have hf56 := (hff 56 (by decide)).trans he56
  have hf57 := (hff 57 (by decide)).trans he57
  have hf58 := (hff 58 (by decide)).trans he58
  have hf60 := (hff 60 (by decide)).trans he60
  have hf64 := (hff 64 (by decide)).trans he64
  have hf65 := (hff 65 (by decide)).trans he65
  have hf66 := (hff 66 (by decide)).trans he66
  have hf67 := (hff 67 (by decide)).trans he67
  have hf69 := (hff 69 (by decide)).trans he69
  have hfmem : f.mem = d.mem := hfm.trans hem
  have hfEnd : f.regs 31 = x.regs 66 + stageCodeLength (j + 1) := by
    rw [hf31, he31, nodeCodeLength_eq_fields]
    simp only [rowsEnd, prefixEnd, Nat.add_assoc]
  obtain ⟨y, hy, hy53, hy59, hy54, hy55, hy56, hy57, hy58, hy60, hy64, hy65, hy66, hy67,
    hyheader, hymem⟩ := nodeWriteHeader_exec hW f hf69 (by rwa [hf67]) _ _ hf53 hf3
  have hresult : decodeNode (nodeReader W x) j (x.regs 66) =
      resultRows.bind fun r => resultSuffix.bind fun s => some
        ⟨j, front.pivot, front.leftAnswer, front.rightAnswer, r.2, front.liftedAnswer,
          s.basisIndex, s.leftPoint, s.rightPoint, r.1⟩ := by
    rw [decodeNode_eq_parts, hb.parsed]
    rfl
  refine ⟨y, (hc.within.seq (hd.seq (he.within.seq (hf.seq hy)))).mono (by omega), ?_⟩
  refine ⟨?_, ?_, hy64.trans hf64, hy65.trans hf65, hy66.trans hf66, hy67.trans hf67, ?_⟩
  · rw [hresult, hy53]
    cases resultRows <;> cases resultSuffix <;> rfl
  · intro row hrow
    rw [hresult] at hrow
    cases hlo : resultRows with
    | none => simp [hlo] at hrow
    | some r =>
      obtain ⟨rows, answer⟩ := r
      cases hso : resultSuffix with
      | none => simp [hlo, hso] at hrow
      | some tail =>
        simp only [hlo, hso, Option.bind_some, Option.some.injEq] at hrow
        subst row
        obtain ⟨hanswer, hrows⟩ := hdrows _ _ hlo
        obtain ⟨hindex, hleft, hright⟩ := hfwords _ hso
        have hhead : Block.HoldsList (x.regs 67)
            [j, front.pivot, front.leftAnswer, front.rightAnswer, answer, front.liftedAnswer,
              tail.basisIndex, tail.leftPoint, tail.rightPoint] y.mem := by
          simpa [hf67, nodeHeaderRegisters, hf64, hf54, hf55, hf56, hf58, hanswer, hf57,
            hindex, hleft, hright] using hyheader
        have htail : Block.HoldsList headerEnd (rows.flatMap DecodedLowering.words) y.mem :=
          hrows.frame fun p hp _ => by
            rw [hymem p (Or.inr (by rw [hf67]; exact hp)), hfmem]
        exact ⟨hy54.trans hf54, hy55.trans hf55, hy56.trans hf56, hy57.trans hf57,
          hy58.trans (hf58.trans hanswer), hy59.trans hfEnd, hy60.trans (hf60.trans (by dsimp [workspaceEnd, headerEnd]; omega)), hhead.append htail⟩
  · intro p hp
    have hh : p < f.regs 67 ∨ f.regs 67 + 9 ≤ p := by rw [hf67]; omega
    rw [hymem p hh, hfmem, hdm p (by omega), hcmem]

/-- Decode a packed stage label and fill its exact arithmetic workspace. The result flag
is false on every rejected input. Only that node's workspace interval may change. -/
theorem readNodeCode_exec {W j : ℕ} (x : Data 80) (call : ReadNodeInput W j x) :
    ∃ y, ExecWithin W readNodeCode x y (readNodeBudget j) ∧ ReadNodeResult W j x y := by
  have hW : 0 < W := by have := call.field_width; omega
  have hprefix : nodePrefixBits j ≤ stageCodeLength (j + 1) := by
    rw [nodeCodeLength_eq_fields]
    omega
  have hprefixFit : Fits W (x.regs 66 + nodePrefixBits j) := call.end_bits_fit.of_le (by omega)
  have hmem : ∀ p < nodePrefixBits j, Fits W (x.regs 65 + (x.regs 66 + p) / W) ∧
      Fits W (x.mem (x.regs 65 + (x.regs 66 + p) / W)) :=
    fun p hp => call.input_fits p (hp.trans_le hprefix)
  obtain ⟨a, ha, ha5, ha6, ha7, ha8, ha9, ha10, ha12, ha43, ha44, ha45, ha46, ha47,
    ha48, ha49, ha64, ha65, ha66, ha67, ha69, ha71, ham⟩ := nodeSetupCode_exec x call.stage call.field_width
  obtain ⟨b, hb, hp, hbf⟩ := ExecWithin.rename_post nodePrefixBank_inj
    (readNodePrefixCode_exec (a.comap nodePrefixBank)
      (by have := call.field_width; omega) call.position_width ha5 ha6 ha7 ha8 ha12
      (by change Fits W (a.regs 10 + (j + 2) + 2 * (j * (j + 1)))
          rw [ha10, Nat.add_assoc]
          exact hprefixFit)
      (by change ∀ p < nodePrefixBits j, Fits W (a.regs 9 + (a.regs 10 + p) / W) ∧
          Fits W (a.mem (a.regs 9 + (a.regs 10 + p) / W))
          rwa [ha9, ha10, ham]))
  obtain ⟨hb0, hbrow, _, hb6, _, _, _, hb10, hbm⟩ := hp
  change b.regs 0 = (decodeNodePrefix (fun p k => readField W (a.regs 9) p k a.mem) j (a.regs 10)).isSome.toNat at hb0
  change ∀ row, decodeNodePrefix (fun p k => readField W (a.regs 9) p k a.mem) j (a.regs 10) = some row →
      b.regs 4 = row.pivot ∧ b.regs 1 = row.leftAnswer ∧ b.regs 2 = row.rightAnswer ∧
        b.regs 3 = row.liftedAnswer at hbrow
  change b.regs 10 = a.regs 10 + (j + 2) + 2 * (j * (j + 1)) at hb10
  change b.regs 6 = a.regs 6 at hb6
  change b.mem = a.mem at hbm
  rw [ha9, ha10, ham] at hb0 hbrow
  change b.regs 0 = (decodeNodePrefix (nodeReader W x) j (x.regs 66)).isSome.toNat at hb0
  change ∀ row, decodeNodePrefix (nodeReader W x) j (x.regs 66) = some row →
      b.regs 4 = row.pivot ∧ b.regs 1 = row.leftAnswer ∧ b.regs 2 = row.rightAnswer ∧
        b.regs 3 = row.liftedAnswer at hbrow
  have hb10' : b.regs 10 = x.regs 66 + nodePrefixBits j := by
    rw [hb10, ha10, nodePrefixBits, Nat.add_assoc]
  have hb64 := (hbf 64 (by decide)).trans ha64
  have hb65 := (hbf 65 (by decide)).trans ha65
  have hb66 := (hbf 66 (by decide)).trans ha66
  have hb67 := (hbf 67 (by decide)).trans ha67
  have hb69 := (hbf 69 (by decide)).trans ha69
  cases hf : decodeNodePrefix (nodeReader W x) j (x.regs 66) with
  | none =>
    have hcond : ¬ (Cond.eq (0 : Fin 80) 69).Holds b := by
      simp [Cond.Holds, hb0, hb69, hf]
    let y := b.set 53 0
    have hy : Exec (B := Basis.standard) W (.op (.const 53 0)) b y 1 := Exec.const (Nat.two_pow_pos _)
    have hresult : decodeNode (nodeReader W x) j (x.regs 66) = none := by
      rw [decodeNode_eq_parts, hf]
      rfl
    refine ⟨y, (ha.within.seq (hb.seq (hy.within.branch_neg hcond))).mono (by unfold readNodeBudget; omega), ?_⟩
    refine {
      valid := by simp [y, Data.set_regs, hresult]
      decoded := fun row h => by rw [hresult] at h; contradiction
      stage := by simpa [y, Data.set_regs] using hb64
      packed := by simpa [y, Data.set_regs] using hb65
      start := by simpa [y, Data.set_regs] using hb66
      workspace := by simpa [y, Data.set_regs] using hb67
      outside := fun p _ => congrFun (hbm.trans ham) p }
  | some front =>
    have hcond : (Cond.eq (0 : Fin 80) 69).Holds b := by
      simp [Cond.Holds, hb69, hb0, hf]
    obtain ⟨hbp, hbl, hbr, hba⟩ := hbrow _ hf
    have hvalues : NodePrefixResult W j x b front := {
      parsed := hf
      pivot := hbp
      left := hbl
      right := hbr
      lifted := hba
      ambient := hb6.trans ha6
      cursor := hb10'
      small := (hbf 43 (by decide)).trans ha43
      nodeWidth := (hbf 44 (by decide)).trans ha44
      factor := (hbf 45 (by decide)).trans ha45
      basisWidth := (hbf 46 (by decide)).trans ha46
      pointWidth := (hbf 47 (by decide)).trans ha47
      degree := (hbf 48 (by decide)).trans ha48
      count := (hbf 49 (by decide)).trans ha49
      stage := hb64
      packed := hb65
      start := hb66
      workspace := hb67
      one := hb69
      nine := (hbf 71 (by decide)).trans ha71
      memory := hbm.trans ham }
    obtain ⟨y, hy, hresult⟩ := nodeAfterPrefix_exec call b front hvalues
    exact ⟨y, (ha.within.seq (hb.seq (hy.branch_pos hcond))).mono (by unfold readNodeBudget; omega), hresult⟩

end DesignPIR.Lib.Summaries
