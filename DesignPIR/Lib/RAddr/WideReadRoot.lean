import DesignPIR.Lib.RAddr.WideReadLoweringRows
import DesignPIR.Lib.RAddr.WideReadNodePrefix

/-! # Decode the root into the original preorder workspace and its high-word suffix -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries

open private nodeWriteHeader_exec from DesignPIR.Lib.Summaries.ReadNode
open private exec_copy_state bound_header bound_suffix bound_writeRegisters from
  DesignPIR.Lib.SummariesAlt.ReadNodeBounded

private def wideRootRowsBank : Fin 41 → Fin 80 := Fin.castLE (by decide)

private theorem wideRootRowsBank_inj : wideRootRowsBank.Injective := by decide

private def prepareWideRootRows : Code Basis.standard 80 :=
  .seq nodePrepareRows <|
  .seq (.op (.copy 62 11)) <|
  .seq (.op (.copy 22 11)) <|
  .seq (.op (.bin .add 40 68 69)) (.op (.bin .add 40 40 69))

private def prepareWideRootSuffix : Code Basis.standard 80 :=
  .seq nodePrepareSuffix (.op (.copy 63 22))

private def writeWideRootHigh : Code Basis.standard 80 :=
  .seq (.op (.copy 61 68)) (storeRegistersCode 61 69 [63, 62])

private def wideRootAfterPrefix (rowsCode : Code Basis.standard 41) : Code Basis.standard 80 :=
  .seq prepareWideRootRows <|
  .seq (rowsCode.rename wideRootRowsBank) <|
  .seq prepareWideRootSuffix <|
  .seq (readNodeSuffixCode.rename nodeSuffixBank) <|
  .seq nodeWriteHeader writeWideRootHigh

/-- Decode the root at packed base r65 and bit cursor r66, from preceding stage r64.
The preorder word base is in r67 and the caller supplies the suffix base in r68.
The low lifted/final masks return in r57/r58 and the high words in r62/r63.
The next bit and preorder word cursors use r59/r60. -/
def wideReadRootCode (rowsCode : Code Basis.standard 41) : Code Basis.standard 80 :=
  .seq nodeSetupCode <|
  .seq (wideReadNodePrefixCode.rename nodePrefixBank) <|
  .branch (.eq 0 69) (wideRootAfterPrefix rowsCode) (.op (.const 53 0))

/-- Decode one root within the row routine's allowance and the fixed prefix, suffix
and header allowances. -/
def wideReadRootBudget (rowsBudget : ℕ → ℕ) (j : ℕ) : ℕ :=
  wideReadNodePrefixTime j + rowsBudget j + (14 * (5 * j + 12) + 26) + 78

/-- The suffix words for one node, independent of the shapes of its descendants. -/
def rootNodeHighWords (W : ℕ) (row : DecodedNode) : List ℕ :=
  rootMaskSuffixWords W (.node row (.terminal 0) (.terminal 0))

theorem rootNodeHighWords_eq (W : ℕ) (row : DecodedNode) (l r : DecodedPath) :
    rootNodeHighWords W row = rootMaskSuffixWords W (.node row l r) := rfl

/-- Fit and address conditions for the root. The caller allocates the preorder and
suffix intervals and keeps the packed label disjoint from both. -/
structure WideReadRootInput (W L j : ℕ) (x : Data 80) : Prop where
  stage : x.regs 64 = j
  field_width : 2 * j + 4 < W
  child_width : lagrangeWidth j < W
  end_bits_fit : Fits W (x.regs 66 + stageCodeLength (j + 1))
  end_low_fit : Fits W (x.regs 67 + (9 + 5 * j))
  end_high_fit : Fits W (x.regs 68 + (2 + 3 * j))
  low_below : x.regs 67 + (9 + 5 * j) ≤ L
  high_below : x.regs 68 + (2 + 3 * j) ≤ L
  low_before_high : x.regs 67 + (9 + 5 * j) ≤ x.regs 68
  input_fits : ∀ i < stageCodeLength (j + 1),
    Fits W (x.regs 65 + (x.regs 66 + i) / W) ∧ Fits W (x.mem (x.regs 65 + (x.regs 66 + i) / W))
  input_below : ∀ i < stageCodeLength (j + 1), x.regs 65 + (x.regs 66 + i) / W < L
  input_disjoint : ∀ i < stageCodeLength (j + 1),
    let a := x.regs 65 + (x.regs 66 + i) / W
    (a < x.regs 67 ∨ x.regs 67 + (9 + 5 * j) ≤ a) ∧
      (a < x.regs 68 ∨ x.regs 68 + (2 + 3 * j) ≤ a)

/-- The root writes the original low-word list and its separate high-word suffix.
The result flag and the narrow child parameters agree with the logical parser. -/
structure WideReadRootResult (W j : ℕ) (x y : Data 80) : Prop where
  valid : y.regs 53 = (decodeNode (nodeReader W x) j (x.regs 66)).isSome.toNat
  decoded : ∀ row, decodeNode (nodeReader W x) j (x.regs 66) = some row →
    y.regs 54 = row.pivot ∧ y.regs 55 = row.leftAnswer ∧ y.regs 56 = row.rightAnswer ∧
    twoWordValue W (y.regs 57) (y.regs 62) = row.liftedAnswer ∧
    twoWordValue W (y.regs 58) (y.regs 63) = row.finalAnswer ∧
    y.regs 59 = x.regs 66 + stageCodeLength (j + 1) ∧ y.regs 60 = x.regs 67 + (9 + 5 * j) ∧
    Block.HoldsList (x.regs 67) (row.words.map (· % 2 ^ W)) y.mem ∧
    Block.HoldsList (x.regs 68) (rootNodeHighWords W row) y.mem
  stage : y.regs 64 = j
  packed : y.regs 65 = x.regs 65
  start : y.regs 66 = x.regs 66
  workspace : y.regs 67 = x.regs 67
  suffix : y.regs 68 = x.regs 68
  outside : ∀ a,
    (a < x.regs 67 ∨ x.regs 67 + (9 + 5 * j) ≤ a) →
    (a < x.regs 68 ∨ x.regs 68 + (2 + 3 * j) ≤ a) → y.mem a = x.mem a

private theorem prepareWideRootRows_exec {W : ℕ} (x : Data 80)
    (hfit : Fits W (x.regs 67 + x.regs 71)) (hHigh : Fits W (x.regs 68 + 2))
    (hone : x.regs 69 = 1) :
    ∃ y, Exec W prepareWideRootRows x y 17 ∧
      y.regs 54 = x.regs 4 ∧ y.regs 55 = x.regs 1 ∧ y.regs 56 = x.regs 2 ∧ y.regs 57 = x.regs 3 ∧
      y.regs 16 = x.regs 6 ∧ y.regs 30 = x.regs 65 ∧ y.regs 31 = x.regs 10 ∧ y.regs 32 = x.regs 64 ∧
      y.regs 5 = x.regs 43 ∧ y.regs 36 = x.regs 43 ∧ y.regs 37 = x.regs 44 ∧ y.regs 38 = x.regs 45 ∧
      y.regs 39 = x.regs 67 + x.regs 71 ∧ y.regs 3 = x.regs 3 ∧
      y.regs 22 = x.regs 11 ∧ y.regs 40 = x.regs 68 + 2 ∧ y.regs 62 = x.regs 11 ∧
      y.regs 46 = x.regs 46 ∧ y.regs 47 = x.regs 47 ∧ y.regs 48 = x.regs 48 ∧ y.regs 49 = x.regs 49 ∧
      y.regs 64 = x.regs 64 ∧ y.regs 65 = x.regs 65 ∧ y.regs 66 = x.regs 66 ∧
      y.regs 67 = x.regs 67 ∧ y.regs 68 = x.regs 68 ∧ y.regs 69 = x.regs 69 ∧ y.mem = x.mem := by
  have hHighOne : Fits W (x.regs 68 + 1) := hHigh.of_le (by omega)
  have hHighTwo : Fits W (x.regs 68 + 1 + 1) := by simpa only [Nat.add_assoc] using hHigh
  unfold prepareWideRootRows nodePrepareRows
  wram_exec [hone, hfit, hHighOne, hHighTwo]
  wram_simp [hone, Nat.add_assoc]

private theorem prepareWideRootSuffix_exec {W : ℕ} (x : Data 80) :
    ∃ y, Exec W prepareWideRootSuffix x y 8 ∧
      y.regs 58 = x.regs 3 ∧ y.regs 63 = x.regs 22 ∧ y.regs 53 = x.regs 34 ∧
      y.regs 60 = x.regs 39 ∧ y.regs 17 = x.regs 46 ∧ y.regs 18 = x.regs 47 ∧
      y.regs 10 = x.regs 48 ∧ y.regs 11 = x.regs 49 ∧
      y.regs 30 = x.regs 30 ∧ y.regs 31 = x.regs 31 ∧ y.mem = x.mem := by
  unfold prepareWideRootSuffix nodePrepareSuffix
  wram_exec
  wram_simp

private theorem writeWideRootHigh_exec {W L : ℕ} (x : Data 80)
    (hOne : x.regs 69 = 1) (hEnd : Fits W (x.regs 68 + 2)) (hBelow : x.regs 68 + 2 ≤ L) :
    ∃ y, ExecBounded W L writeWideRootHigh x y 6 ∧
      Block.HoldsList (x.regs 68) [x.regs 63, x.regs 62] y.mem ∧
      ∀ a, a < x.regs 68 ∨ x.regs 68 + 2 ≤ a → y.mem a = x.mem a := by
  let a := x.set 61 (x.regs 68)
  have ha : Exec (B := Basis.standard) W (.op (.copy 61 68)) x a 1 := Exec.copy
  have haOne : a.regs 69 = 1 := by simp [a, Data.set_regs, hOne]
  have haBase : a.regs 61 = x.regs 68 := by simp [a, Data.set_regs]
  obtain ⟨y, hy, _, _, hList, hFrame⟩ := storeRegistersCode_exec 61 69 [63, 62] a
    (by decide) haOne (by decide) (by simpa [haBase] using hEnd)
  have hyBound := (bound_writeRegisters 61 69 [63, 62] hy haOne (by decide)
    (by simpa [haBase] using hBelow)).1
  refine ⟨y, (ExecBounded.of_execWithin_regOnly (by decide) ha.within).seq hyBound.within, ?_, ?_⟩
  · simpa [a, Data.set_regs] using hList
  · simpa [a, Data.set_regs] using hFrame

private theorem twoWordValue_parts {W lo hi v : ℕ} (hlo : Fits W lo)
    (h : twoWordValue W lo hi = v) : lo = v % 2 ^ W ∧ hi = v / 2 ^ W := by
  rw [← h]
  exact ⟨(twoWordValue_low hlo).symm, (twoWordValue_high hlo).symm⟩

private theorem decodedPrefix_scalars_fit {W base start j : ℕ} {mem : ℕ → ℕ}
    {front : DecodedNodePrefix} (h : decodeNodePrefix (fun p c => readField W base p c mem) j start = some front)
    (hField : j + 2 ≤ W) (hChild : lagrangeWidth j ≤ W) :
    Fits W front.pivot ∧ Fits W front.leftAnswer ∧ Fits W front.rightAnswer := by
  rw [decodeNodePrefix_readChildState] at h
  split at h
  · cases h
    exact ⟨(readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hField),
      (readChildState_mask_lt ..).trans_le (Nat.pow_le_pow_right two_pos hChild),
      (readChildState_mask_lt ..).trans_le (Nat.pow_le_pow_right two_pos hChild)⟩
  · contradiction

private theorem decodedSuffix_scalars_fit {W base start j : ℕ} {mem : ℕ → ℕ}
    {tail : DecodedNodeSuffix} (h : decodeNodeSuffix (fun p c => readField W base p c mem) j start = some tail)
    (hField : 2 * j + 4 ≤ W) :
    Fits W tail.basisIndex ∧ Fits W tail.leftPoint ∧ Fits W tail.rightPoint := by
  simp only [decodeNodeSuffix] at h
  split at h
  · cases h
    exact ⟨(readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega)),
      (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hField),
      (readField_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hField)⟩
  · contradiction

private structure WideRootPrefixResult (W j : ℕ) (x b : Data 80) (front : DecodedNodePrefix) : Prop where
  parsed : decodeNodePrefix (nodeReader W x) j (x.regs 66) = some front
  pivot : b.regs 4 = front.pivot
  left : b.regs 1 = front.leftAnswer
  right : b.regs 2 = front.rightAnswer
  lifted : twoWordValue W (b.regs 3) (b.regs 11) = front.liftedAnswer
  lifted_low_fit : Fits W (b.regs 3)
  lifted_high_fit : Fits W (b.regs 11)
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
  suffix : b.regs 68 = x.regs 68
  one : b.regs 69 = 1
  nine : b.regs 71 = 9
  memory : b.mem = x.mem

set_option maxHeartbeats 1000000 in
private theorem wideReadRootCode_bounded_of_afterPrefix {W L j : ℕ}
    (rowsCode : Code Basis.standard 41) (rowsBudget : ℕ → ℕ)
    (x : Data 80) (call : WideReadRootInput W L j x)
    (hAfter : ∀ (b : Data 80) (front : DecodedNodePrefix), WideRootPrefixResult W j x b front →
      ∃ y, ExecBounded W L (wideRootAfterPrefix rowsCode) b y
        (rowsBudget j + (14 * (5 * j + 12) + 26) + 53) ∧ WideReadRootResult W j x y) :
    ∃ y, ExecBounded W L (wideReadRootCode rowsCode) x y (wideReadRootBudget rowsBudget j) ∧
      WideReadRootResult W j x y := by
  have hprefix : nodePrefixBits j ≤ stageCodeLength (j + 1) := by
    rw [nodeCodeLength_eq_fields]
    omega
  have hprefixFit : Fits W (x.regs 66 + nodePrefixBits j) := call.end_bits_fit.of_le (by omega)
  have hmem (p : ℕ) (hp : p < nodePrefixBits j) :
      Fits W (x.regs 65 + (x.regs 66 + p) / W) ∧ Fits W (x.mem (x.regs 65 + (x.regs 66 + p) / W)) :=
    call.input_fits p (hp.trans_le hprefix)
  have hbound (p : ℕ) (hp : p < nodePrefixBits j) : x.regs 65 + (x.regs 66 + p) / W < L :=
    call.input_below p (hp.trans_le hprefix)
  obtain ⟨a, ha, ha5, ha6, ha7, ha8, ha9, ha10, ha12, ha43, ha44, ha45, ha46, ha47,
    ha48, ha49, ha64, ha65, ha66, ha67, ha69, ha71, ham⟩ := nodeSetupCode_exec x call.stage call.field_width
  have ha68 : a.regs 68 = x.regs 68 := ha.regs_eq (by decide)
  have haBound : ExecBounded W L nodeSetupCode x a 24 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha.within
  obtain ⟨b, hb, hp, hbf⟩ := TreeMain.execBounded_rename_post nodePrefixBank_inj
    (wideReadNodePrefixCode_bounded (a.comap nodePrefixBank)
      (by have := call.field_width; omega) call.child_width ha5 ha6 ha7 ha8 ha12
      (by change Fits W (a.regs 10 + (j + 2) + 2 * (j * (j + 1)))
          rw [ha10, Nat.add_assoc]
          exact hprefixFit)
      (by change ∀ p < nodePrefixBits j, Fits W (a.regs 9 + (a.regs 10 + p) / W) ∧
          Fits W (a.mem (a.regs 9 + (a.regs 10 + p) / W))
          rwa [ha9, ha10, ham])
      (by change ∀ p < nodePrefixBits j, a.regs 9 + (a.regs 10 + p) / W < L
          rwa [ha9, ha10]))
  obtain ⟨hb0, hbrow, _, hb6, _, _, _, hb10, hbm⟩ := hp
  change b.regs 0 = (decodeNodePrefix (fun p k => readField W (a.regs 9) p k a.mem) j (a.regs 10)).isSome.toNat at hb0
  change ∀ row, decodeNodePrefix (fun p k => readField W (a.regs 9) p k a.mem) j (a.regs 10) = some row →
      b.regs 4 = row.pivot ∧ b.regs 1 = row.leftAnswer ∧ b.regs 2 = row.rightAnswer ∧
      twoWordValue W (b.regs 3) (b.regs 11) = row.liftedAnswer ∧
      Fits W (b.regs 3) ∧ Fits W (b.regs 11) at hbrow
  change b.regs 10 = a.regs 10 + (j + 2) + 2 * (j * (j + 1)) at hb10
  change b.regs 6 = a.regs 6 at hb6
  change b.mem = a.mem at hbm
  rw [ha9, ha10, ham] at hb0 hbrow
  change b.regs 0 = (decodeNodePrefix (nodeReader W x) j (x.regs 66)).isSome.toNat at hb0
  change ∀ row, decodeNodePrefix (nodeReader W x) j (x.regs 66) = some row →
      b.regs 4 = row.pivot ∧ b.regs 1 = row.leftAnswer ∧ b.regs 2 = row.rightAnswer ∧
      twoWordValue W (b.regs 3) (b.regs 11) = row.liftedAnswer ∧
      Fits W (b.regs 3) ∧ Fits W (b.regs 11) at hbrow
  have hb10' : b.regs 10 = x.regs 66 + nodePrefixBits j := by
    rw [hb10, ha10, nodePrefixBits, Nat.add_assoc]
  have hb64 := (hbf 64 (by decide)).trans ha64
  have hb65 := (hbf 65 (by decide)).trans ha65
  have hb66 := (hbf 66 (by decide)).trans ha66
  have hb67 := (hbf 67 (by decide)).trans ha67
  have hb68 := (hbf 68 (by decide)).trans ha68
  have hb69 := (hbf 69 (by decide)).trans ha69
  cases hf : decodeNodePrefix (nodeReader W x) j (x.regs 66) with
  | none =>
    have hcond : ¬ (Cond.eq (0 : Fin 80) 69).Holds b := by simp [Cond.Holds, hb0, hb69, hf]
    let y := b.set 53 0
    have hconst : ExecWithin (B := Basis.standard) W (.op (.const 53 0)) b y 1 :=
      ExecWithin.const (Nat.two_pow_pos _)
    have hy : ExecBounded W L (.op (.const 53 0)) b y 1 :=
      ExecBounded.of_execWithin_regOnly (by decide) hconst
    have hresult : decodeNode (nodeReader W x) j (x.regs 66) = none := by
      rw [decodeNode_eq_parts, hf]
      rfl
    refine ⟨y, (haBound.seq (hb.seq (hy.branch_neg hcond))).mono (by unfold wideReadRootBudget; omega), ?_⟩
    exact {
      valid := by simp [y, Data.set_regs, hresult]
      decoded := fun row h => by rw [hresult] at h; contradiction
      stage := by simpa [y, Data.set_regs] using hb64
      packed := by simpa [y, Data.set_regs] using hb65
      start := by simpa [y, Data.set_regs] using hb66
      workspace := by simpa [y, Data.set_regs] using hb67
      suffix := by simpa [y, Data.set_regs] using hb68
      outside := fun p _ _ => congrFun (hbm.trans ham) p }
  | some front =>
    have hcond : (Cond.eq (0 : Fin 80) 69).Holds b := by simp [Cond.Holds, hb0, hb69, hf]
    obtain ⟨hbp, hbl, hbr, hba, hlo, hhi⟩ := hbrow _ hf
    have hvalues : WideRootPrefixResult W j x b front := {
      parsed := hf
      pivot := hbp
      left := hbl
      right := hbr
      lifted := hba
      lifted_low_fit := hlo
      lifted_high_fit := hhi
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
      suffix := hb68
      one := hb69
      nine := (hbf 71 (by decide)).trans ha71
      memory := hbm.trans ham }
    obtain ⟨y, hy, hresult⟩ := hAfter b front hvalues
    exact ⟨y, (haBound.seq (hb.seq (hy.branch_pos hcond))).mono (by unfold wideReadRootBudget; omega), hresult⟩

private theorem readWideRootSuffix_bounded {W L j : ℕ} (x : Data 32)
    (hwidth : 2 * j + 4 ≤ W) (hi : x.regs 17 = j + 4) (hp : x.regs 18 = 2 * j + 4)
    (hdeg : x.regs 10 = stageFieldDegree (j + 1)) (hcount : x.regs 11 = childNodeCount j)
    (hEnd : Fits W (x.regs 31 + nodeSuffixBits j))
    (hmem : ∀ i < nodeSuffixBits j, Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
      Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W)))
    (haccess : ∀ i < nodeSuffixBits j, x.regs 30 + (x.regs 31 + i) / W < L) :
    let result := decodeNodeSuffix (fun p c => readField W (x.regs 30) p c x.mem) j (x.regs 31)
    ∃ y, ExecBounded W L readNodeSuffixCode x y (14 * (5 * j + 12) + 26) ∧
      y.regs 3 = result.isSome.toNat ∧
      (∀ row, result = some row → y.regs 0 = row.basisIndex ∧
        y.regs 1 = row.leftPoint ∧ y.regs 2 = row.rightPoint) ∧
      y.regs 31 = x.regs 31 + nodeSuffixBits j ∧ y.mem = x.mem := by
  obtain ⟨y, ⟨n, hn, he⟩, hv, hwords, _, hc, hm⟩ :=
    readNodeSuffixCode_exec x hwidth hi hp hdeg hcount hEnd hmem
  exact ⟨y, ⟨n, hn, bound_suffix he hi hp haccess⟩, hv, hwords, hc, hm⟩

private theorem writeWideRootLow_bounded {W L : ℕ} (hW : 0 < W) (x : Data 80)
    (hone : x.regs 69 = 1) (hend : Fits W (x.regs 67 + 9)) (haccess : x.regs 67 + 9 ≤ L)
    (lowerValid suffixValid : Bool) (hl : x.regs 53 = lowerValid.toNat) (hs : x.regs 3 = suffixValid.toNat) :
    ∃ y, ExecBounded W L nodeWriteHeader x y 22 ∧
      y.regs 53 = (lowerValid && suffixValid).toNat ∧ y.regs 59 = x.regs 31 ∧ y.regs 69 = 1 ∧
      Block.HoldsList (x.regs 67) (nodeHeaderRegisters.map x.regs) y.mem ∧
      ∀ a, a < x.regs 67 ∨ x.regs 67 + 9 ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, ⟨n, hn, he⟩, hv, hb, _, _, _, _, _, _, _, _, _, _, hlist, hframe⟩ :=
    nodeWriteHeader_exec hW x hone hend lowerValid suffixValid hl hs
  have hyOne : y.regs 69 = 1 := by
    unfold nodeWriteHeader at he
    cases he with
    | seq hflag ht =>
      cases ht with
      | seq hcursor ht =>
        cases ht with
        | @seq _ _ _ a _ _ _ hbase hstore =>
          have haOne := (hbase.regs_eq (i := 69) (by decide)).trans
            ((hcursor.regs_eq (by decide)).trans ((hflag.regs_eq (by decide)).trans hone))
          have haCursor := exec_copy_state hbase
          have ha67 : a.regs 61 = x.regs 67 := by
            rw [haCursor, Data.set_regs_self, hcursor.regs_eq (by decide), hflag.regs_eq (by decide)]
          have hlimit : a.regs 61 + nodeHeaderRegisters.length ≤ L := by rwa [ha67]
          exact ((bound_writeRegisters 61 69 nodeHeaderRegisters hstore haOne (by decide) hlimit).2.2
            69 (by decide)).trans haOne
  exact ⟨y, ⟨n, hn, bound_header he hone haccess⟩, hv, hb, hyOne, hlist, hframe⟩

set_option maxHeartbeats 1400000 in
private theorem wideRootAfterPrefix_bounded {W L j : ℕ} {x : Data 80}
    (call : WideReadRootInput W L j x) (b : Data 80) (front : DecodedNodePrefix)
    (hb : WideRootPrefixResult W j x b front) :
    ∃ y, ExecBounded W L (wideRootAfterPrefix wideReadLoweringRowsCode) b y
      (wideReadLoweringRowsTime j + (14 * (5 * j + 12) + 26) + 53) ∧ WideReadRootResult W j x y := by
  let prefixEnd := x.regs 66 + nodePrefixBits j
  let rowsEnd := prefixEnd + nodeLoweringBits j
  let lowRows := x.regs 67 + 9
  let highRows := x.regs 68 + 2
  let lowEnd := lowRows + 5 * j
  let highEnd := highRows + 3 * j
  let resultRows := decodeLoweringRows (nodeReader W x) j prefixEnd 0 j front.liftedAnswer
  let resultSuffix := decodeNodeSuffix (nodeReader W x) j rowsEnd
  have hW : 0 < W := by have := call.field_width; omega
  have hLen := nodeCodeLength_eq_fields j
  have hEnd : Fits W (rowsEnd + nodeSuffixBits j) := by
    simpa only [rowsEnd, prefixEnd, Nat.add_assoc, hLen] using call.end_bits_fit
  have hLowHead : Fits W lowRows := call.end_low_fit.of_le (by dsimp [lowRows]; omega)
  have hHighHead : Fits W highRows := call.end_high_fit.of_le (by dsimp [highRows]; omega)
  have hLow : Fits W lowEnd := by simpa only [lowEnd, lowRows, Nat.add_assoc] using call.end_low_fit
  have hHigh : Fits W highEnd := by simpa only [highEnd, highRows, Nat.add_assoc] using call.end_high_fit
  have hLowLimit : lowEnd ≤ L := by simpa only [lowEnd, lowRows, Nat.add_assoc] using call.low_below
  have hHighLimit : highEnd ≤ L := by simpa only [highEnd, highRows, Nat.add_assoc] using call.high_below
  have hBefore : lowEnd ≤ x.regs 68 := by
    simpa only [lowEnd, lowRows, Nat.add_assoc] using call.low_before_high
  have hAway (p : ℕ) (hp : p < stageCodeLength (j + 1)) :
      let a := x.regs 65 + (x.regs 66 + p) / W
      (a < lowRows ∨ lowEnd ≤ a) ∧ (a < highRows ∨ highEnd ≤ a) := by
    obtain ⟨hl, hh⟩ := call.input_disjoint p hp
    dsimp [lowRows, highRows, lowEnd, highEnd]
    exact ⟨hl.imp (fun h => by omega) (fun h => by omega),
      hh.imp (fun h => by omega) (fun h => by omega)⟩
  obtain ⟨c, hc, hc54, hc55, hc56, hc57, hc16, hc30, hc31, hc32, hc5, hc36, hc37, hc38,
    hc39, hc3, hc22, hc40, hc62, hc46, hc47, hc48, hc49, hc64, hc65, hc66, hc67, hc68, hc69, hcm⟩ :=
    prepareWideRootRows_exec b (by rw [hb.workspace, hb.nine]; exact hLowHead)
      (by rw [hb.suffix]; exact hHighHead) hb.one
  rw [hb.packed] at hc30 hc65
  rw [hb.cursor] at hc31
  rw [hb.workspace, hb.nine] at hc39
  rw [hb.suffix] at hc40 hc68
  rw [hb.workspace] at hc67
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
  have hcLift : twoWordValue W (c.regs 3) (c.regs 22) = front.liftedAnswer := by
    rw [hc3, hc22, hb.lifted]
  have hRowsBit (p : ℕ) (hp : p < nodeLoweringBits j) :
      nodePrefixBits j + p < stageCodeLength (j + 1) := by omega
  have hRowsInput : WideLoweringRowsInput W L j (c.comap wideRootRowsBank) := by
    refine {
      index_width := by have := call.field_width; omega
      stage_width := ?_
      stage_width_fit := ?_
      stage_reg := hc32
      ambient_reg := hc16
      size_reg := hc5.trans (by omega)
      small_reg := hc36
      index_reg := hc37
      factor_reg := hc38
      current_low_fits := hc3.symm ▸ hb.lifted_low_fit
      current_high_fits := hc22.symm ▸ hb.lifted_high_fit
      end_bits_fit := ?_
      end_low_fit := ?_
      end_high_fit := ?_
      end_low_bounded := ?_
      end_high_bounded := ?_
      low_before_high := ?_
      input_fits := ?_
      input_bounded := ?_
      input_disjoint_low := ?_
      input_disjoint_high := ?_ }
    · rw [lagrangeWidth_successor]
      have := call.child_width
      omega
    · have hPow : 2 ^ (j + 1 + 1) ≤ 2 ^ W :=
        Nat.pow_le_pow_right two_pos (by have := call.field_width; omega)
      have := Nat.two_pow_pos (j + 1 + 1)
      change 2 ^ (j + 1 + 1) - 1 < 2 ^ W
      omega
    · change Fits W (c.regs 31 + nodeLoweringBits j)
      rw [hc31]
      exact hEnd.of_le (show rowsEnd ≤ rowsEnd + nodeSuffixBits j by omega)
    · change Fits W (c.regs 39 + 5 * j)
      rw [hc39]
      exact hLow
    · change Fits W (c.regs 40 + 3 * j)
      rw [hc40]
      exact hHigh
    · change c.regs 39 + 5 * j ≤ L
      rw [hc39]
      exact hLowLimit
    · change c.regs 40 + 3 * j ≤ L
      rw [hc40]
      exact hHighLimit
    · change c.regs 39 + 5 * j ≤ c.regs 40
      rw [hc39, hc40]
      exact hBefore.trans (Nat.le_add_right _ _)
    · intro p hp
      change Fits W (c.regs 30 + (c.regs 31 + p) / W) ∧
        Fits W (c.mem (c.regs 30 + (c.regs 31 + p) / W))
      rw [hc30, hc31, hcmem, Nat.add_assoc]
      exact call.input_fits _ (hRowsBit p hp)
    · intro p hp
      change c.regs 30 + (c.regs 31 + p) / W < L
      rw [hc30, hc31, Nat.add_assoc]
      exact call.input_below _ (hRowsBit p hp)
    · intro p hp
      change c.regs 30 + (c.regs 31 + p) / W < c.regs 39 ∨
        c.regs 39 + 5 * j ≤ c.regs 30 + (c.regs 31 + p) / W
      rw [hc30, hc31, hc39, Nat.add_assoc]
      exact (hAway _ (hRowsBit p hp)).1
    · intro p hp
      change c.regs 30 + (c.regs 31 + p) / W < c.regs 40 ∨
        c.regs 40 + 3 * j ≤ c.regs 30 + (c.regs 31 + p) / W
      rw [hc30, hc31, hc40, Nat.add_assoc]
      exact (hAway _ (hRowsBit p hp)).2
  obtain ⟨d, hd, ⟨hd34, hdrows, hdLowFit, _, hd30, hd31, hd39, _, hdm⟩, hdf⟩ :=
    TreeMain.execBounded_rename_post wideRootRowsBank_inj
      (wideReadLoweringRowsCode_bounded (c.comap wideRootRowsBank) hRowsInput)
  change Fits W (d.regs 3) at hdLowFit
  let decodedRows := decodeLoweringRows (fun p k => readField W (c.regs 30) p k c.mem)
    j (c.regs 31) 0 j (twoWordValue W (c.regs 3) (c.regs 22))
  have hmodel : decodedRows = resultRows := by
    dsimp only [decodedRows]
    rw [hc30, hc31, hcmem, hcLift]
    rfl
  change d.regs 34 = decodedRows.isSome.toNat at hd34
  change ∀ rows answer, decodedRows = some (rows, answer) →
    twoWordValue W (d.regs 3) (d.regs 22) = answer ∧
    Block.HoldsList (c.regs 39) (rows.flatMap (wideLoweringLowWords W)) d.mem ∧
    Block.HoldsList (c.regs 40) (rows.flatMap (wideLoweringHighWords W)) d.mem at hdrows
  rw [hmodel] at hd34 hdrows
  change d.regs 30 = c.regs 30 at hd30
  change d.regs 31 = c.regs 31 + nodeLoweringBits j at hd31
  change d.regs 39 = c.regs 39 + 5 * j at hd39
  change ∀ p, (p < c.regs 39 ∨ c.regs 39 + 5 * j ≤ p) →
    (p < c.regs 40 ∨ c.regs 40 + 3 * j ≤ p) → d.mem p = c.mem p at hdm
  rw [hc39, hc40] at hdrows hdm
  change ∀ p, (p < lowRows ∨ lowEnd ≤ p) → (p < highRows ∨ highEnd ≤ p) → d.mem p = c.mem p at hdm
  have hd31' : d.regs 31 = rowsEnd := hd31.trans (by rw [hc31])
  have hd30' := hd30.trans hc30
  have hd39' : d.regs 39 = lowEnd := hd39.trans (by rw [hc39])
  have hSuffixBit (p : ℕ) (hp : p < nodeSuffixBits j) :
      nodePrefixBits j + nodeLoweringBits j + p < stageCodeLength (j + 1) := by omega
  have hwindowSuffix (p : ℕ) (hp : p < nodeSuffixBits j) :
      d.mem (x.regs 65 + (rowsEnd + p) / W) = x.mem (x.regs 65 + (rowsEnd + p) / W) := by
    have ha := hAway _ (hSuffixBit p hp)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at ha
    rw [hdm _ ha.1 ha.2, hcmem]
  obtain ⟨e, he, he58, he63, he53, he60, he17, he18, he10, he11, he30, he31, hem⟩ :=
    prepareWideRootSuffix_exec (W := W) d
  rw [hd34] at he53
  rw [hd39'] at he60
  rw [(hdf 46 (by decide)).trans (hc46.trans hb.basisWidth)] at he17
  rw [(hdf 47 (by decide)).trans (hc47.trans hb.pointWidth)] at he18
  rw [(hdf 48 (by decide)).trans (hc48.trans hb.degree)] at he10
  rw [(hdf 49 (by decide)).trans (hc49.trans hb.count)] at he11
  rw [hd30'] at he30
  rw [hd31'] at he31
  have heFit : ∀ p < nodeSuffixBits j, Fits W (e.regs 30 + (e.regs 31 + p) / W) ∧
      Fits W (e.mem (e.regs 30 + (e.regs 31 + p) / W)) := by
    intro p hp
    rw [he30, he31, hem, hwindowSuffix p hp]
    simpa only [rowsEnd, prefixEnd, Nat.add_assoc] using call.input_fits _ (hSuffixBit p hp)
  have heLimit : ∀ p < nodeSuffixBits j, e.regs 30 + (e.regs 31 + p) / W < L := by
    intro p hp
    rw [he30, he31]
    simpa only [rowsEnd, prefixEnd, Nat.add_assoc] using call.input_below _ (hSuffixBit p hp)
  obtain ⟨f, hf, ⟨hf3, hfwords, hf31, hfm⟩, hff⟩ :=
    TreeMain.execBounded_rename_post nodeSuffixBank_inj
      (readWideRootSuffix_bounded (e.comap nodeSuffixBank) call.field_width.le he17 he18 he10 he11
        (by change Fits W (e.regs 31 + nodeSuffixBits j); rwa [he31]) heFit heLimit)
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
  have hf54 := (hff 54 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 54 (by decide)).trans hc54))
  have hf55 := (hff 55 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 55 (by decide)).trans hc55))
  have hf56 := (hff 56 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 56 (by decide)).trans hc56))
  have hf57 := (hff 57 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 57 (by decide)).trans hc57))
  have hf58 := (hff 58 (by decide)).trans he58
  have hf60 := (hff 60 (by decide)).trans he60
  have hf62 := (hff 62 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 62 (by decide)).trans hc62))
  have hf63 := (hff 63 (by decide)).trans he63
  have hf64 := (hff 64 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 64 (by decide)).trans hc64))
  have hf65 := (hff 65 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 65 (by decide)).trans hc65))
  have hf66 := (hff 66 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 66 (by decide)).trans hc66))
  have hf67 := (hff 67 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 67 (by decide)).trans hc67))
  have hf68 := (hff 68 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 68 (by decide)).trans hc68))
  have hf69 := (hff 69 (by decide)).trans ((he.regs_eq (by decide)).trans ((hdf 69 (by decide)).trans hc69))
  have hfmem : f.mem = d.mem := hfm.trans hem
  have hfEnd : f.regs 31 = x.regs 66 + stageCodeLength (j + 1) := by
    rw [hf31, he31, hLen]
    simp only [rowsEnd, prefixEnd, Nat.add_assoc]
  obtain ⟨g, hg, hg53, hg59, hg69, hgHeader, hgm⟩ := writeWideRootLow_bounded (L := L) hW f hf69
    (by rw [hf67]; exact hLowHead) (by rw [hf67]; exact (show lowRows ≤ lowEnd by dsimp [lowEnd]; omega).trans hLowLimit)
    _ _ hf53 hf3
  have hg68 : g.regs 68 = x.regs 68 := (hg.regs_eq (by decide)).trans hf68
  have hg62 : g.regs 62 = b.regs 11 := (hg.regs_eq (by decide)).trans hf62
  have hg63 : g.regs 63 = d.regs 22 := (hg.regs_eq (by decide)).trans hf63
  obtain ⟨y, hy, hyHeader, hym⟩ := writeWideRootHigh_exec (L := L) g
    hg69 (by rw [hg68]; exact hHighHead)
    (by rw [hg68]; exact (show highRows ≤ highEnd by dsimp [highEnd]; omega).trans hHighLimit)
  rw [hg68, hg63, hg62] at hyHeader
  rw [hg68] at hym
  rw [hf67] at hgHeader hgm
  have hresult : decodeNode (nodeReader W x) j (x.regs 66) =
      resultRows.bind fun r => resultSuffix.bind fun s => some
        ⟨j, front.pivot, front.leftAnswer, front.rightAnswer, r.2, front.liftedAnswer,
          s.basisIndex, s.leftPoint, s.rightPoint, r.1⟩ := by
    rw [decodeNode_eq_parts, hb.parsed]
    rfl
  have hcBound : ExecBounded W L prepareWideRootRows b c 17 :=
    ExecBounded.of_execWithin_regOnly (by decide) hc.within
  have heBound : ExecBounded W L prepareWideRootSuffix d e 8 :=
    ExecBounded.of_execWithin_regOnly (by decide) he.within
  refine ⟨y, (hcBound.seq (hd.seq (heBound.seq (hf.seq (hg.seq hy))))).mono (by omega), ?_⟩
  have hyKeep {r : Fin 80} (h : writeWideRootHigh.Preserves r) (h' : nodeWriteHeader.Preserves r) :
      y.regs r = f.regs r := (hy.regs_eq h).trans (hg.regs_eq h')
  refine {
    valid := ?_
    decoded := ?_
    stage := (hyKeep (by decide) (by decide)).trans hf64
    packed := (hyKeep (by decide) (by decide)).trans hf65
    start := (hyKeep (by decide) (by decide)).trans hf66
    workspace := (hyKeep (by decide) (by decide)).trans hf67
    suffix := (hy.regs_eq (by decide)).trans hg68
    outside := ?_ }
  · rw [hy.regs_eq (by decide), hg53, hresult]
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
        obtain ⟨hanswer, hrowsLow, hrowsHigh⟩ := hdrows _ _ hlo
        obtain ⟨hindex, hleft, hright⟩ := hfwords _ hso
        obtain ⟨hLiftLo, hLiftHi⟩ := twoWordValue_parts hb.lifted_low_fit hb.lifted
        obtain ⟨hFinalLo, hFinalHi⟩ := twoWordValue_parts hdLowFit hanswer
        obtain ⟨hPivotFit, hLeftFit, hRightFit⟩ :=
          decodedPrefix_scalars_fit hb.parsed (by have := call.field_width; omega) call.child_width.le
        obtain ⟨hIndexFit, hPointLeftFit, hPointRightFit⟩ :=
          decodedSuffix_scalars_fit hso call.field_width.le
        have hjFit : Fits W j := by
          have hj : j < W := by have := call.field_width; omega
          exact hj.trans (Nat.lt_two_pow_self (n := W))
        have hheadLow : Block.HoldsList (x.regs 67)
            ([j, front.pivot, front.leftAnswer, front.rightAnswer, answer, front.liftedAnswer,
              tail.basisIndex, tail.leftPoint, tail.rightPoint].map (· % 2 ^ W)) y.mem := by
          have hHeader := hgHeader.frame fun p _ hp =>
            hym p (Or.inl (by change p < lowRows at hp; dsimp [lowEnd] at hBefore; omega))
          simpa [nodeHeaderRegisters, hf64, hf54, hf55, hf56, hf58, hFinalLo, hf57, hLiftLo,
            hindex, hleft, hright, Nat.mod_eq_of_lt hjFit, Nat.mod_eq_of_lt hPivotFit,
            Nat.mod_eq_of_lt hLeftFit, Nat.mod_eq_of_lt hRightFit, Nat.mod_eq_of_lt hIndexFit,
            Nat.mod_eq_of_lt hPointLeftFit, Nat.mod_eq_of_lt hPointRightFit] using hHeader
        have hRowsLength : rows.length = j := length_decodeLoweringRows hlo
        have htailLow : Block.HoldsList lowRows
            (rows.flatMap (wideLoweringLowWords W)) y.mem :=
          hrowsLow.frame fun p hp hq => by
            rw [wideLoweringLowWords_length, hRowsLength] at hq
            rw [hym p (Or.inl (by change p < lowEnd at hq; omega)), hgm p (Or.inr hp), hfmem]
        have hheadHigh : Block.HoldsList (x.regs 68)
            [answer / 2 ^ W, front.liftedAnswer / 2 ^ W] y.mem := by
          rwa [hFinalHi, hLiftHi] at hyHeader
        have htailHigh : Block.HoldsList highRows
            (rows.flatMap (wideLoweringHighWords W)) y.mem :=
          hrowsHigh.frame fun p hp _ => by
            rw [hym p (Or.inr hp), hgm p (Or.inr (by change highRows ≤ p at hp; dsimp [highRows, lowEnd, lowRows] at *; omega)), hfmem]
        refine ⟨(hyKeep (by decide) (by decide)).trans hf54,
          (hyKeep (by decide) (by decide)).trans hf55, (hyKeep (by decide) (by decide)).trans hf56,
          ?_, ?_, (hy.regs_eq (by decide)).trans (hg59.trans hfEnd),
          (hyKeep (by decide) (by decide)).trans (hf60.trans (by dsimp [lowEnd, lowRows]; omega)), ?_, ?_⟩
        · rw [(hyKeep (by decide) (by decide)).trans hf57, (hy.regs_eq (by decide)).trans hg62]
          exact hb.lifted
        · rw [(hyKeep (by decide) (by decide)).trans hf58, (hy.regs_eq (by decide)).trans hg63]
          exact hanswer
        · simp only [DecodedNode.words, List.map_append, List.map_flatMap]
          exact hheadLow.append htailLow
        · exact hheadHigh.append htailHigh
  · intro p hl hh
    rw [hym p (hh.imp id (fun h => by omega)), hgm p (hl.imp id (fun h => by omega)), hfmem,
      hdm p (hl.imp (fun h => by dsimp [lowRows]; omega) (fun h => by dsimp [lowEnd, lowRows]; omega))
        (hh.imp (fun h => by dsimp [highRows]; omega) (fun h => by dsimp [highEnd, highRows]; omega)), hcmem]

/-- Decode a packed root and write its preorder words and high-word suffix. -/
def readWideRootCode : Code Basis.standard 80 :=
  wideReadRootCode wideReadLoweringRowsCode

/-- The root decoder allowance with the two-word lowering scan. -/
def wideReadRootTime : ℕ → ℕ :=
  wideReadRootBudget wideReadLoweringRowsTime

/-- Decode within the frontier with the logical rejection flag and, on acceptance,
the original preorder list reduced to word width and the high-word suffix. -/
theorem readWideRootCode_bounded {W L j : ℕ} (x : Data 80) (call : WideReadRootInput W L j x) :
    ∃ y, ExecBounded W L readWideRootCode x y (wideReadRootTime j) ∧ WideReadRootResult W j x y :=
  wideReadRootCode_bounded_of_afterPrefix wideReadLoweringRowsCode wideReadLoweringRowsTime x call
    (wideRootAfterPrefix_bounded call)

end DesignPIR.Lib.RAddr
