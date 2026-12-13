import DesignPIR.Lib.TwoServers.WidePathGeometry
import DesignPIR.Lib.TwoServers.TerminalWeightArray
import DesignPIR.Lib.SummariesAlt.ModulusTable

/-! # Generate the modulus table and terminal weights in server scratch -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries SummariesAlt RamKit

def twoTerminalModulusBase (H J jStar : ℕ) : ℕ := twoPrepGeometryEnd H J jStar

def twoTerminalWeightsBase (H J jStar : ℕ) : ℕ :=
  twoTerminalModulusBase H J jStar + stageFieldDegree J + 1

def twoTerminalWeightsEnd (H J jStar : ℕ) : ℕ :=
  twoTerminalWeightsBase H J jStar + truncationBlocks J jStar +
    3 * terminalArithmeticCapacity J + 2

private def weightBank : Fin 72 → Fin 160 := fun i => ⟨64 + i.val, by have := i.isLt; omega⟩

private theorem weightBank_inj : Function.Injective weightBank := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun k : Fin 160 => k.val) h
  change 64 + i.val = 64 + j.val at he
  omega

private def weightModBank : Fin 15 → Fin 160 := ![78, 136, 137, 138, 139, 140, 141, 142,
  143, 144, 145, 146, 147, 148, 149]

private theorem weightModBank_inj : Function.Injective weightModBank := by decide

private def wideTerminalSetup (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.const 148 jStar)) <|
  .seq (.op (Op.bin .sub 130 11 148)) <|
  .seq (.op (.copy 128 30)) <|
  .seq (.op (.copy 129 31)) <|
  .seq (.op (.copy 131 14)) <|
  .seq (.op (.const 137 (lagrangeWidth jStar + 1))) <|
  .seq (.op (Op.bin .mul 137 137 14)) <|
  .seq (.op (Op.bin .add 78 23 137)) <|
  .seq (.op (Op.bin .add 137 130 130)) <|
  .seq (.op (Op.bin .add 78 78 137)) <|
  .seq (.op (Op.bin .add 137 11 5)) <|
  .seq (.op (.const 136 4)) <|
  .seq (.op (Op.bin .mul 136 136 137)) <|
  .seq (.op (Op.bin .shiftLeft 83 136 11)) <|
  .seq (.op (Op.bin .add 132 78 136)) <|
  .seq (.op (Op.bin .add 132 132 5)) <|
  .seq (.op (.copy 25 132)) <|
  .seq (.op (Op.bin .add 79 132 14)) <|
  .seq (.op (Op.bin .add 80 79 83)) <|
  .seq (.op (Op.bin .add 81 80 83)) (.op (Op.bin .add 81 81 5))

def wideTerminalWeightsCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (wideTerminalSetup jStar) <|
    .seq (modulusTableCode.rename weightModBank) (terminalWeightArrayCode.rename weightBank)

def wideTerminalWeightsSteps (J jStar : ℕ) : ℕ :=
  21 + modulusTableTime (stageFieldDegree J) + terminalWeightArrayBudget jStar (J - jStar)

private def weightScratchBase (H J jStar : ℕ) : ℕ :=
  twoTerminalWeightsBase H J jStar + truncationBlocks J jStar

private def weightScratchCoefficients (H J jStar : ℕ) : ℕ :=
  weightScratchBase H J jStar + terminalArithmeticCapacity J

private def weightScratchOutput (H J jStar : ℕ) : ℕ :=
  weightScratchCoefficients H J jStar + terminalArithmeticCapacity J + 1

set_option maxHeartbeats 1400000 in
private theorem wideTerminalSetup_exec {W H J jStar : ℕ} {x : Data 160}
    (hj : jStar ≤ J) (hEnd : Fits W (twoTerminalWeightsEnd H J jStar))
    (h5 : x.regs 5 = 1) (hJ : x.regs 11 = J)
    (hD : x.regs 14 = truncationBlocks J jStar) (h23 : x.regs 23 = twoPrepGeometryBase H J jStar) :
    ∃ y, Exec W (wideTerminalSetup jStar) x y 21 ∧
      y.regs 78 = twoTerminalModulusBase H J jStar ∧
      y.regs 136 = stageFieldDegree J ∧
      y.regs 83 = terminalArithmeticCapacity J ∧
      y.regs 79 = weightScratchBase H J jStar ∧
      y.regs 80 = weightScratchCoefficients H J jStar ∧
      y.regs 81 = weightScratchOutput H J jStar ∧
      y.regs 128 = x.regs 30 ∧ y.regs 129 = x.regs 31 ∧
      y.regs 130 = J - jStar ∧ y.regs 131 = truncationBlocks J jStar ∧
      y.regs 132 = twoTerminalWeightsBase H J jStar ∧
      y.regs 25 = twoTerminalWeightsBase H J jStar ∧
      y.mem = x.mem ∧ ∀ r : Fin 160, r.val < 64 → r ≠ 25 → y.regs r = x.regs r := by
  let d := truncationBlocks J jStar
  let depth := J - jStar
  let g := twoPrepGeometryBase H J jStar
  let m := stageFieldDegree J
  let mod := twoTerminalModulusBase H J jStar
  let out := twoTerminalWeightsBase H J jStar
  let s := weightScratchBase H J jStar
  let c := weightScratchCoefficients H J jStar
  let p := weightScratchOutput H J jStar
  let cap := terminalArithmeticCapacity J
  let row := lagrangeWidth jStar + 1
  have hd : 0 < d := Nat.two_pow_pos _
  have hm : m = 4 * (J + 1) := by unfold m stageFieldDegree; omega
  have hcap : cap = m <<< J := by rw [Nat.shiftLeft_eq, hm]; rfl
  have hgRow : g + row * d = twoPrepAncestryBase H J jStar := by
    dsimp [twoPrepAncestryBase, row, d, emitPathGeometryWords, truncationBlocks, g]
    ring
  have hmod : twoPrepAncestryBase H J jStar + 2 * depth = mod := rfl
  have hor : mod + m + 1 = out := rfl
  have hs : out + d = s := rfl
  have hc : s + cap = c := rfl
  have hp : c + cap + 1 = p := rfl
  have hEndEq : p + (cap + 1) = twoTerminalWeightsEnd H J jStar := by
    dsimp [p, s, c, cap, out, d, weightScratchOutput, weightScratchCoefficients, weightScratchBase, twoTerminalWeightsEnd]
    omega
  have hEnd' : Fits W (p + (cap + 1)) := hEndEq.symm ▸ hEnd
  have hFitP : Fits W p := hEnd'.of_le (by omega)
  have hFitPC : Fits W (c + cap) := hFitP.of_le (by rw [hp.symm]; omega)
  have hFitC : Fits W c := hFitPC.of_le (by omega)
  have hFitS : Fits W s := hFitC.of_le (by rw [hc.symm]; omega)
  have hFitO : Fits W out := hFitS.of_le (by rw [hs.symm]; omega)
  have hFitMD : Fits W (mod + m) := hFitO.of_le (by rw [hor.symm]; omega)
  have hFitM : Fits W m := hFitMD.of_le (by omega)
  have hFour : Fits W 4 := hFitM.of_le (by rw [hm]; omega)
  have hJ1 : Fits W (J + 1) := hFitM.of_le (by rw [hm]; omega)
  have hjFit : Fits W jStar := hJ1.of_le (by omega)
  have hDepth : Fits W depth := hJ1.of_le (by dsimp [depth]; omega)
  have hFitMod : Fits W mod := hFitMD.of_le (by omega)
  have hFitTwo : Fits W (2 * depth) := hFitMod.of_le (by rw [hmod.symm]; omega)
  have hFitG : Fits W (twoPrepAncestryBase H J jStar) := hFitMod.of_le (by rw [hmod.symm]; omega)
  have hFitRows : Fits W (row * d) := hFitG.of_le (by rw [hgRow.symm]; omega)
  have hFitRow : Fits W row := hFitRows.of_le (Nat.le_mul_of_pos_right _ hd)
  have hFitCap : Fits W cap := hEnd'.of_le (by omega)
  have hDbl : J - jStar + (J - jStar) = 2 * depth := by change depth + depth = _; omega
  have hModCalc : twoPrepGeometryBase H J jStar + (lagrangeWidth jStar + 1) * truncationBlocks J jStar +
      (J - jStar + (J - jStar)) = mod := by
    change g + row * d + (depth + depth) = mod
    rw [hgRow, hDbl, hmod]
  unfold wideTerminalSetup
  wram_exec [h5, hJ, hD, h23, hj, hjFit, hDepth, hFitRow, hFitRows, hgRow, hFitG,
    hFitTwo, hModCalc, hFitMod, hFour, hJ1, ← hm, hFitM, ← hcap, hFitCap,
    hFitMD, hor, hFitO, hs, hFitS, hc, hFitC, hFitPC, hp, hFitP]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r hr h25
  have hn (i : Fin 160) (hi : 64 ≤ i.val) : r ≠ i := by rintro rfl; omega
  simp [h25, hn 78 (by decide), hn 79 (by decide), hn 80 (by decide), hn 81 (by decide),
    hn 83 (by decide), hn 128 (by decide), hn 129 (by decide), hn 130 (by decide),
    hn 131 (by decide), hn 132 (by decide), hn 136 (by decide), hn 137 (by decide), hn 148 (by decide)]

set_option maxHeartbeats 1700000 in
/-- Fill the fixed-stage weights using the accepted preorder workspace.
The geometry and server output sit below the newly allocated modulus and weight blocks. -/
theorem wideTerminalWeightsCode_execBounded {W L H J jStar : ℕ} {x : Data 160}
    {stages : TruncationStages jStar (J - jStar)}
    (hstages : TruncationStages.Valid (J - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - jStar) stages)
    (trace : TruncationTrace jStar (J - jStar) stages)
    (hj : jStar ≤ J) (hWidth : lagrangeWidth J ≤ W) (hDegree : stageFieldDegree J < W)
    (hEnd : Fits W (twoTerminalWeightsEnd H J jStar))
    (hLimit : twoTerminalWeightsEnd H J jStar ≤ L)
    (h5 : x.regs 5 = 1) (hJ : x.regs 11 = J) (hD : x.regs 14 = truncationBlocks J jStar)
    (h23 : x.regs 23 = twoPrepGeometryBase H J jStar)
    (h30 : x.regs 30 = twoPathRoot H)
    (h31 : x.regs 31 = nodeWorkspaceWords jStar (J - jStar))
    (hWords : Block.HoldsList (twoPathRoot H)
      (decodedPathOfTrace (J - jStar) trace).workspaceWords x.mem)
    (hShape : GeometryWorkspace jStar (J - jStar) (decodedPathOfTrace (J - jStar) trace)) :
    ∃ y, ExecBounded W L (wideTerminalWeightsCode jStar) x y (wideTerminalWeightsSteps J jStar) ∧
      y.regs 25 = twoTerminalWeightsBase H J jStar ∧
      (∀ i : Fin (truncationBlocks J jStar),
        y.mem (twoTerminalWeightsBase H J jStar + i.val) =
          stageWord jStar (terminalWeightFormula (J - jStar) trace i 1)) ∧
      (∀ a < twoTerminalModulusBase H J jStar, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, r.val < 64 → r ≠ 25 → y.regs r = x.regs r := by
  let d := J - jStar
  let m := twoTerminalModulusBase H J jStar
  let out := twoTerminalWeightsBase H J jStar
  let e := twoTerminalWeightsEnd H J jStar
  let g := twoPrepGeometryBase H J jStar
  let span := nodeWorkspaceWords jStar d
  let s := weightScratchBase H J jStar
  let c := weightScratchCoefficients H J jStar
  let p := weightScratchOutput H J jStar
  let cap := terminalArithmeticCapacity J
  have hTop : jStar + d = J := Nat.add_sub_of_le hj
  have hSec : m + stageFieldDegree J < out := Nat.lt_succ_self _
  have hOutEnd : out + 2 ^ d ≤ e := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hOut : out ≤ e := (Nat.le_add_right _ _).trans hOutEnd
  have hModEnd : m + stageFieldDegree J < e := hSec.trans_le hOut
  have hSource : twoPathRoot H + span ≤ m := by
    have hG : twoPathRoot H + span ≤ g :=
      (twoPathRoot_workspace_le_stack hj).trans (Nat.le_add_right _ _)
    exact hG.trans ((Nat.le_add_right g _).trans (Nat.le_add_right _ _))
  have hEndEq : p + (cap + 1) = e := by
    dsimp [p, s, c, cap, out, d, weightScratchOutput, weightScratchCoefficients, weightScratchBase, twoTerminalWeightsEnd, e]
    omega
  have hW : 0 < W := by omega
  obtain ⟨a, ha, ha78, ha136, ha83, ha79, ha80, ha81, ha128, ha129, ha130, ha131,
    ha132, ha25, haMem, haLow⟩ := wideTerminalSetup_exec hj hEnd h5 hJ hD h23
  obtain ⟨b, hb, ⟨hbMod, hbMem, hb78, _, _⟩, hbFrame⟩ :=
    TreeMain.execBounded_rename_post (x := a) weightModBank_inj
      (modulus_table_code_execBounded hDegree (hEnd.of_le hModEnd.le) (hModEnd.trans_le hLimit) ha78 ha136)
  change b.regs 78 = m at hb78
  have hbLow (r : Fin 160) (hr : r.val < 64) : b.regs r = a.regs r := by
    apply hbFrame
    intro i h
    have hBound : ∀ j : Fin 15, 64 ≤ (weightModBank j).val := by decide
    have hf := hBound i
    rw [h] at hf
    omega
  have hb25 : b.regs 25 = out := (hbLow 25 (by decide)).trans ha25
  have hb83 : b.regs 83 = cap := (hbFrame 83 (by decide)).trans ha83
  have hb79 : b.regs 79 = s := (hbFrame 79 (by decide)).trans ha79
  have hb80 : b.regs 80 = c := (hbFrame 80 (by decide)).trans ha80
  have hb81 : b.regs 81 = p := (hbFrame 81 (by decide)).trans ha81
  let v := b.comap weightBank
  have hReady : TerminalArithmeticReady W (jStar + d) (twoPathRoot H) span ((v.comap terminalArrayBank).comap terminalAuxBank) := by
    rw [hTop]
    refine ⟨hDegree, hWidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Fits W (b.regs 78 + stageFieldDegree J)
      rw [hb78]
      exact hEnd.of_le hModEnd.le
    · intro n hn hn'
      change b.mem (b.regs 78 + n) = _
      rw [hb78]
      exact hbMod n hn hn'
    · change b.regs 79 + b.regs 83 ≤ b.regs 80
      rw [hb79, hb83, hb80]
      exact le_rfl
    · change b.regs 80 + b.regs 83 + 1 ≤ b.regs 81
      rw [hb80, hb83, hb81]
      exact le_rfl
    · change Fits W (b.regs 81 + (b.regs 83 + 1))
      rwa [hb81, hb83, hEndEq]
    · left
      change b.regs 78 + stageFieldDegree J < b.regs 79
      rw [hb78, hb79]
      exact hSec.trans_le (Nat.le_add_right _ _)
    · left
      change twoPathRoot H + span ≤ b.regs 79
      rw [hb79]
      exact hSource.trans ((Nat.le_add_right _ _).trans (hSec.le.trans (Nat.le_add_right _ _)))
    · intro j hj'
      change childOtherCount j ≤ b.regs 83
      rw [hb83]
      exact childOtherCount_le_capacity hj'
    · intro j hj' ℓ hℓ
      change loweringNodeCount j ℓ - 1 ≤ b.regs 83
      rw [hb83]
      exact loweringOtherCount_le_capacity hj' hℓ
  have hbBefore (k : ℕ) (hk : k < m) : b.mem k = x.mem k := by
    have hMem := hbMem k (Or.inl (hk.trans (Nat.lt_succ_self m)))
    exact hMem.trans (congrFun haMem k)
  have hWs : HasWorkspaceWords v.mem (twoPathRoot H) (decodedPathOfTrace d trace).workspaceWords := by
    intro i hi
    have hLen := hShape.length_words
    have hslt : i < span := by change i < _ at hi; rwa [hLen] at hi
    have hk : twoPathRoot H + i < m := (Nat.add_lt_add_left hslt _).trans_le hSource
    change b.mem _ = _
    rw [hbBefore _ hk]
    exact hWords.get i hi
  have hScratch : v.regs 17 + (v.regs 19 + 1) ≤ L := by
    change b.regs 81 + (b.regs 83 + 1) ≤ L
    rw [hb81, hb83, hEndEq]
    exact hLimit
  obtain ⟨y, hy, ⟨hyWords, hyFrame⟩, hyRegs⟩ :=
    TreeMain.execBounded_rename_post (x := b) weightBank_inj
    (terminalWeightArrayCode_execBounded hstages hnodes trace hW
      (show v.regs 64 = twoPathRoot H from (hbFrame 128 (by decide)).trans (ha128.trans h30))
      (show v.regs 65 = span from (hbFrame 129 (by decide)).trans (ha129.trans h31))
      (show v.regs 66 = d from (hbFrame 130 (by decide)).trans ha130)
      (show v.regs 67 = 2 ^ d from (hbFrame 131 (by decide)).trans ha131)
      (show v.regs 68 = out from (hbFrame 132 (by decide)).trans ha132)
      (hEnd.of_le hOutEnd) (hSource.trans ((Nat.le_add_right _ _).trans hSec.le))
      (by change b.regs 78 + stageFieldDegree (jStar + d) < out; rwa [hb78, hTop])
      (show out + 2 ^ d ≤ b.regs 79 from hb79.symm ▸ le_rfl)
      (hOutEnd.trans hLimit) hScratch hWs hShape.length_words hReady)
  have hyLow (r : Fin 160) (hr : r.val < 64) : y.regs r = b.regs r :=
    hyRegs r (fun i h => by
      have he := congrArg (fun k : Fin 160 => k.val) h
      change 64 + i.val = r.val at he
      omega)
  refine ⟨y, ?_, (hyLow 25 (by decide)).trans hb25, hyWords, ?_, ?_⟩
  · have hOnly : IsRegOnlyCode (wideTerminalSetup jStar) := by
      simp [wideTerminalSetup, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
    have hSetup : ExecBounded W L (wideTerminalSetup jStar) x a 21 :=
      ExecBounded.of_execWithin_regOnly hOnly ha.within
    apply (hSetup.seq (hb.seq hy)).mono
    unfold wideTerminalWeightsSteps
    omega
  · intro k hk
    exact (hyFrame k (hk.trans_le ((Nat.le_add_right _ _).trans hSec.le))).trans (hbBefore k hk)
  · intro r hr h25
    exact (hyLow r hr).trans ((hbLow r hr).trans (haLow r hr h25))

/-- The same terminal-weight computation with only a step allowance. -/
theorem wideTerminalWeightsCode_execWithin {W H J jStar : ℕ} {x : Data 160}
    {stages : TruncationStages jStar (J - jStar)}
    (hstages : TruncationStages.Valid (J - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - jStar) stages)
    (trace : TruncationTrace jStar (J - jStar) stages)
    (hj : jStar ≤ J) (hWidth : lagrangeWidth J ≤ W) (hDegree : stageFieldDegree J < W)
    (hEnd : Fits W (twoTerminalWeightsEnd H J jStar))
    (h5 : x.regs 5 = 1) (hJ : x.regs 11 = J) (hD : x.regs 14 = truncationBlocks J jStar)
    (h23 : x.regs 23 = twoPrepGeometryBase H J jStar)
    (h30 : x.regs 30 = twoPathRoot H)
    (h31 : x.regs 31 = nodeWorkspaceWords jStar (J - jStar))
    (hWords : Block.HoldsList (twoPathRoot H)
      (decodedPathOfTrace (J - jStar) trace).workspaceWords x.mem)
    (hShape : GeometryWorkspace jStar (J - jStar) (decodedPathOfTrace (J - jStar) trace)) :
    ∃ y, ExecWithin W (wideTerminalWeightsCode jStar) x y (wideTerminalWeightsSteps J jStar) ∧
      y.regs 25 = twoTerminalWeightsBase H J jStar ∧
      (∀ i : Fin (truncationBlocks J jStar),
        y.mem (twoTerminalWeightsBase H J jStar + i.val) =
          stageWord jStar (terminalWeightFormula (J - jStar) trace i 1)) ∧
      (∀ a < twoTerminalModulusBase H J jStar, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, r.val < 64 → r ≠ 25 → y.regs r = x.regs r := by
  obtain ⟨y, hy, hBase, hWeights, hFrame, hRegs⟩ :=
    wideTerminalWeightsCode_execBounded hstages hnodes trace hj hWidth hDegree hEnd le_rfl
      h5 hJ hD h23 h30 h31 hWords hShape
  exact ⟨y, hy.toExecWithin, hBase, hWeights, hFrame, hRegs⟩

/-- Compute the summary base immediately above the weight and field scratch arrays. -/
private def wideTerminalEndCode : Code Basis.standard 160 :=
  .seq (.op (.bin .add 152 11 5)) <|
  .seq (.op (.const 153 4)) <|
  .seq (.op (.bin .mul 152 153 152)) <|
  .seq (.op (.bin .shiftLeft 152 152 11)) <|
  .seq (.op (.const 153 3)) <|
  .seq (.op (.bin .mul 152 153 152)) <|
  .seq (.op (.bin .add 152 152 5)) <|
  .seq (.op (.bin .add 152 152 5)) <|
  .seq (.op (.bin .add 29 25 14)) (.op (.bin .add 29 29 152))

/-- The direct server needs the weights and the start of the following summary array. -/
def wideTerminalWeightsWithEndCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (wideTerminalWeightsCode jStar) wideTerminalEndCode

/-- The direct server uses ten further register operations to obtain the summary base. -/
def wideTerminalWeightsWithEndSteps (J jStar : ℕ) : ℕ := wideTerminalWeightsSteps J jStar + 10

set_option maxHeartbeats 700000 in
private theorem wideTerminalEndCode_exec {W H J jStar : ℕ} {x : Data 160}
    (hEnd : Fits W (twoTerminalWeightsEnd H J jStar))
    (h5 : x.regs 5 = 1) (hJ : x.regs 11 = J) (hD : x.regs 14 = truncationBlocks J jStar)
    (h25 : x.regs 25 = twoTerminalWeightsBase H J jStar) :
    ∃ y, Exec W wideTerminalEndCode x y 10 ∧
      y.regs 29 = twoTerminalWeightsEnd H J jStar ∧ y.mem = x.mem ∧
      ∀ r : Fin 160, r.val < 64 → r ≠ 29 → y.regs r = x.regs r := by
  let out := twoTerminalWeightsBase H J jStar
  let d := truncationBlocks J jStar
  let cap := terminalArithmeticCapacity J
  let degree := stageFieldDegree J
  let e := twoTerminalWeightsEnd H J jStar
  have he : out + d + (3 * cap + 2) = e := by
    dsimp [e, twoTerminalWeightsEnd, d, cap, out]
    omega
  have hm : degree = 4 * (J + 1) := rfl
  have hcap : cap = degree <<< J := by rw [Nat.shiftLeft_eq]; rfl
  have hdc : degree ≤ cap := by
    rw [hcap, Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hCap : Fits W cap := hEnd.of_le (by change cap ≤ e; rw [← he]; omega)
  have hDegree : Fits W degree := hCap.of_le hdc
  have h4 : Fits W 4 := hDegree.of_le (by rw [hm]; omega)
  have h3 : Fits W 3 := h4.of_le (by decide)
  have hJ1 : Fits W (J + 1) := hDegree.of_le (by rw [hm]; omega)
  have ho : Fits W (out + d) := hEnd.of_le (by change out + d ≤ e; rw [← he]; omega)
  have h3cap : Fits W (3 * cap) := hEnd.of_le (by change 3 * cap ≤ e; rw [← he]; omega)
  have h3cap1 : Fits W (3 * cap + 1) := hEnd.of_le (by change 3 * cap + 1 ≤ e; rw [← he]; omega)
  have h3cap2 : Fits W (3 * cap + 2) := hEnd.of_le (by change 3 * cap + 2 ≤ e; rw [← he]; omega)
  have h25' : x.regs 25 = out := h25
  have hD' : x.regs 14 = d := hD
  unfold wideTerminalEndCode
  wram_exec [h5, hJ, hD', h25', hJ1, h4, ← hm, hDegree, ← hcap, hCap, h3,
    h3cap, h3cap1, h3cap2, ho, he, hEnd]
  refine ⟨rfl, rfl, ?_⟩
  intro r hr h29
  have h152 : r ≠ 152 := by rintro rfl; contradiction
  have h153 : r ≠ 153 := by rintro rfl; contradiction
  simp [h29, h152, h153]

/-- Read all terminal weights and retain the summary base in register 29. The
canonical geometry and the packed output prefix remain available to the caller. -/
theorem wideTerminalWeightsWithEndCode_execBounded {W L H J jStar : ℕ} {x : Data 160}
    {stages : TruncationStages jStar (J - jStar)}
    (hstages : TruncationStages.Valid (J - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - jStar) stages)
    (trace : TruncationTrace jStar (J - jStar) stages)
    (hj : jStar ≤ J) (hWidth : lagrangeWidth J ≤ W) (hDegree : stageFieldDegree J < W)
    (hEnd : Fits W (twoTerminalWeightsEnd H J jStar))
    (hLimit : twoTerminalWeightsEnd H J jStar ≤ L)
    (h5 : x.regs 5 = 1) (hJ : x.regs 11 = J) (hD : x.regs 14 = truncationBlocks J jStar)
    (h23 : x.regs 23 = twoPrepGeometryBase H J jStar)
    (h30 : x.regs 30 = twoPathRoot H)
    (h31 : x.regs 31 = nodeWorkspaceWords jStar (J - jStar))
    (hWords : Block.HoldsList (twoPathRoot H)
      (decodedPathOfTrace (J - jStar) trace).workspaceWords x.mem)
    (hShape : GeometryWorkspace jStar (J - jStar) (decodedPathOfTrace (J - jStar) trace)) :
    ∃ y, ExecBounded W L (wideTerminalWeightsWithEndCode jStar) x y
      (wideTerminalWeightsWithEndSteps J jStar) ∧
      y.regs 25 = twoTerminalWeightsBase H J jStar ∧ y.regs 29 = twoTerminalWeightsEnd H J jStar ∧
      (∀ i : Fin (truncationBlocks J jStar),
        y.mem (twoTerminalWeightsBase H J jStar + i.val) =
          stageWord jStar (terminalWeightFormula (J - jStar) trace i 1)) ∧
      (∀ a < twoTerminalModulusBase H J jStar, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, r.val < 64 → r ≠ 25 → r ≠ 29 → y.regs r = x.regs r := by
  obtain ⟨a, ha, ha25, haWeights, haMem, haRegs⟩ :=
    wideTerminalWeightsCode_execBounded hstages hnodes trace hj hWidth hDegree hEnd hLimit
      h5 hJ hD h23 h30 h31 hWords hShape
  obtain ⟨y, hy, hy29, hyMem, hyRegs⟩ := wideTerminalEndCode_exec hEnd
    ((haRegs 5 (by decide) (by decide)).trans h5)
    ((haRegs 11 (by decide) (by decide)).trans hJ)
    ((haRegs 14 (by decide) (by decide)).trans hD) ha25
  have hyBound : ExecBounded W L wideTerminalEndCode a y 10 :=
    ExecBounded.of_execWithin_regOnly (by decide) hy.within
  exact ⟨y, ha.seq hyBound, (hyRegs 25 (by decide) (by decide)).trans ha25, hy29,
    fun i => (congrFun hyMem _).trans (haWeights i),
    fun p hp => (congrFun hyMem p).trans (haMem p hp),
    fun r hr h25 h29 => (hyRegs r hr h29).trans (haRegs r hr h25)⟩

end DesignPIR.Lib.TwoServers
