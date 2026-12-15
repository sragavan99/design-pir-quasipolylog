import DesignPIR.Lib.TreeServers.LeafPreparationComposition
import DesignPIR.Lib.TreeServers.LeafTerminalSummaryCall
import DesignPIR.Lib.TreeServers.NonrootEntryArgs
import DesignPIR.Lib.TreeServers.CanonicalSelectorTermSetup

/-! Install the runtime arguments for the terminal summary array. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain

/-- The cutoff table size depends only on the fixed cutoff and alphabet width. -/
noncomputable def leafTerminalCoordinateCount (jStar m : ℕ) : ℕ :=
  Fintype.card (TableCoordinate (Fin (2 ^ m)) (lagrangeQueryDictionary jStar))

private abbrev terminalNumbersJ : Fin 64 := 0
private abbrev terminalNumbersOne : Fin 64 := 13
private abbrev terminalNumbersStage : Fin 64 := 14
private abbrev terminalNumbersDepth : Fin 64 := 15
private abbrev terminalNumbersWidth : Fin 64 := 16
private abbrev terminalNumbersCount : Fin 64 := 17
private abbrev terminalNumbersStackWords : Fin 64 := 28
private abbrev terminalNumbersCap : Fin 64 := 29
private abbrev terminalNumbersCoordinates : Fin 64 := 30
private abbrev terminalNumbersCutoffWidth : Fin 64 := 31
private abbrev terminalNumbersBits : Fin 64 := 32
private abbrev terminalNumbersScratch : Fin 64 := 34
private abbrev terminalNumbersDivisor : Fin 64 := 35

/-- Derive the selected stage, terminal count, and interpreter stack size from
the root stage at runtime. The fixed leaf cutoff determines the table size. -/
noncomputable def leafTerminalNumbersCode (jStar level m : ℕ) : Code Basis.standard 64 :=
  ram[
    terminalNumbersOne ← #1;
    terminalNumbersScratch ← #(level * jStar);
    terminalNumbersStage ← terminalNumbersJ - terminalNumbersScratch;
    terminalNumbersScratch ← #jStar;
    terminalNumbersDepth ← terminalNumbersStage - terminalNumbersScratch;
    terminalNumbersWidth ← terminalNumbersStage + terminalNumbersOne;
    terminalNumbersWidth ← terminalNumbersOne <<< terminalNumbersWidth;
    terminalNumbersWidth ← terminalNumbersWidth - terminalNumbersOne;
    terminalNumbersCount ← terminalNumbersOne <<< terminalNumbersDepth;
    terminalNumbersScratch ← #(2 * jStar + 1);
    terminalNumbersScratch ← terminalNumbersScratch + terminalNumbersDepth;
    terminalNumbersStackWords ← terminalNumbersDepth * terminalNumbersScratch;
    terminalNumbersStackWords ← terminalNumbersStackWords + terminalNumbersOne;
    terminalNumbersScratch ← terminalNumbersStage - terminalNumbersOne;
    terminalNumbersScratch ← terminalNumbersStage * terminalNumbersScratch;
    terminalNumbersDivisor ← #2;
    terminalNumbersScratch ← terminalNumbersScratch / terminalNumbersDivisor;
    terminalNumbersCap ← terminalNumbersOne + terminalNumbersScratch;
    terminalNumbersCoordinates ← #(leafTerminalCoordinateCount jStar m);
    terminalNumbersCutoffWidth ← #(lagrangeWidth jStar);
    terminalNumbersBits ← #m
  ]

structure LeafTerminalNumbersAt (J jStar level m : ℕ) (x : Data 64) : Prop where
  one : x.regs 13 = 1
  stage : x.regs 14 = J - level * jStar
  depth : x.regs 15 = J - level * jStar - jStar
  width : x.regs 16 = lagrangeWidth (J - level * jStar)
  terminalCount : x.regs 17 = truncationBlocks (J - level * jStar) jStar
  stackWords : x.regs 28 = canonicalSelectorStackWords jStar (J - level * jStar - jStar)
  cap : x.regs 29 = lagrangeQueryCap (J - level * jStar)
  coordinates : x.regs 30 = leafTerminalCoordinateCount jStar m
  cutoffWidth : x.regs 31 = lagrangeWidth jStar
  bits : x.regs 32 = m

set_option maxHeartbeats 1300000 in
theorem leaf_terminal_numbers_execBounded {W L J jStar level m : ℕ} {x : Data 64}
    (hJ : x.regs 0 = J) (hStage : (level + 1) * jStar ≤ J)
    (hPower : Fits W (2 ^ (J + 1))) (hSquare : Fits W (4 * (J + 1) ^ 2 + 32))
    (hCoordinates : Fits W (leafTerminalCoordinateCount jStar m)) (hBits : Fits W m) :
    ∃ y, ExecBounded W L (leafTerminalNumbersCode jStar level m) x y 21 ∧
      LeafTerminalNumbersAt J jStar level m y ∧ y.mem = x.mem ∧
      ∀ i : Fin 64, i.val < 13 → y.regs i = x.regs i := by
  change x.regs terminalNumbersJ = J at hJ
  let j := J - level * jStar
  let d := j - jStar
  have hStage' := hStage
  rw [Nat.succ_mul] at hStage'
  have hJLe : j ≤ J := Nat.sub_le ..
  have hdLe : d ≤ J := (Nat.sub_le ..).trans hJLe
  have hCut : jStar ≤ J := by omega
  have hJFit : ∀ k ≤ J + 1, Fits W k :=
    fun k hk => hPower.of_le (hk.trans Nat.lt_two_pow_self.le)
  have hPow : ∀ k ≤ J + 1, Fits W (2 ^ k) :=
    fun k hk => hPower.of_le (Nat.pow_le_pow_right two_pos hk)
  have hWidth : Fits W (lagrangeWidth j) := (hPow _ (by omega)).of_le (Nat.sub_le ..)
  have hCutWidth : Fits W (lagrangeWidth jStar) := (hPow _ (by omega)).of_le (Nat.sub_le ..)
  have hStackFac : 2 * jStar + 1 + d ≤ 2 * (J + 1) := by
    have hd : d ≤ J - jStar := Nat.sub_le_sub_right hJLe _
    omega
  have hStackMul : d * (2 * jStar + 1 + d) ≤ (J + 1) * (2 * (J + 1)) :=
    Nat.mul_le_mul (by omega) hStackFac
  have hStackFit : Fits W (d * (2 * jStar + 1 + d) + 1) := hSquare.of_le (by
    rw [pow_two]
    nlinarith only [hStackMul, Nat.zero_le ((J + 1) * (J + 1))])
  have hStackProductFit := hStackFit.of_le (Nat.le_succ _)
  have hLinear : J + 1 ≤ (J + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hSquareNum : (J + 1) ^ 2 ≤ 4 * (J + 1) ^ 2 + 32 := by omega
  have hCapMul : j * (j - 1) ≤ (J + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by have := Nat.sub_le j 1; omega)
  have hCapDiv : j * (j - 1) / 2 ≤ j * (j - 1) := Nat.div_le_self ..
  have hCapMulFit := hSquare.of_le (hCapMul.trans hSquareNum)
  have hCapDivFit := hCapMulFit.of_le hCapDiv
  have hCapFit : Fits W (1 + j * (j - 1) / 2) := hSquare.of_le (by omega)
  have hFits : ∃ y, Exec W (leafTerminalNumbersCode jStar level m) x y 21 ∧
      LeafTerminalNumbersAt J jStar level m y ∧ y.mem = x.mem ∧
      ∀ i : Fin 64, i.val < 13 → y.regs i = x.regs i := by
    unfold leafTerminalNumbersCode
    wram_exec (disch := first | assumption | apply hJFit; omega | apply hPow; omega | apply hSquare.of_le; omega)
      [hJ, Nat.shiftLeft_eq, Nat.one_mul, j, d, hWidth, lagrangeWidth, Nat.choose_two_right]
    refine ⟨?_, rfl, ?_⟩
    · constructor <;> wram_simp [hJ, Nat.shiftLeft_eq, Nat.one_mul, lagrangeWidth, truncationBlocks,
        canonicalSelectorStackWords, lagrangeQueryCap, Nat.choose_two_right, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]
    · intro i hi
      have hne (k : Fin 64) (hk : 13 ≤ k.val) : i ≠ k := by
        intro he
        have := congrArg Fin.val he
        omega
      simp only [Data.set_regs_of_ne (hne 13 (by decide)), Data.set_regs_of_ne (hne 14 (by decide)), Data.set_regs_of_ne (hne 15 (by decide)), Data.set_regs_of_ne (hne 16 (by decide)),
        Data.set_regs_of_ne (hne 17 (by decide)), Data.set_regs_of_ne (hne 28 (by decide)), Data.set_regs_of_ne (hne 29 (by decide)), Data.set_regs_of_ne (hne 30 (by decide)), Data.set_regs_of_ne (hne 31 (by decide)),
        Data.set_regs_of_ne (hne 32 (by decide)), Data.set_regs_of_ne (hne 34 (by decide)), Data.set_regs_of_ne (hne 35 (by decide))]
  obtain ⟨y, hy, hPost⟩ := hFits
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold leafTerminalNumbersCode; repeat' constructor) hy.within, hPost⟩

private abbrev summaryBaseInput : Fin 64 := 1
private abbrev summaryStrideInput : Fin 64 := 2
private abbrev summaryPathBaseInput : Fin 64 := 3
private abbrev summaryPathStrideInput : Fin 64 := 4
private abbrev summaryPreorderWordsInput : Fin 64 := 5
private abbrev summaryPathStackInput : Fin 64 := 6
private abbrev summaryHeaderInput : Fin 64 := 7
private abbrev summaryPreorder : Fin 64 := 18
private abbrev summaryGeometry : Fin 64 := 19
private abbrev summaryMask : Fin 64 := 20
private abbrev summaryShared : Fin 64 := 21
private abbrev summaryWordsBase : Fin 64 := 22
private abbrev summaryPairs : Fin 64 := 23
private abbrev summaryDescriptors : Fin 64 := 24
private abbrev summaryFrames : Fin 64 := 25
private abbrev summaryStream : Fin 64 := 26
private abbrev summaryStack : Fin 64 := 27

private def leafTerminalAddressInit (level : ℕ) : Code Basis.standard 64 :=
  ram[
    summaryPreorder ← #level;
    summaryPreorder ← summaryPreorder * summaryPathStrideInput;
    summaryPreorder ← summaryPathBaseInput + summaryPreorder;
    summaryPreorder ← summaryPreorder + terminalNumbersOne;
    summaryGeometry ← summaryPreorder + summaryPreorderWordsInput;
    summaryGeometry ← summaryGeometry + summaryPathStackInput;
    summaryMask ← #(5 * level + 1);
    summaryMask ← summaryHeaderInput + summaryMask;
    summaryShared ← #(6 * level + 5);
    summaryShared ← summaryBaseInput + summaryShared;
    summaryWordsBase ← #8;
    summaryWordsBase ← summaryWordsBase * summaryStrideInput;
    summaryWordsBase ← summaryBaseInput + summaryWordsBase;
    summaryPairs ← summaryWordsBase + summaryStrideInput;
    summaryDescriptors ← summaryPairs + summaryStrideInput;
    summaryFrames ← summaryDescriptors + summaryStrideInput;
    summaryStream ← summaryFrames + summaryStrideInput;
    summaryStack ← summaryStream + summaryStrideInput
  ]

/-- Install the selected terminal preorder and geometry, read its shared
letters, and locate the summary and interpreter workspace slices. -/
def leafTerminalAddressCode (level : ℕ) : Code Basis.standard 64 :=
  .seq (leafTerminalAddressInit level) <|
    .seq (.op (.load summaryMask summaryMask)) (.op (.load summaryShared summaryShared))

structure LeafTerminalAddressesAt (H J jStar level span : ℕ) (memory : ℕ → ℕ) (x : Data 64) : Prop where
  preorder : x.regs 18 = prepComponentCandidateBase H J jStar (level + 1) level + 1
  geometry : x.regs 19 = prepComponentGeometryBase H J jStar (level + 1) level
  mask : x.regs 20 = memory (prepComponentHeaderBase H (level + 1) + 5 * level + 1)
  shared : x.regs 21 = memory (H + 6 * level + 5)
  summary : x.regs 22 = H + 8 * span
  pairs : x.regs 23 = H + 9 * span
  descriptors : x.regs 24 = H + 10 * span
  frames : x.regs 25 = H + 11 * span
  stream : x.regs 26 = H + 12 * span
  stack : x.regs 27 = H + 13 * span

set_option maxHeartbeats 1400000 in
theorem leaf_terminal_addresses_execBounded {W L H J jStar level span : ℕ} {x : Data 64}
    (hBase : x.regs 1 = H) (hSpan : x.regs 2 = span)
    (hPath : x.regs 3 = prepComponentPathBase H (level + 1))
    (hStride : x.regs 4 = prepComponentPathStride J jStar)
    (hPreorder : x.regs 5 = prepComponentPreorderWords J jStar)
    (hStack : x.regs 6 = prepComponentStackWords J jStar)
    (hHeader : x.regs 7 = prepComponentHeaderBase H (level + 1)) (hOne : x.regs 13 = 1)
    (hFit : Fits W L) (hPrepRoom : prepComponentModuliBase H J jStar (level + 1) ≤ L)
    (hScratch : H + 13 * span ≤ L) (hPos : 0 < span) :
    ∃ y, ExecBounded W L (leafTerminalAddressCode level) x y 20 ∧
      LeafTerminalAddressesAt H J jStar level span x.mem y ∧ y.mem = x.mem ∧
      ∀ k : Fin 64, k.val < 18 ∨ 28 ≤ k.val → y.regs k = x.regs k := by
  let path := prepComponentPathBase H (level + 1)
  let stride := prepComponentPathStride J jStar
  let preorder := prepComponentPreorderWords J jStar
  let stack := prepComponentStackWords J jStar
  let header := prepComponentHeaderBase H (level + 1)
  have hStrideEq : stride = 1 + preorder + stack + prepComponentGeometryWords J + 2 * J := rfl
  have hRoom : path + (level + 1) * stride ≤ L := hPrepRoom
  have hEnd : path + level * stride + stride ≤ L := by
    simpa only [Nat.succ_mul, Nat.add_assoc] using hRoom
  have hPathEq : path = H + 17 * (level + 1) := rfl
  have hHeaderEq : header = H + 6 * (level + 1) := rfl
  have hMaskBelow : header + 5 * level + 1 < L := by omega
  have hSharedBelow : H + 6 * level + 5 < L := by omega
  have hMaskEq : header + (5 * level + 1) = header + 5 * level + 1 := by omega
  have hAdd (k : ℕ) : H + k * span + span = H + (k + 1) * span := by
    rw [Nat.succ_mul, Nat.add_assoc]
  have hFitLo (k : ℕ) (hk : k ≤ L) : Fits W k := hFit.of_le hk
  have hB1 : x.regs summaryBaseInput = H := hBase
  have hB2 : x.regs summaryStrideInput = span := hSpan
  have hP : x.regs summaryPathBaseInput = path := hPath
  have hS : x.regs summaryPathStrideInput = stride := hStride
  have hPr : x.regs summaryPreorderWordsInput = preorder := hPreorder
  have hSt : x.regs summaryPathStackInput = stack := hStack
  have hHe : x.regs summaryHeaderInput = header := hHeader
  have hO : x.regs terminalNumbersOne = 1 := hOne
  have hA : ∃ a, Exec W (leafTerminalAddressInit level) x a 18 ∧ a.mem = x.mem ∧
      a.regs 18 = prepComponentCandidateBase H J jStar (level + 1) level + 1 ∧
      a.regs 19 = prepComponentGeometryBase H J jStar (level + 1) level ∧
      a.regs 20 = header + 5 * level + 1 ∧ a.regs 21 = H + 6 * level + 5 ∧
      a.regs 22 = H + 8 * span ∧ a.regs 23 = H + 9 * span ∧ a.regs 24 = H + 10 * span ∧
      a.regs 25 = H + 11 * span ∧ a.regs 26 = H + 12 * span ∧ a.regs 27 = H + 13 * span ∧
      ∀ k : Fin 64, k.val < 18 ∨ 28 ≤ k.val → a.regs k = x.regs k := by
    unfold leafTerminalAddressInit
    wram_exec (disch := first | assumption | (apply hFitLo; omega))
      [hB1, hB2, hP, hS, hPr, hSt, hHe, hO, hMaskEq, hAdd]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hP, hS, hO, prepComponentCandidateBase, path, stride]
    · wram_simp [hP, hS, hPr, hSt, hO, prepComponentGeometryBase, prepComponentStackBase,
        prepComponentCandidateBase, path, stride, preorder, stack]
    · wram_simp [hHe, hMaskEq]
    · wram_simp [hB1, Nat.add_assoc]
    · wram_simp [hB1, hB2]
    · wram_simp [hB1, hB2, hAdd]
    · wram_simp [hB1, hB2, hAdd]
    · wram_simp [hB1, hB2, hAdd]
    · wram_simp [hB1, hB2, hAdd]
    · wram_simp [hB1, hB2, hAdd]
    · intro k hk
      have hne (i : Fin 64) (hi : 18 ≤ i.val ∧ i.val < 28) : k ≠ i := by
        intro he
        have := congrArg Fin.val he
        omega
      simp only [Data.set_regs_of_ne (hne 18 (by decide)), Data.set_regs_of_ne (hne 19 (by decide)), Data.set_regs_of_ne (hne 20 (by decide)), Data.set_regs_of_ne (hne 21 (by decide)),
        Data.set_regs_of_ne (hne 22 (by decide)), Data.set_regs_of_ne (hne 23 (by decide)), Data.set_regs_of_ne (hne 24 (by decide)), Data.set_regs_of_ne (hne 25 (by decide)), Data.set_regs_of_ne (hne 26 (by decide)),
        Data.set_regs_of_ne (hne 27 (by decide))]
  obtain ⟨a, ha, haMem, haTree, haGeometry, haMask, haShared, haSummary, haPairs, haDescriptors, haFrames, haStream,
    haStack, haKeep⟩ := hA
  have haBounded : ExecBounded W L (leafTerminalAddressInit level) x a 18 :=
    ExecBounded.of_execWithin_regOnly (by unfold leafTerminalAddressInit; repeat' constructor) ha.within
  let b := a.set 20 (a.mem (a.regs 20))
  have hb : ExecBounded (B := Basis.standard) W L (.op (.load 20 20)) a b 1 :=
    ExecBounded.load (haMask.symm ▸ hMaskBelow)
  have hbShared : b.regs 21 = H + 6 * level + 5 := (Data.set_regs_of_ne (by decide) _).trans haShared
  let y := b.set 21 (b.mem (b.regs 21))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load 21 21)) b y 1 :=
    ExecBounded.load (hbShared.symm ▸ hSharedBelow)
  have hyKeep (k : Fin 64) (h20 : k ≠ 20) (h21 : k ≠ 21) : y.regs k = a.regs k :=
    (Data.set_regs_of_ne h21 _).trans (Data.set_regs_of_ne h20 _)
  have hyMask : y.regs 20 = x.mem (header + 5 * level + 1) :=
    (Data.set_regs_of_ne (by decide) _).trans <| (Data.set_regs_self ..).trans (by rw [haMask, haMem])
  have hyShared : y.regs 21 = x.mem (H + 6 * level + 5) :=
    (Data.set_regs_self ..).trans (by rw [hbShared]; exact congrFun haMem _)
  refine ⟨y, haBounded.seq (hb.seq hy), ⟨?_, ?_, hyMask, hyShared, ?_, ?_, ?_, ?_, ?_, ?_⟩, haMem, ?_⟩
  · exact (hyKeep _ (by decide) (by decide)).trans haTree
  · exact (hyKeep _ (by decide) (by decide)).trans haGeometry
  · exact (hyKeep _ (by decide) (by decide)).trans haSummary
  · exact (hyKeep _ (by decide) (by decide)).trans haPairs
  · exact (hyKeep _ (by decide) (by decide)).trans haDescriptors
  · exact (hyKeep _ (by decide) (by decide)).trans haFrames
  · exact (hyKeep _ (by decide) (by decide)).trans haStream
  · exact (hyKeep _ (by decide) (by decide)).trans haStack
  · intro k hk
    exact (hyKeep _ (by intro he; have := congrArg Fin.val he; omega)
      (by intro he; have := congrArg Fin.val he; omega)).trans (haKeep _ hk)

/-- Global slices 8 through 13 hold the summary and its local entry scratch. -/
def leafTerminalSummaryWorkspace (H J jStar level span : ℕ) : LeafTerminalSummaryWorkspace :=
  let j := J - level * jStar
  { readonlyEnd := H + 3 * span
    summaries := H + 8 * span
    pairs := H + 9 * span
    geometry := prepComponentGeometryBase H J jStar (level + 1) level
    preorder := prepComponentCandidateBase H J jStar (level + 1) level + 1
    moduli := H + span
    generator := SelectorUnitEntryWorkspace.forPath j jStar (H + 10 * span) (H + 11 * span) (H + 12 * span) span
    stack := H + 13 * span
    stackWords := canonicalSelectorStackWords jStar (j - jStar)
    scratchEnd := canonicalSelectorProviderBase H span + canonicalSelectorProviderSpan span level }

theorem leaf_terminal_summary_workspace_valid {H J jStar level span L : ℕ}
    (hStage : (level + 1) * jStar ≤ J)
    (hComponent : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span)
    (hModuli : J + 1 ≤ span) (hEnd : canonicalSelectorProviderBase H span + canonicalSelectorProviderSpan span level ≤ L) :
    let j := J - level * jStar
    let ws := leafTerminalSummaryWorkspace H J jStar level span
    truncationBlocks j jStar ≤ span →
    2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ span →
    6 * (entryLevelCount jStar (j - jStar) + 1) ≤ span →
    ws.stackWords ≤ span →
    ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L := by
  dsimp only
  intro hSummary hPairs hFrames hStack
  let j := J - level * jStar
  have hTop : j ≤ J := Nat.sub_le ..
  have hCutoff : jStar ≤ j := by
    rw [Nat.succ_mul] at hStage
    omega
  have hp := (canonical_prep_path_ends_before_moduli (H := H) (Fin.last level) hTop hCutoff).1
  have hg := prep_component_terminal_geometry_end (H := H) (Fin.last level) hTop hCutoff
  have hM : prepComponentModuliBase H J jStar (level + 1) ≤ H + span := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at hComponent
    omega
  simp only [Fin.val_last, j] at hp hg
  have hDesc : 6 * entryLevelCount jStar (J - level * jStar - jStar) ≤ span :=
    (Nat.mul_le_mul_left 6 (Nat.le_succ _)).trans hFrames
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, hEnd⟩
  all_goals
    dsimp [leafTerminalSummaryWorkspace, SelectorUnitEntryWorkspace.forPath, canonicalSelectorProviderBase] at *
    omega

private abbrev leafSummaryOracleSource : Fin 11 → Fin 64 := ![0, 11, 12, 1, 2, 1, 10, 16, 29, 8, 9]

private abbrev leafSummaryOracleDestination (depth : ℕ) : Fin 11 → Fin (leafPackedOracleRegisters depth) :=
  let regs := leafPackedOracleRegs depth
  ![leafPackedOracleGlobal depth 0, leafPackedOracleGlobal depth 1, leafPackedOracleGlobal depth 2,
    leafPackedOracleGlobal depth 3, leafPackedOracleGlobal depth 4, leafPackedOracleGlobal depth 5,
    leafPackedOracleGlobal depth 6, regs.width, regs.cap, regs.query, regs.length]

/-- Copy the packed query metadata and common selector header to their
protected registers outside the nested provider bank. -/
def leafSummaryOracleArgsCode {r : ℕ} (depth : ℕ) (bank : Fin 64 → Fin r)
    (native : Fin (leafPackedOracleRegisters depth) → Fin r) : Code Basis.standard r :=
  copyBank (bank ∘ leafSummaryOracleSource) (native ∘ leafSummaryOracleDestination depth) (bank 13)

set_option maxHeartbeats 700000 in
theorem leaf_summary_oracle_args_execBounded {r W L depth j queryBase N : ℕ}
    (bank : Fin 64 → Fin r) (native : Fin (leafPackedOracleRegisters depth) → Fin r)
    (hNative : native.Injective) (hSep : ∀ i k, bank i ≠ native k)
    (words : Fin 7 → ℕ) {x : Data r}
    (hHeader : ∀ i : Fin 7, x.regs (bank (leafSummaryOracleSource (i.castAdd 4))) = words i)
    (hWidth : x.regs (bank 16) = lagrangeWidth j)
    (hCap : x.regs (bank 29) = lagrangeQueryCap j)
    (hQueryBase : x.regs (bank 8) = queryBase) (hLength : x.regs (bank 9) = N) :
    ∃ y, ExecBounded W L (leafSummaryOracleArgsCode depth bank native) x y 12 ∧
      LeafPackedOracleReady depth j queryBase N words (fun _ => True) x.mem (y.comap native) ∧
      y.mem = x.mem ∧ ∀ k, (∀ i, native i ≠ k) → y.regs k = x.regs k := by
  have hDest : (leafSummaryOracleDestination depth).Injective := by
    intro i k h
    have hv := congrArg Fin.val h
    have hLen : 32 ≤ recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth) := by
      unfold recursiveSelectorOracleRegisters
      omega
    have hValue (q : Fin 11) : (leafSummaryOracleDestination depth q).val =
        (![25, 26, 27, 28, 29, 30, 31, 4, 5, 3,
          recursiveSelectorOracleRegisters 7 (recursiveSelectorRegisters 7 depth)] : Fin 11 → ℕ) q := by
      fin_cases q <;> rfl
    rw [hValue, hValue] at hv
    fin_cases i <;> fin_cases k <;> first | rfl | (simp at hv; done) | (simp at hv; omega)
  obtain ⟨y, hy, hyMem, hyCopies, hyKeep⟩ :=
    copyBank_execBounded (B := Basis.standard) (bank ∘ leafSummaryOracleSource)
      (native ∘ leafSummaryOracleDestination depth) (bank 13) (hNative.comp hDest) (fun i k => hSep _ _) W L x
  refine ⟨y, hy, ⟨?_, (hyCopies 7).trans hWidth, (hyCopies 8).trans hCap,
    (hyCopies 9).trans hQueryBase, (hyCopies 10).trans hLength, fun a _ => congrFun hyMem a⟩,
    hyMem, fun k hk => hyKeep k (fun i => hk _)⟩
  intro i
  have he : leafSummaryOracleDestination depth (i.castAdd 4) = leafPackedOracleGlobal depth i := by
    fin_cases i <;> rfl
  exact (congrArg (fun p => y.regs (native p)) he).symm.trans ((hyCopies (i.castAdd 4)).trans (hHeader i))

private abbrev leafSummaryCompletionBank : Fin 27 → Fin 64 := Fin.natAdd 37
private abbrev leafSummaryCompletionInputs : Fin 4 → Fin 64 := ![23, 16, 20, 21]
private abbrev leafSummaryCompletionSlots : Fin 4 → Fin 27 := ![0, 3, 6, 7]
private abbrev leafSummaryStackClearBank : Fin 6 → Fin 64 := ![27, 28, 36, 37, 38, 39]

/-- Compute the record extending only the selected component's shared letters. -/
def leafTerminalSharedRecordCode (m : ℕ) : Code Basis.standard 64 :=
  .seq (copyBank leafSummaryCompletionInputs (leafSummaryCompletionBank ∘ leafSummaryCompletionSlots) 13) <|
    .seq ((leafSharedCompletionCode m).rename leafSummaryCompletionBank)
      (.op (.copy 33 (leafSummaryCompletionBank 21)))

theorem leaf_terminal_shared_record_execBounded {Alphabet : Type} {m width base W L : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (shared : Finset (Fin width)) (letters : shared → Alphabet)
    {x : Data 64} (hW : 0 < W) (hBase : x.regs 23 = base) (hWidth : x.regs 16 = width)
    (hMask : x.regs 20 = recordPositionMask shared) (hLetters : x.regs 21 = (packedSharedCode letter shared letters).val)
    (hFit : Fits W (base + 2 * width)) (hBound : base + 2 * width ≤ L)
    (hMaskFit : Fits W (recordPositionMask shared)) (hLetterFit : Fits W (2 ^ m))
    (hWord : m * width ≤ W) :
    ∃ y, ExecBounded W L (leafTerminalSharedRecordCode m) x y
        (5 + ((4 + (regionAssignmentsTime 0 width + 10 * width + 8)) + 1)) ∧
      y.regs 33 = (recordCode letter (sharedCompletionRecord letter shared letters)).val ∧
      FrameWords x y base (2 * width) ∧
      ∀ k : Fin 64, k.val < 33 → y.regs k = x.regs k := by
  have hBank : leafSummaryCompletionBank.Injective := Fin.natAdd_injective 27 37
  obtain ⟨a, ha, haMem, haCopy, haRegs⟩ := copyBank_execBounded (B := Basis.standard)
    leafSummaryCompletionInputs (leafSummaryCompletionBank ∘ leafSummaryCompletionSlots) 13
    (hBank.comp (by decide)) (by decide) W L x
  obtain ⟨b, hb, ⟨hbWord, hbMem⟩, hbKeep⟩ := execBounded_rename_post (x := a) hBank
    (leaf_shared_completion_execBounded letter shared letters
      (x := a.comap leafSummaryCompletionBank) hW ((haCopy 0).trans hBase) ((haCopy 1).trans hWidth)
      ((haCopy 2).trans hMask) ((haCopy 3).trans hLetters) hFit hBound hMaskFit hLetterFit hWord)
  let y := b.set 33 (b.regs (leafSummaryCompletionBank 21))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 33 (leafSummaryCompletionBank 21))) b y 1 :=
    ExecBounded.copy
  refine ⟨y, ha.seq (hb.seq hy), (Data.set_regs_self ..).trans hbWord,
    fun k hk => (hbMem k hk).trans (congrFun haMem k), ?_⟩
  intro k hk
  have hn (i : Fin 27) : leafSummaryCompletionBank i ≠ k := by
    intro he
    have hv : 37 + i.val = k.val := congrArg Fin.val he
    omega
  refine (Data.set_regs_of_ne ?_ _).trans ((hbKeep _ hn).trans (haRegs _ (fun i => hn _)))
  intro e
  have hv : k.val = 33 := congrArg Fin.val e
  omega

/-- Initialize the local interpreter stack once before the summary loop. -/
def leafTerminalStackClearCode : Code Basis.standard 64 :=
  nonrootEntryStackClearCode.rename leafSummaryStackClearBank

theorem leaf_terminal_stack_clear_execBounded {W L stack stackWords : ℕ} {x : Data 64}
    (hW : 0 < W) (hStack : x.regs 27 = stack) (hWords : x.regs 28 = stackWords)
    (hFit : Fits W (stack + stackWords)) (hBound : stack + stackWords ≤ L) :
    ∃ y, ExecBounded W L leafTerminalStackClearCode x y (4 * stackWords + 6) ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧ FrameWords x y stack stackWords ∧
      ∀ k : Fin 64, k.val < 34 → y.regs k = x.regs k := by
  obtain ⟨y, hy, _, hyFit, hyMem, hyStack, hyWords, hyKeep⟩ :=
    nonroot_entry_stack_clear_execBounded leafSummaryStackClearBank (by decide) hW hStack hWords hFit hBound
  refine ⟨y, hy, hyFit, hyMem, ?_⟩
  intro k hk
  by_cases hs : k = 27
  · rwa [hs]
  by_cases hw : k = 28
  · rwa [hw]
  apply hyKeep
  intro i he
  have hv := congrArg Fin.val he
  fin_cases i
  · exact hs he.symm
  · exact hw he.symm
  all_goals norm_num [leafSummaryStackClearBank] at hv; omega

private noncomputable abbrev leafTerminalSummarySeedWords (H J jStar level span queryBase N : ℕ) : Fin 13 → ℕ :=
  ![J, H, span, prepComponentPathBase H (level + 1), prepComponentPathStride J jStar,
    prepComponentPreorderWords J jStar, prepComponentStackWords J jStar, prepComponentHeaderBase H (level + 1),
    queryBase, N, H + span, stageModulus jStar, stageFieldDegree jStar]

abbrev LeafTerminalSummarySeeds (H J jStar level span queryBase N : ℕ) (x : Data 64) : Prop :=
  ∀ i : Fin 13, x.regs (i.castAdd 51) = leafTerminalSummarySeedWords H J jStar level span queryBase N i

noncomputable def leafTerminalSummaryLocalCode (jStar level m : ℕ) : Code Basis.standard 64 :=
  .seq (leafTerminalNumbersCode jStar level m) <|
    .seq (leafTerminalAddressCode level) <|
      .seq (leafTerminalSharedRecordCode m) leafTerminalStackClearCode

def leafTerminalSummaryLocalTime (j jStar : ℕ) : ℕ :=
  21 + (20 + ((5 + ((4 + (regionAssignmentsTime 0 (lagrangeWidth j) + 10 * lagrangeWidth j + 8)) + 1)) +
    (4 * canonicalSelectorStackWords jStar (j - jStar) + 6)))

structure LeafTerminalSummaryLocalAt (H J jStar level span m W queryBase N record : ℕ)
    (reference : ℕ → ℕ) (x : Data 64) : Prop where
  seeds : LeafTerminalSummarySeeds H J jStar level span queryBase N x
  numbers : LeafTerminalNumbersAt J jStar level m x
  addresses : LeafTerminalAddressesAt H J jStar level span reference x
  shared_eq : x.regs 33 = record
  stack_fit : ∀ k < (leafTerminalSummaryWorkspace H J jStar level span).stackWords,
    Fits W (x.mem ((leafTerminalSummaryWorkspace H J jStar level span).stack + k))

set_option maxHeartbeats 1300000 in
theorem leaf_terminal_summary_local_execBounded
    {Alphabet : Type} {W L H J jStar level span m queryBase N : ℕ} (letter : Alphabet ≃ Fin (2 ^ m)) :
    let j := J - level * jStar
    let ws := leafTerminalSummaryWorkspace H J jStar level span
    ∀ (shared : Finset (Fin (lagrangeWidth j))) (letters : shared → Alphabet) {x : Data 64},
    LeafTerminalSummarySeeds H J jStar level span queryBase N x →
    x.mem (prepComponentHeaderBase H (level + 1) + 5 * level + 1) = recordPositionMask shared →
    x.mem (H + 6 * level + 5) = (packedSharedCode letter shared letters).val →
    (level + 1) * jStar ≤ J → 0 < span → 0 < W → Fits W L →
    Fits W (2 ^ (J + 1)) → Fits W (4 * (J + 1) ^ 2 + 32) →
    Fits W (leafTerminalCoordinateCount jStar m) → Fits W m →
    Fits W (recordPositionMask shared) → Fits W (2 ^ m) → m * lagrangeWidth j ≤ W →
    prepComponentModuliBase H J jStar (level + 1) ≤ L →
    ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L →
    ∃ y, ExecBounded W L (leafTerminalSummaryLocalCode jStar level m) x y (leafTerminalSummaryLocalTime j jStar) ∧
      LeafTerminalSummaryLocalAt H J jStar level span m W queryBase N
        (recordCode letter (sharedCompletionRecord letter shared letters)).val x.mem y ∧
      (∀ a, OutsideWords ws.pairs (2 * lagrangeWidth j) a → OutsideWords ws.stack ws.stackWords a → y.mem a = x.mem a) := by
  dsimp only
  intro shared letters x hx hMask hShared hStage hSpan hW hFit hPower hSquare hCoord hBit hMaskFit hLetterFit hWord
    hPrep hValid
  let ws := leafTerminalSummaryWorkspace H J jStar level span
  let j := J - level * jStar
  have hStackBound : ws.stack + ws.stackWords ≤ L := hValid.stackEnd.trans
    (hValid.oracle_le_scratchEnd.trans hValid.bound)
  have hStackBase : ws.stack ≤ L := (Nat.le_add_right ..).trans hStackBound
  have hPairStack : ws.pairs + 2 * lagrangeWidth j ≤ ws.stack :=
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left ..)) _).trans hValid.pairsEnd).trans
      (hValid.descriptors_le_frames.trans (hValid.frames_le_stream.trans hValid.stream_le_stack))
  have hPairBound := hPairStack.trans hStackBase
  obtain ⟨a, ha, haNumbers, haMem, haSeed⟩ :=
    leaf_terminal_numbers_execBounded (L := L) (hx 0) hStage hPower hSquare hCoord hBit
  have haInput : LeafTerminalSummarySeeds H J jStar level span queryBase N a :=
    fun i => (haSeed _ i.isLt).trans (hx i)
  obtain ⟨b, hb, hbAddresses, hbMem, hbKeep⟩ := leaf_terminal_addresses_execBounded
    (haInput 1) (haInput 2) (haInput 3) (haInput 4) (haInput 5) (haInput 6) (haInput 7) haNumbers.one
    hFit hPrep hStackBase hSpan
  have hbMask := hbAddresses.mask.trans ((congrFun haMem _).trans hMask)
  have hbShared := hbAddresses.shared.trans ((congrFun haMem _).trans hShared)
  have hbWidth := (hbKeep 16 (by decide)).trans haNumbers.width
  obtain ⟨c, hc, hcRecord, hcMem, hcKeep⟩ := leaf_terminal_shared_record_execBounded
    letter shared letters hW hbAddresses.pairs hbWidth hbMask hbShared (hFit.of_le hPairBound) hPairBound
    hMaskFit hLetterFit hWord
  have hcStack := (hcKeep 27 (by decide)).trans hbAddresses.stack
  have hcStackWords := (hcKeep 28 (by decide)).trans ((hbKeep 28 (by decide)).trans haNumbers.stackWords)
  obtain ⟨y, hy, hyStack, hyMem, hyKeep⟩ :=
    leaf_terminal_stack_clear_execBounded hW hcStack hcStackWords (hFit.of_le hStackBound) hStackBound
  have hcb (k : Fin 64) (hk : k.val < 33) : y.regs k = b.regs k :=
    (hyKeep k (hk.trans (by decide))).trans (hcKeep k hk)
  have hba (k : Fin 64) (hk : k.val < 18 ∨ (28 ≤ k.val ∧ k.val < 33)) : y.regs k = a.regs k :=
    (hcb k (by omega)).trans (hbKeep k (by omega))
  have hySeeds : LeafTerminalSummarySeeds H J jStar level span queryBase N y := fun i =>
    (hba _ (Or.inl (by have := i.isLt; change i.val < 18; omega))).trans (haInput i)
  have hyNumbers : LeafTerminalNumbersAt J jStar level m y :=
    ⟨(hba 13 (by decide)).trans haNumbers.one, (hba 14 (by decide)).trans haNumbers.stage,
      (hba 15 (by decide)).trans haNumbers.depth, (hba 16 (by decide)).trans haNumbers.width,
      (hba 17 (by decide)).trans haNumbers.terminalCount, (hba 28 (by decide)).trans haNumbers.stackWords,
      (hba 29 (by decide)).trans haNumbers.cap, (hba 30 (by decide)).trans haNumbers.coordinates,
      (hba 31 (by decide)).trans haNumbers.cutoffWidth, (hba 32 (by decide)).trans haNumbers.bits⟩
  have hyAddresses : LeafTerminalAddressesAt H J jStar level span x.mem y :=
    ⟨(hcb 18 (by decide)).trans hbAddresses.preorder, (hcb 19 (by decide)).trans hbAddresses.geometry,
      (hcb 20 (by decide)).trans (hbAddresses.mask.trans (congrFun haMem _)),
      (hcb 21 (by decide)).trans (hbAddresses.shared.trans (congrFun haMem _)),
      (hcb 22 (by decide)).trans hbAddresses.summary, (hcb 23 (by decide)).trans hbAddresses.pairs,
      (hcb 24 (by decide)).trans hbAddresses.descriptors, (hcb 25 (by decide)).trans hbAddresses.frames,
      (hcb 26 (by decide)).trans hbAddresses.stream, (hcb 27 (by decide)).trans hbAddresses.stack⟩
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), ⟨hySeeds, hyNumbers, hyAddresses,
    (hyKeep 33 (by decide)).trans hcRecord, hyStack⟩, ?_⟩
  intro addr hp hs
  exact (hyMem addr hs).trans ((hcMem addr hp).trans ((congrFun hbMem addr).trans (congrFun haMem addr)))

private abbrev leafSummaryInputRegs : Fin 12 → Fin 64 := ![22, 17, 30, 12, 19, 31, 33, 32, 23, 16, 20, 21]
private abbrev leafSummaryEntryInputs : Fin 7 → Fin 64 := ![13, 18, 10, 24, 25, 26, 27]

abbrev leafTerminalSummaryEntryBank {r depth : ℕ}
    (native : Fin (leafPackedOracleRegisters depth + 180) → Fin r) :
    Fin (leafPackedOracleRegisters depth + 82) → Fin r :=
  native ∘ summaryWordsBank (leafPackedOracleRegisters depth + 170) ∘
    finalTerminalEntryBank (leafPackedOracleRegisters depth)

abbrev leafTerminalSummaryOracleBank {r depth : ℕ}
    (native : Fin (leafPackedOracleRegisters depth + 180) → Fin r) :
    Fin (leafPackedOracleRegisters depth) → Fin r :=
  leafTerminalSummaryEntryBank native ∘ selectorUnitOracleBank (leafPackedOracleRegisters depth)

/-- Copy prepared summary, generator, and oracle registers to their consumer banks. -/
def leafTerminalSummaryInstallCode {r depth : ℕ} (jStar : ℕ) (bank : Fin 64 → Fin r)
    (native : Fin (leafPackedOracleRegisters depth + 180) → Fin r) : Code Basis.standard r :=
  .seq (leafSummaryArgsCode native (bank ∘ leafSummaryInputRegs)) <|
    .seq (nonrootEntryArgsCode (leafTerminalSummaryEntryBank native) (bank 15) (bank ∘ leafSummaryEntryInputs) jStar)
      (leafSummaryOracleArgsCode depth bank (leafTerminalSummaryOracleBank native))

set_option maxHeartbeats 1700000 in
theorem leaf_terminal_summary_install_execBounded {r depth W L H J jStar level span m queryBase N record mask shared : ℕ}
    (bank : Fin 64 → Fin r) (native : Fin (leafPackedOracleRegisters depth + 180) → Fin r)
    (hNative : native.Injective) (hSeparate : ∀ i k, bank i ≠ native k) {x : Data r}
    {reference : ℕ → ℕ} :
    let j := J - level * jStar
    let ws := leafTerminalSummaryWorkspace H J jStar level span
    let pr := leafPackedOracleRegisters depth
    let words := canonicalSelectorHeaderWords J jStar H span H (H + span)
    LeafTerminalSummaryLocalAt H J jStar level span m W queryBase N record reference (x.comap bank) →
    reference (prepComponentHeaderBase H (level + 1) + 5 * level + 1) = mask →
    reference (H + 6 * level + 5) = shared →
    (∀ a < ws.readonlyEnd, x.mem a = reference a) →
    (level + 1) * jStar ≤ J → Fits W j →
    ∃ y, ExecBounded W L (leafTerminalSummaryInstallCode jStar bank native) x y 40 ∧
      y.regs (native 0) = ws.summaries ∧ y.regs (native 1) = truncationBlocks j jStar ∧
      y.regs (native 2) = leafTerminalCoordinateCount jStar m ∧ y.regs (native 3) = stageFieldDegree jStar ∧
      LeafTerminalSummaryReady depth j jStar m W queryBase N record mask shared ws words reference
        ((y.comap native).comap (summaryWordsBank (pr + 170))) ∧
      y.mem = x.mem ∧ ∀ k, (∀ i, native i ≠ k) → y.regs k = x.regs k := by
  let j := J - level * jStar
  let ws := leafTerminalSummaryWorkspace H J jStar level span
  let r₀ := leafPackedOracleRegisters depth
  let header := canonicalSelectorHeaderWords J jStar H span H (H + span)
  let entry := leafTerminalSummaryEntryBank native
  let oracle := leafTerminalSummaryOracleBank native
  let g := selectorUnitGeneratorBank r₀
  let p := leafSummaryPrepareRegister native
  dsimp only
  intro hx hMask hShared hMem hStage hFit
  have hTop : jStar + (j - jStar) = j := by rw [Nat.succ_mul] at hStage; omega
  have hEntryInj : entry.Injective := hNative.comp ((summary_words_bank_injective _).comp (Fin.castAdd_injective _ _))
  have hOracleInj : oracle.Injective := by
    apply hEntryInj.comp
    intro i k h
    have hv : 32 + i.val + 50 = 32 + k.val + 50 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hStatic (i : Fin 12) : x.regs ((bank ∘ leafSummaryInputRegs) i) =
      (![ws.summaries, truncationBlocks j jStar, leafTerminalCoordinateCount jStar m, stageFieldDegree jStar,
        ws.geometry, lagrangeWidth jStar, record, m, ws.pairs, lagrangeWidth j, mask, shared] : Fin 12 → ℕ) i := by
    fin_cases i
    · exact hx.addresses.summary
    · exact hx.numbers.terminalCount
    · exact hx.numbers.coordinates
    · exact hx.seeds 12
    · exact hx.addresses.geometry
    · exact hx.numbers.cutoffWidth
    · exact hx.shared_eq
    · exact hx.numbers.bits
    · exact hx.addresses.pairs
    · exact hx.numbers.width
    · exact hx.addresses.mask.trans hMask
    · exact hx.addresses.shared.trans hShared
  obtain ⟨a, ha, haSummary, haCount, haCoordinates, haDegree, haPrepare, haMem, haKeep⟩ :=
    leaf_summary_args_execBounded (W := W) (L := L) native (bank ∘ leafSummaryInputRegs) hNative
      (fun i k => hSeparate _ _) hStatic
  have haLocal (i : Fin 64) : a.regs (bank i) = x.regs (bank i) := haKeep _ (fun k => (hSeparate _ _).symm)
  have hEntryArgs (i : Fin 7) : a.regs ((bank ∘ leafSummaryEntryInputs) i) =
      (![1, ws.preorder, ws.moduli, ws.generator.descriptors, ws.generator.frames,
        ws.generator.stream, ws.stack] : Fin 7 → ℕ) i := by
    change a.regs (bank (leafSummaryEntryInputs i)) = _
    rw [haLocal]
    fin_cases i
    · exact hx.numbers.one
    · exact hx.addresses.preorder
    · exact hx.seeds 10
    · exact hx.addresses.descriptors
    · exact hx.addresses.frames
    · exact hx.addresses.stream
    · exact hx.addresses.stack
  obtain ⟨b, hb, hbArgs, hbMem, _, _, hbKeep⟩ := nonroot_entry_args_execBounded
    (W := W) (L := L) (r := r₀) entry hEntryInj (bank 15) (bank ∘ leafSummaryEntryInputs)
    (hSeparate _ _) (fun _ => ⟨hSeparate _ _, hSeparate _ _, fun _ => hSeparate _ _⟩)
    ((haLocal _).trans hx.numbers.depth) hEntryArgs (hTop.symm ▸ (show Fits W j from hFit))
  have hbLocal (i : Fin 64) : b.regs (bank i) = x.regs (bank i) :=
    (hbKeep _ (hSeparate _ _) (hSeparate _ _) (fun _ => hSeparate _ _)).trans (haLocal i)
  have hbHeader (i : Fin 7) : b.regs (bank (leafSummaryOracleSource (i.castAdd 4))) = header i := by
    rw [hbLocal]
    fin_cases i
    · exact hx.seeds 0
    · exact hx.seeds 11
    · exact hx.seeds 12
    · exact hx.seeds 1
    · exact hx.seeds 2
    · exact hx.seeds 1
    · exact hx.seeds 10
  obtain ⟨y, hy, hyOracle, hyMem, hyKeep⟩ :=
    leaf_summary_oracle_args_execBounded (W := W) (L := L) (depth := depth) bank oracle hOracleInj
      (fun i k => hSeparate _ _) header hbHeader ((hbLocal 16).trans hx.numbers.width)
      ((hbLocal 29).trans hx.numbers.cap) ((hbLocal 8).trans (hx.seeds 8)) ((hbLocal 9).trans (hx.seeds 9))
  have hyMemory : y.mem = x.mem := hyMem.trans (hbMem.trans haMem)
  have hNotEntry (k : Fin (r₀ + 180)) (h : k.val < 10 ∨ r₀ + 92 ≤ k.val) (i : Fin (r₀ + 82)) :
      native k ≠ entry i := by
    intro he
    have hv : k.val = i.val + 10 := congrArg Fin.val (hNative he)
    omega
  have hyStatic (k : Fin (r₀ + 180)) (hk : k.val < 10 ∨ r₀ + 92 ≤ k.val) : y.regs (native k) = a.regs (native k) :=
    (hyKeep _ (fun i => (hNotEntry k hk _).symm)).trans
      (hbKeep _ (hNotEntry k hk _) (hNotEntry k hk _) (fun i => hNotEntry k hk _))
  have hyPreparation : (y.comap p) = a.comap p := by
    apply Data.ext
    · funext i
      exact hyStatic _ (Or.inr (by change r₀ + 92 ≤ r₀ + 82 + i.val + 10; omega))
    · exact hyMemory.trans haMem.symm
  have hyLowEntry (i : Fin (r₀ + 82)) (hi : i.val < 82) : y.regs (entry i) = b.regs (entry i) := by
    apply hyKeep
    intro k he
    have hv : 32 + k.val + 50 + 10 = i.val + 10 := congrArg Fin.val (hNative he)
    omega
  have hyEntry : LeafTerminalEntryAt depth j jStar W queryBase N ws header reference (y.comap entry) := by
    refine ⟨⟨hyOracle.header, hyOracle.width, hyOracle.cap, hyOracle.query, hyOracle.length_eq,
      fun a ha => (congrFun hyMemory a).trans (hMem a ha)⟩,
      (hyLowEntry (g EntryGeneratorRegs.bottom) (by change 0 < 82; decide)).trans hbArgs.bottom,
      (hyLowEntry (g EntryGeneratorRegs.top) (by change 1 < 82; decide)).trans hbArgs.top,
      (hyLowEntry (g EntryGeneratorRegs.treeBase) (by change 4 < 82; decide)).trans hbArgs.preorder_eq,
      (hyLowEntry (g EntryGeneratorRegs.modulusBase) (by change 5 < 82; decide)).trans hbArgs.modulus_eq,
      (hyLowEntry (g EntryGeneratorRegs.levelBase) (by change 6 < 82; decide)).trans hbArgs.descriptors,
      (hyLowEntry (g EntryGeneratorRegs.frameBase) (by change 7 < 82; decide)).trans hbArgs.frames,
      (hyLowEntry (g EntryGeneratorRegs.streamBase) (by change 8 < 82; decide)).trans hbArgs.stream,
      (hyLowEntry (selectorUnitInterpreterBank r₀ EntryRegs.stackBase) (by change 52 < 82; decide)).trans
        hbArgs.stack_eq, ?_⟩
    intro k hk
    change Fits W (y.mem (ws.stack + k))
    rw [hyMemory]
    exact hx.stack_fit k hk
  refine ⟨y, ha.seq (hb.seq hy), (hyStatic 0 (.inl (by change 0 < 10; decide))).trans haSummary,
    (hyStatic 1 (.inl (by change 1 < 10; decide))).trans haCount, (hyStatic 2 (.inl (by change 2 < 10; decide))).trans haCoordinates,
    (hyStatic 3 (.inl (by change 3 < 10; decide))).trans haDegree, ⟨hyPreparation.symm ▸ haPrepare, hyEntry⟩, hyMemory, ?_⟩
  intro k hk
  exact (hyKeep _ (fun i => hk _)).trans ((hbKeep _ (hk _).symm (hk _).symm (fun i => (hk _).symm)).trans
    (haKeep _ hk))

private abbrev leafTerminalSummarySeedRegs {r : ℕ} (banks : LeafPreparationBanks r) : Fin 13 → Fin r :=
  let head := leafPreparationHeaderBank banks
  let decoder := leafPreparationDecoderBank banks
  ![head 0, head 3, head 4, decoder 137, decoder 136, decoder 132, decoder 133, decoder 138,
    banks.fold 27, banks.fold 11, head 6, head 1, head 2]

/-- Set up the summary array from the accepted component and the original query.
All of its local registers are separate from the fold and component prefix. -/
noncomputable def leafTerminalSummaryInitCode {r depth : ℕ} (banks : LeafPreparationBanks r)
    (bank : Fin 64 → Fin r) (native : Fin (leafPackedOracleRegisters depth + 180) → Fin r)
    (jStar level m : ℕ) : Code Basis.standard r :=
  .seq (copyBank (leafTerminalSummarySeedRegs banks) (bank ∘ Fin.castAdd 51) (banks.fold 5)) <|
    .seq ((leafTerminalSummaryLocalCode jStar level m).rename bank)
      (leafTerminalSummaryInstallCode jStar bank native)

set_option maxHeartbeats 2000000 in
open Classical in
theorem leaf_terminal_summary_init_execBounded
    {Alphabet : Type} {r n jStar level depth m W L H span : ℕ}
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → TwoServers.Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {origin x : Data r}
    (banks : LeafPreparationBanks r) (bank : Fin 64 → Fin r)
    (native : Fin (leafPackedOracleRegisters depth + 180) → Fin r)
    (hBank : bank.Injective) (hNative : native.Injective) (hSeparate : ∀ i k, bank i ≠ native k)
    (hFoldBank : ∀ i k, bank i ≠ banks.fold k) (hWorkBank : ∀ i k, bank i ≠ banks.work k)
    (hComponentBank : ∀ i, bank i ≠ banks.component)
    (hFoldNative : ∀ i k, native i ≠ banks.fold k) (hWorkNative : ∀ i k, native i ≠ banks.work k)
    (hComponentNative : ∀ i, native i ≠ banks.component)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hx : LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
      banks trunc hStar i origin x)
    (letter : Alphabet ≃ Fin (2 ^ m)) :
    let J := firstTreeStage n
    let j := J - level * jStar
    let ws := leafTerminalSummaryWorkspace H J jStar level span
    let N := targetLength J jStar (level + 1)
    let words := canonicalSelectorHeaderWords J jStar H span H (H + span)
    ∀ (shared : Finset (Fin (lagrangeWidth j))) (letters : shared → Alphabet),
    x.mem (prepComponentHeaderBase H (level + 1) + 5 * level + 1) = recordPositionMask shared →
    x.mem (H + 6 * level + 5) = (packedSharedCode letter shared letters).val →
    (level + 1) * jStar ≤ J → 0 < span → 0 < W → Fits W L →
    Fits W (2 ^ (J + 1)) → Fits W (4 * (J + 1) ^ 2 + 32) →
    Fits W (leafTerminalCoordinateCount jStar m) → Fits W m →
    Fits W (recordPositionMask shared) → Fits W (2 ^ m) → m * lagrangeWidth j ≤ W →
    answerLeafScratchBase mode W n jStar level ≤ H →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span → J + 1 ≤ span →
    ws.Valid j jStar (canonicalSelectorProviderBase H span) (canonicalSelectorProviderSpan span level) L →
    ∃ y, ExecBounded W L (leafTerminalSummaryInitCode banks bank native jStar level m) x y
        (14 + (leafTerminalSummaryLocalTime j jStar + 40)) ∧
      LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
        banks trunc hStar i origin y ∧
      y.regs (native 0) = ws.summaries ∧ y.regs (native 1) = truncationBlocks j jStar ∧
      y.regs (native 2) = leafTerminalCoordinateCount jStar m ∧ y.regs (native 3) = stageFieldDegree jStar ∧
      LeafTerminalSummaryReady depth j jStar m W 3 N
        (recordCode letter (sharedCompletionRecord letter shared letters)).val (recordPositionMask shared)
        (packedSharedCode letter shared letters).val ws words x.mem
        ((y.comap native).comap (summaryWordsBank (leafPackedOracleRegisters depth + 170))) ∧
      (∀ a < ws.readonlyEnd, y.mem a = x.mem a) := by
  let J := firstTreeStage n
  let j := J - level * jStar
  let ws := leafTerminalSummaryWorkspace H J jStar level span
  let N := targetLength J jStar (level + 1)
  dsimp only
  intro shared letters hMask hShared hStage hPos hW hFit hPower hSquare hCoord hBits hMaskFit hLetterFit hWord
    hScratch hComponent hTable hSpace
  have hDisjoint (i : Fin 13) (k : Fin 13) : leafTerminalSummarySeedRegs banks i ≠ bank (k.castAdd 51) := by
    fin_cases i
    all_goals first | exact (hWorkBank _ _).symm | exact (hFoldBank _ _).symm
  obtain ⟨a, ha, haMem, haCopy, haRegs⟩ := copyBank_execBounded (B := Basis.standard)
    (leafTerminalSummarySeedRegs banks) (bank ∘ Fin.castAdd 51) (banks.fold 5)
    (hBank.comp (Fin.castAdd_injective 13 51)) hDisjoint W L x
  have haSeeds : LeafTerminalSummarySeeds H J jStar level span 3 N (a.comap bank) := by
    intro k
    refine (haCopy k).trans ?_
    fin_cases k
    · exact hx.prepared.header.initialStage
    · exact hx.prepared.header.scratchBase
    · exact hx.prepared.header.sliceWidth
    · exact hx.prepared.ancestors.layout.pathBase
    · exact hx.prepared.ancestors.layout.stride
    · exact hx.prepared.ancestors.layout.preorderWords
    · exact hx.prepared.ancestors.layout.stackWords
    · exact hx.prepared.ancestors.layout.headerBase
    · exact hx.fold.input_frame.registers.firstPayload
    · exact hx.fold.input_frame.registers.queryLength
    · exact hx.prepared.header.stageModuliBase
    · exact (hx.prepared.modulus hx.valid).1
    · exact hx.prepared.header.degree
  have hPrepRoom : prepComponentModuliBase H J jStar (level + 1) ≤ L := by
    change prepComponentModuliBase H (firstTreeStage n) jStar (level + 1) ≤ L
    have h := hComponent
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at h
    have hLow : ws.readonlyEnd ≤ L := hSpace.readonly_le_pairs.trans (hSpace.pairs_le_oracle.trans
      (hSpace.oracle_le_scratchEnd.trans hSpace.bound))
    change H + 3 * span ≤ L at hLow
    omega
  obtain ⟨b, hb, ⟨hbLocal, hbMem⟩, hbRegs⟩ := execBounded_rename_post (x := a) hBank
    (leaf_terminal_summary_local_execBounded (W := W) (L := L) letter shared letters haSeeds
      ((congrFun haMem _).trans hMask) ((congrFun haMem _).trans hShared) hStage hPos hW hFit hPower hSquare
      hCoord hBits hMaskFit hLetterFit hWord hPrepRoom hSpace)
  have hbReadyMem (a' : ℕ) (ha' : a' < ws.readonlyEnd) : b.mem a' = a.mem a' :=
    hbMem _ (.inl (ha'.trans_le hSpace.readonly_le_pairs)) (.inl (ha'.trans_le hSpace.readonly_le_stack))
  have hStageFit : Fits W j := hPower.of_le ((Nat.sub_le ..).trans
    ((Nat.le_succ J).trans Nat.lt_two_pow_self.le))
  obtain ⟨y, hy, hyBase, hyCount, hyCoords, hyDegree, hyReady, hyMem, hyRegs⟩ :=
    leaf_terminal_summary_install_execBounded (W := W) (L := L) bank native hNative hSeparate hbLocal
      ((congrFun haMem _).trans hMask) ((congrFun haMem _).trans hShared) hbReadyMem hStage hStageFit
  have hyPrefix (a' : ℕ) (ha' : a' < ws.readonlyEnd) : y.mem a' = x.mem a' :=
    (congrFun hyMem _).trans ((hbReadyMem _ ha').trans (congrFun haMem _))
  have hyKeep (k : Fin r) (hs : ∀ i, bank i ≠ k) (hn : ∀ i, native i ≠ k) : y.regs k = x.regs k :=
    (hyRegs _ hn).trans ((hbRegs _ hs).trans (haRegs _ (fun i => hs _)))
  have hFold k := hyKeep (banks.fold k) (fun i => hFoldBank i k) (fun i => hFoldNative i k)
  have hWork k := hyKeep (banks.work k) (fun i => hWorkBank i k) (fun i => hWorkNative i k)
  have hH : H ≤ ws.readonlyEnd := Nat.le_add_right ..
  have hEnd : H + 2 * span ≤ ws.readonlyEnd := by change H + 2 * span ≤ H + 3 * span; omega
  have hFrame : LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input)
      (value := value) banks trunc hStar i origin y :=
    ⟨hx.fold.frame_scratch hW (fun k _ => hFold k) (fun a' ha' => hyPrefix a' (ha'.trans_le (hScratch.trans hH))),
      (hyKeep _ hComponentBank hComponentNative).trans hx.component, (hWork _).trans hx.valid,
      hx.prepared.frame_slices hComponent hTable (fun k => hWork _) (fun k => hWork _)
        (fun a' ha' => hyPrefix a' (ha'.trans_le hEnd))⟩
  have hReference : (a.comap bank).mem = x.mem := haMem
  exact ⟨y, ha.seq (hb.seq hy), hFrame, hyBase, hyCount, hyCoords, hyDegree,
    (by simpa only [hReference] using hyReady), hyPrefix⟩

end DesignPIR.Lib.TreeServers
