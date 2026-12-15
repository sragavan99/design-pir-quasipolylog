import DesignPIR.Lib.RTreeTime.DirectRootMultiplier
import DesignPIR.Lib.TreeServers.CanonicalAncestorScalarSweep

/-! Fill the direct selector's retained cutoff-field scalars above the geometry prefix. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr RTwoTime Summaries SummariesAlt
  Tables TreeBuild TreeMain TreeServers TwoServers

open private terminalMultiplierRunBank terminalMultiplierArithmeticBank terminalMultiplierArithmeticBank_inj
  terminalMultiplierArithmeticBank_low terminalMultiplierArithmeticBank_ne terminalMultiplierArithmetic_comap
  from DesignPIR.Lib.TreeServers.BoundedTerminalMultiplier
open private directRootTerminalEvaluatorReady from DesignPIR.Lib.RTreeTime.DirectRootMultiplier

set_option autoImplicit false

/-- Write root scalars using a wide preorder and arithmetic scratch separate
from the scalar row, with the same seed registers as the narrow multiplier. -/
private def directBoundedRootMultiplierCode (jStar : ℕ) : Code Basis.standard 89 :=
  .seq (.op (.const 87 0)) <|
    .seq (.op (.copy 88 69)) <|
    .seq ((prepTerminalArithmeticCode jStar).rename terminalMultiplierArithmeticBank)
      ((directTerminalWeightArrayCode directDecodedTerminalFunctionalCode).rename terminalMultiplierRunBank)

set_option maxHeartbeats 1300000 in
private theorem direct_bounded_root_multiplier_execBounded {W L jStar depth root out scratch : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 89}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages) (ht : TruncationTrace.Valid depth trace)
    (hW : 0 < W) (hDegree : stageFieldDegree (jStar + depth) < W)
    (hWidth : lagrangeWidth (jStar + depth) ≤ 2 * W)
    (hChild : lagrangeWidth (jStar + (depth - 1)) ≤ W)
    (hRoot : x.regs 64 = root) (hSpan : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hDepth : x.regs 66 = depth) (hCount : x.regs 67 = 2 ^ depth) (hOut : x.regs 68 = out)
    (hScratch : x.regs 69 = scratch)
    (hModFit : Fits W (x.regs 14 + stageFieldDegree (jStar + depth)))
    (hModBefore : x.regs 14 + stageFieldDegree (jStar + depth) < out)
    (hMod : DegreeModuliAt (x.regs 14) (stageFieldDegree (jStar + depth)) x.mem)
    (hRootOut : root + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ out) (hOutScratch : out + 2 ^ depth ≤ scratch)
    (hFit : Fits W (scratch + terminalMultiplierScratchWords (jStar + depth)))
    (hBelow : scratch + terminalMultiplierScratchWords (jStar + depth) ≤ L)
    (hWords : Block.HoldsList root (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) x.mem) :
    ∃ y, ExecBounded W L (directBoundedRootMultiplierCode jStar) x y (14 + directTerminalWeightArrayBudget directDecodedTerminalFunctionalBudget jStar depth) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      ∀ addr, OutsideWords out (2 ^ depth) addr →
        OutsideWords scratch (terminalMultiplierScratchWords (jStar + depth)) addr → y.mem addr = x.mem addr := by
  let top := jStar + depth
  let span := nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth
  let d := 2 ^ depth
  let a := x.set 87 0
  let b := a.set 88 (a.regs 69)
  have ha : ExecBounded W L (.op (.const 87 0) : Code Basis.standard 89) x a 1 :=
    ExecBounded.const (fits_zero W)
  have hb : ExecBounded W L (.op (.copy 88 69) : Code Basis.standard 89) a b 1 :=
    ExecBounded.copy
  have hbLow (i : Fin 89) (hi : i.val < 87) : b.regs i = x.regs i := by
    have h87 : i ≠ 87 := by rintro rfl; omega
    have h88 : i ≠ 88 := by rintro rfl; omega
    simp only [b, a, Data.set_regs_of_ne h87, Data.set_regs_of_ne h88]
  have hb66 : (b.comap terminalMultiplierArithmeticBank).regs 66 = depth :=
    (hbLow 66 (by decide)).trans hDepth
  have hb67 : (b.comap terminalMultiplierArithmeticBank).regs 67 = 0 := by
    change b.regs 87 = 0
    simp [b, a, Data.set]
  have hb68 : (b.comap terminalMultiplierArithmeticBank).regs 68 = scratch := by
    change b.regs 88 = scratch
    simp [b, a, Data.set, hScratch]
  have hArithFit : Fits W (scratch + 0 + 3 * terminalArithmeticCapacity top + 2) := by
    simpa only [terminalMultiplierScratchWords, Nat.add_zero, Nat.add_assoc] using hFit
  obtain ⟨c, hc, hcResult, hcRegs⟩ := ExecWithin.rename_post terminalMultiplierArithmeticBank_inj
    (prep_terminal_arithmetic_code_execWithin hW hb66 hb67 hb68 hArithFit)
  have hcBounded : ExecBounded W L ((prepTerminalArithmeticCode jStar).rename terminalMultiplierArithmeticBank) b c 12 := by
    refine ExecBounded.of_execWithin_regOnly ?_ hc
    simp [prepTerminalArithmeticCode, Code.rename, Op.rename, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
  have hcKeep (i : Fin 74) (hi : i.val < 67)
      (h15 : i ≠ 15) (h16 : i ≠ 16) (h17 : i ≠ 17) (h19 : i ≠ 19) :
      c.regs (i.castAdd 15) = x.regs (i.castAdd 15) := by
    have he := hcResult.registers i h15 h16 h17 h19 (by rintro rfl; omega) (by rintro rfl; omega)
    change c.regs (terminalMultiplierArithmeticBank i) = b.regs (terminalMultiplierArithmeticBank i) at he
    rw [terminalMultiplierArithmeticBank_low hi] at he
    exact he.trans (hbLow _ (by change i.val < 87; omega))
  have hc14 : c.regs 14 = x.regs 14 := hcKeep 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc64 : c.regs 64 = root :=
    (hcKeep 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hRoot
  have hc65 : c.regs 65 = nodeWorkspaceWords jStar depth :=
    (hcKeep 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSpan
  have hc66 : c.regs 66 = depth :=
    (hcKeep 66 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hDepth
  have hc67 : c.regs 67 = d :=
    (hcRegs 67 (fun i => terminalMultiplierArithmeticBank_ne i (Or.inl rfl))).trans
      ((hbLow 67 (by decide)).trans hCount)
  have hc68 : c.regs 68 = out :=
    (hcRegs 68 (fun i => terminalMultiplierArithmeticBank_ne i (Or.inr rfl))).trans
      ((hbLow 68 (by decide)).trans hOut)
  have hc15 : c.regs 15 = scratch := hcResult.nodes.trans (Nat.add_zero _)
  have hc17 : c.regs 17 =
      scratch + terminalArithmeticCapacity top + terminalArithmeticCapacity top + 1 := by
    have he := hcResult.bits
    change c.regs 17 = _ at he
    simpa only [Nat.add_zero] using he
  have hc19 : c.regs 19 = terminalArithmeticCapacity top := hcResult.capacity
  have hcEnd : c.regs 17 + (c.regs 19 + 1) = scratch + terminalMultiplierScratchWords top := by
    rw [hc17, hc19]
    unfold terminalMultiplierScratchWords
    omega
  have hcMem : c.mem = x.mem := hcResult.memory
  have hLen : (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)).length = span :=
    wideRootWorkspaceWords_length (geometryWorkspace_decodedPathOfTrace hstages trace ht)
  have hcWords : Block.HoldsList root (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) c.mem :=
    hcMem.symm ▸ hWords
  have hb14 : (b.comap terminalMultiplierArithmeticBank).regs 14 = x.regs 14 := hbLow 14 (by decide)
  have hModScratch : x.regs 14 + stageFieldDegree top < scratch :=
    hModBefore.trans_le ((Nat.le_add_right out d).trans hOutScratch)
  have hDouble : W ≤ 2 * W := by omega
  have hRootFull : root + span ≤ out := by simpa only [span, Nat.add_assoc] using hRootOut
  have hcReady := prep_terminal_arithmetic_ready (preorder := root) (span := span) hcResult (hDegree.trans_le hDouble) hWidth
    (hb14.symm ▸ hModFit.mono hDouble) (hb14.symm ▸ hMod) (hb14.symm ▸ hModScratch)
    (hRootFull.trans ((Nat.le_add_right out d).trans hOutScratch)) (hArithFit.mono hDouble)
  rw [terminalMultiplierArithmetic_comap] at hcReady
  have hScratchBelow : scratch ≤ L := (Nat.le_add_right _ _).trans hBelow
  obtain ⟨y, hy, ⟨hyWords, _, hyFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (x := c) (Fin.castAdd_injective 72 17)
    (directTerminalWeightArrayCode_execBounded_frame (x := c.comap terminalMultiplierRunBank)
      (directRootTerminalEvaluatorReady W L) hstages hnodes trace hW hc64 hc65 hc66 hc67 hc68
      (hFit.of_le (hOutScratch.trans (Nat.le_add_right _ _))) hRootOut
      (hc14.symm ▸ hModBefore) (hc15.symm ▸ hOutScratch) (hOutScratch.trans hScratchBelow)
      (hcEnd.symm ▸ hBelow) hcWords hLen hcReady hDegree (hcEnd.symm ▸ hFit) hChild)
  refine ⟨y, (ha.seq (hb.seq (hcBounded.seq hy))).mono (by omega), hyWords, ?_⟩
  intro addr hRow hWork
  have hWork' : addr < c.regs 15 ∨ c.regs 17 + (c.regs 19 + 1) ≤ addr := by
    rw [hc15, hcEnd]
    exact hWork
  exact (hyFrame addr hRow hWork').trans (congrFun hcMem addr)

open private scalarPreorder scalarCount scalarOutput scalarScratch scalarOne scalarStage scalarBase scalarSliceWidth
  scalarPathStride scalarArithmeticBase ancestorScalarAddressesCode ancestor_scalar_addresses_execWithin
  ancestorScalarSources ancestorScalarDestinations
  from DesignPIR.Lib.TreeServers.AncestorScalarPreparation

private def directAncestorPreorderWords (W level : ℕ) (path : DecodedPath) : List ℕ :=
  if level = 0 then wideRootWorkspaceWords W path else path.workspaceWords

private def directAncestorMultiplierCode (jStar level : ℕ) : Code Basis.standard 89 :=
  if level = 0 then directBoundedRootMultiplierCode jStar else boundedTerminalMultiplierCode jStar

private def directAncestorScalarArrayBudget (jStar depth level : ℕ) : ℕ :=
  if level = 0 then directTerminalWeightArrayBudget directDecodedTerminalFunctionalBudget jStar depth
  else terminalWeightArrayBudget jStar depth

private def directAncestorScalarNativeStageCode (jStar level : ℕ) : Code Basis.standard 89 :=
  .seq (ancestorScalarAddressesCode jStar level) <|
  .seq (canonicalPrepTerminalSizes jStar level) <|
  .seq (.op (.copy scalarScratch scalarArithmeticBase)) (directAncestorMultiplierCode jStar level)

private def directAncestorScalarStageCode {r : ℕ} (decoder : Fin 144 → Fin r)
    (header : Fin 7 → Fin r) (bank : Fin 89 → Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  .seq (copyBank (ancestorScalarSources decoder header) (bank ∘ ancestorScalarDestinations) (header 0))
    ((directAncestorScalarNativeStageCode jStar level).rename bank)

/-- The earlier rows and the interpolation scratch occupy separate slices. The
root preorder has split masks, and positive-depth stages fit one word. -/
structure DirectAncestorScalarSpace (W L H J jStar count stride : ℕ) : Prop where
  word : 0 < W
  degree : stageFieldDegree J < W
  root_width : lagrangeWidth J ≤ 2 * W
  child_width : lagrangeWidth (J - 1) ≤ W
  stage : count * jStar < J
  fit : Fits W L
  below : H + 4 * stride ≤ L
  geometry : prepComponentModuliBase H J jStar count + stageFieldDegree J < H + 2 * stride
  rows : (count - 1) * truncationBlocks J jStar ≤ stride
  arithmetic : terminalMultiplierScratchWords J ≤ stride

/-- The cost of preparing and evaluating a selected ancestor's scalar row. -/
def directAncestorScalarStageTime (J jStar level : ℕ) : ℕ :=
  51 + directAncestorScalarArrayBudget jStar (J - level * jStar - jStar) level

set_option maxHeartbeats 1400000 in
private theorem direct_ancestor_scalar_native_stage_execBounded
    {W L H J jStar level span path pathStride moduli : ℕ} {x : Data 89}
    {stages : TruncationStages jStar (J - level * jStar - jStar)}
    (hstages : TruncationStages.Valid (J - level * jStar - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - level * jStar - jStar) stages)
    (trace : TruncationTrace jStar (J - level * jStar - jStar) stages)
    (ht : TruncationTrace.Valid (J - level * jStar - jStar) trace)
    (hPrep : x.regs 14 = moduli) (hPath : x.regs scalarPreorder = path)
    (hStage : x.regs scalarStage = J) (hBase : x.regs scalarBase = H)
    (hSpan : x.regs scalarSliceWidth = span) (hStride : x.regs scalarPathStride = pathStride)
    (hStageGe : (level + 1) * jStar ≤ J)
    (hStageFit : Fits W J) (hLevelFit : Fits W level) (hTwoFit : Fits W 2)
    (hRootBlocksFit : Fits W (truncationBlocks J jStar))
    (hSpanFit : Fits W (truncationBlocks (J - level * jStar) jStar * (14 + 5 * jStar)))
    (hW : 0 < W) (hDegree : stageFieldDegree (jStar + (J - level * jStar - jStar)) < W)
    (hWide : lagrangeWidth (jStar + (J - level * jStar - jStar)) ≤ 2 * W)
    (hChild : lagrangeWidth (jStar + (J - level * jStar - jStar - 1)) ≤ W)
    (hNarrow : level ≠ 0 → lagrangeWidth (jStar + (J - level * jStar - jStar)) ≤ W)
    (hFit : Fits W L) :
    let depth := J - level * jStar - jStar
    let root := path + level * pathStride + 1
    let out := H + 2 * span + level * truncationBlocks J jStar
    let scratch := H + 3 * span
    let scratchWords := terminalMultiplierScratchWords (jStar + depth)
    moduli + stageFieldDegree (jStar + depth) < out →
    DegreeModuliAt moduli (stageFieldDegree (jStar + depth)) x.mem →
    root + nodeWorkspaceWords jStar depth +
      (if level = 0 then rootMaskSuffixSize jStar depth else 0) ≤ out → out + 2 ^ depth ≤ scratch →
    scratch + scratchWords ≤ L →
    Block.HoldsList root (directAncestorPreorderWords W level (decodedPathOfTrace depth trace)) x.mem →
    ∃ y, ExecBounded W L (directAncestorScalarNativeStageCode jStar level) x y
        (44 + directAncestorScalarArrayBudget jStar depth level) ∧
      (∀ ν : Fin (2 ^ depth), y.mem (out + ν.val) = stageWord jStar (terminalWeightFormula depth trace ν 1)) ∧
      ∀ addr, OutsideWords out (2 ^ depth) addr → OutsideWords scratch scratchWords addr → y.mem addr = x.mem addr := by
  dsimp only
  intro hModBefore hMod hRootOut hOutScratch hBelow hWords
  let scratch := H + 3 * span
  have hOutBound := (Nat.le_add_right _ _).trans (hOutScratch.trans (Nat.le_add_right _ _ |>.trans hBelow))
  have hRootBound : path + level * pathStride + 1 ≤ L := by omega
  obtain ⟨a, ha, haMem, ha14, ha64, ha67, ha70, ha71, ha68, ha76⟩ :=
    ancestor_scalar_addresses_execWithin hPrep hPath hStage hBase hSpan hStride hStageGe
      hStageFit hLevelFit hTwoFit hRootBlocksFit (hFit.of_le (Nat.le_succ _ |>.trans hRootBound))
      (hFit.of_le hOutBound) (hFit.of_le ((Nat.le_add_right _ _).trans hBelow))
  obtain ⟨b, hb, hbMem, hb64, hb65, hb66, hb67, hb68, hb14⟩ :=
    canonical_prep_terminal_sizes_execWithin hStageGe ha64 ha67 ha70 ha71 hStageFit
      (hFit.of_le hRootBound) hSpanFit
  have hb76 : b.regs scalarArithmeticBase = scratch :=
    (hb.regs_eq (show (canonicalPrepTerminalSizes jStar level).Preserves scalarArithmeticBase by
      simp [canonicalPrepTerminalSizes, Code.Preserves, Op.dest, Op.bin, scalarArithmeticBase]
      decide)).trans ha76
  let c := b.set scalarScratch (b.regs scalarArithmeticBase)
  have hc : ExecBounded W L (.op (.copy scalarScratch scalarArithmeticBase) : Code Basis.standard 89) b c 1 :=
    ExecBounded.copy
  have hcMem : c.mem = x.mem := hbMem.trans haMem
  have hc14 : c.regs 14 = moduli := (Data.set_regs_of_ne (by decide) _).trans (hb14.trans ha14)
  have hc64 : c.regs 64 = _ := (Data.set_regs_of_ne (by decide) _).trans hb64
  have hc65 : c.regs 65 = _ := (Data.set_regs_of_ne (by decide) _).trans hb65
  have hc66 : c.regs 66 = _ := (Data.set_regs_of_ne (by decide) _).trans hb66
  have hc67 : c.regs 67 = 2 ^ (J - level * jStar - jStar) :=
    (Data.set_regs_of_ne (by decide) _).trans (hb67.trans ha67)
  have hc68 : c.regs 68 = _ := (Data.set_regs_of_ne (by decide) _).trans (hb68.trans ha68)
  have hc69 : c.regs 69 = scratch := (Data.set_regs_self ..).trans hb76
  let depth := J - level * jStar - jStar
  let root := path + level * pathStride + 1
  let out := H + 2 * span + level * truncationBlocks J jStar
  let words := terminalMultiplierScratchWords (jStar + depth)
  have hModFit : Fits W (c.regs 14 + stageFieldDegree (jStar + depth)) := by
    rw [hc14]
    exact hFit.of_le (hModBefore.le.trans hOutBound)
  have hModC : DegreeModuliAt (c.regs 14) (stageFieldDegree (jStar + depth)) c.mem := by
    rwa [hc14, hcMem]
  obtain ⟨y, hy, hyWords, hyMem⟩ :
      ∃ y, ExecBounded W L (directAncestorMultiplierCode jStar level) c y
          (14 + directAncestorScalarArrayBudget jStar depth level) ∧
        (∀ ν : Fin (2 ^ depth), y.mem (out + ν.val) = stageWord jStar (terminalWeightFormula depth trace ν 1)) ∧
        ∀ addr, OutsideWords out (2 ^ depth) addr → OutsideWords scratch words addr → y.mem addr = c.mem addr := by
    by_cases hk : level = 0
    · have hPre : Block.HoldsList root (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) c.mem := by
        simpa only [hcMem, directAncestorPreorderWords, ite_eq_left hk] using hWords
      have hFront : root + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ out := by
        simpa only [ite_eq_left hk] using hRootOut
      simpa only [directAncestorMultiplierCode, directAncestorScalarArrayBudget, ite_eq_left hk] using
        direct_bounded_root_multiplier_execBounded hstages hnodes trace ht hW hDegree hWide hChild
          hc64 hc65 hc66 hc67 hc68 hc69 hModFit (hc14.symm ▸ hModBefore) hModC hFront hOutScratch
          (hFit.of_le hBelow) hBelow hPre
    · have hPre : Block.HoldsList root (decodedPathOfTrace depth trace).workspaceWords c.mem := by
        simpa only [hcMem, directAncestorPreorderWords, ite_eq_right hk] using hWords
      have hFront : root + nodeWorkspaceWords jStar depth ≤ out := by
        simpa only [ite_eq_right hk, Nat.add_zero] using hRootOut
      simpa only [directAncestorMultiplierCode, directAncestorScalarArrayBudget, ite_eq_right hk] using
        bounded_terminal_multiplier_code_execBounded hstages hnodes trace ht hW hDegree (hNarrow hk)
          hc64 hc65 hc66 hc67 hc68 hc69 hModFit (hc14.symm ▸ hModBefore) hModC hFront hOutScratch
          (hFit.of_le hBelow) hBelow hPre
  have haBound := ExecBounded.of_execWithin_regOnly
    (show IsRegOnlyCode (ancestorScalarAddressesCode jStar level) by
      unfold ancestorScalarAddressesCode
      repeat' constructor) (L := L) ha
  have hbBound := ExecBounded.of_execWithin_regOnly
    (show IsRegOnlyCode (canonicalPrepTerminalSizes jStar level) by
      unfold canonicalPrepTerminalSizes
      repeat' constructor) (L := L) hb
  refine ⟨y, ?_, hyWords, fun addr hRow hScratch => (hyMem addr hRow hScratch).trans (congrFun hcMem addr)⟩
  have hTime : 17 + (12 + (1 + (14 + directAncestorScalarArrayBudget jStar depth level))) ≤
      44 + directAncestorScalarArrayBudget jStar depth level := by omega
  exact (haBound.seq (hbBound.seq (hc.seq hy))).mono hTime

set_option maxHeartbeats 1600000 in
/-- Run one direct scalar writer from the retained component prefix. -/
private theorem direct_ancestor_scalar_stage_execBounded
    {r W L H J jStar count slot level span : ℕ} {x : Data r}
    {stages : TruncationStages jStar (J - level * jStar - jStar)}
    (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r) (bank : Fin 89 → Fin r)
    (hBank : bank.Injective)
    (hDecoder : ∀ i k, bank k ≠ decoder i) (hHeader : ∀ i k, bank k ≠ header i)
    (hStar : 1 ≤ jStar) (hLevel : level + 1 < count)
    (space : DirectAncestorScalarSpace W L H J jStar count span)
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot (x.comap decoder))
    (hPrefix : LeafPreparationHeaderAt header J jStar H span x)
    (hstages : TruncationStages.Valid (J - level * jStar - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - level * jStar - jStar) stages)
    (trace : TruncationTrace jStar (J - level * jStar - jStar) stages)
    (ht : TruncationTrace.Valid (J - level * jStar - jStar) trace)
    (hMod : DegreeModuliAt (prepComponentModuliBase H J jStar count) (stageFieldDegree J) x.mem)
    (hWords : Block.HoldsList (prepComponentCandidateBase H J jStar count level + 1)
      (directAncestorPreorderWords W level (decodedPathOfTrace (J - level * jStar - jStar) trace)) x.mem) :
    let depth := J - level * jStar - jStar
    let out := H + 2 * span + level * truncationBlocks J jStar
    let scratch := H + 3 * span
    ∃ y, ExecBounded W L (directAncestorScalarStageCode decoder header bank jStar level) x y
        (51 + directAncestorScalarArrayBudget jStar depth level) ∧
      (∀ ν : Fin (2 ^ depth), y.mem (out + ν.val) = stageWord jStar (terminalWeightFormula depth trace ν 1)) ∧
      (∀ addr, OutsideWords out (2 ^ depth) addr → OutsideWords scratch span addr → y.mem addr = x.mem addr) ∧
      ∀ reg, (∀ k, bank k ≠ reg) → y.regs reg = x.regs reg := by
  let depth := J - level * jStar - jStar
  let top := jStar + depth
  let out := H + 2 * span + level * truncationBlocks J jStar
  let scratch := H + 3 * span
  let M := prepComponentModuliBase H J jStar count
  let path := prepComponentPathBase H count
  let stride := prepComponentPathStride J jStar
  have hStageGe : (level + 1) * jStar ≤ J :=
    ((Nat.mul_le_mul_right jStar hLevel.le).trans space.stage.le)
  have hLevelGe : level * jStar + jStar ≤ J := by
    simpa only [Nat.add_mul, Nat.one_mul] using hStageGe
  have hTop : top = J - level * jStar := Nat.add_sub_of_le (by omega)
  have hTopLe : top ≤ J := hTop.le.trans (Nat.sub_le ..)
  have hTopStar : jStar ≤ top := Nat.le_add_right ..
  have hDegreeLe : stageFieldDegree top ≤ stageFieldDegree J := by
    unfold stageFieldDegree
    omega
  have hWidthMono {a b : ℕ} (h : a ≤ b) : lagrangeWidth a ≤ lagrangeWidth b :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ h)) 1
  have hDepthPos : 0 < depth := by
    have he := (Nat.mul_le_mul_right jStar hLevel.le).trans_lt space.stage
    rw [Nat.add_mul, Nat.one_mul] at he
    dsimp [depth]
    omega
  have hWidth := (hWidthMono hTopLe).trans space.root_width
  have hChild : lagrangeWidth (jStar + (depth - 1)) ≤ W :=
    (hWidthMono (by dsimp [top] at hTopLe; omega)).trans space.child_width
  have hNarrow (hk : level ≠ 0) : lagrangeWidth top ≤ W := by
    have he := Nat.mul_pos (Nat.pos_of_ne_zero hk) (by omega : 0 < jStar)
    exact (hWidthMono (by omega)).trans space.child_width
  have hModBefore : M + stageFieldDegree top < out :=
    ((Nat.add_le_add_left hDegreeLe M).trans_lt space.geometry).trans_le (Nat.le_add_right ..)
  have hDepthLe : depth ≤ J - jStar := Nat.sub_le_sub_right (Nat.sub_le ..) _
  have hRowLen : 2 ^ depth ≤ truncationBlocks J jStar := Nat.pow_le_pow_right two_pos hDepthLe
  have hRows : (level + 1) * truncationBlocks J jStar ≤ span :=
    (Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le hLevel)).trans space.rows
  have hOutScratch : out + 2 ^ depth ≤ scratch := by
    have h := hRows
    rw [Nat.add_mul, Nat.one_mul] at h
    unfold out scratch
    omega
  have hScratchWords : terminalMultiplierScratchWords top ≤ span := by
    refine le_trans ?_ space.arithmetic
    unfold terminalMultiplierScratchWords terminalArithmeticCapacity
    gcongr
  have hBelow : scratch + terminalMultiplierScratchWords top ≤ L :=
    le_trans (by unfold scratch; omega) space.below
  have hPath := prep_component_path_bounds H J jStar count level top hTopLe hTopStar
  have hPreorder : path + level * stride + 1 + nodeWorkspaceWords jStar depth +
      (if level = 0 then rootMaskSuffixSize jStar depth else 0) ≤ M := by
    have hDepth : top - jStar = depth := Nat.add_sub_cancel_left jStar depth
    have he := hPath.preorder
    rw [hDepth] at he
    have hEnd : prepComponentStackBase H J jStar count level ≤ M := by
      unfold M prepComponentStackBase prepComponentModuliBase prepComponentCandidateBase
      have hIndexMul := Nat.mul_le_mul_right stride hLevel.le
      rw [Nat.succ_mul] at hIndexMul
      have hStride : 1 + prepComponentPreorderWords J jStar ≤ stride := by
        unfold stride prepComponentPathStride
        omega
      change path + level * stride + 1 + prepComponentPreorderWords J jStar ≤ path + count * stride
      omega
    by_cases hk : level = 0
    · subst level
      have hCut : jStar < J := by simpa [depth] using hDepthPos
      simpa only [depth, Nat.zero_mul, Nat.sub_zero, path, Nat.add_zero, ite_true, Nat.add_assoc,
        prepComponentCandidateBase] using
        (directComponentWidePreorder_le_stack (H := H) (count := count) hCut).trans hEnd
    · rw [ite_eq_right hk, Nat.add_zero]
      exact he.trans hEnd
  have hRootOut : path + level * stride + 1 + nodeWorkspaceWords jStar depth +
      (if level = 0 then rootMaskSuffixSize jStar depth else 0) ≤ out :=
    hPreorder.trans ((Nat.le_add_right _ _).trans hModBefore.le)
  have hJFit : Fits W J := by
    apply lt_trans _ Nat.lt_two_pow_self
    have := space.degree
    unfold stageFieldDegree at this
    omega
  have hLevelFit : Fits W level :=
    hJFit.of_le (le_trans (Nat.le_mul_of_pos_right _ hStar)
      ((Nat.mul_le_mul_right jStar (by omega : level ≤ count)).trans space.stage.le))
  have hTwoFit : Fits W 2 := space.fit.of_le (by
    have h := space.arithmetic
    unfold terminalMultiplierScratchWords at h
    have := space.below
    omega)
  have hRootBlocksFit : Fits W (truncationBlocks J jStar) :=
    space.fit.of_le (((Nat.le_mul_of_pos_left _ (Nat.succ_pos level)).trans hRows).trans
      (le_trans (by omega : span ≤ H + 4 * span) space.below))
  have hSpanFit : Fits W (truncationBlocks (J - level * jStar) jStar * (14 + 5 * jStar)) := by
    apply space.fit.of_le
    have hJStar : jStar ≤ J := hTopStar.trans hTopLe
    have hCount : truncationBlocks (J - level * jStar) jStar ≤ truncationBlocks J jStar := hRowLen
    have hPred : truncationBlocks (J - level * jStar) jStar * (14 + 5 * jStar) ≤
      prepComponentPreorderWords J jStar := by
      unfold prepComponentPreorderWords
      rw [Nat.mul_comm (14 + 5 * J)]
      gcongr
    have hStride : prepComponentPreorderWords J jStar ≤ stride := by
      unfold stride prepComponentPathStride
      omega
    have hM : stride ≤ M := by
      have h := Nat.le_mul_of_pos_left stride (by omega : 0 < count)
      unfold M prepComponentModuliBase prepComponentCandidateBase
      exact h.trans (Nat.le_add_left _ _)
    exact hPred.trans (hStride.trans (hM.trans ((Nat.le_add_right _ _).trans
      (hModBefore.le.trans ((Nat.le_add_right _ _).trans (hOutScratch.trans
        ((Nat.le_add_right _ _).trans hBelow)))))))
  have hSource (i k : Fin 6) : ancestorScalarSources decoder header i ≠
      (bank ∘ ancestorScalarDestinations) k := by
    fin_cases i
    · exact (hDecoder 140 _).symm
    · exact (hDecoder 137 _).symm
    · exact (hHeader 0 _).symm
    · exact (hHeader 3 _).symm
    · exact (hHeader 4 _).symm
    · exact (hDecoder 136 _).symm
  obtain ⟨a, ha, haMem, haCopy, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (ancestorScalarSources decoder header) (bank ∘ ancestorScalarDestinations) (header 0)
    (hBank.comp (show ancestorScalarDestinations.Injective by decide)) hSource W L x
  let post (z : Data 89) : Prop :=
    (∀ ν : Fin (2 ^ depth), z.mem (out + ν.val) = stageWord jStar (terminalWeightFormula depth trace ν 1)) ∧
    ∀ addr, OutsideWords out (2 ^ depth) addr → OutsideWords scratch (terminalMultiplierScratchWords top) addr →
      z.mem addr = a.mem addr
  obtain ⟨y, hy, ⟨hyRow, hyMem⟩, hyRegs⟩ := TreeMain.execBounded_rename_post (x := a) hBank (Q := post)
    (direct_ancestor_scalar_native_stage_execBounded hstages hnodes trace ht
      ((haCopy 0).trans hLayout.moduliBase) ((haCopy 1).trans hLayout.pathBase)
      ((haCopy 2).trans hPrefix.initialStage) ((haCopy 3).trans hPrefix.scratchBase)
      ((haCopy 4).trans hPrefix.sliceWidth) ((haCopy 5).trans hLayout.stride) hStageGe
      hJFit hLevelFit hTwoFit hRootBlocksFit hSpanFit space.word
      (hDegreeLe.trans_lt space.degree) hWidth hChild hNarrow space.fit hModBefore
      (fun m hPos hM => by rw [Data.comap_mem, haMem]; exact hMod m hPos (hM.trans hDegreeLe))
      hRootOut hOutScratch hBelow (by rwa [Data.comap_mem, haMem]))
  refine ⟨y, (ha.seq hy).mono (by omega), hyRow, ?_, ?_⟩
  · intro addr hRow hScratch
    have hWork : OutsideWords scratch (terminalMultiplierScratchWords top) addr :=
      hScratch.imp id (fun h => (Nat.add_le_add_left hScratchWords _).trans h)
    exact (hyMem addr hRow hWork).trans (congrFun haMem addr)
  · intro reg hReg
    exact (hyRegs reg hReg).trans (haKeep reg (fun i => hReg (ancestorScalarDestinations i)))

open private canonical_ancestor_pair_exists canonical_pairs_same_label
  from DesignPIR.Lib.TreeServers.CanonicalAncestorScalarSweep
open private DirectComponentAncestorsResult.frame_before_moduli from DesignPIR.Lib.RTreeTime.DirectComponentGeometry

/-- Write the earlier scalar rows in increasing depth order after component selection. -/
def directAncestorScalarSweepCode {r : ℕ} (keep : Fin r) (decoder : Fin 144 → Fin r)
    (header : Fin 7 → Fin r) (bank : Fin 89 → Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  ancestorScalarSweepCode keep (directAncestorScalarStageCode decoder header bank jStar) level

/-- Each wide ancestor call costs at most twice the legacy uniform allowance. -/
theorem direct_ancestor_scalar_stage_time_le {J jStar k : ℕ} (hk : (k + 1) * jStar ≤ J) :
    directAncestorScalarStageTime J jStar k ≤ 2 * canonicalAncestorScalarStageTime J jStar := by
  let depth := J - k * jStar - jStar
  have hNarrow := canonical_ancestor_scalar_stage_time_le hk
  by_cases h : k = 0
  · have he := directDecodedTerminalFunctionalBudget_le jStar depth
    have hTerms := Nat.mul_le_mul_left (2 ^ depth) (show
      directDecodedTerminalFunctionalBudget jStar depth + 10 ≤
        2 * (decodedTerminalFunctionalBudget jStar depth + 10) by omega)
    rw [← Nat.mul_left_comm] at hTerms
    simp only [directAncestorScalarStageTime, directAncestorScalarArrayBudget, ite_eq_left h]
    change 51 + (2 ^ depth * (directDecodedTerminalFunctionalBudget jStar depth + 10) + 4) ≤ _
    change 51 + (2 ^ depth * (decodedTerminalFunctionalBudget jStar depth + 10) + 4) ≤ _ at hNarrow
    omega
  · simp only [directAncestorScalarStageTime, directAncestorScalarArrayBudget, ite_eq_right h]
    exact hNarrow.trans (by omega)

private theorem direct_ancestor_scalar_prefix_frame {r W H J jStar level slot span : ℕ}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x y : Data r}
    (hx : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hDecoder : ∀ i, y.regs (decoder i) = x.regs (decoder i))
    (hHeader : ∀ i, y.regs (header i) = x.regs (header i))
    (hMem : ∀ a < H + 2 * span, y.mem a = x.mem a)
    (hModRoom : prepComponentModuliBase H J jStar (level + 1) + stageFieldDegree J < H + 2 * span)
    (hRoot : jStar < J) (hJ : 3 ≤ J) (hStageRoom : J < span) :
    DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin y := by
  have h := hx.headerAt
  refine ⟨DirectComponentAncestorsResult.frame_before_moduli hx.ancestors hRoot hJ hDecoder (fun a ha => hMem a (by omega)),
    ⟨(hHeader 0).trans h.initialStage, (hHeader 2).trans h.degree, (hHeader 3).trans h.scratchBase,
      (hHeader 4).trans h.sliceWidth, (hHeader 5).trans h.componentBase, (hHeader 6).trans h.stageModuliBase⟩,
    ?_⟩
  intro hv
  obtain ⟨h1, hMod, hEntry⟩ := hx.modulus ((hDecoder 94).symm.trans hv)
  refine ⟨(hHeader 1).trans h1, ?_, ?_⟩
  · intro m hPos hLe
    exact (hMem _ (by omega)).trans (hMod m hPos hLe)
  · intro j hj
    exact (hMem _ (by omega)).trans (hEntry j hj)

/-- The prefix's existing workspace bound also fits the ancestor scalar rows
and their reused arithmetic space in one slice each. -/
theorem direct_ancestor_scalar_space_of_prefix {W L H J jStar count span : ℕ}
    (hW : 0 < W) (hDegree : stageFieldDegree J < W) (hWidth : lagrangeWidth J ≤ 2 * W)
    (hChild : lagrangeWidth (J - 1) ≤ W)
    (hStage : count * jStar < J) (hFit : Fits W L) (hBelow : H + 4 * span ≤ L)
    (hWork : prepComponentWorkspaceEnd H J jStar count ≤ H + span) :
    DirectAncestorScalarSpace W L H J jStar count span := by
  let stride := prepComponentPathStride J jStar
  let countBlocks := truncationBlocks J jStar
  let moduli := prepComponentModuliBase H J jStar count
  have hWork' : moduli + (stageFieldDegree J + 1) + countBlocks +
      terminalMultiplierScratchWords J ≤ H + span := by
    simpa only [moduli, countBlocks, prepComponentWorkspaceEnd, prepComponentScalarBase,
      terminalMultiplierScratchWords, Nat.add_assoc] using hWork
  have hModuli : H + count * stride ≤ moduli := by
    unfold moduli stride prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  have hBlocks : countBlocks ≤ stride := by
    have h : countBlocks ≤ prepComponentPreorderWords J jStar :=
      Nat.le_mul_of_pos_left _ (by omega)
    unfold stride prepComponentPathStride
    omega
  have hRows : (count - 1) * countBlocks ≤ count * stride :=
    Nat.mul_le_mul (Nat.sub_le ..) hBlocks
  have hRowRoom : (count - 1) * countBlocks ≤ span := by omega
  exact ⟨hW, hDegree, hWidth, hChild, hStage, hFit, hBelow, by omega, hRowRoom, by omega⟩

set_option maxHeartbeats 2300000 in
/-- Fill the earlier ancestor rows of the occupied slot and retain the prefix. -/
theorem direct_ancestor_scalar_sweep_execBounded
    {n J jStar level j H span slot W L r T : ℕ} {origin x : Data r}
    {u : TaskAt n J jStar level j} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hSlot : (u.childComponentCoord (configuration tower trunc hStar) hj (κ, p)).val = slot)
    (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r) (bank : Fin 89 → Fin r) (keep : Fin r)
    (hBank : bank.Injective)
    (hDecoder : ∀ i k, bank k ≠ decoder i) (hHeader : ∀ i k, bank k ≠ header i)
    (space : DirectAncestorScalarSpace W L H J jStar (level + 1) span)
    (hJ : 3 ≤ J) (hStageRoom : J < span)
    (hTime : ∀ k < level, directAncestorScalarStageTime J jStar k ≤ T)
    (hx : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hValid : x.regs (decoder 94) = 1) :
    ∃ y, ExecBounded W L (directAncestorScalarSweepCode keep decoder header bank jStar level)
        x y (1 + level * T) ∧
      CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span slot y.mem ∧
      DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin y ∧
      (∀ addr, OutsideWords (H + 2 * span) (level * truncationBlocks J jStar) addr →
        OutsideWords (H + 3 * span) span addr → y.mem addr = x.mem addr) ∧
      ∀ reg, (∀ k, bank k ≠ reg) → y.regs reg = x.regs reg := by
  let cfg := configuration tower trunc hStar
  choose task hTask pair hPair using canonical_ancestor_pair_exists hu κ
  let stage (i : Fin level) := certifiedStage trunc hStar (hTask i)
  let size (k : ℕ) := truncationBlocks (J - k * jStar) jStar
  let value (k ν : ℕ) : ℕ :=
    if hk : k < level then
      if hν : ν < size k then
        stageWord jStar (certifiedStageTerminalScalar (stage ⟨k, hk⟩) (pair ⟨k, hk⟩).1 ⟨ν, hν⟩)
      else 0
    else 0
  let base := H + 2 * span
  let stride := truncationBlocks J jStar
  let scratch := H + 3 * span
  let untouched (reg : Fin r) := ∀ k, bank k ≠ reg
  have hSize (k : ℕ) : size k ≤ stride :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right (Nat.sub_le ..) _)
  have hRows : level * stride ≤ span := by simpa only [Nat.add_sub_cancel] using space.rows
  have hScratch : base + level * stride ≤ scratch := by unfold base scratch; omega
  have hRoot : jStar < J := hj.trans_le (u.stage_eq.le.trans (Nat.sub_le ..))
  have hFrame (y : Data r) (hPrefix : ∀ a < base, y.mem a = x.mem a)
      (hRegs : ∀ reg, untouched reg → y.regs reg = x.regs reg) :=
    direct_ancestor_scalar_prefix_frame hx (fun i => hRegs _ (hDecoder i)) (fun i => hRegs _ (hHeader i))
      hPrefix space.geometry hRoot hJ hStageRoom
  have hMatch (i : Fin level) :
      (cfg.pairCoord (hTask i) (task i).letterCoord (pair i)).val =
        componentPairDigit J jStar (level + 1) slot i.castSucc := by
    rw [← hSlot, componentPairDigit_used_parent u cfg hj κ p i]
    exact hPair i
  obtain ⟨y, hy, hyRows, hyMem, hyRegs⟩ := ancestor_scalar_sweep_execBounded keep
    (directAncestorScalarStageCode decoder header bank jStar) size value untouched x
    (fun k _ => hSize k) hScratch (T := T) (W := W) (L := L) (scratchWords := span)
    (fun k hk a haMem haRegs => by
      let i : Fin level := ⟨k, hk⟩
      have haPrefix := hFrame a haMem haRegs
      have haValid := (haRegs _ (hDecoder 94)).trans hValid
      let trace := (stage i).trace.label (pair i).1
      have haPath : Block.HoldsList (prepComponentCandidateBase H J jStar (level + 1) k + 1)
          (directAncestorPreorderWords W k (decodedPathOfTrace (J - k * jStar - jStar) trace.val)) a.mem := by
        by_cases hk0 : k = 0
        · subst k
          have haGeom := (haPrefix.ancestors.root (Nat.succ_pos _) haValid).occupied
            (task i) tower (hTask i) (pair i) (hMatch i)
          rw [directAncestorPreorderWords, ite_eq_left (show (0 : ℕ) = 0 from rfl)]
          exact haGeom.preorder
        · have haGeom := (haPrefix.ancestors.rows i.castSucc (Nat.pos_of_ne_zero hk0) i.castSucc.isLt haValid).occupied
            (task i) tower (hTask i) (pair i) (hMatch i)
          rw [directAncestorPreorderWords, ite_eq_right hk0]
          exact haGeom.1
      obtain ⟨b, hb, hbRow, hbMem, hbRegs⟩ := direct_ancestor_scalar_stage_execBounded
        decoder header bank hBank hDecoder hHeader hStar (by omega : k + 1 < level + 1) space
        haPrefix.ancestors.layout haPrefix.headerAt (stage i).trace_valid.1 (stage i).trace_nodes trace.val
        trace.property (haPrefix.modulus haValid).2.1 haPath
      refine ⟨b, hb.mono (hTime k hk), ?_, hbMem, hbRegs⟩
      intro ν hν
      simpa only [base, stride, value, trace, i, dite_eq_left hk, dite_eq_left hν,
        certifiedStageTerminalScalar] using! hbRow ⟨ν, hν⟩)
  have hyPrefix : ∀ a < base, y.mem a = x.mem a :=
    fun a h => hyMem a (Or.inl h) (Or.inl (h.trans_le ((Nat.le_add_right _ _).trans hScratch)))
  refine ⟨y, hy, ?_, hFrame y hyPrefix hyRegs, hyMem, hyRegs⟩
  intro i j' v h q hCoord ν
  have hStage := v.stage_eq
  subst j'
  have hLabel : (pair i).1 = q.1 :=
    canonical_pairs_same_label tower trunc hStar h (task i) v (pair i) q ((hMatch i).trans hCoord.symm)
  have hν : ν.val < size i.val := ν.isLt
  simpa only [base, stride, value, dite_eq_left i.isLt, dite_eq_left hν, hLabel, stage] using
    hyRows i.val i.isLt ν.val hν

end DesignPIR.Lib.RTreeTime
