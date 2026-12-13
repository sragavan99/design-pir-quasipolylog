import DesignPIR.Lib.TreeServers.BoundedTerminalMultiplier
import DesignPIR.Lib.TreeServers.LeafPreparationPrefix
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Prepare the stored scalar row used by the factor calls for one ancestor. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain TwoServers

set_option autoImplicit false

private abbrev scalarPreorder : Fin 89 := 64
private abbrev scalarCount : Fin 89 := 67
private abbrev scalarOutput : Fin 89 := 68
private abbrev scalarScratch : Fin 89 := 69
private abbrev scalarOne : Fin 89 := 70
private abbrev scalarStage : Fin 89 := 71
private abbrev scalarBase : Fin 89 := 72
private abbrev scalarSliceWidth : Fin 89 := 73
private abbrev scalarPathStride : Fin 89 := 74
private abbrev scalarLevel : Fin 89 := 75
private abbrev scalarArithmeticBase : Fin 89 := 76
private abbrev scalarDepthWork : Fin 89 := 77
private abbrev scalarOutputOffset : Fin 89 := 78
private abbrev scalarConstant : Fin 89 := 79
private abbrev scalarSliceOffset : Fin 89 := 80

private def ancestorScalarAddressesCode (jStar level : ℕ) : Code Basis.standard 89 :=
  ram[
    scalarOne ← #1;
    scalarLevel ← #level;
    scalarPathStride ← scalarPathStride * scalarLevel;
    scalarPreorder ← scalarPreorder + scalarPathStride;
    scalarConstant ← #jStar;
    scalarDepthWork ← scalarStage - scalarConstant;
    scalarOutputOffset ← scalarOne <<< scalarDepthWork;
    scalarOutputOffset ← scalarOutputOffset * scalarLevel;
    scalarConstant ← #2;
    scalarSliceOffset ← scalarConstant * scalarSliceWidth;
    scalarOutput ← scalarBase + scalarSliceOffset;
    scalarOutput ← scalarOutput + scalarOutputOffset;
    scalarConstant ← #(level * jStar);
    scalarDepthWork ← scalarDepthWork - scalarConstant;
    scalarCount ← scalarOne <<< scalarDepthWork;
    scalarSliceOffset ← scalarSliceOffset + scalarSliceWidth;
    scalarArithmeticBase ← scalarBase + scalarSliceOffset
  ]

private def ancestorScalarNativeStageCode (jStar level : ℕ) : Code Basis.standard 89 :=
  .seq (ancestorScalarAddressesCode jStar level) <|
  .seq (canonicalPrepTerminalSizes jStar level) <|
  .seq (.op (.copy scalarScratch scalarArithmeticBase)) (boundedTerminalMultiplierCode jStar)

private abbrev ancestorScalarSources {r : ℕ} (decoder : Fin 144 → Fin r)
    (header : Fin 7 → Fin r) : Fin 6 → Fin r :=
  ![decoder 140, decoder 137, header 0, header 3, header 4, decoder 136]

private abbrev ancestorScalarDestinations : Fin 6 → Fin 89 := ![14, 64, 71, 72, 73, 74]

/-- Load the preserved prefix coordinates and compute the ancestor's row in
global slice 2. The multiplier's arithmetic uses global slice 3. -/
def ancestorScalarStageCode {r : ℕ} (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r)
    (bank : Fin 89 → Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  .seq (copyBank (ancestorScalarSources decoder header) (bank ∘ ancestorScalarDestinations) (header 0))
    ((ancestorScalarNativeStageCode jStar level).rename bank)

private theorem ancestor_scalar_addresses_execWithin
    {W H J jStar level span path pathStride moduli : ℕ} {x : Data 89}
    (hPrep : x.regs 14 = moduli) (hPath : x.regs scalarPreorder = path)
    (hStage : x.regs scalarStage = J) (hBase : x.regs scalarBase = H)
    (hSpan : x.regs scalarSliceWidth = span) (hStride : x.regs scalarPathStride = pathStride)
    (hStageGe : (level + 1) * jStar ≤ J)
    (hStageFit : Fits W J) (hLevelFit : Fits W level) (hTwoFit : Fits W 2)
    (hRootBlocksFit : Fits W (truncationBlocks J jStar))
    (hPathFit : Fits W (path + level * pathStride))
    (hOutFit : Fits W (H + 2 * span + level * truncationBlocks J jStar))
    (hScratchFit : Fits W (H + 3 * span)) :
    ∃ y, ExecWithin W (ancestorScalarAddressesCode jStar level) x y 17 ∧ y.mem = x.mem ∧
      y.regs 14 = moduli ∧ y.regs scalarPreorder = path + level * pathStride ∧
      y.regs scalarCount = truncationBlocks (J - level * jStar) jStar ∧ y.regs scalarOne = 1 ∧
      y.regs scalarStage = J ∧ y.regs scalarOutput = H + 2 * span + level * truncationBlocks J jStar ∧
      y.regs scalarArithmeticBase = H + 3 * span := by
  have hLevelMul : level * jStar ≤ J := by
    have h := hStageGe
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have hCutoff : jStar ≤ J := by
    have h := hStageGe
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  have hDepth : J - jStar - level * jStar = J - level * jStar - jStar := by omega
  have hCountFit : Fits W (truncationBlocks (J - level * jStar) jStar) :=
    hRootBlocksFit.of_le (Nat.pow_le_pow_right two_pos (by omega))
  have hOneFit := hTwoFit.of_le (by decide : 1 ≤ 2)
  have hCutoffFit := hStageFit.of_le hCutoff
  have hLevelMulFit := hStageFit.of_le hLevelMul
  have hRootDepthFit := hStageFit.of_le (Nat.sub_le J jStar)
  have hDepthFit : Fits W (J - jStar - level * jStar) :=
    hStageFit.of_le ((Nat.sub_le ..).trans (Nat.sub_le J jStar))
  have hPathOffFit := hPathFit.of_le (Nat.le_add_left (level * pathStride) path)
  have hRowOffsetFit := hOutFit.of_le (Nat.le_add_left (level * truncationBlocks J jStar) (H + 2 * span))
  have hTwoSpanFit : Fits W (2 * span) := hOutFit.of_le (by omega)
  have hArrayBaseFit : Fits W (H + 2 * span) := hOutFit.of_le (Nat.le_add_right ..)
  have hThreeSpanFit : Fits W (2 * span + span) := hScratchFit.of_le (by omega)
  have hScratchFit' : Fits W (H + (2 * span + span)) := hScratchFit.of_le (by omega)
  have hPathOffFit' : Fits W (pathStride * level) := by simpa only [Nat.mul_comm] using hPathOffFit
  have hPathFit' : Fits W (path + pathStride * level) := by simpa only [Nat.mul_comm] using hPathFit
  have hRowOffsetFit' : Fits W (truncationBlocks J jStar * level) := by
    simpa only [Nat.mul_comm] using hRowOffsetFit
  have hOutFit' : Fits W (H + 2 * span + truncationBlocks J jStar * level) := by
    simpa only [Nat.mul_comm] using hOutFit
  have hCountFit' : Fits W (2 ^ (J - jStar - level * jStar)) := by
    rw [hDepth]
    exact hCountFit
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (ancestorScalarAddressesCode jStar level) x y 17 ∧ y.mem = x.mem ∧
      y.regs 14 = moduli ∧ y.regs scalarPreorder = path + level * pathStride ∧
      y.regs scalarCount = truncationBlocks (J - level * jStar) jStar ∧ y.regs scalarOne = 1 ∧
      y.regs scalarStage = J ∧ y.regs scalarOutput = H + 2 * span + level * truncationBlocks J jStar ∧
      y.regs scalarArithmeticBase = H + 3 * span := by
    unfold ancestorScalarAddressesCode
    wram_exec (disch := first | assumption | (simp only [one_mul]; assumption)) [hPrep, hPath, hStage, hBase, hSpan, hStride, hLevelFit, hTwoFit, hOneFit, hCutoffFit,
      hLevelMulFit, hRootDepthFit, hDepthFit, hRootBlocksFit, hOutFit', hPathOffFit', hPathFit',
      hRowOffsetFit', hTwoSpanFit, hArrayBaseFit, hThreeSpanFit, hScratchFit', hCountFit',
      truncationBlocks, Nat.shiftLeft_eq, one_mul]
    refine ⟨rfl, hPrep, ?_, ?_, rfl, hStage, ?_, ?_⟩
    · wram_simp [Nat.mul_comm]
    · wram_simp [hDepth, truncationBlocks, one_mul]
    · wram_simp [Nat.mul_comm, truncationBlocks, one_mul]
    · wram_simp
      omega
  exact ⟨y, hy.within, hPost⟩

set_option maxHeartbeats 1400000 in
private theorem ancestor_scalar_native_stage_execBounded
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
    (hWidth : lagrangeWidth (jStar + (J - level * jStar - jStar)) ≤ W)
    (hFit : Fits W L) :
    let depth := J - level * jStar - jStar
    let root := path + level * pathStride + 1
    let out := H + 2 * span + level * truncationBlocks J jStar
    let scratch := H + 3 * span
    let scratchWords := terminalMultiplierScratchWords (jStar + depth)
    moduli + stageFieldDegree (jStar + depth) < out →
    DegreeModuliAt moduli (stageFieldDegree (jStar + depth)) x.mem →
    root + nodeWorkspaceWords jStar depth ≤ out → out + 2 ^ depth ≤ scratch →
    scratch + scratchWords ≤ L →
    Block.HoldsList root (decodedPathOfTrace depth trace).workspaceWords x.mem →
    ∃ y, ExecBounded W L (ancestorScalarNativeStageCode jStar level) x y
        (44 + terminalWeightArrayBudget jStar depth) ∧
      (∀ ν : Fin (2 ^ depth), y.mem (out + ν.val) = stageWord jStar (terminalWeightFormula depth trace ν 1)) ∧
      ∀ addr, OutsideWords out (2 ^ depth) addr → OutsideWords scratch scratchWords addr → y.mem addr = x.mem addr := by
  dsimp only
  intro hModBefore hMod hRootOut hOutScratch hBelow hWords
  let scratch := H + 3 * span
  have hOutBound := (Nat.le_add_right _ _).trans (hOutScratch.trans (Nat.le_add_right _ _ |>.trans hBelow))
  have hRootBound := (Nat.le_add_right _ _).trans (hRootOut.trans hOutBound)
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
  obtain ⟨y, hy, hyWords, hyMem⟩ := bounded_terminal_multiplier_code_execBounded hstages hnodes trace ht
    hW hDegree hWidth hc64 hc65 hc66 hc67 hc68 hc69
    (by rw [hc14]; exact hFit.of_le (hModBefore.le.trans hOutBound)) (by rwa [hc14])
    (by rwa [hc14, hcMem]) hRootOut hOutScratch (hFit.of_le hBelow) hBelow (by rwa [hcMem])
  have haBound := ExecBounded.of_execWithin_regOnly
    (show IsRegOnlyCode (ancestorScalarAddressesCode jStar level) by
      unfold ancestorScalarAddressesCode
      repeat' constructor) (L := L) ha
  have hbBound := ExecBounded.of_execWithin_regOnly
    (show IsRegOnlyCode (canonicalPrepTerminalSizes jStar level) by
      unfold canonicalPrepTerminalSizes
      repeat' constructor) (L := L) hb
  refine ⟨y, ?_, hyWords, fun addr hRow hScratch => (hyMem addr hRow hScratch).trans (congrFun hcMem addr)⟩
  exact (haBound.seq (hbBound.seq (hc.seq hy))).mono (by omega)

/-- Bounds for the retained prefix, scalar rows and the reused arithmetic slice. -/
structure AncestorScalarSpace (W L H J jStar count span : ℕ) : Prop where
  word : 0 < W
  degree : stageFieldDegree J < W
  width : lagrangeWidth J ≤ W
  stage : count * jStar < J
  fit : Fits W L
  below : H + 4 * span ≤ L
  geometry : prepComponentModuliBase H J jStar count + stageFieldDegree J < H + 2 * span
  rows : (count - 1) * truncationBlocks J jStar ≤ span
  arithmetic : terminalMultiplierScratchWords J ≤ span

set_option maxHeartbeats 1600000 in
/-- Run the earlier ancestor's scalar writer from the preserved component prefix. -/
theorem ancestor_scalar_stage_execBounded
    {r W L H J jStar count slot level span : ℕ} {x : Data r}
    {stages : TruncationStages jStar (J - level * jStar - jStar)}
    (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r) (bank : Fin 89 → Fin r)
    (hBank : bank.Injective)
    (hDecoder : ∀ i k, bank k ≠ decoder i) (hHeader : ∀ i k, bank k ≠ header i)
    (hStar : 1 ≤ jStar) (hLevel : level + 1 < count)
    (space : AncestorScalarSpace W L H J jStar count span)
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot (x.comap decoder))
    (hPrefix : LeafPreparationHeaderAt header J jStar H span x)
    (hstages : TruncationStages.Valid (J - level * jStar - jStar) stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice (J - level * jStar - jStar) stages)
    (trace : TruncationTrace jStar (J - level * jStar - jStar) stages)
    (ht : TruncationTrace.Valid (J - level * jStar - jStar) trace)
    (hMod : DegreeModuliAt (prepComponentModuliBase H J jStar count) (stageFieldDegree J) x.mem)
    (hWords : Block.HoldsList (prepComponentCandidateBase H J jStar count level + 1)
      (decodedPathOfTrace (J - level * jStar - jStar) trace).workspaceWords x.mem) :
    let depth := J - level * jStar - jStar
    let out := H + 2 * span + level * truncationBlocks J jStar
    let scratch := H + 3 * span
    ∃ y, ExecBounded W L (ancestorScalarStageCode decoder header bank jStar level) x y
        (51 + terminalWeightArrayBudget jStar depth) ∧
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
  have hWidthLe : lagrangeWidth top ≤ lagrangeWidth J :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hTopLe 1)) 1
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
  have hPreorder : path + level * stride + 1 + nodeWorkspaceWords jStar depth ≤ M := by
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
    exact he.trans hEnd
  have hRootOut : path + level * stride + 1 + nodeWorkspaceWords jStar depth ≤ out :=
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
    (ancestor_scalar_native_stage_execBounded hstages hnodes trace ht
      ((haCopy 0).trans hLayout.moduliBase) ((haCopy 1).trans hLayout.pathBase)
      ((haCopy 2).trans hPrefix.initialStage) ((haCopy 3).trans hPrefix.scratchBase)
      ((haCopy 4).trans hPrefix.sliceWidth) ((haCopy 5).trans hLayout.stride) hStageGe
      hJFit hLevelFit hTwoFit hRootBlocksFit hSpanFit space.word
      (hDegreeLe.trans_lt space.degree) (hWidthLe.trans space.width) space.fit hModBefore
      (fun m hPos hM => by rw [Data.comap_mem, haMem]; exact hMod m hPos (hM.trans hDegreeLe))
      hRootOut hOutScratch hBelow (by rwa [Data.comap_mem, haMem]))
  refine ⟨y, (ha.seq hy).mono (by omega), hyRow, ?_, ?_⟩
  · intro addr hRow hScratch
    have hWork : OutsideWords scratch (terminalMultiplierScratchWords top) addr :=
      hScratch.imp id (fun h => (Nat.add_le_add_left hScratchWords _).trans h)
    exact (hyMem addr hRow hWork).trans (congrFun haMem addr)
  · intro reg hReg
    exact (hyRegs reg hReg).trans (haKeep reg (fun i => hReg (ancestorScalarDestinations i)))

end DesignPIR.Lib.TreeServers
