import DesignPIR.Lib.RTreeTime.PrepInverseBounded
import DesignPIR.Lib.RTreeTime.PrepSourceBounded

open private isRegOnly_rename from DesignPIR.Lib.TwoServers.ServerSetup
open private PrepComponentLayoutRegisters.frame prepComponentNormalizeArgsCode prep_component_normalize_args_exec prep_component_header_holds
  prep_component_header_eq prepTerminalModArgs prep_terminal_mod_args_exec prepTerminalRunBank
  canonical_prep_select_execWithin canonical_prep_terminal_args_execWithin canonical_prep_component_args_execWithin
  canonicalPrepComponentBank_injective canonicalPrepComponentFrame canonicalPrepTerminalBank_injective
  canonicalPrepTerminalFrame canonicalPrepInverseFrame CanonicalPrepPreserved canonicalPrepPreserved_leaf
  canonicalPrepPreserved_tabulate canonicalPrepPreserved_copy canonicalPrepPreserved_emit
  canonicalPrepMaskReg canonicalPrepScalarReg canonicalPrepOccupiedGeometry
  canonical_prep_retained_inverse_rows
  canonical_prep_region_setup_of_frame canonical_prep_region_array_le canonical_prep_region_alphabet_le
  canonical_prep_component_slot_valid_iff canonicalPrepComponentArgs canonicalPrepTerminalArgs
  prep_leaf_call_of_frame prep_region_geometry_ready_mono canonicalPrepFactorKeyWidth canonicalPrepOracleTime
  from DesignPIR.Lib.TreeServers.PrepRegionSource

/-! Address certificates for the canonical component and terminal geometry programs. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Tables RamKit TwoServers TreeBuild Summaries SummariesAlt TreeMain
open TreeServers

/-- The exact accepted headers normalize to the inverse descriptors of the same
canonical pairs, while the preorders and position data remain available. -/
private theorem prep_component_normalize_execBounded {W L H J jStar count slot : ℕ} {origin x : Data 144}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    (h : PrepComponentAncestorsResult H J jStar count slot count trunc hStar origin x)
    (hFit : Fits W L) (hBound : prepComponentPathBase H count ≤ L) :
    ∃ y, ExecBounded W L (.branch (.eq (94 : Fin 144) 131)
      (.seq prepComponentNormalizeArgsCode ((normalizeComponentPathsCode count).rename (Fin.castAdd 129)))
      (.op (.copy 94 94))) x y (normalizeComponentPathsTime count + 5) ∧
      PrepComponentResult H J jStar count slot trunc hStar origin y := by
  have hCond : (Cond.eq (94 : Fin 144) 131).Holds x ↔ x.regs 94 = 1 := by rw [Cond.holds_eq, h.layout.one]
  by_cases hv : x.regs 94 = 1
  · obtain ⟨a, ha, haMem, ha2, ha13, ha14, haRegs⟩ := prep_component_normalize_args_exec (W := W) h.layout
    let coll := fun (i : Fin count) => componentRow J jStar i.val (componentPairDigit J jStar count slot i)
    let geom := fun (i : Fin count) => prepComponentHeaderAt a.mem (prepComponentHeaderBase H count + 5 * i.val)
    have hb : ComponentPathBuffers W L count ((a.comap (Fin.castAdd 129)).regs 2)
        ((a.comap (Fin.castAdd 129)).regs 13) ((a.comap (Fin.castAdd 129)).regs 14) := by
      change ComponentPathBuffers W L count (a.regs 2) (a.regs 13) (a.regs 14)
      rw [ha2, ha13, ha14]
      unfold prepComponentPathBase at hBound
      unfold prepComponentHeaderBase prepComponentDescriptorBase
      exact ⟨hFit.of_le (by omega), hFit.of_le (by omega), hFit.of_le (by omega), by omega, by omega, by omega,
        Or.inl le_rfl, Or.inl (by omega), Or.inl (by omega)⟩
    have hc (i : Fin count) (tag : Fin 6) : (a.comap (Fin.castAdd 129)).mem
        ((a.comap (Fin.castAdd 129)).regs 2 + 6 * i.val + tag.val) = coll i tag := by
      change a.mem (a.regs 2 + 6 * i.val + tag.val) = _
      rw [ha2, haMem]
      exact h.component i tag
    have hg (i : Fin count) : Block.HoldsList ((a.comap (Fin.castAdd 129)).regs 13 + 5 * i.val)
        (geom i).words (a.comap (Fin.castAdd 129)).mem := by
      change Block.HoldsList (a.regs 13 + 5 * i.val) (geom i).words a.mem
      rw [ha13]
      exact prep_component_header_holds a.mem (prepComponentHeaderBase H count + 5 * i.val)
    have hvg (i : Fin count) : (geom i).valid = 1 := by
      change a.mem (prepComponentHeaderBase H count + 5 * i.val) = 1
      rw [haMem]
      exact (h.rows i i.isLt hv).header
    obtain ⟨y, hy, ⟨_, _, _, hyRows, hyMem⟩, hyRegs⟩ := TreeMain.execBounded_rename_post
      (Fin.castAdd_injective 15 129) (normalize_component_paths_execBounded coll geom hb hc hg hvg)
    have keep (k : Fin 144) (hk : 15 ≤ k.val) : y.regs k = x.regs k :=
      (hyRegs k (fun j hj => by have he := congrArg Fin.val hj; change j.val = k.val at he; have := j.isLt; omega)).trans
        (haRegs k hk)
    have hyValid : y.regs 94 = 1 := (keep 94 (by decide)).trans hv
    have hyExact (p : ℕ) (hp : p < prepComponentDescriptorBase H count ∨ prepComponentPathBase H count ≤ p) :
        y.mem p = x.mem p := by
      have hh : prepComponentDescriptorBase H count + 6 * count = prepComponentPathBase H count := by
        unfold prepComponentDescriptorBase prepComponentPathBase
        omega
      apply Eq.trans (hyMem p ?_) (congrFun haMem p)
      change p < a.regs 14 ∨ a.regs 14 + 6 * count ≤ p
      rwa [ha14, hh]
    have haBound : ExecBounded W L prepComponentNormalizeArgsCode x a 3 :=
      ExecBounded.of_execWithin_regOnly (by decide) ha.within
    refine ⟨y, ((haBound.seq hy).branch_pos (neg := .op (.copy 94 94)) (hCond.mpr hv)).mono (by omega),
      ⟨PrepComponentLayoutRegisters.frame h.layout (fun i hi => keep i (by omega)), ?_, ?_, ?_⟩⟩
    · exact ⟨fun _ i => h.valid.mp hv i i.isLt, fun _ => hyValid⟩
    · intro i _ n j u tower hj p hp
      let stage := certifiedStage trunc hStar hj
      let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
      let g := prepComponentGeometryBase H J jStar count i.val
      obtain ⟨hPre, hGeo, hHead⟩ := (h.rows i i.isLt hv).occupied u tower hj p hp
      have hHead' : Block.HoldsList (prepComponentHeaderBase H count + 5 * i.val)
          (componentGeometryHeader jStar (j - jStar) g path.sharedMask).words a.mem := by rwa [haMem]
      have hGeom := prep_component_header_eq hHead'
      have hEq : descriptorWords (coll i) (geom i) =
          (inverseTaskDescriptor u (configuration tower trunc hStar) hj p (g + truncationBlocks j jStar)).words := by
        change descriptorWords (componentRow J jStar i.val (componentPairDigit J jStar count slot i))
          (prepComponentHeaderAt a.mem (prepComponentHeaderBase H count + 5 * i.val)) = _
        rw [← hp, hGeom, componentGeometryHeader, stage.trace.stage_eq]
        rw [(decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).2.1]
        exact inverse_task_descriptor_normalized u tower trunc hStar hj p
      refine ⟨hPre.frame ?_, hGeo.frame ?_, ?_⟩
      · intro v hlo _
        exact hyExact v (Or.inr ((Nat.le_add_right ..).trans (Nat.le_add_right ..) |>.trans hlo))
      · intro v hlo _
        apply hyExact v
        right
        exact (show prepComponentPathBase H count ≤ g from by
          unfold g prepComponentGeometryBase prepComponentStackBase prepComponentCandidateBase
          omega).trans hlo
      · have hh := hyRows i
        change Block.HoldsList (a.regs 14 + 6 * i.val) (descriptorWords (coll i) (geom i)) y.mem at hh
        rwa [ha14, hEq] at hh
    · intro p hp
      exact (hyExact p (Or.inl (hp.trans_le (Nat.le_add_right ..)))).trans (h.preservedPrefix p hp)
  · have hNo : ExecBounded W L (.op (.copy 94 94) : Code Basis.standard 144) x x 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (x := x) (d := 94) (s := 94))
    refine ⟨x, (hNo.branch_neg (hv ∘ hCond.mp)).mono (by omega), ⟨h.layout, ?_, ?_, h.preservedPrefix⟩⟩
    · exact h.valid.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
    · intro _ he
      exact (hv he).elim

/-- The packed component index is decoded, checked root to leaf and normalized
with all original database and output words framed below the component buffer. -/
private theorem prep_component_code_execBounded {W L H J jStar count slot T : ℕ} {x : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hStage : count * jStar < J) (hCount : 0 < count)
    (hBase : x.regs 128 = H) (hJ : x.regs 129 = J) (hSlot : x.regs 130 = slot) (hOne : x.regs 131 = 1)
    (hJFit : Fits W J) (hSlotBound : slot < 2 ^ componentBits J jStar count)
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hWidth : lagrangeWidth J < W) (hField : 2 * J + 2 < W)
    (hShift : ∀ i : Fin count, Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hFit : Fits W L) (hBound : prepComponentWorkspaceEnd H J jStar count ≤ L)
    (hTime : ∀ i : Fin count,
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
        (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T) :
    ∃ y, ExecBounded W L (prepComponentCode jStar count) x y
        (41 + componentDecodeTime count + ((T + 3) * count + 1) + normalizeComponentPathsTime count) ∧
      PrepComponentResult H J jStar count slot trunc hStar x y := by
  have hBefore : prepComponentPathBase H count ≤ prepComponentModuliBase H J jStar count := Nat.le_add_right ..
  have hModuli : prepComponentModuliBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count := by
    unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  have hPath : prepComponentPathBase H count ≤ L := hBefore.trans (hModuli.trans hBound)
  have hRowsEnd : H + 6 * count ≤ L := (show H + 6 * count ≤ prepComponentPathBase H count from by
    unfold prepComponentPathBase
    omega).trans hPath
  obtain ⟨c, hc, hcLayout, hcValid, hcComponent, hcMem⟩ := prep_component_rows_code_execBounded
    hStage.le hCount hBase hJ hSlot hOne hJFit hSlotBound hComp (hFit.of_le hBound) hFit hRowsEnd
  obtain ⟨d, hd, hdRows⟩ := prep_component_ancestors_ready_execBounded trunc hStar hcLayout hcValid hStage hWidth hField
    hShift hComp hFit (hModuli.trans hBound) hcComponent hTime
  obtain ⟨y, hy, hyFinal⟩ := prep_component_normalize_execBounded hdRows hFit hPath
  refine ⟨y, (hc.seq (hd.seq hy)).mono (by omega), ?_⟩
  exact ⟨hyFinal.layout, hyFinal.valid, hyFinal.occupied, fun p hp => (hyFinal.preservedPrefix p hp).trans (hcMem p (Or.inl hp))⟩

set_option maxHeartbeats 1000000 in
/-- The scalar preparation uses only the degree table, output row and arithmetic
scratch. In particular the retained preorder and geometry prefix remain available. -/
private theorem prep_terminal_rows_code_execBounded {W L jStar depth root out keep : ℕ}
    {stages : TruncationStages jStar depth} {x : Data 89}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages) (ht : TruncationTrace.Valid depth trace)
    (hW : 0 < W) (hDegree : stageFieldDegree (jStar + depth) < W)
    (hWidth : lagrangeWidth (jStar + depth) ≤ W)
    (hRoot : x.regs 64 = root) (hSpan : x.regs 65 = nodeWorkspaceWords jStar depth)
    (hDepth : x.regs 66 = depth) (hd : x.regs 67 = 2 ^ depth) (hOut : x.regs 68 = out)
    (hModFit : Fits W (x.regs 14 + stageFieldDegree (jStar + depth)))
    (hModBound : x.regs 14 + stageFieldDegree (jStar + depth) < L)
    (hModBefore : x.regs 14 + stageFieldDegree (jStar + depth) < out)
    (hKeep : keep ≤ x.regs 14) (hRootKeep : root + nodeWorkspaceWords jStar depth ≤ keep)
    (hFit : Fits W (out + 2 ^ depth + 3 * terminalArithmeticCapacity (jStar + depth) + 2))
    (hAddress : out + 2 ^ depth + 3 * terminalArithmeticCapacity (jStar + depth) + 2 ≤ L)
    (hWords : Block.HoldsList root (decodedPathOfTrace depth trace).workspaceWords x.mem) :
    ∃ y, ExecBounded W L (prepTerminalRowsCode jStar) x y
        (modulusTableTime (stageFieldDegree (jStar + depth)) + terminalWeightArrayBudget jStar depth + 17) ∧
      (∀ i : Fin (2 ^ depth), y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      ∀ a < keep, y.mem a = x.mem a := by
  let top := jStar + depth
  let span := nodeWorkspaceWords jStar depth
  let m := stageFieldDegree top
  let d := 2 ^ depth
  obtain ⟨a, ha, ha74, ha75, haMem, haRegs⟩ := prep_terminal_mod_args_exec hDepth hDegree
  obtain ⟨b, hb, ⟨hbMod, hbFrame, _, _, _⟩, hbRegs⟩ := TreeMain.execBounded_rename_post
    (Fin.natAdd_injective 15 74) (modulus_table_code_execBounded hDegree hModFit hModBound ha74 ha75)
  have hbLow (i : Fin 89) (hi : i.val < 74) : b.regs i = x.regs i :=
    (hbRegs i (fun j hj => by have hh := congrArg Fin.val hj; change 74 + j.val = i.val at hh; omega)).trans (haRegs i hi)
  have hbTerms : b.regs 67 = d := (hbLow 67 (by decide)).trans hd
  have hbOut : b.regs 68 = out := (hbLow 68 (by decide)).trans hOut
  obtain ⟨c, hc, hcResult, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective 74 15)
    (prep_terminal_arithmetic_code_execWithin hW ((hbLow 66 (by decide)).trans hDepth) hbTerms hbOut hFit)
  have hc14 : c.regs 14 = x.regs 14 :=
    (hcResult.registers 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hbLow 14 (by decide))
  have hc64 : c.regs 64 = root :=
    (hcResult.registers 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbLow 64 (by decide)).trans hRoot)
  have hc65 : c.regs 65 = span :=
    (hcResult.registers 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbLow 65 (by decide)).trans hSpan)
  have hc66 : c.regs 66 = depth :=
    (hcResult.registers 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbLow 66 (by decide)).trans hDepth)
  have hc67 : c.regs 67 = d :=
    (hcResult.registers 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbTerms
  have hc68 : c.regs 68 = out :=
    (hcResult.registers 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbOut
  have hc15 : c.regs 15 = out + d := hcResult.nodes
  have hcMem : c.mem = b.mem := hcResult.memory
  have hbKeep (addr : ℕ) (hAddr : addr < keep) : b.mem addr = x.mem addr :=
    (hbFrame addr (Or.inl (by omega))).trans (congrFun haMem addr)
  have hLen := (geometryWorkspace_decodedPathOfTrace hstages trace ht).length_words
  have hcWords : HasWorkspaceWords c.mem root (decodedPathOfTrace depth trace).workspaceWords := by
    intro i hi
    have hAddr : root + i < keep := by rw [hLen] at hi; omega
    rw [hcMem, hbKeep _ hAddr]
    exact hWords.get i hi
  have hcReady := prep_terminal_arithmetic_ready hcResult hDegree hWidth
    ((hbLow 14 (by decide)).symm ▸ hModFit) ((hbLow 14 (by decide)).symm ▸ hbMod)
    ((hbLow 14 (by decide)).symm ▸ hModBefore) (hRootKeep.trans (by omega)) hFit
  have hArrayFit : Fits W (out + 2 ^ depth) := hFit.of_le (by omega)
  have hRootOut : root + nodeWorkspaceWords jStar depth ≤ out := by
    have hModOut : x.regs 14 ≤ out := by
      have h := hModBefore
      omega
    exact hRootKeep.trans (hKeep.trans hModOut)
  have hReady : TerminalArithmeticReady W (jStar + depth) root (nodeWorkspaceWords jStar depth)
      (((c.comap prepTerminalRunBank).comap terminalArrayBank).comap terminalAuxBank) := hcReady
  have hScratch : (c.comap prepTerminalRunBank).regs 17 + ((c.comap prepTerminalRunBank).regs 19 + 1) ≤ L := by
    change c.regs 17 + (c.regs 19 + 1) ≤ L
    have h17 : c.regs 17 = out + d + terminalArithmeticCapacity top + terminalArithmeticCapacity top + 1 := hcResult.bits
    have h19 : c.regs 19 = terminalArithmeticCapacity top := hcResult.capacity
    rw [h17, h19]
    convert hAddress using 1
    dsimp [d, top]
    ring
  have hExec := terminalWeightArrayCode_execBounded (x := c.comap prepTerminalRunBank)
    hstages hnodes trace hW hc64 hc65 hc66 hc67 hc68 hArrayFit hRootOut (hc14.symm ▸ hModBefore) hc15.ge (by omega) hScratch hcWords hLen hReady
  obtain ⟨y, hy, ⟨hyValue, hyMem⟩, _⟩ := TreeMain.execBounded_rename_post (Fin.castAdd_injective 72 17) hExec
  have haBound : ExecBounded W L (prepTerminalModArgs jStar) x a 5 :=
    ExecBounded.of_execWithin_regOnly (by trivial) ha.within
  have hcBound : ExecBounded W L ((prepTerminalArithmeticCode jStar).rename (Fin.castAdd 15)) b c 12 :=
    ExecBounded.of_execWithin_regOnly (isRegOnly_rename _ (by trivial)) hc
  refine ⟨y, (haBound.seq (hb.seq (hcBound.seq hy))).mono (by omega), hyValue, ?_⟩
  intro i hi
  exact (hyMem i (by omega)).trans ((congrFun hcMem i).trans (hbKeep i hi))

set_option maxHeartbeats 850000 in
private theorem canonical_prep_occupied_geometry_execBounded {W L H J jStar level slot : ℕ}
    {stages : TruncationStages jStar (J - level * jStar - jStar)} {x : Data 392}
    (hLayout : PrepComponentLayoutRegisters H J jStar (level + 1) slot (x.comap canonicalPrepComponentBank))
    (hStages : TruncationStages.Valid (J - level * jStar - jStar) stages)
    (hNodes : TruncationStages.UsesNodes canonicalNodeChoice (J - level * jStar - jStar) stages)
    (trace : TruncationTrace jStar (J - level * jStar - jStar) stages)
    (hTrace : TruncationTrace.Valid (J - level * jStar - jStar) trace)
    (hStage : (level + 1) * jStar ≤ J) (hW : 0 < W) (hJFit : Fits W J)
    (hField : stageFieldDegree J < W) (hWidth : lagrangeWidth J ≤ W)
    (hFit : Fits W L) (hEnd : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L)
    (hOne : x.regs (canonicalPrepRegionBanks.leaf 30) = 1)
    (hCount : x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.degree) = truncationBlocks (J - level * jStar) jStar)
    (hSize : Fits W (prepTerminalAlphabet jStar level ^ truncationBlocks (J - level * jStar) jStar))
    (hWords : Block.HoldsList (prepComponentCandidateBase H J jStar (level + 1) level + 1)
      (decodedPathOfTrace (J - level * jStar - jStar) trace).workspaceWords x.mem) :
    let top := J - level * jStar
    let depth := top - jStar
    let d := truncationBlocks top jStar
    let out := prepComponentScalarBase H J jStar (level + 1)
    let buf := prepComponentModuliBase H J jStar (level + 1)
    ∃ y, ExecBounded W L (canonicalPrepOccupiedGeometry jStar level) x y
        (modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar depth + 60) ∧
      PrepRegionInitialSetupResult canonicalPrepInverseBank (prepComponentDescriptorBase H (level + 1))
        (x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.factorBase))
        (x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.outputBase))
        (x.regs (canonicalPrepRegionBanks.leaf 18)) (x.regs (canonicalPrepRegionBanks.leaf 16))
        (x.regs (canonicalPrepRegionBanks.tabulate TabulateReg.arrayBase))
        (prepTerminalAlphabet jStar level ^ d) y y ∧
      y.regs canonicalPrepMaskReg = prepComponentGeometryBase H J jStar (level + 1) level ∧
      y.regs canonicalPrepScalarReg = out ∧
      (∀ i : Fin d, y.mem (out + i.val) = stageWord jStar (terminalWeightFormula depth trace i 1)) ∧
      (∀ a < buf, y.mem a = x.mem a) ∧
      (∀ i, CanonicalPrepPreserved i → y.regs i = x.regs i) ∧
      y.regs canonicalPrepRegionValid = x.regs canonicalPrepRegionValid := by
  dsimp only
  let count := level + 1
  let top := J - level * jStar
  let depth := top - jStar
  let d := truncationBlocks top jStar
  let out := prepComponentScalarBase H J jStar count
  let buf := prepComponentModuliBase H J jStar count
  have hCutoff : jStar ≤ top := by
    have h := hStage
    rw [Nat.add_mul, Nat.one_mul] at h
    dsimp [top]
    omega
  have hTop : top ≤ J := Nat.sub_le ..
  have hSum : jStar + depth = top := Nat.add_sub_of_le hCutoff
  have hDegreeLe : stageFieldDegree top ≤ stageFieldDegree J := by unfold stageFieldDegree; omega
  have hWidthLe : lagrangeWidth top ≤ lagrangeWidth J := by
    unfold lagrangeWidth
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hTop 1)) _
  have hBelow : buf + stageFieldDegree top < out := by unfold out prepComponentScalarBase; omega
  have hOutLe : out ≤ L := (show out ≤ prepComponentWorkspaceEnd H J jStar count from Nat.le_add_right .. |>.trans
    (Nat.le_add_right .. |>.trans (Nat.le_add_right ..))).trans hEnd
  have hTerminalEnd : out + d + 3 * terminalArithmeticCapacity top + 2 ≤ L := hEnd.trans' (by
    unfold prepComponentWorkspaceEnd
    have hd : d ≤ truncationBlocks J jStar := Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hTop _)
    have hcap : terminalArithmeticCapacity top ≤ terminalArithmeticCapacity J := by
      unfold terminalArithmeticCapacity
      gcongr
    gcongr)
  obtain ⟨a, ha, haRow, haMem, haLow, haComp⟩ := canonical_prep_select_execWithin hLayout
    (hFit.of_le (show buf ≤ L by omega))
  obtain ⟨b, hb, hbArgs⟩ := canonical_prep_terminal_args_execWithin hStage ((haComp 129 (Or.inr (by decide))).trans hLayout.stage)
    hJFit haRow ((haComp 140 (Or.inr (by decide))).trans hLayout.moduliBase)
    ((haComp 141 (Or.inr (by decide))).trans hLayout.scalarBase)
    ((haLow _ (canonicalPrepPreserved_tabulate TabulateReg.degree).1).trans hCount)
    ((haLow _ (canonicalPrepPreserved_leaf 30).1).trans hOne) (hFit.of_le (show buf ≤ L by omega))
  have hbRegs (i) (hi : CanonicalPrepPreserved i) := (hbArgs.preserved i hi).trans (haLow i hi.1)
  have hbWords := hWords.frame (fun p _ _ => congrFun (hbArgs.memory.trans haMem) p)
  have hbMod : (b.comap canonicalPrepTerminalBank).regs 14 = buf := hbArgs.moduli
  have hbModBefore : (b.comap canonicalPrepTerminalBank).regs 14 + stageFieldDegree (jStar + depth) < out := by
    rw [hbMod, hSum]
    exact hBelow
  have hbModBound := hbModBefore.trans_le hOutLe
  have hRows := prep_terminal_rows_code_execBounded (x := b.comap canonicalPrepTerminalBank) hStages hNodes trace hTrace hW
    (hSum.symm ▸ hDegreeLe.trans_lt hField) (hSum.symm ▸ hWidthLe.trans hWidth) hbArgs.preorder hbArgs.span
    hbArgs.depth hbArgs.count hbArgs.scalars (hFit.of_le hbModBound.le) hbModBound hbModBefore hbMod.ge
    (canonical_prep_path_ends_before_moduli (H := H) (Fin.last level) hTop hCutoff).1
    (hFit.of_le (by rw [hSum]; exact hTerminalEnd)) (by rw [hSum]; exact hTerminalEnd) hbWords
  obtain ⟨c, hc, ⟨hcScalar, hcMem⟩, hcFrame⟩ := TreeMain.execBounded_rename_post canonicalPrepTerminalBank_injective hRows
  have hcRegs (i) (hi : CanonicalPrepPreserved i) : c.regs i = x.regs i :=
    (hcFrame i (fun j => canonicalPrepTerminalFrame j i (by have := hi.1; omega))).trans (hbRegs i hi)
  have hcComp (i : Fin 144) (hi : i.val < 104 ∨ 110 ≤ i.val) : c.regs (canonicalPrepComponentBank i) = x.regs (canonicalPrepComponentBank i) := by
    have hcLow : (canonicalPrepComponentBank i).val < 255 := by
      have := i.isLt
      simp [canonicalPrepComponentBank, prepRegionExtraBank]
      omega
    exact (hcFrame _ (fun j => canonicalPrepTerminalFrame j _ hcLow)).trans ((hbArgs.component i).trans (haComp i hi))
  have hInitSep (i : Fin 48) : canonicalPrepComponentBank 139 ≠ canonicalPrepInverseBank i :=
    (canonicalPrepInverseFrame i _ (by decide)).symm
  have hSize' : Fits W (2 ^ ((alphabetBits jStar level * lagrangeWidth jStar) * d)) := by
    simpa only [prepTerminalAlphabet, ← pow_mul] using hSize
  obtain ⟨y, hy, hyInit⟩ := prep_region_initial_setup_code_execWithin canonical_prep_region_initial_bank hInitSep
    (Nat.one_le_two_pow : 1 ≤ d) ((hcRegs _ (canonicalPrepPreserved_leaf 30)).trans hOne)
    ((hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.degree)).trans hCount) hSize'
  have hyFrame (i : Fin 392) (hi : i.val < 344) := hyInit.registerFrame i (fun j => canonicalPrepInverseFrame j i hi)
  have hyMem (p) (hp : p < buf) :=
    (congrFun hyInit.memory p).trans ((hcMem p hp).trans (congrFun (hbArgs.memory.trans haMem) p))
  have haBound : ExecBounded W L ((prepComponentSelectRowCode level).rename canonicalPrepComponentBank) x a 11 :=
    ExecBounded.of_execWithin_regOnly (isRegOnly_rename _ (by trivial)) ha
  have hbBound := ExecBounded.of_execWithin_regOnly (L := L) (by
    unfold canonicalPrepTerminalArgs
    exact ⟨copyBank_isRegOnlyCode .., isRegOnly_rename _ (by trivial)⟩) hb
  have hyBound := ExecBounded.of_execWithin_regOnly (L := L) (by
    unfold prepRegionInitialSetupCode
    exact ⟨copyBank_isRegOnlyCode .., by trivial⟩) hy
  refine ⟨y, (haBound.seq (hbBound.seq (hc.seq hyBound))).mono ?_, ?_, ?_, ?_, ?_, hyMem, ?_, ?_⟩
  · change 11 + (21 + ((modulusTableTime (stageFieldDegree (jStar + depth)) + terminalWeightArrayBudget jStar depth + 17) + 11)) ≤
        modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar depth + 60
    rw [hSum]
    omega
  · refine ⟨hyInit.descriptorBase.trans ((hcComp 139 (Or.inr (by decide))).trans hLayout.descriptorBase),
      hyInit.pairScratch.trans (hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.factorBase)),
      hyInit.parentScratch.trans (hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.outputBase)),
      hyInit.databaseBase.trans (hcRegs _ (canonicalPrepPreserved_leaf 18)),
      hyInit.databaseLength.trans (hcRegs _ (canonicalPrepPreserved_leaf 16)), hyInit.one,
      hyInit.array.trans (hcRegs _ (canonicalPrepPreserved_tabulate TabulateReg.arrayBase)), ?_, fun _ _ => rfl, rfl⟩
    simpa only [prepTerminalAlphabet, ← pow_mul, truncationBlocks, top, depth] using hyInit.size
  · exact (hyFrame _ (by decide)).trans ((hcFrame _ (fun j => canonicalPrepTerminalFrame j _ (by decide))).trans hbArgs.masksReg)
  · exact (hyFrame _ (by decide)).trans ((hcFrame _ (fun j => canonicalPrepTerminalFrame j _ (by decide))).trans hbArgs.scalarsReg)
  · intro i
    exact (congrFun hyInit.memory _).trans (hcScalar i)
  · intro i hi
    exact (hyFrame i (by have := hi.1; omega)).trans (hcRegs i hi)
  · exact (hyFrame _ (by decide)).trans (hcComp 94 (Or.inl (by decide)))


open Classical in
set_option maxHeartbeats 1600000 in
/-- The fixed component geometry and its prepared region stay below the leaf workspace endpoint. -/
theorem canonical_prep_region_geometry_execBounded {n t jStar W L evalCost : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (ht : 2 ≤ t) (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (db : Bits n)
    (hW : 2 ≤ W) (hFitN : Fits W n) (hJFit : Fits W (firstTreeStage n))
    (hWidth : lagrangeWidth (firstTreeStage n) < W) (hField : stageFieldDegree (firstTreeStage n) < W)
    (hInverse : logWidth (2 ^ (Nat.clog 2 (t + 1) + 1)) n ≤ W)
    (hKey : Fits W (2 ^ canonicalPrepFactorKeyWidth jStar (serverLeafLevel t b)))
    (hCost : canonicalPrepOracleTime jStar (serverLeafLevel t b) ≤ evalCost)
    (hShift : ∀ i : Fin (serverLeafLevel t b + 1),
      Fits W (alphabetBits jStar i.val * lagrangeWidth (firstTreeStage n - i.val * jStar))) :
    let cfg := configuration tower trunc hStar
    let ℓ := serverLeafLevel t b
    let J := firstTreeStage n
    let C := 2 ^ componentBits J jStar (ℓ + 1)
    let top := J - ℓ * jStar
    let d := truncationBlocks top jStar
    let q := prepTerminalAlphabet jStar ℓ
    let μ := summaryLength jStar (2 ^ alphabetBits jStar ℓ)
    let R := prepLeafRegionLength J jStar ℓ
    let header := 3 + packedWordCount W n
    let H := header + 1 + packedWordCount W (C * R)
    let buf := prepRegionBuffers H R d q μ
    let table := prepLeafTable cfg hn ht hJ b db
    let origin : Data 392 := .init (n :: b.val :: pack W db)
    let T := 2300 * (2 ^ J) ^ 4
    let K := (Nat.clog 2 (t + 1)) * (80 * 2 ^ (Nat.clog 2 (t + 1) * jStar + 1) + 58) + 49
    Fits W C → Fits W (H + R + (q + 4) * R) → H + R + (q + 4) * R ≤ L →
    prepComponentWorkspaceEnd H J jStar (ℓ + 1) ≤ H + R →
    4 * lagrangeWidth J ≤ R →
    (∀ i : Fin (ℓ + 1), 11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
      (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T) →
    ∀ (slot : Fin C) (x a : Data 392),
      PrepLeafRegionCall canonicalPrepRegionBanks.leaf W n J header C R table origin slot a →
      PrepRegionSetupResult canonicalPrepRegionBanks d q μ (header + 1) (slot.val * R) buf x a →
      ∃ z, ExecBounded W L (canonicalPrepRegionGeometry jStar ℓ) a z
        (41 + componentDecodeTime (ℓ + 1) + ((T + 3) * (ℓ + 1) + 1) + normalizeComponentPathsTime (ℓ + 1) +
          (modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar (top - jStar) + 66)) ∧
      PrepRegionBoundedGeometryPost canonicalPrepRegionBanks canonicalPrepRegionValid canonicalPrepInverseBank
        (canonicalPrepTerminalOracle tower trunc hStar (alphabetBits jStar ℓ)) prepTerminalFactorSlots
        W L n J header C d q μ evalCost (ℓ + 1) (K * (d * R)) table origin slot z := by
  dsimp only
  let cfg := configuration tower trunc hStar
  let r := Nat.clog 2 (t + 1)
  let ℓ := serverLeafLevel t b
  let J := firstTreeStage n
  let C := 2 ^ componentBits J jStar (ℓ + 1)
  let top := J - ℓ * jStar
  let d := truncationBlocks top jStar
  let q := prepTerminalAlphabet jStar ℓ
  let μ := summaryLength jStar (2 ^ alphabetBits jStar ℓ)
  let R := prepLeafRegionLength J jStar ℓ
  let header := 3 + packedWordCount W n
  let H := header + 1 + packedWordCount W (C * R)
  let buf := prepRegionBuffers H R d q μ
  let table := prepLeafTable cfg hn ht hJ b db
  let origin : Data 392 := .init (n :: b.val :: pack W db)
  let T := 2300 * (2 ^ J) ^ 4
  let K := r * (80 * 2 ^ (r * jStar + 1) + 58) + 49
  intro hC hFit hAddress hWorkspace hPair hTime slot x a hCall hSetup
  change 4 * lagrangeWidth J ≤ R at hPair
  let decodeTime := 41 + componentDecodeTime (ℓ + 1) + ((T + 3) * (ℓ + 1) + 1) + normalizeComponentPathsTime (ℓ + 1)
  let terminalTime := modulusTableTime (stageFieldDegree top) + terminalWeightArrayBudget jStar (top - jStar)
  have hDepth := server_leaf_depth cfg hn ht hJ b
  have hLevel : ℓ < r := by
    have hDepthBound := (leaf_depth_le_height (tree t) (leaves t b)).trans (tree_height_le t)
    rw [hDepth] at hDepthBound
    exact hDepthBound
  have hStage : (ℓ + 1) * jStar < J := (Nat.mul_le_mul_right jStar hLevel).trans_lt hJ
  obtain ⟨level, j, u, hj, huDepth, huServer, huAnc⟩ := scheme_inverse_leaf_parent cfg hn ht hJ b
  have he : level = ℓ := Nat.add_right_cancel (huDepth.symm.trans hDepth)
  subst level
  have hTopEq : j = top := u.stage_eq
  subst j
  have hOut : header + 1 + (pack W (prepLeafPrefix table slot.val)).length ≤ H := by
    rw [length_pack (by omega)]
  have hWorkspaceFit : Fits W (H + R) := hFit.of_le (Nat.le_add_right ..)
  obtain ⟨aa, haa, haaMem, haaBase, haaStage, haaSlot, haaOne, haaRegs⟩ := canonical_prep_component_args_execWithin
    (W := W) hCall.state.regs.scratchBase hCall.state.regs.stage hCall.state.regs.index hCall.state.regs.one
  have hField' : 2 * J + 2 < W := by
    have hField : stageFieldDegree J < W := hField
    unfold stageFieldDegree at hField
    omega
  have hWorkspaceAddress : H + R ≤ L := (Nat.le_add_right _ _).trans hAddress
  have haaBound := ExecBounded.of_execWithin_regOnly (L := L) (by unfold canonicalPrepComponentArgs; exact copyBank_isRegOnlyCode ..) haa
  obtain ⟨y, hy, hyComponent, hyRegs⟩ := TreeMain.execBounded_rename_post canonicalPrepComponentBank_injective
    (prep_component_code_execBounded trunc hStar hStage (Nat.succ_pos ℓ) haaBase haaStage haaSlot haaOne hJFit
      slot.isLt hC hWidth hField' hShift hWorkspaceFit hWorkspace hTime)
  have hyLow (i : Fin 392) (hi : i.val < 111) : y.regs i = a.regs i :=
    (hyRegs i (fun j => canonicalPrepComponentFrame j i hi)).trans (haaRegs i hi)
  have hyPrefix (i : ℕ) (hi : i < H) : y.mem i = a.mem i :=
    (hyComponent.preservedPrefix i hi).trans (congrFun haaMem i)
  have hyCall := prep_leaf_call_of_frame hCall (fun i => hyLow _ (canonicalPrepPreserved_leaf i).1)
    (fun i hi => hyPrefix i (hi.trans_le hOut))
  have hyCond : (Cond.eq canonicalPrepRegionValid (canonicalPrepRegionBanks.leaf 30)).Holds y ↔
      y.regs canonicalPrepRegionValid = 1 := by rw [Cond.holds_eq, hyCall.state.regs.one]
  have hyValid : y.regs canonicalPrepRegionValid = 1 ↔
      ∃ κ p, ((u.child cfg hj).componentCoord (κ, p)).val = slot.val :=
    canonical_prep_component_slot_valid_iff (tower := tower) hyComponent huAnc hj slot.isLt
  unfold canonicalPrepRegionGeometry
  by_cases hv : y.regs canonicalPrepRegionValid = 1
  · obtain ⟨κ, p, hp⟩ := hyValid.mp hv
    let stage := certifiedStage trunc hStar hj
    let path := (stage.trace.label p.1).val
    let i := Fin.last ℓ
    have hLast : (cfg.pairCoord hj u.letterCoord p).val = componentPairDigit J jStar (ℓ + 1) slot.val i := by
      rw [componentPairDigit_last, ← hp]
      exact (childComponentCoord_split u cfg hj κ p).2.symm
    obtain ⟨hPreorder, hGeometry, _⟩ := hyComponent.occupied i hv u tower hj p hLast
    have hSize : Fits W (q ^ d) := hWorkspaceFit.of_le ((canonical_prep_region_array_le J jStar ℓ).trans (Nat.le_add_left ..))
    obtain ⟨z, hz, hzInit, hzMasks, hzScalars, hzValues, hzMem, hzRegs, hzValid⟩ := canonical_prep_occupied_geometry_execBounded
      hyComponent.layout stage.trace_valid.1 stage.trace_nodes path (stage.trace.label p.1).property hStage.le
      (by omega) hJFit hField hWidth.le hWorkspaceFit hWorkspace hyCall.state.regs.one
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.degree).1).trans hSetup.tabulateDegree) hSize hPreorder
    have hzLow (i : Fin 392) (hi : CanonicalPrepPreserved i) : z.regs i = a.regs i := (hzRegs i hi).trans (hyLow i hi.1)
    let M := prepComponentModuliBase H J jStar (ℓ + 1)
    let masksBase := prepComponentGeometryBase H J jStar (ℓ + 1) ℓ
    let scalarsBase := prepComponentScalarBase H J jStar (ℓ + 1)
    have hHMod : H ≤ M := by unfold M prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase; omega
    have hMScalar : M ≤ scalarsBase := Nat.le_add_right ..
    have hSArray : scalarsBase + d ≤ buf.arrayBase := by
      refine le_trans ?_ hWorkspace
      unfold prepComponentWorkspaceEnd
      change scalarsBase + d ≤ scalarsBase + truncationBlocks J jStar + 3 * terminalArithmeticCapacity J + 2
      have he : d ≤ truncationBlocks J jStar := Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right (Nat.sub_le ..) _)
      omega
    have hMArray : M ≤ buf.arrayBase := hMScalar.trans ((Nat.le_add_right ..).trans hSArray)
    have hzCall := prep_leaf_call_of_frame hyCall (fun i => hzRegs _ (canonicalPrepPreserved_leaf i))
      (fun i hi => hzMem i (hi.trans_le (hOut.trans hHMod)))
    have hExec := haaBound.seq ((hy.mono_bound hWorkspaceAddress).seq ((hz.mono_bound hWorkspaceAddress).branch_pos (neg := .op (.copy canonicalPrepRegionValid canonicalPrepRegionValid)) (hyCond.mpr hv)))
    refine ⟨z, hExec.mono ?_, hzCall, fun h => (h (hzValid.trans hv)).elim, ?_⟩
    · change 5 + (decodeTime + (terminalTime + 60 + 1)) ≤ decodeTime + (terminalTime + 66)
      omega
    intro _
    have hOutArray : header + 1 + (pack W (prepLeafPrefix table slot.val)).length ≤ buf.arrayBase :=
      hOut.trans (hHMod.trans hMArray)
    have hAlpha : Fintype.card u.Alphabet = 2 ^ alphabetBits jStar ℓ := u.alphabet_card.trans (congrArg (2 ^ ·) (alphabet_bits_eq ..))
    have hAlphaLog : (depirLevelBounds J jStar ℓ).alphabetLog = alphabetBits jStar ℓ := alphabet_bits_eq ..
    have hQ : 2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar) = q := by rw [hAlphaLog]; rfl
    have hμ : summaryLength jStar (Fintype.card u.Alphabet) = μ := by rw [hAlpha]
    let letter := childLetterCoord (jStar := jStar) u.letterCoord
    let A := (regionTables (u.summaries cfg hj) p (padArray u.arity_le u.diamond (u.task.arrays db κ)) letter leafSummaryCode).1
    let ζ := certifiedStageTerminalScalar stage p.1
    let masks := ((cfg.stage top hj).labels.path p.1).terminalAnswerSet
    let layout := cfg.summaryLayout u.letterCoord
    let factors := prepTerminalFactors layout letter masks ζ
    have hSlot : Fin.cast (component_count_eq_two_pow ..).symm slot = (u.leafLayout cfg hj).componentCoord (κ, p) :=
      Fin.ext hp.symm
    let geomBase (i : ℕ) := prepComponentGeometryBase H J jStar (ℓ + 1) i + truncationBlocks (J - i * jStar) jStar
    let geometry (i : ℕ) := (geomBase i, fun w => z.mem (geomBase i + w))
    have hBase : (z.comap canonicalPrepInverseBank).regs 40 = buf.arrayBase := hzInit.array.trans
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.arrayBase).1).trans hSetup.tabulateArray)
    have hDB : (z.comap canonicalPrepInverseBank).regs 35 = 3 := hzInit.databaseBase.trans hyCall.state.regs.databaseBase
    have hDBEnd : (z.comap canonicalPrepInverseBank).regs 35 + (pack W db).length ≤ buf.arrayBase := by
      rw [hDB, length_pack (by omega)]
      change header ≤ buf.arrayBase
      exact (show header ≤ H by dsimp [H]; omega).trans (hHMod.trans hMArray)
    have hDBWords : Block.HoldsList ((z.comap canonicalPrepInverseBank).regs 35) (pack W db) (z.comap canonicalPrepInverseBank).mem := by
      rw [hDB]
      change Block.HoldsList 3 (pack W db) z.mem
      exact hzCall.state.holds_database (by omega) rfl
    have hzPair : (z.comap canonicalPrepInverseBank).regs 33 = buf.factorBase := hzInit.pairScratch.trans
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.factorBase).1).trans hSetup.tabulateFactor)
    have hzParent : (z.comap canonicalPrepInverseBank).regs 34 = buf.temporary := hzInit.parentScratch.trans
      ((hyLow _ (canonicalPrepPreserved_tabulate TabulateReg.outputBase).1).trans hSetup.tabulateOutput)
    have hPairParent : (z.comap canonicalPrepInverseBank).regs 33 + 4 * lagrangeWidth J ≤
        (z.comap canonicalPrepInverseBank).regs 34 := by
      rw [hzPair, hzParent]
      apply Nat.add_le_add_left
      exact hPair.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have hParentBound : (z.comap canonicalPrepInverseBank).regs 34 + lagrangeWidth J ≤ H + R + (q + 4) * R := by
      rw [hzParent]
      change H + R + R + q * R + lagrangeWidth J ≤ H + R + (q + 4) * R
      rw [Nat.add_mul]
      omega
    have hRows (i : Fin (ℓ + 1)) {j : ℕ} (v : TaskAt n J jStar i.val j) (h : jStar < j)
        (pair : TabulationPair v.Alphabet (cfg.stage j h).labels) (_ : CanonicalTaskAncestry cfg v)
        (hDigit : componentPairDigit J jStar (ℓ + 1) ((u.child cfg hj).componentCoord (κ, p)).val i =
          (cfg.pairCoord h v.letterCoord pair).val) :
        (z.comap canonicalPrepInverseBank).regs 32 + 6 * i.val + 5 < buf.arrayBase ∧
        (geometry i.val).1 + truncationBlocks j jStar * lagrangeWidth jStar ≤ buf.arrayBase ∧
        Block.HoldsList ((z.comap canonicalPrepInverseBank).regs 32 + 6 * i.val)
          (inverseTaskDescriptor v cfg h pair (geometry i.val).1).words (z.comap canonicalPrepInverseBank).mem ∧
        (∀ a < truncationBlocks j jStar * lagrangeWidth jStar,
          (z.comap canonicalPrepInverseBank).mem ((geometry i.val).1 + a) = (geometry i.val).2 a) ∧
        ∀ (ν : Fin (truncationBlocks j jStar)) (k : Fin (lagrangeWidth jStar)),
          (geometry i.val).2 (ν.val * lagrangeWidth jStar + k.val) =
            (((cfg.stage j h).labels.path pair.1).terminalEmbedding ν k).val := by
      rw [hp] at hDigit
      obtain ⟨hDesc, hGeo, hDescRow, hEmbed⟩ :=
        canonical_prep_retained_inverse_rows hyComponent hv hzMem i v h pair hDigit.symm
      have hDescBase : (z.comap canonicalPrepInverseBank).regs 32 = prepComponentDescriptorBase H (ℓ + 1) := hzInit.descriptorBase
      rw [hDescBase]
      have hGeometryBase : (geometry i.val).1 = prepComponentGeometryBase H J jStar (ℓ + 1) i.val + truncationBlocks j jStar := by
        dsimp [geometry, geomBase]
        rw [v.stage_eq]
      refine ⟨hDesc.trans_le hMArray, ?_, ?_, fun _ _ => rfl, ?_⟩
      · rw [hGeometryBase]
        exact hGeo.trans hMArray
      · rw [hGeometryBase]
        exact hDescRow
      · intro ν k
        change z.mem ((geometry i.val).1 + (ν.val * lagrangeWidth jStar + k.val)) = _
        rw [hGeometryBase]
        exact hEmbed ν k
    have hArrayEnd : Fits W (buf.arrayBase + R) := hFit.of_le (by
      change H + R + R ≤ H + R + (q + 4) * R
      rw [Nat.add_mul]
      omega)
    obtain ⟨v, hvExec, hvArray, hvMem⟩ := prep_canonical_inverse_execBounded (x := z.comap canonicalPrepInverseBank)
      huAnc hj κ p geometry db hn (by omega) hLevel hJ.le hInverse hzInit.one hBase
      (hzInit.databaseLength.trans hyCall.state.regs.databaseLength) hFitN hDBWords hDBEnd hzInit.size hArrayEnd
      (hzPair.symm ▸ (le_rfl : buf.arrayBase + R ≤ buf.factorBase)) hPairParent (hFit.of_le hParentBound) (hParentBound.trans hAddress) hRows
    have hInvTime : (ℓ + 1) * (80 * 2 ^ (r * jStar + 1) + 58) + 49 ≤ K :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hLevel) _
    have hInv : ∃ v, ExecBounded W L (inverseInitialArrayCode (ℓ + 1)) (z.comap canonicalPrepInverseBank) v (K * (d * R)) ∧
        PackedTableAt W v buf.arrayBase A ∧ ∀ a < buf.arrayBase, v.mem a = z.mem a :=
      ⟨v, hvExec.mono (Nat.mul_le_mul_right _ hInvTime), hvArray, hvMem⟩
    have hTopLe : top ≤ J := Nat.sub_le ..
    have hGeomLayout := decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1
    have hGeomLength : ((decodedPathOfTrace (top - jStar) path).geometryWords jStar).length =
        d + d * lagrangeWidth jStar := (inverse_decoded_geometry_layout stage.trace stage.trace_valid p.1 y.mem hGeometry).2.1
    have hGeomEnd : masksBase + d + d * lagrangeWidth jStar ≤ M :=
      (canonical_prep_retained_inverse_rows hyComponent hv hzMem i u hj p hLast).2.1
    have hzGeom : Block.HoldsList masksBase ((decodedPathOfTrace (top - jStar) path).geometryWords jStar) z.mem := by
      apply hGeometry.frame
      intro a _ ha
      change a < masksBase + ((decodedPathOfTrace (top - jStar) path).geometryWords jStar).length at ha
      rw [hGeomLength, ← Nat.add_assoc] at ha
      exact hzMem a (ha.trans_le hGeomEnd)
    have hMasks := prep_terminal_mask_of_geometry (mem := z.mem) p.1 (hGeomLayout.2.2 ▸ hzGeom)
    have hMaskEnd : masksBase + d ≤ buf.arrayBase := (show masksBase + d ≤ M by omega).trans hMArray
    have hMemo : PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ
        ((z.comap canonicalPrepRegionBanks.emit).comap (regionFactorOracleBank 18)) := ⟨hzMasks, hzScalars, hMasks, hzValues⟩
    have hQLe := canonical_prep_region_alphabet_le jStar ℓ
    have hμPos : 1 ≤ μ := by
      have h := inverse_terminal_alphabet_bits_le_summary jStar (alphabetBits jStar ℓ)
      have hw : 1 ≤ lagrangeWidth jStar := by
        unfold lagrangeWidth
        have h := Nat.one_lt_two_pow (n := jStar + 1) (by omega)
        omega
      have ha : 1 ≤ alphabetBits jStar ℓ := Nat.pow_pos hw
      exact (Nat.mul_pos ha hw).trans_le h
    have hBounds := prep_region_buffer_bounds (outputEnd := H) (workWords := R)
      (μ := summaryLength jStar (Fintype.card u.Alphabet)) A hW
      (Nat.one_le_two_pow : 1 ≤ 2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
      (by rwa [hQ, hμ]) (Nat.one_le_two_pow : 1 ≤ d) (by rwa [hμ]) (by rwa [hQ, hμ])
    have hBuf : prepRegionBuffers H R d (2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
        (summaryLength jStar (Fintype.card u.Alphabet)) = buf := by rw [hQ, hμ]
    rw [hBuf] at hBounds
    have hSetup' := canonical_prep_region_setup_of_frame hSetup hzLow
    have hSetupTyped : PrepRegionSetupResult canonicalPrepRegionBanks d
        (2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
        (summaryLength jStar (Fintype.card u.Alphabet)) (header + 1) (slot.val * R) buf z z := by
      rwa [hQ, hμ]
    have hBoundsTyped : PrepRegionBufferBounds W d (2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar))
        (summaryLength jStar (Fintype.card u.Alphabet)) (header + 1 + (pack W (prepLeafPrefix table slot.val)).length) buf A := by
      have hb := hBounds
      -- Only the end of the packed output prefix is needed at the call boundary.
      exact ⟨hb.width, hb.alphabet, hb.alphabetLe, hb.degree, hb.degreeFits, hb.factorBitsFit, hb.arrayEndFits,
        hb.factorEndFits, hb.temporaryEndFits, hb.scratchEndFits, hb.scratchArray, hb.scratchFactor, hb.scratchTemporary,
        hb.evaluatorArray, hb.factorArray, hOut.trans hb.factorAfter, hOut.trans hb.evaluatorAfter,
        hOut.trans hb.temporaryAfter, hOut.trans hb.scratchAfter⟩
    have hFieldJStar : stageFieldDegree jStar < W := by
      have h := hj.le.trans hTopLe
      have h₁ : stageFieldDegree jStar ≤ stageFieldDegree J := by unfold stageFieldDegree; omega
      exact h₁.trans_lt hField
    have hInvWithin : ∃ v, ExecWithin W (inverseInitialArrayCode (ℓ + 1)) (z.comap canonicalPrepInverseBank)
        v (K * (d * R)) ∧ PackedTableAt W v buf.arrayBase A ∧ ∀ a < buf.arrayBase, v.mem a = z.mem a := by
      obtain ⟨v, hv, hvArray, hvMem⟩ := hInv
      exact ⟨v, hv.toExecWithin, hvArray, hvMem⟩
    have hFactorReady := prep_region_geometry_ready_of_terminal_rows (initialBank := canonicalPrepInverseBank)
      layout letter A masks ζ hSetupTyped hBoundsTyped hOutArray hMaskEnd hSArray
      (hMaskEnd.trans (Nat.le_add_right ..)) (hSArray.trans (Nat.le_add_right ..))
      (Or.inl (Nat.le_add_right ..))
      hFieldJStar
      (by simpa only [hAlpha, alphabet_bits_eq, canonicalPrepFactorKeyWidth] using hKey) hMemo hInvWithin
    have hOracle := canonical_prep_terminal_oracle_eq tower trunc hStar u.letterCoord
    have hOracleReindex := (congrArg (canonicalPrepTerminalOracle tower trunc hStar) hAlphaLog).symm.trans hOracle
    have hCost' : terminalFactorTime jStar (Fintype.card u.Alphabet) ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar) + 5 ≤ evalCost := by
      simpa only [hAlpha, hAlphaLog, canonicalPrepOracleTime] using hCost
    have hLegacyReady := prep_region_geometry_ready_mono hFactorReady hCost'
    let typedQ := 2 ^ ((depirLevelBounds J jStar ℓ).alphabetLog * lagrangeWidth jStar)
    let typedμ := summaryLength jStar (Fintype.card u.Alphabet)
    have hAddresses : PrepRegionAddresses W L d typedQ typedμ buf := by
      have he : PrepRegionAddresses W L d q μ buf :=
        prep_region_addresses_of_endpoint (Nat.two_pow_pos _) hQLe (Nat.two_pow_pos _) hμPos hAddress
      simpa only [typedQ, typedμ, hQ, hμ] using he
    have hArrayBelow : buf.arrayBase ≤ L := (Nat.le_add_right _ _).trans hAddresses.array
    have hReady : PrepRegionBoundedGeometryReady canonicalPrepRegionBanks canonicalPrepInverseBank
        W L d typedQ typedμ (header + 1 + (pack W (prepLeafPrefix table slot.val)).length)
        (header + 1) (slot.val * R) evalCost (ℓ + 1) (K * (d * R)) buf (A, factors)
        (prepTerminalFactorOracle layout letter) prepTerminalFactorSlots
        (PrepTerminalFactorRows jStar d masksBase scalarsBase masks ζ) z := by
      exact ⟨hLegacyReady.registers, hLegacyReady.bounds, hLegacyReady.outputBeforeArray,
        hLegacyReady.factorSpec, hLegacyReady.factorInvariant, hInv, hAddresses,
        prep_terminal_factor_oracle_execBounded layout letter hLegacyReady.factorSpec
          (hMaskEnd.trans hArrayBelow) (hSArray.trans hArrayBelow)⟩
    rw [← hOracleReindex] at hReady
    have hTyped : ∃ (tables : Bits (typedQ ^ d) × (Fin d → Bits (2 ^ typedμ * typedQ)))
        (invariant : Data 18 → Prop),
        PrepRegionBoundedGeometryReady canonicalPrepRegionBanks canonicalPrepInverseBank W L d typedQ typedμ
          (header + 1 + (pack W (prepLeafPrefix table slot.val)).length) (header + 1) (slot.val * R) evalCost
          (ℓ + 1) (K * (d * R)) buf tables (canonicalPrepTerminalOracle tower trunc hStar (alphabetBits jStar ℓ))
          prepTerminalFactorSlots invariant z ∧ ∀ i' : Fin R, ∀ k : Fin (2 ^ (typedμ * d)),
            i'.val = k.val → tabulateResult tables k = prepLeafRegion table slot i' := by
      refine ⟨(A, factors), _, hReady, ?_⟩
      intro i' k hk
      have he : k = Fin.cast ((prep_leaf_region_length_eq u).trans (congrArg (2 ^ ·) (Nat.mul_comm _ _))) i' := Fin.ext hk.symm
      rw [he]
      exact prep_leaf_region_eq_terminal_factors cfg hn ht hJ b u hj huServer db slot κ p hSlot ζ
        (certified_stage_terminal_scalar_eq stage p.1) i'
    have hTypedQ : typedQ = q := hQ
    have hTypedμ : typedμ = μ := hμ
    rw [hTypedQ, hTypedμ] at hTyped
    obtain ⟨tables, invariant, hzReady, hzResult⟩ := hTyped
    exact ⟨buf, tables, invariant, hzReady, funext fun i' => hzResult i' i' rfl⟩
  · have hIdle : ExecBounded W L (.op (.copy canonicalPrepRegionValid canonicalPrepRegionValid) : Code Basis.standard 392) y y 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := y) (d := canonicalPrepRegionValid) (s := canonicalPrepRegionValid))
    have hExec := haaBound.seq ((hy.mono_bound hWorkspaceAddress).seq (hIdle.branch_neg (pos := canonicalPrepOccupiedGeometry jStar ℓ) (hv ∘ hyCond.mp)))
    refine ⟨y, hExec.mono ?_, hyCall, ?_, fun h => (hv h).elim⟩
    · change 5 + (decodeTime + (1 + 2)) ≤ decodeTime + (terminalTime + 66)
      omega
    intro _
    refine prep_leaf_table_region_padding cfg hn ht hJ b u hj huServer db slot ?_
    rintro ⟨⟨κ, p⟩, he⟩
    exact hv (hyValid.mpr ⟨κ, p, congrArg Fin.val he⟩)

end DesignPIR.Lib.RTreeTime
