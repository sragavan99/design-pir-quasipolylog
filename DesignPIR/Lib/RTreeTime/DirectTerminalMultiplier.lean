import DesignPIR.Lib.TreeServers.DirectLeafProbeSetup

/-! Fill the direct scanner's terminal multiplier row using a word-sized descendant preorder. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit TreeBuild TreeServers TreeMain Summaries SummariesAlt TwoServers Tables
open private direct_leaf_terminal_args_execBounded direct_leaf_terminal_end_le
  from DesignPIR.Lib.TreeServers.DirectLeafProbeSetup

/-- Only the selected stage's width is needed by the multiplier. The descendant preorder and
moduli are read directly, and the scalar row and arithmetic workspace are the only writes. -/
theorem direct_leaf_narrow_multiplier_execBounded {n J jStar level j W L H : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hj : 1 ≤ jStar}
    (u : TaskAt n J jStar level j) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    {x : Data 89}
    (hPre : let st := certifiedStage trunc hj h
      Block.HoldsList (prepComponentCandidateBase H J jStar (level + 1) level + 1)
        (decodedPathOfTrace (j - jStar) (st.trace.label p.1).val).workspaceWords x.mem)
    (hCandidate : x.regs 64 = prepComponentCandidateBase H J jStar (level + 1) level)
    (hMod : x.regs 14 = prepComponentModuliBase H J jStar (level + 1))
    (hOut : x.regs 68 = prepComponentScalarBase H J jStar (level + 1))
    (hOne : x.regs 70 = 1) (hJ : x.regs 71 = J)
    (hModMem : DegreeModuliAt (prepComponentModuliBase H J jStar (level + 1)) (stageFieldDegree J) x.mem)
    (hW : 0 < W) (hJFit : Fits W J) (hField : stageFieldDegree J < W) (hWidth : lagrangeWidth j ≤ W)
    (hFit : Fits W L) (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ L) :
    let out := prepComponentScalarBase H J jStar (level + 1)
    ∃ y, ExecBounded W L (directLeafTerminalMultiplierCode jStar level) x y
        (30 + terminalWeightArrayBudget jStar (j - jStar)) ∧
      (∀ ν : Fin (truncationBlocks j jStar), y.mem (out + ν.val) =
        stageWord jStar (certifiedStageTerminalScalar (certifiedStage trunc hj h) p.1 ν)) ∧
      ∀ addr, OutsideWords out (truncationBlocks j jStar + terminalMultiplierScratchWords j) addr →
        y.mem addr = x.mem addr := by
  dsimp only
  let st := certifiedStage trunc hj h
  let out := prepComponentScalarBase H J jStar (level + 1)
  let buf := prepComponentModuliBase H J jStar (level + 1)
  let root := prepComponentCandidateBase H J jStar (level + 1) level + 1
  let d := truncationBlocks j jStar
  have hJTop : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  have hTop : jStar + (j - jStar) = j := Nat.add_sub_of_le h.le
  have hLevel : (level + 1) * jStar ≤ J := by
    rw [Nat.add_mul, Nat.one_mul]
    have he := u.stage_eq
    omega
  have hD : d ≤ truncationBlocks J jStar := Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hJTop _)
  have hDegree : stageFieldDegree j ≤ stageFieldDegree J := by unfold stageFieldDegree; omega
  have hBefore : buf + stageFieldDegree j < out := by
    unfold out prepComponentScalarBase
    omega
  have hRootBound : root + nodeWorkspaceWords jStar (j - jStar) ≤ buf :=
    (canonical_prep_path_ends_before_moduli (H := H) (Fin.last level) hJTop h.le).1
  have hEnd : out + d + terminalMultiplierScratchWords j ≤ L :=
    (direct_leaf_terminal_end_le hJTop).trans hWork
  have hPreFit : Fits W (d * (14 + 5 * jStar)) := by
    have hMul : d * (14 + 5 * jStar) ≤ prepComponentPreorderWords J jStar := by
      unfold prepComponentPreorderWords
      rw [Nat.mul_comm (14 + 5 * J)]
      exact Nat.mul_le_mul hD (by omega)
    have hBuf : prepComponentPreorderWords J jStar ≤ buf := by
      change prepComponentPreorderWords J jStar ≤
        prepComponentPathBase H (level + 1) + (level + 1) * prepComponentPathStride J jStar
      have hStride : prepComponentPreorderWords J jStar ≤ prepComponentPathStride J jStar := by
        unfold prepComponentPathStride
        omega
      exact (hStride.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos level))).trans (Nat.le_add_left ..)
    exact hFit.of_le (by omega)
  obtain ⟨a, ha, haRoot, haSpan, haDepth, haCount, haOut, haScratch, haMod, haMem⟩ :=
    direct_leaf_terminal_args_execBounded hLevel hCandidate hOut hOne hJ hJFit
      (hFit.of_le (by change root ≤ L; omega))
      (by rw [← u.stage_eq]; exact hPreFit)
      (by rw [← u.stage_eq]; exact hFit.of_le (by omega))
  have haRoot' : a.regs 64 = root := haRoot
  have haSpan' : a.regs 65 = nodeWorkspaceWords jStar (j - jStar) := by rwa [← u.stage_eq] at haSpan
  have haDepth' : a.regs 66 = j - jStar := by rwa [← u.stage_eq] at haDepth
  have haCount' : a.regs 67 = 2 ^ (j - jStar) := by rwa [← u.stage_eq] at haCount
  have haScratch' : a.regs 69 = out + d := by rwa [← u.stage_eq] at haScratch
  have haMod' : a.regs 14 = buf := haMod.trans hMod
  have haModMem : DegreeModuliAt (a.regs 14) (stageFieldDegree (jStar + (j - jStar))) a.mem := by
    rw [haMod', hTop, haMem]
    exact fun k hk hk' => hModMem k hk (hk'.trans hDegree)
  obtain ⟨y, hy, hyScalars, hyMem⟩ := bounded_terminal_multiplier_code_execBounded
    (L := L) (x := a) st.trace_valid.1 st.trace_nodes (st.trace.label p.1).val (st.trace.label p.1).property hW
    (hTop.symm ▸ hDegree.trans_lt hField) (hTop.symm ▸ hWidth)
    haRoot' haSpan' haDepth' haCount' haOut haScratch'
    (by rw [haMod', hTop]; exact hFit.of_le (by omega))
    (by rwa [haMod', hTop]) haModMem (by omega) le_rfl
    (by rw [hTop]; exact hFit.of_le hEnd) (by rwa [hTop])
    (haMem.symm ▸ hPre)
  refine ⟨y, (ha.seq hy).mono (by omega), hyScalars, ?_⟩
  intro addr hAddr
  rcases hAddr with hLo | hHi
  · exact (hyMem addr (Or.inl hLo) (Or.inl (by omega))).trans (congrFun haMem addr)
  · exact (hyMem addr (Or.inr (by omega)) (Or.inr (by rw [hTop]; omega))).trans (congrFun haMem addr)

/-- The decoder's geometry row begins with the answer mask for each terminal factor. -/
theorem direct_leaf_terminal_masks_of_geometry {n J jStar level j H : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hj : 1 ≤ jStar}
    (u : TaskAt n J jStar level j) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    {mem : ℕ → ℕ}
    (hGeom : let st := certifiedStage trunc hj h
      Block.HoldsList (prepComponentGeometryBase H J jStar (level + 1) level)
        ((decodedPathOfTrace (j - jStar) (st.trace.label p.1).val).geometryWords jStar) mem) :
    ∀ ν : Fin (truncationBlocks j jStar),
      mem (prepComponentGeometryBase H J jStar (level + 1) level + ν.val) =
        terminalAnswerMask ((((configuration tower trunc hj).stage j h).labels.path p.1).terminalAnswerSet ν) := by
  let st := certifiedStage trunc hj h
  exact prep_terminal_mask_of_geometry p.1
    ((decodedPathOfLabel_geometry st.trace st.trace_valid p.1).2.2 ▸ hGeom)

end DesignPIR.Lib.RTreeTime
