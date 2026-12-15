import DesignPIR.Lib.TreeServers.DirectLeafProbeSetup
import DesignPIR.Lib.TreeServers.LeafPreparationPrefix

/-! Normalize the accepted TREE component once before the recursive selector calls. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM SummariesAlt Tables TreeBuild TreeMain

/-- Fill the descriptor block from the already decoded component and geometry rows. -/
def sharedDescriptorNormalizeCode {r : ℕ} (banks : LeafPreparationBanks r) (count : ℕ) :
    Code Basis.standard r :=
  (directLeafNormalizeCode count).rename (leafPreparationDecoderBank banks)

/-- Allowance for the argument copies and descriptor loop. -/
def sharedDescriptorNormalizeTime (count : ℕ) : ℕ :=
  4 + normalizeComponentPathsTime count

/-- Normalize an occupied component in the shared decoder bank. The recursive
selector gets its exact inverse descriptors, and both modulus tables, the raw
rows, and the memory below scratch remain available to the continuation. -/
theorem shared_descriptor_normalize_execBounded {r W L H J jStar count slot span : ℕ}
    (banks : LeafPreparationBanks r)
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {origin x : Data r}
    (hp : LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
      H J jStar count slot span trunc hStar origin x)
    (hv : x.regs (leafPreparationValidityReg banks) = 1)
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar count ≤ L)
    (hStageTable : prepComponentModuliBase H J jStar count ≤ H + span) :
    ∃ y, ExecBounded W L (sharedDescriptorNormalizeCode banks count) x y
        (sharedDescriptorNormalizeTime count) ∧
      LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        H J jStar count slot span trunc hStar origin y ∧
      y.regs (leafPreparationValidityReg banks) = 1 ∧
      PrepComponentResult H J jStar count slot trunc hStar
        (origin.comap (leafPreparationDecoderBank banks)) (y.comap (leafPreparationDecoderBank banks)) ∧
      FrameWords x y (prepComponentDescriptorBase H count) (6 * count) ∧
      ∀ reg, (∀ k : Fin 144, k.val < 15 → leafPreparationDecoderBank banks k ≠ reg) →
        y.regs reg = x.regs reg := by
  classical
  let decoder := leafPreparationDecoderBank banks
  have hInjective : decoder.Injective := banks.workInjective.comp (Fin.castAdd_injective 144 22)
  obtain ⟨y, hy, ⟨hyRows, hyDecoder, hyMem⟩, hyRegs⟩ := execBounded_rename_post
    (x := x) hInjective (direct_leaf_normalize_execBounded hp.ancestors hv hFit hBound)
  have hValid : y.regs (leafPreparationValidityReg banks) = 1 :=
    (hyDecoder 94 (by decide)).trans hv
  have hOutside (reg : Fin r) (hReg : ∀ k : Fin 144, k.val < 15 → decoder k ≠ reg) :
      y.regs reg = x.regs reg := by
    by_cases hr : ∃ k, decoder k = reg
    · obtain ⟨k, rfl⟩ := hr
      exact hyDecoder k (Nat.le_of_not_gt (fun hk => hReg k hk rfl))
    · exact hyRegs reg (fun k hk => hr ⟨k, hk⟩)
  have hHeaderRegs (k : Fin 7) :
      y.regs (leafPreparationHeaderBank banks k) = x.regs (leafPreparationHeaderBank banks k) := by
    apply hyRegs
    intro i he
    have h := congrArg Fin.val (banks.workInjective he)
    change i.val = 144 + k.val at h
    omega
  have hPath : prepComponentPathBase H count ≤ prepComponentModuliBase H J jStar count :=
    Nat.le_add_right ..
  have hDescEnd : prepComponentDescriptorBase H count + 6 * count = prepComponentPathBase H count := by
    unfold prepComponentDescriptorBase prepComponentPathBase
    omega
  have hBefore (a : ℕ) (ha : a < prepComponentDescriptorBase H count) : y.mem a = x.mem a :=
    hyMem a (Or.inl ha)
  have hAfter (a : ℕ) (ha : prepComponentPathBase H count ≤ a) : y.mem a = x.mem a :=
    hyMem a (Or.inr (hDescEnd ▸ ha))
  have hA := hp.ancestors
  obtain ⟨h128, h129, h130, h131, h132, h133, h134, h136, h137, h138, h139, h140, h141⟩ := hA.layout
  have hLayout : PrepComponentLayoutRegisters H J jStar count slot (y.comap decoder) :=
    ⟨(hyDecoder _ (by decide)).trans h128, (hyDecoder _ (by decide)).trans h129,
      (hyDecoder _ (by decide)).trans h130, (hyDecoder _ (by decide)).trans h131,
      (hyDecoder _ (by decide)).trans h132, (hyDecoder _ (by decide)).trans h133,
      (hyDecoder _ (by decide)).trans h134, (hyDecoder _ (by decide)).trans h136,
      (hyDecoder _ (by decide)).trans h137, (hyDecoder _ (by decide)).trans h138,
      (hyDecoder _ (by decide)).trans h139, (hyDecoder _ (by decide)).trans h140,
      (hyDecoder _ (by decide)).trans h141⟩
  have hPrefix (a : ℕ) (ha : a < H) : y.mem a = origin.mem a :=
    (hBefore a (ha.trans_le (Nat.le_add_right ..))).trans (hA.preservedPrefix a ha)
  have hAncestors : PrepComponentAncestorsResult H J jStar count slot count trunc hStar
      (origin.comap decoder) (y.comap decoder) := by
    refine ⟨hLayout, ?_, fun i _ _ => hyRows.retained i, ?_, hPrefix⟩
    · rw [hyDecoder 94 (by decide)]
      exact hA.valid
    · intro i field
      have hi := Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt i.isLt)
      have hf := field.isLt
      exact (hBefore _ (by unfold prepComponentDescriptorBase; omega)).trans (hA.component i field)
  have hHeader := hp.header
  have hPrepared : LeafPreparedComponent decoder (leafPreparationHeaderBank banks)
      H J jStar count slot span trunc hStar origin y := by
    refine ⟨hAncestors, ⟨(hHeaderRegs 0).trans hHeader.initialStage,
      (hHeaderRegs 2).trans hHeader.degree, (hHeaderRegs 3).trans hHeader.scratchBase,
      (hHeaderRegs 4).trans hHeader.sliceWidth, (hHeaderRegs 5).trans hHeader.componentBase,
      (hHeaderRegs 6).trans hHeader.stageModuliBase⟩, ?_⟩
    intro _
    obtain ⟨hCutoff, hDegree, hStage⟩ := hp.modulus hv
    refine ⟨(hHeaderRegs 1).trans hCutoff, ?_, ?_⟩
    · intro m hm hmJ
      exact (hAfter _ (hPath.trans (Nat.le_add_right ..))).trans (hDegree m hm hmJ)
    · intro j hj
      exact (hAfter _ (hPath.trans (hStageTable.trans (Nat.le_add_right ..)))).trans (hStage j hj)
  have hNormalized : PrepComponentResult H J jStar count slot trunc hStar
      (origin.comap decoder) (y.comap decoder) := by
    refine ⟨hLayout, ⟨fun h i => hAncestors.valid.mp h i i.isLt, fun _ => hValid⟩, ?_, hPrefix⟩
    intro i _ n j u tower hStage p hDigit
    obtain ⟨hPre, hGeom, _⟩ := (hyRows.retained i).occupied u tower hStage p hDigit
    have hDescriptor := hyRows.descriptor i u tower hStage p hDigit
    have hPosition : directLeafPositionBase H J jStar count i.val =
        prepComponentGeometryBase H J jStar count i.val + truncationBlocks j jStar :=
      congrArg (fun t => prepComponentGeometryBase H J jStar count i.val + truncationBlocks t jStar) u.stage_eq.symm
    rw [hPosition] at hDescriptor
    exact ⟨hPre, hGeom, hDescriptor⟩
  exact ⟨y, hy, hPrepared, hValid, hNormalized, hyMem, hOutside⟩

end DesignPIR.Lib.TreeServers
