import DesignPIR.Lib.TreeServers.CanonicalGenuineFactorLayout
import DesignPIR.Lib.TreeServers.RecursiveSelectorCostBounds

/-! Instantiate the genuine factor's matching-term calls from the exact parent provider. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient TwoServers

set_option autoImplicit false

/-- Retained source blocks used by the genuine factor at any terminal of one ancestor. -/
structure CanonicalActiveSelectorAssets {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (η : Fin labels.count)
    (outer geom preorder moduli : ℕ) (memory : ℕ → ℕ) : Prop where
  geometry : Block.HoldsList geom
    ((decodedPathOfTrace (j - jStar) (construction.label η).val).geometryWords jStar) memory
  geometry_end : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ outer
  preorder_words : Block.HoldsList preorder
    (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords memory
  preorder_end : preorder + nodeWorkspaceWords jStar (j - jStar) ≤ outer
  moduli_words : EntryModuliAt moduli j memory
  moduli_end : moduli + j + 1 ≤ outer

/-- Capacities and runtime word constraints for the current genuine factor. -/
structure CanonicalActiveSelectorBounds (W L J j jStar d m N base stride : ℕ) : Prop where
  width_pos : 0 < W
  parent_width : lagrangeWidth j < W
  cutoff_width : lagrangeWidth jStar ≤ W
  parent_degree : stageFieldDegree j < W
  cutoff_degree : stageFieldDegree jStar < W
  bits : m < W
  record : m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W
  cutoff_fit : Fits W jStar
  depth_fit : Fits W d
  two_fit : Fits W 2
  diff_fit : Fits W (J - jStar)
  blocks_fit : Fits W (truncationBlocks J jStar)
  term_room : CanonicalSelectorTermRoom N jStar stride
  pairs_room : 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ stride
  masks_room : (lagrangeTower jStar).terms.card * 2 ^ jStar ≤ stride
  summary_room : twoSummarySlotWords j ≤ stride
  end_fit : Fits W (canonicalSelectorSlice base stride (d + 1) 12)
  end_below : canonicalSelectorSlice base stride (d + 1) 12 ≤ L

set_option maxHeartbeats 1600000 in
open Classical in
/-- The native child factor invokes its parent's exact row program through the
entry interpreter. All other execution follows from the retained path and scalar. -/
theorem canonical_active_selector_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e J j jStar m d N W L out base stride preorder moduli component pairGeom parentCost : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (letter : Alphabet ≃ Fin (2 ^ m)) (position : SelectorTarget X e j ≃ Fin N)
    (construction : TruncationConstruction labels) (hValid : construction.Valid)
    {ψ : StageField j →ₗ[F2] F2} (hData : construction.MatchesData data ψ) (hLayout : IsSummaryLayout data S layout)
    (tower : Legacy.Statements.lem_tower) (hStar : 1 ≤ jStar) (hStage : jStar ≤ j)
    (memory : ℕ → ℕ)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d))
    (ζ : StageField jStar)
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0)
    (hb : CanonicalActiveSelectorBounds W L J j jStar d m N base stride) :
    let native := recursiveSelectorProviderSlots 7 d
    let banks := canonicalSelectorFactorBanks jStar d
    let level := d + 1
    let A := canonicalSelectorSlice base stride level
    let outer := canonicalSelectorProviderBase base stride
    let words := canonicalSelectorHeaderWords J jStar base stride component moduli
    let stackWords := canonicalSelectorStackWords jStar (j - jStar)
    let ws := canonicalSelectorEntryWorkspace base stride level jStar (j - jStar)
    let R := canonicalSelectorFactorRegions base stride level
    let tws := canonicalSelectorTermWorkspace base stride level
    let src := selectorLinearTermCallBase jStar R.rows tws position
    let count := terminalMatchingTermCount jStar ((labels.path p.1).terminalAnswerSet ν)
    let unitCost := recursiveSelectorUnitTime j jStar 7 parentCost
    let termTime := selectorLinearTermCallTime jStar N unitCost + 2
    let ready := CanonicalFactorState native words memory outer j jStar preorder moduli (A 3) stackWords W
      base stride level N ws
    ∀ {model x : Data banks.size},
    ExactSelectorTableProvider (W := W) (L := L) (cost := parentCost) (base := outer)
      (span := canonicalSelectorProviderSpan stride d) task hD diamond κ position letter native.tableRegs
      provider (SelectorHeaderReady native.global words outer memory) →
    CanonicalGenuineFactorModel (N := N) native p letter pairGeom (A 10) (A 11) src model →
    CanonicalActiveSelectorAssets construction p.1 outer pairGeom preorder moduli memory →
    ready model x →
    x.regs banks.slots.position = ν.val →
    x.regs banks.slots.letter = (recordCode letter σ).val →
    x.regs banks.slots.row = out →
    A 13 ≤ out → Fits W (out + maskLength N (2 ^ jStar)) → out + maskLength N (2 ^ jStar) ≤ L →
    selectorScalarAddress base stride J jStar d ν.val < outer →
    memory (selectorScalarAddress base stride J jStar d ν.val) = stageWord jStar ζ →
    ∃ y, ExecBounded W L (recursiveGenuineSelectorFactorCode jStar banks provider) x y
        (recursiveGenuineSelectorFactorTime j jStar N count 22 termTime) ∧ ready model y ∧
      BitsAt out y.mem (fun t => cubeCoeff
        (fun q => (TreeTasks.maskedChild task hD diamond hLabels S).selectors q (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
      ∀ addr, OutsideWords out (maskLength N (2 ^ jStar)) addr →
        OutsideWords outer ((20 * level + 12) * stride) addr → y.mem addr = x.mem addr := by
  intro native banks level A outer words stackWords ws R tws src count unitCost termTime ready
    model x hProvider hModel assets hx hPos hLetter hRow hOut hOutFit hOutBound hScalarAddr hScalar
  have hTop : jStar + (j - jStar) = j := construction.stage_eq
  have hCount := terminal_matching_term_count_le jStar ((labels.path p.1).terminalAnswerSet ν)
  have hMasks : count * 2 ^ jStar ≤ stride :=
    (Nat.mul_le_mul_right _ hCount).trans hb.masks_room
  have hFit (k : Fin 20) (hk : k ≤ 12) : Fits W (A k) :=
    hb.end_fit.of_le (canonical_selector_slice_mono _ _ _ hk)
  have hBelow (k : Fin 20) (hk : k ≤ 12) : A k ≤ L :=
    (canonical_selector_slice_mono _ _ _ hk).trans hb.end_below
  have hStart (k : Fin 20) : outer ≤ A k := canonical_selector_slice_ge_outer _ _ _ _
  have hA (i k : Fin 20) (h : i ≤ k) : A i ≤ A k := canonical_selector_slice_mono _ _ _ h
  have hEnd : outer + canonicalSelectorProviderSpan stride d = A 0 := by
    simp [outer, A, level, canonicalSelectorProviderBase, canonicalSelectorProviderSpan, canonicalSelectorSlice,
      answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  obtain ⟨hGen, hInterp⟩ := canonical_selector_unit_bounds (oracleBase := outer)
    (oracleWords := canonicalSelectorProviderSpan stride d) (hStar.trans hStage) hStage hb.parent_width
    hb.parent_degree hb.summary_room assets.preorder_end assets.moduli_end le_rfl hEnd.le
    (hFit 4 (by decide)) (hBelow 4 (by decide))
  have hStack : A 3 + stackWords ≤ A 4 := by
    rw [show stackWords = canonicalSelectorStackWords jStar (j - jStar) from rfl, canonical_selector_stack_words_eq]
    exact canonical_selector_slice_end_le (by decide)
      ((twoSummary_stack_le_slot (hStar.trans hStage) hStage).trans hb.summary_room)
  have hOne : tws.one < A 7 :=
    Nat.lt_of_succ_le (canonical_selector_slice_end_le (i := 6) (k := 7) (by decide) hb.term_room.identity)
  have hB := canonical_genuine_factor_bounds position hb.width_pos hb.parent_width.le hb.cutoff_width
    hb.cutoff_degree hb.term_room hb.pairs_room hMasks assets.geometry_end hb.end_fit hb.end_below hOut hOutFit hOutBound
  obtain ⟨hGM, hGP⟩ := canonical_genuine_factor_geometry_disjoint (T := count) ν assets.geometry_end
  have hTerm (i : Fin count) := canonical_selector_linear_term_bounds
    (index := i.val) hb.term_room ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)).trans hMasks)
    hb.end_fit hb.end_below
  have hAssetsLen := (geometryWorkspace_decodedPathOfTrace hValid.1 (construction.label p.1).val
    (construction.label p.1).property).length_words
  have hPathEnd : preorder + (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords.length ≤ outer :=
    hAssetsLen.symm ▸ assets.preorder_end
  have hModEnd : moduli + jStar + (j - jStar) + 1 ≤ outer := by
    rw [Nat.add_assoc moduli, hTop]
    exact assets.moduli_end
  have hModWords : EntryModuliAt moduli (jStar + (j - jStar)) memory := hTop.symm ▸ assets.moduli_words
  have hFitted : ∀ w ∈ (decodedPathOfTrace (j - jStar) (construction.label p.1).val).workspaceWords, Fits W w :=
    entry_decoded_path_words_fit (j - jStar) (construction.label p.1).val
      (hTop.symm ▸ hb.parent_width.le) (hTop.symm ▸ hb.parent_degree.le)
  refine canonical_genuine_factor_execBounded task hD diamond hLabels S layout data κ p ν σ letter position
    construction hValid tower ws memory provider ζ hζ hEval hModel hB hx hPos hLetter hRow hb.bits hb.record
    hb.cutoff_fit hb.depth_fit hb.two_fit hb.diff_fit hb.blocks_fit
    ((hFit 12 le_rfl).of_le (hScalarAddr.le.trans (hStart 12))) hScalarAddr hScalar
    assets.geometry_end assets.geometry (hStart 10) (hStart 11)
    (hStack.trans (hA 4 10 (by decide))) (hStack.trans (hA 4 11 (by decide)))
    (hOne.trans_le (hA 7 10 (by decide))) (hOne.trans_le (hA 7 11 (by decide))) hGM hGP
    ((hStart 13).trans hOut) (hStack.trans ((hA 4 13 (by decide)).trans hOut))
    (hOne.trans_le ((hA 7 13 (by decide)).trans hOut)) (fun i => (hTerm i).1) (fun i => (hTerm i).2) ?_
  intro z hShared hTerminal
  refine ⟨?_, ?_⟩
  · intro i
    let term := terminalMatchingTermEquiv jStar ((labels.path p.1).terminalAnswerSet ν) i
    have hi := canonical_recursive_selector_units (stack := A 3) (stackWords := stackWords) task hD diamond S layout κ p ν σ z letter
      hShared hTerminal position hValid hData hLayout tower hStar term
      (canonicalSelectorTermRegions base stride level jStar i.val) native provider words memory hProvider hGen
    have hWs : SelectorUnitEntryWorkspace.forPath j jStar (A 0) (A 1) (A 2) stride = ws := by
      simp only [ws, canonicalSelectorEntryWorkspace, hTop, A]
    have hResult := hi (hWs.symm ▸ hInterp) (hTop.symm ▸ hb.parent_degree)
      (fun k => canonical_selector_stream_fits construction p.1 ν _ (hStar.trans hStage) hStage hb.summary_room)
      hFitted assets.preorder_words hModWords hPathEnd hModEnd le_rfl (hStart 3)
      (hStart 0) (hStart 1) (hStart 2)
      (max_le (hStart 4) hStack) (max_le (hStart 5) (hStack.trans (hA 4 5 (by decide))))
    rw [hWs] at hResult
    exact hResult
  · intro a b ha hr hm
    refine ha.of_memory_frame hr.symm (fun k hk => hm k ?_ ?_ ?_) (fun k hk => hm (A 3 + k) ?_ ?_ ?_)
    · exact .inl (hk.trans_le (hStart 7))
    · exact .inl (hk.trans_le (hStart 8))
    · exact .inl (hk.trans_le (hStart 9))
    · exact .inl (((Nat.add_lt_add_left hk _).trans_le hStack).trans_le (hA 4 7 (by decide)))
    · exact .inl (((Nat.add_lt_add_left hk _).trans_le hStack).trans_le (hA 4 8 (by decide)))
    · exact .inl (((Nat.add_lt_add_left hk _).trans_le hStack).trans_le (hA 4 9 (by decide)))

end DesignPIR.Lib.TreeServers
