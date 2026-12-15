import DesignPIR.Lib.TreeServers.CanonicalFactorState
import DesignPIR.Lib.TreeServers.CanonicalSelectorProgram
import DesignPIR.Lib.TreeServers.RecursiveSelectorFactors

/-! Prepare a selected genuine factor and retain the data needed by later factors. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient

set_option autoImplicit false

local instance (i : ℕ) : Decidable (canonicalFactorFixedReg i) :=
  inferInstanceAs (Decidable (i ∈ ([3, 4, 5, 6, 13, 15, 16, 20, 26, 28, 29, 30, 32, 33] : List ℕ)))

local instance (i : ℕ) : Decidable (canonicalFactorWriterReg i) :=
  inferInstanceAs (Decidable (i ∈ ([3, 18, 19] : List ℕ)))

private theorem factor_placement_with_prepare {parent : ℕ} (banks : RecursiveSelectorFactorBanks parent)
    (code : Code Basis.standard banks.size) (h : RecursiveSelectorFactorPlacement banks) :
    RecursiveSelectorFactorPlacement { banks with prepare := code } := by
  cases h
  constructor <;> assumption

theorem canonical_selector_factor_placement (jStar d : ℕ) :
    RecursiveSelectorFactorPlacement (canonicalSelectorFactorBanks jStar d) :=
  factor_placement_with_prepare _ _ (recursive_selector_factor_placement (recursiveSelectorProviderSlots 7 d))

private theorem writer_register_of_static {i : Fin 56} (h : canonicalFactorWriterReg i.val) :
    SelectorWriterRegister i := by
  simp [canonicalFactorWriterReg] at h
  rcases h with h | h | h
  · rw [show i = (3 : Fin 56) from Fin.ext h]
    decide
  · rw [show i = (18 : Fin 56) from Fin.ext h]
    decide
  · rw [show i = (19 : Fin 56) from Fin.ext h]
    decide

/-- Version of the factor frame that preserves the initialized registers, fitted stack and identity word. -/
theorem CanonicalFactorState.frame_below {parent : ℕ} {native : RecursiveSelectorProviderSlots 7 parent}
    {words : Fin 7 → ℕ} {memory : ℕ → ℕ}
    {readOnlyEnd j jStar preorder moduli stack stackWords W base stride level N limit : ℕ}
    {ws : SelectorUnitEntryWorkspace} {model x y : Data (recursiveSelectorFactorRegisters 7 parent)}
    (h : CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W
      base stride level N ws model x)
    (hReg : ∀ i, canonicalFactorPersistentReg parent i.val → y.regs i = x.regs i)
    (hMem : ∀ a < limit, y.mem a = x.mem a)
    (hRead : readOnlyEnd ≤ limit) (hStack : stack + stackWords ≤ limit)
    (hIdentity : (canonicalSelectorTermWorkspace base stride level).one < limit) :
    CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W
      base stride level N ws model y :=
  h.frame hReg (fun a ha => hMem a (ha.trans_le hRead))
    (fun _ hk => hMem _ ((Nat.add_lt_add_left hk _).trans_le hStack)) (hMem _ hIdentity)

/-- Row writer state and its address bounds for the active selector. -/
structure CanonicalGenuineFactorBounds (W L j jStar N T geom pair mask outer span out src termSpan : ℕ) :
    Prop where
  word : 0 < W
  parentWidth : lagrangeWidth j ≤ W
  cutoffWidth : lagrangeWidth jStar ≤ W
  field : stageFieldDegree jStar < W
  geometryFit : Fits W (geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar)
  geometryBound : geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L
  pairFit : Fits W (pair + 2 * (lagrangeWidth jStar + lagrangeWidth j))
  pairBound : pair + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ L
  maskFit : Fits W (mask + T * 2 ^ jStar)
  maskBound : mask + T * 2 ^ jStar ≤ L
  outputFit : Fits W (out + maskLength N (2 ^ jStar))
  outputBound : out + maskLength N (2 ^ jStar) ≤ L
  termFit : Fits W (src + maskLength N (2 ^ jStar))
  termBound : src + maskLength N (2 ^ jStar) ≤ L
  countFit : Fits W T
  termStart : outer ≤ src
  termEnd : src + maskLength N (2 ^ jStar) ≤ outer + termSpan
  termBeforeMask : outer + termSpan ≤ mask
  pairBeforeMask : pair + 2 * (lagrangeWidth jStar + lagrangeWidth j) ≤ mask
  maskBeforeOutput : mask + T * 2 ^ jStar ≤ out
  frame : GenuineFactorFrame pair (2 * (lagrangeWidth jStar + lagrangeWidth j))
    mask (T * 2 ^ jStar) outer termSpan outer span

/-- Persistent factor registers initialized by the selected ancestor's stage setup. -/
structure CanonicalGenuineFactorModel {Alphabet : Type} {parent j jStar m N : ℕ}
    {labels : TruncationLabels j jStar} (native : RecursiveSelectorProviderSlots 7 parent)
    (p : TabulationPair Alphabet labels) (letter : Alphabet ≃ Fin (2 ^ m))
    (geom pair mask src : ℕ) (x : Data (recursiveSelectorFactorRegisters 7 parent)) : Prop where
  geometry : x.regs ((recursiveSelectorFactorBanks native).geometry 0) = geom
  count : x.regs ((recursiveSelectorFactorBanks native).geometry 2) = truncationBlocks j jStar
  width : x.regs ((recursiveSelectorFactorBanks native).geometry 3) = lagrangeWidth jStar
  maskedTerms : x.regs ((recursiveSelectorFactorBanks native).emitter 1) = mask
  stride : x.regs (recursiveSelectorFactorBanks native).stride = 2 ^ jStar
  pairs : x.regs ((recursiveSelectorFactorBanks native).completion 0) = pair
  cutoff : x.regs ((recursiveSelectorFactorBanks native).completion 2) = lagrangeWidth jStar
  parentWidth : x.regs ((recursiveSelectorFactorBanks native).completion 3) = lagrangeWidth j
  bits : x.regs ((recursiveSelectorFactorBanks native).completion 4) = m
  sharedMask : x.regs ((recursiveSelectorFactorBanks native).completion 6) =
    recordPositionMask (labels.path p.1).sharedPositions
  shared : x.regs ((recursiveSelectorFactorBanks native).completion 7) =
    (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val
  source : x.regs ((recursiveSelectorFactorBanks native).writer 3) = src
  len : x.regs (recursiveSelectorFactorBanks native).len = maskLength N (2 ^ jStar)
  modulus : x.regs ((recursiveSelectorFactorBanks native).writer 18) = stageModulus jStar
  degree : x.regs ((recursiveSelectorFactorBanks native).writer 19) = stageFieldDegree jStar

set_option maxHeartbeats 2000000 in
open Classical in
/-- Complete the actual terminal word, evaluate its matching terms with the supplied
native unit interpreter, and leave the persistent state available for the next factor. -/
theorem canonical_genuine_factor_execBounded
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e J j jStar m d N W L out base stride preorder moduli component stack stackWords readOnlyEnd
      outer span termSpan pair geom mask unitCost : ℕ}
    {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (hLabels : labels.Valid)
    (S : BlockSummaryFamily Alphabet labels) (layout : BlockSummaryLayout Alphabet jStar)
    (data : TruncationData labels) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (letter : Alphabet ≃ Fin (2 ^ m)) (position : SelectorTarget X e j ≃ Fin N)
    (construction : TruncationConstruction labels) (hValid : construction.Valid) (tower : Legacy.Statements.lem_tower)
    (ws : SelectorUnitEntryWorkspace) (memory : ℕ → ℕ)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 d))
    (ζ : StageField jStar)
    (hζ : data.functional p.1 ν = (stageProjection jStar).comp (LinearMap.mulLeft F2 ζ))
    (hEval : ∀ h, (S p ν).evaluate h σ =
      if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0) :
    let native := recursiveSelectorProviderSlots 7 d
    let banks := canonicalSelectorFactorBanks jStar d
    let level := d + 1
    let answer := (labels.path p.1).terminalAnswerSet ν
    let count := terminalMatchingTermCount jStar answer
    let words := canonicalSelectorHeaderWords J jStar base stride component moduli
    let R := canonicalSelectorFactorRegions base stride level
    let tws := canonicalSelectorTermWorkspace base stride level
    let src := selectorLinearTermCallBase jStar R.rows tws position
    let regions (i : ℕ) := { R with source := mask + i * 2 ^ jStar }
    let termTime := selectorLinearTermCallTime jStar N unitCost + 2
    let ready := CanonicalFactorState native words memory readOnlyEnd j jStar preorder moduli stack stackWords W
      base stride level N ws
    ∀ {model x : Data banks.size},
    CanonicalGenuineFactorModel (N := N) native p letter geom pair mask src model →
    CanonicalGenuineFactorBounds W L j jStar N count geom pair mask outer span out src termSpan →
    ready model x →
    x.regs banks.slots.position = ν.val →
    x.regs banks.slots.letter = (recordCode letter σ).val →
    x.regs banks.slots.row = out →
    m < W → m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W →
    Fits W jStar → Fits W d → Fits W 2 → Fits W (J - jStar) → Fits W (truncationBlocks J jStar) →
    Fits W (selectorScalarAddress base stride J jStar d ν.val) →
    selectorScalarAddress base stride J jStar d ν.val < readOnlyEnd →
    memory (selectorScalarAddress base stride J jStar d ν.val) = stageWord jStar ζ →
    geom + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ readOnlyEnd →
    Block.HoldsList geom ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) memory →
    readOnlyEnd ≤ pair → readOnlyEnd ≤ mask → stack + stackWords ≤ pair → stack + stackWords ≤ mask →
    tws.one < pair → tws.one < mask →
    DisjointWords mask (count * 2 ^ jStar) (terminalSelectorPositionBase geom j jStar ν.val) (lagrangeWidth jStar) →
    DisjointWords (terminalSelectorPositionBase geom j jStar ν.val) (lagrangeWidth jStar)
      pair (2 * (lagrangeWidth jStar + lagrangeWidth j)) →
    readOnlyEnd ≤ out → stack + stackWords ≤ out → tws.one < out →
    (∀ i : Fin count, SelectorLinearTermFactorBounds W L (2 ^ jStar) N (regions i.val)) →
    (∀ i : Fin count, SelectorLinearTermCallLayout W L N (2 ^ jStar) outer termSpan (regions i.val) tws) →
    (∀ z : Fin (lagrangeWidth j) → Alphabet,
      (fun a : (labels.path p.1).sharedPositions => z a) = p.2 →
      z ∘ (labels.path p.1).terminalEmbedding ν = σ →
      let orb := banks.oracle
      let unitReady := CanonicalSelectorUnitReady native words memory readOnlyEnd j jStar ν.val preorder moduli stack stackWords
        (recordCode letter z).val W ws
      (∀ i : Fin count,
        let term := terminalMatchingTermEquiv jStar answer i
        let terms := terminalTermFactorEquiv tower term
        SelectorLinearFactorUnits W L unitCost (regions i.val) (recursiveParentUnitCode orb provider)
          (selectorUnitEntrySlots orb.regs.ordinal) (selectorUnitMask orb.size)
          (fun t => finsetPositionMask (terms t).val)
          (fun t q => maskedSelectorEntryLinear task hD diamond S layout κ p ν σ (terms t).val
            (Pi.single (position.symm q) 1)) unitReady) ∧
      (∀ a b, unitReady a → a.regs = b.regs →
        SelectorLinearTermCallProductFrame tws N (2 ^ jStar) a b → unitReady b)) →
    ∃ y, ExecBounded W L (recursiveGenuineSelectorFactorCode jStar banks provider) x y
        (recursiveGenuineSelectorFactorTime j jStar N count 22 termTime) ∧ ready model y ∧
      BitsAt out y.mem (fun t => cubeCoeff
        (fun q => (TreeTasks.maskedChild task hD diamond hLabels S).selectors q (κ, p) ν σ)
          (((selectorOrdinal position (2 ^ jStar)).symm t).val)) ∧
      ∀ addr, OutsideWords out (maskLength N (2 ^ jStar)) addr → OutsideWords outer span addr →
        y.mem addr = x.mem addr := by
  intro native banks level answer count words R tws src regions termTime ready model x hModel hb hx
    hxPos hxLetter hxRow hLetter hBits hCutoff hd hTwo hDiff hBlocks hScalarFit hScalarBelow hScalar
    hGeometryEnd hGeometry hReadPair hReadMask hStackPair hStackMask hOnePair hOneMask hGeomMask hGeomPair
    hReadOut hStackOut hOneOut hBounds hLayouts hUnits
  let parent := recursiveSelectorRegisters 7 d
  let fixed (a : Data banks.size) := ∀ i, canonicalFactorFixedReg i.val → a.regs i = model.regs i
  let unitReady (z : Fin (lagrangeWidth j) → Alphabet) :=
    CanonicalSelectorUnitReady native words memory readOnlyEnd j jStar ν.val preorder moduli stack stackWords
      (recordCode letter z).val W ws
  let matching (z : Fin (lagrangeWidth j) → Alphabet) :=
    CanonicalMatchingTermReady banks base stride level jStar N mask answer (unitReady z)
  let prepared (origin a : Data banks.size) := ready model origin ∧ fixed a ∧
    ∃ z : Fin (lagrangeWidth j) → Alphabet, (fun q : (labels.path p.1).sharedPositions => z q) = p.2 ∧
      z ∘ (labels.path p.1).terminalEmbedding ν = σ ∧ matching z a
  have place : RecursiveSelectorFactorPlacement banks := canonical_selector_factor_placement jStar d
  have hMaskOut : DisjointWords out (maskLength N (2 ^ jStar)) mask (count * 2 ^ jStar) :=
    .inr hb.maskBeforeOutput
  have hTermOut : DisjointWords out (maskLength N (2 ^ jStar)) outer termSpan :=
    .inr (hb.termBeforeMask.trans ((Nat.le_add_right ..).trans hb.maskBeforeOutput))
  have hFixedTerm (i : Fin banks.size) (hi : canonicalFactorFixedReg i.val) (k : Fin ((banks.oracle.size + 82) + 82)) :
      banks.term k ≠ i := by
    intro h
    have hv : 134 + k.val = i.val := congrArg Fin.val h
    simp [canonicalFactorFixedReg] at hi
    omega
  have hFixedWriter (i : Fin banks.size) (hi : canonicalFactorFixedReg i.val) (k : Fin 56) :
      banks.writer k ≠ i := by
    intro h
    have hv : 78 + k.val = i.val := congrArg Fin.val h
    simp [canonicalFactorFixedReg] at hi
    omega
  have hStrideWriter (i : Fin 56) : banks.writer i ≠ banks.stride := by
    intro h
    have hv : 78 + i.val = 3 := congrArg Fin.val h
    omega
  have hStrideTerm (i : Fin ((banks.oracle.size + 82) + 82)) : banks.term i ≠ banks.stride := by
    intro h
    have hv : 134 + i.val = 3 := congrArg Fin.val h
    omega
  have hUnitOut z (a b : Data (banks.oracle.size + 82)) (ha : unitReady z a)
      (hr : b.regs = a.regs) (hm : FrameWords a b out (maskLength N (2 ^ jStar))) : unitReady z b :=
    ha.of_memory_frame hr (fun addr ha => hm addr (.inl (ha.trans_le hReadOut)))
      (fun k hk => hm _ (.inl ((Nat.add_lt_add_left hk stack).trans_le hStackOut)))
  have hLoopStable (c : Data banks.size) :
      WideSelectorPreparedStable banks.writer out (maskLength N (2 ^ jStar)) (prepared c) := by
    intro a b hm hr ha
    obtain ⟨hc, hfix, z, hz₁, hz₂, hz⟩ := ha
    have hStable := canonical_matching_term_stable (out := out) place tower hStrideWriter hMaskOut
      (.inl hOneOut) (hUnitOut z)
      (show WideSelectorPreparedStable banks.writer out (maskLength N (2 ^ jStar)) fixed from
        fun _ _ _ hr hf i hi => (hr _ (hFixedWriter _ hi)).trans (hf i hi))
    obtain ⟨hb, hfix⟩ := hStable a b hm hr ⟨hz, hfix⟩
    exact ⟨hc, hfix, z, hz₁, hz₂, hb⟩
  have hFinish (c y : Data banks.size) (hy : prepared c y)
      (hr : ∀ k, SelectorWriterRegister k → y.regs (banks.writer k) = c.regs (banks.writer k)) : ready model y := by
    obtain ⟨hc, hfix, z, _, _, hz⟩ := hy
    refine ⟨hfix, ?_, hz.inputs, hz.identity, hz.unit.toFactorUnitState⟩
    intro i hi
    exact (hr i (writer_register_of_static hi)).trans (hc.writer i hi)
  have hCompNe : ∀ i, banks.writer i ≠ recursiveSelectorRecordRegister banks :=
    fun i => place.writer_term i _
  have hOrdNe : ∀ i, banks.writer i ≠ recursiveSelectorEntryOrdinal banks :=
    fun i => place.writer_term i _
  have hRecOrd : recursiveSelectorRecordRegister banks ≠ recursiveSelectorEntryOrdinal banks := by
    intro h
    have hv : (234 : ℕ) = 152 := congrArg Fin.val h
    omega
  have hPosRec : banks.slots.position ≠ recursiveSelectorRecordRegister banks := by
    intro h
    have hv : (0 : ℕ) = 234 := congrArg Fin.val h
    omega
  refine recursive_genuine_selector_factor_execBounded (src := src) task hD diamond hLabels S layout data κ p ν σ
    letter position construction hValid tower banks place provider (ready model) prepared
    hb.word hb.parentWidth hb.cutoffWidth hb.pairFit hb.pairBound hLetter hBits
    hCompNe hOrdNe hRecOrd hPosRec (by constructor <;> exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)
    (fun i h => by have hv : 19 + i.val = 3 := congrArg Fin.val h; omega)
    (by exact of_decide_eq_true rfl) hζ hEval hb.frame hb.geometryFit hb.geometryBound hb.maskFit hb.maskBound hGeomMask hGeomPair
    ?_ hLoopStable hFinish
  obtain ⟨q, hq, hqMem, hqPos, hqLetter, hqRow, hqLen, hqReg⟩ :=
    recursive_selector_factor_prepare_execBounded (W := W) (L := L) native x
  have hqKeep (i : Fin banks.size) (h14 : i.val ≠ 14) (h31 : i.val ≠ 31)
      (h84 : i.val ≠ 84) (h80 : i.val ≠ 80) : q.regs i = x.regs i :=
    hqReg i (fun he => h14 (congrArg Fin.val he)) (fun he => h31 (congrArg Fin.val he))
      (fun he => h84 (congrArg Fin.val he)) (fun he => h80 (congrArg Fin.val he))
  have hqHdr (i : Fin 7) :
      q.regs (banks.oracleRegister (recursiveSelectorOracleGlobal 7 parent i)) = words i := by
    refine (hqKeep _ ?_ ?_ ?_ ?_).trans (hx.unit.oracle.header.registers i)
    all_goals
      change 134 + ((32 + (25 + i.val) + 50) + 5 + 11) ≠ _
      omega
  have hqPos' : q.regs banks.slots.position = ν.val :=
    (hqKeep _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hxPos
  have hqScalar : q.mem (selectorScalarAddress base stride J jStar d ν.val) = stageWord jStar ζ :=
    (congrFun hqMem _).trans ((hx.unit.oracle.header.memory_eq _ hScalarBelow).trans hScalar)
  obtain ⟨a, ha, haScalar, haMem, haReg⟩ := recursive_selector_scalar_execBounded native
    (hqHdr 0) (hqHdr 3) (hqHdr 4) hqPos' hCutoff hd hTwo hDiff hBlocks hScalarFit
    (hScalarBelow.trans_le (hReadPair.trans ((Nat.le_add_right ..).trans hb.pairBound))) hqScalar
  have haKeep (i : Fin banks.size) (hi : i.val < 135 ∨ 143 ≤ i.val) (h90 : i.val ≠ 90) :
      a.regs i = q.regs i := haReg i hi (fun he => h90 (congrArg Fin.val he))
  have haMemX := haMem.trans hqMem
  have haState : ready model a := by
    refine hx.frame (fun i hi => ?_) (fun k _ => congrFun haMemX k)
      (fun k _ => congrFun haMemX (stack + k)) (congrFun haMemX tws.one)
    simp only [canonicalFactorPersistentReg, canonicalFactorFixedReg, List.mem_cons, List.not_mem_nil, or_false] at hi
    exact (haKeep i (by omega) (by omega)).trans (hqKeep i (by omega) (by omega) (by omega) (by omega))
  have hadGeom : Block.HoldsList geom
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) a.mem := by
    refine hGeometry.frame (fun addr _ hAddr => haState.unit.oracle.header.memory_eq addr ?_)
    have hLen := (TreeMain.inverse_decoded_geometry_layout construction hValid p.1 memory hGeometry).2.1
    rw [hLen] at hAddr
    omega
  have haPos : a.regs (banks.geometry 1) = ν.val := (haKeep _ (.inl (by exact of_decide_eq_true rfl)) (by exact of_decide_eq_true rfl)).trans (hqPos.trans hxPos)
  have haLetter : a.regs (banks.completion 5) = (recordCode letter σ).val :=
    (haKeep _ (.inl (by exact of_decide_eq_true rfl)) (by exact of_decide_eq_true rfl)).trans (hqLetter.trans hxLetter)
  have haRow : a.regs (banks.writer 6) = out := (haKeep _ (.inl (by exact of_decide_eq_true rfl)) (by exact of_decide_eq_true rfl)).trans (hqRow.trans hxRow)
  have haLen : a.regs (banks.writer 2) = maskLength N (2 ^ jStar) :=
    (haKeep _ (.inl (by exact of_decide_eq_true rfl)) (by exact of_decide_eq_true rfl)).trans (hqLen.trans ((hx.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.len))
  refine ⟨a, hq.seq ha, haMemX, (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.geometry, haPos,
    (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.count, (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.width,
    (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.maskedTerms, (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.stride,
    (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.pairs, (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.cutoff,
    (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.parentWidth, (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.bits,
    haLetter, (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.sharedMask,
    (haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.shared, hadGeom, ?_⟩
  intro v hv hvCount hvMask hvStride hvWords hvFrame hvReg
  have hvState : ready model v := by
    apply haState.frame_below (limit := mask) _ (fun a ha => hvFrame a (.inl ha)) hReadMask hStackMask hOneMask
    intro i hi
    by_cases he : i = banks.emitter 1
    · subst i
      exact hvMask.trans ((haState.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.maskedTerms).symm
    have hIndex : i.val ≠ 20 := fun h => he (Fin.ext h)
    simp only [canonicalFactorPersistentReg, canonicalFactorFixedReg, List.mem_cons, List.not_mem_nil, or_false] at hi
    apply hvReg
    · intro h
      have he' : i.val = 17 := congrArg Fin.val h
      omega
    · intro h
      have he' : i.val = 18 := congrArg Fin.val h
      omega
    · intro h
      have he' : i.val = 27 := congrArg Fin.val h
      omega
    · intro k h
      have he' : 19 + k.val = i.val := congrArg Fin.val h
      have := k.isLt
      omega
    · intro h
      have he' : i.val = 104 := congrArg Fin.val h
      omega
  let completed := fun b flag =>
    CompletedSelectorInput letter p ν σ banks.completion banks.writer pair v b flag
  have hcState (b c : Data banks.size) (flag : Bool) (hComp : completed b flag)
      (hEntry : RecursiveSelectorFactorEntryAt banks b c) : ready model c := by
    apply hvState.frame_below (limit := pair) _
      (fun a ha => (congrFun hEntry.memory_eq a).trans (hComp.frame a (.inl ha)))
      hReadPair hStackPair hOnePair
    intro i hi
    simp only [canonicalFactorPersistentReg, canonicalFactorFixedReg, List.mem_cons, List.not_mem_nil, or_false] at hi
    apply (hEntry.registers i
      (fun h => by have hv' : i.val = 234 := congrArg Fin.val h; omega)
      (fun h => by have hv' : i.val = 152 := congrArg Fin.val h; omega)).trans
    by_cases hb : 26 ≤ i.val ∧ i.val < 78
    · have hBound : i.val < 34 := by omega
      let k : Fin 8 := ⟨i.val - 26, by omega⟩
      have hi' : banks.completion (k.castAdd 44) = i := Fin.ext (by
        change 26 + (i.val - 26) = i.val
        omega)
      rw [← hi']
      exact hComp.inputs k (place.completion_writer _ _)
    · apply hComp.outside
      · intro h
        have hv' : i.val = 105 := congrArg Fin.val h
        omega
      · intro k h
        have hv' : 26 + k.val = i.val := congrArg Fin.val h
        have := k.isLt
        omega
  have hcWriter (b c : Data banks.size) (flag : Bool) (hComp : completed b flag)
      (hEntry : RecursiveSelectorFactorEntryAt banks b c) (i : Fin 56) (h27 : i ≠ 27) :
      c.regs (banks.writer i) = v.regs (banks.writer i) := by
    have hi : banks.writer i ≠ banks.writer 27 := place.writer.ne h27
    exact (congrArg (fun x : Data 56 => x.regs i) hEntry.writer_eq).trans
      (hComp.outside _ hi (fun k => place.completion_writer k i))
  have hvWriter (i : Fin 56) (hi : i ≠ 26) :
      v.regs (banks.writer i) = a.regs (banks.writer i) :=
    hvReg _ (fun h => place.geometry_writer 4 i h.symm) (fun h => place.geometry_writer 5 i h.symm)
      (fun h => place.completion_writer 1 i h.symm) (fun k => place.emitter_writer k i) (place.writer.ne hi)
  refine ⟨?_, ?_, ?_⟩
  · intro b c flag hComp hEntry
    have hc := hcState b c flag hComp hEntry
    exact ⟨hb.field, hb.outputFit, hb.outputBound, hb.termFit, hb.termBound, hb.countFit, hTermOut,
      hb.termStart, hb.termEnd,
      (hcWriter b c flag hComp hEntry 2 (by exact of_decide_eq_true rfl)).trans ((hvWriter 2 (by exact of_decide_eq_true rfl)).trans haLen),
      (hc.writer 3 (by exact of_decide_eq_true rfl)).trans hModel.source,
      (hcWriter b c flag hComp hEntry 6 (by exact of_decide_eq_true rfl)).trans ((hvWriter 6 (by exact of_decide_eq_true rfl)).trans haRow),
      (hcWriter b c flag hComp hEntry 12 (by exact of_decide_eq_true rfl)).trans ((hvWriter 12 (by exact of_decide_eq_true rfl)).trans haScalar),
      (hc.writer 18 (by exact of_decide_eq_true rfl)).trans hModel.modulus,
      (hc.writer 19 (by exact of_decide_eq_true rfl)).trans hModel.degree,
      (hcWriter b c flag hComp hEntry 26 (by exact of_decide_eq_true rfl)).trans hvCount,
      (congrArg (fun x : Data 56 => x.regs 27) hEntry.writer_eq).trans hComp.flag⟩
  · intro b c hComp hEntry
    have hc := hcState b c true hComp hEntry
    obtain ⟨z, hzRecord, hzShared, hzTerminal⟩ := hComp.extend rfl
    have hcOrdinal : c.regs (recursiveSelectorEntryOrdinal banks) = ν.val := by
      refine hEntry.ordinal_eq.trans ((hComp.outside _ (by exact of_decide_eq_true rfl) (fun i h => ?_)).trans ?_)
      · have hv' : 26 + i.val = 0 := congrArg Fin.val h
        omega
      · exact (hvReg _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)
          (fun i h => by have hv' : 19 + i.val = 0 := congrArg Fin.val h; omega)
          (by exact of_decide_eq_true rfl)).trans ((haKeep _ (.inl (by exact of_decide_eq_true rfl)) (by exact of_decide_eq_true rfl)).trans hqPos')
    have hcUnit : unitReady z (c.comap (recursiveSelectorUnitBank banks)) :=
      hc.unit.with_terminal hcOrdinal (hEntry.record_eq.trans hzRecord.symm)
    have hcMaskWords : Block.HoldsList mask (terminalTermMaskWords jStar answer) c.mem := by
      refine hvWords.frame (fun addr hlo hhi => (congrFun hEntry.memory_eq addr).trans (hComp.frame addr (.inr ?_)))
      exact hb.pairBeforeMask.trans hlo
    have hInstance : matching z c :=
      ⟨hc.inputs, (hc.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.maskedTerms,
        (hc.fixed _ (by exact of_decide_eq_true rfl)).trans hModel.stride, hcMaskWords, hc.identity, hcUnit⟩
    refine ⟨⟨hc, hc.fixed, z, hzShared, hzTerminal, hInstance⟩, ?_⟩
    intro s i hi hPrep hWriter
    obtain ⟨hc, hs, z', hzShared', hzTerminal', hzReady'⟩ := hPrep
    obtain ⟨hCalls, hCallsFrame⟩ := hUnits z' hzShared' hzTerminal'
    have hCallback := canonical_matching_term_callback (cost := unitCost) (span := termSpan)
      place provider hStrideTerm tower answer position (maskedSelectorEntryLinear task hD diamond S layout κ p ν σ)
      c (unitReady z') fixed hb.termBeforeMask hb.maskFit hb.field hCalls hBounds hLayouts hCallsFrame
      (fun _ _ h _ hk i hi => (hk _ (hFixedTerm _ hi)).trans (h i hi))
    obtain ⟨y, hy, hyRow, hyFrame, ⟨hyReady, hyFixed⟩, hyWriter, hyIndex⟩ :=
      hCallback s i hi ⟨hzReady', hs⟩ hWriter
    exact ⟨y, hy, hyRow, hyFrame, ⟨hc, hyFixed, z', hzShared', hzTerminal', hyReady⟩, hyWriter, hyIndex⟩
  · intro b c y hComp hEntry hm hr hw
    have hc := hcState b c false hComp hEntry
    apply hc.frame_below (limit := out) _ (fun a ha => hm a (.inl ha)) hReadOut hStackOut hOneOut
    intro i hi
    by_cases hI : ∃ k : Fin 56, banks.writer k = i
    · obtain ⟨k, rfl⟩ := hI
      have hVal : (banks.writer k).val = 78 + k.val := rfl
      rw [hVal] at hi
      simp only [canonicalFactorPersistentReg, canonicalFactorFixedReg, List.mem_cons, List.not_mem_nil, or_false] at hi
      have hK : k.val = 3 ∨ k.val = 18 ∨ k.val = 19 := by have := k.isLt; omega
      exact hw k (writer_register_of_static (by simpa [canonicalFactorWriterReg] using hK))
    · exact hr i (fun k hk => hI ⟨k, hk⟩)

end DesignPIR.Lib.TreeServers
