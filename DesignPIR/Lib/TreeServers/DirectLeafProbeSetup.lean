import DesignPIR.Lib.TreeServers.BoundedTerminalMultiplier
import DesignPIR.Lib.TreeServers.DirectLeafScalarBounds

/-! Prepare the read-only arguments of a direct leaf probe from retained component rows. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeMain Summaries SummariesAlt TwoServers Tables

/-- The position words follow the terminal answer masks in each retained geometry row. -/
def directLeafPositionBase (H J jStar count index : ℕ) : ℕ :=
  prepComponentGeometryBase H J jStar count index + truncationBlocks (J - index * jStar) jStar

/-- Accepted component rows with their contiguous normalized descriptors. -/
structure DirectLeafNormalizedRows (H J jStar count slot : ℕ) (trunc : Legacy.Statements.prop_truncation)
    (hj : 1 ≤ jStar) (mem : ℕ → ℕ) : Prop where
  retained : ∀ i : Fin count, PrepComponentRowAt H J jStar count slot i trunc hj mem
  descriptor : ∀ (i : Fin count) {n j : ℕ} (u : TaskAt n J jStar i.val j)
    (tower : Legacy.Statements.lem_tower) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels),
    ((configuration tower trunc hj).pairCoord h u.letterCoord p).val = componentPairDigit J jStar count slot i →
    Block.HoldsList (prepComponentDescriptorBase H count + 6 * i.val)
      (normalizedRecordDescriptor u.letterCoord p (directLeafPositionBase H J jStar count i.val)).words mem

private abbrev directDescriptorBank : Fin 15 → Fin 144 := Fin.castAdd 129
private abbrev directDescriptorSource : Fin 3 → Fin 144 := ![128, 138, 139]
private abbrev directDescriptorDest : Fin 3 → Fin 144 := ![2, 13, 14]

/-- Normalize accepted rows in the ancestor decoder's low registers. -/
def directLeafNormalizeCode (count : ℕ) : Code Basis.standard 144 :=
  .seq (copyBank directDescriptorSource directDescriptorDest 131)
    ((normalizeComponentPathsCode count).rename directDescriptorBank)

private theorem direct_component_header_holds (mem : ℕ → ℕ) (base : ℕ) :
    Block.HoldsList base (prepComponentHeaderAt mem base).words mem := by
  change ∀ i : Fin 5, mem (base + i.val) = (prepComponentHeaderAt mem base).words[i.val]
  intro i
  fin_cases i <;> rfl

private theorem direct_component_header_eq {mem : ℕ → ℕ} {base : ℕ} {row : DescriptorGeometry}
    (h : Block.HoldsList base row.words mem) : prepComponentHeaderAt mem base = row := by
  obtain ⟨valid, mask, width, positions, count⟩ := row
  simp only [prepComponentHeaderAt, DescriptorGeometry.mk.injEq]
  refine ⟨h.get 0 (by simp [DescriptorGeometry.words]), h.get 1 (by simp [DescriptorGeometry.words]),
    h.get 2 (by simp [DescriptorGeometry.words]), h.get 3 (by simp [DescriptorGeometry.words]),
    h.get 4 (by simp [DescriptorGeometry.words])⟩

private theorem direct_descriptor_end_eq (H count : ℕ) :
    prepComponentDescriptorBase H count + 6 * count = prepComponentPathBase H count := by
  unfold prepComponentDescriptorBase prepComponentPathBase
  omega

/-- The normalizer writes only the reserved descriptor block. The preorders,
position words, immutable input and the decoder's high registers stay available. -/
theorem direct_leaf_normalize_execBounded {W L H J jStar count slot : ℕ}
    {trunc : Legacy.Statements.prop_truncation} {hj : 1 ≤ jStar} {origin x : Data 144}
    (h : PrepComponentAncestorsResult H J jStar count slot count trunc hj origin x)
    (hv : x.regs 94 = 1) (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar count ≤ L) :
    ∃ y, ExecBounded W L (directLeafNormalizeCode count) x y (4 + normalizeComponentPathsTime count) ∧
      DirectLeafNormalizedRows H J jStar count slot trunc hj y.mem ∧
      (∀ i : Fin 144, 15 ≤ i.val → y.regs i = x.regs i) ∧
      ∀ a, OutsideWords (prepComponentDescriptorBase H count) (6 * count) a → y.mem a = x.mem a := by
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    directDescriptorSource directDescriptorDest 131 (by decide) (by decide) W L x
  have haBase : a.regs 2 = H := (haCopy 0).trans h.layout.base
  have haHeader : a.regs 13 = prepComponentHeaderBase H count := (haCopy 1).trans h.layout.headerBase
  have haDesc : a.regs 14 = prepComponentDescriptorBase H count := (haCopy 2).trans h.layout.descriptorBase
  have hPath : prepComponentPathBase H count ≤ L :=
    (Nat.le_add_right ..).trans hBound
  have hBuffers : ComponentPathBuffers W L count (a.regs 2) (a.regs 13) (a.regs 14) := by
    rw [haBase, haHeader, haDesc]
    unfold prepComponentPathBase at hPath
    unfold prepComponentHeaderBase prepComponentDescriptorBase
    exact ⟨hFit.of_le (by omega), hFit.of_le (by omega), hFit.of_le (by omega),
      by omega, by omega, by omega, Or.inl rfl.le, Or.inl (by omega), Or.inl (by omega)⟩
  let components (i : Fin count) := componentRow J jStar i.val (componentPairDigit J jStar count slot i)
  let headers (i : Fin count) := prepComponentHeaderAt a.mem (prepComponentHeaderBase H count + 5 * i.val)
  have hComponent (i : Fin count) (tag : Fin 6) :
      a.mem (a.regs 2 + 6 * i.val + tag.val) = components i tag := by
    rw [haMem, haBase]
    exact h.component i tag
  have hHeader (i : Fin count) : Block.HoldsList (a.regs 13 + 5 * i.val) (headers i).words a.mem := by
    rw [haHeader]
    exact direct_component_header_holds a.mem (prepComponentHeaderBase H count + 5 * i.val)
  have hValid (i : Fin count) : (headers i).valid = 1 := by
    change a.mem (prepComponentHeaderBase H count + 5 * i.val) = 1
    rw [haMem]
    exact (h.rows i i.isLt hv).header
  obtain ⟨y, hy, ⟨_, _, _, hyRows, hyMem⟩, hyFrame⟩ := execBounded_rename_post
    (x := a) (Fin.castAdd_injective 15 129)
    (normalize_component_paths_execBounded (x := a.comap directDescriptorBank)
      components headers hBuffers hComponent hHeader hValid)
  have hMem (addr : ℕ) (hAddr : OutsideWords (prepComponentDescriptorBase H count) (6 * count) addr) :
      y.mem addr = x.mem addr := by
    exact (hyMem addr (haDesc.symm ▸ hAddr)).trans (congrFun haMem addr)
  refine ⟨y, ha.seq hy, ⟨?_, ?_⟩, ?_, hMem⟩
  · intro i
    have hRow := h.rows i i.isLt hv
    have hHeaderEnd : prepComponentHeaderBase H count + 5 * i.val + 5 ≤ prepComponentDescriptorBase H count := by
      have hi := i.isLt
      unfold prepComponentHeaderBase prepComponentDescriptorBase
      omega
    refine ⟨(hMem _ (Or.inl (by omega))).trans hRow.header, ?_⟩
    intro n j u tower hStage p hDigit
    obtain ⟨hPre, hGeo, hHead⟩ := hRow.occupied u tower hStage p hDigit
    refine ⟨hPre.frame ?_, hGeo.frame ?_, hHead.frame ?_⟩
    · intro addr hLow _
      apply hMem addr
      right
      rw [direct_descriptor_end_eq]
      unfold prepComponentCandidateBase at hLow
      omega
    · intro addr hLow _
      apply hMem addr
      right
      rw [direct_descriptor_end_eq]
      unfold prepComponentGeometryBase prepComponentStackBase prepComponentCandidateBase at hLow
      omega
    · intro addr _ hEnd
      apply hMem addr
      left
      change addr < prepComponentHeaderBase H count + 5 * i.val + 5 at hEnd
      exact hEnd.trans_le hHeaderEnd
  · intro i n j u tower hStage p hDigit
    let stage := certifiedStage trunc hj hStage
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    let base := prepComponentGeometryBase H J jStar count i.val
    obtain ⟨_, _, hOldHeader⟩ := (h.rows i i.isLt hv).occupied u tower hStage p hDigit
    have hEqHeader : headers i = componentGeometryHeader jStar (j - jStar) base path.sharedMask := by
      apply direct_component_header_eq
      rwa [haMem]
    have hEq : descriptorWords (components i) (headers i) =
        (normalizedRecordDescriptor u.letterCoord p (directLeafPositionBase H J jStar count i.val)).words := by
      rw [hEqHeader]
      unfold components directLeafPositionBase
      rw [← hDigit, ← u.stage_eq]
      exact component_geometry_header_canonical u tower trunc hj hStage p base
    exact hEq ▸ (haDesc ▸ hyRows i)
  · intro k hk
    apply (hyFrame k ?_).trans (haFrame k ?_)
    · intro i he
      have hij := congrArg Fin.val he
      change i.val = k.val at hij
      omega
    · intro i he
      have hi : (directDescriptorDest i).val < 15 := (by decide : ∀ i, (directDescriptorDest i).val < 15) i
      rw [he] at hi
      omega

private theorem direct_leaf_row_fitted {W L H J jStar count slot : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation}
    {hj : 1 ≤ jStar} {mem : ℕ → ℕ} (rows : DirectLeafNormalizedRows H J jStar count slot trunc hj mem)
    (i : Fin count) {n j : ℕ} (u : TaskAt n J jStar i.val j) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    (hDigit : ((configuration tower trunc hj).pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar count slot i)
    (hWord : alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar) ≤ W)
    (hLetter : Fits W (2 ^ alphabetBits jStar i.val))
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar count ≤ L) :
    FittedRecordDescriptor W L (normalizedRecordDescriptor u.letterCoord p
      (directLeafPositionBase H J jStar count i.val)) (flatTerminalPositions p.1) mem := by
  let st := certifiedStage trunc hj h
  let base := prepComponentGeometryBase H J jStar count i.val
  have hjTop : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  have hEnd : base + emitPathGeometryWords jStar (j - jStar) ≤ L := by
    have hR := prep_component_terminal_geometry_end (H := H) i hjTop h.le
    dsimp only at hR
    simpa only [emitPathGeometryWords, truncationBlocks, Nat.add_assoc] using hR.trans hBound
  obtain ⟨_, hGeom, _⟩ := (rows.retained i).occupied u tower h p hDigit
  have hPos : 0 < (depirLevelBounds J jStar i.val).alphabetLog := by
    rw [alphabet_bits_eq, alphabetBits]
    exact Nat.pow_pos (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
  have hf := fitted_record_descriptor_of_decoded_geometry st.trace st.trace_valid p u.letterCoord
    h.le hPos (by rwa [alphabet_bits_eq, u.stage_eq]) (by rwa [alphabet_bits_eq])
    (hFit.of_le hEnd) hEnd hGeom
  have hb : directLeafPositionBase H J jStar count i.val = base + truncationBlocks j jStar :=
    congrArg (fun k => base + truncationBlocks k jStar) u.stage_eq.symm
  rw [hb]
  exact hf

private theorem canonical_forward_stream_of_exact_rows {n J jStar level j W L descBase : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u)
    (κ : u.I) (bases mem : ℕ → ℕ)
    (hRows : ∀ (i : Fin level) {j'} (v : TaskAt n J jStar i.val j') (h : jStar < j')
      (p : TabulationPair v.Alphabet (cfg.stage j' h).labels),
      CanonicalTaskAncestry cfg v →
      componentPairDigit J jStar level (u.componentCoord κ).val i = (cfg.pairCoord h v.letterCoord p).val →
      let d := normalizedRecordDescriptor (pathLetterCoord v.path) p (bases i.val)
      Block.HoldsList (descBase + 6 * i.val) d.words mem ∧
      Fits W (descBase + 6 * (i.val + 1)) ∧ descBase + 6 * (i.val + 1) ≤ L ∧
      FittedRecordDescriptor W L d (flatTerminalPositions p.1) mem) :
    ForwardRecordStream W L descBase mem (canonicalForwardSteps u.path κ bases) := by
  induction hu with
  | root =>
    intro i
    exact i.elim0
  | @child J level j u h hu ih =>
    let steps := canonicalForwardSteps u.path κ.1 bases
    let final : ForwardRecordStep := ⟨normalizedRecordDescriptor (pathLetterCoord u.path) κ.2 (bases steps.length),
      flatTerminalPositions κ.2.1⟩
    have hLen : steps.length = level := canonical_forward_steps_length hu κ.1 bases
    have hEarlier : ForwardRecordStream W L descBase mem steps := by
      apply ih κ.1
      intro i j' v h' p hv hd
      exact hRows i.castSucc v h' p hv ((componentPairDigit_used_parent u cfg h κ.1 κ.2 i).trans hd)
    change ForwardRecordStream W L descBase mem (steps ++ [final])
    intro i
    by_cases hi : i.val < steps.length
    · simpa only [List.getElem_append_left hi] using hEarlier ⟨i.val, hi⟩
    · have hiEq : i.val = steps.length := by
        have hAppend : (steps ++ [final]).length = steps.length + 1 := by simp
        have hBound := i.isLt.trans_le hAppend.le
        omega
      have hf : (steps ++ [final])[i.val] = final := by
        rw [List.getElem_append_right (Nat.le_of_not_gt hi)]
        have hz : i.val - steps.length = 0 := by omega
        simp only [hz]
        rfl
      have hFinal := hRows (Fin.last level) u h κ.2 hu (componentPairDigit_used_last u cfg h κ.1 κ.2)
      dsimp only
      rw [hf]
      simpa only [final, hLen, hiEq, Fin.val_last] using hFinal

/-- Interpret the prepared descriptors as the canonical forward stream and the
terminal record descriptor for the occupied slot. -/
theorem direct_leaf_path_of_normalized_rows {n J jStar level j W L H slot : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation}
    {hj : 1 ≤ jStar} {mem : ℕ → ℕ}
    (rows : DirectLeafNormalizedRows H J jStar (level + 1) slot trunc hj mem)
    (u : TaskAt n J jStar level j) (hu : CanonicalTaskAncestry (configuration tower trunc hj) u)
    (h : jStar < j) (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    (hSlot : slot = (u.childComponentCoord (configuration tower trunc hj) h (κ, p)).val)
    (hWord : ∀ i ≤ level, alphabetBits jStar i * lagrangeWidth (J - i * jStar) ≤ W)
    (hLetter : ∀ i ≤ level, Fits W (2 ^ alphabetBits jStar i))
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar (level + 1) ≤ L) :
    let descBase := prepComponentDescriptorBase H (level + 1)
    let bases := directLeafPositionBase H J jStar (level + 1)
    ForwardRecordStream W L descBase mem (canonicalForwardSteps u.path κ bases) ∧
    Fits W (descBase + 6 * (level + 1)) ∧ descBase + 6 * (level + 1) ≤ L ∧
    Block.HoldsList (descBase + 6 * level) (normalizedRecordDescriptor u.letterCoord p (bases level)).words mem ∧
    FittedRecordDescriptor W L (normalizedRecordDescriptor u.letterCoord p (bases level))
      (flatTerminalPositions p.1) mem := by
  dsimp only
  let cfg := configuration tower trunc hj
  have hPath : prepComponentPathBase H (level + 1) ≤ L := (Nat.le_add_right ..).trans hBound
  have hDescEnd : prepComponentDescriptorBase H (level + 1) + 6 * (level + 1) ≤ L :=
    (direct_descriptor_end_eq H (level + 1)).symm ▸ hPath
  have hDigit : (cfg.pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot (Fin.last level) := by
    rw [hSlot, componentPairDigit_used_last]
  refine ⟨canonical_forward_stream_of_exact_rows hu κ _ mem ?_, hFit.of_le hDescEnd, hDescEnd,
    rows.descriptor (Fin.last level) u tower h p hDigit,
    direct_leaf_row_fitted rows (Fin.last level) u h p hDigit (hWord _ le_rfl) (hLetter _ le_rfl) hFit hBound⟩
  intro i j' v h' q hv hd
  have hDigit' : (cfg.pairCoord h' v.letterCoord q).val =
      componentPairDigit J jStar (level + 1) slot i.castSucc := by
    rw [hSlot, componentPairDigit_used_parent]
    exact hd.symm
  have hEnd : prepComponentDescriptorBase H (level + 1) + 6 * (i.val + 1) ≤ L := by
    have hi := i.isLt
    omega
  dsimp only
  rw [canonical_leaf_descriptor hv h' q]
  exact ⟨rows.descriptor i.castSucc v tower h' q hDigit', hFit.of_le hEnd, hEnd,
    direct_leaf_row_fitted rows i.castSucc v h' q hDigit'
      (hWord _ i.isLt.le) (hLetter _ i.isLt.le) hFit hBound⟩

private abbrev directProbeArgumentSlots : Fin 7 → Fin 76 := ![0, 1, 63, 64, 65, 66, 68]

/-- Install the database base and length, descriptor base, terminal count, mask,
multiplier and summary bases. The shared decoding result is already in slot 75. -/
def directLeafProbeArgsCode {r : ℕ} (native : Fin 76 → Fin r) (src : Fin 7 → Fin r)
    (idle : Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  .seq (copyBank src (native ∘ directProbeArgumentSlots) idle) <|
  .seq (.op (.copy (native 69) (native 64)))
    (.op (.const (native 70) (summaryLength jStar (2 ^ alphabetBits jStar level))))

/-- The ABI setup copies its seven dynamic arguments, duplicates the terminal
count and installs the fixed summary width. -/
theorem direct_leaf_probe_args_execBounded {r W L jStar level : ℕ} {x : Data r}
    (native : Fin 76 → Fin r) (src : Fin 7 → Fin r) (idle : Fin r)
    (hNative : native.Injective) (hSep : ∀ k i, src k ≠ native i)
    (hWidth : Fits W (summaryLength jStar (2 ^ alphabetBits jStar level))) :
    ∃ y, ExecBounded W L (directLeafProbeArgsCode native src idle jStar level) x y 10 ∧
      (∀ i, y.regs (native (directProbeArgumentSlots i)) = x.regs (src i)) ∧
      y.regs (native 69) = x.regs (src 3) ∧
      y.regs (native 70) = summaryLength jStar (2 ^ alphabetBits jStar level) ∧
      y.regs (native 75) = x.regs (native 75) ∧ y.mem = x.mem ∧
      ∀ i, (∀ k, native k ≠ i) → y.regs i = x.regs i := by
  let dst := native ∘ directProbeArgumentSlots
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_execBounded (B := Basis.standard) src dst idle
    (hNative.comp (by decide : Function.Injective directProbeArgumentSlots)) (fun k i => hSep k _) W L x
  let b := a.set (native 69) (a.regs (native 64))
  let y := b.set (native 70) (summaryLength jStar (2 ^ alphabetBits jStar level))
  have hb : ExecBounded W L (.op (.copy (native 69) (native 64)) : Code Basis.standard r) a b 1 :=
    ExecBounded.copy
  have hy : ExecBounded W L (.op (.const (native 70) (summaryLength jStar (2 ^ alphabetBits jStar level))) :
      Code Basis.standard r) b y 1 := ExecBounded.const hWidth
  have hFrame (i : Fin r) (h69 : i ≠ native 69) (h70 : i ≠ native 70) : y.regs i = a.regs i := by
    simp only [y, b, Data.set_regs_of_ne h69, Data.set_regs_of_ne h70]
  refine ⟨y, ha.seq (hb.seq hy), ?_, ?_, Data.set_regs_self .., ?_, haMem, ?_⟩
  · intro i
    have h69 : directProbeArgumentSlots i ≠ 69 := (by decide : ∀ i, directProbeArgumentSlots i ≠ 69) i
    have h70 : directProbeArgumentSlots i ≠ 70 := (by decide : ∀ i, directProbeArgumentSlots i ≠ 70) i
    exact (hFrame _ (fun he => h69 (hNative he)) (fun he => h70 (hNative he))).trans (haCopy i)
  · exact (Data.set_regs_of_ne (fun h => (by decide : (69 : Fin 76) ≠ 70) (hNative h)) _).trans
      ((Data.set_regs_self ..).trans (haCopy 3))
  · exact (hFrame _ (fun he => (by decide : (75 : Fin 76) ≠ 69) (hNative he))
      (fun he => (by decide : (75 : Fin 76) ≠ 70) (hNative he))).trans (haFrame _ (fun i he =>
        (by decide : ∀ i, directProbeArgumentSlots i ≠ 75) i (hNative he)))
  · intro i hi
    exact (hFrame i (hi 69).symm (hi 70).symm).trans (haFrame i (fun k => hi _))

open Classical in
/-- Canonical normalization, the stored terminal multipliers and the common
query and weight results give the exact input for the direct scanner. -/
theorem direct_leaf_probe_ready_of_rows {n J jStar level j W L H slot summaryBase scalarBase : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation}
    {hj : 1 ≤ jStar} {x : Data 76}
    (rows : DirectLeafNormalizedRows H J jStar (level + 1) slot trunc hj x.mem)
    (u : TaskAt n J jStar level j) (hu : CanonicalTaskAncestry (configuration tower trunc hj) u)
    (h : jStar < j) (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    (query : Bits (targetLength J jStar (level + 1))) (o : u.O)
    (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    (hSlot : slot = (u.childComponentCoord (configuration tower trunc hj) h (κ, p)).val)
    (hDesc : x.regs 63 = prepComponentDescriptorBase H (level + 1))
    (hCount : x.regs 64 = truncationBlocks j jStar)
    (hMasks : x.regs 65 = prepComponentGeometryBase H J jStar (level + 1) level)
    (hScalars : x.regs 66 = scalarBase)
    (hSummary : x.regs 68 = summaryBase) (hSummaryCount : x.regs 69 = truncationBlocks j jStar)
    (hSummaryWidth : x.regs 70 = summaryLength jStar (Fintype.card u.Alphabet))
    (hWeight : x.regs 75 = (u.task.decodingCoefficient u.arity_le u.diamond o κ
      (tabulationCoordinate ((configuration tower trunc hj).stage j h).valid.labels_valid p) s.val).val)
    (hSummaryMem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (summaryBase + ν.val) =
      (leafSummaryCode ((directLeafTerminalAddress u (configuration tower trunc hj) h query κ p).2 ν)).val)
    (hScalarMem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (scalarBase + ν.val) =
      stageWord jStar (certifiedStageTerminalScalar (certifiedStage trunc hj h) p.1 ν))
    (hWord : ∀ i ≤ level, alphabetBits jStar i * lagrangeWidth (J - i * jStar) ≤ W)
    (hLetter : ∀ i ≤ level, Fits W (2 ^ alphabetBits jStar i))
    (hOffset : summaryLength jStar (Fintype.card u.Alphabet) * truncationBlocks j jStar ≤ W)
    (hStage : stageFieldDegree jStar < W)
    (hCoefficient : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card u.Alphabet)
      (pathLetterBits u.path * lagrangeWidth jStar)))
    (hFit : Fits W L) (hBound : prepComponentModuliBase H J jStar (level + 1) ≤ L)
    (hSummaryEnd : summaryBase + truncationBlocks j jStar ≤ L) (hScalarEnd : scalarBase + truncationBlocks j jStar ≤ L) :
    let bases := directLeafPositionBase H J jStar (level + 1)
    DirectLeafProbeReady u (configuration tower trunc hj) h W L x query κ p o s bases (bases level)
      (certifiedStageTerminalScalar (certifiedStage trunc hj h) p.1) := by
  dsimp only
  let cfg := configuration tower trunc hj
  let st := certifiedStage trunc hj h
  let masks := prepComponentGeometryBase H J jStar (level + 1) level
  have hDigit : (cfg.pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot (Fin.last level) := by
    rw [hSlot, componentPairDigit_used_last]
  obtain ⟨_, hGeom, _⟩ := (rows.retained (Fin.last level)).occupied u tower h p hDigit
  have hMaskMem (ν : Fin (truncationBlocks j jStar)) :
      x.mem (x.regs 65 + ν.val) = terminalAnswerMask ((st.truncation.labels.path p.1).terminalAnswerSet ν) := by
    rw [hMasks]
    exact prep_terminal_mask_of_geometry p.1
      ((decodedPathOfLabel_geometry st.trace st.trace_valid p.1).2.2 ▸ hGeom) ν
  have hMaskEnd : x.regs 65 + truncationBlocks j jStar ≤ L := by
    rw [hMasks]
    have he := prep_component_terminal_geometry_end (H := H) (Fin.last level)
      (u.stage_eq.le.trans (Nat.sub_le ..)) h.le
    dsimp only at he
    exact (Nat.le_add_right ..).trans (he.trans hBound)
  obtain ⟨hForward, hDescFit, hDescBound, hDescriptor, hGeometry⟩ :=
    direct_leaf_path_of_normalized_rows rows u hu h κ p hSlot hWord hLetter hFit hBound
  have hTerminalWidth : (pathLetterBits u.path * lagrangeWidth jStar) * truncationBlocks j jStar ≤ W := by
    rw [canonical_path_letter_bits hu]
    convert hGeometry.output_width using 1
    change (depirLevelBounds J jStar level).alphabetLog * lagrangeWidth jStar * truncationBlocks j jStar =
      (depirLevelBounds J jStar level).alphabetLog * (truncationBlocks j jStar * lagrangeWidth jStar)
    ac_rfl
  refine ⟨hSummaryCount, hSummaryWidth, ?_, ?_, hOffset.trans_lt Nat.lt_two_pow_self, ?_, hWeight,
    hDesc.symm ▸ hForward, hDesc.symm ▸ hDescFit, hDesc.symm ▸ hDescBound, hDesc.symm ▸ hDescriptor,
    hGeometry, hCount, hMaskMem, ?_, hMaskEnd, ?_, hFit.of_le hMaskEnd, ?_, hOffset, hTerminalWidth,
    hStage, hCoefficient, certified_stage_terminal_scalar_eq st p.1⟩
  · rw [hSummary]; exact hFit.of_le hSummaryEnd
  · rwa [hSummary]
  · simpa only [hSummary] using hSummaryMem
  · simpa only [hScalars] using hScalarMem
  · rwa [hScalars]
  · rw [hScalars]; exact hFit.of_le hScalarEnd

private def directLeafTerminalCountCode (jStar level : ℕ) : Code Basis.standard 89 :=
  .seq (.op (.const 66 ((level + 1) * jStar))) <|
  .seq (.op (.bin .sub 66 71 66)) (.op (.bin .shiftLeft 67 70 66))

/-- Size the terminal multiplier run using the shared degree modulus table and
the reserved scalar and arithmetic buffers. Slots 14, 64, 68, 70 and 71 are seeds. -/
def directLeafTerminalArgsCode (jStar level : ℕ) : Code Basis.standard 89 :=
  .seq (directLeafTerminalCountCode jStar level) <|
  .seq (canonicalPrepTerminalSizes jStar level) (.op (.bin .add 69 68 67))

private theorem direct_leaf_terminal_args_execBounded {W L J jStar level candidate out : ℕ} {x : Data 89}
    (hStage : (level + 1) * jStar ≤ J)
    (hCandidate : x.regs 64 = candidate) (hOut : x.regs 68 = out)
    (hOne : x.regs 70 = 1) (hJ : x.regs 71 = J) (hJFit : Fits W J)
    (hRootFit : Fits W (candidate + 1))
    (hSpanFit : Fits W (truncationBlocks (J - level * jStar) jStar * (14 + 5 * jStar)))
    (hScratchFit : Fits W (out + truncationBlocks (J - level * jStar) jStar)) :
    let depth := J - level * jStar - jStar
    ∃ y, ExecBounded W L (directLeafTerminalArgsCode jStar level) x y 16 ∧
      y.regs 64 = candidate + 1 ∧ y.regs 65 = nodeWorkspaceWords jStar depth ∧ y.regs 66 = depth ∧
      y.regs 67 = 2 ^ depth ∧ y.regs 68 = out ∧ y.regs 69 = out + 2 ^ depth ∧ y.regs 14 = x.regs 14 ∧
      y.mem = x.mem := by
  dsimp only
  let depth := J - level * jStar - jStar
  have hDepthEq : J - (level + 1) * jStar = depth := by
    unfold depth
    rw [Nat.add_mul, Nat.one_mul, Nat.sub_sub]
  have hOffset := hJFit.of_le hStage
  have hDepthFit : Fits W depth := hJFit.of_le ((Nat.sub_le ..).trans (Nat.sub_le ..))
  have hCountFit : Fits W (2 ^ depth) :=
    hSpanFit.of_le (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨a, ha, haCount, haCandidate, haOut, haOne, haJ, haMod, haMem⟩ :
      ∃ a, Exec W (directLeafTerminalCountCode jStar level) x a 3 ∧
        a.regs 67 = 2 ^ depth ∧ a.regs 64 = candidate ∧ a.regs 68 = out ∧ a.regs 70 = 1 ∧
        a.regs 71 = J ∧ a.regs 14 = x.regs 14 ∧ a.mem = x.mem := by
    unfold directLeafTerminalCountCode
    wram_exec [hOffset, hDepthFit, hCountFit, hDepthEq, hOne, hJ, Nat.shiftLeft_eq, one_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals wram_simp [hCandidate, hOut, hOne, hJ, hDepthEq, Nat.shiftLeft_eq]
  obtain ⟨b, hb, hbMem, hbRoot, hbSpan, hbDepth, hbCount, hbOut, hbMod⟩ :=
    canonical_prep_terminal_sizes_execWithin hStage haCandidate haCount haOne haJ hJFit hRootFit hSpanFit
  let y := b.set 69 (out + 2 ^ depth)
  have hAdd : BinOp.add.eval (b.regs 68) (b.regs 67) = out + 2 ^ depth := by
    rw [hbOut, haOut, hbCount, haCount]
    rfl
  have hy : ExecBounded W L (.op (.bin .add 69 68 67) : Code Basis.standard 89) b y 1 := by
    dsimp only [y]
    rw [← hAdd]
    exact ExecBounded.bin (hAdd.symm ▸ hScratchFit)
  have haBounded : ExecBounded W L (directLeafTerminalCountCode jStar level) x a 3 :=
    ExecBounded.of_execWithin_regOnly (by unfold directLeafTerminalCountCode; repeat' constructor) ha.within
  have hbBounded : ExecBounded W L (canonicalPrepTerminalSizes jStar level) a b 12 :=
    ExecBounded.of_execWithin_regOnly (by unfold canonicalPrepTerminalSizes; repeat' constructor) hb
  have hKeep (i : Fin 89) (hi : i ≠ 69) : y.regs i = b.regs i := Data.set_regs_of_ne hi _
  exact ⟨y, haBounded.seq (hbBounded.seq hy), (hKeep 64 (by decide)).trans hbRoot,
    (hKeep 65 (by decide)).trans hbSpan, (hKeep 66 (by decide)).trans hbDepth,
    (hKeep 67 (by decide)).trans (hbCount.trans haCount), (hKeep 68 (by decide)).trans (hbOut.trans haOut),
    Data.set_regs_self .., (hKeep 14 (by decide)).trans (hbMod.trans haMod), hbMem.trans haMem⟩

/-- Build the exact scalar row in the unused tail of the shared ancestor slice. -/
def directLeafTerminalMultiplierCode (jStar level : ℕ) : Code Basis.standard 89 :=
  .seq (directLeafTerminalArgsCode jStar level) (boundedTerminalMultiplierCode jStar)

private theorem direct_leaf_terminal_end_le {H J jStar count j : ℕ} (hTop : j ≤ J) :
    prepComponentScalarBase H J jStar count + truncationBlocks j jStar + terminalMultiplierScratchWords j ≤
      prepComponentWorkspaceEnd H J jStar count := by
  have hD : truncationBlocks j jStar ≤ truncationBlocks J jStar :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hTop _)
  have hCap : terminalArithmeticCapacity j ≤ terminalArithmeticCapacity J := by
    unfold terminalArithmeticCapacity
    gcongr
  unfold prepComponentWorkspaceEnd terminalMultiplierScratchWords
  omega

/-- The selected retained preorder and shared modulus table supply the direct probe's
terminal scalars. All memory outside the scalar and arithmetic rows is retained. -/
theorem direct_leaf_terminal_multiplier_execBounded {n J jStar level j W L H slot : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hj : 1 ≤ jStar}
    (u : TaskAt n J jStar level j) (h : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    {x : Data 89} (hRow : PrepComponentRowAt H J jStar (level + 1) slot (Fin.last level) trunc hj x.mem)
    (hDigit : ((configuration tower trunc hj).pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar (level + 1) slot (Fin.last level))
    (hCandidate : x.regs 64 = prepComponentCandidateBase H J jStar (level + 1) level)
    (hMod : x.regs 14 = prepComponentModuliBase H J jStar (level + 1))
    (hOut : x.regs 68 = prepComponentScalarBase H J jStar (level + 1))
    (hOne : x.regs 70 = 1) (hJ : x.regs 71 = J)
    (hModMem : DegreeModuliAt (prepComponentModuliBase H J jStar (level + 1)) (stageFieldDegree J) x.mem)
    (hW : 0 < W) (hJFit : Fits W J) (hField : stageFieldDegree J < W) (hWidth : lagrangeWidth J ≤ W)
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
  have hWidths : lagrangeWidth j ≤ lagrangeWidth J :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hJTop 1)) _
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
  obtain ⟨hPre, _, _⟩ := hRow.occupied u tower h p hDigit
  obtain ⟨y, hy, hyScalars, hyMem⟩ := bounded_terminal_multiplier_code_execBounded
    (L := L) (x := a) st.trace_valid.1 st.trace_nodes (st.trace.label p.1).val (st.trace.label p.1).property hW
    (hTop.symm ▸ hDegree.trans_lt hField) (hTop.symm ▸ hWidths.trans hWidth)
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


/-- The direct setup consumes the shared decoder bank and summary metadata and
uses a separate terminal multiplier bank before initializing the native probe. -/
structure DirectLeafSetupBanks (r : ℕ) where
  fold : Fin 64 → Fin r
  decoder : Fin 144 → Fin r
  multiplier : Fin 89 → Fin r
  native : Fin 76 → Fin r
  summaryBase : Fin r
  summaryCount : Fin r

/-- Only the direct setup banks may be changed by the preparation. -/
structure DirectLeafSetupBanks.Separate {r : ℕ} (banks : DirectLeafSetupBanks r) : Prop where
  decoder_inj : banks.decoder.Injective
  multiplier_inj : banks.multiplier.Injective
  native_inj : banks.native.Injective
  decoder_fold : ∀ k i, banks.decoder k ≠ banks.fold i
  multiplier_fold : ∀ k i, banks.multiplier k ≠ banks.fold i
  native_fold : ∀ k i, banks.native k ≠ banks.fold i
  multiplier_decoder : ∀ k i, banks.multiplier k ≠ banks.decoder i
  native_decoder : ∀ k i, banks.native k ≠ banks.decoder i
  native_multiplier : ∀ k i, banks.native k ≠ banks.multiplier i
  decoder_summary : ∀ k, banks.decoder k ≠ banks.summaryBase ∧ banks.decoder k ≠ banks.summaryCount
  multiplier_summary : ∀ k, banks.multiplier k ≠ banks.summaryBase ∧ banks.multiplier k ≠ banks.summaryCount
  native_summary : ∀ k, banks.native k ≠ banks.summaryBase ∧ banks.native k ≠ banks.summaryCount

private abbrev directLeafScalarSeedSlots : Fin 5 → Fin 89 := ![14, 64, 68, 70, 71]
private abbrev directLeafScalarSeedSources : Fin 5 → Fin 144 := ![140, 105, 141, 131, 129]

private abbrev directLeafProbeSources {r : ℕ} (banks : DirectLeafSetupBanks r) : Fin 7 → Fin r :=
  ![banks.fold 28, banks.fold 26, banks.decoder 139, banks.summaryCount,
    banks.decoder 107, banks.decoder 141, banks.summaryBase]

/-- Prepare the direct scanner after the common occupied-component computations. -/
def directLeafProbeSetupCode {r : ℕ} (banks : DirectLeafSetupBanks r) (jStar level : ℕ) : Code Basis.standard r :=
  .seq ((directLeafNormalizeCode (level + 1)).rename banks.decoder) <|
  .seq ((prepComponentSelectRowCode level).rename banks.decoder) <|
  .seq (copyBank (banks.decoder ∘ directLeafScalarSeedSources)
    (banks.multiplier ∘ directLeafScalarSeedSlots) (banks.fold 5)) <|
  .seq ((directLeafTerminalMultiplierCode jStar level).rename banks.multiplier)
    (directLeafProbeArgsCode banks.native (directLeafProbeSources banks) (banks.fold 5) jStar level)

/-- The additional instructions on the occupied direct branch. -/
def directLeafProbeSetupTime (j jStar level : ℕ) : ℕ :=
  61 + normalizeComponentPathsTime (level + 1) + terminalWeightArrayBudget jStar (j - jStar)

private theorem direct_leaf_layout_frame {H J jStar count slot : ℕ} {x y : Data 144}
    (h : PrepComponentLayoutRegisters H J jStar count slot x)
    (hRegs : ∀ i : Fin 144, 128 ≤ i.val → y.regs i = x.regs i) :
    PrepComponentLayoutRegisters H J jStar count slot y := by
  exact ⟨(hRegs 128 (by decide)).trans h.base, (hRegs 129 (by decide)).trans h.stage,
    (hRegs 130 (by decide)).trans h.index, (hRegs 131 (by decide)).trans h.one,
    (hRegs 132 (by decide)).trans h.preorderWords, (hRegs 133 (by decide)).trans h.stackWords,
    (hRegs 134 (by decide)).trans h.geometryWords, (hRegs 136 (by decide)).trans h.stride,
    (hRegs 137 (by decide)).trans h.pathBase, (hRegs 138 (by decide)).trans h.headerBase,
    (hRegs 139 (by decide)).trans h.descriptorBase, (hRegs 140 (by decide)).trans h.moduliBase,
    (hRegs 141 (by decide)).trans h.scalarBase⟩

private theorem direct_leaf_select_registers {W level : ℕ} {x y : Data 144}
    (h : ExecWithin W (prepComponentSelectRowCode level) x y 11)
    (i : Fin 144) (hi : i.val < 104 ∨ 110 ≤ i.val) : y.regs i = x.regs i := by
  apply h.regs_eq
  have hn (j : Fin 144) (hLo : 104 ≤ j.val) (hHi : j.val < 110) : j ≠ i := by
    intro he
    rw [he] at hLo hHi
    omega
  simp [prepComponentSelectRowCode, Code.Preserves, Op.dest, Op.bin, hn 104 (by decide) (by decide),
    hn 105 (by decide) (by decide), hn 106 (by decide) (by decide), hn 107 (by decide) (by decide),
    hn 108 (by decide) (by decide), hn 109 (by decide) (by decide)]

private theorem DirectLeafNormalizedRows.frame_before_moduli {H J jStar count slot : ℕ}
    {trunc : Legacy.Statements.prop_truncation} {hj : 1 ≤ jStar} {mem mem' : ℕ → ℕ}
    (rows : DirectLeafNormalizedRows H J jStar count slot trunc hj mem)
    (he : ∀ addr < prepComponentModuliBase H J jStar count, mem' addr = mem addr) :
    DirectLeafNormalizedRows H J jStar count slot trunc hj mem' := by
  refine ⟨fun i => (rows.retained i).frame_before_moduli he, ?_⟩
  intro i n j u tower h p hDigit
  apply (rows.descriptor i u tower h p hDigit).frame
  intro addr _ hEnd
  apply he addr
  have hi := i.isLt
  change addr < prepComponentDescriptorBase H count + 6 * i.val + 6 at hEnd
  calc
    _ < prepComponentDescriptorBase H count + 6 * count := by omega
    _ = prepComponentPathBase H count := direct_descriptor_end_eq H count
    _ ≤ _ := Nat.le_add_right ..

set_option maxHeartbeats 1400000 in
open Classical in
/-- Connect shared accepted geometry, summary words and the decoding weight to
the direct scanner, preserving the exact folded answer and original input. -/
theorem direct_leaf_probe_setup_execBounded {n jStar level j W L H r : ℕ}
    (banks : DirectLeafSetupBanks r) (hBanks : banks.Separate)
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hj : 1 ≤ jStar}
    (u : TaskAt n (firstTreeStage n) jStar level j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hj) u)
    (h : jStar < j) (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (o : u.O)
    (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)}
    {origin x : Data r} {summaryBase : ℕ}
    (hx : LeafScalarFrame (W := W) banks.fold .direct input value i x)
    (hSlot : directLeafSlot i.divNat = (u.leafLayout (configuration tower trunc hj) h).componentCoord (κ, p))
    (hAncestors : PrepComponentAncestorsResult H (firstTreeStage n) jStar (level + 1) i.divNat.val
      (level + 1) trunc hj (origin.comap banks.decoder) (x.comap banks.decoder))
    (hAccepted : x.regs (banks.decoder 94) = 1)
    (hModMem : DegreeModuliAt (prepComponentModuliBase H (firstTreeStage n) jStar (level + 1))
      (stageFieldDegree (firstTreeStage n)) x.mem)
    (hSummaryBase : x.regs banks.summaryBase = summaryBase)
    (hSummaryCount : x.regs banks.summaryCount = truncationBlocks j jStar)
    (hSummaryMem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (summaryBase + ν.val) =
      (leafSummaryCode ((directLeafTerminalAddress u (configuration tower trunc hj) h query κ p).2 ν)).val)
    (hWeight : x.regs (banks.native 75) = (u.task.decodingCoefficient u.arity_le u.diamond o κ
      (tabulationCoordinate ((configuration tower trunc hj).stage j h).valid.labels_valid p) s.val).val)
    (hWord : ∀ k ≤ level, alphabetBits jStar k * lagrangeWidth (firstTreeStage n - k * jStar) ≤ W)
    (hLetter : ∀ k ≤ level, Fits W (2 ^ alphabetBits jStar k))
    (hOffset : summaryLength jStar (Fintype.card u.Alphabet) * truncationBlocks j jStar ≤ W)
    (hCoefficient : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card u.Alphabet)
      (pathLetterBits u.path * lagrangeWidth jStar)))
    (hWidth : lagrangeWidth (firstTreeStage n) ≤ W) (hField : stageFieldDegree (firstTreeStage n) < W)
    (hJFit : Fits W (firstTreeStage n)) (hW : 0 < W) (hFit : Fits W L)
    (hScratch : answerLeafScratchBase .direct W n jStar level ≤ H)
    (hWorkspace : prepComponentWorkspaceEnd H (firstTreeStage n) jStar (level + 1) ≤ summaryBase)
    (hSummaryEnd : summaryBase + truncationBlocks j jStar ≤ L) :
    let bases := directLeafPositionBase H (firstTreeStage n) jStar (level + 1)
    ∃ y, ExecBounded W L (directLeafProbeSetupCode banks jStar level) x y (directLeafProbeSetupTime j jStar level) ∧
      LeafScalarFrame (W := W) banks.fold .direct input value i y ∧
      y.regs (banks.native 0) = y.regs (banks.fold 28) ∧
      y.regs (banks.native 1) = y.regs (banks.fold 26) ∧
      y.regs (banks.decoder 94) = 1 ∧
      DirectLeafProbeReady u (configuration tower trunc hj) h W L (y.comap banks.native)
        query κ p o s bases (bases level) (certifiedStageTerminalScalar (certifiedStage trunc hj h) p.1) := by
  dsimp only
  let J := firstTreeStage n
  let slot := i.divNat.val
  let count := level + 1
  let cfg := configuration tower trunc hj
  let buf := prepComponentModuliBase H J jStar count
  let out := prepComponentScalarBase H J jStar count
  let span := prepComponentWorkspaceEnd H J jStar count
  let d := truncationBlocks j jStar
  let seeds := banks.decoder ∘ directLeafScalarSeedSources
  let seedSlots := banks.multiplier ∘ directLeafScalarSeedSlots
  have hNumericSlot : slot = (u.childComponentCoord cfg h (κ, p)).val := congrArg Fin.val hSlot
  have hDigit : (cfg.pairCoord h u.letterCoord p).val =
      componentPairDigit J jStar count slot (Fin.last level) := by
    rw [hNumericSlot, componentPairDigit_used_last]
  have hTop : j ≤ J := u.stage_eq.le.trans (Nat.sub_le ..)
  have hWorkspaceL : span ≤ L := hWorkspace.trans ((Nat.le_add_right ..).trans hSummaryEnd)
  have hBufOut : buf ≤ out := Nat.le_add_right ..
  have hOutSpan : out ≤ span := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hPathBuf : prepComponentPathBase H count ≤ buf := Nat.le_add_right ..
  have hBound : buf ≤ L := hBufOut.trans (hOutSpan.trans hWorkspaceL)
  have hTermEnd : out + d + terminalMultiplierScratchWords j ≤ span := direct_leaf_terminal_end_le hTop
  obtain ⟨a, ha, ⟨haRows, haLocal, haMem⟩, haFrame⟩ := execBounded_rename_post
    (x := x) hBanks.decoder_inj
    (direct_leaf_normalize_execBounded hAncestors hAccepted hFit hBound)
  have haLayout : PrepComponentLayoutRegisters H J jStar count slot (a.comap banks.decoder) :=
    direct_leaf_layout_frame hAncestors.layout (fun k hk => haLocal k (by omega))
  have hSelect := prep_component_select_row_code_execWithin
    (index := level) haLayout (Nat.lt_succ_self level) (hFit.of_le hBound)
  have hSelectBounded : ∃ b, ExecBounded W L (prepComponentSelectRowCode level) (a.comap banks.decoder) b 11 ∧
      PrepComponentRowRegisters H J jStar count level b ∧ b.mem = a.mem ∧
      (∀ k : Fin 144, 128 ≤ k.val → b.regs k = a.regs (banks.decoder k)) ∧
      b.regs 94 = a.regs (banks.decoder 94) := by
    obtain ⟨b, hb, hbRow, hbMem⟩ := hSelect
    exact ⟨b, ExecBounded.of_execWithin_regOnly (by unfold prepComponentSelectRowCode; repeat' constructor) hb,
      hbRow, hbMem, fun k hk => direct_leaf_select_registers hb k (Or.inr (by omega)),
      direct_leaf_select_registers hb 94 (Or.inl (by decide))⟩
  obtain ⟨b, hb, ⟨hbSelect, hbMem, hbLocal, hbAccepted⟩, hbFrame⟩ :=
    execBounded_rename_post hBanks.decoder_inj hSelectBounded
  have hbLayout : PrepComponentLayoutRegisters H J jStar count slot (b.comap banks.decoder) :=
    direct_leaf_layout_frame haLayout hbLocal
  obtain ⟨c, hc, hcMem, hcCopy, hcFrame⟩ := copyBank_execBounded (B := Basis.standard)
    seeds seedSlots (banks.fold 5) (hBanks.multiplier_inj.comp (by decide))
    (fun k l => (hBanks.multiplier_decoder _ _).symm) W L b
  have hbMemory : b.mem = a.mem := hbMem
  have hcRow : PrepComponentRowAt H J jStar count slot (Fin.last level) trunc hj c.mem :=
    (hcMem.trans hbMemory).symm ▸ haRows.retained (Fin.last level)
  have hTableBefore (addr : ℕ) (hAddr : prepComponentPathBase H count ≤ addr) : a.mem addr = x.mem addr :=
    haMem addr (Or.inr ((direct_descriptor_end_eq H count).le.trans hAddr))
  have hcModMem : DegreeModuliAt buf (stageFieldDegree J) c.mem := by
    rw [hcMem, hbMemory]
    intro k hk hk'
    rw [hTableBefore _ (hPathBuf.trans (Nat.le_add_right ..))]
    exact hModMem k hk hk'
  obtain ⟨e, he, ⟨heScalar, heMem⟩, heFrame⟩ := execBounded_rename_post
    (x := c) hBanks.multiplier_inj
    (direct_leaf_terminal_multiplier_execBounded u h p hcRow hDigit
      ((hcCopy 1).trans hbSelect.candidate) ((hcCopy 0).trans hbLayout.moduliBase)
      ((hcCopy 2).trans hbLayout.scalarBase) ((hcCopy 3).trans hbLayout.one) ((hcCopy 4).trans hbLayout.stage)
      hcModMem hW hJFit hField hWidth hFit hWorkspaceL)
  have heDec (k : Fin 144) : e.regs (banks.decoder k) = b.regs (banks.decoder k) :=
    (heFrame _ (fun l => hBanks.multiplier_decoder l k)).trans
      (hcFrame _ (fun l => hBanks.multiplier_decoder _ k))
  have heFold (k : Fin 64) : e.regs (banks.fold k) = x.regs (banks.fold k) :=
    (heFrame _ (fun l => hBanks.multiplier_fold l k)).trans
      ((hcFrame _ (fun l => hBanks.multiplier_fold _ k)).trans
        ((hbFrame _ (fun l => hBanks.decoder_fold l k)).trans (haFrame _ (fun l => hBanks.decoder_fold l k))))
  have heSummaryBase : e.regs banks.summaryBase = summaryBase :=
    (heFrame _ (fun k => (hBanks.multiplier_summary k).1)).trans
      ((hcFrame _ (fun k => (hBanks.multiplier_summary _).1)).trans
        ((hbFrame _ (fun k => (hBanks.decoder_summary k).1)).trans
          ((haFrame _ (fun k => (hBanks.decoder_summary k).1)).trans hSummaryBase)))
  have heSummaryCount : e.regs banks.summaryCount = d :=
    (heFrame _ (fun k => (hBanks.multiplier_summary k).2)).trans
      ((hcFrame _ (fun k => (hBanks.multiplier_summary _).2)).trans
        ((hbFrame _ (fun k => (hBanks.decoder_summary k).2)).trans
          ((haFrame _ (fun k => (hBanks.decoder_summary k).2)).trans hSummaryCount)))
  have heWeight : e.regs (banks.native 75) = x.regs (banks.native 75) :=
    (heFrame _ (fun k => (hBanks.native_multiplier _ k).symm)).trans
      ((hcFrame _ (fun k => (hBanks.native_multiplier _ _).symm)).trans
        ((hbFrame _ (fun k => (hBanks.native_decoder _ k).symm)).trans
          (haFrame _ (fun k => (hBanks.native_decoder _ k).symm))))
  have hSrcSep (k : Fin 7) (l : Fin 76) : directLeafProbeSources banks k ≠ banks.native l := by
    fin_cases k
    · exact (hBanks.native_fold l 28).symm
    · exact (hBanks.native_fold l 26).symm
    · exact (hBanks.native_decoder l 139).symm
    · exact (hBanks.native_summary l).2.symm
    · exact (hBanks.native_decoder l 107).symm
    · exact (hBanks.native_decoder l 141).symm
    · exact (hBanks.native_summary l).1.symm
  have hWidthEq : summaryLength jStar (Fintype.card u.Alphabet) =
      summaryLength jStar (2 ^ alphabetBits jStar level) := by rw [u.alphabet_card, alphabet_bits_eq]
  have hSummaryWidthFit : Fits W (summaryLength jStar (2 ^ alphabetBits jStar level)) := by
    rw [← hWidthEq]
    exact ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hOffset).trans_lt Nat.lt_two_pow_self
  obtain ⟨y, hy, hyCopies, hyCount, hyWidth, hyWeight, hyMem, hyFrame⟩ :=
    direct_leaf_probe_args_execBounded (L := L) (x := e) banks.native (directLeafProbeSources banks) (banks.fold 5)
      hBanks.native_inj hSrcSep hSummaryWidthFit
  have hyFold (k : Fin 64) : y.regs (banks.fold k) = x.regs (banks.fold k) :=
    (hyFrame _ (fun l => hBanks.native_fold l k)).trans (heFold k)
  have hyOutside (addr : ℕ) (hAddr : OutsideWords out (d + terminalMultiplierScratchWords j) addr) :
      y.mem addr = a.mem addr := by
    have heMemory : e.mem addr = c.mem addr := heMem addr hAddr
    rw [hyMem, heMemory, hcMem, hbMemory]
  have hyRows : DirectLeafNormalizedRows H J jStar count slot trunc hj y.mem :=
    haRows.frame_before_moduli (fun a₀ ha₀ => hyOutside a₀ (Or.inl (ha₀.trans_le hBufOut)))
  have hyScalars (ν : Fin d) : y.mem (out + ν.val) = stageWord jStar
      (certifiedStageTerminalScalar (certifiedStage trunc hj h) p.1 ν) := by
    rw [hyMem]
    exact heScalar ν
  have hySummaryMem (ν : Fin d) : y.mem (summaryBase + ν.val) =
      (leafSummaryCode ((directLeafTerminalAddress u cfg h query κ p).2 ν)).val := by
    have hHigh : span ≤ summaryBase + ν.val := hWorkspace.trans (Nat.le_add_right ..)
    rw [hyOutside _ (Or.inr (by omega)), hTableBefore _ (hPathBuf.trans (hBufOut.trans (hOutSpan.trans hHigh)))]
    exact hSummaryMem ν
  have hyReady := direct_leaf_probe_ready_of_rows (x := y.comap banks.native) hyRows u hu h κ p query o s hNumericSlot
    ((hyCopies 2).trans ((heDec 139).trans hbLayout.descriptorBase))
    ((hyCopies 3).trans heSummaryCount)
    ((hyCopies 4).trans ((heDec 107).trans hbSelect.geometry))
    ((hyCopies 5).trans ((heDec 141).trans hbLayout.scalarBase))
    ((hyCopies 6).trans heSummaryBase) (hyCount.trans heSummaryCount) (hyWidth.trans hWidthEq.symm)
    (hyWeight.trans (heWeight.trans hWeight)) hySummaryMem hyScalars hWord hLetter hOffset
    (show stageFieldDegree jStar < W from (by unfold stageFieldDegree; omega : stageFieldDegree jStar ≤ stageFieldDegree J).trans_lt hField)
    hCoefficient hFit hBound hSummaryEnd (by omega)
  refine ⟨y, (ha.seq (hb.seq (hc.seq (he.seq hy)))).mono ?_, ?_, ?_, ?_, ?_, hyReady⟩
  · unfold directLeafProbeSetupTime
    omega
  · apply hx.frame_scratch hW (fun k _ => hyFold k)
    intro addr hAddr
    have hLo := hAddr.trans_le hScratch
    have hOut : H ≤ out := (Nat.le_add_right ..).trans (hPathBuf.trans hBufOut)
    rw [hyOutside _ (Or.inl (hLo.trans_le hOut))]
    exact haMem _ (Or.inl (hLo.trans_le (Nat.le_add_right ..)))
  · exact (hyCopies 0).trans ((heFold 28).trans (hyFold 28).symm)
  · exact (hyCopies 1).trans ((heFold 26).trans (hyFold 26).symm)
  · exact (hyFrame _ (fun k => hBanks.native_decoder k 94)).trans
      ((heDec 94).trans (hbAccepted.trans ((haLocal 94 (by decide)).trans hAccepted)))


/-- Descriptor normalization, the terminal scalar row and the ABI copies together
cost a single exponential in the root stage. -/
theorem direct_leaf_probe_setup_time_le {J jStar level : ℕ}
    (hj : 1 ≤ jStar) (hStage : (level + 1) * jStar ≤ J) :
    directLeafProbeSetupTime (J - level * jStar) jStar level ≤ 2 ^ (31 * J) := by
  let j := J - level * jStar
  let E := 2 ^ J
  let d := truncationBlocks j jStar
  have hJ : level + 1 ≤ J := (Nat.le_mul_of_pos_right _ hj).trans hStage
  have hCut : jStar ≤ j := by
    rw [Nat.add_mul, Nat.one_mul] at hStage
    dsimp [j]
    omega
  have hTop : j ≤ J := Nat.sub_le ..
  have hD : d ≤ E := Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans hTop)
  have hCutE : 2 ^ jStar ≤ E := Nat.pow_le_pow_right two_pos (hCut.trans hTop)
  have hProduct : (2 ^ jStar) ^ 8 * d ^ 8 ≤ 2 ^ (16 * J) := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left hCutE 8) (Nat.pow_le_pow_left hD 8)).trans ?_
    rw [show E ^ 8 * E ^ 8 = 2 ^ (16 * J) by unfold E; rw [← pow_add, ← pow_mul]; congr 1; omega]
  have hScalar : terminalWeightArrayBudget jStar (j - jStar) ≤ 2 ^ (14 + 16 * J) := by
    apply (terminalWeightArraySteps_le_blocks j jStar hCut).trans
    change 12019 * (2 ^ jStar) ^ 8 * d ^ 8 ≤ _
    rw [Nat.mul_assoc, pow_add]
    exact Nat.mul_le_mul (by decide) hProduct
  have hFixed : 61 + normalizeComponentPathsTime (level + 1) ≤ 2 ^ (14 + 16 * J) := by
    have hJpos : 1 ≤ J := by omega
    have hJpow : J ≤ 2 ^ J := Nat.lt_two_pow_self.le
    unfold normalizeComponentPathsTime
    calc
      _ ≤ 107 * J := by omega
      _ ≤ 2 ^ 7 * 2 ^ J := Nat.mul_le_mul (by decide) hJpow
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  change 61 + normalizeComponentPathsTime (level + 1) +
    terminalWeightArrayBudget jStar (j - jStar) ≤ _
  calc
    _ ≤ 2 ^ (14 + 16 * J) + 2 ^ (14 + 16 * J) := Nat.add_le_add hFixed hScalar
    _ = 2 ^ (14 + 16 * J + 1) := by rw [pow_succ, Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)


/-- A fixed width multiplier for packed ancestor records and the terminal lookup key. -/
def directLeafProbeSetupWidth (jStar level : ℕ) : ℕ :=
  let m := alphabetBits jStar level
  max (2 ^ (level + 1)) (terminalFactorWidth jStar (2 ^ m) (m * lagrangeWidth jStar) + 1)

/-- The fixed direct width fits every ancestor record, its alphabet digit base,
the packed summary tuple and the terminal lookup key. -/
theorem direct_leaf_probe_setup_width_fits {n jStar level j W : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n (firstTreeStage n) jStar level j}
    (hu : CanonicalTaskAncestry cfg u) (hn : 2 ≤ n) (h : jStar < j)
    (hW : logWidth (directLeafProbeSetupWidth jStar level) n ≤ W) :
    (∀ k ≤ level, alphabetBits jStar k * lagrangeWidth (firstTreeStage n - k * jStar) ≤ W) ∧
    (∀ k ≤ level, Fits W (2 ^ alphabetBits jStar k)) ∧
    summaryLength jStar (Fintype.card u.Alphabet) * truncationBlocks j jStar ≤ W ∧
    Fits W (2 ^ terminalFactorWidth jStar (Fintype.card u.Alphabet)
      (pathLetterBits u.path * lagrangeWidth jStar)) := by
  let J := firstTreeStage n
  let m := alphabetBits jStar level
  let K := directLeafProbeSetupWidth jStar level
  let F := terminalFactorWidth jStar (2 ^ m) (m * lagrangeWidth jStar)
  have hK : F + 1 ≤ K := le_max_right _ _
  have hKW : K ≤ W := (Nat.le_mul_of_pos_right K (Nat.succ_pos (Nat.log 2 n))).trans hW
  have hKey : F < W := (Nat.lt_succ_self F).trans_le (hK.trans hKW)
  have hRecordWidth : logWidth (2 ^ (level + 1)) n ≤ W :=
    (logWidth_mono (show 2 ^ (level + 1) ≤ K from le_max_left _ _) le_rfl).trans hW
  have hLevel : (level + 1) * jStar < J := by
    rw [Nat.add_mul, Nat.one_mul]
    have he := u.stage_eq
    omega
  have hWord (k : ℕ) (hk : k ≤ level) :
      alphabetBits jStar k * lagrangeWidth (J - k * jStar) ≤ W :=
    inverse_ancestor_word_width_at_log hn hk
      ((Nat.mul_le_mul_right _ hk).trans (by rw [Nat.add_mul, Nat.one_mul] at hLevel; omega))
      hRecordWidth
  have hLetter (k : ℕ) (hk : k ≤ level) : Fits W (2 ^ alphabetBits jStar k) := by
    have hStage := (Nat.mul_le_mul_right jStar (Nat.succ_le_succ hk)).trans_lt hLevel
    have hTop : 0 < J - k * jStar := by rw [Nat.succ_mul] at hStage; omega
    have hWidth : 2 ≤ lagrangeWidth (J - k * jStar) := by
      unfold lagrangeWidth
      have hp : 2 ^ 2 ≤ 2 ^ (J - k * jStar + 1) :=
        Nat.pow_le_pow_right two_pos (by omega)
      norm_num at hp
      omega
    have hm : 0 < alphabetBits jStar k := by
      unfold alphabetBits lagrangeWidth
      exact Nat.pow_pos (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _)))
    have hp := (Nat.mul_le_mul_left (alphabetBits jStar k) hWidth).trans (hWord k hk)
    rw [Nat.mul_two] at hp
    exact Nat.pow_lt_pow_right one_lt_two (by omega)
  have hCard : Fintype.card u.Alphabet = 2 ^ m := u.alphabet_card.trans (congrArg (2 ^ ·) (alphabet_bits_eq ..))
  have hLetterBits : pathLetterBits u.path = m :=
    (canonical_path_letter_bits hu).trans (alphabet_bits_eq ..)
  have hSummaryK : summaryLength jStar (2 ^ m) ≤ K :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans ((Nat.le_succ F).trans hK))
  have hCount : truncationBlocks j jStar ≤ Nat.log 2 n + 1 :=
    (Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans (u.stage_eq.le.trans (Nat.sub_le ..)))).trans
      (stage_power_le_log_succ hn)
  refine ⟨hWord, hLetter, ?_, ?_⟩
  · rw [hCard]
    exact (Nat.mul_le_mul hSummaryK hCount).trans hW
  · rw [hCard, hLetterBits]
    exact Nat.pow_lt_pow_right one_lt_two hKey

/-- The direct setup allowance at the exponent used by the complete leaf callback. -/
theorem direct_leaf_probe_setup_stage_bound {J jStar level : ℕ}
    (hj : 1 ≤ jStar) (hStage : (level + 1) * jStar ≤ J) :
    (directLeafProbeSetupTime (J - level * jStar) jStar level : ℝ) ≤
      (2 : ℝ) ^ (31 * (J : ℝ) ^ (2 * level + 3)) := by
  have hLevel : level + 1 ≤ J := (Nat.le_mul_of_pos_right (level + 1) hj).trans hStage
  have hJ : 1 ≤ J := (Nat.succ_le_succ (Nat.zero_le level)).trans hLevel
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hPow : (J : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) := by
    simpa only [pow_one] using pow_le_pow_right₀ hJr (show 1 ≤ 2 * level + 3 by omega)
  calc
    _ ≤ ((2 ^ (31 * J) : ℕ) : ℝ) := by exact_mod_cast direct_leaf_probe_setup_time_le hj hStage
    _ = (2 : ℝ) ^ (31 * (J : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)

end DesignPIR.Lib.TreeServers
