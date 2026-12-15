import DesignPIR.Lib.RTreeTime.DirectRecordDescriptors
import DesignPIR.Lib.RTreeTime.DirectRecordRowCalls
import DesignPIR.Lib.TreeServers.CanonicalProbe

/-! Relate physical direct-record rows to the canonical forward path of a selected component. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit RAddr Summaries SummariesAlt Tables TreeBuild TreeMain TreeServers TwoServers

private theorem canonical_forward_step_pair
    {n J jStar level j : ℕ} {cfg : Configuration jStar} {u : TaskAt n J jStar level j}
    (hu : CanonicalTaskAncestry cfg u) (κ : u.I) (bases : ℕ → ℕ) (i : Fin level) :
    ∃ (j' : ℕ) (v : TaskAt n J jStar i.val j') (h : jStar < j')
      (p : TabulationPair v.Alphabet (cfg.stage j' h).labels),
      CanonicalTaskAncestry cfg v ∧
      (cfg.pairCoord h v.letterCoord p).val = componentPairDigit J jStar level (u.componentCoord κ).val i ∧
      (canonicalForwardSteps u.path κ bases)[i.val]? =
        some ⟨normalizedRecordDescriptor v.letterCoord p (bases i.val), flatTerminalPositions p.1⟩ := by
  induction hu with
  | root => exact Fin.elim0 i
  | @child J level j v h hv ih =>
    let c : v.I × TabulationPair v.Alphabet (cfg.stage j h).labels := κ
    have hLen := canonical_forward_steps_length hv c.1 bases
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine ⟨j, v, h, c.2, hv, (componentPairDigit_used_last v cfg h c.1 c.2).symm, ?_⟩
      change ((canonicalForwardSteps v.path c.1 bases) ++ [⟨normalizedRecordDescriptor
        (pathLetterCoord v.path) c.2 (bases (canonicalForwardSteps v.path c.1 bases).length),
        flatTerminalPositions c.2.1⟩])[level]? = _
      rw [List.getElem?_append_right (hLen.symm ▸ le_rfl), hLen, Nat.sub_self, canonical_leaf_descriptor hv h c.2]
      rfl
    · obtain ⟨j', w, hw, p, hwA, hwDigit, hwStep⟩ := ih c.1 k
      refine ⟨j', w, hw, p, hwA, hwDigit.trans ?_, ?_⟩
      · exact (componentPairDigit_used_parent v cfg h c.1 c.2 k).symm
      · change ((canonicalForwardSteps v.path c.1 bases) ++ [⟨normalizedRecordDescriptor
          (pathLetterCoord v.path) c.2 (bases (canonicalForwardSteps v.path c.1 bases).length),
          flatTerminalPositions c.2.1⟩])[k.val]? = _
        rw [List.getElem?_append_left (hLen.symm ▸ k.isLt)]
        exact hwStep

/-- Every descriptor in the direct record path is selected by exactly the component digit
read from the prepared slot, including the final tabulation pair. -/
theorem direct_record_step_pair
    {n J jStar level j : ℕ} {cfg : Configuration jStar} {u : TaskAt n J jStar level j}
    (hu : CanonicalTaskAncestry cfg u) (h : jStar < j) (κ : u.I)
    (a : TabulationAddress u.Alphabet (cfg.stage j h).labels) (bases : ℕ → ℕ) (i : Fin (level + 1)) :
    ∃ (j' : ℕ) (v : TaskAt n J jStar i.val j') (h' : jStar < j')
      (p : TabulationPair v.Alphabet (cfg.stage j' h').labels),
      CanonicalTaskAncestry cfg v ∧
      (cfg.pairCoord h' v.letterCoord p).val =
        componentPairDigit J jStar (level + 1) (u.childComponentCoord cfg h (κ, a.1)).val i ∧
      (directRecordSteps u.path κ a bases)[i.val]? =
        some ⟨normalizedRecordDescriptor v.letterCoord p (bases i.val), flatTerminalPositions p.1⟩ := by
  have hLen := canonical_forward_steps_length hu κ bases
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine ⟨j, u, h, a.1, hu, (componentPairDigit_used_last u cfg h κ a.1).symm, ?_⟩
    unfold directRecordSteps
    simp only [Fin.val_last]
    rw [List.getElem?_append_right (hLen.symm ▸ le_rfl), hLen, Nat.sub_self,
      canonical_leaf_descriptor hu h a.1]
    rfl
  · obtain ⟨j', v, h', p, hv, hvDigit, hvStep⟩ := canonical_forward_step_pair hu κ bases k
    refine ⟨j', v, h', p, hv, hvDigit.trans (componentPairDigit_used_parent u cfg h κ a.1 k).symm, ?_⟩
    unfold directRecordSteps
    rw [List.getElem?_append_left (hLen.symm ▸ k.isLt)]
    exact hvStep

/-- The static row geometry and the runtime word split for the canonical record step. -/
noncomputable def directCanonicalRecordWords (W J jStar count row base : ℕ) (d : RecordDescriptor) :
    Fin 9 → ℕ :=
  let groups := truncationBlocks (J - row * jStar) jStar
  let expanded := expandedSharedWord d.sharedMask d.sharedWord d.recordWidth
  directRecordDescriptorWords d.recordWidth
    (if row = 0 then d.sharedMask % 2 ^ W else d.sharedMask)
    (if row = 0 then expanded % 2 ^ W else directRecordSharedBase base J count row)
    d.geometry groups (lagrangeWidth jStar) d.letterBits
    (directRecordProjectedWidth count row groups) (if row = 0 then expanded / 2 ^ W else 0)

private theorem direct_flat_positions_bound {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (p : Fin labels.count) (i : ℕ) : flatTerminalPositions p i < lagrangeWidth j := by
  unfold flatTerminalPositions
  split
  · exact Fin.isLt _
  · unfold lagrangeWidth
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))

private theorem direct_geometry_flat_positions {j jStar base : ℕ} {labels : TruncationLabels j jStar}
    (t : TruncationConstruction labels) (h : t.Valid) (p : Fin labels.count) {m : ℕ → ℕ}
    (hWords : Block.HoldsList base
      ((decodedPathOfTrace (j - jStar) (t.label p).val).geometryWords jStar) m) :
    ∀ i < truncationBlocks j jStar * lagrangeWidth jStar,
      m (base + truncationBlocks j jStar + i) = flatTerminalPositions p i := by
  obtain ⟨_, _, hPositions⟩ := inverse_decoded_geometry_layout t h p m hWords
  intro i hi
  let z : Fin (truncationBlocks j jStar * lagrangeWidth jStar) := ⟨i, hi⟩
  let q := finProdFinEquiv.symm z
  have hz : q.1.val * lagrangeWidth jStar + q.2.val = i := by
    have he := congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
    change q.2.val + lagrangeWidth jStar * q.1.val = i at he
    simpa only [Nat.add_comm, Nat.mul_comm] using he
  rw [← hz, flat_terminal_positions_apply]
  exact hPositions q.1 q.2

private theorem direct_group_count_le_capacity {J jStar row : ℕ} :
    truncationBlocks (J - row * jStar) jStar + truncationBlocks (J - row * jStar) jStar ≤
      prepComponentGeometryWords J := by
  have h := Nat.pow_le_pow_right two_pos (show J - row * jStar - jStar ≤ J from Nat.sub_le .. |>.trans (Nat.sub_le ..))
  unfold truncationBlocks prepComponentGeometryWords
  rw [pow_succ]
  omega

private theorem direct_input_width_le_capacity {J j : ℕ} (hj : j ≤ J) :
    lagrangeWidth j ≤ prepComponentGeometryWords J :=
  (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hj))

private theorem direct_projected_width_ge {count row groups : ℕ} (hg : 0 < groups) :
    groups ≤ directRecordProjectedWidth count row groups := by
  unfold directRecordProjectedWidth
  split <;> omega

private theorem direct_projected_width_le {count row groups : ℕ} :
    directRecordProjectedWidth count row groups ≤ groups + groups := by
  unfold directRecordProjectedWidth
  split <;> omega


/-- The retained input fields and the typed geometry of one selected record step. -/
structure DirectCanonicalRecordSourceAt (W H J jStar count row base : ℕ) (step : ForwardRecordStep)
    (mem : ℕ → ℕ) : Prop where
  source : DirectRecordSourceAt W H J jStar count row mem
  words : directRecordSourceWords jStar count row (directRecordSourceState H J jStar count row base mem) =
    directCanonicalRecordWords W J jStar count row base step.descriptor
  compact : mem (H + 6 * row + 5) = step.descriptor.sharedWord
  bits : mem (H + 6 * row + 1) = step.descriptor.letterBits
  width : mem (prepComponentHeaderBase H count + 5 * row + 2) = step.descriptor.recordWidth
  input_width : step.descriptor.recordWidth = lagrangeWidth (J - row * jStar)
  letter_bits : step.descriptor.letterBits = alphabetBits jStar row
  width_le : step.descriptor.recordWidth ≤ prepComponentGeometryWords J
  count_eq : truncationBlocks (J - row * jStar) jStar * lagrangeWidth jStar = step.descriptor.positionCount
  geometry_before : step.descriptor.geometry + step.descriptor.positionCount ≤
    prepComponentModuliBase H J jStar count
  positions : ∀ i < step.descriptor.positionCount, mem (step.descriptor.geometry + i) = step.positions i
  positions_lt : ∀ i < step.descriptor.positionCount, step.positions i < step.descriptor.recordWidth
  binary : row = 0 → step.descriptor.letterBits = 1
  mask_width : step.descriptor.sharedMask < 2 ^ step.descriptor.recordWidth

private theorem occupied_direct_record_geometry
    {W H J jStar count slot n j : ℕ} {origin x : Data 144} (hCount : 0 < count)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (tower : Legacy.Statements.lem_tower)
    (a : DirectComponentAncestorsResult W H J jStar count slot count hCount trunc hStar origin x)
    (hValid : x.regs 94 = 1) (i : Fin count) (v : TaskAt n J jStar i.val j) (h : jStar < j)
    (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (hDigit : ((configuration tower trunc hStar).pairCoord h v.letterCoord p).val =
      componentPairDigit J jStar count slot i) :
    let t := certifiedStage trunc hStar h
    let path := decodedPathOfTrace (j - jStar) (t.trace.label p.1).val
    let geometry := prepComponentGeometryBase H J jStar count i.val
    let mask := if i.val = 0 then path.sharedMask % 2 ^ W else path.sharedMask
    Block.HoldsList geometry (path.geometryWords jStar) x.mem ∧
      Block.HoldsList (prepComponentHeaderBase H count + 5 * i.val)
        (componentGeometryHeader jStar (j - jStar) geometry mask).words x.mem ∧
      (i.val = 0 → Block.HoldsList (prepComponentAncestryBase H J jStar count i.val)
        (directRootMaskWords W J
          (componentPairDigit J jStar count slot i % componentSharedRadix J jStar i.val) path) x.mem) := by
  dsimp only
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, hCount⟩ := Fin.ext hi
    subst i
    obtain ⟨_, hGeometry, hHeader, hMasks⟩ := (a.root (by omega) hValid).occupied v tower h p hDigit
    have hj : j = J := by simpa using v.stage_eq
    subst j
    exact ⟨hGeometry, hHeader, fun _ => hMasks⟩
  · obtain ⟨_, hGeometry, hHeader⟩ := (a.rows i (Nat.pos_of_ne_zero hi) i.isLt hValid).occupied v tower h p hDigit
    simp only [hi, ite_false, false_implies, and_true]
    exact ⟨hGeometry, hHeader⟩

/-- An accepted retained component supplies exactly the staged descriptor words and position
array of its normalized canonical pair, including the split binary root. -/
theorem direct_canonical_record_source
    {W H J jStar count slot n j base : ℕ} {origin x : Data 144} (hCount : 0 < count)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (tower : Legacy.Statements.lem_tower)
    (a : DirectComponentAncestorsResult W H J jStar count slot count hCount trunc hStar origin x)
    (hValid : x.regs 94 = 1) (i : Fin count) (v : TaskAt n J jStar i.val j) (h : jStar < j)
    (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (hDigit : ((configuration tower trunc hStar).pairCoord h v.letterCoord p).val =
      componentPairDigit J jStar count slot i)
    (hDigitFit : Fits W (componentPairDigit J jStar count slot i))
    (hRadix : i.val ≠ 0 → Fits W (2 ^ alphabetBits jStar i.val)) :
    DirectCanonicalRecordSourceAt W H J jStar count i.val base
      ⟨normalizedRecordDescriptor v.letterCoord p (directLeafPositionBase H J jStar count i.val),
        flatTerminalPositions p.1⟩ x.mem := by
  let t := certifiedStage trunc hStar h
  let path := decodedPathOfTrace (j - jStar) (t.trace.label p.1).val
  let d := normalizedRecordDescriptor v.letterCoord p (directLeafPositionBase H J jStar count i.val)
  let groups := truncationBlocks j jStar
  let G := prepComponentGeometryBase H J jStar count i.val
  let A := prepComponentHeaderBase H count + 5 * i.val
  obtain ⟨hGeometry, hHeader, hMasks⟩ := occupied_direct_record_geometry hCount trunc hStar tower a hValid i v h p hDigit
  change Block.HoldsList G (path.geometryWords jStar) x.mem at hGeometry
  have ⟨hMask, _, _⟩ := inverse_decoded_geometry_layout t.trace t.trace_valid p.1 x.mem hGeometry
  change path.sharedMask = d.sharedMask at hMask
  have hTop : jStar + (j - jStar) = j := Nat.add_sub_of_le h.le
  have hPosBase : G + 2 ^ (j - jStar) = d.geometry := by
    have hs := v.stage_eq
    unfold d normalizedRecordDescriptor directLeafPositionBase truncationBlocks G
    simp only [hs]
  have hGroups : groups = truncationBlocks (J - i.val * jStar) jStar := by unfold groups; rw [v.stage_eq]
  have hStage : j ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
  have hWidth : lagrangeWidth j ≤ prepComponentGeometryWords J := direct_input_width_le_capacity hStage
  have hCountEq : groups * lagrangeWidth jStar = d.positionCount := rfl
  have hBits : d.letterBits = alphabetBits jStar i.val := alphabet_bits_eq ..
  have hMaskWidth : d.sharedMask < 2 ^ d.recordWidth := word_of_bits_lt _
  have hHeader1 : x.mem (A + 1) = if i.val = 0 then d.sharedMask % 2 ^ W else d.sharedMask := by
    have hh := hHeader.get 1 (by change 1 < 5; decide)
    change x.mem (A + 1) = if i.val = 0 then path.sharedMask % 2 ^ W else path.sharedMask at hh
    rwa [hMask] at hh
  have hHeader2 : x.mem (A + 2) = d.recordWidth := by
    have hh := hHeader.get 2 (by change 2 < 5; decide)
    change x.mem (A + 2) = lagrangeWidth (jStar + (j - jStar)) at hh
    rwa [hTop] at hh
  have hHeader3 : x.mem (A + 3) = d.geometry := hPosBase ▸ (hHeader.get 3 (by change 3 < 5; decide))
  have hGroupsWord : x.mem (H + 6 * i.val + 2) = groups := by
    have hh := a.component i 2
    change x.mem (H + 6 * i.val + 2) = truncationBlocks (J - i.val * jStar) jStar at hh
    exact hh.trans hGroups.symm
  have hBitsWord : x.mem (H + 6 * i.val + 1) = d.letterBits := by
    have hh := a.component i 1
    change x.mem (H + 6 * i.val + 1) = alphabetBits jStar i.val at hh
    exact hh.trans hBits.symm
  have hCompactEq : componentPairDigit J jStar count slot i % componentSharedRadix J jStar i.val = d.sharedWord := by
    have hShared := (canonicalComponentPair_split v tower trunc hStar h p).2
    rw [shared_word_code_eq_digits, TwoBuild.listCode_binaryDigits_of_lt (packedSharedCode v.letterCoord _ p.2).isLt,
      hDigit] at hShared
    exact hShared
  have hCompactWord : x.mem (H + 6 * i.val + 5) = d.sharedWord := (a.component i 5).trans hCompactEq
  have hGeometryEnd : d.geometry + d.positionCount ≤ prepComponentModuliBase H J jStar count := by
    rw [← hPosBase, ← hCountEq]
    exact prep_component_terminal_geometry_end (H := H) i hStage h.le
  have hGeomPositions : ∀ k < d.positionCount, x.mem (d.geometry + k) = flatTerminalPositions p.1 k := by
    rw [← hPosBase, ← hCountEq]
    exact direct_geometry_flat_positions t.trace t.trace_valid p.1 hGeometry
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hCompactWord, hBitsWord, hHeader2,
    congrArg lagrangeWidth v.stage_eq, hBits, hWidth, hGroups.symm ▸ hCountEq,
    hGeometryEnd, hGeomPositions, fun k _ => direct_flat_positions_bound p.1 k, ?_, hMaskWidth⟩
  · change x.mem (A + 2) ≤ prepComponentGeometryWords J
    rw [hHeader2]
    exact hWidth
  · rw [hGroupsWord, hGroups]
    exact direct_group_count_le_capacity
  · intro _
    rw [hCompactWord, ← hCompactEq]
    exact hDigitFit.of_le (Nat.mod_le ..)
  · intro hi
    rw [hBitsWord, hBits]
    exact hRadix hi
  · rw [direct_record_source_words_at]
    change directRecordDescriptorWords (x.mem (A + 2)) (x.mem (A + 1)) _ (x.mem (A + 3))
      (x.mem (H + 6 * i.val + 2)) _ (x.mem (H + 6 * i.val + 1)) _ _ =
      directCanonicalRecordWords W J jStar count i.val base d
    rw [hHeader1, hHeader2, hHeader3, hGroupsWord, hBitsWord, hGroups]
    unfold directCanonicalRecordWords
    by_cases hi : i.val = 0
    · have hm := hMasks hi
      have hStageEq : j = J := by rw [v.stage_eq, hi, Nat.zero_mul, Nat.sub_zero]
      have hExp3 := hm.get 3 (by change 3 < 5; decide)
      have hExp4 := hm.get 4 (by change 4 < 5; decide)
      change x.mem (prepComponentAncestryBase H J jStar count i.val + 3) =
        expandedSharedWord path.sharedMask
          (componentPairDigit J jStar count slot i % componentSharedRadix J jStar i.val) (lagrangeWidth J) % 2 ^ W
        at hExp3
      change x.mem (prepComponentAncestryBase H J jStar count i.val + 4) =
        expandedSharedWord path.sharedMask
          (componentPairDigit J jStar count slot i % componentSharedRadix J jStar i.val) (lagrangeWidth J) / 2 ^ W
        at hExp4
      have hDWidth : lagrangeWidth J = d.recordWidth := by
        change lagrangeWidth J = lagrangeWidth j
        rw [hStageEq]
      rw [hMask, hCompactEq, hDWidth, hi] at hExp3 hExp4
      simp only [hi, ite_true]
      rw [hExp3, hExp4]
    · simp only [hi, ite_false]
  · intro hi
    rw [hBits, hi]
    exact pow_zero _


/-- The descriptor and shared interval of a written row precede the first record buffer. -/
theorem direct_record_row_intervals {J count row base : ℕ} (hi : row < count) :
    base + 9 * row + 9 ≤ directRecordWorkspaceBuffer base J count false ∧
      directRecordSharedBase base J count row + prepComponentGeometryWords J ≤
        directRecordWorkspaceBuffer base J count false := by
  have hMul := Nat.mul_le_mul_right (prepComponentGeometryWords J) hi
  rw [Nat.succ_mul] at hMul
  unfold directRecordWorkspaceBuffer directRecordSharedBase
  change _ ≤ base + 9 * count + count * prepComponentGeometryWords J ∧
    _ ≤ base + 9 * count + count * prepComponentGeometryWords J
  omega

/-- The two record buffers are adjacent and consume exactly the reserved scratch. -/
theorem direct_record_workspace_buffers {W L J count base : ℕ} {x : Data 64} {keep : ℕ → Prop}
    (hA : x.regs 55 = directRecordWorkspaceBuffer base J count false)
    (hB : x.regs 56 = directRecordWorkspaceBuffer base J count true)
    (hFit : Fits W L) (hEnd : directRecordWorkspaceEnd base J count ≤ L)
    (hKeep : ∀ p, keep p → p < directRecordWorkspaceBuffer base J count false ∨
      directRecordWorkspaceEnd base J count ≤ p) :
    DirectRecordBuffers W L keep (prepComponentGeometryWords J) x := by
  have hAdj : x.regs 55 + prepComponentGeometryWords J = x.regs 56 := by
    rw [hA, hB]
    unfold directRecordWorkspaceBuffer directRecordSharedBase
    rw [show count + false.toNat = count from rfl, show true.toNat = 1 from rfl, Nat.add_mul, Nat.one_mul]
    omega
  have hEnd' : x.regs 56 + prepComponentGeometryWords J = directRecordWorkspaceEnd base J count := by
    rw [hB]
    unfold directRecordWorkspaceBuffer directRecordWorkspaceEnd directRecordSharedBase
    rw [show true.toNat = 1 from rfl, show count + 2 = (count + 1) + 1 by omega,
      Nat.add_mul (count + 1), Nat.one_mul]
    omega
  refine ⟨hAdj.le, hEnd'.symm ▸ hFit.of_le hEnd, hEnd'.symm ▸ hEnd, ?_⟩
  intro p hp
  rw [hA, hEnd']
  exact hKeep p hp

/-- A retained canonical row and its staged image supply the loader fields and contracts.
All reads are before the mutable record buffers. -/
theorem DirectCanonicalRecordSourceAt.loader_ready
    {W H J jStar count row base : ℕ} {step : ForwardRecordStep} {source dest : ℕ → ℕ}
    {x : Data 64} (h : DirectCanonicalRecordSourceAt W H J jStar count row base step source)
    (hTable : DirectRecordDescriptorAt H J jStar count row base source dest)
    (hrow : row < count) (hBefore : prepComponentModuliBase H J jStar count ≤ base)
    (hMem : ∀ p < base, dest p = source p)
    (hScan : ∀ p < directRecordWorkspaceBuffer base J count false, x.mem p = dest p)
    (hTableBase : x.regs 54 = base) (hA : x.regs 55 = directRecordWorkspaceBuffer base J count false)
    (hW : 0 < W) (hDigitWidth : alphabetBits jStar row * lagrangeWidth jStar ≤ W)
    (hNarrow : row ≠ 0 → lagrangeWidth (J - row * jStar) ≤ W) :
    let words := directCanonicalRecordWords W J jStar count row base step.descriptor
    Block.HoldsList (x.regs 54 + 9 * row) (List.ofFn words) x.mem ∧
    DirectRecordProjectionRow W (prepComponentGeometryWords J) step words x ∧
    (row = 0 → DirectRecordRootRow W step words) ∧
    (row ≠ 0 → DirectRecordDescendantShared W step words x) := by
  dsimp only
  let groups := truncationBlocks (J - row * jStar) jStar
  let words := directCanonicalRecordWords W J jStar count row base step.descriptor
  change Block.HoldsList (x.regs 54 + 9 * row) (List.ofFn words) x.mem ∧
    DirectRecordProjectionRow W (prepComponentGeometryWords J) step words x ∧
    (row = 0 → DirectRecordRootRow W step words) ∧
    (row ≠ 0 → DirectRecordDescendantShared W step words x)
  have h0 : words 0 = step.descriptor.recordWidth := rfl
  have h1 : words 1 = if row = 0 then step.descriptor.sharedMask % 2 ^ W else step.descriptor.sharedMask := rfl
  have h2 : words 2 = if row = 0 then
      expandedSharedWord step.descriptor.sharedMask step.descriptor.sharedWord step.descriptor.recordWidth % 2 ^ W
      else directRecordSharedBase base J count row := rfl
  have h3 : words 3 = step.descriptor.geometry := rfl
  have h4 : words 4 = groups := rfl
  have h5 : words 5 = lagrangeWidth jStar := rfl
  have h6 : words 6 = step.descriptor.letterBits := rfl
  have h7 : words 7 = directRecordProjectedWidth count row groups := rfl
  have h8 : words 8 = if row = 0 then
      expandedSharedWord step.descriptor.sharedMask step.descriptor.sharedWord step.descriptor.recordWidth / 2 ^ W
      else 0 := rfl
  obtain ⟨hDescEnd, hSharedEnd⟩ := direct_record_row_intervals (J := J) (base := base) hrow
  have hAlo : base ≤ directRecordWorkspaceBuffer base J count false := by
    unfold directRecordWorkspaceBuffer directRecordSharedBase
    omega
  have hWidthPos : 0 < alphabetBits jStar row := by
    unfold alphabetBits lagrangeWidth
    exact Nat.pow_pos (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _)))
  have hGroupFit : Fits W (lagrangeWidth jStar) :=
    ((Nat.le_mul_of_pos_left _ hWidthPos).trans hDigitWidth).trans_lt Nat.lt_two_pow_self
  have hGeomEnd : step.descriptor.geometry + step.descriptor.positionCount ≤ base :=
    h.geometry_before.trans hBefore
  have hCells : ∀ p < base, x.mem p = source p := fun p hp =>
    (hScan p (hp.trans_le hAlo)).trans (hMem p hp)
  have hSrcWords := hTable.words
  rw [h.words] at hSrcWords
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTableBase]
    apply hSrcWords.frame
    intro p _ hp
    rw [List.length_ofFn] at hp
    exact hScan p (hp.trans_le hDescEnd)
  · refine ⟨hW, h0, h3, ?_, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h4, h5]
      exact h.count_eq
    · rw [h4, h7]
      exact direct_projected_width_ge (Nat.two_pow_pos _)
    · rw [h0]
      exact h.width_le
    · rw [h7]
      exact direct_projected_width_le.trans direct_group_count_le_capacity
    · rw [h6, h.letter_bits, h5]
      exact hDigitWidth
    · rw [h5]
      exact hGroupFit
    · rw [h3, h4, h5, h.count_eq, hA]
      exact hGeomEnd.trans hAlo
    · intro i hi
      rw [h4, h5, h.count_eq] at hi
      rw [h3, hCells _ ((Nat.add_lt_add_left hi _).trans_le hGeomEnd)]
      exact h.positions i hi
    · rw [h0, h4, h5, h.count_eq]
      exact h.positions_lt
  · intro hr
    exact ⟨h.binary hr, h.mask_width, by simp only [h1, hr, ite_true],
      by simp only [h2, hr, ite_true], by simp only [h8, hr, ite_true]⟩
  · intro hr
    have hMask : words 1 = step.descriptor.sharedMask := by simp only [h1, hr, ite_false]
    have hShared : words 2 = directRecordSharedBase base J count row := by simp only [h2, hr, ite_false]
    refine ⟨hMask, ?_, ?_, ?_⟩
    · rw [hMask]
      exact h.mask_width.trans_le (Nat.pow_le_pow_right two_pos (h.input_width.symm ▸ hNarrow hr))
    · rw [hShared, h0, hA]
      exact (Nat.add_le_add_left h.width_le _).trans hSharedEnd
    · intro i hi _
      let k := sharedRank (words 1) i
      have hk := (shared_rank_le (words 1) i).trans_lt hi
      have hk' : k < step.descriptor.recordWidth := h0 ▸ hk
      have hRead : directRecordSharedBase base J count row + k < directRecordWorkspaceBuffer base J count false :=
        (Nat.add_lt_add_left (hk'.trans_le h.width_le) _).trans_le hSharedEnd
      rw [hShared, h6]
      change x.mem (directRecordSharedBase base J count row + k) =
        recordDigit step.descriptor.sharedWord step.descriptor.letterBits k
      rw [hScan _ hRead]
      have hh := hTable.digits hr
      rw [h.width, h.compact, h.bits] at hh
      exact hh k hk'


/-- The canonical source relation for every retained row of a selected forward path. -/
def DirectCanonicalRecordSources (W H J jStar count base : ℕ) (steps : List ForwardRecordStep)
    (mem : ℕ → ℕ) : Prop :=
  ∀ row < count, ∃ step, steps[row]? = some step ∧
    DirectCanonicalRecordSourceAt W H J jStar count row base step mem

/-- From an occupied prepared component, collect the actual root-to-final record steps. -/
theorem direct_canonical_record_sources
    {W H n J jStar level j slot base : ℕ} {origin x : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (tower : Legacy.Statements.lem_tower)
    (a : DirectComponentAncestorsResult W H J jStar (level + 1) slot (level + 1)
      (Nat.succ_pos _) trunc hStar origin x)
    (hValid : x.regs 94 = 1)
    (v : TaskAt n J jStar level j) (h : jStar < j)
    (hv : CanonicalTaskAncestry (configuration tower trunc hStar) v)
    (κ : v.I) (address : TabulationAddress v.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (hSlot : (v.childComponentCoord (configuration tower trunc hStar) h (κ, address.1)).val = slot)
    (hComp : Fits W (2 ^ componentBits J jStar (level + 1)))
    (hRadix : ∀ row ≤ level, 0 < row → Fits W (2 ^ alphabetBits jStar row)) :
    DirectCanonicalRecordSources W H J jStar (level + 1) base
      (directRecordSteps v.path κ address (directLeafPositionBase H J jStar (level + 1))) x.mem := by
  intro row hr
  let i : Fin (level + 1) := ⟨row, hr⟩
  let bases := directLeafPositionBase H J jStar (level + 1)
  obtain ⟨j', u, h', p, _, hDigit, hGet⟩ := direct_record_step_pair hv h κ address bases i
  rw [hSlot] at hDigit
  have hFit : Fits W (componentPairDigit J jStar (level + 1) slot i) :=
    hComp.of_le ((component_pair_digit_lt J jStar (level + 1) slot i).le.trans
      (component_pair_radix_le J jStar (level + 1) i))
  exact ⟨_, hGet, direct_canonical_record_source (Nat.succ_pos _) trunc hStar tower a hValid i u h' p
    hDigit hFit (fun hi => hRadix row (by omega) (Nat.pos_of_ne_zero hi))⟩

/-- Materialize a canonical source relation in the descriptor workspace. -/
theorem direct_canonical_record_table_execBounded
    {W L H J jStar count slot base : ℕ} {steps : List ForwardRecordStep} {x : Data 144}
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x) (hBase : x.regs 124 = base)
    (hJ : 3 ≤ J) (hj : jStar ≤ J)
    (hSource : DirectCanonicalRecordSources W H J jStar count base steps x.mem)
    (hBefore : prepComponentModuliBase H J jStar count ≤ base)
    (hFit : Fits W L) (hEnd : directRecordWorkspaceEnd base J count ≤ L) :
    ∃ y, ExecBounded W L (directRecordDescriptorTableCode jStar count) x y
        (directRecordDescriptorTableTime J count) ∧
      DirectRecordDescriptorTableAt H J jStar count base x y :=
  direct_record_descriptor_table_execBounded hLayout hBase hJ hj
    (fun i hi => by obtain ⟨_, _, h⟩ := hSource i hi; exact h.source) hBefore hFit hEnd

/-- Install an indexed row contract in a scan state whose protected prefix is still the
prepared descriptor image. -/
theorem direct_canonical_record_table_loader_ready
    {W H J jStar count row base : ℕ} {steps : List ForwardRecordStep} {step : ForwardRecordStep}
    {origin y : Data 144} {x : Data 64}
    (hSource : DirectCanonicalRecordSources W H J jStar count base steps origin.mem)
    (hTable : DirectRecordDescriptorTableAt H J jStar count base origin y)
    (hrow : row < count) (hStep : steps[row]? = some step)
    (hBefore : prepComponentModuliBase H J jStar count ≤ base)
    (hScan : ∀ p < directRecordWorkspaceBuffer base J count false, x.mem p = y.mem p)
    (hBase : x.regs 54 = base) (hA : x.regs 55 = directRecordWorkspaceBuffer base J count false)
    (hW : 0 < W) (hDigitWidth : alphabetBits jStar row * lagrangeWidth jStar ≤ W)
    (hNarrow : row ≠ 0 → lagrangeWidth (J - row * jStar) ≤ W) :
    let words := directCanonicalRecordWords W J jStar count row base step.descriptor
    Block.HoldsList (x.regs 54 + 9 * row) (List.ofFn words) x.mem ∧
    DirectRecordProjectionRow W (prepComponentGeometryWords J) step words x ∧
    (row = 0 → DirectRecordRootRow W step words) ∧
    (row ≠ 0 → DirectRecordDescendantShared W step words x) := by
  obtain ⟨s, hs, h⟩ := hSource row hrow
  rw [hStep, Option.some.injEq] at hs
  subst s
  exact h.loader_ready (hTable.descriptors row hrow) hrow hBefore
    (fun p hp => hTable.memory p (Or.inl hp)) hScan hBase hA hW hDigitWidth hNarrow

open private direct_descriptor_component_bounds direct_record_source_fields_frame
  DirectRecordSourceAt.frame from DesignPIR.Lib.RTreeTime.DirectRecordDescriptors

/-- Later preparation stages can retain the complete descriptor source by preserving
the component geometry and digit rows below the modulus table. -/
theorem DirectCanonicalRecordSources.frame {W H J jStar count base : ℕ} {steps : List ForwardRecordStep}
    {m m' : ℕ → ℕ} (h : DirectCanonicalRecordSources W H J jStar count base steps m)
    (hJ : 3 ≤ J) (hFrame : ∀ p < prepComponentModuliBase H J jStar count, m' p = m p) :
    DirectCanonicalRecordSources W H J jStar count base steps m' := by
  intro row hr
  obtain ⟨step, hStep, hRow⟩ := h row hr
  obtain ⟨hc, hh, _⟩ := direct_descriptor_component_bounds (H := H) (jStar := jStar) hr hJ
  refine ⟨step, hStep, DirectRecordSourceAt.frame hRow.source hr hJ hFrame,
    (direct_record_source_fields_frame hr hJ hFrame).trans hRow.words,
    (hFrame _ (by omega)).trans hRow.compact, (hFrame _ (by omega)).trans hRow.bits,
    (hFrame _ (by omega)).trans hRow.width, hRow.input_width, hRow.letter_bits, hRow.width_le,
    hRow.count_eq, hRow.geometry_before, ?_, hRow.positions_lt, hRow.binary, hRow.mask_width⟩
  intro k hk
  exact (hFrame _ ((Nat.add_lt_add_left hk _).trans_le hRow.geometry_before)).trans (hRow.positions k hk)

end DesignPIR.Lib.RTreeTime
