import DesignPIR.Lib.TreeServers.AnswerInputBlocks
import DesignPIR.Lib.TreeServers.CanonicalProbe
import DesignPIR.Lib.TreeServers.LeafScalarProbe

/-! Finish one occupied leaf component by scanning the original database. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeMain TwoServers

open Classical in
/-- The typed terminal address whose summary words the preparation has computed. -/
noncomputable def directLeafTerminalAddress {n J jStar level j : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) :
    TabulationAddress u.Alphabet (cfg.stage j h).labels :=
  tabulationReadAddress (u.summaries cfg h)
    (u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
      (fun s => query ((u.leafLayout cfg h).queryCoord s))) p

private noncomputable abbrev directLeafScanInput {j jStar μ : ℕ} (x : Data 76)
    (words : Fin (truncationBlocks j jStar) → Bits μ) : Data 68 :=
  (x.comap (Fin.castAdd 8)).set 67 (recordCode leafSummaryCode words).val

open Classical in
/-- The prepared summary words, coefficient and fitted tables for the occupied direct probe. -/
structure DirectLeafProbeReady {n J jStar level j : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (W L : ℕ) (x : Data 76)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    (bases : ℕ → ℕ) (geometry : ℕ) (ζ : Fin (truncationBlocks j jStar) → StageField jStar) : Prop where
  summary_count : x.regs 69 = truncationBlocks j jStar
  summary_width : x.regs 70 = summaryLength jStar (Fintype.card u.Alphabet)
  summary_fit : Fits W (x.regs 68 + truncationBlocks j jStar)
  summary_bound : x.regs 68 + truncationBlocks j jStar ≤ L
  offset_fit : Fits W (summaryLength jStar (Fintype.card u.Alphabet) * truncationBlocks j jStar)
  summary_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 68 + ν.val) =
    (leafSummaryCode ((directLeafTerminalAddress u cfg h query κ p).2 ν)).val
  weight : x.regs 75 = (u.task.decodingCoefficient u.arity_le u.diamond o κ
    (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s.val).val
  forward : ForwardRecordStream W L (x.regs 63) x.mem (canonicalForwardSteps u.path κ bases)
  descriptors_fit : Fits W (x.regs 63 + 6 * (level + 1))
  descriptors_bound : x.regs 63 + 6 * (level + 1) ≤ L
  descriptor : Block.HoldsList (x.regs 63 + 6 * level)
    (normalizedRecordDescriptor u.letterCoord p geometry).words x.mem
  geometry_fit : FittedRecordDescriptor W L (normalizedRecordDescriptor u.letterCoord p geometry)
    (flatTerminalPositions p.1) x.mem
  terminal_count : x.regs 64 = truncationBlocks j jStar
  answer_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 65 + ν.val) =
    terminalAnswerMask (((cfg.stage j h).labels.path p.1).terminalAnswerSet ν)
  scalar_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 66 + ν.val) = stageWord jStar (ζ ν)
  answer_bound : x.regs 65 + truncationBlocks j jStar ≤ L
  scalar_bound : x.regs 66 + truncationBlocks j jStar ≤ L
  answer_fit : Fits W (x.regs 65 + truncationBlocks j jStar)
  scalar_fit : Fits W (x.regs 66 + truncationBlocks j jStar)
  offset_width : summaryLength jStar (Fintype.card u.Alphabet) * truncationBlocks j jStar ≤ W
  terminal_width : (pathLetterBits u.path * lagrangeWidth jStar) * truncationBlocks j jStar ≤ W
  stage_width : stageFieldDegree jStar < W
  coefficient_fit : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card u.Alphabet)
    (pathLetterBits u.path * lagrangeWidth jStar))
  terminal_function : ∀ ν c, (cfg.stage j h).data.functional p.1 ν c = stageProjection jStar (ζ ν * c)

/-- Cost of packing the summary and scanning the database, with one final bank copy. -/
noncomputable def directLeafProbeTime {n J jStar level j : ℕ} (u : TaskAt n J jStar level j)
    (κ : u.I) (bases : ℕ → ℕ) : ℕ :=
  8 * truncationBlocks j jStar + 6 +
    (n * (9 + forwardRecordPathTime (canonicalForwardSteps u.path κ bases) +
      preparedProbeTime j jStar (Fintype.card u.Alphabet) (pathLetterBits u.path) + 14) + 5) + 1

/-- A fixed program handles every occupied component at this cutoff and level. -/
noncomputable def directLeafScalarProbeCode {r jStar : ℕ} (bank : Fin 64 → Fin r)
    (native : Fin 76 → Fin r) (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (level : ℕ) : Code Basis.standard r :=
  bankedLeafScalarProbeCode bank native 2
    (packedDirectProbeCode (canonicalDirectDatabaseProbeCode tower trunc hj level))

open Classical in
private theorem direct_leaf_native_probe_execBounded {n J jStar level j W L : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar)
    (u : TaskAt n J jStar level j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hj) u) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    (bases : ℕ → ℕ) (geometry : ℕ) (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    {x : Data 76} (hReady : DirectLeafProbeReady u (configuration tower trunc hj) h W L x
      query κ p o s bases geometry ζ)
    (hW : 0 < W) (hN : Fits W n) (hLength : x.regs 1 = n)
    (hDB : Block.HoldsList (x.regs 0) (pack W db) x.mem)
    (hDBFit : ∀ i : Fin n, Fits W (x.regs 0 + i.val / W))
    (hDBBound : ∀ i : Fin n, x.regs 0 + i.val / W < L) :
    ∃ y, ExecBounded W L (packedDirectProbeCode (canonicalDirectDatabaseProbeCode tower trunc hj level))
        x y (directLeafProbeTime u κ bases - 1) ∧
      y.regs 2 = (componentContribution u.task u.arity_le u.diamond
        ((configuration tower trunc hj).stage j h) (u.leafLayout (configuration tower trunc hj) h)
        (directLeafProbe u.task u.arity_le u.path ((configuration tower trunc hj).stage j h)
          (u.summaries (configuration tower trunc hj) h) (u.leafLayout (configuration tower trunc hj) h) db query)
        ((u.leafLayout (configuration tower trunc hj) h).componentCoord (κ, p))
        ((u.leafLayout (configuration tower trunc hj) h).answerCoord (o, s))).val ∧ y.mem = x.mem := by
  let cfg := configuration tower trunc hj
  let : Nonempty u.Alphabet := ⟨u.diamond⟩
  let a := directLeafTerminalAddress u cfg h query κ p
  have ha : a.1 = p := rfl
  let z := directLeafScanInput (j := j) (jStar := jStar) x a.2
  have hzBase : z.regs (scanDatabaseReg 59 0) = x.regs 0 := rfl
  have hzLength : z.regs (scanDatabaseReg 59 1) = x.regs 1 := rfl
  have hzForward : (z.comap (scanOracleBank 59)).regs 54 = x.regs 63 := rfl
  have hTables : DirectOracleTables W L (pathLetterCoord u.path) a.1 a.2 ζ
      (z.comap (scanOracleBank 59)) := by
    rw [ha]
    refine ⟨hReady.terminal_count, ?_, hReady.answer_mem, hReady.scalar_mem,
      hReady.answer_bound, hReady.scalar_bound, hReady.answer_fit, hReady.scalar_fit,
      hReady.offset_width, hReady.terminal_width, hReady.stage_width, hReady.coefficient_fit⟩
    change ((x.comap (Fin.castAdd 8)).set 67 (recordCode leafSummaryCode a.2).val).regs 67 = _
    exact Data.set_regs_self ..
  have hfun : ∀ ν c, (cfg.stage j h).data.functional a.1.1 ν c = stageProjection jStar (ζ ν * c) := by
    rw [ha]
    exact hReady.terminal_function
  have hSteps := canonical_forward_steps_length hu κ bases
  have hDesc := canonical_leaf_descriptor (base := geometry) hu h p
  have hScan := direct_database_probe_execBounded (x := z) u.path κ (cfg.stage j h).data
    (cfg.summaryLayout u.letterCoord) a db bases geometry ζ hW hN (hzLength.trans hLength)
    (fun i => by rw [hzBase]; exact hDBFit i) (fun i => by rw [hzBase]; exact hDBBound i)
    (by rw [hzBase]; exact hDB) (canonical_path_root_record hu)
    (by rw [hzForward]; exact hReady.forward)
    (by rw [hzForward, hSteps]; exact hReady.descriptors_fit)
    (by rw [hzForward, hSteps]; exact hReady.descriptors_bound)
    (by rw [hzForward, hSteps, ha, hDesc]; exact hReady.descriptor)
    (by rw [ha, hDesc]; exact hReady.geometry_fit)
    hTables hfun
  dsimp only at hScan
  rw [canonical_direct_database_probe_code_eq tower trunc hj hu κ bases] at hScan
  have hProbe := packed_direct_probe_execBounded (x := x)
    (canonicalDirectDatabaseProbeCode tower trunc hj level) a.2
    (directProbe u.task u.path (u.summaries cfg h) db κ a)
    (u.task.decodingCoefficient u.arity_le u.diamond o κ
      (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s.val)
    hW rfl hReady.summary_count hReady.summary_width hReady.weight hReady.summary_fit
    hReady.summary_bound hReady.offset_fit hReady.offset_width hReady.summary_mem hScan
  obtain ⟨y, hy, hyBit, hyMem⟩ := hProbe
  refine ⟨y, ?_, ?_, hyMem⟩
  · simpa only [directLeafProbeTime, Nat.add_sub_cancel] using hy
  · rw [component_contribution_apply]
    exact hyBit

open Classical in
/-- Finish an occupied component in a disjoint bank, keeping the original fold frame
and transferring the exact weighted bit into fold register 4. -/
theorem direct_leaf_scalar_probe_execBounded {n jStar level j W L r b : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hj) u) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hj).stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    (bases : ℕ → ℕ) (geometry : ℕ) (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    {bank : Fin 64 → Fin r} {native : Fin 76 → Fin r} (hBank : bank.Injective)
    (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)}
    {x : Data r}
    (hx : LeafScalarFrame (W := W) bank .direct (n :: b :: (pack W query ++ pack W db)) value i x)
    (hReady : DirectLeafProbeReady u (configuration tower trunc hj) h W L (x.comap native)
      query κ p o s bases geometry ζ)
    (hW : 0 < W) (hN : Fits W n) (hLength : x.regs (native 1) = x.regs (bank 26))
    (hBase : x.regs (native 0) = x.regs (bank 28))
    (hFit : Fits W (answerLeafHeader .direct W n jStar level))
    (hBelow : answerLeafHeader .direct W n jStar level ≤ L) :
    ∃ y, ExecBounded W L (directLeafScalarProbeCode bank native tower trunc hj level)
        x y (directLeafProbeTime u κ bases) ∧
      LeafScalarFrame (W := W) bank .direct (n :: b :: (pack W query ++ pack W db)) value i y ∧
      y.regs (bank 4) = (componentContribution u.task u.arity_le u.diamond
        ((configuration tower trunc hj).stage j h) (u.leafLayout (configuration tower trunc hj) h)
        (directLeafProbe u.task u.arity_le u.path ((configuration tower trunc hj).stage j h)
          (u.summaries (configuration tower trunc hj) h) (u.leafLayout (configuration tower trunc hj) h) db query)
        ((u.leafLayout (configuration tower trunc hj) h).componentCoord (κ, p))
        ((u.leafLayout (configuration tower trunc hj) h).answerCoord (o, s))).val ∧ y.mem = x.mem := by
  have hInput := hx.input_frame.holds_packed_inputs (L := L) (show ServerSetupMode.direct ≠ .prep by simp)
    hW (query := query) (payload := db) rfl rfl hFit hBelow
  have hProbe := direct_leaf_native_probe_execBounded tower trunc hj u hu h db query κ p o s
    bases geometry ζ hReady hW hN (hLength.trans hx.input_frame.registers.databaseLength)
    (hBase.symm ▸ hInput.payload_holds)
    (fun k => hBase.symm ▸ (hInput.payload_bit_address hW k).1)
    (fun k => hBase.symm ▸ (hInput.payload_bit_address hW k).2)
  have hRun := banked_leaf_scalar_probe_execBounded hBank hNative hSep hx hProbe
  have hTime : directLeafProbeTime u κ bases - 1 + 1 = directLeafProbeTime u κ bases := by
    unfold directLeafProbeTime
    simp
  simpa only [hTime, directLeafScalarProbeCode] using hRun

/-- The numeric padded slot viewed at the typed layout length. -/
abbrev directLeafSlot {n jStar level : ℕ} (slot : Fin (answerLeafComponents n jStar level)) :
    Fin (depirLevelBounds (firstTreeStage n) jStar (level + 1)).componentCount :=
  Fin.cast (component_count_eq_two_pow ..).symm slot

/-- The exact contribution at each padded slot and answer coordinate of the canonical leaf. -/
noncomputable def directLeafComponentContribution {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (slot : Fin (answerLeafComponents n jStar level)) : Bits (answerLeafLength n jStar level) :=
  componentContribution u.task u.arity_le u.diamond (cfg.stage j h) (u.leafLayout cfg h)
    (directLeafProbe u.task u.arity_le u.path (cfg.stage j h) (u.summaries cfg h) (u.leafLayout cfg h) db query)
    (directLeafSlot slot)

/-- A flattened direct fold enumerates the padded component slots before installing the answer. -/
noncomputable def directLeafFlattenedContribution {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) :
    ℕ → Contribution (answerLeafLength n jStar level) :=
  flattenedLeafContribution (output_count_pos ..) (directLeafComponentContribution u cfg h db query)

/-- The state on the occupied branch has the selected component's exact inputs and a
bound independent of the component index. -/
def DirectLeafOccupied {n jStar level j W L T r : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 76 → Fin r)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)) (x : Data r) : Prop :=
  let layout := u.leafLayout cfg h
  let (o, s) := layout.answerCoord.symm i.modNat
  ∃ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (bases : ℕ → ℕ) (geometry : ℕ) (ζ : Fin (truncationBlocks j jStar) → StageField jStar),
    directLeafSlot i.divNat = layout.componentCoord (κ, p) ∧
    x.regs (native 0) = x.regs (bank 28) ∧ x.regs (native 1) = x.regs (bank 26) ∧
    DirectLeafProbeReady u cfg h W L (x.comap native) query κ p o s bases geometry ζ ∧
    directLeafProbeTime u κ bases ≤ T

/-- The common preparation preserves the leaf frame and distinguishes occupied slots
from padding while providing the data needed by the direct reader. -/
def DirectLeafPreparation {n jStar level j b W L Tprep Tprobe r : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 76 → Fin r) (component valid : Fin r)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (prepare : Code Basis.standard r) : Prop :=
  let value := directLeafFlattenedContribution u cfg h db query
  let input := n :: b :: (pack W query ++ pack W db)
  ∀ i x, LeafScalarFrame (W := W) bank .direct input value i x →
    x.regs component = i.divNat.val →
    ∃ y, ExecBounded W L prepare x y Tprep ∧ LeafScalarFrame (W := W) bank .direct input value i y ∧
      (y.regs valid = 1 → DirectLeafOccupied (W := W) (L := L) (T := Tprobe) u cfg h bank native query i y) ∧
      (y.regs valid ≠ 1 → directLeafSlot i.divNat ∉ Set.range (u.leafLayout cfg h).componentCoord)

open Classical in
/-- The direct callback runs the common preparation, emits the occupied contribution
or zero, and preserves the input and the accumulated answer. -/
theorem direct_leaf_callback_of_preparation {n jStar level j b W L Tprep Tprobe r : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hj) u) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 76 → Fin r) (component valid : Fin r)
    (hBank : bank.Injective) (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    (hComponent : ∀ k, bank k ≠ component)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (prepare : Code Basis.standard r)
    (hW : 0 < W) (hN : Fits W n)
    (hFit : Fits W (answerLeafHeader .direct W n jStar level))
    (hBelow : answerLeafHeader .direct W n jStar level ≤ L)
    (hCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hPrepare : DirectLeafPreparation (b := b) (W := W) (L := L) (Tprep := Tprep) (Tprobe := Tprobe)
      u (configuration tower trunc hj) h bank native component valid db query prepare) :
    AnswerLeafCallbackInBank bank .direct W L n jStar level (Tprep + Tprobe + 5)
      (n :: b :: (pack W query ++ pack W db))
      (directLeafFlattenedContribution u (configuration tower trunc hj) h db query)
      (leafScalarCode bank component valid prepare (directLeafScalarProbeCode bank native tower trunc hj level)) := by
  let cfg := configuration tower trunc hj
  let f := directLeafComponentContribution u cfg h db query
  apply leaf_scalar_callback_of_prepared bank hBank component valid hComponent .direct _
    (output_count_pos ..) f prepare _ (DirectLeafOccupied (W := W) (L := L) (T := Tprobe) u cfg h bank native query) hCount
  · intro i x hx hSlot
    obtain ⟨y, hy, hyFrame, hyUsed, hyPadding⟩ := hPrepare i x hx hSlot
    refine ⟨y, hy, hyFrame, hyUsed, fun hUnused => ?_⟩
    change directLeafComponentContribution u cfg h db query i.divNat i.modNat = 0
    unfold directLeafComponentContribution componentContribution
    rw [dite_eq_right (hyPadding hUnused)]
  · intro i x hx hOccupied
    let layout := u.leafLayout cfg h
    let o := (layout.answerCoord.symm i.modNat).1
    let s := (layout.answerCoord.symm i.modNat).2
    have ho : layout.answerCoord.symm i.modNat = (o, s) := rfl
    have hCoord : layout.answerCoord (o, s) = i.modNat :=
      (congrArg layout.answerCoord ho).symm.trans (layout.answerCoord.apply_symm_apply i.modNat)
    unfold DirectLeafOccupied at hOccupied
    change (let (o, s) := layout.answerCoord.symm i.modNat; _) at hOccupied
    rw [ho] at hOccupied
    obtain ⟨κ, p, bases, geometry, ζ, hSlot, hBase, hLength, hReady, hTime⟩ := hOccupied
    obtain ⟨y, hy, hyFrame, hyBit, _⟩ := direct_leaf_scalar_probe_execBounded tower trunc hj u hu h db query
      κ p o s bases geometry ζ hBank hNative hSep hx hReady hW hN hLength hBase hFit hBelow
    refine ⟨y, hy.mono hTime, hyFrame, ?_⟩
    change y.regs (bank 4) = (directLeafComponentContribution u cfg h db query i.divNat i.modNat).val
    unfold directLeafComponentContribution
    rw [hSlot, ← hCoord]
    exact hyBit

open Classical in
/-- Summing the padded direct contributions gives the exact frozen leaf answer. -/
theorem direct_leaf_flattened_contribution_eq_answer {n jStar level j : ℕ}
    (harrays : Statements.lem_tree_arrays) (u : TaskAt n (firstTreeStage n) jStar level j)
    (cfg : Configuration jStar) (h : jStar < j) (db : Bits n)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) :
    contributionPrefix (directLeafFlattenedContribution u cfg h db query)
      (answerLeafComponents n jStar level * answerLeafLength n jStar level) =
      (u.leaf cfg h).answer ((u.leaf cfg h).prep db) query := by
  let layout := u.leafLayout cfg h
  let summaries := u.summaries cfg h
  let stage := cfg.stage j h
  have hLeaf := flattened_direct_leaf_contributions harrays u.task u.arity_le u.path stage summaries
    layout db query (output_count_pos ..)
  unfold directLeafFlattenedContribution
  rw [contributionPrefix_flattenedLeafContribution] at hLeaf ⊢
  change (fun o => ∑ slot, directLeafComponentContribution u cfg h db query slot o) =
    leafAnswer u.task u.arity_le u.diamond stage summaries layout
      (leafPrep u.task u.arity_le u.diamond stage summaries layout db) query
  rw [← hLeaf]
  funext i
  exact Fintype.sum_equiv (finCongr (component_count_eq_two_pow ..).symm) _ _ (fun _ => rfl)

private theorem direct_leaf_scheme_query_length {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) :
    (scheme cfg n t hn ht hJ).qlen b = targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1) := by
  rw [scheme_queryLength cfg hn ht hJ b, server_leaf_depth cfg hn ht hJ b]

/-- The original packed query viewed at the canonical leaf's numeric query length. -/
noncomputable def directLeafSchemeQuery {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (query : Bits ((scheme cfg n t hn ht hJ).qlen b)) :
    Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)) :=
  fun i => query (Fin.cast (direct_leaf_scheme_query_length cfg hn ht hJ b).symm i)

private theorem pack_cast_query {a b W : ℕ} (e : a = b) (query : Bits a) :
    pack W (fun i : Fin b => query (Fin.cast e.symm i)) = pack W query := by
  subst b
  rfl

private theorem pack_answer_of_serverAt_eq {n t W : ℕ} (P : PreprocessedPIRScheme n t)
    (b : Fin t) (db : Bits n) (query : Bits (P.qlen b)) {d : DepirStoredServer (Bits n)}
    (hd : serverAt P b = d) :
    pack W (d.answer (d.prep db) (fun i => query
      (Fin.cast (congrArg DepirStoredServer.queryLength hd).symm i))) =
      pack W (P.answer b (P.prep b db) query) := by
  subst d
  rfl

/-- Uniform common preparation at each canonical leaf, with the direct time and memory budgets. -/
def DirectLeafPreparationFor {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (ht : 2 ≤ t) : Prop :=
  let cfg := configuration tower trunc hj
  ∃ (C : ℝ) (k n₀ r : ℕ) (bank : Fin 64 → Fin r) (native : Fin 76 → Fin r)
    (component valid : Fin r) (prepare : Fin (t + 1) → Code Basis.standard r),
    bank.Injective ∧ native.Injective ∧ (∀ i k, native k ≠ bank i) ∧ (∀ i, bank i ≠ component) ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W : ℕ), logWidth k n ≤ W →
      let P := scheme cfg n t hn ht hJ
      let ℓ := serverLeafLevel t b
      ∀ (a : Bits n × Bits (P.qlen b)),
        ∃ (j : ℕ) (u : TaskAt n (firstTreeStage n) jStar ℓ j) (h : jStar < j)
          (L Tprep Tprobe : ℕ),
          CanonicalTaskAncestry cfg u ∧ serverAt P b = u.leaf cfg h ∧
          0 < W ∧ Fits W n ∧ Fits W (answerLeafHeader .direct W n jStar ℓ) ∧
          Fits W (answerLeafComponents n jStar ℓ * answerLeafLength n jStar ℓ) ∧
          answerLeafScratchBase .direct W n jStar ℓ ≤ L ∧ L ≤ 6 * n ∧
          ((Tprep + Tprobe + 5 : ℕ) : ℝ) ≤ (n : ℝ) *
            (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * ℓ + 3)) ∧
          DirectLeafPreparation (b := b.val) (W := W) (L := L) (Tprep := Tprep) (Tprobe := Tprobe)
            u cfg h bank native component valid a.1 (directLeafSchemeQuery cfg hn ht hJ b a.2) (prepare b)

/-- A uniform preparation certificate and the database scanner give the direct answer scalars. -/
theorem direct_answer_scalars_of_leaf_preparation {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (ht : 2 ≤ t)
    (harrays : Statements.lem_tree_arrays) (source : DirectLeafPreparationFor tower trunc hj ht) :
    AnswerScalarsFor (configuration tower trunc hj) ht .direct (fun n => n) (fun n L => L ≤ 6 * n) := by
  let cfg := configuration tower trunc hj
  obtain ⟨C, k, n₀, r, bank, native, component, valid, prepare, hBank, hNative, hSep, hComponent, hSource⟩ := source
  refine ⟨C, k, n₀, r, bank, fun b => leafScalarCode bank component valid (prepare b)
    (directLeafScalarProbeCode bank native tower trunc hj (serverLeafLevel t b)), hBank, ?_⟩
  intro n hn₀ hn hJ b W hW
  dsimp only
  intro a
  let ℓ := serverLeafLevel t b
  let query := directLeafSchemeQuery cfg hn ht hJ b a.2
  obtain ⟨j, u, h, L, Tprep, Tprobe, hu, hServer, hWpos, hN, hFit, hCount, hBelow, hL, hTime, hPrepare⟩ :=
    hSource n hn₀ hn hJ b W hW a
  refine ⟨L, Tprep + Tprobe + 5, directLeafFlattenedContribution u cfg h a.1 query,
    hL, hTime, hBelow, ?_, ?_⟩
  · have hCall := direct_leaf_callback_of_preparation tower trunc hj u hu h bank native component valid
      hBank hNative hSep hComponent a.1 query (prepare b) hWpos hN hFit
      (show answerLeafHeader .direct W n jStar ℓ ≤ L from
        (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hBelow)) hCount hPrepare
    have hPack : pack W query = pack W a.2 :=
      pack_cast_query (direct_leaf_scheme_query_length cfg hn ht hJ b) a.2
    rw [hPack] at hCall
    exact hCall
  · rw [direct_leaf_flattened_contribution_eq_answer harrays]
    exact pack_answer_of_serverAt_eq _ b a.1 a.2 hServer

/-- At the final cutoff, the common preparation gives the direct server callbacks. -/
theorem direct_callbacks_of_leaf_preparation {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hj : 1 ≤ leastStage t ε hε) (htree : Legacy.Statements.lem_depir_tree)
    (hcounts : Statements.lem_depir_counts) (harrays : Statements.lem_tree_arrays)
    (source : DirectLeafPreparationFor tower trunc hj ht) :
    DirectCallbacksFor ε (configuration tower trunc hj) ht :=
  direct_callbacks_of_scalars htree hcounts ht hε _
    (direct_answer_scalars_of_leaf_preparation tower trunc hj ht harrays source)

end DesignPIR.Lib.TreeServers
