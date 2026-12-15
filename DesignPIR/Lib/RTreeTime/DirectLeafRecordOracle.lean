import DesignPIR.Lib.RTreeTime.DirectRecordCanonicalRows
import DesignPIR.Lib.RTreeTime.DirectRecordTerminalCall
import DesignPIR.Lib.RTreeTime.DirectScalarAssembly

/-! Assemble the array-backed record oracle for the direct leaf scanner. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr TreeBuild TreeMain TreeServers

set_option autoImplicit false

/-- The leaf's oracle program depends only on the cutoff and the leaf level. -/
noncomputable def canonicalDirectLeafRecordCode {jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (level : ℕ) :
    Code Basis.standard 64 :=
  let letter := Equiv.refl (Fin (2 ^ alphabetBits jStar level))
  directRecordEvaluatorCode level directRecordLoadRoot directRecordLoadRow
    ((configuration tower trunc hStar).summaryLayout letter) (childLetterCoord letter)

private theorem direct_record_evaluator_relabel {A B : Type} [Fintype A] [Fintype B] {j m k : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hj : 1 ≤ j) (level : ℕ) (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ k)) (hk : m = k) :
    directRecordEvaluatorCode level directRecordLoadRoot directRecordLoadRow
        ((configuration tower trunc hj).summaryLayout a) (childLetterCoord a) =
      directRecordEvaluatorCode level directRecordLoadRoot directRecordLoadRow
        ((configuration tower trunc hj).summaryLayout b) (childLetterCoord b) := by
  subst k
  have hProd (inB : Bool) :
      directRecordProductCode ((configuration tower trunc hj).summaryLayout a) (childLetterCoord a) inB =
        directRecordProductCode ((configuration tower trunc hj).summaryLayout b) (childLetterCoord b) inB := by
    unfold directRecordProductCode
    rw [wideBlockProductCode_relabel tower trunc hj a b]
  simp only [directRecordEvaluatorCode, funext hProd]

/-- Load a descriptor and project one record at a fixed level of the leaf path. -/
def canonicalDirectLeafRecordRowTime (J jStar level row : ℕ) : ℕ :=
  let stage := J - row * jStar
  let groups := truncationBlocks stage jStar
  let output := directRecordProjectedWidth (level + 1) row groups
  let project := output * (11 * lagrangeWidth jStar + 12)
  21 + if row = 0 then 7 * lagrangeWidth stage + 7 + (project + 4) + 10
    else 14 * lagrangeWidth stage + project + 13 + 3

/-- Per-record time, including initialization, transitions and the terminal product. -/
def canonicalDirectLeafRecordTime (J jStar level : ℕ) : ℕ :=
  let bits := alphabetBits jStar level
  let product := wideBlockProductTime jStar (2 ^ bits) (bits * lagrangeWidth jStar)
    (truncationBlocks (J - level * jStar) jStar) + 7
  let rowTime := canonicalDirectLeafRecordRowTime J jStar level
  2 + (rowTime 0 + directRecordTailTime rowTime product level 1)

/-- The scanner can change either record buffer. The descriptor and terminal arrays
are retained in the complementary addresses. -/
def directLeafRecordKeep (J level base addr : ℕ) : Prop :=
  addr < directRecordWorkspaceBuffer base J (level + 1) false ∨
    directRecordWorkspaceEnd base J (level + 1) ≤ addr

/-- The descriptor image and terminal tables installed in the scanner's oracle bank. -/
structure DirectLeafRecordPrepared {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (W L : ℕ) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (base : ℕ) (origin staged : Data 144) (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (x : Data 64) : Prop where
  sources : DirectCanonicalRecordSources W (answerLeafScratchBase .direct W n jStar level)
    (firstTreeStage n) jStar (level + 1) base
    (directRecordSteps u.path κ (p, fun _ => 0)
      (directLeafPositionBase (answerLeafScratchBase .direct W n jStar level)
        (firstTreeStage n) jStar (level + 1))) origin.mem
  descriptors : DirectRecordDescriptorTableAt (answerLeafScratchBase .direct W n jStar level)
    (firstTreeStage n) jStar (level + 1) base origin staged
  before : prepComponentModuliBase (answerLeafScratchBase .direct W n jStar level)
    (firstTreeStage n) jStar (level + 1) ≤ base
  descriptor_base : x.regs 54 = base
  bufferA : x.regs 55 = directRecordWorkspaceBuffer base (firstTreeStage n) (level + 1) false
  bufferB : x.regs 56 = directRecordWorkspaceBuffer base (firstTreeStage n) (level + 1) true
  buffers_end : directRecordWorkspaceEnd base (firstTreeStage n) (level + 1) ≤ L
  image : ∀ a < directRecordWorkspaceBuffer base (firstTreeStage n) (level + 1) false,
    x.mem a = staged.mem a
  count : x.regs 60 = truncationBlocks j jStar
  answer : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 57 + ν.val) =
    terminalAnswerMask (((cfg.stage j h).labels.path p.1).terminalAnswerSet ν)
  scalar : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 58 + ν.val) = stageWord jStar (ζ ν)
  answer_end : x.regs 57 + truncationBlocks j jStar ≤ L
  scalar_end : x.regs 58 + truncationBlocks j jStar ≤ L
  answer_keep : ∀ ν : Fin (truncationBlocks j jStar),
    directLeafRecordKeep (firstTreeStage n) level base (x.regs 57 + ν.val)
  scalar_keep : ∀ ν : Fin (truncationBlocks j jStar),
    directLeafRecordKeep (firstTreeStage n) level base (x.regs 58 + ν.val)
  summary_keep : ∀ ν : Fin (truncationBlocks j jStar),
    directLeafRecordKeep (firstTreeStage n) level base (x.regs 59 + ν.val)
  functional : ∀ ν c, (cfg.stage j h).data.functional p.1 ν c = stageProjection jStar (ζ ν * c)

/-- The preparation may choose the workspace base and retain its descriptor witnesses. -/
def DirectLeafRecordReady {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (W L : ℕ) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (x : Data 64) : Prop :=
  ∃ base origin staged ζ, DirectLeafRecordPrepared u cfg h W L κ p base origin staged ζ x

private def recordCellsWidth (J jStar level row : ℕ) : ℕ :=
  if row = level + 1 then truncationBlocks (J - level * jStar) jStar
  else lagrangeWidth (J - row * jStar)

private theorem projected_width_eq_recordCellsWidth {J jStar level row : ℕ} :
    directRecordProjectedWidth (level + 1) row (truncationBlocks (J - row * jStar) jStar) =
      recordCellsWidth J jStar level (row + 1) := by
  unfold directRecordProjectedWidth recordCellsWidth
  split
  next h =>
    have hr : row = level := by omega
    simp [hr]
  next h =>
    unfold lagrangeWidth truncationBlocks
    rw [Nat.add_mul, Nat.one_mul, ← Nat.sub_sub, pow_succ, Nat.mul_two]

private theorem record_cells_of_project {J jStar level row : ℕ}
    {step : ForwardRecordStep} {W H base : ℕ} {mem : ℕ → ℕ}
    (source : DirectCanonicalRecordSourceAt W H J jStar (level + 1) row base step mem) :
    let words := directCanonicalRecordWords W J jStar (level + 1) row base step.descriptor
    words 7 = recordCellsWidth J jStar level (row + 1) ∧
    words 6 * words 5 = alphabetBits jStar (row + 1) := by
  refine ⟨projected_width_eq_recordCellsWidth, ?_⟩
  change step.descriptor.letterBits * lagrangeWidth jStar = _
  rw [source.letter_bits]
  rfl

set_option maxHeartbeats 450000 in
open Classical in
private theorem direct_leaf_record_oracle_at
    {n jStar level j W L : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (hW : 1 < W) (hFit : Fits W L) (hN : Fits W n)
    (hDigits : ∀ row ≤ level, alphabetBits jStar row * lagrangeWidth jStar ≤ W)
    (hNarrow : ∀ row ≤ level, row ≠ 0 → lagrangeWidth (firstTreeStage n - row * jStar) ≤ W)
    (hStage : stageFieldDegree jStar < W)
    (hCoefficient : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card u.Alphabet)
      (pathLetterBits u.path * lagrangeWidth jStar)))
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) (x : Data 73)
    (hScan : DirectScanReady (q := 64) u (configuration tower trunc hStar) h W L 59 63 query κ p o s x)
    (hReady : DirectLeafRecordReady u (configuration tower trunc hStar) h W L κ p
      (x.comap (scanOracleBank 64))) :
    ∃ inv : Data 64 → Prop, inv (x.comap (scanOracleBank 64)) ∧
      (∀ a, inv a → a.regs 63 = (directScalarWeight u (configuration tower trunc hStar) h κ p o s).val) ∧
      DatabaseScanOracleBounded (W := W) (L := L)
        (T := canonicalDirectLeafRecordTime (firstTreeStage n) jStar level)
        (canonicalDirectLeafRecordCode tower trunc hStar level) directRecordIndexReg directRecordResultReg db
        (directRecordContribution u.path (u.summaries (configuration tower trunc hStar) h) κ
          (directLeafTerminalAddress u (configuration tower trunc hStar) h query κ p))
        inv (fun a => a < answerLeafScratchBase .direct W n jStar level) := by
  let cfg := configuration tower trunc hStar
  let J := firstTreeStage n
  let H := answerLeafScratchBase .direct W n jStar level
  let address := directLeafTerminalAddress u cfg h query κ p
  let initial := x.comap (scanOracleBank 64)
  let : Nonempty u.Alphabet := ⟨u.diamond⟩
  let letter := pathLetterCoord u.path
  let wordCode := childLetterCoord letter (jStar := jStar)
  let layout := cfg.summaryLayout u.letterCoord
  let data := (cfg.stage j h).data
  let bases := directLeafPositionBase H J jStar (level + 1)
  let rows := directRecordSteps u.path κ address bases
  have hAddress : address.1 = p := rfl
  have hStageEq : j = J - level * jStar := u.stage_eq
  have hBits : pathLetterBits u.path = alphabetBits jStar level :=
    (canonical_path_letter_bits hu).trans (alphabet_bits_eq J jStar level)
  have hCard : Fintype.card u.Alphabet = 2 ^ alphabetBits jStar level := by
    rw [u.alphabet_card, alphabet_bits_eq]
  have hSummary : u.summaries cfg h = Block.summaryFamily data layout := rfl
  obtain ⟨base, origin, staged, ζ, hPrepared⟩ := hReady
  let keep := directLeafRecordKeep J level base
  let inv (a : Data 64) := (∀ r : Fin 64, 54 ≤ r.val → a.regs r = initial.regs r) ∧
    ∀ addr, keep addr → a.mem addr = initial.mem addr
  have hFrame (a b : Data 64) (ha : inv a)
      (hr : ∀ r : Fin 64, 54 ≤ r.val → b.regs r = a.regs r)
      (hm : ∀ addr, keep addr → b.mem addr = a.mem addr) : inv b :=
    ⟨fun r hreg => (hr r hreg).trans (ha.1 r hreg), fun a' hp => (hm a' hp).trans (ha.2 a' hp)⟩
  have hInitial : inv initial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hProtected (a : ℕ) (ha : a < H) : keep a := by
    have hb : H ≤ base := by
      refine Nat.le_trans ?_ hPrepared.before
      unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
      omega
    exact Or.inl (ha.trans_le (hb.trans (by unfold directRecordWorkspaceBuffer directRecordSharedBase; omega)))
  have hBuffers (a : Data 64) (ha : inv a) :
      DirectRecordBuffers W L keep (prepComponentGeometryWords J) a :=
    direct_record_workspace_buffers ((ha.1 55 (by decide)).trans hPrepared.bufferA)
      ((ha.1 56 (by decide)).trans hPrepared.bufferB) hFit hPrepared.buffers_end (fun _ hp => hp)
  have hTables (a : Data 64) (ha : inv a) : DirectRecordTerminalTables W L address ζ a := by
    have h57 := ha.1 57 (by decide)
    have h58 := ha.1 58 (by decide)
    have h59 := ha.1 59 (by decide)
    refine ⟨(ha.1 60 (by decide)).trans hPrepared.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ν
      rw [h57, ha.2 _ (hPrepared.answer_keep ν)]
      exact hPrepared.answer ν
    · intro ν
      rw [h58, ha.2 _ (hPrepared.scalar_keep ν)]
      exact hPrepared.scalar ν
    · intro ν
      rw [h59, ha.2 _ (hPrepared.summary_keep ν)]
      exact hScan.summaryWord ν
    · rw [h57]; exact hPrepared.answer_end
    · rw [h58]; exact hPrepared.scalar_end
    · rw [h59]; exact hScan.summaryBelow
    · rw [h57]; exact hFit.of_le hPrepared.answer_end
    · rw [h58]; exact hFit.of_le hPrepared.scalar_end
    · rw [h59]; exact hScan.summaryFit
  have hSources : DirectCanonicalRecordSources W H J jStar (level + 1) base rows origin.mem := by
    have hRows : rows = directRecordSteps u.path κ (p, fun _ => 0) bases := by
      unfold rows directRecordSteps
      rw [hAddress]
    rw [hRows]
    exact hPrepared.sources
  have hRowsLength : rows.length = level + 1 := by
    unfold rows directRecordSteps
    rw [List.length_append, canonical_forward_steps_length hu κ bases, List.length_singleton]
  obtain ⟨root, descendants, hCons⟩ : ∃ root descendants, rows = root :: descendants := by
    cases hs : rows with
    | nil => rw [hs, List.length_nil] at hRowsLength; omega
    | cons root descendants => exact ⟨root, descendants, rfl⟩
  have hDepth : descendants.length = level := by
    rw [hCons, List.length_cons] at hRowsLength
    omega
  let steps (row : ℕ) := (rows[row]?).getD root
  have hStep (row : ℕ) (hr : row ≤ level) : rows[row]? = some (steps row) := by
    obtain ⟨step, hStep, _⟩ := hSources row (by omega)
    simp [steps, hStep]
  have hSource (row : ℕ) (hr : row ≤ level) :
      DirectCanonicalRecordSourceAt W H J jStar (level + 1) row base (steps row) origin.mem := by
    obtain ⟨step, hGet, hSource⟩ := hSources row (by omega)
    have he := Option.some.inj (hGet.symm.trans (hStep row hr))
    exact he ▸ hSource
  have hRoot : steps 0 = root := by simp [steps, hCons]
  have hLoaded (a : Data 64) (ha : inv a) (row : ℕ) (hr : row ≤ level) :
      let step := steps row
      let words := directCanonicalRecordWords W J jStar (level + 1) row base step.descriptor
      Block.HoldsList (a.regs 54 + 9 * row) (List.ofFn words) a.mem ∧
        DirectRecordProjectionRow W (prepComponentGeometryWords J) step words a ∧
        (row = 0 → DirectRecordRootRow W step words) ∧
        (row ≠ 0 → DirectRecordDescendantShared W step words a) :=
    direct_canonical_record_table_loader_ready hSources hPrepared.descriptors (by omega) (hStep row hr)
      hPrepared.before (fun addr hp => (ha.2 addr (Or.inl hp)).trans (hPrepared.image addr hp))
      ((ha.1 54 (by decide)).trans hPrepared.descriptor_base)
      ((ha.1 55 (by decide)).trans hPrepared.bufferA) (by omega) (hDigits row hr) (hNarrow row hr)
  have hRowFits (a : Data 64) (ha : inv a) (row : ℕ) (hr : row ≤ level) :
      Fits W (a.regs 54 + 9 * row + 9) ∧ a.regs 54 + 9 * row + 9 ≤ L := by
    have hBound : a.regs 54 + 9 * row + 9 ≤ L := by
      rw [(ha.1 54 (by decide)).trans hPrepared.descriptor_base]
      exact (direct_record_row_intervals (J := J) (by omega : row < level + 1)).1.trans
        ((Nat.add_le_add_left
          (Nat.mul_le_mul_right (prepComponentGeometryWords J)
            (by simp : level + 1 + false.toNat ≤ level + 1 + 2)) _).trans hPrepared.buffers_end)
    exact ⟨hFit.of_le hBound, hBound⟩
  let terminal (i : Fin n) := (directRecordTerminalWords u.path κ address i).map
    (fun words => (recordCode wordCode words).val)
  have hTrace (i : Fin n) :
      directRecordTrace steps level 1 ((steps 0).apply (some i.val)) = terminal i := by
    rw [hRoot, ← hDepth]
    apply direct_record_typed_trace u.path κ address bases i root descendants steps
      (canonical_path_root_record hu i) hCons
    intro k
    simp [steps, hCons, Nat.add_comm]
  let Ready (i : Fin n) (row : ℕ) (inB : Bool) (record : Option ℕ) (a : Data 64) :=
    0 < row ∧ inv a ∧ directRecordTrace steps (level + 1 - row) row record = terminal i ∧
      ∀ rec, record = some rec → ∀ g < recordCellsWidth J jStar level row,
        a.mem (a.regs (directRecordBufferReg inB) + g) = recordDigit rec (alphabetBits jStar row) g
  let value (i : Fin n) (r : Option ℕ) : F2 :=
    if r.isSome then directRecordContribution u.path (u.summaries cfg h) κ address i else 0
  let rowTime := canonicalDirectLeafRecordRowTime J jStar level
  let productTime := wideBlockProductTime jStar (Fintype.card u.Alphabet)
    (pathLetterBits u.path * lagrangeWidth jStar) (truncationBlocks j jStar) + 7
  have hRun := direct_record_evaluator_oracle (W := W) (L := L) (depth := level)
    u.path (u.summaries cfg h) κ address layout wordCode db
    directRecordLoadRoot directRecordLoadRow (steps 0) steps rowTime
    (rootTime := rowTime 0) (productTime := productTime) inv keep (by omega) Ready value
    (fun _ => rfl) (fun i => direct_record_value_of_typed_trace _ _ _ _ _ (hTrace i)) hFrame
  have hRootCall : ∀ (i : Fin n) (a b : Data 64), inv a →
      b.regs 53 = i.val → b.regs 28 = 1 → b.regs 29 = a.regs 54 → b.mem = a.mem →
      (∀ r : Fin 64, 54 ≤ r.val → b.regs r = a.regs r) →
      ∃ c, ExecBounded W L (directRecordRootCode directRecordLoadRoot) b c (rowTime 0) ∧
        Ready i 1 true ((steps 0).apply (some i.val)) c ∧
        DirectRecordStatus ((steps 0).apply (some i.val)) c ∧ DirectRecordFrame keep b c := by
    intro i a b ha hi hOne _ hm hr
    have hb := hFrame a b ha hr (fun addr _ => congrFun hm addr)
    obtain ⟨hTable, hProj, hBinary, _⟩ := hLoaded b hb 0 (Nat.zero_le _)
    obtain ⟨hRowFit, hRowBound⟩ := hRowFits b hb 0 (Nat.zero_le _)
    have hIndex : Fits W (b.regs 53) := hi.symm ▸ hN.of_le i.isLt.le
    have hRadix : Fits W 2 := (show 2 < 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_right two_pos hW)
    rw [Nat.mul_zero, Nat.add_zero] at hTable hRowFit hRowBound
    obtain ⟨c, hc, hcStatus, hcCells, hcFrame⟩ :=
      direct_record_root_row_execBounded (hBuffers b hb) hProj (hBinary rfl)
        hIndex hRadix hOne hRowFit hRowBound hTable
    rw [hi] at hcStatus hcCells
    have hWidth := (record_cells_of_project (hSource 0 (Nat.zero_le _))).1
    refine ⟨c, ?_, ⟨by decide, hFrame b c hb (fun r hk => hcFrame.regs r (by omega)) hcFrame.mem, ?_, ?_⟩,
      hcStatus, hcFrame⟩
    · let output := directRecordProjectedWidth (level + 1) 0 (truncationBlocks (J - 0 * jStar) jStar)
      change ExecBounded W L (directRecordRootCode directRecordLoadRoot) b c
        (21 + (7 * (steps 0).descriptor.recordWidth + 7 + (output * (11 * lagrangeWidth jStar + 12) + 4) + 10)) at hc
      rw [(hSource 0 (Nat.zero_le _)).input_width] at hc
      exact hc
    · simpa only [Nat.add_sub_cancel] using hTrace i
    · intro rec hrec g hg
      change c.mem (c.regs 56 + g) = recordDigit rec (alphabetBits jStar 1) g
      rw [hcFrame.regs 56 (by decide)]
      have hb5 : alphabetBits jStar 1 = lagrangeWidth jStar := by simp [alphabetBits]
      rw [hb5]
      exact hcCells rec hrec g (hWidth.symm ▸ hg)
  have hDescCall : ∀ (i : Fin n) row inB record a, row < 1 + level →
      Ready i row inB (some record) a → DirectRecordStatus (some record) a →
      ∃ b, ExecBounded W L (directRecordTransitionCode (directRecordLoadRow row) inB) a b (rowTime row) ∧
        Ready i (row + 1) (!inB) ((steps row).apply (some record)) b ∧
        DirectRecordStatus ((steps row).apply (some record)) b ∧ DirectRecordFrame keep a b := by
    intro i row inB record a hr hReady hStatus
    obtain ⟨hPos, ha, hTrace, hCells⟩ := hReady
    have hr' : row ≤ level := by omega
    have hrow := hPos.ne'
    obtain ⟨hTable, hProj, _, hShared⟩ := hLoaded a ha row hr'
    obtain ⟨hRowFit, hRowBound⟩ := hRowFits a ha row hr'
    have hSrc := hSource row hr'
    let words := directCanonicalRecordWords W J jStar (level + 1) row base (steps row).descriptor
    have h0 : words 0 = recordCellsWidth J jStar level row := by
      change (steps row).descriptor.recordWidth = _
      rw [hSrc.input_width, recordCellsWidth, ite_eq_right (by omega)]
    have h6 : words 6 = alphabetBits jStar row := hSrc.letter_bits
    have hInput (g : ℕ) (hg : g < words 0) :
        a.mem (a.regs (directRecordBufferReg inB) + g) = recordDigit record (words 6) g := by
      rw [h6]
      exact hCells record rfl g (h0 ▸ hg)
    obtain ⟨b, hb, hbStatus, hbCells, hbFrame⟩ :=
      direct_record_descendant_row_execBounded inB (hBuffers a ha) hProj (hShared hrow)
        hInput hStatus.1 hRowFit hRowBound hTable
    obtain ⟨hw, hbits⟩ := record_cells_of_project hSrc
    have hBufferReg : 53 ≤ (directRecordBufferReg (!inB)).val := by cases inB <;> decide
    refine ⟨b, ?_, ⟨by omega, hFrame a b ha (fun r hk => hbFrame.regs r (by omega)) hbFrame.mem, ?_, ?_⟩,
      hbStatus, hbFrame⟩
    · let output := directRecordProjectedWidth (level + 1) row (truncationBlocks (J - row * jStar) jStar)
      change ExecBounded W L (directRecordTransitionCode (directRecordLoadRow row) inB) a b
        (21 + (14 * (steps row).descriptor.recordWidth + output * (11 * lagrangeWidth jStar + 12) + 13 + 3)) at hb
      rw [hSrc.input_width] at hb
      simpa only [rowTime, canonicalDirectLeafRecordRowTime, ite_eq_right hrow] using hb
    · have hd : level + 1 - row = (level + 1 - (row + 1)) + 1 := by omega
      rw [hd, directRecordTrace] at hTrace
      exact hTrace
    · intro child hc g hg
      rw [hbFrame.regs _ hBufferReg, ← hbits]
      exact hbCells child hc g (hw.symm ▸ hg)
  have hProductCall : ∀ (i : Fin n) inB record a, Ready i (1 + level) inB (some record) a →
      ∃ b, ExecBounded W L (directRecordProductCode layout wordCode inB) a b productTime ∧
        b.regs directRecordResultReg = (value i (some record)).val ∧ DirectRecordFrame keep a b := by
    intro i inB record a hReady
    obtain ⟨_, ha, hTrace, hCells⟩ := hReady
    have hTerminal : some record = terminal i := by
      simpa only [Nat.add_comm 1 level, Nat.sub_self, directRecordTrace] using hTrace
    cases hWords : directRecordTerminalWords u.path κ address i with
    | none =>
      simp only [terminal, hWords, Option.map_none] at hTerminal
      contradiction
    | some words =>
      have hRecord : record = (recordCode wordCode words).val := by
        simpa only [terminal, hWords, Option.map_some, Option.some.injEq] using hTerminal
      have hFinalCells (g : ℕ) (hg : g < truncationBlocks j jStar) :
          a.mem (a.regs (directRecordBufferReg inB) + g) =
            recordDigit record (pathLetterBits u.path * lagrangeWidth jStar) g := by
        have hSize : recordCellsWidth J jStar level (1 + level) = truncationBlocks j jStar := by
          rw [Nat.add_comm 1 level, recordCellsWidth, ite_eq_left rfl, hStageEq]
        rw [hBits, ← show alphabetBits jStar (1 + level) = alphabetBits jStar level * lagrangeWidth jStar by
          rw [Nat.add_comm 1 level]; rfl]
        exact hCells record rfl g (hSize.symm ▸ hg)
      have hCapacity : truncationBlocks j jStar ≤ prepComponentGeometryWords J := by
        unfold truncationBlocks prepComponentGeometryWords
        exact Nat.pow_le_pow_right two_pos (by omega)
      obtain ⟨b, hb, hbValue, hbFrame⟩ := direct_record_terminal_call_execBounded
        u.path data layout κ address i ζ (hTables a ha) (hBuffers a ha)
        hCapacity hWords hRecord hFinalCells hPrepared.functional hStage hCoefficient
      refine ⟨b, hb, ?_, hbFrame⟩
      rw [hbValue]
      simp only [value, Option.isSome_some, ite_true, direct_record_contribution_eq_terminal_words,
        hWords, Option.elim_some, hSummary]
  have hOracle := hRun hRootCall hDescCall hProductCall
  have hCode : directRecordEvaluatorCode level directRecordLoadRoot directRecordLoadRow layout wordCode =
      canonicalDirectLeafRecordCode tower trunc hStar level := by
    change directRecordEvaluatorCode level directRecordLoadRoot directRecordLoadRow
      (cfg.summaryLayout u.letterCoord) (childLetterCoord (pathLetterCoord u.path)) = _
    rw [← canonical_path_summary_layout tower trunc hStar hu]
    exact direct_record_evaluator_relabel tower trunc hStar level (pathLetterCoord u.path) (Equiv.refl _) hBits
  have hTime : 2 + (rowTime 0 + directRecordTailTime rowTime productTime level 1) =
      canonicalDirectLeafRecordTime J jStar level := by
    simp only [canonicalDirectLeafRecordTime, rowTime, productTime, hBits, hCard, hStageEq]
  rw [hCode, hTime] at hOracle
  refine ⟨inv, hInitial, fun a ha => (ha.1 63 (by decide)).trans hScan.weight, ?_⟩
  intro i hi a ha
  obtain ⟨b, hb, hbValue, hbInv, hbFrame⟩ := hOracle i hi a ha
  exact ⟨b, hb, hbValue, hbInv, fun addr hp => hbFrame addr (hProtected addr hp)⟩

open Classical in
/-- The canonical prepared descriptor and terminal arrays supply the wide leaf oracle. -/
theorem direct_leaf_record_oracle
    {n jStar level j W L : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (hW : 1 < W) (hFit : Fits W L) (hN : Fits W n)
    (hDigits : ∀ row ≤ level, alphabetBits jStar row * lagrangeWidth jStar ≤ W)
    (hNarrow : ∀ row ≤ level, row ≠ 0 → lagrangeWidth (firstTreeStage n - row * jStar) ≤ W)
    (hStage : stageFieldDegree jStar < W)
    (hCoefficient : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card u.Alphabet)
      (pathLetterBits u.path * lagrangeWidth jStar))) :
    DirectLeafRecordOracle (W := W) (L := L)
      (Trow := canonicalDirectLeafRecordTime (firstTreeStage n) jStar level)
      u (configuration tower trunc hStar) h db query
      (fun κ p x => DirectLeafRecordReady u (configuration tower trunc hStar) h W L κ p
        (x.comap (scanOracleBank 64)))
      (canonicalDirectLeafRecordCode tower trunc hStar level)
      directRecordIndexReg directRecordResultReg 59 directRecordWeightReg :=
  direct_leaf_record_oracle_at tower trunc hStar u h hu db query hW hFit hN hDigits hNarrow hStage hCoefficient

private theorem direct_leaf_record_row_time_le (J jStar level row : ℕ) :
    canonicalDirectLeafRecordRowTime J jStar level row + 3 ≤
      (64 + (11 * lagrangeWidth jStar + 12)) * 2 ^ (J + 1) := by
  let bound := 2 ^ (J + 1)
  let stage := J - row * jStar
  let work := 11 * lagrangeWidth jStar + 12
  let groups := truncationBlocks stage jStar
  let output := directRecordProjectedWidth (level + 1) row groups
  have hBound : 1 ≤ bound := Nat.one_le_two_pow
  have hWidth : lagrangeWidth stage ≤ bound :=
    (Nat.sub_le ..).trans (Nat.pow_le_pow_right two_pos (by dsimp [stage]; omega))
  have hGroups : groups ≤ 2 ^ J :=
    Nat.pow_le_pow_right two_pos (by dsimp [groups, truncationBlocks, stage]; omega)
  have hOutput : output ≤ bound := by
    have hDouble : output ≤ groups + groups := by
      unfold output directRecordProjectedWidth
      split <;> omega
    have hSum := Nat.add_le_add hGroups hGroups
    have hPow : bound = 2 ^ J + 2 ^ J := by
      simp only [bound, pow_succ, Nat.mul_two]
    omega
  have hProject := Nat.mul_le_mul_left work hOutput
  have hFixed : 45 ≤ 50 * bound := by
    have := Nat.mul_le_mul_left 50 hBound
    omega
  change 21 + (if row = 0 then 7 * lagrangeWidth stage + 7 + (output * work + 4) + 10
    else 14 * lagrangeWidth stage + output * work + 13 + 3) + 3 ≤ (64 + work) * bound
  rw [Nat.add_mul, Nat.mul_comm output work]
  split <;> omega

/-- At fixed cutoff and leaf level, the record oracle has an exponential bound in the root stage. -/
theorem canonical_direct_leaf_record_time_le (jStar level : ℕ) :
    ∃ C : ℕ, ∀ J ≥ 1, canonicalDirectLeafRecordTime J jStar level ≤ 2 ^ (C * J) := by
  let bits := alphabetBits jStar level
  let rowCoeff := 64 + (11 * lagrangeWidth jStar + 12)
  let termCoeff := terminalFactorTime jStar (2 ^ bits) (bits * lagrangeWidth jStar) + 13
  let coeff := (level + 1) * rowCoeff + termCoeff + 17
  refine ⟨coeff + 2, ?_⟩
  intro J hJ
  let bound := 2 ^ (J + 1)
  let rowTime := canonicalDirectLeafRecordRowTime J jStar level
  let d := truncationBlocks (J - level * jStar) jStar
  let productTime := wideBlockProductTime jStar (2 ^ bits) (bits * lagrangeWidth jStar) d + 7
  have hBound : 1 ≤ bound := Nat.one_le_two_pow
  have hCount : d ≤ bound :=
    Nat.pow_le_pow_right two_pos (by omega)
  have hProduct : productTime + 3 ≤ termCoeff * bound + 15 := by
    have hWork := Nat.mul_le_mul_left termCoeff hCount
    change d * termCoeff + 5 + 7 + 3 ≤ _
    rw [Nat.mul_comm d termCoeff]
    omega
  have hTail (depth row : ℕ) :
      directRecordTailTime rowTime productTime depth row ≤
        depth * (rowCoeff * bound) + (termCoeff * bound + 15) := by
    induction depth generalizing row with
    | zero => simpa only [directRecordTailTime, Nat.zero_mul, Nat.zero_add] using hProduct
    | succ depth ih =>
      have hRow : rowTime row + 3 ≤ rowCoeff * bound := direct_leaf_record_row_time_le J jStar level row
      have hNext := ih (row + 1)
      simp only [directRecordTailTime, Nat.succ_mul]
      omega
  have hRoot : rowTime 0 + 3 ≤ rowCoeff * bound :=
    direct_leaf_record_row_time_le J jStar level 0
  have hOracle : canonicalDirectLeafRecordTime J jStar level ≤ coeff * bound := by
    have hFinal := hTail level 1
    have hFixed := Nat.mul_le_mul_left 17 hBound
    change 2 + (rowTime 0 + directRecordTailTime rowTime productTime level 1) ≤ _
    unfold coeff
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.succ_mul]
    omega
  refine hOracle.trans ?_
  calc
    coeff * bound ≤ 2 ^ coeff * 2 ^ (J + 1) := Nat.mul_le_mul_right bound Nat.lt_two_pow_self.le
    _ = 2 ^ (coeff + (J + 1)) := (pow_add 2 coeff (J + 1)).symm
    _ ≤ 2 ^ ((coeff + 2) * J) := by
      apply Nat.pow_le_pow_right two_pos
      have hCJ := Nat.mul_le_mul_left coeff hJ
      rw [Nat.mul_one] at hCJ
      rw [Nat.add_mul, Nat.two_mul]
      omega

end DesignPIR.Lib.RTreeTime
