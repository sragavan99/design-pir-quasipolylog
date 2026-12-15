import DesignPIR.Lib.TreeServers.PathRecords
import DesignPIR.Lib.TreeServers.RecordScan

/-! Integrate the bounded record path and terminal probe with one packed DB scan. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RamKit

private abbrev directWorkBank : Fin 53 → Fin 59 := Fin.castAdd 6
private def directSource : Fin 6 → Fin 59 := ![53, 54, 55, 56, 57, 58]
private def directTarget : Fin 6 → Fin 59 := ![0, 51, 38, 39, 40, 41]

private def initDirectOracleCode : Code Basis.standard 59 :=
  .seq (copyBank directSource directTarget 52) <| .seq (.op (.const 5 1)) (.op (.const 52 1))

/-- Evaluate a prepared leaf component on one original database index.
Index/descriptor pointer/terminal count/answer pointer/scalar pointer/summary word
enter in registers 53–58. The contribution bit is returned in register 44. -/
noncomputable def directOracleCode {Alphabet : Type} [Fintype Alphabet] {m jStar : ℕ}
    (depth : ℕ) (layout : BlockSummaryLayout Alphabet jStar) (letter : Alphabet ≃ Fin (2 ^ m)) :
    Code Basis.standard 59 :=
  .seq initDirectOracleCode <|
  .seq ((forwardRecordPathCode depth).rename directWorkBank)
    ((preparedProbeCode layout letter).rename directWorkBank)

/-- Scan the packed database and sum the record contributions of a single prepared probe. -/
noncomputable def directDatabaseProbeCode {Alphabet : Type} [Fintype Alphabet] {m jStar : ℕ}
    (depth : ℕ) (layout : BlockSummaryLayout Alphabet jStar) (letter : Alphabet ≃ Fin (2 ^ m)) :
    Code Basis.standard 68 :=
  scanDatabaseCode (directOracleCode depth layout letter) 53 44

/-- Fixing the cutoff and leaf depth allows the direct probe code to be chosen uniformly
before the database length determines the frozen alphabet type. -/
theorem directDatabaseProbeCode_relabel {A B : Type} [Fintype A] [Fintype B] {j m : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (depth : ℕ) (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m)) :
    directDatabaseProbeCode depth ((configuration tower trunc hj).summaryLayout a) a =
    directDatabaseProbeCode depth ((configuration tower trunc hj).summaryLayout b) b := by
  unfold directDatabaseProbeCode directOracleCode
  rw [preparedProbeCode_relabel tower trunc hj a b]

/-- Terminal tables prepared for this callback, independent of the database index. -/
structure DirectOracleTables {Alphabet : Type} [Fintype Alphabet] {j jStar m : ℕ}
    {labels : TruncationLabels j jStar} (W L : ℕ)
    (letter : Alphabet ≃ Fin (2 ^ m)) (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar) (x : Data 59) : Prop where
  count_reg : x.regs 55 = truncationBlocks j jStar
  summary_reg : x.regs 58 = (recordCode leafSummaryCode h).val
  answer_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 56 + ν.val) =
    terminalAnswerMask ((labels.path p.1).terminalAnswerSet ν)
  scalar_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 57 + ν.val) = stageWord jStar (ζ ν)
  answer_end : x.regs 56 + truncationBlocks j jStar ≤ L
  scalar_end : x.regs 57 + truncationBlocks j jStar ≤ L
  answer_fit : Fits W (x.regs 56 + truncationBlocks j jStar)
  scalar_fit : Fits W (x.regs 57 + truncationBlocks j jStar)
  summary_width : summaryLength jStar (Fintype.card Alphabet) * truncationBlocks j jStar ≤ W
  terminal_width : (m * lagrangeWidth jStar) * truncationBlocks j jStar ≤ W
  stage_width : stageFieldDegree jStar < W
  coefficient_fit : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet)
    (m * lagrangeWidth jStar))

private theorem init_direct_oracle_exec {W L : ℕ} {x : Data 59} (hW : 0 < W) (hIndex : Fits W (x.regs 53)) :
    ∃ y, ExecBounded W L initDirectOracleCode x y 9 ∧ y.mem = x.mem ∧
      ForwardRecordState W (x.regs 54) (some (x.regs 53)) (y.comap directWorkBank) ∧
      y.regs 38 = x.regs 55 ∧ y.regs 39 = x.regs 56 ∧
      y.regs 40 = x.regs 57 ∧ y.regs 41 = x.regs 58 ∧
      ∀ r : Fin 59, 53 ≤ r.val → y.regs r = x.regs r := by
  -- The copy from the supplied index does not modify its source or the geometry tables.
  obtain ⟨a, ha, haMem, haRegs, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    directSource directTarget 52 (by decide) (by decide) W L x
  let b := a.set 5 1
  let y := b.set 52 1
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const 5 1)) a b 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hy : ExecBounded (B := Basis.standard) W L (.op (.const 52 1)) b y 1 :=
    ExecBounded.const (fits_one hW.ne')
  refine ⟨y, ha.seq (hb.seq hy), haMem, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [y, b, Data.set, Data.comap, directWorkBank]
  · intro z hz
    cases hz
    refine ⟨?_, ?_⟩
    · simpa [y, b, Data.set, Data.comap, directWorkBank, directSource, directTarget] using haRegs 0
    · exact hIndex
  · intro _
    simpa [y, b, Data.set, Data.comap, directWorkBank, directSource, directTarget] using haRegs 1
  · simp [y, Data.set, Data.comap, directWorkBank]
  · simpa [y, b, Data.set, directSource, directTarget] using haRegs 2
  · simpa [y, b, Data.set, directSource, directTarget] using haRegs 3
  · simpa [y, b, Data.set, directSource, directTarget] using haRegs 4
  · simpa [y, b, Data.set, directSource, directTarget] using haRegs 5

  · intro r hr
    have hn (j : Fin 59) (hj : j.val < 53) : r ≠ j := by
      rintro rfl
      omega
    rw [show y.regs r = a.regs r by simp [y, b, Data.set, hn 52 (by decide), hn 5 (by decide)]]
    apply haFrame
    intro i
    exact (hn (directTarget i) (by fin_cases i <;> decide)).symm

/-- A single original index contributes exactly its frozen typed direct checksum bit.
The top array's record code is the supplied database index. -/
theorem direct_oracle_code_execBounded {W L n J j jStar e D : ℕ} {Alphabet X I O : Type}
    [Fintype Alphabet] [Nonempty Alphabet] {task : PolynomialSelectorTask (Bits n) Alphabet X I O D}
    {diamond : Alphabet} {labels : TruncationLabels j jStar} {x : Data 59}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I)
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (a : TabulationAddress Alphabet labels) (bases : ℕ → ℕ) (geometry : ℕ)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar) (i : Fin n)
    (hW : 0 < W) (hIndex : Fits W i.val) (hidx : x.regs 53 = i.val)
    (hroot : pathRootRecord path i = i.val)
    (hrows : ForwardRecordStream W L (x.regs 54) x.mem (canonicalForwardSteps path κ bases))
    (hfit : Fits W (x.regs 54 + 6 * ((canonicalForwardSteps path κ bases).length + 1)))
    (hbelow : x.regs 54 + 6 * ((canonicalForwardSteps path κ bases).length + 1) ≤ L)
    (hdesc : Block.HoldsList (x.regs 54 + 6 * (canonicalForwardSteps path κ bases).length)
      (normalizedRecordDescriptor (pathLetterCoord path) a.1 geometry).words x.mem)
    (hgeometry : FittedRecordDescriptor W L (normalizedRecordDescriptor (pathLetterCoord path) a.1 geometry)
      (flatTerminalPositions a.1.1) x.mem)
    (htables : DirectOracleTables W L (pathLetterCoord path) a.1 a.2 ζ x)
    (hfun : ∀ ν c, data.functional a.1.1 ν c = stageProjection jStar (ζ ν * c)) :
    ∃ y, ExecBounded W L (directOracleCode (canonicalForwardSteps path κ bases).length layout
        (pathLetterCoord path)) x y (9 + forwardRecordPathTime (canonicalForwardSteps path κ bases) +
          preparedProbeTime j jStar (Fintype.card Alphabet) (pathLetterBits path)) ∧
      y.regs 44 = (directRecordContribution path (Block.summaryFamily data layout) κ a i).val ∧
      y.mem = x.mem ∧ ∀ r : Fin 59, 53 ≤ r.val → y.regs r = x.regs r := by
  let steps := canonicalForwardSteps path κ bases
  let base := x.regs 54
  let baseLast := base + 6 * steps.length
  have hfit' : Fits W (baseLast + 6) := by
    simpa only [baseLast, base, steps, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hfit
  have hbelow' : baseLast + 6 ≤ L := by
    simpa only [baseLast, base, steps, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hbelow
  obtain ⟨u, hu, huMem, huI, hu38, hu39, hu40, hu41, huFrame⟩ :=
    init_direct_oracle_exec (L := L) (x := x) hW (hidx.symm ▸ hIndex)
  simp only [hidx, ← hroot] at huI
  have huRows : ForwardRecordStream W L base (u.comap directWorkBank).mem steps := huMem.symm ▸ hrows
  obtain ⟨v, hv, ⟨hvI, hvMem, hvRegs⟩, hvFrame⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 53 6)
      (forward_record_path_execBounded steps _ huI huRows)
  rw [canonical_forward_steps_eq_component_record] at hvI
  have hvMemory : v.mem = x.mem := hvMem.trans huMem
  have hv38 : v.regs 38 = x.regs 55 := (hvRegs 38 (by decide) (by decide)).trans hu38
  have hv39 : v.regs 39 = x.regs 56 := (hvRegs 39 (by decide) (by decide)).trans hu39
  have hv40 : v.regs 40 = x.regs 57 := (hvRegs 40 (by decide) (by decide)).trans hu40
  have hv41 : v.regs 41 = x.regs 58 := (hvRegs 41 (by decide) (by decide)).trans hu41
  let productBank : Fin 27 → Fin 51 := Fin.natAdd 24
  let vv := ((v.comap directWorkBank).comap (Fin.castAdd 2 : Fin 51 → Fin 53)).comap productBank
  have hproduct (z : Fin (lagrangeWidth j) → Alphabet)
      (_ : componentRecordAt path κ i = some z) :
      BlockProductCall W L (childLetterCoord (pathLetterCoord path)) a.1 a.2
        (fun ν => z ∘ (labels.path a.1.1).terminalEmbedding ν) ζ
        (vv.set 18 (recordCode (childLetterCoord (pathLetterCoord path))
          (fun ν => z ∘ (labels.path a.1.1).terminalEmbedding ν)).val) := {
    count_reg := hv38.trans htables.count_reg
    summary_reg := hv41.trans htables.summary_reg
    word_reg := by simp [Data.set]
    answer_mem := by intro ν; change v.mem (v.regs 39 + _) = _; rw [hvMemory, hv39]; exact htables.answer_mem ν
    scalar_mem := by intro ν; change v.mem (v.regs 40 + _) = _; rw [hvMemory, hv40]; exact htables.scalar_mem ν
    answer_end := by change v.regs 39 + _ ≤ L; rw [hv39]; exact htables.answer_end
    scalar_end := by change v.regs 40 + _ ≤ L; rw [hv40]; exact htables.scalar_end
    answer_fit := by change Fits W (v.regs 39 + _); rw [hv39]; exact htables.answer_fit
    scalar_fit := by change Fits W (v.regs 40 + _); rw [hv40]; exact htables.scalar_fit
    summary_width := htables.summary_width
    terminal_width := htables.terminal_width
    stage_width := htables.stage_width
    coefficient_fit := htables.coefficient_fit }
  obtain ⟨y, hy, ⟨hyVal, hyMem, _⟩, hyFrame⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 53 6)
      (prepared_probe_code_execBounded data layout (pathLetterCoord path) a.1 a.2 ζ
        (flatTerminalPositions a.1.1) (componentRecordAt path κ i) hvI hfit' hbelow'
        (hvMemory.symm ▸ hdesc) (hvMemory.symm ▸ hgeometry) (flat_terminal_positions_apply _)
        hproduct hfun)
  refine ⟨y, (hu.seq (hv.seq hy)).mono (by simp [steps, Nat.add_assoc]), hyVal,
    hyMem.trans hvMemory, ?_⟩
  intro r hr
  have hne (s : Fin 53) : directWorkBank s ≠ r := by
    intro he
    have hs := s.isLt
    have hv := congrArg Fin.val he
    change s.val = r.val at hv
    omega
  apply (hyFrame r hne).trans ((hvFrame r hne).trans ?_)
  exact huFrame r hr

private theorem DirectOracleTables.frame {Alphabet : Type} [Fintype Alphabet] {j jStar m W L : ℕ}
    {labels : TruncationLabels j jStar}
    {letter : Alphabet ≃ Fin (2 ^ m)} {p : TabulationPair Alphabet labels}
    {h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))}
    {ζ : Fin (truncationBlocks j jStar) → StageField jStar} {origin x : Data 59}
    (ht : DirectOracleTables W L letter p h ζ origin)
    (hm : x.mem = origin.mem) (hf : ∀ r : Fin 59, 54 ≤ r.val → x.regs r = origin.regs r) :
    DirectOracleTables W L letter p h ζ x where
  count_reg := (hf 55 (by decide)).trans ht.count_reg
  summary_reg := (hf 58 (by decide)).trans ht.summary_reg
  answer_mem ν := by rw [hm, hf 56 (by decide)]; exact ht.answer_mem ν
  scalar_mem ν := by rw [hm, hf 57 (by decide)]; exact ht.scalar_mem ν
  answer_end := by rw [hf 56 (by decide)]; exact ht.answer_end
  scalar_end := by rw [hf 57 (by decide)]; exact ht.scalar_end
  answer_fit := by rw [hf 56 (by decide)]; exact ht.answer_fit
  scalar_fit := by rw [hf 57 (by decide)]; exact ht.scalar_fit
  summary_width := ht.summary_width
  terminal_width := ht.terminal_width
  stage_width := ht.stage_width
  coefficient_fit := ht.coefficient_fit

/-- The prepared direct checksum scans the original packed database and equals the
canonical leaf probe. Only addresses within the given frontier are loaded. -/
theorem direct_database_probe_execBounded {W L n J j jStar e D : ℕ} {Alphabet X I O : Type}
    [Fintype Alphabet] [Nonempty Alphabet] {task : PolynomialSelectorTask (Bits n) Alphabet X I O D}
    {diamond : Alphabet} {labels : TruncationLabels j jStar} {x : Data 68}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I)
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (a : TabulationAddress Alphabet labels) (db : Bits n) (bases : ℕ → ℕ) (geometry : ℕ)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (hW : 0 < W) (hn : Fits W n) (hlen : x.regs (scanDatabaseReg 59 1) = n)
    (haddr : ∀ i : Fin n, Fits W (x.regs (scanDatabaseReg 59 0) + i.val / W))
    (hbelow : ∀ i : Fin n, x.regs (scanDatabaseReg 59 0) + i.val / W < L)
    (hdb : Block.HoldsList (x.regs (scanDatabaseReg 59 0)) (pack W db) x.mem)
    (hroot : ∀ i : Fin n, pathRootRecord path i = i.val)
    (hrows : ForwardRecordStream W L ((x.comap (scanOracleBank 59)).regs 54) x.mem
      (canonicalForwardSteps path κ bases))
    (hfit : Fits W ((x.comap (scanOracleBank 59)).regs 54 + 6 *
      ((canonicalForwardSteps path κ bases).length + 1)))
    (hlast : (x.comap (scanOracleBank 59)).regs 54 + 6 * ((canonicalForwardSteps path κ bases).length + 1) ≤ L)
    (hdesc : Block.HoldsList ((x.comap (scanOracleBank 59)).regs 54 + 6 *
      (canonicalForwardSteps path κ bases).length) (normalizedRecordDescriptor (pathLetterCoord path) a.1 geometry).words
      x.mem)
    (hgeometry : FittedRecordDescriptor W L (normalizedRecordDescriptor (pathLetterCoord path) a.1 geometry)
      (flatTerminalPositions a.1.1) x.mem)
    (htables : DirectOracleTables W L (pathLetterCoord path) a.1 a.2 ζ (x.comap (scanOracleBank 59)))
    (hfun : ∀ ν c, data.functional a.1.1 ν c = stageProjection jStar (ζ ν * c)) :
    let steps := canonicalForwardSteps path κ bases
    let T := 9 + forwardRecordPathTime steps +
      preparedProbeTime j jStar (Fintype.card Alphabet) (pathLetterBits path)
    ∃ y, ExecBounded W L (directDatabaseProbeCode steps.length layout (pathLetterCoord path)) x y
        (n * (T + 14) + 5) ∧
      y.regs (scanDatabaseReg 59 2) = (directProbe task path (Block.summaryFamily data layout) db κ a).val ∧
      y.mem = x.mem := by
  intro steps T
  let origin := x.comap (scanOracleBank 59)
  let f := directRecordContribution path (Block.summaryFamily data layout) κ a
  let Inv (s : Data 59) := s.mem = origin.mem ∧ ∀ r : Fin 59, 54 ≤ r.val → s.regs r = origin.regs r
  let oracle := directOracleCode steps.length layout (pathLetterCoord path)
  have hInv : Inv origin := ⟨rfl, fun _ _ => rfl⟩
  have horacle : DatabaseScanOracleBounded (W := W) (L := L) (T := T) oracle 53 44 db f Inv (fun _ => True) := by
    intro i _ s hs
    let q := s.set 53 i.val
    have hqMem : q.mem = x.mem := hs.1
    have hqReg (r : Fin 59) (hr : 54 ≤ r.val) : q.regs r = origin.regs r := by
      have hne : r ≠ 53 := by rintro rfl; contradiction
      exact (Data.set_regs_of_ne hne _).trans (hs.2 r hr)
    have hqIdx : q.regs 53 = i.val := by simp [q, Data.set]
    have hqBase : q.regs 54 = origin.regs 54 := hqReg 54 (by decide)
    obtain ⟨y, hy, hyOut, hyMem, hyFrame⟩ :=
      direct_oracle_code_execBounded path κ data layout a bases geometry ζ i hW
        (hn.of_le i.isLt.le) hqIdx (hroot i) (by rwa [hqBase, hqMem]) (by rwa [hqBase])
        (by rwa [hqBase]) (by rwa [hqBase, hqMem]) (hqMem.symm ▸ hgeometry)
        (htables.frame hqMem hqReg) hfun
    exact ⟨y, hy, hyOut, ⟨hyMem.trans hqMem, fun r hr => (hyFrame r (by omega)).trans (hqReg r hr)⟩,
      fun addr _ => congrFun hyMem addr⟩
  obtain ⟨y, hy, hyOut, _, _, _, hyMem⟩ :=
    scanDatabaseCode_execBounded oracle 53 44 db f Inv (fun _ => True) hW hn hlen haddr hbelow
      hdb (fun _ _ => trivial) hInv horacle
  refine ⟨y, hy, ?_, funext fun addr => hyMem addr trivial⟩
  rw [direct_probe_eq_sum_record_contributions]
  exact hyOut


end DesignPIR.Lib.TreeServers
