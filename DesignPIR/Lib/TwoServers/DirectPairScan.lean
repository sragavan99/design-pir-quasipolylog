import DesignPIR.Lib.TwoServers.RecordFactorProduct
import DesignPIR.Lib.TwoServers.BoundedServerFold
import DesignPIR.Lib.TwoServers.CanonicalContributions
import DesignPIR.Lib.TwoServers.SharedCode

/-! # Scan the packed database once for the current decoded pair -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Finset
open scoped BigOperators

/-- The record count and packed database base are in the first two scan registers.
The following register returns the fiber sum. The factor callback occupies the final 24 slots. -/
noncomputable def directPairScanCode (jStar : ℕ) : Code Basis.standard (9 + 24) :=
  TreeServers.scanDatabaseCode (recordFactorProductCode jStar) 0 7

def directPairScanSteps (jStar n d : ℕ) : ℕ :=
  n * (recordFactorProductSteps jStar d + 14) + 5

private theorem bit_mul_eq_when_one : ∀ b c : F2, (if b = 1 then c else 0) = b * c := by decide

/-- The database scan invokes the fixed terminal product on each nonzero stored bit,
preserving the entire input and callback workspace. -/
theorem directPairScanCode_execBounded {W L n jStar : ℕ} {x : Data (9 + 24)}
    {c : RecordFactorLayout} (db : Bits n) (args : Fin n → Fin c.count → TerminalArguments jStar)
    (hW : 0 < W) (hsize : terminalTableSize jStar ≤ W) (hn : Fits W n)
    (hlen : x.regs (TreeServers.scanDatabaseReg 24 1) = n)
    (haddr : ∀ i : Fin n, Fits W (x.regs (TreeServers.scanDatabaseReg 24 0) + i.val / W))
    (hbelow : ∀ i : Fin n, x.regs (TreeServers.scanDatabaseReg 24 0) + i.val / W < L)
    (hdb : Block.HoldsList (x.regs (TreeServers.scanDatabaseReg 24 0)) (pack W db) x.mem)
    (hf : RecordFactorFits W L jStar c) (prior : ℕ)
    (hregs : RecordFactorRegisters c prior (x.comap (TreeServers.scanOracleBank 24)))
    (hargs : ∀ i : Fin n, RecordFactorArguments jStar c i.val x.mem (args i)) :
    ∃ y, ExecBounded W L (directPairScanCode jStar) x y (directPairScanSteps jStar n c.count) ∧
      y.regs (TreeServers.scanDatabaseReg 24 2) =
        (∑ i : Fin n, db i * recordFactorProduct jStar c i.val (args i)).val ∧
      y.mem = x.mem ∧ ∃ prior', RecordFactorRegisters c prior' (y.comap (TreeServers.scanOracleBank 24)) := by
  let I (a : Data 24) := RecordFactorRegisters c (a.regs 0) a ∧ a.mem = x.mem
  let f (i : Fin n) := recordFactorProduct jStar c i.val (args i)
  have horacle : TreeServers.DatabaseScanOracleBounded (W := W) (L := L)
      (T := recordFactorProductSteps jStar c.count) (recordFactorProductCode jStar) 0 7 db f I
      (fun _ => True) := recordFactorProduct_databaseOracleBounded hW hsize hn hf hargs
  have hinit : I (x.comap (TreeServers.scanOracleBank 24)) :=
    ⟨hregs.record_eq.symm ▸ hregs, rfl⟩
  obtain ⟨y, hy, hyval, _, _, hyI, hymem⟩ := TreeServers.scanDatabaseCode_execBounded
    (recordFactorProductCode jStar) 0 7 db f I (fun _ => True)
    hW hn hlen haddr hbelow hdb (fun _ _ => trivial) hinit horacle
  simp only [bit_mul_eq_when_one, f] at hyval
  exact ⟨y, hy, hyval, funext fun a => hymem a trivial, _, hyI.1⟩

/-- The final 33 registers hold the scan state and its terminal-factor callback. -/
def directPairScanBank : Fin (9 + 24) → Fin 64 := Fin.natAdd 31

private theorem directPairScanBank_injective : Function.Injective directPairScanBank :=
  Fin.natAdd_injective (9 + 24) 31

private theorem directPairScanBank_ne (r : Fin 64) (hr : r.val < 31) (k : Fin (9 + 24)) :
    directPairScanBank k ≠ r := by
  intro h
  have hk := congrArg Fin.val h
  change 31 + k.val = r.val at hk
  omega

/-- A valid pair has the input database in slots 31–32 and the factor layout in the
callback bank. The incoming answer coordinate is already in slot 3. -/
structure DirectPairScanInputs (W L n jStar : ℕ) (c : RecordFactorLayout) (db : Bits n)
    (args : Fin n → Fin c.count → TerminalArguments jStar) (x : Data 64) : Prop where
  dbCount_eq : x.regs 32 = n
  dbAddressFit : ∀ i : Fin n, Fits W (x.regs 31 + i.val / W)
  dbAddressBound : ∀ i : Fin n, x.regs 31 + i.val / W < L
  database : Block.HoldsList (x.regs 31) (pack W db) x.mem
  factorsFit : RecordFactorFits W L jStar c
  factorsRegs : RecordFactorRegisters c (x.regs 40)
    ((x.comap directPairScanBank).comap (TreeServers.scanOracleBank 24))
  factorsArgs : ∀ i : Fin n, RecordFactorArguments jStar c i.val x.mem (args i)

/-- The words of a valid pair represent the given contribution. -/
def DirectPairScanReady {n : ℕ} (W L jStar d : ℕ) (db : Bits n) (bit : F2) (x : Data 64) : Prop :=
  ∃ (c : RecordFactorLayout) (args : Fin n → Fin c.count → TerminalArguments jStar),
    c.count = d ∧ DirectPairScanInputs W L n jStar c db args x ∧
      (∑ i : Fin n, db i * recordFactorProduct jStar c i.val (args i)) = bit

private noncomputable def directPairScanValidCode (jStar : ℕ) : Code Basis.standard 64 :=
  .seq ((directPairScanCode jStar).rename directPairScanBank) (.op (.copy 4 33))

/-- When preparation finds a pair, scan the database and place its contribution in slot 4.
A missing pair has a zero bit already. The answer coordinate stays in slot 3. -/
noncomputable def directPairPreparedCode (jStar : ℕ) : Code Basis.standard 64 :=
  .branch (.eq 4 5) (directPairScanValidCode jStar) (.op (.copy 4 4))

/-- Preparation either returns zero directly or supplies all of the checked scan inputs. -/
def DirectPairPrepared {n : ℕ} (W L jStar d : ℕ) (db : Bits n) (bit : F2) (x : Data 64) : Prop :=
  (x.regs 4 = 0 ∧ bit = 0) ∨ (x.regs 4 = 1 ∧ DirectPairScanReady W L jStar d db bit x)

private theorem directPairScanValid_execBounded {W L n jStar d : ℕ} {x : Data 64} {db : Bits n}
    {bit : F2} (hW : 0 < W) (hTable : terminalTableSize jStar ≤ W) (hn : Fits W n)
    (hReady : DirectPairScanReady W L jStar d db bit x) :
    ∃ y, ExecBounded W L (directPairScanValidCode jStar) x y (directPairScanSteps jStar n d + 1) ∧
      y.regs 4 = bit.val ∧ y.mem = x.mem ∧
      ∀ r : Fin 64, r.val < 31 → r ≠ 4 → y.regs r = x.regs r := by
  obtain ⟨c, args, hCount, hi, hValue⟩ := hReady
  have hScan := directPairScanCode_execBounded (x := x.comap directPairScanBank) db args hW hTable hn
    hi.dbCount_eq hi.dbAddressFit hi.dbAddressBound hi.database hi.factorsFit (x.regs 40) hi.factorsRegs
    hi.factorsArgs
  obtain ⟨s, hs, ⟨hsVal, hsMem, _⟩, hsFrame⟩ :=
    TreeMain.execBounded_rename_post directPairScanBank_injective hScan
  change s.regs 33 = _ at hsVal
  rw [hValue] at hsVal
  have hCopies : ExecBounded (B := Basis.standard) W L (.op (.copy 4 33)) s
      (s.set 4 (s.regs 33)) 1 := ExecBounded.copy
  rw [hCount] at hs
  exact ⟨_, hs.seq hCopies, (Data.set_regs_self ..).trans hsVal, hsMem,
    fun r hr h4 => (Data.set_regs_of_ne h4 _).trans (hsFrame r (directPairScanBank_ne r hr))⟩

/-- The per-pair scan preserves the low control and metadata registers, apart from its result.
Its memory frame includes the input database, the packed answer and the prepared arrays. -/
theorem directPairPreparedCode_execBounded {W L n jStar d : ℕ} {x : Data 64} {db : Bits n}
    {bit : F2} (hW : 0 < W) (hTable : terminalTableSize jStar ≤ W) (hn : Fits W n)
    (hOne : x.regs 5 = 1) (hPrep : DirectPairPrepared W L jStar d db bit x) :
    ∃ y, ExecBounded W L (directPairPreparedCode jStar) x y (directPairScanSteps jStar n d + 2) ∧
      y.regs 4 = bit.val ∧ y.mem = x.mem ∧
      ∀ r : Fin 64, r.val < 31 → r ≠ 4 → y.regs r = x.regs r := by
  rcases hPrep with ⟨hFlag, hZero⟩ | ⟨hFlag, hReady⟩
  · have hCond : ¬ (Cond.eq (4 : Fin 64) 5).Holds x := by
      rw [Cond.holds_eq, hFlag, hOne]
      decide
    have he : ExecBounded (B := Basis.standard) W L (.op (.copy 4 4)) x (x.set 4 (x.regs 4)) 1 :=
      ExecBounded.copy
    refine ⟨_, (ExecBounded.branch_neg hCond he).mono ?_, ?_, rfl, fun r _ h4 => Data.set_regs_of_ne h4 _⟩
    · unfold directPairScanSteps
      omega
    · simp [Data.set_regs_self, hFlag, hZero]
  · have hCond : (Cond.eq (4 : Fin 64) 5).Holds x := by rw [Cond.holds_eq, hFlag, hOne]
    obtain ⟨y, he, hv, hm, hr⟩ := directPairScanValid_execBounded hW hTable hn hReady
    exact ⟨y, .branch_pos hCond he, hv, hm, hr⟩

/-- The pair preparation preserves the outer server invariant. For valid pairs it fills the
scan bank, and for unused pair codes it provides the zero contribution directly. -/
def DirectPairPreparationSpecBounded (W L n jStar T len : ℕ) (input : List ℕ) (db : Bits n)
    (value : ℕ → Contribution len) (prepare : Code Basis.standard 64) : Prop :=
  let base := serverOutputHeader true W n jStar + 1
  let N := scannedPairs (firstTreeStage n) jStar
  let d := truncationBlocks (firstTreeStage n) jStar
  ∀ i (s : Data 64), i < N → ContributionRegs i N base s →
    ServerInputInvariant true W n jStar input s →
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
    ∃ x, ExecBounded W L prepare s x T ∧ ContributionRegs i N base x ∧
      ServerInputInvariant true W n jStar input x ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) x.mem ∧
      x.regs 3 = (value i).1.val ∧ DirectPairPrepared W L jStar d db (value i).2 x

/-- Prepare the current code and scan the database only for a valid pair. -/
noncomputable def directPairContributionCode (jStar : ℕ) (prepare : Code Basis.standard 64) :
    Code Basis.standard 64 :=
  .seq prepare (directPairPreparedCode jStar)

private theorem serverRegisters_of_directPairFrame {mode : Bool} {W n jStar : ℕ} {x y : Data 64}
    (h : ServerRegisters mode W n jStar x)
    (hf : ∀ r : Fin 64, r.val < 31 → r ≠ 4 → y.regs r = x.regs r) :
    ServerRegisters mode W n jStar y :=
  ⟨(hf _ (by decide) (by decide)).trans h.count_eq, (hf _ (by decide) (by decide)).trans h.stage_eq,
    (hf _ (by decide) (by decide)).trans h.query_eq, (hf _ (by decide) (by decide)).trans h.answer_eq,
    (hf _ (by decide) (by decide)).trans h.blocks_eq, (hf _ (by decide) (by decide)).trans h.path_eq,
    (hf _ (by decide) (by decide)).trans h.shared_eq, (hf _ (by decide) (by decide)).trans h.payload_eq,
    (hf _ (by decide) (by decide)).trans h.payloadBase_eq, (hf _ (by decide) (by decide)).trans h.answerWords_eq,
    (hf _ (by decide) (by decide)).trans h.scratch_eq, (hf _ (by decide) (by decide)).trans h.header_eq⟩

/-- A verified preparation callback and the bounded database scan compose into a contribution
callback for the direct server, using the same address frontier throughout. -/
theorem directPairContribution_specBounded {W L n jStar T len : ℕ} {input : List ℕ} {db : Bits n}
    {value : ℕ → Contribution len} {prepare : Code Basis.standard 64}
    (hW : 0 < W) (hTable : terminalTableSize jStar ≤ W) (hn : Fits W n)
    (hPrepare : DirectPairPreparationSpecBounded W L n jStar T len input db value prepare) :
    ServerContributionSpecBounded true W L n jStar
      (T + (directPairScanSteps jStar n (truncationBlocks (firstTreeStage n) jStar) + 2)) len input
      value (directPairContributionCode jStar prepare) := by
  intro i s hi hs hInput hOutput
  obtain ⟨x, heX, hx, hxInput, hxOutput, hCoord, hReady⟩ := hPrepare i s hi hs hInput hOutput
  obtain ⟨y, heY, hBit, hMem, hFrame⟩ := directPairPreparedCode_execBounded hW hTable hn
    hx.increment_eq hReady
  refine ⟨y, heX.seq heY, ?_, ?_, ?_, (hFrame 3 (by decide) (by decide)).trans hCoord, hBit⟩
  · exact ⟨(hFrame _ (by decide) (by decide)).trans hx.index_eq,
      (hFrame _ (by decide) (by decide)).trans hx.limit_eq,
      (hFrame _ (by decide) (by decide)).trans hx.base_eq,
      (hFrame _ (by decide) (by decide)).trans hx.increment_eq⟩
  · exact ⟨serverRegisters_of_directPairFrame hxInput.saved hFrame,
      fun a ha => (congrFun hMem a).trans (hxInput.readOnly a ha)⟩
  · rwa [hMem]

/-- The terminal words, masks, summaries and multipliers for a decoded canonical pair. -/
noncomputable def directPairTerminalArgs {n jStar : ℕ}
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (p : TabulationPair F2 T.labels)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (weight : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar)
    (i : Fin n) (ν : Fin (truncationBlocks (firstTreeStage n) jStar)) : TerminalArguments jStar :=
  terminalArguments jStar (weight ν)
    ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)))
    (TwoBuild.record n i ∘ (T.labels.path p.1).terminalEmbedding ν)
    ((T.labels.path p.1).terminalAnswerSet ν)

set_option maxHeartbeats 1000000 in
/-- The actual geometry, word masks and two prepared arrays supply the scan arguments. -/
theorem directPairTerminalArgs_from_arrays {n jStar : ℕ}
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (p : TabulationPair F2 T.labels)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (weight : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar)
    (c : RecordFactorLayout) (hc : c.count = truncationBlocks (firstTreeStage n) jStar)
    (mem : ℕ → ℕ)
    (hPosition : ∀ (ν : Fin c.count) (u : Fin (lagrangeWidth jStar)),
      mem (c.positions jStar ν.val + u.val) = ((T.labels.path p.1).terminalEmbedding (Fin.cast hc ν) u).val)
    (hWeight : ∀ ν : Fin c.count, mem (c.multipliers + ν.val) = RamKit.stageWord jStar (weight (Fin.cast hc ν)))
    (hSummary : ∀ ν : Fin c.count, mem (c.summaries + ν.val) =
      (TwoBuild.bitCode ((TwoBuild.summaries T p (Fin.cast hc ν)).summarize
        (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)))).val)
    (hMask : ∀ ν : Fin c.count, mem (c.geometry + ν.val) =
      (TwoBuild.bitCode (setMask ((T.labels.path p.1).terminalAnswerSet (Fin.cast hc ν)))).val)
    (i : Fin n) : RecordFactorArguments jStar c i.val mem
      (fun ν => directPairTerminalArgs T p q weight i (Fin.cast hc ν)) := by
  refine ⟨hWeight, hSummary, ?_, hMask⟩
  intro ν
  let z := TwoBuild.record n i
  let φ := (T.labels.path p.1).terminalEmbedding (Fin.cast hc ν)
  have hz : RamKit.wordOfBits z = i.val := (TwoBuild.bitCode_val z).symm.trans (TwoBuild.bitCode_record_val i)
  change projectRecord i.val (fun k => mem (c.positions jStar ν.val + k)) (lagrangeWidth jStar) =
    (TwoBuild.bitCode (z ∘ φ)).val
  rw [← hz, TwoBuild.bitCode_val]
  exact projectRecord_word_of_bits z _ φ (hPosition ν)

set_option maxHeartbeats 1000000 in
/-- With the canonical decoded shared word and field multipliers, the bounded scan's model
is exactly the valid pair's contribution to the answer. -/
theorem directPairTerminalArgs_canonical_sum {n jStar : ℕ}
    (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (p : TabulationPair F2 T.labels)
    (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (weight : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar)
    (c : RecordFactorLayout) (hc : c.count = truncationBlocks (firstTreeStage n) jStar)
    (hMask : IsPositionMask c.sharedMask (T.labels.path p.1).sharedPositions)
    (hRecord : c.sharedRecord = expandedSharedWord c.sharedMask
      (TwoBuild.wordCode TwoBuild.binaryLetter (T.labels.path p.1).sharedPositions p.2).val
      (lagrangeWidth (firstTreeStage n)))
    (hWeight : ∀ ν z, T.data.functional p.1 ν z = stageProjection jStar (weight ν * z)) :
    (∑ i : Fin n, db i * recordFactorProduct jStar c i.val
      (fun ν => directPairTerminalArgs T p q weight i (Fin.cast hc ν))) =
      (directContribution hjStar hj T db q ((canonicalPairIndex hjStar hj T) p).val).2 := by
  classical
  let code := canonicalPairIndex hjStar hj T
  have hp : ((code p).val : ℕ) < scannedPairs (firstTreeStage n) jStar := (code p).isLt
  unfold directContribution codedContribution
  rw [dite_eq_left hp]
  have hPair : pairAt code ⟨(code p).val, hp⟩ = some p := pairAt_apply code p
  rw [hPair]
  change _ = ∑ i : Fin n, if (recordPair p.1 (TwoBuild.record n i)).2 = p.2 then
    db i * ∏ ν, (TwoBuild.summaries T p ν).evaluate
      ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)))
      (TwoBuild.record n i ∘ (T.labels.path p.1).terminalEmbedding ν) else 0
  apply sum_congr rfl
  intro i _
  let z := TwoBuild.record n i
  have hFiber : i.val &&& c.sharedMask = c.sharedRecord ↔ (recordPair p.1 z).2 = p.2 := by
    rw [hRecord, ← TwoBuild.bitCode_record_val i]
    exact record_mask_eq_expanded_iff hMask p.2 z
  by_cases ha : (recordPair p.1 z).2 = p.2
  · rw [recordFactorProduct, ite_eq_left (hFiber.2 ha), ite_eq_left ha]
    congr 1
    let f (ν : Fin (truncationBlocks (firstTreeStage n) jStar)) :=
      terminalValue jStar (directPairTerminalArgs T p q weight i ν)
    have hPerm : (∏ ν : Fin c.count, f (Fin.cast hc ν)) = ∏ ν, f ν := (finCongr hc).prod_comp f
    change (∏ ν : Fin c.count, f (Fin.cast hc ν)) = _
    rw [hPerm]
    apply prod_congr rfl
    intro ν _
    exact terminalValue_eq_evaluate T p ν (weight ν)
      ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)))
      (z ∘ (T.labels.path p.1).terminalEmbedding ν) (hWeight ν)
      (fun u hu => congrFun ha ⟨(T.labels.path p.1).terminalEmbedding ν u, hu⟩)
  · rw [recordFactorProduct, ite_eq_right (fun h => ha (hFiber.1 h)), ite_eq_right ha, mul_zero]

end DesignPIR.Lib.TwoServers
