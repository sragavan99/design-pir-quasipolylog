import DesignPIR.Lib.RTreeTime.DirectRun
import DesignPIR.Lib.RTreeTime.DirectScanner
import DesignPIR.Lib.TreeServers.DirectLeafScalar
import DesignPIR.Lib.TreeServers.CanonicalLeafCallbacks

/-! Split a direct contribution, prepare its terminal arrays, and call the database scan. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit RTimingFacts TreeBuild TreeMain TreeServers TwoServers
open private direct_answer_below from DesignPIR.Lib.RTreeTime.DirectRun
open private pack_cast_query direct_leaf_scheme_query_length pack_answer_of_serverAt_eq
  from DesignPIR.Lib.TreeServers.DirectLeafScalar

/-- The direct setup exposes both packed input blocks. -/
theorem DirectLeafInvariant.holds_packed_inputs {W L n b jStar level : ℕ}
    (hW : 0 < W) {db : Bits n}
    {query : Bits (targetLength (firstTreeStage n) jStar (level + 1))} {x : Data 64}
    (h : DirectLeafInvariant W n jStar level (n :: b :: (pack W query ++ pack W db)) x)
    (hFit : Fits W (answerLeafHeader .direct W n jStar level))
    (hBelow : answerLeafHeader .direct W n jStar level ≤ L) :
    AnswerInputBlocks W L (x.regs 27) (x.regs 28) query db x.mem := by
  let qs := pack W query
  let ps := pack W db
  have hQueryBase := h.registers.firstPayload
  have hPayloadBase : x.regs 28 = 3 + qs.length := by
    rw [h.registers.payloadBase]
    change _ = 3 + (pack W query).length
    rw [length_pack hW]
    rfl
  have hPayloadEnd : x.regs 28 + ps.length = answerLeafHeader .direct W n jStar level := by
    rw [h.registers.payloadBase]
    change _ + (pack W db).length = _
    rw [length_pack hW]
    rfl
  have hQueryEnd : x.regs 27 + qs.length = x.regs 28 := by rw [hQueryBase, hPayloadBase]
  have hQueryBefore : x.regs 27 + qs.length ≤ answerLeafHeader .direct W n jStar level := by
    rw [hQueryEnd, ← hPayloadEnd]
    exact Nat.le_add_right _ _
  have hBoth : Block.HoldsList 3 (qs ++ ps) x.mem := by
    intro i
    change x.mem (3 + i.val) = (qs ++ ps)[i.val]
    rw [h.inputMemory]
    · simpa [Block.read, List.get_eq_getElem] using
        (Data.init_realizes_append (r := 64) [n, b] (qs ++ ps) []) i
    · rw [← hPayloadEnd, hPayloadBase]
      have hi : i.val < qs.length + ps.length := by simpa only [List.length_append] using i.isLt
      omega
  obtain ⟨hQuery, hPayload⟩ := Block.holdsList_append_iff.mp hBoth
  exact ⟨hQueryBase.symm ▸ hQuery, hPayloadBase.symm ▸ hPayload, hQueryEnd,
    hFit.of_le hQueryBefore, hQueryBefore.trans hBelow, hPayloadEnd.symm ▸ hFit,
    hPayloadEnd.symm ▸ hBelow⟩

/-- Scratch writes preserve these live registers and the two packed blocks during a scalar call. -/
structure DirectScalarFrame {r W n jStar level : ℕ} (bank : Fin 64 → Fin r) (input : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar level))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)) (x : Data r) : Prop where
  fold : ContributionRegs i.val (answerLeafComponents n jStar level * answerLeafLength n jStar level)
    (answerLeafHeader .direct W n jStar level + 1) (x.comap bank)
  inputFrame : DirectLeafInvariant W n jStar level input (x.comap bank)
  accumulator : Block.HoldsList (answerLeafHeader .direct W n jStar level + 1)
    (pack W (contributionPrefix value i.val)) x.mem
  coordinate : x.regs (bank 3) = i.modNat.val

/-- Programs in the scratch region can preserve a scalar frame using a bounded memory frame. -/
theorem DirectScalarFrame.frame_scratch {r W n jStar level : ℕ}
    {bank : Fin 64 → Fin r} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x y : Data r}
    (h : DirectScalarFrame (W := W) bank input value i x) (hW : 0 < W)
    (hRegs : ∀ j : Fin 64, j.val ∈ [0, 1, 2, 3, 5, 10, 11, 12, 13, 14, 26, 27, 28, 29, 30, 31] →
      y.regs (bank j) = x.regs (bank j))
    (hMem : ∀ a < answerLeafScratchBase .direct W n jStar level, y.mem a = x.mem a) :
    DirectScalarFrame (W := W) bank input value i y := by
  have hSetup := h.inputFrame.registers
  refine ⟨⟨(hRegs 0 (by decide)).trans h.fold.index_eq,
      (hRegs 1 (by decide)).trans h.fold.limit_eq,
      (hRegs 2 (by decide)).trans h.fold.base_eq,
      (hRegs 5 (by decide)).trans h.fold.increment_eq⟩,
    ⟨⟨(hRegs 10 (by decide)).trans hSetup.stage,
      (hRegs 11 (by decide)).trans hSetup.queryLength,
      (hRegs 12 (by decide)).trans hSetup.answerLength,
      (hRegs 13 (by decide)).trans hSetup.componentWidth,
      (hRegs 14 (by decide)).trans hSetup.components,
      (hRegs 26 (by decide)).trans hSetup.databaseLength,
      (hRegs 27 (by decide)).trans hSetup.firstPayload,
      (hRegs 28 (by decide)).trans hSetup.payloadBase,
      (hRegs 29 (by decide)).trans hSetup.payloadLength,
      (hRegs 30 (by decide)).trans hSetup.header,
      (hRegs 31 (by decide)).trans hSetup.answerWords⟩, ?_⟩, ?_,
    (hRegs 3 (by decide)).trans h.coordinate⟩
  · intro a ha
    exact (hMem a (by unfold answerLeafScratchBase; omega)).trans (h.inputFrame.inputMemory a ha)
  · apply h.accumulator.frame
    intro a _ ha
    apply hMem a
    simpa only [answerLeafScratchBase, length_pack hW] using ha

/-- The split leaves the input dimensions and memory unchanged. -/
private theorem direct_input_frame_of_regs {r W n jStar level : ℕ}
    {bank : Fin 64 → Fin r} {input : List ℕ} {x y : Data r}
    (hx : DirectLeafInvariant W n jStar level input (x.comap bank))
    (hRegs : ∀ i : Fin 64, 10 ≤ i.val → y.regs (bank i) = x.regs (bank i))
    (hMem : y.mem = x.mem) : DirectLeafInvariant W n jStar level input (y.comap bank) := by
  refine ⟨⟨(hRegs 10 (by decide)).trans hx.registers.stage,
      (hRegs 11 (by decide)).trans hx.registers.queryLength,
      (hRegs 12 (by decide)).trans hx.registers.answerLength,
      (hRegs 13 (by decide)).trans hx.registers.componentWidth,
      (hRegs 14 (by decide)).trans hx.registers.components,
      (hRegs 26 (by decide)).trans hx.registers.databaseLength,
      (hRegs 27 (by decide)).trans hx.registers.firstPayload,
      (hRegs 28 (by decide)).trans hx.registers.payloadBase,
      (hRegs 29 (by decide)).trans hx.registers.payloadLength,
      (hRegs 30 (by decide)).trans hx.registers.header,
      (hRegs 31 (by decide)).trans hx.registers.answerWords⟩, ?_⟩
  intro a ha
  exact (congrFun hMem a).trans (hx.inputMemory a ha)

/-- The result register is disjoint from the live scalar frame. -/
theorem DirectScalarFrame.set_result {r W n jStar level : ℕ}
    {bank : Fin 64 → Fin r} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hx : DirectScalarFrame (W := W) bank input value i x) (hBank : bank.Injective) (v : ℕ) :
    DirectScalarFrame (W := W) bank input value i (x.set (bank 4) v) := by
  have hf (j : Fin 64) (hj : j ≠ 4) : (x.set (bank 4) v).regs (bank j) = x.regs (bank j) :=
    Data.set_regs_of_ne (hBank.ne hj) _
  exact ⟨⟨(hf 0 (by decide)).trans hx.fold.index_eq, (hf 1 (by decide)).trans hx.fold.limit_eq,
    (hf 2 (by decide)).trans hx.fold.base_eq, (hf 5 (by decide)).trans hx.fold.increment_eq⟩,
    direct_input_frame_of_regs hx.inputFrame (fun j hj => hf j (by rintro rfl; contradiction)) rfl,
    hx.accumulator, (hf 3 (by decide)).trans hx.coordinate⟩

/-- The quotient/remainder split and padding test give one callback for the direct fold. -/
theorem direct_scalar_callback_of_prepared {r W L n jStar level Tprep Tscan : ℕ}
    (bank : Fin 64 → Fin r) (hBank : bank.Injective) (component valid : Fin r)
    (hComponent : ∀ j, bank j ≠ component) (input : List ℕ)
    (hA : 0 < answerLeafLength n jStar level)
    (f : Fin (answerLeafComponents n jStar level) → Bits (answerLeafLength n jStar level))
    (prepare scan : Code Basis.standard r)
    (ready : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level) → Data r → Prop)
    (hCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hPrepare : ∀ i s, DirectScalarFrame (W := W) bank input (flattenedLeafContribution hA f) i s →
      s.regs component = i.divNat.val →
      ∃ y, ExecBounded W L prepare s y Tprep ∧
        DirectScalarFrame (W := W) bank input (flattenedLeafContribution hA f) i y ∧
        (y.regs valid = 1 → ready i y) ∧ (y.regs valid ≠ 1 → f i.divNat i.modNat = 0))
    (hScan : ∀ i s, DirectScalarFrame (W := W) bank input (flattenedLeafContribution hA f) i s →
      ready i s → ∃ y, ExecBounded W L scan s y Tscan ∧
        DirectScalarFrame (W := W) bank input (flattenedLeafContribution hA f) i y ∧
        y.regs (bank 4) = (f i.divNat i.modNat).val) :
    DirectLeafCallbackInBank bank W L n jStar level (Tprep + Tscan + 5) input
      (flattenedLeafContribution hA f) (leafScalarCode bank component valid prepare scan) := by
  intro k x hk hFold hInput hAnswer
  let i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level) := ⟨k, hk⟩
  obtain ⟨a, ha, haComponent, haCoordinate, haMem, haFrame⟩ :=
    leaf_contribution_split_execBounded (L := L) bank component hComponent i hFold.index_eq
      hInput.registers.answerLength (hCount.of_le hk.le)
  have hReg (j : Fin 64) (hj : j ≠ 3) : a.regs (bank j) = x.regs (bank j) :=
    haFrame _ (hComponent j) (hBank.ne hj)
  have haScalar : DirectScalarFrame (W := W) bank input (flattenedLeafContribution hA f) i a :=
    ⟨⟨(hReg 0 (by decide)).trans hFold.index_eq, (hReg 1 (by decide)).trans hFold.limit_eq,
      (hReg 2 (by decide)).trans hFold.base_eq, (hReg 5 (by decide)).trans hFold.increment_eq⟩,
      direct_input_frame_of_regs hInput (fun j hj => hReg j (by rintro rfl; contradiction)) haMem,
      haMem.symm ▸ hAnswer, haCoordinate⟩
  obtain ⟨b, hb, hbScalar, hbUsed, hbPadding⟩ := hPrepare i a haScalar haComponent
  have hbOne : b.regs (bank 5) = 1 := hbScalar.fold.increment_eq
  have hValue := flattenedLeafContribution_at hA f i
  by_cases hUsed : b.regs valid = 1
  · obtain ⟨y, hy, hyScalar, hyBit⟩ := hScan i b hbScalar (hbUsed hUsed)
    have hGuard := guarded_leaf_probe_used_execBounded valid (bank 5) (bank 4) (hUsed.trans hbOne.symm) hy
    refine ⟨y, (ha.seq (hb.seq hGuard)).mono (by omega), hyScalar.fold, hyScalar.inputFrame,
      hyScalar.accumulator, ?_, ?_⟩
    · rw [hValue]; exact hyScalar.coordinate
    · rw [hValue]; exact hyBit
  · let y := b.set (bank 4) 0
    have hGuard : ExecBounded W L (guardedLeafProbeCode valid (bank 5) (bank 4) scan) b y 3 :=
      guarded_leaf_probe_padding_execBounded valid (bank 5) (bank 4) scan (by rwa [hbOne])
    have hyScalar := hbScalar.set_result hBank 0
    refine ⟨y, (ha.seq (hb.seq hGuard)).mono (by omega), hyScalar.fold, hyScalar.inputFrame,
      hyScalar.accumulator, ?_, ?_⟩
    · rw [hValue]; exact hyScalar.coordinate
    · rw [hValue, hbPadding hUsed]; exact Data.set_regs_self ..

open Classical in
/-- The decoding bit for an occupied component and an answer coordinate. -/
noncomputable def directScalarWeight {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) : F2 :=
  u.task.decodingCoefficient u.arity_le u.diamond o κ
    (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s.val

/-- The scanner consumes the original packed database and an array of terminal summary words.
Its record oracle's remaining arrays and descriptors are specified by the caller. -/
structure DirectScanReady {n jStar level j q : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (W L : ℕ) (summaryReg weightReg : Fin q)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) (x : Data (9 + q)) : Prop where
  databaseBase : x.regs (scanDatabaseReg q 0) =
    serverPayloadBase .direct W (targetLength (firstTreeStage n) jStar (level + 1))
  databaseLength : x.regs (scanDatabaseReg q 1) = n
  summaryFit : Fits W (x.regs (scanOracleBank q summaryReg) + truncationBlocks j jStar)
  summaryBelow : x.regs (scanOracleBank q summaryReg) + truncationBlocks j jStar ≤ L
  summaryWord : ∀ ν : Fin (truncationBlocks j jStar),
    x.mem (x.regs (scanOracleBank q summaryReg) + ν.val) =
      (leafSummaryCode ((directLeafTerminalAddress u cfg h query κ p).2 ν)).val
  weight : x.regs (scanOracleBank q weightReg) = (directScalarWeight u cfg h κ p o s).val

/-- The occupied branch identifies the typed component and supplies the native scanner state. -/
def DirectWideOccupied {n jStar level j W L r q : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (native : Fin (9 + q) → Fin r) (summaryReg weightReg : Fin q)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (ready : (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data (9 + q) → Prop)
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)) (x : Data r) : Prop :=
  let layout := u.leafLayout cfg h
  let (o, s) := layout.answerCoord.symm i.modNat
  ∃ κ p, directLeafSlot i.divNat = layout.componentCoord (κ, p) ∧
    DirectScanReady u cfg h W L summaryReg weightReg query κ p o s (x.comap native) ∧
    ready κ p (x.comap native)

/-- Fixed preparation code distinguishes occupied component slots from padding and
maintains the packed fold state. -/
def DirectWidePreparation {n jStar level j b W L Tprep r q : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin (9 + q) → Fin r)
    (component valid : Fin r) (summaryReg weightReg : Fin q)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (ready : (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data (9 + q) → Prop)
    (prepare : Code Basis.standard r) : Prop :=
  let value := directLeafFlattenedContribution u cfg h db query
  let input := n :: b :: (pack W query ++ pack W db)
  ∀ i x, DirectScalarFrame (W := W) bank input value i x → x.regs component = i.divNat.val →
    ∃ y, ExecBounded W L prepare x y Tprep ∧ DirectScalarFrame (W := W) bank input value i y ∧
      (y.regs valid = 1 → DirectWideOccupied (W := W) (L := L) u cfg h native summaryReg weightReg query ready i y) ∧
      (y.regs valid ≠ 1 → directLeafSlot i.divNat ∉ Set.range (u.leafLayout cfg h).componentCoord)

/-- The per-row evaluator may update scratch between calls. Its invariant retains the
prepared weight and its frame protects the input and packed accumulator. -/
def DirectLeafRecordOracle {n jStar level j W L Trow q : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (ready : (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data (9 + q) → Prop)
    (oracle : Code Basis.standard q) (indexReg resultReg summaryReg weightReg : Fin q) : Prop :=
  ∀ κ p o s x, DirectScanReady u cfg h W L summaryReg weightReg query κ p o s x → ready κ p x →
    ∃ inv : Data q → Prop, inv (x.comap (scanOracleBank q)) ∧
      (∀ a, inv a → a.regs weightReg = (directScalarWeight u cfg h κ p o s).val) ∧
      DatabaseScanOracleBounded (W := W) (L := L) (T := Trow) oracle indexReg resultReg db
        (directRecordContribution u.path (u.summaries cfg h) κ (directLeafTerminalAddress u cfg h query κ p))
        inv (fun a => a < answerLeafScratchBase .direct W n jStar level)

/-- Run the prepared scan in its disjoint bank and copy its weighted bit to fold register 4. -/
def bankedDirectScannerCode {r q : ℕ} (bank : Fin 64 → Fin r) (native : Fin (9 + q) → Fin r)
    (oracle : Code Basis.standard q) (indexReg resultReg weightReg : Fin q) : Code Basis.standard r :=
  .seq ((directScannerCode oracle indexReg resultReg weightReg).rename native)
    (.op (.copy (bank 4) (native (scanDatabaseReg q 2))))

set_option maxHeartbeats 750000 in
open Classical in
/-- The verified preparation and record evaluator give the exact occupied and padded callbacks. -/
theorem direct_wide_callback_of_preparation {n jStar level j b W L Tprep Trow r q : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin (9 + q) → Fin r)
    (component valid : Fin r) (indexReg resultReg summaryReg weightReg : Fin q)
    (hBank : bank.Injective) (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    (hComponent : ∀ k, bank k ≠ component)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (ready : (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data (9 + q) → Prop)
    (prepare : Code Basis.standard r) (oracle : Code Basis.standard q)
    (hW : 0 < W) (hN : Fits W n)
    (hFit : Fits W (answerLeafHeader .direct W n jStar level))
    (hBelow : answerLeafHeader .direct W n jStar level ≤ L)
    (hCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hPrepare : DirectWidePreparation (b := b) (W := W) (L := L) (Tprep := Tprep)
      u cfg h bank native component valid summaryReg weightReg db query ready prepare)
    (hOracle : DirectLeafRecordOracle (W := W) (L := L) (Trow := Trow)
      u cfg h db query ready oracle indexReg resultReg summaryReg weightReg) :
    DirectLeafCallbackInBank bank W L n jStar level (Tprep + (n * (Trow + 14) + 7) + 5)
      (n :: b :: (pack W query ++ pack W db)) (directLeafFlattenedContribution u cfg h db query)
      (leafScalarCode bank component valid prepare (bankedDirectScannerCode bank native oracle indexReg resultReg weightReg)) := by
  let f := directLeafComponentContribution u cfg h db query
  apply direct_scalar_callback_of_prepared bank hBank component valid hComponent _
    (output_count_pos ..) f prepare _
    (DirectWideOccupied (W := W) (L := L) u cfg h native summaryReg weightReg query ready) hCount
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
    have hPair : layout.answerCoord.symm i.modNat = (o, s) := rfl
    have hCoord : layout.answerCoord (o, s) = i.modNat :=
      (congrArg layout.answerCoord hPair).symm.trans (layout.answerCoord.apply_symm_apply i.modNat)
    unfold DirectWideOccupied at hOccupied
    change (let (o, s) := layout.answerCoord.symm i.modNat; _) at hOccupied
    rw [hPair] at hOccupied
    obtain ⟨κ, p, hSlot, hReady, hGeometry⟩ := hOccupied
    obtain ⟨inv, hInv, hWeight, hRow⟩ := hOracle κ p o s (x.comap native) hReady hGeometry
    have hInput : AnswerInputBlocks W L (x.regs (bank 27)) (x.regs (bank 28)) query db x.mem :=
      hx.inputFrame.holds_packed_inputs hW hFit hBelow
    have hBase : (x.comap native).regs (scanDatabaseReg q 0) = x.regs (bank 28) :=
      hReady.databaseBase.trans hx.inputFrame.registers.payloadBase.symm
    let keep := fun a => a < answerLeafScratchBase .direct W n jStar level
    have hKeep : ∀ k < (pack W db).length, keep ((x.comap native).regs (scanDatabaseReg q 0) + k) := by
      intro k hk
      have hEnd : x.regs (bank 28) + (pack W db).length = answerLeafHeader .direct W n jStar level := by
        rw [show x.regs (bank 28) = _ from hx.inputFrame.registers.payloadBase, length_pack hW]
        rfl
      rw [hBase]
      dsimp only [keep, answerLeafScratchBase]
      omega
    have hRun := directScannerCode_execBounded oracle indexReg resultReg weightReg u.path
      (u.summaries cfg h) db κ (directLeafTerminalAddress u cfg h query κ p)
      (directScalarWeight u cfg h κ p o s) inv keep hW hN hReady.databaseLength
      (fun k => hBase.symm ▸ (hInput.payload_bit_address hW k).1)
      (fun k => hBase.symm ▸ (hInput.payload_bit_address hW k).2)
      (hBase.symm ▸ hInput.payload_holds) hKeep hInv hWeight hRow
    obtain ⟨a, ha, ⟨haBit, _, _, _, haMemory⟩, haFrame⟩ := execBounded_rename_post hNative hRun
    have haScalar := hx.frame_scratch hW (fun k _ => haFrame (bank k) (hSep k)) haMemory
    let y := a.set (bank 4) (a.regs (native (scanDatabaseReg q 2)))
    have hy : ExecBounded (B := Basis.standard) W L
        (.op (.copy (bank 4) (native (scanDatabaseReg q 2)))) a y 1 := ExecBounded.copy
    refine ⟨y, ha.seq hy, haScalar.set_result hBank _, ?_⟩
    change y.regs (bank 4) = (directLeafComponentContribution u cfg h db query i.divNat i.modNat).val
    rw [show y.regs (bank 4) = a.regs (native (scanDatabaseReg q 2)) from Data.set_regs_self ..]
    unfold directLeafComponentContribution
    rw [hSlot, ← hCoord, component_contribution_apply]
    exact haBit

/-- Uniform preparation and per-row programs at the actual widths admitted by the
linear address frontier. Each leaf may supply its own invariant for the record arrays. -/
def DirectWideProgramsFor {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  let cfg := treeConfiguration hStar
  ∃ (C : ℝ) (Kaddr n₀ r q : ℕ) (bank : Fin 64 → Fin r) (native : Fin (9 + q) → Fin r)
    (component valid : Fin r) (indexReg resultReg summaryReg weightReg : Fin q)
    (prepare : Fin (t + 1) → Code Basis.standard r) (oracle : Fin (t + 1) → Code Basis.standard q),
    bank.Injective ∧ native.Injective ∧ (∀ i k, native k ≠ bank i) ∧ (∀ k, bank k ≠ component) ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W B : ℕ), Kaddr * n ≤ B → n + B ≤ 2 ^ W →
      let P := TREE n t jStar hn ht hStar hJ
      let level := serverLeafLevel t b
      ∀ (a : Bits n × Bits (P.qlen b)) {j : ℕ}
        (u : TaskAt n (firstTreeStage n) jStar level j) (h : jStar < j),
        CanonicalTaskAncestry cfg u → serverAt (treeLegacy n t jStar hn ht hStar hJ) b = u.leaf cfg h →
        let query := directLeafSchemeQuery cfg hn ht hJ b a.2
        ∃ (Tprep Trow : ℕ)
          (ready : (κ : u.I) → TabulationPair u.Alphabet (cfg.stage j h).labels → Data (9 + q) → Prop),
          ((Tprep + (n * (Trow + 14) + 7) + 5 : ℕ) : ℝ) ≤
            (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * level + 3)) ∧
          DirectWidePreparation (b := b.val) (W := W) (L := B) (Tprep := Tprep)
            u cfg h bank native component valid summaryReg weightReg a.1 query ready (prepare b) ∧
          DirectLeafRecordOracle (W := W) (L := B) (Trow := Trow)
            u cfg h a.1 query ready (oracle b) indexReg resultReg summaryReg weightReg

open private canonical_server_leaf_task from DesignPIR.Lib.TreeServers.CanonicalLeafCallbacks

private theorem direct_packed_answer_congr {n s W : ℕ} {P Q : PIRScheme n s} (e : P = Q)
    (b : Fin s) (db : Bits n) (query : Bits (P.qlen b)) :
    pack W (P.answer b db query) = pack W (Q.answer b db (fun i => query
      (Fin.cast (congrArg (fun S : PIRScheme n s => S.qlen b) e).symm i))) := by
  cases e
  rfl

set_option maxHeartbeats 1000000 in
open Classical in
/-- At the selected cutoff, the fixed preparation and record evaluator supply the direct scalar family. -/
theorem direct_scalars_of_wide_programs (hcounts : Statements.lem_depir_counts)
    (harrays : Statements.lem_tree_arrays) {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (source : DirectWideProgramsFor ht (leastStage_pos t ε hε)) :
    DirectScalarsFor ht (leastStage_pos t ε hε) := by
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  let cfg := treeConfiguration hStar
  obtain ⟨C, Ksource, nSource, r, q, bank, native, component, valid, indexReg, resultReg, summaryReg,
    weightReg, prepare, oracle, hBank, hNative, hSep, hComponent, hSource⟩ := source
  obtain ⟨Ksetup, _, nSetup, hSetup⟩ :=
    eventually_direct_setup_bounds hcounts ht hε (least_timing_stage t ε hε).1
  obtain ⟨nRange, hRange⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
  let Kaddr := max 6 (max Ksetup Ksource)
  let n₀ := max nRange (max nSetup nSource)
  refine ⟨C, Kaddr, n₀, r, bank, fun b => leafScalarCode bank component valid (prepare b)
    (bankedDirectScannerCode bank native (oracle b) indexReg resultReg weightReg), hBank, ?_⟩
  intro n hn₀ hn hJ b W B hB hAdmit
  dsimp only
  intro a
  have hnRange : nRange ≤ n := (le_max_left ..).trans hn₀
  have hnSetup : nSetup ≤ n := ((le_max_left ..).trans (le_max_right ..)).trans hn₀
  have hnSource : nSource ≤ n := ((le_max_right ..).trans (le_max_right ..)).trans hn₀
  have hBSetup : Ksetup * n ≤ B :=
    (Nat.mul_le_mul_right n ((le_max_left ..).trans (le_max_right ..))).trans hB
  have hBSource : Ksource * n ≤ B :=
    (Nat.mul_le_mul_right n ((le_max_right ..).trans (le_max_right ..))).trans hB
  have hBReturn : 6 * n ≤ B := (Nat.mul_le_mul_right n (le_max_left ..)).trans hB
  have bounds := hSetup n hnSetup hn (hRange n hnRange).2 b W B hBSetup hAdmit
  let P := TREE n t jStar hn ht hStar hJ
  let level := serverLeafLevel t b
  let query := directLeafSchemeQuery cfg hn ht hJ b a.2
  obtain ⟨j, u, h, hu, hServer⟩ := canonical_server_leaf_task cfg hn ht hJ b
  obtain ⟨Tprep, Trow, ready, hTime, hPrepare, hOracle⟩ :=
    hSource n hnSource hn hJ b W B hBSource hAdmit a u h hu hServer
  refine ⟨Tprep + (n * (Trow + 14) + 7) + 5, directLeafFlattenedContribution u cfg h a.1 query,
    hTime, ?_, ?_⟩
  · have hScratch := direct_answer_below hn hBReturn bounds
    have hBelow : answerLeafHeader .direct W n jStar level ≤ B :=
      (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hScratch)
    have hFit := RAddr.fits_of_address_admission hAdmit (hBelow.trans_lt (by omega : B < n + B))
    have hCall := direct_wide_callback_of_preparation u cfg h bank native component valid indexReg
      resultReg summaryReg weightReg hBank hNative hSep hComponent a.1 query ready (prepare b) (oracle b)
      bounds.width_pos (bounds.database.of_le (by omega)) hFit hBelow bounds.count hPrepare hOracle
    have hQuery : pack W query = pack W a.2 :=
      pack_cast_query (direct_leaf_scheme_query_length cfg hn ht hJ b) a.2
    rw [hQuery] at hCall
    exact hCall
  · rw [direct_leaf_flattened_contribution_eq_answer harrays]
    have hAnswer := pack_answer_of_serverAt_eq (W := W) (treeLegacy n t jStar hn ht hStar hJ) b a.1 a.2 hServer
    change _ = pack W (P.toPIRScheme.answer b a.1 a.2)
    exact hAnswer.trans (direct_packed_answer_congr
      (TREE_toPIRScheme n t jStar hn ht hStar hJ).symm b a.1 a.2)

end DesignPIR.Lib.RTreeTime
