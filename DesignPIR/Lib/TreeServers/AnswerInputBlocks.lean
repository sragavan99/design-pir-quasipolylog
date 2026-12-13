import CslibFrontier.Computability.WordRAM.InputArray
import DesignPIR.Lib.TreeServers.AnswerBounds
import DesignPIR.Lib.TreeServers.CallbackGlue

/-! Recover the frozen packed query and server payload inside the leaf answer loop. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

/-- The two input blocks are adjacent and their exclusive word endpoints fit the
machine word and the caller's address frontier. -/
structure AnswerInputBlocks {q p : ℕ} (W L queryBase payloadBase : ℕ)
    (query : Bits q) (payload : Bits p) (mem : ℕ → ℕ) : Prop where
  query_holds : Block.HoldsList queryBase (pack W query) mem
  payload_holds : Block.HoldsList payloadBase (pack W payload) mem
  query_end : queryBase + (pack W query).length = payloadBase
  query_fit : Fits W (queryBase + (pack W query).length)
  query_below : queryBase + (pack W query).length ≤ L
  payload_fit : Fits W (payloadBase + (pack W payload).length)
  payload_below : payloadBase + (pack W payload).length ≤ L

/-- The word containing a logical payload bit lies strictly below the frontier. -/
theorem AnswerInputBlocks.payload_bit_address {q p W L queryBase payloadBase : ℕ}
    {query : Bits q} {payload : Bits p} {mem : ℕ → ℕ}
    (h : AnswerInputBlocks W L queryBase payloadBase query payload mem)
    (hW : 0 < W) (i : Fin p) :
    Fits W (payloadBase + i.val / W) ∧ payloadBase + i.val / W < L := by
  have haddr := Nat.add_lt_add_left (div_lt_pack_length hW payload i) payloadBase
  exact ⟨h.payload_fit.of_le haddr.le, haddr.trans_le h.payload_below⟩

/-- Scratch writes above the input preserve both original blocks. -/
theorem AnswerInputBlocks.frame {q p W L queryBase payloadBase : ℕ}
    {query : Bits q} {payload : Bits p} {mem mem' : ℕ → ℕ}
    (h : AnswerInputBlocks W L queryBase payloadBase query payload mem)
    (hframe : ∀ a < payloadBase + (pack W payload).length, mem' a = mem a) :
    AnswerInputBlocks W L queryBase payloadBase query payload mem' := by
  refine ⟨h.query_holds.frame ?_, h.payload_holds.frame (fun a _ ha => hframe a ha),
    h.query_end, h.query_fit, h.query_below, h.payload_fit, h.payload_below⟩
  intro a _ ha
  rw [h.query_end] at ha
  exact hframe a (ha.trans_le (Nat.le_add_right _ _))

/-- Read the two adjacent blocks from the input memory frame, using the exact
length metadata left by the leaf setup. -/
theorem AnswerLeafInvariant.holds_packed_inputs {W L n b jStar level q p : ℕ}
    {mode : ServerSetupMode} (hmode : mode ≠ .prep) (hW : 0 < W)
    {query : Bits q} {payload : Bits p}
    (hq : q = targetLength (firstTreeStage n) jStar (level + 1))
    (hp : p = serverPayloadLength mode n (2 ^ storageBits (firstTreeStage n) jStar level))
    {x : Data 64}
    (h : AnswerLeafInvariant mode W n jStar level
      (n :: b :: (pack W query ++ pack W payload)) x)
    (hFit : Fits W (answerLeafHeader mode W n jStar level))
    (hBelow : answerLeafHeader mode W n jStar level ≤ L) :
    AnswerInputBlocks W L (x.regs 27) (x.regs 28) query payload x.mem := by
  let qs := pack W query
  let ps := pack W payload
  have hQueryBase : x.regs 27 = 3 := h.registers.firstPayload
  have hPayloadBase : x.regs 28 = 3 + qs.length := by
    rw [h.registers.payloadBase]
    change serverPayloadBase mode W (targetLength (firstTreeStage n) jStar (level + 1)) =
      3 + (pack W query).length
    rw [length_pack hW, hq]
    cases mode with
    | prep => contradiction
    | online | direct => rfl
  have hPayloadEnd : x.regs 28 + ps.length = answerLeafHeader mode W n jStar level := by
    rw [h.registers.payloadBase]
    change serverPayloadBase mode W (targetLength (firstTreeStage n) jStar (level + 1)) +
      (pack W payload).length = answerLeafHeader mode W n jStar level
    rw [length_pack hW, hp]
    rfl
  have hQueryEnd : x.regs 27 + qs.length = x.regs 28 := by rw [hQueryBase, hPayloadBase]
  have hQueryBefore : x.regs 27 + qs.length ≤ answerLeafHeader mode W n jStar level := by
    rw [hQueryEnd, ← hPayloadEnd]
    exact Nat.le_add_right _ _
  have hInput : Block.HoldsList 3 (qs ++ ps)
      (Data.init (n :: b :: (qs ++ ps)) : Data 64).mem := by
    intro i
    change (Data.init (n :: b :: (qs ++ ps)) : Data 64).mem (3 + i.val) = (qs ++ ps)[i.val]
    simpa [Block.read, List.get_eq_getElem] using
      (Data.init_realizes_append (r := 64) [n, b] (qs ++ ps) []) i
  have hBoth : Block.HoldsList 3 (qs ++ ps) x.mem := by
    apply hInput.frame
    intro a _ ha
    apply h.inputMemory
    rw [← hPayloadEnd, hPayloadBase]
    simpa only [List.length_append, Nat.add_assoc] using ha
  obtain ⟨hQ, hP⟩ := Block.holdsList_append_iff.1 hBoth
  exact ⟨hQueryBase.symm ▸ hQ, hPayloadBase.symm ▸ hP, hQueryEnd,
    hFit.of_le hQueryBefore, hQueryBefore.trans hBelow, hPayloadEnd.symm ▸ hFit,
    hPayloadEnd.symm ▸ hBelow⟩

/-- The concrete scheme's input invariant exposes the frozen query and the
preprocessed table in online mode or the original database in direct mode. -/
theorem AnswerLeafInvariant.holds_scheme_input_blocks {n t jStar W L : ℕ}
    (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) {mode : ServerSetupMode} (hmode : mode ≠ .prep) (hW : 0 < W)
    (a : Bits n × Bits ((scheme cfg n t hn ht hJ).qlen b)) {x : Data 64}
    (h : AnswerLeafInvariant mode W n jStar (serverLeafLevel t b)
      (n :: b.val :: answerTreeInputTail mode (scheme cfg n t hn ht hJ) b W a) x)
    (hFit : Fits W (answerLeafHeader mode W n jStar (serverLeafLevel t b)))
    (hBelow : answerLeafHeader mode W n jStar (serverLeafLevel t b) ≤ L) :
    match mode with
    | .online => AnswerInputBlocks W L (x.regs 27) (x.regs 28) a.2
        ((scheme cfg n t hn ht hJ).prep b a.1) x.mem
    | .prep | .direct => AnswerInputBlocks W L (x.regs 27) (x.regs 28) a.2 a.1 x.mem := by
  have hDepth := server_leaf_depth cfg hn ht hJ b
  have hq := (scheme_queryLength cfg hn ht hJ b).trans (by rw [hDepth])
  cases mode with
  | prep => contradiction
  | online =>
    have hp : (scheme cfg n t hn ht hJ).dlen b =
        serverPayloadLength .online n (2 ^ storageBits (firstTreeStage n) jStar (serverLeafLevel t b)) := by
      rw [scheme_storageLength cfg hn ht hJ b _ hDepth, stored_length_eq_two_pow]
      rfl
    exact h.holds_packed_inputs hmode hW hq hp hFit hBelow
  | direct =>
    exact h.holds_packed_inputs hmode hW hq rfl hFit hBelow

/-- All temporary geometry can start after the word-aligned packed answer. -/
abbrev answerLeafScratchBase (mode : ServerSetupMode) (W n jStar level : ℕ) : ℕ :=
  answerLeafHeader mode W n jStar level + 1 + packedWordCount W (answerLeafLength n jStar level)

theorem AnswerLeafInvariant.scratch_base_eq {W n jStar level : ℕ}
    {mode : ServerSetupMode} {input : List ℕ} {x : Data 64}
    (h : AnswerLeafInvariant mode W n jStar level input x) :
    x.regs answerLeafOutputReg + 1 + x.regs 31 = answerLeafScratchBase mode W n jStar level := by
  rw [h.registers.header, h.registers.answerWords]

/-- Changes at or above the scratch base preserve both the immutable input and the
current answer when the callback's live registers are retained. -/
theorem LeafScalarFrame.frame_scratch {r W n jStar level : ℕ}
    {bank : Fin 64 → Fin r} {mode : ServerSetupMode} {input : List ℕ}
    {value : ℕ → TwoServers.Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x y : Data r}
    (h : LeafScalarFrame (W := W) bank mode input value i x) (hW : 0 < W)
    (hRegs : ∀ j : Fin 64, j.val ∈ [0, 1, 2, 3, 5, 10, 11, 12, 13, 14, 16, 26, 27, 28, 29, 30, 31] →
      y.regs (bank j) = x.regs (bank j))
    (hMem : ∀ a < answerLeafScratchBase mode W n jStar level, y.mem a = x.mem a) :
    LeafScalarFrame (W := W) bank mode input value i y := by
  have hSetup := h.input_frame.registers
  refine ⟨⟨(hRegs 0 (by decide)).trans h.fold_regs.index_eq,
      (hRegs 1 (by decide)).trans h.fold_regs.limit_eq,
      (hRegs 2 (by decide)).trans h.fold_regs.base_eq,
      (hRegs 5 (by decide)).trans h.fold_regs.increment_eq⟩,
    ⟨⟨(hRegs 10 (by decide)).trans hSetup.stage,
      (hRegs 11 (by decide)).trans hSetup.queryLength,
      (hRegs 12 (by decide)).trans hSetup.answerLength,
      (hRegs 13 (by decide)).trans hSetup.componentWidth,
      (hRegs 14 (by decide)).trans hSetup.components,
      (hRegs 16 (by decide)).trans hSetup.storedLength,
      (hRegs 26 (by decide)).trans hSetup.databaseLength,
      (hRegs 27 (by decide)).trans hSetup.firstPayload,
      (hRegs 28 (by decide)).trans hSetup.payloadBase,
      (hRegs 29 (by decide)).trans hSetup.payloadLength,
      (hRegs 30 (by decide)).trans hSetup.header,
      (hRegs 31 (by decide)).trans hSetup.answerWords⟩, ?_⟩, ?_,
    (hRegs 3 (by decide)).trans h.coordinate⟩
  · intro a ha
    change y.mem a = _
    have hs : a < answerLeafScratchBase mode W n jStar level := by
      unfold answerLeafScratchBase
      omega
    exact (hMem a hs).trans (h.input_frame.inputMemory a ha)
  · apply h.answer_frame.frame
    intro a _ ha
    apply hMem a
    simpa only [answerLeafScratchBase, length_pack hW] using ha

end DesignPIR.Lib.TreeServers
