import DesignPIR.Lib.TreeServers.BoundedContributions
import DesignPIR.Lib.TreeServers.ServerSetup

/-! Run the packed leaf-answer fold from the frozen server input layout. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TwoServers

/-- Bit length of the leaf's answer. -/
abbrev answerLeafLength (n jStar level : ℕ) : ℕ :=
  outputCount (firstTreeStage n) jStar (level + 1)

/-- Number of slots in the padded component list. -/
abbrev answerLeafComponents (n jStar level : ℕ) : ℕ :=
  2 ^ componentBits (firstTreeStage n) jStar (level + 1)

/-- The answer's list header occupies the first word following the input. -/
abbrev answerLeafHeader (mode : ServerSetupMode) (W n jStar level : ℕ) : ℕ :=
  serverPayloadEnd mode W n (targetLength (firstTreeStage n) jStar (level + 1))
    (2 ^ storageBits (firstTreeStage n) jStar level)

/-- The leaf answer halts with the list address in this register. -/
abbrev answerLeafOutputReg : Fin 64 := 30

private def setupBank : Fin 24 → Fin 64 := fun i => (Fin.natAdd 10 i).castAdd 30

private def initFoldRegsCode : Code Basis.standard 64 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.bin .mul 1 14 12)) <|
  .seq (.op (.const 5 1)) (.op (.bin .add 2 answerLeafOutputReg 5))

private def countAnswerWordsCode : Code Basis.standard 64 := packedWordCountCode 31 12 32 33 34

private def answerLeafStartCode (mode : ServerSetupMode) (jStar level : ℕ) :
    Code Basis.standard 64 :=
  .seq ((serverSetupCode mode jStar level).rename setupBank) <|
  .seq initFoldRegsCode countAnswerWordsCode

/-- Set up the leaf, fold a scalar contribution per component and answer coordinate, then
write the packed answer's length at the first free word. The contribution routine sees the
current flattened index in register `0` and returns its coordinate and bit in `3` and `4`. -/
def answerLeafCode (mode : ServerSetupMode) (jStar level : ℕ) (emit : Code Basis.standard 64) :
    Code Basis.standard 64 :=
  .seq (answerLeafStartCode mode jStar level) <| .seq (foldContributionsCode emit) (.op (.store answerLeafOutputReg 31))

/-- Instruction allowance through the store of the output header. A compiled program adds the
final halt instruction. -/
def answerLeafTime (n jStar level T : ℕ) : ℕ :=
  serverSetupTime n jStar level + 12 +
    (answerLeafComponents n jStar level * answerLeafLength n jStar level * (T + 11) + 2) + 1

/-- Stable setup registers available to a contribution routine. The fold itself uses slots 0–9. -/
structure AnswerLeafRegisters (mode : ServerSetupMode) (W n jStar level : ℕ) (x : Data 64) : Prop where
  stage : x.regs 10 = firstTreeStage n
  queryLength : x.regs 11 = targetLength (firstTreeStage n) jStar (level + 1)
  answerLength : x.regs 12 = answerLeafLength n jStar level
  componentWidth : x.regs 13 = componentBits (firstTreeStage n) jStar (level + 1)
  components : x.regs 14 = answerLeafComponents n jStar level
  storedLength : x.regs 16 = 2 ^ storageBits (firstTreeStage n) jStar level
  databaseLength : x.regs 26 = n
  firstPayload : x.regs 27 = 3
  payloadBase : x.regs 28 = serverPayloadBase mode W (targetLength (firstTreeStage n) jStar (level + 1))
  payloadLength : x.regs 29 = serverPayloadLength mode n (2 ^ storageBits (firstTreeStage n) jStar level)
  header : x.regs answerLeafOutputReg = answerLeafHeader mode W n jStar level
  answerWords : x.regs 31 = packedWordCount W (answerLeafLength n jStar level)

private theorem AnswerLeafRegisters.of_frame {mode W n jStar level} {x y : Data 64}
    (hx : AnswerLeafRegisters mode W n jStar level x)
    (hf : ∀ i : Fin 64, 10 ≤ i.val → y.regs i = x.regs i) :
    AnswerLeafRegisters mode W n jStar level y := by
  exact ⟨(hf 10 (by decide)).trans hx.stage,
    (hf 11 (by decide)).trans hx.queryLength, (hf 12 (by decide)).trans hx.answerLength,
    (hf 13 (by decide)).trans hx.componentWidth, (hf 14 (by decide)).trans hx.components,
    (hf 16 (by decide)).trans hx.storedLength, (hf 26 (by decide)).trans hx.databaseLength,
    (hf 27 (by decide)).trans hx.firstPayload, (hf 28 (by decide)).trans hx.payloadBase,
    (hf 29 (by decide)).trans hx.payloadLength, (hf 30 (by decide)).trans hx.header,
    (hf 31 (by decide)).trans hx.answerWords⟩

/-- In addition to the setup registers, the original count, input header, and packed query
and payload are preserved at every callback boundary. -/
structure AnswerLeafInvariant (mode : ServerSetupMode) (W n jStar level : ℕ) (input : List ℕ)
    (x : Data 64) : Prop where
  registers : AnswerLeafRegisters mode W n jStar level x
  inputMemory : ∀ a < answerLeafHeader mode W n jStar level,
    x.mem a = (Data.init input : Data 64).mem a

/-- The callback emits one scalar contribution while retaining the fold registers, immutable
input, and current answer. The index is interpreted by `value`. -/
def AnswerLeafCallback (mode : ServerSetupMode) (W L n jStar level T : ℕ) (input : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar level)) (emit : Code Basis.standard 64) : Prop :=
  let A := answerLeafLength n jStar level
  let N := answerLeafComponents n jStar level * A
  let base := answerLeafHeader mode W n jStar level + 1
  ∀ i s, i < N → ContributionRegs i N base s → AnswerLeafInvariant mode W n jStar level input s →
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
    ∃ t, ExecBounded W L emit s t T ∧ ContributionRegs i N base t ∧
      AnswerLeafInvariant mode W n jStar level input t ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) t.mem ∧
      t.regs 3 = (value i).1.val ∧ t.regs 4 = (value i).2.val

private theorem initFoldRegsCode_execBounded {W L A C header : ℕ} {x : Data 64}
    (hA : x.regs 12 = A) (hC : x.regs 14 = C) (hh : x.regs answerLeafOutputReg = header)
    (hW : 0 < W) (hcount : Fits W (C * A)) (hbase : Fits W (header + 1)) :
    ∃ y, ExecBounded W L initFoldRegsCode x y 4 ∧
      ContributionRegs 0 (C * A) (header + 1) y ∧ y.mem = x.mem ∧
      ∀ i : Fin 64, 10 ≤ i.val → y.regs i = x.regs i := by
  have hzero := fits_zero W
  have hone := fits_one hW.ne'
  have hrun : ∃ y, Exec W initFoldRegsCode x y 4 ∧
      ContributionRegs 0 (C * A) (header + 1) y ∧ y.mem = x.mem ∧
      ∀ i : Fin 64, 10 ≤ i.val → y.regs i = x.regs i := by
    unfold initFoldRegsCode
    wram_exec [hzero, hone, hA, hC, hh, hcount, hbase, answerLeafOutputReg]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ?_⟩
    · wram_simp
    · wram_simp [hA, hC]
    · wram_simp [hh]
    · wram_simp
    · intro i hi
      have hne (j : Fin 64) (hj : j.val < 10) : i ≠ j := by
        rintro rfl
        omega
      wram_simp [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 5 (by decide)]
  obtain ⟨y, hy, hpost⟩ := hrun
  exact ⟨y, (ExecBoundedExact.of_exec_regOnly (by decide) hy).within, hpost⟩

private theorem init_zero_answer {W A base : ℕ} {input : List ℕ}
    (hbase : input.length < base) (value : ℕ → Contribution A) :
    Block.HoldsList base (pack W (contributionPrefix value 0)) (Data.init input : Data 64).mem := by
  intro i
  change (Data.init input : Data 64).mem (base + i.val) = (pack W (contributionPrefix value 0))[i.val]
  have he : base + i.val = (base + i.val - 1) + 1 := by omega
  rw [he, Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
    Option.getD_none, get_elem_pack _ _ i.isLt]
  have hz : chunkBits W (contributionPrefix value 0) i.val = fun _ => 0 := by
    funext j
    simp [chunkBits, contributionPrefix]
  simp [hz, wordOfBits]

private theorem answer_leaf_start_execBounded {W L n jStar level : ℕ} (mode : ServerSetupMode)
    (input : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level))
    (hW : 0 < W) (hn : 2 ≤ n) (hfit : Fits W (2 * n))
    (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i)
    (hheader : (Data.init input : Data 64).mem 1 = n)
    (hinputEnd : input.length + 1 = answerLeafHeader mode W n jStar level)
    (hcount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (haddress : Fits W (answerLeafHeader mode W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level)))
    (hbelow : answerLeafHeader mode W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level) ≤ L) :
    ∃ c, ExecBounded W L (answerLeafStartCode mode jStar level) (.init input) c
        (serverSetupTime n jStar level + 12) ∧
      ContributionRegs 0 (answerLeafComponents n jStar level * answerLeafLength n jStar level)
        (answerLeafHeader mode W n jStar level + 1) c ∧
      AnswerLeafInvariant mode W n jStar level input c ∧
      Block.HoldsList (answerLeafHeader mode W n jStar level + 1)
        (pack W (contributionPrefix value 0)) c.mem := by
  let x : Data 64 := Data.init input
  let A := answerLeafLength n jStar level
  let C := answerLeafComponents n jStar level
  let header := answerLeafHeader mode W n jStar level
  have hheaderPos : 1 ≤ header := by omega
  have hL : 1 < L := by omega
  have hA : Fits W A := (hfits level le_rfl).output
  have hheaderFit : Fits W header := haddress.of_le (by omega)
  have hbaseFit : Fits W (header + 1) := haddress.of_le (by omega)
  obtain ⟨a, ha, haSetup, _⟩ := TreeMain.execBounded_rename_post
    (show Function.Injective setupBank from
      (Fin.castAdd_injective 34 30).comp (Fin.natAdd_injective 24 10)) (x := x)
    (server_setup_code_execBounded (W := W) (L := L) (jStar := jStar) (level := level)
      mode (show (x.comap setupBank).mem 1 = n from hheader) hL hn hfit hstage hfits hheaderFit)
  have haA : a.regs 12 = A := haSetup.answerLength
  obtain ⟨b, hb, hbRegs, hbMem, hbFrame⟩ := initFoldRegsCode_execBounded (L := L)
    haA (show a.regs 14 = C from haSetup.components)
    (show a.regs answerLeafOutputReg = header from haSetup.payloadEnd) hW hcount hbaseFit
  have hbA : b.regs 12 = A := (hbFrame 12 (by decide)).trans haA
  obtain ⟨c, hc, hcWords, hcLength, hcMem, hcFrame⟩ := packed_word_count_code_exec_within
    (x := b) (dst := 31) (len := 12) (width := 32) (rem := 33) (scratch := 34)
    (by decide) hW (hbA.symm ▸ hA)
  have hcEarlier (i : Fin 64) (hi : i.val ≤ 30) : c.regs i = b.regs i := by
    by_cases h : i = 12
    · subst i
      exact hcLength
    have hne (j : Fin 64) (hj : 30 < j.val) : i ≠ j := by
      rintro rfl
      omega
    exact hcFrame i (hne 31 (by decide)) h (hne 32 (by decide)) (hne 33 (by decide)) (hne 34 (by decide))
  have hcSetup (i : Fin 64) (hi : 10 ≤ i.val) (hj : i.val ≤ 30) : c.regs i = a.regs i :=
    (hcEarlier i hj).trans (hbFrame i hi)
  have hcRegs : ContributionRegs 0 (C * A) (header + 1) c :=
    ⟨(hcEarlier 0 (by decide)).trans hbRegs.index_eq, (hcEarlier 1 (by decide)).trans hbRegs.limit_eq,
      (hcEarlier 2 (by decide)).trans hbRegs.base_eq, (hcEarlier 5 (by decide)).trans hbRegs.increment_eq⟩
  have hcMem' : c.mem = x.mem := hcMem.trans (hbMem.trans haSetup.mem)
  have hcI : AnswerLeafInvariant mode W n jStar level input c := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcWords.trans (congrArg _ hbA)⟩,
      fun addr _ => congrFun hcMem' addr⟩
    · exact (hcSetup 10 (by decide) (by decide)).trans haSetup.stage
    · exact (hcSetup 11 (by decide) (by decide)).trans haSetup.queryLength
    · exact (hcSetup 12 (by decide) (by decide)).trans haSetup.answerLength
    · exact (hcSetup 13 (by decide) (by decide)).trans haSetup.componentWidth
    · exact (hcSetup 14 (by decide) (by decide)).trans haSetup.components
    · exact (hcSetup 16 (by decide) (by decide)).trans haSetup.storedLength
    · exact (hcSetup 26 (by decide) (by decide)).trans haSetup.databaseLength
    · exact (hcSetup 27 (by decide) (by decide)).trans haSetup.firstPayload
    · exact (hcSetup 28 (by decide) (by decide)).trans haSetup.payloadBase
    · exact (hcSetup 29 (by decide) (by decide)).trans haSetup.payloadLength
    · exact (hcSetup 30 (by decide) (by decide)).trans haSetup.payloadEnd
  have hcPack : Block.HoldsList (header + 1) (pack W (contributionPrefix value 0)) c.mem := by
    rw [hcMem']
    exact init_zero_answer (by omega) value
  have hcBound : ExecBounded W L countAnswerWordsCode b c 8 :=
    ExecBounded.of_execWithin_regOnly (by decide) hc
  exact ⟨c, ha.seq (hb.seq hcBound), hcRegs, hcI, hcPack⟩

/-- Combine setup and the bounded contribution loop from a frozen length-prefixed input.
The answer occupies formerly zero words after the input, and the final store installs its
packed word count. The postcondition is the list returned by halting in `answerLeafOutputReg`. -/
theorem answerLeafCode_execBounded {W L n jStar level T : ℕ} (mode : ServerSetupMode)
    (input : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level))
    (emit : Code Basis.standard 64)
    (hW : 0 < W) (hn : 2 ≤ n) (hfit : Fits W (2 * n))
    (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i)
    (hheader : (Data.init input : Data 64).mem 1 = n)
    (hinputEnd : input.length + 1 = answerLeafHeader mode W n jStar level)
    (hcount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (haddress : Fits W (answerLeafHeader mode W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level)))
    (hbelow : answerLeafHeader mode W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level) ≤ L)
    (hemit : AnswerLeafCallback mode W L n jStar level T input value emit) :
    ∃ y, ExecBounded W L (answerLeafCode mode jStar level emit) (.init input) y
        (answerLeafTime n jStar level T) ∧
      AnswerLeafInvariant mode W n jStar level input y ∧
      outputList y.mem (y.regs answerLeafOutputReg) =
        pack W (contributionPrefix value (answerLeafComponents n jStar level * answerLeafLength n jStar level)) ∧
      Fits W (y.regs answerLeafOutputReg + packedWordCount W (answerLeafLength n jStar level)) := by
  let A := answerLeafLength n jStar level
  let C := answerLeafComponents n jStar level
  let header := answerLeafHeader mode W n jStar level
  let words := packedWordCount W A
  have hA : Fits W A := (hfits level le_rfl).output
  obtain ⟨c, hc, hcRegs, hcI, hcPack⟩ := answer_leaf_start_execBounded mode input value
    hW hn hfit hstage hfits hheader hinputEnd hcount haddress hbelow
  have hstable (s t : Data 64) (hs : AnswerLeafInvariant mode W n jStar level input s)
      (hframe : ∀ i : Fin 64, 10 ≤ i.val → t.regs i = s.regs i) (i : Fin A) (bit : F2)
      (hmem : t.mem = xorPackedBit W (header + 1) i.val bit.val s.mem) :
      AnswerLeafInvariant mode W n jStar level input t := by
    refine ⟨hs.registers.of_frame hframe, fun addr haddr => ?_⟩
    have hsep : addr ≠ header + 1 + i.val / W :=
      (haddr.trans_le ((Nat.le_succ header).trans (Nat.le_add_right _ _))).ne
    rw [hmem, xorPackedBit_outside_word _ hsep]
    exact hs.inputMemory addr haddr
  obtain ⟨d, hd, _, hdI, hdPack⟩ := foldContributionsCode_execBounded value emit
    (AnswerLeafInvariant mode W n jStar level input) hW hcount hA haddress hbelow
    hstable hemit hcRegs hcI hcPack
  let y := d.write header words
  have hstore : ExecBounded (B := Basis.standard) W L (.op (.store answerLeafOutputReg 31)) d y 1 := by
    have h : d.regs answerLeafOutputReg < L := hdI.registers.header.symm ▸ (by omega : header < L)
    simpa only [hdI.registers.header, hdI.registers.answerWords, y, words] using
      (ExecBounded.store (B := Basis.standard) (w := W) (s := 31) h)
  refine ⟨y, (hc.seq (hd.seq hstore)).mono ?_, ⟨hdI.registers.of_frame (fun _ _ => rfl), ?_⟩, ?_, ?_⟩
  · unfold answerLeafTime
    omega
  · intro addr haddr
    rw [show y.mem = Function.update d.mem header words from rfl, Function.update_of_ne (by omega)]
    exact hdI.inputMemory addr haddr
  · change outputList y.mem (d.regs answerLeafOutputReg) = _
    rw [hdI.registers.header]
    refine outputList_eq_iff.mpr ⟨?_, hdPack.frame ?_⟩
    · rw [show y.mem = Function.update d.mem header words from rfl, Function.update_self, length_pack hW]
    · intro addr hlo _
      rw [show y.mem = Function.update d.mem header words from rfl, Function.update_of_ne (by omega)]
  · change Fits W (d.regs answerLeafOutputReg + words)
    rw [hdI.registers.header]
    exact haddress.of_le (Nat.add_le_add_right (Nat.le_succ header) words)

/-- The same leaf loop with a register bank chosen by the caller. The contribution
callback can use the caller's remaining registers as workspace. -/
def answerLeafCodeInBank {r : ℕ} (bank : Fin 64 → Fin r) (mode : ServerSetupMode)
    (jStar level : ℕ) (emit : Code Basis.standard r) : Code Basis.standard r :=
  .seq ((answerLeafStartCode mode jStar level).rename bank) <|
  .seq (foldContributionsCodeInBank bank emit)
    (.op (.store (bank answerLeafOutputReg) (bank 31)))

/-- Callback contract for the leaf loop when the fold registers occupy an embedded bank. -/
def AnswerLeafCallbackInBank {r : ℕ} (bank : Fin 64 → Fin r)
    (mode : ServerSetupMode) (W L n jStar level T : ℕ) (input : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar level)) (emit : Code Basis.standard r) : Prop :=
  let A := answerLeafLength n jStar level
  let N := answerLeafComponents n jStar level * A
  let base := answerLeafHeader mode W n jStar level + 1
  ∀ i s, i < N → ContributionRegs i N base (s.comap bank) →
    AnswerLeafInvariant mode W n jStar level input (s.comap bank) →
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
    ∃ t, ExecBounded W L emit s t T ∧ ContributionRegs i N base (t.comap bank) ∧
      AnswerLeafInvariant mode W n jStar level input (t.comap bank) ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) t.mem ∧
      t.regs (bank 3) = (value i).1.val ∧ t.regs (bank 4) = (value i).2.val

/-- Check the whole leaf loop with space for a larger callback bank. -/
theorem answer_leaf_in_bank_execBounded {W L n jStar level T r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : bank.Injective) (mode : ServerSetupMode)
    (input : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level))
    (emit : Code Basis.standard r)
    (hW : 0 < W) (hn : 2 ≤ n) (hfit : Fits W (2 * n))
    (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i)
    (hheader : (Data.init input : Data 64).mem 1 = n)
    (hinputEnd : input.length + 1 = answerLeafHeader mode W n jStar level)
    (hcount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (haddress : Fits W (answerLeafHeader mode W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level)))
    (hbelow : answerLeafHeader mode W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level) ≤ L)
    (hemit : AnswerLeafCallbackInBank bank mode W L n jStar level T input value emit) :
    ∃ y, ExecBounded W L (answerLeafCodeInBank bank mode jStar level emit) (.init input) y
        (answerLeafTime n jStar level T) ∧
      outputList y.mem (y.regs (bank answerLeafOutputReg)) =
        pack W (contributionPrefix value (answerLeafComponents n jStar level * answerLeafLength n jStar level)) ∧
      Fits W (y.regs (bank answerLeafOutputReg) + packedWordCount W (answerLeafLength n jStar level)) := by
  let A := answerLeafLength n jStar level
  let C := answerLeafComponents n jStar level
  let header := answerLeafHeader mode W n jStar level
  let words := packedWordCount W A
  let I (s : Data r) := AnswerLeafInvariant mode W n jStar level input (s.comap bank)
  have hA : Fits W A := (hfits level le_rfl).output
  obtain ⟨c, hc, ⟨hcRegs, hcI, hcPack⟩, _⟩ := TreeMain.execBounded_rename_post (x := .init input) hbank
    (answer_leaf_start_execBounded mode input value
      hW hn hfit hstage hfits hheader hinputEnd hcount haddress hbelow)
  have hstable (s t : Data r) (hs : I s)
      (hframe : ∀ i : Fin 64, 10 ≤ i.val → t.regs (bank i) = s.regs (bank i))
      (_ : ∀ a, (∀ j, bank j ≠ a) → t.regs a = s.regs a)
      (i : Fin A) (bit : F2)
      (hmem : t.mem = xorPackedBit W (header + 1) i.val bit.val s.mem) : I t := by
    refine ⟨hs.registers.of_frame hframe, fun addr haddr => ?_⟩
    have hsep : addr ≠ header + 1 + i.val / W :=
      (haddr.trans_le ((Nat.le_succ header).trans (Nat.le_add_right _ _))).ne
    change t.mem addr = _
    rw [hmem, xorPackedBit_outside_word _ hsep]
    exact hs.inputMemory addr haddr
  obtain ⟨d, hd, _, hdI, hdPack⟩ := fold_contributions_in_bank_execBounded bank hbank value emit I
    hW hcount hA haddress hbelow hstable hemit hcRegs hcI hcPack
  have hhead : d.regs (bank answerLeafOutputReg) = header := hdI.registers.header
  have hwords : d.regs (bank 31) = words := hdI.registers.answerWords
  let y := d.write header words
  have hstore : ExecBounded (B := Basis.standard) W L (.op (.store (bank answerLeafOutputReg) (bank 31)))
      d y 1 := by
    have h : d.regs (bank answerLeafOutputReg) < L := hhead.symm ▸ (by omega : header < L)
    simpa only [hhead, hwords, y] using (ExecBounded.store (B := Basis.standard) (w := W) (s := bank 31) h)
  refine ⟨y, (hc.seq (hd.seq hstore)).mono (by unfold answerLeafTime; omega), ?_, ?_⟩
  · change outputList y.mem (d.regs (bank answerLeafOutputReg)) = _
    rw [hhead]
    refine outputList_eq_iff.mpr ⟨?_, hdPack.frame ?_⟩
    · rw [show y.mem = Function.update d.mem header words from rfl, Function.update_self, length_pack hW]
    · intro addr hlo _
      rw [show y.mem = Function.update d.mem header words from rfl, Function.update_of_ne (by omega)]
  · change Fits W (d.regs (bank answerLeafOutputReg) + words)
    rw [hhead]
    exact haddress.of_le (Nat.add_le_add_right (Nat.le_succ header) words)

/-- A flattened scan visits one pair (component slot, answer coordinate) per index.
The value outside the scan can be arbitrary because the loop never makes that call. -/
def flattenedLeafContribution {C A : ℕ} (hA : 0 < A) (value : Fin C → Bits A)
    (i : ℕ) : Contribution A :=
  if hi : i < C * A then
    let pair := finProdFinEquiv.symm ⟨i, hi⟩
    (pair.2, value pair.1 pair.2)
  else (⟨0, hA⟩, 0)

/-- Within the scan length, the callback gives the bit at the row-major index. -/
theorem flattenedLeafContribution_at {C A : ℕ} (hA : 0 < A) (value : Fin C → Bits A)
    (i : Fin (C * A)) :
    flattenedLeafContribution hA value i.val = (i.modNat, value i.divNat i.modNat) := by
  simp only [flattenedLeafContribution, dite_eq_left i.isLt]
  rfl

/-- The flattened accumulator sums the component vectors coordinatewise. In particular, the
vectors from `leaf_answer_eq_sum_components` or `leaf_answer_eq_sum_direct_probes` give the
same answer as the scan. -/
theorem contributionPrefix_flattenedLeafContribution {C A : ℕ} (hA : 0 < A)
    (value : Fin C → Bits A) :
    contributionPrefix (flattenedLeafContribution hA value) (C * A) =
      fun o => ∑ slot : Fin C, value slot o := by
  funext o
  let f (i : Fin (C * A)) := if o = (flattenedLeafContribution hA value i.val).1 then
    (flattenedLeafContribution hA value i.val).2 else 0
  have hpair (pair : Fin C × Fin A) : flattenedLeafContribution hA value (finProdFinEquiv pair).val =
      (pair.2, value pair.1 pair.2) := by
    rw [flattenedLeafContribution, dite_eq_left (finProdFinEquiv pair).isLt, Equiv.symm_apply_apply]
  calc
    _ = ∑ i : Fin (C * A), f i :=
      (Fin.sum_univ_eq_sum_range (fun t => if o = (flattenedLeafContribution hA value t).1 then
        (flattenedLeafContribution hA value t).2 else 0) (C * A)).symm
    _ = ∑ pair : Fin C × Fin A, f (finProdFinEquiv pair) := (finProdFinEquiv.sum_comp f).symm
    _ = ∑ slot : Fin C, value slot o := by
      rw [Fintype.sum_prod_type]
      simp only [f, hpair]
      simp

/-- The frozen online and direct inputs end immediately before the answer header. -/
theorem answerLeafHeader_of_input {W n jStar level : ℕ} (mode : ServerSetupMode)
    (hmode : mode ≠ .prep) (hW : 0 < W) (b : ℕ)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (payload : Bits (serverPayloadLength mode n (2 ^ storageBits (firstTreeStage n) jStar level))) :
    ([n, b] ++ pack W query ++ pack W payload).length + 1 = answerLeafHeader mode W n jStar level := by
  cases mode with
  | prep => contradiction
  | online | direct =>
    simp only [List.length_append, List.length_cons, List.length_nil, length_pack hW,
      answerLeafHeader, serverPayloadEnd, serverPayloadBase]
    omega

end DesignPIR.Lib.TreeServers
