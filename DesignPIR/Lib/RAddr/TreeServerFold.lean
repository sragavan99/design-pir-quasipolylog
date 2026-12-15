import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.TreeServers.AnswerAssembly

/-! The dispatched tree answer returns its list within the same frontier as its accesses. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeServers TwoServers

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

private theorem answer_leaf_registers_of_frame {mode W n jStar level} {x y : Data 64}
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

/-- The banked leaf fold puts the return pointer at the first word after the input. -/
private theorem answer_leaf_with_header_execBounded {W L n jStar level T r : ℕ} (bank : Fin 64 → Fin r)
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
      y.regs (bank answerLeafOutputReg) = answerLeafHeader mode W n jStar level := by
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
    refine ⟨answer_leaf_registers_of_frame hs.registers hframe, fun addr haddr => ?_⟩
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
  · exact hhead

/-- A fitted callback yields the exact packed list and certifies every input, scratch and
output address of the compiled leaf program. -/
theorem answer_tree_code_exec {W L n jStar t T r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : bank.Injective) (mode : ServerSetupMode)
    (emit : Fin (t + 1) → Code Basis.standard r) (b : Fin (t + 1))
    (input output : List ℕ) (hn : 2 ≤ n)
    (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (call : AnswerTreeCall bank mode W L n jStar (serverLeafLevel t b) T b.val input output value (emit b)) :
    ∃ steps, ExecutesList W ((answerTreeCode (jStar := jStar) bank mode emit).program (bank answerLeafOutputReg))
        (.init (n :: b.val :: input)) output steps ∧
      steps ≤ answerTreeTime n jStar t b T ∧
      AddressesBelow W ((answerTreeCode (jStar := jStar) bank mode emit).program (bank answerLeafOutputReg))
        (n :: b.val :: input) L ∧
      ReturnsBelow W ((answerTreeCode (jStar := jStar) bank mode emit).program (bank answerLeafOutputReg))
        (n :: b.val :: input) L := by
  let level := serverLeafLevel t b
  let leaf := fun i => answerLeafCodeInBank bank mode jStar (serverLeafLevel t i) (emit i)
  let Q (y : Data r) := outputList y.mem (y.regs (bank answerLeafOutputReg)) = output ∧
    Fits W (y.regs (bank answerLeafOutputReg) + output.length) ∧
    y.regs (bank answerLeafOutputReg) + output.length < L
  have hL : 2 < L := by
    have h := call.answer_below
    unfold answerLeafHeader serverPayloadEnd at h
    have hbase : 3 ≤ serverPayloadBase mode W (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)) := by
      cases mode <;> simp [serverPayloadBase]
    omega
  have hleaf : ∃ y, ExecBounded W L (leaf b) (.init (n :: b.val :: input)) y
      (answerLeafTime n jStar level T) ∧ Q y := by
    obtain ⟨y, he, houtput, hhead⟩ := answer_leaf_with_header_execBounded bank hbank mode
      (n :: b.val :: input) value (emit b) call.width hn call.database_fit call.stage call.level_fits
      rfl call.input_end call.count_fit call.answer_fit call.answer_below call.callback
    refine ⟨y, he, houtput.trans call.answer_eq, ?_⟩
    rw [hhead, ← call.answer_eq, length_pack call.width]
    exact ⟨call.answer_fit.of_le (by omega), by have := call.answer_below; omega⟩
  obtain ⟨y, ⟨steps, hsteps, he⟩, houtput, hfit, hbelow⟩ :=
    dispatch_leaf_from_init_execBounded (bank 0) (bank 1) (fun h => (by decide : (0 : Fin 64) ≠ 1) (hbank h)) leaf b input call.server_fit hL Q hleaf
  have hrun := he.toExec.executesList (bank answerLeafOutputReg) (by rwa [houtput])
  rw [houtput] at hrun
  exact ⟨steps + 1, hrun, by simpa [answerTreeTime, level] using Nat.add_le_add_right hsteps 1,
    TwoServers.addressesBelow_of_execBoundedExact he (bank answerLeafOutputReg),
    returnsBelow_of_execBoundedExact he (bank answerLeafOutputReg) (houtput.symm ▸ hbelow)⟩

end DesignPIR.Lib.RAddr
