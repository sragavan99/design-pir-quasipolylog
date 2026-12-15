import DesignPIR.Lib.RTreeTime.Contracts
import DesignPIR.Lib.RTreeTime.DirectSetupBounds
import DesignPIR.Lib.RTreeTime.Shape
import DesignPIR.Lib.RAddr.TreeServerFold
import DesignPIR.Lib.TreeServers.AnswerBounds

/-! Run the direct leaf fold without computing an unused stored-table length. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit RTimingFacts TreeBuild TreeMain TreeServers TwoServers
open private setupBank initFoldRegsCode countAnswerWordsCode initFoldRegsCode_execBounded init_zero_answer
  from DesignPIR.Lib.RAddr.TreeServerFold

/-- The direct leaf's stable dimensional registers. Its input payload is the database. -/
structure DirectLeafRegisters (W n jStar level : ℕ) (x : Data 64) : Prop where
  stage : x.regs 10 = firstTreeStage n
  queryLength : x.regs 11 = targetLength (firstTreeStage n) jStar (level + 1)
  answerLength : x.regs 12 = answerLeafLength n jStar level
  componentWidth : x.regs 13 = componentBits (firstTreeStage n) jStar (level + 1)
  components : x.regs 14 = answerLeafComponents n jStar level
  databaseLength : x.regs 26 = n
  firstPayload : x.regs 27 = 3
  payloadBase : x.regs 28 = TreeServers.serverPayloadBase .direct W (targetLength (firstTreeStage n) jStar (level + 1))
  payloadLength : x.regs 29 = n
  header : x.regs answerLeafOutputReg = answerLeafHeader .direct W n jStar level
  answerWords : x.regs 31 = packedWordCount W (answerLeafLength n jStar level)

/-- Direct scalar calls preserve the setup registers and the packed query and database. -/
structure DirectLeafInvariant (W n jStar level : ℕ) (input : List ℕ) (x : Data 64) : Prop where
  registers : DirectLeafRegisters W n jStar level x
  inputMemory : ∀ a < answerLeafHeader .direct W n jStar level, x.mem a = (Data.init input : Data 64).mem a

/-- One direct callback emits the exact next bit while preserving the packed accumulator. -/
def DirectLeafCallbackInBank {r : ℕ} (bank : Fin 64 → Fin r)
    (W L n jStar level T : ℕ) (input : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar level)) (emit : Code Basis.standard r) : Prop :=
  let A := answerLeafLength n jStar level
  let count := answerLeafComponents n jStar level * A
  let base := answerLeafHeader .direct W n jStar level + 1
  ∀ i s, i < count → ContributionRegs i count base (s.comap bank) →
    DirectLeafInvariant W n jStar level input (s.comap bank) →
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
    ∃ t, ExecBounded W L emit s t T ∧ ContributionRegs i count base (t.comap bank) ∧
      DirectLeafInvariant W n jStar level input (t.comap bank) ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) t.mem ∧
      t.regs (bank 3) = (value i).1.val ∧ t.regs (bank 4) = (value i).2.val

/-- The direct scalar programs are fixed before the database length and satisfy their input,
address and time bounds at every word length permitted by the linear frontier. -/
def DirectScalarsFor {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  ∃ (C : ℝ) (Kaddr n₀ r : ℕ) (bank : Fin 64 → Fin r) (emit : Fin (t + 1) → Code Basis.standard r),
    bank.Injective ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W B : ℕ), Kaddr * n ≤ B → n + B ≤ 2 ^ W →
      let P := TREE n t jStar hn ht hStar hJ
      let level := serverLeafLevel t b
      let A := answerLeafLength n jStar level
      let count := answerLeafComponents n jStar level * A
      ∀ a : Bits n × Bits (P.qlen b), ∃ (T : ℕ) (value : ℕ → Contribution A),
        (T : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * level + 3)) ∧
        DirectLeafCallbackInBank bank W B n jStar level T
          ([n, b.val] ++ pack W a.2 ++ pack W a.1) value (emit b) ∧
        pack W (contributionPrefix value count) = pack W (P.answer b (P.prep a.1) a.2)

private def directLeafStartCode (jStar level : ℕ) : Code Basis.standard 64 :=
  .seq ((directServerSetupCode jStar level).rename setupBank) (.seq initFoldRegsCode countAnswerWordsCode)

/-- Initialize the packed direct input, run the scalar fold, and store the answer's word count. -/
def directLeafCode {r : ℕ} (bank : Fin 64 → Fin r) (jStar level : ℕ)
    (emit : Code Basis.standard r) : Code Basis.standard r :=
  .seq ((directLeafStartCode jStar level).rename bank) <|
    .seq (foldContributionsCodeInBank bank emit)
      (.op (.store (bank answerLeafOutputReg) (bank 31)))

private theorem direct_leaf_registers_of_frame {W n jStar level} {x y : Data 64}
    (hx : DirectLeafRegisters W n jStar level x)
    (hf : ∀ i : Fin 64, 10 ≤ i.val → y.regs i = x.regs i) :
    DirectLeafRegisters W n jStar level y := by
  exact ⟨(hf 10 (by decide)).trans hx.stage,
    (hf 11 (by decide)).trans hx.queryLength, (hf 12 (by decide)).trans hx.answerLength,
    (hf 13 (by decide)).trans hx.componentWidth, (hf 14 (by decide)).trans hx.components,
    (hf 26 (by decide)).trans hx.databaseLength,
    (hf 27 (by decide)).trans hx.firstPayload, (hf 28 (by decide)).trans hx.payloadBase,
    (hf 29 (by decide)).trans hx.payloadLength, (hf 30 (by decide)).trans hx.header,
    (hf 31 (by decide)).trans hx.answerWords⟩

private theorem direct_leaf_start_execBounded {W L n jStar level : ℕ}
    (input : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level))
    (hW : 0 < W) (hn : 2 ≤ n) (hfit : Fits W (2 * n))
    (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, DirectLevelFits W (firstTreeStage n) jStar i)
    (hheader : (Data.init input : Data 64).mem 1 = n)
    (hinputEnd : input.length + 1 = answerLeafHeader .direct W n jStar level)
    (hcount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (haddress : Fits W (answerLeafHeader .direct W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level)))
    (hbelow : answerLeafHeader .direct W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level) ≤ L) :
    ∃ c, ExecBounded W L (directLeafStartCode jStar level) (.init input) c
        (serverSetupTime n jStar level + 12) ∧
      ContributionRegs 0 (answerLeafComponents n jStar level * answerLeafLength n jStar level)
        (answerLeafHeader .direct W n jStar level + 1) c ∧
      DirectLeafInvariant W n jStar level input c ∧
      Block.HoldsList (answerLeafHeader .direct W n jStar level + 1)
        (pack W (contributionPrefix value 0)) c.mem := by
  let x : Data 64 := Data.init input
  let A := answerLeafLength n jStar level
  let C := answerLeafComponents n jStar level
  let header := answerLeafHeader .direct W n jStar level
  have hheaderPos : 1 ≤ header := by omega
  have hL : 1 < L := by omega
  have hA : Fits W A := (hfits level le_rfl).output
  have hheaderFit : Fits W header := haddress.of_le (by omega)
  have hbaseFit : Fits W (header + 1) := haddress.of_le (by omega)
  obtain ⟨a, ha, haSetup, _⟩ := TreeMain.execBounded_rename_post
    (show Function.Injective setupBank from
      (Fin.castAdd_injective 34 30).comp (Fin.natAdd_injective 24 10)) (x := x)
    (direct_server_setup_execBounded (W := W) (L := L) (jStar := jStar) (level := level)
      (show (x.comap setupBank).mem 1 = n from hheader) hL hn hfit hstage hfits
      (hcount.of_le (Nat.le_mul_of_pos_right _ (output_count_pos ..))) hheaderFit)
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
  have hcI : DirectLeafInvariant W n jStar level input c := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcWords.trans (congrArg _ hbA)⟩,
      fun addr _ => congrFun hcMem' addr⟩
    · exact (hcSetup 10 (by decide) (by decide)).trans haSetup.stage
    · exact (hcSetup 11 (by decide) (by decide)).trans haSetup.queryLength
    · exact (hcSetup 12 (by decide) (by decide)).trans haSetup.answerLength
    · exact (hcSetup 13 (by decide) (by decide)).trans haSetup.componentWidth
    · exact (hcSetup 14 (by decide) (by decide)).trans haSetup.components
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
theorem direct_leaf_execBounded {W L n jStar level T r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : bank.Injective)
    (input : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level))
    (emit : Code Basis.standard r)
    (hW : 0 < W) (hn : 2 ≤ n) (hfit : Fits W (2 * n))
    (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, DirectLevelFits W (firstTreeStage n) jStar i)
    (hheader : (Data.init input : Data 64).mem 1 = n)
    (hinputEnd : input.length + 1 = answerLeafHeader .direct W n jStar level)
    (hcount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (haddress : Fits W (answerLeafHeader .direct W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level)))
    (hbelow : answerLeafHeader .direct W n jStar level + 1 +
      packedWordCount W (answerLeafLength n jStar level) ≤ L)
    (hemit : DirectLeafCallbackInBank bank W L n jStar level T input value emit) :
    ∃ y, ExecBounded W L (directLeafCode bank jStar level emit) (.init input) y
        (answerLeafTime n jStar level T) ∧
      outputList y.mem (y.regs (bank answerLeafOutputReg)) =
        pack W (contributionPrefix value (answerLeafComponents n jStar level * answerLeafLength n jStar level)) ∧
      y.regs (bank answerLeafOutputReg) = answerLeafHeader .direct W n jStar level := by
  let A := answerLeafLength n jStar level
  let C := answerLeafComponents n jStar level
  let header := answerLeafHeader .direct W n jStar level
  let words := packedWordCount W A
  let I (s : Data r) := DirectLeafInvariant W n jStar level input (s.comap bank)
  have hA : Fits W A := (hfits level le_rfl).output
  obtain ⟨c, hc, ⟨hcRegs, hcI, hcPack⟩, _⟩ := TreeMain.execBounded_rename_post (x := .init input) hbank
    (direct_leaf_start_execBounded input value
      hW hn hfit hstage hfits hheader hinputEnd hcount haddress hbelow)
  have hstable (s t : Data r) (hs : I s)
      (hframe : ∀ i : Fin 64, 10 ≤ i.val → t.regs (bank i) = s.regs (bank i))
      (_ : ∀ a, (∀ j, bank j ≠ a) → t.regs a = s.regs a)
      (i : Fin A) (bit : F2)
      (hmem : t.mem = xorPackedBit W (header + 1) i.val bit.val s.mem) : I t := by
    refine ⟨direct_leaf_registers_of_frame hs.registers hframe, fun addr haddr => ?_⟩
    have haddr' : addr < header := haddr
    have hsep : addr ≠ header + 1 + i.val / W :=
      (haddr'.trans_le ((Nat.le_succ header).trans (Nat.le_add_right _ _))).ne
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



/-- Dispatch to the direct routine without deriving the size of a stored leaf table. -/
def directTreeCode {t jStar r : ℕ} (bank : Fin 64 → Fin r)
    (emit : Fin (t + 1) → Code Basis.standard r) : Code Basis.standard r :=
  dispatchLeafFromInitCode (bank 0) (bank 1) fun b =>
    directLeafCode bank jStar (serverLeafLevel t b) (emit b)

/-- The fitted direct dispatch runs the selected leaf and returns the same accumulator as the
scalar specification. The list header and entries all lie within the address frontier. -/
theorem direct_tree_code_execBounded {W B n jStar t T r : ℕ}
    (bank : Fin 64 → Fin r) (hbank : bank.Injective) (emit : Fin (t + 1) → Code Basis.standard r)
    (b : Fin (t + 1)) (input output : List ℕ) (hn : 2 ≤ n)
    (value : ℕ → Contribution (answerLeafLength n jStar (serverLeafLevel t b)))
    (hW : 0 < W) (hServer : Fits W (max 2 b.val)) (hDb : Fits W (2 * n))
    (hStage : (serverLeafLevel t b + 1) * jStar ≤ firstTreeStage n)
    (hLevels : ∀ i ≤ serverLeafLevel t b, DirectLevelFits W (firstTreeStage n) jStar i)
    (hEnd : (n :: b.val :: input).length + 1 = answerLeafHeader .direct W n jStar (serverLeafLevel t b))
    (hCount : Fits W (answerLeafComponents n jStar (serverLeafLevel t b) * answerLeafLength n jStar (serverLeafLevel t b)))
    (hFit : Fits W (answerLeafHeader .direct W n jStar (serverLeafLevel t b) + 1 +
      packedWordCount W (answerLeafLength n jStar (serverLeafLevel t b))))
    (hBelow : answerLeafHeader .direct W n jStar (serverLeafLevel t b) + 1 +
      packedWordCount W (answerLeafLength n jStar (serverLeafLevel t b)) ≤ B)
    (hCallback : DirectLeafCallbackInBank bank W B n jStar (serverLeafLevel t b) T
      (n :: b.val :: input) value (emit b))
    (hAnswer : pack W (contributionPrefix value (answerLeafComponents n jStar (serverLeafLevel t b) *
      answerLeafLength n jStar (serverLeafLevel t b))) = output) :
    ∃ y m, ExecBoundedExact W B (directTreeCode (jStar := jStar) bank emit) (.init (n :: b.val :: input)) y m ∧
      m + 1 ≤ answerTreeTime n jStar t b T ∧
      outputList y.mem (y.regs (bank answerLeafOutputReg)) = output ∧
      y.regs (bank answerLeafOutputReg) + output.length < B := by
  let level := serverLeafLevel t b
  let leaf := fun i => directLeafCode bank jStar (serverLeafLevel t i) (emit i)
  let Q (y : Data r) := outputList y.mem (y.regs (bank answerLeafOutputReg)) = output ∧
    y.regs (bank answerLeafOutputReg) + output.length < B
  have hB : 2 < B := by
    have h : 3 ≤ answerLeafHeader .direct W n jStar level := by
      change 3 ≤ 3 + packedWordCount W (targetLength (firstTreeStage n) jStar (level + 1)) + packedWordCount W n
      omega
    exact (by omega : 2 < answerLeafHeader .direct W n jStar level).trans_le
      ((Nat.le_succ _).trans ((Nat.le_add_right ..).trans hBelow))
  have hbody : ∃ y, ExecBounded W B (leaf b) (.init (n :: b.val :: input)) y
      (answerLeafTime n jStar level T) ∧ Q y := by
    obtain ⟨y, hy, hOut, hAddr⟩ := direct_leaf_execBounded bank hbank (n :: b.val :: input)
      value (emit b) hW hn hDb hStage hLevels rfl hEnd hCount hFit hBelow hCallback
    refine ⟨y, hy, hOut.trans hAnswer, ?_⟩
    rw [hAddr, ← hAnswer, length_pack hW]
    omega
  obtain ⟨y, ⟨m, hm, hy⟩, hout, hbound⟩ := dispatch_leaf_from_init_execBounded (bank 0) (bank 1)
    (fun h => (by decide : (0 : Fin 64) ≠ 1) (hbank h)) leaf b input hServer hB Q hbody
  exact ⟨y, m, hy, Nat.add_le_add_right hm 1, hout, hbound⟩

private theorem direct_input_end {n t jStar W : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) (hW : 0 < W)
    (a : Bits n × Bits ((TREE n t jStar hn ht hStar hJ).qlen b)) :
    (serverDBInput (TREE n t jStar hn ht hStar hJ).toPreprocessedPIRScheme b W a).length + 1 =
      answerLeafHeader .direct W n jStar (serverLeafLevel t b) := by
  let cfg := treeConfiguration hStar
  have hQ : (TREE n t jStar hn ht hStar hJ).qlen b = targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1) := by
    change (scheme cfg n t hn ht hJ).qlen b = _
    rw [scheme_queryLength cfg hn ht hJ b, server_leaf_depth cfg hn ht hJ b]
  change ([n, b.val] ++ pack W a.2 ++ pack W a.1).length + 1 = _
  rw [List.length_append, List.length_append, length_pack hW, length_pack hW, hQ]
  let q := packedWordCount W (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1))
  let p := packedWordCount W n
  change 2 + q + p + 1 = 3 + q + p
  omega

private theorem direct_input_fits {n t jStar W B T : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (hb : DirectSetupBounds n t jStar W B T b)
    (a : Bits n × Bits ((TREE n t jStar hn ht hStar hJ).qlen b)) :
    InputFits W (serverDBInput (TREE n t jStar hn ht hStar hJ).toPreprocessedPIRScheme b W a) := by
  refine ⟨hb.endpoint_fit.of_le ?_, ?_⟩
  · have hEnd := direct_input_end hn ht hStar hJ b hb.width_pos a
    exact (Nat.le_succ _).trans_eq hEnd
  · intro v hv
    change v ∈ [n, b.val] ++ pack W a.2 ++ pack W a.1 at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | hv
    · exact hb.database.of_le (by omega)
    · exact hb.server.of_le (le_max_right ..)
    · exact pack_fits _ hv
    · exact pack_fits _ hv

private theorem direct_answer_below {n t jStar W B T : ℕ} {b : Fin (t + 1)}
    (hn : 2 ≤ n) (hB : 6 * n ≤ B) (hb : DirectSetupBounds n t jStar W B T b) :
    answerLeafHeader .direct W n jStar (serverLeafLevel t b) + 1 +
      packedWordCount W (answerLeafLength n jStar (serverLeafLevel t b)) ≤ B := by
  have he : answerLeafHeader .direct W n jStar (serverLeafLevel t b) ≤ 4 * n := hb.packed_le
  have hA := (packed_word_count_le hb.width_pos _).trans hb.answer_le
  omega

/-- Fixed direct scalar routines with a linear frontier give the full direct server
program once the fitted setup, packed accumulator and exact leaf time bound are included. -/
theorem tree_direct_programs_of_scalars (hcounts : Statements.lem_depir_counts) {t : ℕ}
    (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (source : DirectScalarsFor ht (leastStage_pos t ε hε)) : TreeDirectPrograms ht hε := by
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  obtain ⟨C, Kscalar, nScalar, r, bank, emit, hBank, hScalar⟩ := source
  obtain ⟨Ksetup, _, nSetup, hSetup⟩ :=
    eventually_direct_setup_bounds hcounts ht hε (least_timing_stage t ε hε).1
  obtain ⟨Kserver, hTime⟩ := eventually_direct_answer_tree_time hcounts ht hε C
  obtain ⟨nTime, hTime⟩ := eventually_atTop.mp hTime
  obtain ⟨nRange, hRange⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
  let Kaddr := max 6 (max Ksetup Kscalar)
  let n₀ := max (max nSetup nScalar) (max nTime nRange)
  let out := bank answerLeafOutputReg
  refine ⟨Kserver, Kaddr, r, n₀, (directTreeCode (jStar := jStar) bank emit).program out, ?_⟩
  intro n hn₀ hn hJ
  let P := TREE n t jStar hn ht hStar hJ
  let B := Kaddr * n
  have hNS : nSetup ≤ n := ((le_max_left ..).trans (le_max_left ..)).trans hn₀
  have hNC : nScalar ≤ n := ((le_max_right ..).trans (le_max_left ..)).trans hn₀
  have hNT : nTime ≤ n := ((le_max_left ..).trans (le_max_right ..)).trans hn₀
  have hNR : nRange ≤ n := ((le_max_right ..).trans (le_max_right ..)).trans hn₀
  have hR := (hRange n hNR).2
  have hBsetup : Ksetup * n ≤ B := Nat.mul_le_mul_right n ((le_max_left ..).trans (le_max_right ..))
  have hBscalar : Kscalar * n ≤ B := Nat.mul_le_mul_right n ((le_max_right ..).trans (le_max_right ..))
  have hBreturn : 6 * n ≤ B := Nat.mul_le_mul_right n (le_max_left ..)
  change ServerFromDBWithinAddressBound _ P ⌊(Kaddr : ℝ) * (n : ℝ)⌋₊ _
  rw [← Nat.cast_mul, Nat.floor_natCast]
  intro b
  apply RAddr.runsWithinAddressBound_of_execBounded out
  · intro W hW a
    exact direct_input_fits hn ht hStar hJ b (hSetup n hNS hn hR b W B hBsetup hW) a
  · intro W hW a
    have hb := hSetup n hNS hn hR b W B hBsetup hW
    obtain ⟨T, value, hT, hCallback, hAnswer⟩ := hScalar n hNC hn hJ b W B hBscalar hW a
    have hEnd := direct_input_end hn ht hStar hJ b hb.width_pos a
    have hBelow := direct_answer_below hn hBreturn hb
    have hAnswerFit := RAddr.fits_of_address_admission hW (hBelow.trans_lt (by omega : B < n + B))
    obtain ⟨y, m, hy, hSteps, hOutput, hOutputBelow⟩ := direct_tree_code_execBounded bank hBank emit b
      (pack W a.2 ++ pack W a.1) (pack W (P.answer b (P.prep a.1) a.2)) hn value
      hb.width_pos hb.server hb.database hb.stage hb.levels hEnd hb.count hAnswerFit hBelow hCallback hAnswer
    exact ⟨y, m, hy, hSteps.trans (hTime n hNT b T hT), hOutput, hOutputBelow⟩

end DesignPIR.Lib.RTreeTime
