import DesignPIR.Lib.RTreeTime.OnlineOffsets
import DesignPIR.Lib.RTreeTime.OnlineMemory
import DesignPIR.Lib.RAddr.TreeServerFold
import CslibFrontier.Computability.WordRAM.InputArray

/-! Install the local address gap for a leaf of the common online server input. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTimingFacts TreeBuild TreeServers TwoServers

private def onlineStartSetupBank : Fin 24 → Fin 35 := Fin.castAdd 11

private def onlineStartOffsetsBank : Fin 10 → Fin 35 := ![0, 24, 25, 26, 27, 28, 29, 30, 31, 32]

private def onlineStartNumericCode {t : ℕ} (jStar : ℕ) (b : Fin (t + 1)) : Code Basis.standard 35 :=
  .seq ((serverSetupCode .online jStar (treeParentLevel b)).rename onlineStartSetupBank) <|
  .seq ((onlineLeafOffsetsCode jStar (treeLeafOffsetLevels b)).rename onlineStartOffsetsBank) <|
  .seq (packedWordCountCode 33 31 24 25 26) (packedWordCountCode 34 6 24 25 26)

/-- The computed bit offset remains available throughout the relocated callback. -/
def onlineGapBitOffsetReg {r : ℕ} (scratch : Fin 35 → Fin r) : Fin (r + 3) :=
  (scratch 32).castAdd 3

private def onlineGapFinalizeCode {r : ℕ} (scratch : Fin 35 → Fin r) : Code Basis.standard (r + 3) :=
  let s := (Fin.castAdd 3) ∘ scratch
  .seq (.op (.copy gapStartReg (s 20))) <|
  .seq (.op (.bin .sub gapSizeReg (s 33) (s 34))) <|
  .seq (.op (.const (s 27) 0)) <|
  .seq (.op (.const (s 28) 1)) <|
  .seq (.op (.bin .sub (s 29) (s 20) (s 28))) (.op (.store (s 27) (s 29)))

/-- Install the input-length header and the gap registers before running the relocated leaf. -/
def onlineGapStartCode {r t : ℕ} (scratch : Fin 35 → Fin r) (jStar : ℕ) (b : Fin (t + 1)) :
    Code Basis.standard (r + 3) :=
  .seq ((onlineStartNumericCode jStar b).rename ((Fin.castAdd 3) ∘ scratch))
    (onlineGapFinalizeCode scratch)

/-- Time charged for the numeric dimensions, both packed word counts, and header installation. -/
def onlineGapStartTime {t : ℕ} (n jStar : ℕ) (b : Fin (t + 1)) : ℕ :=
  serverSetupTime n jStar (treeParentLevel b) + onlineLeafOffsetsTime (treeLeafOffsetLevels b) + 22

private theorem online_start_numeric_execBounded {W B n t jStar : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) {x : Data 35}
    (hInput : x.mem 1 = n) (hBelow : 1 < B)
    (hW : 0 < W) (hnFit : Fits W (2 * n)) (hStageFit : Fits W (firstTreeStage n))
    (hStage : (treeParentLevel b + 1) * jStar ≤ firstTreeStage n)
    (hLevels : ∀ i ≤ treeParentLevel b, LevelFits W (firstTreeStage n) jStar i)
    (hStored : ∀ i < (tree t).height, Fits W (2 ^ storageBits (firstTreeStage n) jStar i))
    (hTotal : Fits W (TREE n t jStar hn ht hStar hJ).dlen)
    (hStart : Fits W (answerLeafHeader .online W n jStar (treeParentLevel b))) :
    ∃ y, ExecBounded W B (onlineStartNumericCode jStar b) x y
        (serverSetupTime n jStar (treeParentLevel b) + onlineLeafOffsetsTime (treeLeafOffsetLevels b) + 16) ∧
      y.regs 20 = answerLeafHeader .online W n jStar (treeParentLevel b) ∧
      y.regs 31 = (TREE n t jStar hn ht hStar hJ).dlen ∧
      y.regs 32 = leafOffset (treeLayout n t jStar hn ht hStar hJ) b ∧
      y.regs 33 = packedWordCount W (TREE n t jStar hn ht hStar hJ).dlen ∧
      y.regs 34 = packedWordCount W (2 ^ storageBits (firstTreeStage n) jStar (treeParentLevel b)) ∧
      y.mem = x.mem := by
  let total := (TREE n t jStar hn ht hStar hJ).dlen
  let localLength := 2 ^ storageBits (firstTreeStage n) jStar (treeParentLevel b)
  obtain ⟨a, ha, haPost, _⟩ := TreeMain.execBounded_rename_post (x := x)
    (show onlineStartSetupBank.Injective from Fin.castAdd_injective _ _)
    (server_setup_code_execBounded (W := W) (L := B) .online
      (show (x.comap onlineStartSetupBank).mem 1 = n from hInput)
      hBelow hn hnFit hStage hLevels hStart)
  obtain ⟨c, hc, ⟨_, hcTotal, hcOffset, hcMem⟩, hcFrame⟩ :=
    TreeMain.execBounded_rename_post (x := a) (show onlineStartOffsetsBank.Injective by decide)
      (tree_leaf_offsets_execBounded (W := W) (B := B) hn ht hStar hJ b
        (show (a.comap onlineStartOffsetsBank).regs 0 = firstTreeStage n from haPost.stage)
        hStageFit hStored hTotal)
  have hcHeader : c.regs 20 = answerLeafHeader .online W n jStar (treeParentLevel b) :=
    (hcFrame 20 (by decide)).trans haPost.payloadEnd
  have hcLocal : c.regs 6 = localLength := (hcFrame 6 (by decide)).trans haPost.storedLength
  change c.regs 31 = total at hcTotal
  change c.regs 32 = _ at hcOffset
  obtain ⟨d, hd, hdTotalWords, hdTotal, hdMem, hdFrame⟩ := packed_word_count_code_exec_within
    (x := c) (dst := 33) (len := 31) (width := 24) (rem := 25) (scratch := 26)
    (by decide) hW (hcTotal.symm ▸ hTotal)
  have hdLocal : d.regs 6 = localLength :=
    (hdFrame 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hcLocal
  have hLocalFit : Fits W localLength := (hLevels _ le_rfl).stored
  obtain ⟨y, hy, hyLocalWords, _, hyMem, hyFrame⟩ := packed_word_count_code_exec_within
    (x := d) (dst := 34) (len := 6) (width := 24) (rem := 25) (scratch := 26)
    (by decide) hW (hdLocal.symm ▸ hLocalFit)
  have frame20 := (hyFrame 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (hdFrame 20 (by decide) (by decide) (by decide) (by decide) (by decide))
  have frame32 := (hyFrame 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (hdFrame 32 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨y, ?_, frame20.trans hcHeader, ?_, frame32.trans hcOffset, ?_, ?_, ?_⟩
  · exact (ha.seq (hc.seq ((ExecBounded.of_execWithin_regOnly (by decide) hd).seq
      (ExecBounded.of_execWithin_regOnly (by decide) hy)))).mono (by omega)
  · exact (hyFrame 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hdTotal.trans hcTotal)
  · exact (hyFrame 33 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hdTotalWords.trans (congrArg _ hcTotal))
  · exact hyLocalWords.trans (congrArg _ hdLocal)
  · exact hyMem.trans (hdMem.trans (hcMem.trans haPost.mem))

private theorem online_gap_finalize_execBounded {r W B start totalWords localWords : ℕ}
    (scratch : Fin 35 → Fin r) (hScratch : scratch.Injective) {x : Data (r + 3)}
    (hStart : x.regs ((scratch 20).castAdd 3) = start)
    (hTotal : x.regs ((scratch 33).castAdd 3) = totalWords)
    (hLocal : x.regs ((scratch 34).castAdd 3) = localWords)
    (hBelow : 0 < B) (hW : 0 < W) (hStartFit : Fits W start)
    (hGapFit : Fits W (totalWords - localWords)) :
    ∃ y, ExecBounded W B (onlineGapFinalizeCode scratch) x y 6 ∧
      y.regs gapStartReg = start ∧ y.regs gapSizeReg = totalWords - localWords ∧
      y.regs (onlineGapBitOffsetReg scratch) = x.regs (onlineGapBitOffsetReg scratch) ∧
      y.mem = Function.update x.mem 0 (start - 1) ∧
      ∀ i : Fin r, (∀ j, scratch j ≠ i) → y.regs (i.castAdd 3) = x.regs (i.castAdd 3) := by
  let s := (Fin.castAdd 3) ∘ scratch
  change x.regs (s 20) = start at hStart
  change x.regs (s 33) = totalWords at hTotal
  change x.regs (s 34) = localWords at hLocal
  have hn : s.Injective := (Fin.castAdd_injective _ _).comp hScratch
  have hne {i j : Fin 35} (h : i ≠ j) : s i ≠ s j := fun he => h (hn he)
  have hsCore (i : Fin r) : i.castAdd 3 ≠ gapStartReg := by
    intro he
    have hval : i.val = r + 1 := congrArg Fin.val he
    omega
  have hgCore (i : Fin r) : i.castAdd 3 ≠ gapSizeReg := by
    intro he
    have hval : i.val = r := congrArg Fin.val he
    omega
  have hs (j : Fin 35) : s j ≠ gapStartReg := hsCore (scratch j)
  have hg (j : Fin 35) : s j ≠ gapSizeReg := hgCore (scratch j)
  have hsg : (gapStartReg : Fin (r + 3)) ≠ gapSizeReg := by
    intro he
    have hval : r + 1 = r := congrArg Fin.val he
    omega
  let a := x.set gapStartReg start
  let b := a.set gapSizeReg (totalWords - localWords)
  let c := b.set (s 27) 0
  let d := c.set (s 28) 1
  let e := d.set (s 29) (start - 1)
  let y := e.write 0 (start - 1)
  have ha : ExecBounded (B := Basis.standard) W B (.op (.copy gapStartReg (s 20))) x a 1 := by
    simpa only [a, hStart] using
      (ExecBounded.copy (w := W) (L := B) (B := Basis.standard) (x := x)
        (d := gapStartReg) (s := s 20))
  have hbSub : a.regs (s 33) - a.regs (s 34) = totalWords - localWords := by
    simp only [a, Data.set_regs_of_ne (hs _), hTotal, hLocal]
  have hb : ExecBounded W B (.op (.bin .sub gapSizeReg (s 33) (s 34))) a b 1 := by
    simpa only [b, BinOp.eval, hbSub] using (ExecBounded.bin (f := .sub) (x := a)
      (d := gapSizeReg) (i := s 33) (j := s 34) (by simpa only [BinOp.eval, hbSub] using hGapFit))
  have hc : ExecBounded (B := Basis.standard) W B (.op (.const (s 27) 0)) b c 1 :=
    ExecBounded.const (fits_zero W)
  have hd : ExecBounded (B := Basis.standard) W B (.op (.const (s 28) 1)) c d 1 :=
    ExecBounded.const (fits_one hW.ne')
  have heSub : d.regs (s 20) - d.regs (s 28) = start - 1 := by
    simp only [d, c, b, a, Data.set_regs_self, Data.set_regs_of_ne (hne (by decide : (20 : Fin 35) ≠ 28)),
      Data.set_regs_of_ne (hne (by decide : (20 : Fin 35) ≠ 27)), Data.set_regs_of_ne (hs _),
      Data.set_regs_of_ne (hg _), hStart]
  have he : ExecBounded W B (.op (.bin .sub (s 29) (s 20) (s 28))) d e 1 := by
    simpa only [e, BinOp.eval, heSub] using (ExecBounded.bin (f := .sub) (x := d)
      (d := s 29) (i := s 20) (j := s 28)
      (by simpa only [BinOp.eval, heSub] using hStartFit.of_le (Nat.sub_le start 1)))
  have heZero : e.regs (s 27) = 0 := by
    simp only [e, d, c, Data.set_regs_of_ne (hne (by decide : (27 : Fin 35) ≠ 29)),
      Data.set_regs_of_ne (hne (by decide : (27 : Fin 35) ≠ 28)), Data.set_regs_self]
  have hy : ExecBounded (B := Basis.standard) W B (.op (.store (s 27) (s 29))) e y 1 := by
    simpa only [heZero, e, y, Data.set_regs_self] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := B) (x := e) (a := s 27) (s := s 29)
        (by rwa [heZero]))
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq hy)))), ?_, ?_, ?_, rfl, ?_⟩
  · simp only [y, e, d, c, b, a, Data.write_regs, Data.set_regs_of_ne (hs 29).symm,
      Data.set_regs_of_ne (hs 28).symm, Data.set_regs_of_ne (hs 27).symm,
      Data.set_regs_of_ne hsg, Data.set_regs_self]
  · simp only [y, e, d, c, b, Data.write_regs, Data.set_regs_of_ne (hg 29).symm,
      Data.set_regs_of_ne (hg 28).symm, Data.set_regs_of_ne (hg 27).symm,
      Data.set_regs_self]
  · change y.regs (s 32) = x.regs (s 32)
    simp only [y, e, d, c, b, a, Data.write_regs,
      Data.set_regs_of_ne (show s 32 ≠ s 29 from hne (by decide)),
      Data.set_regs_of_ne (show s 32 ≠ s 28 from hne (by decide)),
      Data.set_regs_of_ne (show s 32 ≠ s 27 from hne (by decide)),
      Data.set_regs_of_ne (hs _), Data.set_regs_of_ne (hg _)]
  · intro i hi
    have hSkip (j : Fin 35) : i.castAdd 3 ≠ s j := fun he =>
      hi j ((Fin.castAdd_injective _ _ he).symm)
    simp only [y, e, d, c, b, a, Data.write_regs, Data.set_regs_of_ne (hSkip _),
      Data.set_regs_of_ne (hsCore _), Data.set_regs_of_ne (hgCore _)]

/-- The packed words inserted between the local virtual input and its scratch area. -/
def onlineGapSize (W total localLength : ℕ) : ℕ :=
  packedWordCount W total - packedWordCount W localLength

/-- The virtual input takes as many initial words as the legacy leaf needs for its address layout. -/
def onlineGapVirtualInput (W n b localLength : ℕ) (query stored : List ℕ) : List ℕ :=
  n :: b :: query ++ stored.take (packedWordCount W localLength)

private theorem online_gap_init_mem {W total localLength : ℕ} (hW : 0 < W)
    (hLen : localLength ≤ total) {r : ℕ} (pre words : List ℕ)
    (hWords : words.length = packedWordCount W total) (a : ℕ) :
    let localWords := packedWordCount W localLength
    let start := 1 + pre.length + localWords
    let gap := onlineGapSize W total localLength
    (Function.update (Data.init (pre ++ words) : Data (r + 3)).mem 0 (start - 1))
        (addressWithGap start gap a) =
      (Data.init (pre ++ words.take localWords) : Data r).mem a := by
  intro localWords start gap
  have hCount : localWords ≤ words.length := by
    rw [hWords]
    unfold localWords
    simp only [packed_word_count_eq hW]
    exact Nat.div_le_div_right (by omega)
  have hTake : (words.take localWords).length = localWords := by
    rw [List.length_take, Nat.min_eq_left hCount]
  have hVirtual : (pre ++ words.take localWords).length + 1 = start := by
    simp only [List.length_append, hTake, start]
    omega
  have hPhysical : (pre ++ words).length + 1 = start + gap := by
    simp only [List.length_append, start, gap, onlineGapSize]
    unfold localWords at hCount ⊢
    omega
  rcases a with _ | a
  · have hAddr : addressWithGap start gap 0 = 0 :=
      ite_eq_left (by dsimp [start]; omega)
    rw [hAddr, Function.update_self, Data.init_mem_zero]
    omega
  · by_cases ha : a + 1 < start
    · rw [show addressWithGap start gap (a + 1) = a + 1 from ite_eq_left ha,
        Function.update_of_ne (by omega), Data.init_mem_succ, Data.init_mem_succ,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show a < (pre ++ words).length by omega),
        List.getElem?_eq_getElem (show a < (pre ++ words.take localWords).length by omega)]
      by_cases hPre : a < pre.length
      · rw [List.getElem_append_left hPre, List.getElem_append_left hPre]
      · rw [List.getElem_append_right (Nat.le_of_not_gt hPre),
          List.getElem_append_right (Nat.le_of_not_gt hPre), List.getElem_take]
    · rw [show addressWithGap start gap (a + 1) = a + 1 + gap from ite_eq_right ha,
        Function.update_of_ne (by omega),
        show a + 1 + gap = a + gap + 1 by omega,
        Data.init_mem_succ, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (pre ++ words).length ≤ a + gap by omega),
        List.getElem?_eq_none (show (pre ++ words.take localWords).length ≤ a by omega)]

/-- A leaf fits within the common layout's total logical length. -/
theorem online_local_length_le {n t jStar : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) :
    2 ^ storageBits (firstTreeStage n) jStar (treeParentLevel b) ≤
      (TREE n t jStar hn ht hStar hJ).dlen := by
  let L := treeLayout n t jStar hn ht hStar hJ
  have hLen : 2 ^ storageBits (firstTreeStage n) jStar (treeParentLevel b) = L.length b := by
    change _ = (treeLegacy n t jStar hn ht hStar hJ).dlen b
    rw [treeLegacy_storageLength, timingTreeLeafStorage, stored_length_eq_two_pow]
  rw [hLen]
  exact (Nat.le_add_left ..).trans (leaf_offset_add_length_le L b)

/-- Run the setup in its scratch bank on the actual common input. The virtual register state
agrees with the initialized input off that bank and mirrors its results within that bank. -/
theorem online_gap_start_execBounded {r W L n t jStar : ℕ}
    (scratch : Fin 35 → Fin r) (hScratch : scratch.Injective)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (query : Bits (targetLength (firstTreeStage n) jStar (treeParentLevel b + 1)))
    (stored : Bits (TREE n t jStar hn ht hStar hJ).dlen)
    (hW : 0 < W) (hnFit : Fits W (2 * n)) (hStageFit : Fits W (firstTreeStage n))
    (hStage : (treeParentLevel b + 1) * jStar ≤ firstTreeStage n)
    (hLevels : ∀ i ≤ treeParentLevel b, LevelFits W (firstTreeStage n) jStar i)
    (hStored : ∀ i < (tree t).height, Fits W (2 ^ storageBits (firstTreeStage n) jStar i))
    (hTotal : Fits W (TREE n t jStar hn ht hStar hJ).dlen) :
    let level := treeParentLevel b
    let localLength := 2 ^ storageBits (firstTreeStage n) jStar level
    let gap := onlineGapSize W (TREE n t jStar hn ht hStar hJ).dlen localLength
    let start := answerLeafHeader .online W n jStar level
    let physical := n :: b.val :: pack W query ++ pack W stored
    let virtual := onlineGapVirtualInput W n b.val localLength (pack W query) (pack W stored)
    start ≤ L → Fits W (L + gap) →
    ∃ x y, ExecBounded W (L + gap) (onlineGapStartCode scratch jStar b)
        (Data.init physical) y (onlineGapStartTime n jStar b) ∧
      MemoryGapMatches start gap L x y ∧
      y.regs (onlineGapBitOffsetReg scratch) = leafOffset (treeLayout n t jStar hn ht hStar hJ) b ∧
      x.mem = (Data.init virtual : Data r).mem ∧
      virtual.length + 1 = start ∧
      (∀ a, 0 < a → y.mem a = (Data.init physical : Data (r + 3)).mem a) ∧
      ∀ i : Fin r, (∀ j, scratch j ≠ i) → x.regs i = 0 := by
  intro level localLength gap start physical virtual hStart hFit
  let total := (TREE n t jStar hn ht hStar hJ).dlen
  let z : Data (r + 3) := Data.init physical
  let bank := (Fin.castAdd 3) ∘ scratch
  have hBank : bank.Injective := (Fin.castAdd_injective _ _).comp hScratch
  have hStartNum : start = 1 + (n :: b.val :: pack W query).length +
      packedWordCount W localLength := by
    simp only [start, serverPayloadEnd, serverPayloadBase, serverPayloadLength,
      localLength, List.length_cons, length_pack hW, level]
    omega
  have hStartFit : Fits W start := hFit.of_le (by omega)
  have hBelow : 1 < L + gap := by rw [hStartNum] at hStart; simp only [List.length_cons] at hStart; omega
  have hZ : (z.comap bank).mem 1 = n := rfl
  have hGapFit : Fits W gap := hTotal.of_le <|
    (Nat.sub_le _ _).trans (packed_word_count_le hW total)
  obtain ⟨a, ha, ⟨haStart, _, haOffset, haTotal, haLocal, haMem⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post (x := z) hBank
      (online_start_numeric_execBounded hn ht hStar hJ b hZ hBelow hW hnFit
        hStageFit hStage hLevels hStored hTotal hStartFit)
  change a.mem = z.mem at haMem
  obtain ⟨y, hy, hyStart, hyGap, hyOffset, hyMem, hyFrame⟩ :=
    online_gap_finalize_execBounded (B := L + gap) (start := start) scratch hScratch
      haStart haTotal haLocal (by omega) hW hStartFit hGapFit
  let x : Data r := ⟨fun i => y.regs (i.castAdd 3), (Data.init virtual : Data r).mem⟩
  have hLen : localLength ≤ total := online_local_length_le hn ht hStar hJ b
  have hCount : packedWordCount W localLength ≤ (pack W stored).length := by
    rw [length_pack hW, packed_word_count_eq hW, packed_word_count_eq hW]
    unfold total at hLen
    exact Nat.div_le_div_right (by omega)
  have hVirtual : virtual.length + 1 = start := by
    change ((n :: b.val :: pack W query) ++ (pack W stored).take
      (packedWordCount W localLength)).length + 1 = start
    rw [List.length_append, List.length_take, Nat.min_eq_left hCount, hStartNum]
    omega
  refine ⟨x, y, (ha.seq hy).mono (by unfold onlineGapStartTime; omega), ?_, ?_, rfl, hVirtual, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, hyStart, hyGap⟩
    intro i _
    rw [hyMem, haMem, hStartNum]
    exact online_gap_init_mem hW hLen (n :: b.val :: pack W query) (pack W stored)
      (length_pack hW stored) i
  · exact hyOffset.trans haOffset
  · intro i hi
    rw [hyMem, haMem, Function.update_of_ne hi.ne']
  · intro i hi
    have outside : ∀ j, bank j ≠ i.castAdd 3 := fun j he =>
      hi j (Fin.castAdd_injective _ _ he)
    exact (hyFrame i hi).trans (haFrame _ outside)

/-- The unchanged virtual input prefix and physical gap together contain the entire
physical packed table. -/
theorem online_gap_holds_packed {r W L total localLength : ℕ} {x : Data r} {y : Data (r + 3)}
    (pre : List ℕ) (stored : Bits total) (hW : 0 < W) (hLocal : localLength ≤ total) :
    let base := pre.length + 1
    let start := base + packedWordCount W localLength
    let gap := onlineGapSize W total localLength
    start ≤ L → MemoryGapMatches start gap L x y →
    (∀ a, start ≤ a → a < start + gap → y.mem a =
      (Data.init (pre ++ pack W stored) : Data (r + 3)).mem a) →
    (∀ a < start, x.mem a =
      (Data.init (pre ++ (pack W stored).take (packedWordCount W localLength)) : Data r).mem a) →
    Block.HoldsList base (pack W stored) y.mem ∧ base + packedWordCount W total ≤ L + gap := by
  intro base start gap hBelow hMatch hGap hPrefix
  have hCount : packedWordCount W localLength ≤ packedWordCount W total := by
    simp only [packed_word_count_eq hW]
    exact Nat.div_le_div_right (by omega)
  have hEnd : start + gap = base + packedWordCount W total := by
    dsimp only [start, gap, onlineGapSize]
    omega
  refine ⟨?_, by omega⟩
  intro i
  let a := base + i.val
  change y.mem a = (pack W stored)[i.val]
  have hi := i.isLt
  change i.val < (pack W stored).length at hi
  have hiFit := hi.trans_eq (length_pack hW stored)
  have ha : a < start + gap := by
    dsimp only [a]
    omega
  have hPos : 0 < a := by dsimp [a, base]; omega
  have hInit : (Data.init (pre ++ pack W stored) : Data (r + 3)).mem a =
      (pack W stored)[i.val] := by
    have hp := Data.init_realizes_append (r := r + 3) pre (pack W stored) [] i
    change (Data.init (pre ++ (pack W stored ++ [])) : Data (r + 3)).mem a =
      (pack W stored)[i.val] at hp
    simpa only [List.append_nil] using hp
  rw [← hInit]
  by_cases hSmall : a < start
  · have hAddr : addressWithGap start gap a = a := ite_eq_left hSmall
    have hMem := online_gap_init_mem (r := r) hW hLocal pre (pack W stored)
      (length_pack hW stored) a
    dsimp only at hMem
    rw [Nat.add_comm 1 pre.length] at hMem
    change (Function.update (Data.init (pre ++ pack W stored) : Data (r + 3)).mem 0
      (start - 1)) (addressWithGap start gap a) =
      (Data.init (pre ++ (pack W stored).take (packedWordCount W localLength)) : Data r).mem a at hMem
    rw [hAddr, Function.update_of_ne hPos.ne'] at hMem
    have hEq := hMatch.mem a (hSmall.trans_le hBelow)
    rw [hAddr] at hEq
    exact hEq.trans ((hPrefix a hSmall).trans hMem.symm)
  · exact hGap a (Nat.le_of_not_gt hSmall) ha

open private answerLeafStartCode answer_leaf_start_execBounded from DesignPIR.Lib.RAddr.TreeServerFold

/-- After the physical gap is installed, initialize the legacy bounded fold in its virtual bank. -/
def onlineLeafStartCode {r t : ℕ} (bank : Fin 64 → Fin r) (scratch : Fin 35 → Fin r)
    (jStar : ℕ) (b : Fin (t + 1)) : Code Basis.standard (r + 3) :=
  .seq (onlineGapStartCode scratch jStar b)
    (codeWithMemoryGap ((answerLeafStartCode .online jStar (treeParentLevel b)).rename bank))

/-- The relocated fold setup has the legacy allowance multiplied by the gap simulation factor. -/
def onlineLeafStartTime {t : ℕ} (n jStar : ℕ) (b : Fin (t + 1)) : ℕ :=
  onlineGapStartTime n jStar b + 4 * (serverSetupTime n jStar (treeParentLevel b) + 12)

/-- Set up the shared stored input, keep its leaf bit offset, and initialize the virtual
legacy fold with its exact accumulator state. -/
theorem online_leaf_start_execBounded {r W L n t jStar : ℕ}
    (bank : Fin 64 → Fin r) (hBank : bank.Injective)
    (scratch : Fin 35 → Fin r) (hScratch : scratch.Injective)
    (hDisjoint : ∀ i j, scratch i ≠ bank j)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (query : Bits (targetLength (firstTreeStage n) jStar (treeParentLevel b + 1)))
    (stored : Bits (TREE n t jStar hn ht hStar hJ).dlen)
    (value : ℕ → Contribution (answerLeafLength n jStar (treeParentLevel b)))
    (hW : 0 < W) (hnFit : Fits W (2 * n)) (hStageFit : Fits W (firstTreeStage n))
    (hStage : (treeParentLevel b + 1) * jStar ≤ firstTreeStage n)
    (hLevels : ∀ i ≤ treeParentLevel b, LevelFits W (firstTreeStage n) jStar i)
    (hStored : ∀ i < (tree t).height, Fits W (2 ^ storageBits (firstTreeStage n) jStar i))
    (hTotal : Fits W (TREE n t jStar hn ht hStar hJ).dlen) :
    let level := treeParentLevel b
    let localLength := 2 ^ storageBits (firstTreeStage n) jStar level
    let gap := onlineGapSize W (TREE n t jStar hn ht hStar hJ).dlen localLength
    let start := answerLeafHeader .online W n jStar level
    let physical := n :: b.val :: pack W query ++ pack W stored
    let virtual := onlineGapVirtualInput W n b.val localLength (pack W query) (pack W stored)
    let count := answerLeafComponents n jStar level * answerLeafLength n jStar level
    Fits W count → start + 1 + packedWordCount W (answerLeafLength n jStar level) ≤ L →
    Fits W (L + gap) →
    ∃ x y, ExecBounded W (L + gap) (onlineLeafStartCode bank scratch jStar b)
        (Data.init physical) y (onlineLeafStartTime n jStar b) ∧
      MemoryGapMatches start gap L x y ∧
      ContributionRegs 0 count (start + 1) (x.comap bank) ∧
      AnswerLeafInvariant .online W n jStar level virtual (x.comap bank) ∧
      Block.HoldsList (start + 1) (pack W (contributionPrefix value 0)) x.mem ∧
      y.regs (onlineGapBitOffsetReg scratch) = leafOffset (treeLayout n t jStar hn ht hStar hJ) b ∧
      ∀ a, start ≤ a → a < start + gap → y.mem a = (Data.init physical : Data (r + 3)).mem a := by
  intro level localLength gap start physical virtual count hCount hBelow hFit
  have hStart : start ≤ L := by omega
  obtain ⟨s, u, hu, huMatch, huBit, hsMem, hVirtual, huFrame, hsRegs⟩ :=
    online_gap_start_execBounded scratch hScratch hn ht hStar hJ b query stored
      hW hnFit hStageFit hStage hLevels hStored hTotal hStart hFit
  have hs : s.comap bank = (Data.init virtual : Data 64) := by
    apply Data.ext
    · funext j
      exact hsRegs (bank j) (fun i => hDisjoint i j)
    · exact hsMem
  have hHeader : (Data.init virtual : Data 64).mem 1 = n := rfl
  have hAddress : Fits W (start + 1 + packedWordCount W (answerLeafLength n jStar level)) :=
    hFit.of_le (by omega)
  obtain ⟨x, hx, ⟨hxRegs, hxI, hxPack⟩, hxFrame⟩ :=
    TreeMain.execBounded_rename_post (x := s) hBank
      (by
        rw [hs]
        exact answer_leaf_start_execBounded .online virtual value hW hn hnFit hStage
          hLevels hHeader hVirtual hCount hAddress hBelow)
  obtain ⟨y, hy, hyMatch, hyFrame⟩ := execBounded_memory_gap hx hFit.le huMatch
  refine ⟨x, y, hu.seq hy, hyMatch, hxRegs, hxI, hxPack, ?_, ?_⟩
  · exact (hyMatch.regs (scratch 32)).trans
      ((hxFrame _ (fun j => (hDisjoint 32 j).symm)).trans
        ((huMatch.regs (scratch 32)).symm.trans huBit))
  · intro a ha hb
    exact (hyFrame a (Or.inl ⟨ha, hb⟩)).trans (huFrame a (by
      have hStartLen : 1 + (n :: b.val :: pack W query).length ≤ start := by
        simp only [start, serverPayloadEnd, serverPayloadBase, serverPayloadLength,
          List.length_cons, length_pack hW, level]
        omega
      omega))

end DesignPIR.Lib.RTreeTime
