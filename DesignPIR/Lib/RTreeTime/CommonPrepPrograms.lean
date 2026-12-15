import DesignPIR.Lib.RTreeTime.Admission
import DesignPIR.Lib.RTreeTime.PrepWindowInit
import DesignPIR.Lib.RTreeTime.LocalPrepContracts
import DesignPIR.Lib.RTreeTime.PrepFold
import DesignPIR.Lib.RTreeTime.OnlineOffsets
import DesignPIR.Lib.RTreeTime.Lengths
import DesignPIR.Lib.RTwoTime.ClientFits
import DesignPIR.Lib.TreeServers.PrepLeaf
import CslibFrontier.Computability.WordRAM.RegisterCopy

/-! The uniform common-stock preprocessing program, built from the bounded leaf routines. -/

open private storedLengthThroughCode stored_length_through_execBounded
  from DesignPIR.Lib.RTreeTime.OnlineOffsets
open private pow_two_stage_le_log_succ from DesignPIR.Lib.TreeServers.PrepLeaf

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeServers RamKit RTimingFacts

private def prepStageBank : Fin 8 → Fin 34 := Fin.castAdd 26
private def prepAuxBank : Fin 10 → Fin 34 := fun i => (i.natAdd 12).castAdd 12
private def prepRegionBank : Fin 8 → Fin 34 := fun i => (i.natAdd 12).castAdd 14
private def prepWinBank : Fin 12 → Fin 34 := Fin.natAdd 22

private def prepInputCode : Code Basis.standard 34 :=
  .seq (.op (.const 22 1)) (.op (.load 0 22))

private def prepLayoutArithmetic (Kwork : ℕ) : Code Basis.standard 34 :=
  .seq (.op (.const 22 1)) <|
  .seq (.op (.const 23 2)) <|
  .seq (.op (.const 24 3)) <|
  .seq (.op (.const 25 Kwork)) <|
  .seq (.op (.bin .add 5 3 23)) <|
  .seq (.op (.bin .add 6 5 22)) <|
  .seq (.op (.bin .add 7 6 10)) <|
  .seq (.op (.bin .add 8 0 4)) <|
  .seq (.op (.bin .mul 8 25 8)) <|
  .op (.bin .add 9 3 24)

private def prepLayoutCode (Kwork : ℕ) : Code Basis.standard 34 :=
  .seq (packedWordCountCode 3 0 22 23 24) <|
  .seq (packedWordCountCode 10 4 22 23 24) (prepLayoutArithmetic Kwork)

private def prepStartCode (t jStar Kwork : ℕ) : Code Basis.standard 34 :=
  .seq prepInputCode <|
  .seq (TwoClient.stageCode.rename prepStageBank) <|
  .seq (.op (.copy 12 1)) <|
  .seq ((onlineLeafOffsetsCode jStar (treeLeafOffsetLevels (0 : Fin (t + 1)))).rename prepAuxBank) <|
  .seq (.op (.copy 4 20)) (prepLayoutCode Kwork)

private def prepStartTime (n t : ℕ) : ℕ :=
  TwoClient.stageSteps n + onlineLeafOffsetsTime (treeLeafOffsetLevels (0 : Fin (t + 1))) + 30

private def prepOutputHeader (W n : ℕ) : ℕ := 2 + packedWordCount W n

private def prepOutputBase (W n : ℕ) : ℕ := prepOutputHeader W n + 1

private def prepWindowBase (W n D : ℕ) : ℕ := prepOutputBase W n + packedWordCount W D

private structure PrepRegisters (W n D Kwork : ℕ) (u : Data 34) : Prop where
  nReg : u.regs 0 = n
  stage : u.regs 1 = firstTreeStage n
  dbWords : u.regs 3 = packedWordCount W n
  length : u.regs 4 = D
  header : u.regs 5 = prepOutputHeader W n
  outputBase : u.regs 6 = prepOutputBase W n
  window : u.regs 7 = prepWindowBase W n D
  localLength : u.regs 8 = Kwork * (n + D)
  localHeader : u.regs 9 = 3 + packedWordCount W n
  outWords : u.regs 10 = packedWordCount W D

private theorem prep_input_execBounded {W B n : ℕ} (payload : List ℕ)
    (hW : 0 < W) (hB : 1 < B) :
    ∃ y, ExecBounded W B prepInputCode (.init (n :: payload)) y 2 ∧
      y.regs 0 = n ∧ y.mem = (Data.init (n :: payload) : Data 34).mem := by
  let x : Data 34 := Data.init (n :: payload)
  let u := x.set 22 1
  let y := u.set 0 n
  have hu : ExecBounded (B := Basis.standard) W B (.op (.const 22 1)) x u 1 :=
    ExecBounded.const (Nat.one_lt_two_pow hW.ne')
  have hLoad : u.mem (u.regs 22) = n := by
    rw [Data.set_regs_self, Data.set_mem]
    exact Data.init_mem_succ (n :: payload) 0
  have hy : ExecBounded (B := Basis.standard) W B (.op (.load 0 22)) u y 1 := by
    rw [show y = u.set 0 (u.mem (u.regs 22)) from congrArg (u.set 0) hLoad.symm]
    exact
      (ExecBounded.load (B := Basis.standard) (w := W) (d := 0) (x := u) (L := B)
        (Data.set_regs_self x 22 1 ▸ hB))
  exact ⟨y, hu.seq hy, Data.set_regs_self .., rfl⟩

private theorem prep_layout_arithmetic_exec {W n D Kwork : ℕ} {x : Data 34}
    (hn : x.regs 0 = n) (hJ : x.regs 1 = firstTreeStage n)
    (hdb : x.regs 3 = packedWordCount W n) (hD : x.regs 4 = D)
    (hout : x.regs 10 = packedWordCount W D)
    (hfit : Fits W (prepWindowBase W n D + Kwork * (n + D)))
    (hSum : Fits W (n + D)) (hK : Fits W Kwork) :
    ∃ y, ExecWithin W (prepLayoutArithmetic Kwork) x y 10 ∧
      PrepRegisters W n D Kwork y ∧ y.mem = x.mem := by
  let q := packedWordCount W n
  let words := packedWordCount W D
  have hOne : Fits W 1 := hfit.of_le (by unfold prepWindowBase prepOutputBase prepOutputHeader; omega)
  have hTwo : Fits W 2 := hfit.of_le (by unfold prepWindowBase prepOutputBase prepOutputHeader; omega)
  have hThree : Fits W 3 := hfit.of_le (by
    unfold prepWindowBase prepOutputBase prepOutputHeader
    omega)
  have hHeader : Fits W (q + 2) := hfit.of_le (by
    unfold prepWindowBase prepOutputBase prepOutputHeader q
    omega)
  have hBase : Fits W (q + 2 + 1) := hfit.of_le (by
    unfold prepWindowBase prepOutputBase prepOutputHeader q
    omega)
  have hWindow : Fits W (q + 2 + 1 + words) := hfit.of_le (by
    unfold prepWindowBase prepOutputBase prepOutputHeader q words
    omega)
  have hLength : Fits W (Kwork * (n + D)) := hfit.of_le (by omega)
  have hLocal : Fits W (q + 3) := hfit.of_le (by
    unfold prepWindowBase prepOutputBase prepOutputHeader q
    omega)
  apply WP.exists_execWithin
  unfold prepLayoutArithmetic
  wram_exec [hn, hD, hdb, hout, hOne, hTwo, hThree, hK, hHeader, hBase, hWindow, hSum,
    hLength, hLocal, q, words]
  wram_simp
  exact ⟨hn, hJ, hdb, hD, by change q + 2 = 2 + q; omega,
    by change q + 2 + 1 = 2 + q + 1; omega,
    by change q + 2 + 1 + words = 2 + q + 1 + words; omega,
    rfl, by change q + 3 = 3 + q; omega, hout⟩

private theorem prep_layout_execBounded {W B n D Kwork : ℕ} {x : Data 34}
    (hW : 0 < W) (hn : x.regs 0 = n) (hJ : x.regs 1 = firstTreeStage n) (hD : x.regs 4 = D)
    (hfit : Fits W (prepWindowBase W n D + Kwork * (n + D)))
    (hSum : Fits W (n + D)) (hK : Fits W Kwork) :
    ∃ y, ExecBounded W B (prepLayoutCode Kwork) x y 26 ∧
      PrepRegisters W n D Kwork y ∧ y.mem = x.mem := by
  obtain ⟨u, hu, hu3, _, huMem, huFrame⟩ :=
    packed_word_count_code_exec_within (dst := 3) (len := 0) (width := 22) (rem := 23)
      (scratch := 24) (by decide) hW (hn.symm ▸ hSum.of_le (Nat.le_add_right n D))
  have huD := (huFrame 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hD
  have huJ := (huFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ
  have huN : u.regs 0 = n := (hu.regs_eq (by decide)).trans hn
  obtain ⟨v, hv, hv10, _, hvMem, hvFrame⟩ :=
    packed_word_count_code_exec_within (dst := 10) (len := 4) (width := 22) (rem := 23)
      (scratch := 24) (by decide) hW (huD.symm ▸ hSum.of_le (Nat.le_add_left D n))
  have hvN := (hvFrame 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huN
  have hvJ := (hvFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huJ
  have hvDb := (hvFrame 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hu3.trans
    (congrArg (packedWordCount W) hn))
  have hvD : v.regs 4 = D := (hv.regs_eq (by decide)).trans huD
  obtain ⟨y, hy, hyRegs, hyMem⟩ :=
    prep_layout_arithmetic_exec hvN hvJ hvDb hvD (hv10.trans (congrArg (packedWordCount W) huD))
      hfit hSum hK
  have huBound : ExecBounded W B (packedWordCountCode 3 0 22 23 24) x u 8 :=
    ExecBounded.of_execWithin_regOnly (by decide) hu
  have hvBound : ExecBounded W B (packedWordCountCode 10 4 22 23 24) u v 8 :=
    ExecBounded.of_execWithin_regOnly (by decide) hv
  have hyBound : ExecBounded W B (prepLayoutArithmetic Kwork) v y 10 :=
    ExecBounded.of_execWithin_regOnly (show IsRegOnlyCode (prepLayoutArithmetic 0) by decide) hy
  exact ⟨y, huBound.seq (hvBound.seq hyBound), hyRegs, hyMem.trans (hvMem.trans huMem)⟩


private theorem prep_start_execBounded {W B n t jStar Kwork : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (db : Bits n)
    (hW : 0 < W) (hB : 1 < B) (hN : Fits W n) (hPow : Fits W (2 ^ (firstTreeStage n + 1)))
    (hSum : Fits W (n + (TREE n t jStar hn ht hStar hJ).dlen)) (hK : Fits W Kwork)
    (hfit : Fits W (prepWindowBase W n (TREE n t jStar hn ht hStar hJ).dlen +
      Kwork * (n + (TREE n t jStar hn ht hStar hJ).dlen))) :
    let D := (TREE n t jStar hn ht hStar hJ).dlen
    ∃ y, ExecBounded W B (prepStartCode t jStar Kwork)
        (.init (n :: pack W db)) y (prepStartTime n t) ∧
      PrepRegisters W n D Kwork y ∧ y.mem = (Data.init (n :: pack W db) : Data 34).mem := by
  intro D
  obtain ⟨a, ha, haN, haMem⟩ := prep_input_execBounded (pack W db) hW hB
  obtain ⟨b, hb, ⟨hbMem, hbN, hbStage, _⟩, _⟩ := TreeMain.execBounded_rename_post
    (L := B) (x := a) (show prepStageBank.Injective from Fin.castAdd_injective 8 26)
    (by
      obtain ⟨v, hv, hvPost⟩ := RTwoTime.stage_code_exec_of_fits (a.comap prepStageBank) hn haN hN hPow
      exact ⟨v, ExecBounded.of_execWithin_regOnly (by decide) hv, hvPost⟩)
  change b.regs 0 = n at hbN
  change b.regs 1 = firstTreeStage n at hbStage
  change b.mem = a.mem at hbMem
  let c := b.set 12 (b.regs 1)
  have hc : ExecBounded (B := Basis.standard) W B (.op (.copy 12 1)) b c 1 := ExecBounded.copy
  have hcJ : c.regs 1 = firstTreeStage n := (hc.toExecWithin.regs_eq (by decide)).trans hbStage
  have hcN : c.regs 0 = n := (hc.toExecWithin.regs_eq (by decide)).trans hbN
  have hc12 : c.regs 12 = firstTreeStage n := (Data.set_regs_self ..).trans hbStage
  have hD : Fits W D := hSum.of_le (Nat.le_add_left D n)
  have hStageFit : Fits W (firstTreeStage n) :=
    hPow.of_le ((Nat.le_succ _).trans (Nat.lt_two_pow_self (n := firstTreeStage n + 1)).le)
  have hStored (level : ℕ) (hlevel : level < (tree t).height) :
      Fits W (2 ^ storageBits (firstTreeStage n) jStar level) :=
    hD.of_le (storage_length_le_tree hn ht hStar hJ hlevel)
  obtain ⟨d, hd, ⟨_, hdD, _, hdMem⟩, hdRegs⟩ := TreeMain.execBounded_rename_post
    (x := c) (show prepAuxBank.Injective from
      (Fin.castAdd_injective ..).comp (Fin.natAdd_injective ..))
    (tree_leaf_offsets_execBounded hn ht hStar hJ 0
      (show (c.comap prepAuxBank).regs 0 = firstTreeStage n from hc12) hStageFit hStored hD)
  change d.regs 20 = D at hdD
  change d.mem = c.mem at hdMem
  have hdN : d.regs 0 = n := (hdRegs 0 (by decide)).trans hcN
  have hdJ : d.regs 1 = firstTreeStage n := (hdRegs 1 (by decide)).trans hcJ
  let e := d.set 4 (d.regs 20)
  have he : ExecBounded (B := Basis.standard) W B (.op (.copy 4 20)) d e 1 := ExecBounded.copy
  have heN := (he.toExecWithin.regs_eq (by decide : (Code.op (.copy (B := Basis.standard) (4 : Fin 34) 20)).Preserves 0)).trans hdN
  have heJ := (he.toExecWithin.regs_eq (by decide : (Code.op (.copy (B := Basis.standard) (4 : Fin 34) 20)).Preserves 1)).trans hdJ
  obtain ⟨y, hy, hyRegs, hyMem⟩ :=
    prep_layout_execBounded hW heN heJ ((Data.set_regs_self ..).trans hdD) hfit hSum hK
  refine ⟨y, ?_, hyRegs, hyMem.trans (hdMem.trans (hbMem.trans haMem))⟩
  exact (ha.seq (hb.seq (hc.seq (hd.seq (he.seq hy))))).mono (by unfold prepStartTime; omega)


private theorem PrepRegisters.frame {W n D Kwork : ℕ} {x y : Data 34}
    (h : PrepRegisters W n D Kwork x)
    (hFrame : ∀ i : Fin 34, i.val ≤ 10 → y.regs i = x.regs i) :
    PrepRegisters W n D Kwork y :=
  ⟨(hFrame 0 (by decide)).trans h.nReg, (hFrame 1 (by decide)).trans h.stage,
    (hFrame 3 (by decide)).trans h.dbWords, (hFrame 4 (by decide)).trans h.length,
    (hFrame 5 (by decide)).trans h.header, (hFrame 6 (by decide)).trans h.outputBase,
    (hFrame 7 (by decide)).trans h.window, (hFrame 8 (by decide)).trans h.localLength,
    (hFrame 9 (by decide)).trans h.localHeader, (hFrame 10 (by decide)).trans h.outWords⟩

private def prepWindowArgsCode (b : ℕ) : Code Basis.standard 34 :=
  .seq (.op (.copy 22 7)) <|
  .seq (.op (.copy 23 8)) <|
  .seq (.op (.copy 24 0)) <|
  .seq (.op (.const 25 b)) (.op (.copy 26 3))

private def prepLeafWindowCode (b : ℕ) : Code Basis.standard 34 :=
  .seq (prepWindowArgsCode b) (prepWindowInitCode.rename prepWinBank)

private theorem prep_window_args_execBounded {W B n D Kwork b : ℕ} {x : Data 34}
    (h : PrepRegisters W n D Kwork x) (hB : Fits W b) :
    ∃ y, ExecBounded W B (prepWindowArgsCode b) x y 5 ∧
      y.regs 22 = prepWindowBase W n D ∧ y.regs 23 = Kwork * (n + D) ∧
      y.regs 24 = n ∧ y.regs 25 = b ∧ y.regs 26 = packedWordCount W n ∧
      y.mem = x.mem ∧ PrepRegisters W n D Kwork y := by
  have he : ∃ y, ExecWithin W (prepWindowArgsCode b) x y 5 ∧
      y.regs 22 = prepWindowBase W n D ∧ y.regs 23 = Kwork * (n + D) ∧
      y.regs 24 = n ∧ y.regs 25 = b ∧ y.regs 26 = packedWordCount W n ∧
      y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold prepWindowArgsCode
    wram_exec [hB]
    wram_simp [h.nReg, h.window, h.localLength, h.dbWords]
  obtain ⟨y, hy, hWin, hLen, hN, hNum, hCount, hMem⟩ := he
  have hyBound : ExecBounded W B (prepWindowArgsCode b) x y 5 :=
    ExecBounded.of_execWithin_regOnly (by change IsRegOnlyCode (prepWindowArgsCode 0); decide) hy
  exact ⟨y, hyBound, hWin, hLen, hN, hNum, hCount, hMem, h.frame fun i hi => by
    apply hy.regs_eq
    have h22 : (22 : Fin 34) ≠ i := by intro e; subst i; omega
    have h23 : (23 : Fin 34) ≠ i := by intro e; subst i; omega
    have h24 : (24 : Fin 34) ≠ i := by intro e; subst i; omega
    have h25 : (25 : Fin 34) ≠ i := by intro e; subst i; omega
    have h26 : (26 : Fin 34) ≠ i := by intro e; subst i; omega
    simp [prepWindowArgsCode, Code.Preserves, Op.dest, h22, h23, h24, h25, h26]⟩

private def prepLeafWindowTime (W n D Kwork : ℕ) : ℕ :=
  5 * (Kwork * (n + D)) + 7 * packedWordCount W n + 25

private theorem prep_leaf_window_execBounded {W B n D Kwork b : ℕ} {x : Data 34} (db : Bits n)
    (hW : 0 < W) (hx : PrepRegisters W n D Kwork x) (hb : Fits W b)
    (hPayload : Block.HoldsList 2 (pack W db) x.mem)
    (hEnd : prepWindowBase W n D + Kwork * (n + D) ≤ B) (hB : B ≤ 2 ^ W)
    (hLen : 3 + packedWordCount W n < Kwork * (n + D)) :
    ∃ y, ExecBounded W B (prepLeafWindowCode b) x y (prepLeafWindowTime W n D Kwork) ∧
      PrepRegisters W n D Kwork y ∧
      (∀ a < Kwork * (n + D), y.mem (prepWindowBase W n D + a) =
        (Data.init (n :: b :: pack W db) : Data 34).mem a) ∧
      ∀ a < prepWindowBase W n D, y.mem a = x.mem a := by
  obtain ⟨u, hu, huWin, huLen, huN, huB, huCount, huMem, huRegs⟩ :=
    prep_window_args_execBounded (B := B) hx hb
  have hPack := length_pack hW db
  obtain ⟨y, hy, hWinMem, hyMem, hyRegs⟩ := prep_window_init_execBounded prepWinBank
    (show prepWinBank.Injective from Fin.natAdd_injective ..) db huWin huLen huN huB
    (huCount.trans hPack.symm) (by rwa [huMem])
    (by rw [hPack]; unfold prepWindowBase prepOutputBase prepOutputHeader; omega) hEnd hB
    (by rwa [hPack])
  have hyStable : PrepRegisters W n D Kwork y := huRegs.frame (fun i hi =>
    hyRegs i (fun j h => by
      have he : 22 + j.val = i.val := congrArg Fin.val h
      omega))
  exact ⟨y, (hu.seq hy).mono (by rw [hPack]; unfold prepLeafWindowTime; omega),
    hyStable, hWinMem, fun a ha => (hyMem a (.inl ha)).trans (congrFun huMem a)⟩

private def prepLeafMetaArithmetic (jStar level : ℕ) : Code Basis.standard 34 :=
  .seq (.op (.const 22 1)) <|
  .seq (.op (.const 23 ((level + 1) * jStar))) <|
  .seq (.op (.bin .sub 23 1 23)) <|
  .seq (.op (.bin .shiftLeft 25 22 13)) <|
  .seq (.op (.bin .shiftLeft 26 22 23)) <|
  .seq (.op (.const 27 (summaryLength jStar (2 ^ alphabetBits jStar level)))) <|
  .seq (.op (.bin .add 28 7 9)) <|
  .seq (.op (.bin .add 28 28 22)) (.op (.const 29 0))

private def prepLeafMetaCode {t : ℕ} (jStar : ℕ) (b : Fin (t + 1)) : Code Basis.standard 34 :=
  .seq (.op (.copy 12 1)) <|
  .seq ((onlineLeafOffsetsCode jStar (treeLeafOffsetLevels b)).rename prepAuxBank) <|
  .seq (.op (.const 13 0)) <|
  .seq ((storedLengthThroughCode jStar (treeParentLevel b)).rename prepRegionBank)
    (prepLeafMetaArithmetic jStar (treeParentLevel b))

private def prepLeafMetaTime {t : ℕ} (b : Fin (t + 1)) : ℕ :=
  onlineLeafOffsetsTime (treeLeafOffsetLevels b) + 11 * (treeParentLevel b + 1) + 11

private theorem prep_leaf_meta_arithmetic_exec {W n D Kwork jStar level : ℕ} {x : Data 34}
    (hx : PrepRegisters W n D Kwork x) (hComp : x.regs 13 = componentBits (firstTreeStage n) jStar (level + 1))
    (hStage : (level + 1) * jStar ≤ firstTreeStage n) (hJFit : Fits W (firstTreeStage n))
    (hLen : Fits W (2 ^ storageBits (firstTreeStage n) jStar level))
    (hSource : Fits W (prepWindowBase W n D + (3 + packedWordCount W n) + 1)) :
    ∃ y, ExecWithin W (prepLeafMetaArithmetic jStar level) x y 9 ∧
      y.mem = x.mem ∧ y.regs 25 = (depirLevelBounds (firstTreeStage n) jStar (level + 1)).componentCount ∧
      y.regs 26 = truncationBlocks (firstTreeStage n - level * jStar) jStar ∧
      y.regs 27 = summaryLength jStar (2 ^ (depirLevelBounds (firstTreeStage n) jStar level).alphabetLog) ∧
      y.regs 28 = prepWindowBase W n D + (3 + packedWordCount W n) + 1 ∧ y.regs 29 = 0 := by
  let J := firstTreeStage n
  let d := truncationBlocks (J - level * jStar) jStar
  let m := summaryLength jStar (2 ^ alphabetBits jStar level)
  have hd : 0 < d := Nat.two_pow_pos _
  have hm : 0 < m := by dsimp only [m, summaryLength, stageFieldDegree]; positivity
  have hOne : Fits W 1 := hSource.of_le (by omega)
  have hCut : Fits W ((level + 1) * jStar) := hJFit.of_le hStage
  have hDiff : Fits W (J - (level + 1) * jStar) := hJFit.of_le (Nat.sub_le ..)
  have hCompFit : Fits W (2 ^ componentBits J jStar (level + 1)) :=
    hLen.of_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))
  have hMD : m * d ≤ storageBits J jStar level := Nat.le_add_left .. 
  have hDFit : Fits W d := hLen.of_le
    (((Nat.le_mul_of_pos_left d hm).trans hMD).trans (Nat.lt_two_pow_self).le)
  have hMFit : Fits W m := hLen.of_le
    (((Nat.le_mul_of_pos_right m hd).trans hMD).trans (Nat.lt_two_pow_self).le)
  have hSource' : Fits W (prepWindowBase W n D + (3 + packedWordCount W n)) :=
    hSource.of_le (by omega)
  have hdShift : 2 ^ (J - (level + 1) * jStar) = d := by
    simp only [d, truncationBlocks, Nat.sub_sub, Nat.add_mul, Nat.one_mul]
  have hDFit' : Fits W (2 ^ (J - (level + 1) * jStar)) := hdShift.symm ▸ hDFit
  apply WP.exists_execWithin
  unfold prepLeafMetaArithmetic
  wram_exec [hOne, hCut, hDiff, hCompFit, hDFit', hMFit, hSource, hSource', hx.stage,
    hx.window, hx.localHeader, hComp, J, m, Nat.shiftLeft_eq, Nat.one_mul]
  wram_simp [component_count_eq_two_pow, alphabet_bits_eq, hx.stage, hx.window, hx.localHeader, hComp]
  exact hdShift


private theorem tree_parent_level_lt_height {t : ℕ} (ht : 2 ≤ t) (b : Fin (t + 1)) :
    treeParentLevel b < (tree t).height := by
  have h := leaf_depth_le_height (tree t) (leaves t b)
  rw [tree_leafDepth ht] at h
  omega

private theorem prep_leaf_meta_execBounded {W B n t jStar Kwork : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    {x : Data 34}
    (hx : PrepRegisters W n (TREE n t jStar hn ht hStar hJ).dlen Kwork x)
    (hD : Fits W (TREE n t jStar hn ht hStar hJ).dlen) (hJFit : Fits W (firstTreeStage n))
    (hSource : Fits W (prepWindowBase W n (TREE n t jStar hn ht hStar hJ).dlen +
      (3 + packedWordCount W n) + 1)) :
    let level := treeParentLevel b
    let J := firstTreeStage n
    let D := (TREE n t jStar hn ht hStar hJ).dlen
    ∃ y, ExecBounded W B (prepLeafMetaCode jStar b) x y (prepLeafMetaTime b) ∧
      PrepRegisters W n D Kwork y ∧ y.mem = x.mem ∧
      y.regs 21 = leafOffset (treeLayout n t jStar hn ht hStar hJ) b ∧
      y.regs 25 = (depirLevelBounds J jStar (level + 1)).componentCount ∧
      y.regs 26 = truncationBlocks (J - level * jStar) jStar ∧
      y.regs 27 = summaryLength jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog) ∧
      y.regs 28 = prepWindowBase W n D + (3 + packedWordCount W n) + 1 ∧ y.regs 29 = 0 := by
  intro level J D
  have hLevel := tree_parent_level_lt_height ht b
  have hStage : (level + 1) * jStar ≤ J :=
    ((Nat.mul_le_mul_right _ ((Nat.succ_le_of_lt hLevel).trans (tree_height_le t))).trans hJ.le)
  have hFit (k : ℕ) (hk : k < (tree t).height) : Fits W (2 ^ storageBits J jStar k) :=
    hD.of_le (storage_length_le_tree hn ht hStar hJ hk)
  let a := x.set 12 (x.regs 1)
  have ha : ExecBounded (B := Basis.standard) W B (.op (.copy 12 1)) x a 1 := ExecBounded.copy
  have haJ : a.regs 12 = J := (Data.set_regs_self ..).trans hx.stage
  have haRegs := hx.frame (fun i hi => Data.set_regs_of_ne (x := x) (i := 12) (j := i) (by
    intro e
    have he := congrArg Fin.val e
    change i.val = 12 at he
    omega) (x.regs 1))
  obtain ⟨u, hu, ⟨huJ, _, huOffset, huMem⟩, huFrame⟩ := TreeMain.execBounded_rename_post
    (L := B) (x := a) (show prepAuxBank.Injective from
      (Fin.castAdd_injective ..).comp (Fin.natAdd_injective ..))
    (tree_leaf_offsets_execBounded hn ht hStar hJ b
      (show (a.comap prepAuxBank).regs 0 = J from haJ) hJFit hFit hD)
  change u.regs 12 = J at huJ
  change u.regs 21 = leafOffset (treeLayout n t jStar hn ht hStar hJ) b at huOffset
  change u.mem = x.mem at huMem
  have huRegs := haRegs.frame (fun i hi => huFrame i (fun j h => by
    have he : 12 + j.val = i.val := congrArg Fin.val h
    omega))
  let v := u.set 13 0
  have hv : ExecBounded (B := Basis.standard) W B (.op (.const 13 0)) u v 1 :=
    ExecBounded.const (fits_zero W)
  have hvJ : (v.comap prepRegionBank).regs 0 = J := by
    change v.regs 12 = J
    exact (Data.set_regs_of_ne (x := u) (i := 13) (j := 12) (by decide) 0).trans huJ
  have hv0 : (v.comap prepRegionBank).regs 1 = 0 := by
    change v.regs 13 = 0
    exact Data.set_regs_self ..
  have hvRegs := huRegs.frame (fun i hi => Data.set_regs_of_ne (x := u) (i := 13) (j := i) (by
    intro e
    have he := congrArg Fin.val e
    change i.val = 13 at he
    omega) 0)
  obtain ⟨w, hw, ⟨_, hwComp, _, hwMem⟩, hwFrame⟩ := TreeMain.execBounded_rename_post
    (L := B) (x := v) (show prepRegionBank.Injective from
      (Fin.castAdd_injective ..).comp (Fin.natAdd_injective ..))
    (stored_length_through_execBounded hvJ hv0 hJFit hStage
      (fun k hk => hFit k (hk.trans_lt hLevel)))
  change w.mem = u.mem at hwMem
  change w.regs 13 = componentBits J jStar (level + 1) at hwComp
  have hwOff : w.regs 21 = leafOffset (treeLayout n t jStar hn ht hStar hJ) b :=
    (hwFrame 21 (by decide)).trans ((Data.set_regs_of_ne (x := u) (i := 13) (j := 21) (by decide) 0).trans huOffset)
  have hwRegs := hvRegs.frame (fun i hi => hwFrame i (fun j h => by
    have he : 12 + j.val = i.val := congrArg Fin.val h
    omega))
  obtain ⟨y, hy, hyMem, hyC, hyD, hyμ, hySource, hyZero⟩ :=
    prep_leaf_meta_arithmetic_exec hwRegs hwComp hStage hJFit (hFit level hLevel) hSource
  have hMetaRegOnly : IsRegOnlyCode (prepLeafMetaArithmetic jStar level) :=
    show IsRegOnlyCode (prepLeafMetaArithmetic 0 0) from by decide
  have hyBound := ExecBounded.of_execWithin_regOnly (L := B) hMetaRegOnly hy
  have hyOff : y.regs 21 = leafOffset (treeLayout n t jStar hn ht hStar hJ) b :=
    (hy.regs_eq (show (prepLeafMetaArithmetic 0 0).Preserves 21 by decide)).trans hwOff
  have hyRegs := hwRegs.frame (fun i hi => hy.regs_eq (by
    have h22 : (22 : Fin 34) ≠ i := by intro e; subst i; omega
    have h23 : (23 : Fin 34) ≠ i := by intro e; subst i; omega
    have h25 : (25 : Fin 34) ≠ i := by intro e; subst i; omega
    have h26 : (26 : Fin 34) ≠ i := by intro e; subst i; omega
    have h27 : (27 : Fin 34) ≠ i := by intro e; subst i; omega
    have h28 : (28 : Fin 34) ≠ i := by intro e; subst i; omega
    have h29 : (29 : Fin 34) ≠ i := by intro e; subst i; omega
    simp [prepLeafMetaArithmetic, Code.Preserves, Op.dest, Op.bin, h22, h23, h25, h26, h27, h28, h29]))
  refine ⟨y, ?_, hyRegs, hyMem.trans (hwMem.trans huMem), hyOff, hyC, hyD, hyμ, hySource, hyZero⟩
  exact (ha.seq (hu.seq (hv.seq (hw.seq hyBound)))).mono (by unfold prepLeafMetaTime; omega)

private abbrev CommonPrepRegs (r : ℕ) : ℕ := 34 + 24 + (r + 2)

private def prepGlueBank (r : ℕ) : Fin 34 → Fin (CommonPrepRegs r) :=
  fun i => (i.castAdd 24).castAdd (r + 2)

private def prepCopyBank (r : ℕ) : Fin 24 → Fin (CommonPrepRegs r) :=
  fun i => (i.natAdd 34).castAdd (r + 2)

private def prepLocalBank (r : ℕ) : Fin (r + 2) → Fin (CommonPrepRegs r) := Fin.natAdd 58

private theorem prep_glue_injective (r : ℕ) : (prepGlueBank r).Injective :=
  (Fin.castAdd_injective ..).comp (Fin.castAdd_injective ..)

private theorem prep_copy_injective (r : ℕ) : (prepCopyBank r).Injective :=
  (Fin.castAdd_injective ..).comp (Fin.natAdd_injective ..)

private theorem prep_local_injective (r : ℕ) : (prepLocalBank r).Injective := Fin.natAdd_injective ..

private theorem prep_glue_ne_copy {r : ℕ} (i : Fin 34) (j : Fin 24) :
    prepGlueBank r i ≠ prepCopyBank r j := by
  intro h
  have he : i.val = 34 + j.val := congrArg Fin.val h
  omega

private theorem prep_glue_ne_local {r : ℕ} (i : Fin 34) (j : Fin (r + 2)) :
    prepGlueBank r i ≠ prepLocalBank r j := by
  intro h
  have he : i.val = 58 + j.val := congrArg Fin.val h
  omega

private theorem prep_copy_ne_local {r : ℕ} (i : Fin 24) (j : Fin (r + 2)) :
    prepCopyBank r i ≠ prepLocalBank r j := by
  intro h
  have he : 34 + i.val = 58 + j.val := congrArg Fin.val h
  omega

private def prepMetaSources (r : ℕ) : Fin 6 → Fin (CommonPrepRegs r) :=
  fun i => prepGlueBank r (![28, 6, 21, 25, 26, 27] i)

private def prepMetaTargets (r : ℕ) : Fin 6 → Fin (CommonPrepRegs r) :=
  fun i => prepCopyBank r (i.castAdd 18)

private def prepLocalTargets (r : ℕ) : Fin r → Fin (CommonPrepRegs r) :=
  fun i => prepLocalBank r (i.castAdd 2)

private def prepLeafBindCode (r : ℕ) : Code Basis.standard (CommonPrepRegs r) :=
  .seq (copyBank (prepMetaSources r) (prepMetaTargets r) (prepGlueBank r 29)) <|
  .seq (copyBank (fun _ : Fin r => prepGlueBank r 29) (prepLocalTargets r) (prepGlueBank r 29)) <|
  .op (.copy (prepLocalBank r RAddr.windowBase) (prepGlueBank r 7))

private theorem prep_leaf_bind_execBounded {W B r : ℕ} {x : Data (CommonPrepRegs r)}
    (hZero : x.regs (prepGlueBank r 29) = 0) :
    ∃ y, ExecBounded W B (prepLeafBindCode r) x y (7 + (r + 1) + 1) ∧ y.mem = x.mem ∧
      (∀ i, y.regs (prepGlueBank r i) = x.regs (prepGlueBank r i)) ∧
      (∀ i, y.regs (prepMetaTargets r i) = x.regs (prepMetaSources r i)) ∧
      (∀ i : Fin r, y.regs (prepLocalTargets r i) = 0) ∧
      y.regs (prepLocalBank r RAddr.windowBase) = x.regs (prepGlueBank r 7) := by
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_exec (B := Basis.standard)
    (prepMetaSources r) (prepMetaTargets r) (prepGlueBank r 29) (w := W) (x := x)
    ((prep_copy_injective r).comp (Fin.castAdd_injective ..))
    (fun i j => prep_glue_ne_copy _ _)
  have haBound := ExecBounded.of_execWithin_regOnly (L := B) (copyBank_isRegOnlyCode ..) ha
  have haGlue (i : Fin 34) : a.regs (prepGlueBank r i) = x.regs (prepGlueBank r i) :=
    haFrame _ (fun j => (prep_glue_ne_copy _ _).symm)
  obtain ⟨b, hb, hbMem, hbCopy, hbFrame⟩ := copyBank_exec (B := Basis.standard)
    (fun _ : Fin r => prepGlueBank r 29) (prepLocalTargets r) (prepGlueBank r 29) (w := W) (x := a)
    ((prep_local_injective r).comp (Fin.castAdd_injective ..))
    (fun i j => prep_glue_ne_local _ _)
  have hbBound := ExecBounded.of_execWithin_regOnly (L := B) (copyBank_isRegOnlyCode ..) hb
  have hbGlue (i : Fin 34) : b.regs (prepGlueBank r i) = x.regs (prepGlueBank r i) :=
    (hbFrame _ (fun j => (prep_glue_ne_local _ _).symm)).trans (haGlue i)
  let y := b.set (prepLocalBank r RAddr.windowBase) (b.regs (prepGlueBank r 7))
  have hy : ExecBounded (B := Basis.standard) W B
      (.op (.copy (prepLocalBank r RAddr.windowBase) (prepGlueBank r 7))) b y 1 := ExecBounded.copy
  refine ⟨y, haBound.seq (hbBound.seq hy), hbMem.trans haMem, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (Data.set_regs_of_ne (prep_glue_ne_local i RAddr.windowBase) _).trans (hbGlue i)
  · intro i
    exact (Data.set_regs_of_ne (prep_copy_ne_local (i.castAdd 18) RAddr.windowBase) _).trans
      ((hbFrame _ (fun j => (prep_copy_ne_local (i.castAdd 18) (j.castAdd 2)).symm)).trans (haCopy i))
  · intro i
    have hne : i.castAdd 2 ≠ (RAddr.windowBase : Fin (r + 2)) := by
      intro h
      exact i.isLt.ne (congrArg Fin.val h)
    exact (Data.set_regs_of_ne (fun h => hne ((prep_local_injective r) h)) _).trans
      ((hbCopy i).trans ((haGlue 29).trans hZero))
  · exact (Data.set_regs_self ..).trans (hbGlue 7)


private def commonPrepLeafCode {r t : ℕ} (jStar : ℕ) (b : Fin (t + 1))
    (localCode : Code Basis.standard r) : Code Basis.standard (CommonPrepRegs r) :=
  .seq ((prepLeafWindowCode b.val).rename (prepGlueBank r)) <|
  .seq ((prepLeafMetaCode jStar b).rename (prepGlueBank r)) <|
  .seq (prepLeafBindCode r) (prepLeafAppendCode (prepLocalBank r) (prepCopyBank r) localCode)

private def commonPrepLeafTime {t : ℕ}
    (W n D Kwork Ktime leafLength blocks r : ℕ) (b : Fin (t + 1)) : ℕ :=
  prepLeafWindowTime W n D Kwork + prepLeafMetaTime b + (7 + (r + 1) + 1) +
    (2 * (Ktime * leafLength * (Nat.log 2 n + 1)) + (32 * (blocks + 1) * leafLength + 32))

private def PrepInvariant {r n : ℕ} (W D Kwork : ℕ) (db : Bits n)
    (x : Data (CommonPrepRegs r)) : Prop :=
  PrepRegisters W n D Kwork (x.comap (prepGlueBank r)) ∧
    Block.HoldsList 2 (pack W db) x.mem

private theorem overwrite_packed_cast {n d d' : ℕ} (h : d = d') (dst : Bits n) (offset : ℕ) (src : Bits d') :
    overwritePackedRegion dst offset (src ∘ Fin.cast h) = overwritePackedRegion dst offset src := by
  subst d'
  rfl

set_option maxHeartbeats 1500000 in
private theorem common_prep_leaf_execBounded {r W B n t jStar Kwork Ktime : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) (db : Bits n)
    (localCode : Code Basis.standard r) {x : Data (CommonPrepRegs r)}
    (hW : 0 < W) (hB : B ≤ 2 ^ W) (hJFit : Fits W (firstTreeStage n)) (hbFit : Fits W b.val) :
    let P := TREE n t jStar hn ht hStar hJ
    let D := P.dlen
    let layout := treeLayout n t jStar hn ht hStar hJ
    let localLength := Kwork * (n + D)
    let level := treeParentLevel b
    let d := truncationBlocks (firstTreeStage n - level * jStar) jStar
    let src := treeLeafLegacyBits hn ht hStar hJ b db
    ∀ (dst : Bits D),
      PrepInvariant W D Kwork db x →
      Block.HoldsList (prepOutputBase W n) (pack W dst) x.mem →
      prepWindowBase W n D + localLength < B →
      (∃ z, ExecBounded W localLength localCode (.init (n :: b.val :: pack W db)) z
          (Ktime * layout.length b * (Nat.log 2 n + 1)) ∧
        outputList z.mem (3 + (pack W db).length) = pack W src ∧
        3 + (pack W db).length + (pack W src).length < localLength) →
      ∃ y, ExecBounded W B (commonPrepLeafCode jStar b localCode) x y
          (commonPrepLeafTime W n D Kwork Ktime (layout.length b) d r b) ∧
        PrepInvariant W D Kwork db y ∧
        Block.HoldsList (prepOutputBase W n)
          (pack W (overwritePackedRegion dst (leafOffset layout b) (layout.table b db))) y.mem := by
  intro P D layout localLength level d src dst hx hDst hEnd hLocal
  obtain ⟨z, hz, hOutput, hLocalEnd⟩ := hLocal
  let c := (depirLevelBounds (firstTreeStage n) jStar (level + 1)).componentCount
  let μ := summaryLength jStar (2 ^ (depirLevelBounds (firstTreeStage n) jStar level).alphabetLog)
  have hc : 0 < c := by rw [show c = _ from component_count_eq_two_pow ..]; positivity
  have hd : 0 < d := Nat.two_pow_pos _
  have hμ : 0 < μ := by dsimp only [μ, summaryLength, stageFieldDegree]; positivity
  have hD : Fits W D := by
    unfold Fits
    have hOutWords := packed_word_count_le hW D
    have hLocalPos : 0 < localLength := by omega
    have hK : 1 ≤ Kwork := by
      by_contra hK
      have hZero : Kwork = 0 := by omega
      simp [localLength, hZero] at hLocalPos
    have hLe : D ≤ localLength :=
      (Nat.le_add_left D n).trans (Nat.le_mul_of_pos_left _ hK)
    omega
  have hPack := length_pack hW db
  have hLocalLen : 3 + packedWordCount W n < localLength := by rw [← hPack]; omega
  have hSourceFit : Fits W (prepWindowBase W n D + (3 + packedWordCount W n) + 1) := by
    unfold Fits
    omega
  have hDstEnd : prepOutputBase W n + (pack W dst).length = prepWindowBase W n D := by
    rw [length_pack hW dst]
    rfl
  have hPayloadEnd : 2 + (pack W db).length < prepOutputBase W n := by
    rw [hPack]
    unfold prepOutputBase prepOutputHeader
    omega
  obtain ⟨u, hu, ⟨huRegs, huMemWindow, huMem⟩, _⟩ := TreeMain.execBounded_rename_post
    (x := x) (prep_glue_injective r)
    (prep_leaf_window_execBounded db hW hx.1 hbFit hx.2 hEnd.le hB hLocalLen)
  change ∀ a < localLength, u.mem (prepWindowBase W n D + a) =
    (Data.init (n :: b.val :: pack W db) : Data 34).mem a at huMemWindow
  change ∀ a < prepWindowBase W n D, u.mem a = x.mem a at huMem
  obtain ⟨v, hv, ⟨hvRegs, hvMem, hvOff, hvC, hvBlock, hvSummary, hvSource, hvZero⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := u) (prep_glue_injective r)
      (prep_leaf_meta_execBounded hn ht hStar hJ b huRegs hD hJFit hSourceFit)
  change v.mem = u.mem at hvMem
  change v.regs (prepGlueBank r 29) = 0 at hvZero
  obtain ⟨w, hw, hwMem, hwRegs, hwCopy, hwZero, hwBase⟩ :=
    prep_leaf_bind_execBounded (B := B) hvZero
  have hWindow : RAddr.WindowMatches (prepWindowBase W n D) localLength
      (Data.init (n :: b.val :: pack W db) : Data r) (w.comap (prepLocalBank r)) :=
    ⟨hwZero, fun a ha => by
      change w.mem (prepWindowBase W n D + a) = _
      rw [hwMem, hvMem]
      exact huMemWindow a ha, hwBase.trans hvRegs.window⟩
  have hLen : layout.length b = c * 2 ^ (d * μ) := treeLegacy_storageLength n t jStar hn ht hStar hJ b
  have hBelow : leafOffset layout b + c * 2 ^ (d * μ) ≤ D := by
    rw [← hLen]
    exact leaf_offset_add_length_le layout b
  have hRead : Block.HoldsList (3 + (pack W db).length + 1) (pack W src) z.mem :=
    (outputList_eq_iff.mp hOutput).2
  have hCopyRegs (i : Fin 6) : w.regs (prepMetaTargets r i) = v.regs (prepMetaSources r i) := hwCopy i
  have hCopyDst : Block.HoldsList (prepOutputBase W n) (pack W dst) w.mem := by
    rw [hwMem, hvMem]
    exact hDst.frame fun addr _ ha => huMem addr (ha.trans_le hDstEnd.le)
  obtain ⟨y, hy, hyOutput, hyMem, hyRegs⟩ := prepLeafAppendCode_execBounded
    (prepLocalBank r) (prepCopyBank r) (prep_local_injective r) (prep_copy_injective r)
    (fun i j => (prep_copy_ne_local j i).symm) hz hRead hLocalEnd hWindow hEnd.le hB
    hW hc hd hμ
    ((hCopyRegs 0).trans (hvSource.trans (by rw [hPack])))
    ((hCopyRegs 1).trans hvRegs.outputBase) ((hCopyRegs 2).trans hvOff)
    ((hCopyRegs 3).trans hvC) ((hCopyRegs 4).trans hvBlock) ((hCopyRegs 5).trans hvSummary)
    hCopyDst hDstEnd.le hBelow hD
  have hTable :
      layout.table b db = (src ∘ reverseRegionOffsets c d μ) ∘ Fin.cast hLen :=
    tree_layout_table_eq_permuted hn ht hStar hJ b db
  have hyData : Block.HoldsList 2 (pack W db) y.mem := hx.2.frame (fun addr hlo ha => by
    have hAddr : addr < prepWindowBase W n D := ha.trans_le
      (hPayloadEnd.le.trans (Nat.le_add_right ..))
    have hAway : addr ∉ (Block.mk (prepOutputBase W n) (pack W dst).length).footprint := by
      rw [Block.mem_footprint]
      exact fun h => (ha.trans hPayloadEnd).not_ge h.1
    exact (hyMem addr (.inl hAddr) hAway).trans
      ((congrFun hwMem addr).trans ((congrFun hvMem addr).trans (huMem addr hAddr))))
  have hyGlue (i : Fin 34) : y.regs (prepGlueBank r i) = v.regs (prepGlueBank r i) :=
    (hyRegs _ (fun j => (prep_glue_ne_local i j).symm) (fun j => (prep_glue_ne_copy i j).symm)).trans
      (hwRegs i)
  refine ⟨y, ?_, ⟨hvRegs.frame (fun i _ => hyGlue i), hyData⟩, ?_⟩
  · apply (hu.seq (hv.seq (hw.seq hy))).mono
    rw [← hLen]
    simp only [commonPrepLeafTime, d, level, Nat.add_assoc, le_refl]
  · rw [hTable, overwrite_packed_cast]
    exact hyOutput

private def commonPrepCode {r : ℕ} (t jStar Kwork : ℕ)
    (localCode : Fin (t + 1) → Code Basis.standard r) : Code Basis.standard (CommonPrepRegs r) :=
  .seq ((prepStartCode t jStar Kwork).rename (prepGlueBank r)) <|
  .seq (leafSequence (prepGlueBank r 0) (t + 1) (fun b => commonPrepLeafCode jStar b (localCode b))) <|
  .op (.store (prepGlueBank r 5) (prepGlueBank r 10))

private def commonPrepTime {n t : ℕ} (W jStar Kwork Ktime r : ℕ)
    (layout : LeafTableLayout n (t + 1)) : ℕ :=
  prepStartTime n t +
    (∑ b, commonPrepLeafTime W n layout.storageLength Kwork Ktime (layout.length b)
      (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) r b) + 2

private theorem init_db_payload {r W n : ℕ} (db : Bits n) :
    Block.HoldsList 2 (pack W db) (Data.init (n :: pack W db) : Data r).mem := by
  intro i
  change (Data.init (n :: pack W db) : Data r).mem (2 + i.val) = (pack W db)[i.val]
  rw [show 2 + i.val = (i.val + 1) + 1 by omega, Data.init_mem_succ]
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem init_packed_zero {r W n D : ℕ} (hW : 0 < W) (db : Bits n) :
    Block.HoldsList (prepOutputBase W n) (pack W (fun _ : Fin D => 0))
      (Data.init (n :: pack W db) : Data r).mem := by
  let mem := (Data.init (n :: pack W db) : Data r).mem
  have hmem (k : ℕ) : mem (prepOutputBase W n + k) = 0 := by
    have haddr : (n :: pack W db).length ≤ (prepOutputBase W n + k) - 1 := by
      simp only [List.length_cons, length_pack hW, prepOutputBase, prepOutputHeader]
      omega
    rw [show prepOutputBase W n + k = (prepOutputBase W n + k - 1) + 1 by
      unfold prepOutputBase prepOutputHeader
      omega]
    rw [show mem _ = _ from Data.init_mem_succ _ _, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none haddr]
    rfl
  change Block.HoldsList _ _ mem
  apply holds_pack_of_read_bit hW
  · intro k _
    rw [hmem]
    exact fits_zero W
  · intro i
    simp [readBit, hmem]
  · intro k _ j _ _
    simp [readBit, hmem]

set_option maxHeartbeats 2000000 in
private theorem common_prep_execBounded {W B n t jStar r Kwork Ktime : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (db : Bits n)
    (localCode : Fin (t + 1) → Code Basis.standard r)
    (hW : 0 < W) (hB : B ≤ 2 ^ W) (hnFit : Fits W n)
    (hPow : Fits W (2 ^ (firstTreeStage n + 1))) (hK : Fits W Kwork)
    (hbFit : ∀ b : Fin (t + 1), Fits W b.val) :
    let P := TREE n t jStar hn ht hStar hJ
    let D := P.dlen
    let layout := treeLayout n t jStar hn ht hStar hJ
    let frontier := Kwork * (n + D)
    Fits W (n + D) →
    prepWindowBase W n D + frontier < B →
    (∀ b : Fin (t + 1), ∃ z, ExecBounded W frontier (localCode b) (.init (n :: b.val :: pack W db)) z
      (Ktime * layout.length b * (Nat.log 2 n + 1)) ∧
      outputList z.mem (3 + (pack W db).length) = pack W (treeLeafLegacyBits hn ht hStar hJ b db) ∧
      3 + (pack W db).length + (pack W (treeLeafLegacyBits hn ht hStar hJ b db)).length < frontier) →
    ∃ y, ExecBounded W B (commonPrepCode t jStar Kwork localCode) (.init (n :: pack W db)) y
        (commonPrepTime W jStar Kwork Ktime r layout) ∧
      outputList y.mem (y.regs (prepGlueBank r 5)) = pack W (P.prep db) ∧
      y.regs (prepGlueBank r 5) + (pack W (P.prep db)).length < B := by
  intro P D layout frontier hSum hEnd hLocal
  have hBpos : 1 < B := by
    unfold prepWindowBase prepOutputBase prepOutputHeader at hEnd
    omega
  have hIn : Fits W (prepWindowBase W n D + frontier) := hEnd.trans_le hB
  have hStage : Fits W (firstTreeStage n) :=
    hPow.of_le ((Nat.le_succ _).trans (Nat.lt_two_pow_self (n := firstTreeStage n + 1)).le)
  let x : Data (CommonPrepRegs r) := .init (n :: pack W db)
  obtain ⟨u, hu, ⟨huRegs, huMem⟩, _⟩ := TreeMain.execBounded_rename_post
    (x := x) (prep_glue_injective r)
    (by
      rw [show x.comap (prepGlueBank r) = (Data.init (n :: pack W db) : Data 34) from rfl]
      exact (prep_start_execBounded hn ht hStar hJ db hW hBpos hnFit hPow hSum hK hIn))
  change u.mem = x.mem at huMem
  let cost (b : Fin (t + 1)) := commonPrepLeafTime W n D Kwork Ktime (layout.length b)
    (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) r b
  have hInit : PrepInvariant W D Kwork db u :=
    ⟨huRegs, by rw [huMem]; exact init_db_payload db⟩
  obtain ⟨v, hv, hvInv, hvList⟩ := prep_leaf_sequence_execBounded
    (prepGlueBank r 0) layout db (fun b => commonPrepLeafCode jStar b (localCode b)) cost
    (fun _ => PrepInvariant W D Kwork db) hInit
    (by rw [huMem]; exact init_packed_zero hW db)
    (fun b s hs hList =>
      common_prep_leaf_execBounded hn ht hStar hJ b db (localCode b) hW hB hStage (hbFit b)
        (leafTablePrefix layout db b.val) hs hList hEnd (hLocal b))
  let y := v.write (prepOutputHeader W n) (packedWordCount W D)
  have hHeader : v.regs (prepGlueBank r 5) = prepOutputHeader W n := hvInv.1.header
  have hCount : v.regs (prepGlueBank r 10) = packedWordCount W D := hvInv.1.outWords
  have hy : ExecBounded (B := Basis.standard) W B (.op (.store (prepGlueBank r 5) (prepGlueBank r 10))) v y 1 := by
    have hAddr : v.regs (prepGlueBank r 5) < B := by
      rw [hHeader]
      exact (show prepOutputHeader W n ≤ prepWindowBase W n D + frontier from
        by unfold prepWindowBase prepOutputBase; omega).trans_lt hEnd
    simpa only [hHeader, hCount] using (ExecBounded.store (B := Basis.standard) (s := prepGlueBank r 10) hAddr)
  have hListLen : (pack W (P.prep db)).length = packedWordCount W D := length_pack hW _
  refine ⟨y, (hu.seq (hv.seq hy)).mono ?_, ?_, ?_⟩
  · have hDL : D = layout.storageLength := rfl
    simp only [commonPrepTime, cost, Nat.add_assoc, hDL]
    exact le_rfl
  · rw [show y.regs (prepGlueBank r 5) = prepOutputHeader W n from hHeader, outputList_eq_iff, hListLen]
    refine ⟨by simp [y, Data.write], ?_⟩
    change Block.HoldsList (prepOutputBase W n) (pack W (layout.concatenate db)) y.mem
    exact hvList.frame fun a hlo _ => by
      have hne : a ≠ prepOutputHeader W n := by unfold prepOutputBase at hlo; omega
      simp [y, Data.write, hne]
  · change v.regs (prepGlueBank r 5) + _ < B
    rw [hHeader, hListLen]
    exact (show prepOutputHeader W n + packedWordCount W D ≤ prepWindowBase W n D + frontier from
      by unfold prepWindowBase prepOutputBase; omega).trans_lt hEnd

private theorem prep_database_le_stock {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    n ≤ (TREE n t jStar hn ht hStar hJ).dlen := by
  let layout := treeLayout n t jStar hn ht hStar hJ
  let b : Fin (t + 1) := 0
  let level := treeParentLevel b
  have hlevel := tree_parent_level_lt_height ht b
  have hStage : (level + 1) * jStar ≤ firstTreeStage n :=
    (Nat.mul_le_mul_right _ ((Nat.succ_le_of_lt hlevel).trans (tree_height_le t))).trans hJ.le
  have hN : n ≤ n ^ stageFieldDegree jStar := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ stageFieldDegree jStar by
        unfold stageFieldDegree
        omega))
  have hLeaf : n ^ stageFieldDegree jStar ≤ layout.length b := by
    rw [show layout.length b = (treeLegacy n t jStar hn ht hStar hJ).dlen b from rfl,
      treeLegacy_storageLength]
    unfold timingTreeLeafStorage
    dsimp only
    rw [alphabet_bits_eq, component_count_eq_two_pow]
    exact (database_power_le_tree_region hn hStage).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  exact (hN.trans hLeaf).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))

private def commonPrepLeafCoefficient (t Kwork Ktime r : ℕ) : ℕ :=
  (10 * Kwork + 32) + (∑ b : Fin (t + 1), prepLeafMetaTime b) + (7 + (r + 1) + 1) +
    (2 * Ktime + 96)

private def commonPrepCoefficient (t Kwork Ktime r : ℕ) : ℕ :=
  25 + onlineLeafOffsetsTime (treeLeafOffsetLevels (0 : Fin (t + 1))) + 33 +
    (t + 1) * commonPrepLeafCoefficient t Kwork Ktime r

private theorem common_prep_time_le {n t jStar W Kwork Ktime r : ℕ}
    (hn : 2 ≤ n) (hW : 0 < W) (layout : LeafTableLayout n (t + 1))
    (hD : n ≤ layout.storageLength) :
    commonPrepTime W jStar Kwork Ktime r layout + 1 ≤
      commonPrepCoefficient t Kwork Ktime r * (layout.storageLength * (Nat.log 2 n + 1)) := by
  let D := layout.storageLength
  let L := Nat.log 2 n + 1
  let S := D * L
  have hL : 1 ≤ L := Nat.succ_pos _
  have hDS : D ≤ S := Nat.le_mul_of_pos_right _ hL
  have hLS : L ≤ S := Nat.le_mul_of_pos_left _ (by omega)
  have hS : 1 ≤ S := by omega
  have hClog : Nat.clog 2 n ≤ L :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
  have hJle : firstTreeStage n ≤ L := by
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact (Nat.log_le_self ..).trans hClog
  have hStage : TwoClient.stageSteps n ≤ 25 * L := by
    unfold TwoClient.stageSteps
    omega
  have hOne (a : ℕ) : a ≤ a * S := Nat.le_mul_of_pos_right _ hS
  have hWindow : prepLeafWindowTime W n D Kwork ≤ (10 * Kwork + 32) * S := by
    have hSize : Kwork * (n + D) ≤ 2 * Kwork * S := by
      rw [Nat.mul_comm 2 Kwork, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have hPacked := (packed_word_count_le hW n).trans (hD.trans hDS)
    have hWk : 5 * (2 * Kwork * S) = 10 * Kwork * S := by ring
    have hWork := Nat.mul_le_mul_left 5 hSize
    rw [hWk] at hWork
    unfold prepLeafWindowTime
    rw [Nat.add_mul]
    omega
  have hLeaf (b : Fin (t + 1)) :
      commonPrepLeafTime W n D Kwork Ktime (layout.length b)
        (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) r b ≤
        commonPrepLeafCoefficient t Kwork Ktime r * S := by
    let d := truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar
    have hd : d ≤ L := (Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans (Nat.sub_le ..))).trans
      (pow_two_stage_le_log_succ hn)
    have hLen : layout.length b ≤ D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have hMain : 2 * (Ktime * layout.length b * L) ≤ (2 * Ktime) * S := by
      rw [show 2 * (Ktime * layout.length b * L) = (2 * Ktime) * (layout.length b * L) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hLen)
    have hCopyClose : d + 1 ≤ L + L := by omega
    have hCopy : 32 * (d + 1) * layout.length b ≤ 64 * S := calc
      _ ≤ 32 * (L + L) * D := Nat.mul_le_mul (Nat.mul_le_mul_left _ hCopyClose) hLen
      _ = _ := by unfold S; ring
    have hMetadata : prepLeafMetaTime b ≤ ∑ b : Fin (t + 1), prepLeafMetaTime b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have hMeta := hMetadata.trans (hOne _)
    have hBind := hOne (7 + (r + 1) + 1)
    have hConst := hOne 32
    have hAppend : 32 * (d + 1) * layout.length b + 32 ≤ 96 * S := by
      rw [show 96 * S = 64 * S + 32 * S by ring]
      exact Nat.add_le_add hCopy hConst
    have hParts := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hWindow hMeta) hBind)
      (Nat.add_le_add hMain hAppend)
    simpa only [commonPrepLeafCoefficient, commonPrepLeafTime, Nat.add_mul, d, L] using hParts
  have hSum :
      (∑ b, commonPrepLeafTime W n D Kwork Ktime (layout.length b)
        (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) r b) ≤
      ((t + 1) * commonPrepLeafCoefficient t Kwork Ktime r) * S := by
    calc
      _ ≤ ∑ _ : Fin (t + 1), commonPrepLeafCoefficient t Kwork Ktime r * S :=
        Finset.sum_le_sum fun b _ => hLeaf b
      _ = _ := by simp [Nat.mul_assoc]
  have hStart : prepStartTime n t + 3 ≤
      (25 + onlineLeafOffsetsTime (treeLeafOffsetLevels (0 : Fin (t + 1))) + 33) * S := by
    have hStartup := hStage.trans (Nat.mul_le_mul_left 25 hLS)
    have hOffset := hOne (onlineLeafOffsetsTime (treeLeafOffsetLevels (0 : Fin (t + 1))))
    have hConst := hOne 33
    unfold prepStartTime
    simp only [Nat.add_mul]
    omega
  unfold commonPrepTime commonPrepCoefficient
  rw [Nat.add_mul]
  exact (show _ from by omega :
    prepStartTime n t +
      (∑ b, commonPrepLeafTime W n D Kwork Ktime (layout.length b)
        (truncationBlocks (firstTreeStage n - treeParentLevel b * jStar) jStar) r b) + 2 + 1 ≤
    (25 + onlineLeafOffsetsTime (treeLeafOffsetLevels (0 : Fin (t + 1))) + 33) * S +
      (t + 1) * commonPrepLeafCoefficient t Kwork Ktime r * S)

private theorem common_prep_time_floor {n D K : ℕ} (hn : 2 ≤ n) :
    K * (D * (Nat.log 2 n + 1)) ≤ ⌊((2 * K : ℕ) : ℝ) * (D : ℝ) * Real.logb 2 n⌋₊ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hn'
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hL : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      simpa using Real.natLog_le_logb n 2
    linarith
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ (K : ℝ) * ((D : ℝ) * (2 * Real.logb 2 (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg D)) (Nat.cast_nonneg K)
    _ = _ := by ring

/-- Assemble a single common-table program from bounded leaf programs. The leaf code,
register allocation, time coefficient and address coefficient are fixed before the input size. -/
theorem tree_prep_programs_from_local {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (localPrep : LocalTreePrepPrograms ht hStar) : TreePrepProgramsFrom ht hStar := by
  obtain ⟨Kwork, Ktime, Kwidth, N, r, code, hLocal⟩ := localPrep
  let Kaddr := max Kwidth (Kwork + t + 5)
  let Kprep := commonPrepCoefficient t Kwork Ktime r
  refine ⟨((2 * Kprep : ℕ) : ℝ), (Kaddr : ℝ), CommonPrepRegs r, N,
    (commonPrepCode t jStar Kwork code).program (prepGlueBank r 5), ?_⟩
  intro n hN hn hJ
  let P := TREE n t jStar hn ht hStar hJ
  let D := P.dlen
  let L := treeLayout n t jStar hn ht hStar hJ
  let B := storedAddressBound n D (Kaddr : ℝ)
  have hnD : n ≤ D := prep_database_le_stock hn ht hStar hJ
  have hB : B = Kaddr * (n + D) := by
    unfold B
    rw [storedAddressBound, ← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]
  have hBS : (Kwork + t + 5) * (n + D) ≤ B := by
    rw [hB]
    exact Nat.mul_le_mul_right _ (le_max_right ..)
  have hLower : (n + D) + Kwork * (n + D) + (t + 4) ≤ B := by
    have hPos : 1 ≤ n + D := by omega
    have hExtra : t + 4 ≤ (t + 4) * (n + D) := Nat.le_mul_of_pos_right _ hPos
    have hExpand : (Kwork + t + 5) * (n + D) =
        (n + D) + Kwork * (n + D) + (t + 4) * (n + D) := by ring
    omega
  have hPrev : storedAddressBound n D (Kwidth : ℝ) ≤ B :=
    by
      rw [hB, storedAddressBound, ← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]
      exact Nat.mul_le_mul_right _ (le_max_left ..)
  have hKBound : Kwork ≤ B := calc
    _ ≤ Kwork * (n + D) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := by omega
  have positive_word {W : ℕ} (hW : n + B ≤ 2 ^ W) : 0 < W := by
    by_contra! he
    have heq : W = 0 := by omega
    simp [heq] at hW
    omega
  change RunsWithinAddressBound ((commonPrepCode t jStar Kwork code).program (prepGlueBank r 5))
    n B (fun W (db : Bits n) => [n] ++ pack W db) _ _
  apply RAddr.runsWithinAddressBound_of_execBounded (prepGlueBank r 5)
  · intro W hW db
    have hCount := length_pack_le (positive_word hW) db
    refine ⟨RAddr.fits_of_address_admission hW (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact RAddr.fits_of_address_admission hW (by omega)
    · exact pack_fits db ha
  · intro W hW db
    have hWpos := positive_word hW
    have hAbove : prepWindowBase W n D + Kwork * (n + D) < B := by
      have hDB := packed_word_count_le hWpos n
      have hStock := packed_word_count_le hWpos D
      unfold prepWindowBase prepOutputBase prepOutputHeader
      omega
    have hFits (u : ℕ) (hu : u ≤ B) : Fits W u := RAddr.fits_of_address_admission hW (by omega)
    have hPow : Fits W (2 ^ (firstTreeStage n + 1)) := by
      have h := Nat.log_lt_self 2 (by omega : n ≠ 0)
      have hBound : 2 ^ (firstTreeStage n + 1) ≤ 2 * n := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ ((pow_two_stage_le_log_succ hn).trans (by omega))
      exact hFits _ (by omega)
    obtain ⟨y, hy, hOut, hEnd⟩ :=
      common_prep_execBounded (B := B) hn ht hStar hJ db code hWpos (by omega)
        (hFits n (by omega)) hPow (hFits Kwork hKBound)
        (fun b => hFits _ (by have hb := b.isLt; omega))
        (hFits (n + D) (by omega)) hAbove
        (fun b => hLocal n hN hn hJ W (show n + storedAddressBound n D (Kwidth : ℝ) ≤ 2 ^ W by omega) b db)
    obtain ⟨steps, hSteps, he⟩ := hy
    have hTime := common_prep_time_le (jStar := jStar) (Kwork := Kwork) (Ktime := Ktime)
      (r := r) hn hWpos L hnD
    exact ⟨y, steps, he, ((Nat.succ_le_succ hSteps).trans hTime).trans
      (common_prep_time_floor (D := D) (K := Kprep) hn), hOut, hEnd⟩

end DesignPIR.Lib.RTreeTime
