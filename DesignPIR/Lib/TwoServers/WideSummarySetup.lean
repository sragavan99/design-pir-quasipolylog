import DesignPIR.Lib.TwoServers.SummaryPrepare
import DesignPIR.Lib.SummariesAlt.ModulusTable
import DesignPIR.Lib.TreeMain.BoundedCalls
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Set up the shared terminal summary producer in the wide server bank -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables

/-- Leave the candidate and the server iteration state in the lower bank. -/
def wideSummaryBank (i : Fin 90) : Fin 160 := ⟨64 + i.val, by have := i.isLt; omega⟩

theorem wideSummaryBank_inj : Function.Injective wideSummaryBank := by
  intro i j h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

/-- Output base is supplied in r29. The degree table starts after the stage-indexed portion of
its slot. The low registers retain the candidate geometry and the packed server layout. -/
def wideSummarySetupCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.copy 64 29)) <|
  .seq (.op (.copy 65 14)) <|
  .seq (.op (.const 66 (twoSummaryCount jStar))) <|
  .seq (.op (.const 67 (stageFieldDegree jStar))) <|
  .seq (.op (.copy 140 30)) <|
  .seq (.op (.copy 146 24)) <|
  .seq (.op (.copy 147 26)) <|
  .seq (.op (.copy 148 27)) <|
  .seq (.op (.const 149 3)) <|
  .seq (.op (.copy 150 11)) <|
  .seq (.op (.bin .mul 155 11 11)) <|
  .seq (.op (.bin .mul 155 155 11)) <|
  .seq (.op (.const 154 64)) <|
  .seq (.op (.bin .mul 155 154 155)) <|
  .seq (.op (.bin .shiftLeft 153 5 155)) <|
  .seq (.op (.bin .add 142 29 14)) <|
  .seq (.op (.bin .add 143 142 153)) <|
  .seq (.op (.bin .add 144 143 153)) <|
  .seq (.op (.bin .add 145 144 153)) <|
  .seq (.op (.bin .add 141 145 153)) <|
  .seq (.op (.bin .add 157 11 5)) <|
  .seq (.op (.bin .shiftLeft 151 5 157)) <|
  .seq (.op (.bin .sub 151 151 5)) <|
  .seq (.op (.bin .sub 152 11 5)) <|
  .seq (.op (.bin .mul 152 11 152)) <|
  .seq (.op (.const 154 2)) <|
  .seq (.op (.bin .div 152 152 154)) <|
  .seq (.op (.bin .add 152 152 5)) <|
  .seq (.op (.bin .add 32 141 157)) <|
  .seq (.op (.const 154 4)) (.op (.bin .mul 33 154 157))

private def setupSlot (J : ℕ) : ℕ := 2 ^ (64 * J ^ 3)

set_option maxHeartbeats 1800000 in
theorem wideSummarySetupCode_execBounded {W L J jStar : ℕ} {x : Data 160}
    (hJ : 1 ≤ J) (h5 : x.regs 5 = 1) (h11 : x.regs 11 = J)
    (h14 : x.regs 14 = truncationBlocks J jStar)
    (hcount : Fits W (twoSummaryCount jStar)) (hdegree : Fits W (stageFieldDegree jStar))
    (hwide : Fits W (2 ^ (J + 1))) (hcap : Fits W (J * (J - 1)))
    (hend : Fits W (x.regs 29 + truncationBlocks J jStar + 5 * setupSlot J))
    (hroom : J + 1 + stageFieldDegree J < setupSlot J) :
    let first := x.regs 29 + truncationBlocks J jStar
    let slot := setupSlot J
    ∃ y, ExecBounded W L (wideSummarySetupCode jStar) x y 31 ∧
      y.regs 64 = x.regs 29 ∧ y.regs 65 = truncationBlocks J jStar ∧
      y.regs 66 = twoSummaryCount jStar ∧ y.regs 67 = stageFieldDegree jStar ∧
      y.regs 140 = x.regs 30 ∧ y.regs 141 = first + 4 * slot ∧
      y.regs 142 = first ∧ y.regs 143 = first + slot ∧
      y.regs 144 = first + 2 * slot ∧ y.regs 145 = first + 3 * slot ∧
      y.regs 146 = x.regs 24 ∧ y.regs 147 = x.regs 26 ∧ y.regs 148 = x.regs 27 ∧
      y.regs 149 = 3 ∧ y.regs 150 = J ∧ y.regs 151 = lagrangeWidth J ∧
      y.regs 152 = lagrangeQueryCap J ∧ y.regs 157 = J + 1 ∧
      y.regs 32 = first + 4 * slot + (J + 1) ∧ y.regs 33 = stageFieldDegree J ∧
      y.mem = x.mem ∧ ∀ r : Fin 160, r.val < 32 → y.regs r = x.regs r := by
  let first := x.regs 29 + truncationBlocks J jStar
  let slot := setupSlot J
  change Fits W (first + 5 * slot) at hend
  have hslot : Fits W slot := hend.of_le (by omega)
  have h64 : Fits W 64 := hslot.of_le (by
    have hcube : 1 ≤ J ^ 3 := hJ.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hJ (show 1 ≤ 3 by decide))
    exact (show 64 ≤ 64 * J ^ 3 by omega).trans Nat.lt_two_pow_self.le)
  have hsmall (a : ℕ) (ha : a ≤ 64) : Fits W a := h64.of_le ha
  have hexp : Fits W (64 * J ^ 3) := hslot.of_le Nat.lt_two_pow_self.le
  have hcub : Fits W (J ^ 3) := hexp.of_le (by omega)
  have hsq : Fits W (J * J) := hcub.of_le (by
    rw [pow_succ, pow_two]
    exact Nat.le_mul_of_pos_right _ hJ)
  have hstage := hwide.of_le (Nat.lt_two_pow_self (n := J + 1)).le
  have hw : Fits W (lagrangeWidth J) := hwide.of_le (Nat.sub_le ..)
  have hcapSub : Fits W (J - 1) := hstage.of_le (by omega)
  have hcapDiv : Fits W (J * (J - 1) / 2) := hcap.of_le (Nat.div_le_self ..)
  have hsqLe : J ^ 2 ≤ J ^ 3 := Nat.pow_le_pow_right hJ (by decide)
  have hcubePos : 0 < J ^ 3 := pow_pos hJ 3
  have hprodLe : J * (J - 1) ≤ J ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left J (Nat.sub_le ..)
  have hcapInc : Fits W (J * (J - 1) / 2 + 1) :=
    hexp.of_le (by have := (Nat.div_le_self (J * (J - 1)) 2).trans (hprodLe.trans hsqLe); omega)
  have haddr (i : ℕ) (hi : i ≤ 5) : Fits W (first + i * slot) :=
    hend.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right slot hi) _)
  have h0 : Fits W first := by simpa using haddr 0 (by decide)
  have h1 : Fits W (first + slot) := by simpa using haddr 1 (by decide)
  have h2 := haddr 2 (by decide)
  have h3 := haddr 3 (by decide)
  have h4 := haddr 4 (by decide)
  have hdegTop : Fits W (stageFieldDegree J) := hslot.of_le (by omega)
  have hsrc : Fits W (first + 4 * slot + (J + 1)) := hend.of_le (by omega)
  have hsqCube : J * J * J = J ^ 3 := by ring
  have hs := Nat.shiftLeft_eq 1 (64 * J ^ 3)
  have hslotEq : 1 <<< (64 * J ^ 3) = slot := by simpa [slot, setupSlot] using hs
  have hwidthEq : 1 <<< (J + 1) = 2 ^ (J + 1) := by simp [Nat.shiftLeft_eq]
  have h2Eq : first + slot + slot = first + 2 * slot := by omega
  have h3Eq : first + 2 * slot + slot = first + 3 * slot := by omega
  have h4Eq : first + 3 * slot + slot = first + 4 * slot := by omega
  have hfirstEq : x.regs 29 + truncationBlocks J jStar = first := rfl
  have hLagEq : 2 ^ (J + 1) - 1 = lagrangeWidth J := rfl
  have hDegreeEq : 4 * (J + 1) = stageFieldDegree J := rfl
  have h1J : 1 ≤ J := hJ
  have h1W : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
  have h64Fit : Fits W 64 := h64
  have h2Fit := hsmall 2 (by decide)
  have h3Fit := hsmall 3 (by decide)
  have h4Fit := hsmall 4 (by decide)
  have he : ∃ y, ExecWithin W (wideSummarySetupCode jStar) x y 31 ∧
      y.regs 64 = x.regs 29 ∧ y.regs 65 = truncationBlocks J jStar ∧
      y.regs 66 = twoSummaryCount jStar ∧ y.regs 67 = stageFieldDegree jStar ∧
      y.regs 140 = x.regs 30 ∧ y.regs 141 = first + 4 * slot ∧
      y.regs 142 = first ∧ y.regs 143 = first + slot ∧
      y.regs 144 = first + 2 * slot ∧ y.regs 145 = first + 3 * slot ∧
      y.regs 146 = x.regs 24 ∧ y.regs 147 = x.regs 26 ∧ y.regs 148 = x.regs 27 ∧
      y.regs 149 = 3 ∧ y.regs 150 = J ∧ y.regs 151 = lagrangeWidth J ∧
      y.regs 152 = lagrangeQueryCap J ∧ y.regs 157 = J + 1 ∧
      y.regs 32 = first + 4 * slot + (J + 1) ∧ y.regs 33 = stageFieldDegree J ∧
      y.mem = x.mem ∧ ∀ r : Fin 160, r.val < 32 → y.regs r = x.regs r := by
    unfold wideSummarySetupCode
    wram_exec [h5, h11, h14, hcount, hdegree, h3Fit, hsq, hsqCube, hcub,
      h64Fit, hexp, hslotEq, hslot, hfirstEq, h0, h1, h2Eq, h2, h3Eq, h3, h4Eq, h4,
      hstage, hwidthEq, hwide, h1W, hLagEq, hw, h1J, hcapSub, hcap, h2Fit, hcapDiv,
      hcapInc, hsrc, h4Fit, hDegreeEq, hdegTop]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · change J * (J - 1) / 2 + 1 = lagrangeQueryCap J
      rw [lagrangeQueryCap, Nat.choose_two_right, Nat.add_comm 1]
    · intro r hr
      have hn (k : Fin 160) (hk : 32 ≤ k.val) : r ≠ k := by rintro rfl; omega
      simp [hn 32 (by decide), hn 33 (by decide), hn 64 (by decide), hn 65 (by decide),
        hn 66 (by decide), hn 67 (by decide), hn 140 (by decide), hn 141 (by decide),
        hn 142 (by decide), hn 143 (by decide), hn 144 (by decide), hn 145 (by decide),
        hn 146 (by decide), hn 147 (by decide), hn 148 (by decide), hn 149 (by decide),
        hn 150 (by decide), hn 151 (by decide), hn 152 (by decide), hn 153 (by decide),
        hn 154 (by decide), hn 155 (by decide), hn 157 (by decide)]
  obtain ⟨y, hy, hspec⟩ := he
  refine ⟨y, ExecBounded.of_execWithin_regOnly ?_ hy, hspec⟩
  simp [wideSummarySetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]

private def stackClearBank : Fin 5 → Fin 160 := ![145, 141, 5, 154, 155]

private def stackClearBody : Code Basis.standard 5 :=
  .seq (.op (.store 3 4)) (.op (.bin .add 3 3 2))

private def stackClearCode : Code Basis.standard 5 :=
  .seq (.op (.copy 3 0)) <|
    .seq (.op (.const 4 0)) (.loop (.lt 3 1) stackClearBody)

def wideSummaryStackClearCode : Code Basis.standard 160 := stackClearCode.rename stackClearBank

private theorem stackClearCode_execBounded {W L lo words : ℕ} {x : Data 5}
    (hf : Fits W (lo + words)) (hL : lo + words ≤ L)
    (hbase : x.regs 0 = lo) (hstop : x.regs 1 = lo + words) (hone : x.regs 2 = 1) :
    ∃ y, ExecBounded W L stackClearCode x y (4 * words + 4) ∧
      (∀ i < words, y.mem (lo + i) = 0) ∧ FrameWords x y lo words := by
  let init := (x.set 3 lo).set 4 0
  have hcopy : ExecBounded W L (.op (.copy 3 0) : Code Basis.standard 5) x (x.set 3 lo) 1 :=
    hbase ▸ ExecBounded.copy
  have hzero : ExecBounded W L (.op (.const 4 0) : Code Basis.standard 5) (x.set 3 lo) init 1 :=
    ExecBounded.const (Nat.two_pow_pos W)
  let P (cursor : ℕ) (z : Data 5) : Prop := z.regs 1 = lo + words ∧ z.regs 2 = 1 ∧
    z.regs 4 = 0 ∧ (∀ i < words, lo + i < cursor → z.mem (lo + i) = 0) ∧
    FrameWords x z lo words
  have hinit : P (init.regs 3) init :=
    ⟨hstop, hone, rfl, fun i hi hc => by change lo + i < lo at hc; omega, fun a ha => rfl⟩
  have hbody (z : Data 5) (hP : P (z.regs 3) z) (hlt : z.regs 3 < lo + words) :
      z.regs 3 ≥ lo → ∃ y, ExecBounded W L stackClearBody z y 2 ∧
        P (z.regs 3 + 1) y ∧ y.regs 3 = z.regs 3 + 1 := by
    intro hge
    obtain ⟨hz1, hz2, hz4, hzMem, hzFrame⟩ := hP
    let a := z.write (z.regs 3) 0
    let y := a.set 3 (z.regs 3 + 1)
    have hbelow : z.regs 3 < L := hlt.trans_le hL
    have hs : ExecBounded W L (.op (.store 3 4) : Code Basis.standard 5) z a 1 := by
      simpa only [hz4] using (ExecBounded.store (w := W) (a := 3) (s := 4) hbelow)
    have hadd : ExecBounded W L (.op (.bin .add 3 3 2) : Code Basis.standard 5) a y 1 := by
      have he : BinOp.add.eval (a.regs 3) (a.regs 2) = z.regs 3 + 1 := by
        change z.regs 3 + z.regs 2 = _
        rw [hz2]
      have hfit : Fits W (BinOp.add.eval (a.regs 3) (a.regs 2)) := he.symm ▸ hf.of_le (by omega)
      simpa only [y, he] using (ExecBounded.bin (d := 3) (i := 3) (j := 2) (f := .add) hfit)
    refine ⟨y, hs.seq hadd, ⟨hz1, hz2, hz4, ?_, ?_⟩, rfl⟩
    · intro i hi hc
      change Function.update z.mem (z.regs 3) 0 (lo + i) = 0
      by_cases he : lo + i = z.regs 3
      · rw [he, Function.update_self]
      · rw [Function.update_of_ne he]
        exact hzMem i hi (by omega)
    · intro p hp
      change Function.update z.mem (z.regs 3) 0 p = x.mem p
      rw [Function.update_of_ne (show p ≠ z.regs 3 by unfold OutsideWords at hp; omega)]
      exact hzFrame p hp
  let inv (i : ℕ) (z : Data 5) : Prop := P i z ∧ lo ≤ i
  have hstart : inv (init.regs 3) init := ⟨hinit, le_rfl⟩
  obtain ⟨y, hy, hyP, _⟩ := TreeMain.execBounded_loop_count (N := lo + words)
    (index := 3) (limit := 1) (body := stackClearBody) inv (fun _ h => h.1.1)
    (fun z hz hlt => by
      obtain ⟨y, hy, hY, hi⟩ := hbody z hz.1 hlt hz.2
      exact ⟨y, hy, ⟨hY, by omega⟩, hi⟩) (x := init)
    (show lo ≤ lo + words by omega) hstart
  refine ⟨y, (hcopy.seq (hzero.seq hy)).mono ?_, fun i hi => hyP.1.2.2.2.1 i hi (by omega), hyP.1.2.2.2.2⟩
  change 1 + (1 + ((lo + words - lo) * (2 + 2) + 2)) ≤ 4 * words + 4
  omega

set_option maxRecDepth 4096 in
/-- Clear only the interpreter stack. No precondition on the rest of memory is needed. -/
theorem wideSummaryStackClear_execBounded {W L lo words : ℕ} {x : Data 160}
    (hf : Fits W (lo + words)) (hL : lo + words ≤ L)
    (hbase : x.regs 145 = lo) (hstop : x.regs 141 = lo + words) (hone : x.regs 5 = 1) :
    ∃ y, ExecBounded W L wideSummaryStackClearCode x y (4 * words + 4) ∧
      (∀ i < words, y.mem (lo + i) = 0) ∧ FrameWords x y lo words ∧
      ∀ r : Fin 160, r.val < 154 → y.regs r = x.regs r := by
  obtain ⟨y, hy, ⟨hyZero, hyMem⟩, _⟩ := TreeMain.execBounded_rename_post
    (x := x) (by decide : Function.Injective stackClearBank)
    (stackClearCode_execBounded (x := x.comap stackClearBank) hf hL hbase hstop hone)
  have preserves : ∀ r : Fin 160, r.val < 154 → wideSummaryStackClearCode.Preserves r := by decide
  exact ⟨y, hy, hyZero, hyMem, fun r hr => hy.toExecWithin.regs_eq (preserves r hr)⟩

private def summaryDegreeBank : Fin 15 → Fin 160 :=
  ![32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]

private def summaryStageBank : Fin 9 → Fin 160 := ![32, 141, 157, 43, 44, 45, 46, 47, 48]

/-- Produce the two modulus views, then initialize the interpreter stack. -/
def wideSummaryMemoryCode : Code Basis.standard 160 :=
  .seq (modulusTableCode.rename summaryDegreeBank) <|
    .seq (stageModulusTableCode.rename summaryStageBank) wideSummaryStackClearCode

def wideSummaryMemoryTime (J : ℕ) : ℕ :=
  modulusTableTime (stageFieldDegree J) + (stageModulusTableTime (J + 1) + (4 * setupSlot J + 4))

set_option maxHeartbeats 1400000 in
theorem wideSummaryMemoryCode_execBounded {W L J first : ℕ} {x : Data 160}
    (hDegree : stageFieldDegree J < W) (hend : Fits W (first + 5 * setupSlot J))
    (hbelow : first + 5 * setupSlot J ≤ L)
    (hroom : J + 1 + stageFieldDegree J < setupSlot J)
    (h5 : x.regs 5 = 1) (h32 : x.regs 32 = first + 4 * setupSlot J + (J + 1))
    (h33 : x.regs 33 = stageFieldDegree J) (h141 : x.regs 141 = first + 4 * setupSlot J)
    (h145 : x.regs 145 = first + 3 * setupSlot J) (h157 : x.regs 157 = J + 1) :
    ∃ y, ExecBounded W L wideSummaryMemoryCode x y (wideSummaryMemoryTime J) ∧
      EntryModuliAt (first + 4 * setupSlot J) J y.mem ∧
      (∀ i < setupSlot J, y.mem (first + 3 * setupSlot J + i) = 0) ∧
      (∀ a < first, y.mem a = x.mem a) ∧ ∀ r : Fin 160, (r.val < 32 ∨ 64 ≤ r.val) → r.val < 154 → y.regs r = x.regs r := by
  let slot := setupSlot J
  let dst := first + 4 * slot
  let src := dst + (J + 1)
  let stk := first + 3 * slot
  have hSrcLt : src + stageFieldDegree J < first + 5 * slot := by dsimp [src, dst]; omega
  have hDstLe : dst + (J + 1) ≤ first + 5 * slot := by dsimp [dst]; omega
  obtain ⟨a, ha, ⟨haDegree, haMem, haSrc, _, _⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post (x := x) (by decide : Function.Injective summaryDegreeBank)
      (modulus_table_code_execBounded (L := L) (x := x.comap summaryDegreeBank) hDegree
        (hend.of_le hSrcLt.le) (hSrcLt.trans_le hbelow) h32 h33)
  have hDst : a.regs 141 = dst := (haFrame 141 (by decide)).trans h141
  have hCount : a.regs 157 = J + 1 := (haFrame 157 (by decide)).trans h157
  have hSep : DisjointWords dst (J + 1) (src + 1) (stageFieldDegree J) := Or.inl (by dsimp [src]; omega)
  obtain ⟨b, hb, ⟨hbMod, hbMem, _, hbDst, _⟩, hbFrame⟩ :=
    TreeMain.execBounded_rename_post (x := a) (by decide : Function.Injective summaryStageBank)
      (stage_modulus_table_code_execBounded (L := L) (x := a.comap summaryStageBank)
        (hend.of_le hSrcLt.le) (hSrcLt.trans_le hbelow) (hend.of_le hDstLe) (hDstLe.trans hbelow)
        hSep haSrc hDst hCount haDegree)
  have hStack : b.regs 145 = stk := (hbFrame 145 (by decide)).trans ((haFrame 145 (by decide)).trans h145)
  have hOne : b.regs 5 = 1 := (hbFrame 5 (by decide)).trans ((haFrame 5 (by decide)).trans h5)
  have hEq : stk + slot = dst := by dsimp [stk, dst]; omega
  obtain ⟨y, hy, hyZero, hyMem, hyRegs⟩ := wideSummaryStackClear_execBounded (L := L) (x := b)
    (hend.of_le (by rw [hEq]; dsimp [dst]; omega)) (by rw [hEq]; dsimp [dst]; omega)
    hStack (show b.regs 141 = stk + slot from hbDst.trans hEq.symm) hOne
  have hbKeep (r : Fin 160) (hr : r.val < 32 ∨ 64 ≤ r.val ∧ r.val < 154) : b.regs r = x.regs r := by
    have hA : ∀ j : Fin 15, 32 ≤ (summaryDegreeBank j).val ∧ (summaryDegreeBank j).val < 64 := by decide
    have hB : ∀ j : Fin 9, summaryStageBank j = 141 ∨ summaryStageBank j = 157 ∨
        32 ≤ (summaryStageBank j).val ∧ (summaryStageBank j).val < 64 := by decide
    have hAKeep : a.regs r = x.regs r := haFrame r (fun j hj => by
      have hJ := hA j
      rw [hj] at hJ
      rcases hr with hr | hr <;> omega)
    by_cases hR : r = 141
    · subst r
      exact (show b.regs 141 = dst from hbDst).trans h141.symm
    apply Eq.trans (hbFrame r ?_) hAKeep
    intro j hj
    rcases hB j with h | h | h
    · exact hR (hj.symm.trans h)
    · have hr' := congrArg (fun i : Fin 160 => i.val) (hj.symm.trans h)
      rcases hr with hr | hr <;> omega
    · rw [hj] at h
      rcases hr with hr | hr <;> omega
  refine ⟨y, ha.seq (hb.seq hy), ?_, hyZero, ?_, fun r hr hr154 => ?_⟩
  · intro j hj
    change y.mem (dst + j) = _
    rw [hyMem _ (Or.inr (by rw [hEq]; omega))]
    exact hbMod j hj
  · intro k hk
    have hBeforeDst : k < dst := by dsimp [dst]; omega
    have hBeforeSrc : k < src + 1 := by dsimp [src]; omega
    have hBeforeStack : k < stk := by dsimp [stk]; omega
    exact (hyMem k (Or.inl hBeforeStack)).trans
      ((hbMem k (Or.inl hBeforeDst)).trans (haMem k (Or.inl hBeforeSrc)))
  · exact (hyRegs r hr154).trans (hbKeep r (by omega))

end DesignPIR.Lib.TwoServers
