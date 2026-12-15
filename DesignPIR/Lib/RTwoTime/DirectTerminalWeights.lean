import DesignPIR.Lib.RTwoTime.DirectEntryGenerator
import DesignPIR.Lib.SummariesAlt.EntryLevels
import DesignPIR.Lib.TwoServers.WideTerminalWeights

/-! Terminal multipliers with a two-word root and one-word descendants. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RamKit RAddr Summaries SummariesAlt TwoServers

open private compactComplement_word_lt compactComplement_rank from DesignPIR.Lib.SummariesAlt.TerminalFunctional

private theorem compact_complement_low {W cl ch sl sh n : ℕ} (hc : Fits W cl) (hs : Fits W sl)
    (hn : n ≤ W) :
    compactComplement (twoWordValue W cl ch) (twoWordValue W sl sh) n =
      compactComplement cl sl n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := Nat.lt_of_succ_le hn
    simp only [compactComplement, twoWordValue_wordBit hc, twoWordValue_wordBit hs, ite_eq_left h,
      ih h.le]

private theorem compact_complement_split {W cl ch sl sh n : ℕ} (hc : Fits W cl) (hs : Fits W sl) :
    let a := compactComplement cl sl W
    let b := compactComplement ch sh n
    compactComplement (twoWordValue W cl ch) (twoWordValue W sl sh) (W + n) =
      (a.1 ||| (b.1 <<< a.2), a.2 + b.2) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, compactComplement, Nat.zero_shiftLeft, Nat.or_zero]
    exact compact_complement_low hc hs le_rfl
  | succ n ih =>
    dsimp only at ih ⊢
    have h : ¬ W + n < W := Nat.not_lt.mpr (Nat.le_add_right ..)
    have he : W + (n + 1) = (W + n) + 1 := (Nat.add_assoc ..).symm
    have hcBit := twoWordValue_wordBit (hi := ch) (i := W + n) hc
    have hsBit := twoWordValue_wordBit (hi := sh) (i := W + n) hs
    simp only [ite_eq_right h, Nat.add_sub_cancel_left] at hcBit hsBit
    rw [he]
    change (if wordBit (twoWordValue W cl ch) (W + n) = 0 then _ else _) = _
    rw [hcBit, hsBit, ih]
    by_cases hbit : wordBit ch n = 0
    · simp only [compactComplement, hbit, ite_true]
    · simp only [compactComplement, hbit, ite_false, Nat.shiftLeft_or_distrib,
        ← Nat.shiftLeft_add, Nat.or_assoc, Nat.add_comm]
      congr 1
      omega

private theorem compact_complement_join {W cl ch sl sh lo hi : ℕ}
    (hc : Fits W cl) (hs : Fits W sl) (hlo : lo ≤ W) (hcut : lo < W → hi = 0) :
    let a := compactComplement cl sl lo
    let b := compactComplement ch sh hi
    compactComplement (twoWordValue W cl ch) (twoWordValue W sl sh) (lo + hi) =
      (a.1 ||| (b.1 <<< a.2), a.2 + b.2) := by
  rcases lt_or_eq_of_le hlo with h | rfl
  · rw [hcut h]
    simpa only [Nat.add_zero, compactComplement, Nat.zero_shiftLeft, Nat.or_zero] using
      compact_complement_low (ch := ch) (sh := sh) hc hs hlo
  · exact compact_complement_split hc hs

/-- Compress the two halves independently and join the compact words. The first two
banks have the input layout of `compactComplementCode`. Register 3 receives the word
and register 4 receives the total compact length. -/
def wideCompactComplementCode : Code Basis.standard 20 :=
  .seq (compactComplementCode.rename (Fin.castAdd 10)) <|
  .seq (compactComplementCode.rename (Fin.natAdd 10)) <|
  .seq (.op (.bin .shiftLeft 13 13 4)) <|
  .seq (.op (.bin .or 3 3 13)) (.op (.bin .add 4 4 14))

theorem wide_compact_complement_exec {W : ℕ} (x : Data 20) (hW : 0 < W)
    (hlo : x.regs 0 ≤ W) (hhi : x.regs 10 ≤ W) (hcut : x.regs 0 < W → x.regs 10 = 0)
    (hcl : Fits W (x.regs 1)) (hch : Fits W (x.regs 11))
    (hsl : Fits W (x.regs 2)) (hsh : Fits W (x.regs 12))
    (hrank : (compactComplement (twoWordValue W (x.regs 1) (x.regs 11))
      (twoWordValue W (x.regs 2) (x.regs 12)) (x.regs 0 + x.regs 10)).2 ≤ W) :
    let value := compactComplement (twoWordValue W (x.regs 1) (x.regs 11))
      (twoWordValue W (x.regs 2) (x.regs 12)) (x.regs 0 + x.regs 10)
    ∃ y, ExecWithin W wideCompactComplementCode x y (13 * (x.regs 0 + x.regs 10) + 17) ∧
      y.regs 3 = value.1 ∧ y.regs 4 = value.2 ∧ y.mem = x.mem := by
  let loBank : Fin 10 → Fin 20 := Fin.castAdd 10
  let hiBank : Fin 10 → Fin 20 := Fin.natAdd 10
  let lo := compactComplement (x.regs 1) (x.regs 2) (x.regs 0)
  let hi := compactComplement (x.regs 11) (x.regs 12) (x.regs 10)
  have hJoin := compact_complement_join hcl hsl hlo hcut (ch := x.regs 11) (sh := x.regs 12)
  obtain ⟨a, ha, ⟨ha3, ha4, _, _, _, haMem⟩, haFrame⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 10 10)
      (compactComplementCode_exec hW (x.comap loBank) hlo (hlo.trans_lt Nat.lt_two_pow_self) hcl hsl)
  have ha10 : a.regs 10 = x.regs 10 := haFrame 10 (by decide)
  have ha11 : a.regs 11 = x.regs 11 := haFrame 11 (by decide)
  have ha12 : a.regs 12 = x.regs 12 := haFrame 12 (by decide)
  obtain ⟨b, hb, ⟨hb13, hb14, _, _, _, hbMem⟩, hbFrame⟩ :=
    ExecWithin.rename_post (Fin.natAdd_injective 10 10)
      (compactComplementCode_exec hW (a.comap hiBank)
        (ha10.symm ▸ hhi) (ha10.symm ▸ hhi.trans_lt Nat.lt_two_pow_self)
        (ha11.symm ▸ hch) (ha12.symm ▸ hsh))
  change a.regs 3 = lo.1 at ha3
  change a.regs 4 = lo.2 at ha4
  change b.regs 13 = (compactComplement (a.regs 11) (a.regs 12) (a.regs 10)).1 at hb13
  change b.regs 14 = (compactComplement (a.regs 11) (a.regs 12) (a.regs 10)).2 at hb14
  rw [ha10, ha11, ha12] at hb13 hb14
  have hb3 : b.regs 3 = lo.1 := (hbFrame 3 (by decide)).trans ha3
  have hb4 : b.regs 4 = lo.2 := (hbFrame 4 (by decide)).trans ha4
  have hTotal : lo.2 + hi.2 ≤ W := by simpa only [hJoin] using hrank
  have hShift : Fits W (hi.1 <<< lo.2) := by
    rw [Fits, Nat.shiftLeft_eq]
    calc
      _ < 2 ^ hi.2 * 2 ^ lo.2 := Nat.mul_lt_mul_of_pos_right (compactComplement_word_lt ..) (Nat.two_pow_pos _)
      _ = 2 ^ (lo.2 + hi.2) := by rw [pow_add, Nat.mul_comm]
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hTotal
  have hloRank : lo.2 ≤ W := by omega
  have hloFit : Fits W lo.1 := (compactComplement_word_lt ..).trans_le
    (Nat.pow_le_pow_right two_pos hloRank)
  have hOr : Fits W (lo.1 ||| (hi.1 <<< lo.2)) := Nat.or_lt_two_pow hloFit hShift
  have hSum : Fits W (lo.2 + hi.2) := hTotal.trans_lt Nat.lt_two_pow_self
  let y := ((b.set 13 (hi.1 <<< lo.2)).set 3 (lo.1 ||| (hi.1 <<< lo.2))).set 4 (lo.2 + hi.2)
  have hy : ExecWithin W
      (.seq (.op (.bin .shiftLeft 13 13 4)) (.seq (.op (.bin .or 3 3 13)) (.op (.bin .add 4 4 14))))
      b y 3 := by
    wram_exec [y, hb3, hb4, hb13, hb14, hShift, hOr, hSum]
  have haTime : ExecWithin W (compactComplementCode.rename loBank) x a (13 * x.regs 0 + 7) := ha
  have hbTime : ExecWithin W (compactComplementCode.rename hiBank) a b (13 * x.regs 10 + 7) := by
    simpa only [show (a.comap hiBank).regs 0 = x.regs 10 from ha10] using hb
  refine ⟨y, (haTime.seq (hbTime.seq hy)).mono (by omega), ?_, ?_, hbMem.trans haMem⟩
  · rw [hJoin]
    rfl
  · rw [hJoin]
    rfl

open DesignPIR.Lib.TreeMain

open private execBoundedExact_op_of_exec execBoundedExact_linearSeq execBounded_of_linear
  childInterpolationSetup ChildInterpolationInputs ChildInterpolationInputs.mk childOtherCount_succ
  activeInterpolationSetup ActiveInterpolationInputs ActiveInterpolationInputs.mk loweringOtherCount_succ
  from DesignPIR.Lib.SummariesAlt.TerminalFunctional

/-- The root can have two words of position coordinates. Field and scratch operands
still fit the physical word. -/
private structure RootArithmeticReady (W top base span : ℕ) (aux : Data 50) : Prop where
  logical : TerminalArithmeticReady (2 * W) top base span aux
  degree : stageFieldDegree top < W
  modAddress : Fits W (aux.regs 0 + stageFieldDegree top)
  writeAddress : Fits W (terminalScratchEnd aux)

private theorem root_arithmetic_frame {W top base span : ℕ} {a b : Data 50}
    (h : RootArithmeticReady W top base span a)
    (hregs : ∀ r : Fin 50, r.val < 4 ∨ r = 5 → b.regs r = a.regs r)
    (hmem : ∀ addr, addr < a.regs 1 ∨ terminalScratchEnd a ≤ addr → b.mem addr = a.mem addr) :
    RootArithmeticReady W top base span b := by
  refine ⟨terminalArithmeticReady_frame h.logical hregs hmem, h.degree, ?_, ?_⟩
  · rw [hregs 0 (by decide)]
    exact h.modAddress
  · unfold terminalScratchEnd
    rw [hregs 3 (by decide), hregs 5 (by decide)]
    exact h.writeAddress

private theorem root_arithmetic_child {W j base span child size : ℕ} {a : Data 50}
    (h : RootArithmeticReady W (j + 1) base span a)
    (hWidth : lagrangeWidth j ≤ W) (hBase : base ≤ child) (hEnd : child + size ≤ base + span) :
    TerminalArithmeticReady W j child size a := by
  have hLog := terminalArithmeticReady_mono (2 * W) (Nat.le_succ j) hBase hEnd h.logical
  have hDegree : stageFieldDegree j ≤ stageFieldDegree (j + 1) := by unfold stageFieldDegree; omega
  exact ⟨hDegree.trans_lt h.degree, hWidth, h.modAddress.of_le (Nat.add_le_add_left hDegree _),
    hLog.modWords, hLog.nodeSpace, hLog.weightSpace, h.writeAddress, hLog.modulusFrame,
    hLog.workspaceFrame, hLog.children, hLog.lowerings⟩

private theorem direct_childInterpolationSetup_exec_bounded {j W L basis point span : ℕ} (x : Data 64)
    (hstage : x.regs 8 = j) (hside : x.regs 10 ≤ 1)
    (hspan : 9 ≤ x.regs 1) (haddr : Fits W (x.regs 0 + x.regs 1))
    (hbasis : x.mem (x.regs 0 + 6) = basis)
    (hpoint : x.mem (x.regs 0 + 7 + x.regs 10) = point)
    (hready : RootArithmeticReady W (j + 1) (x.regs 0) span (x.comap terminalAuxBank))
    (hfrontier : x.regs 0 + x.regs 1 ≤ L)
    (hmodFrontier : x.regs 14 + stageFieldDegree (j + 1) < L) :
    ∃ y, ExecBounded W L childInterpolationSetup x y 22 ∧ ChildInterpolationInputs x y j basis point := by
  let dc := stageFieldDegree j
  let dp := stageFieldDegree (j + 1)
  have hdc : (j + 1) * 4 = dc := by simp [dc, stageFieldDegree, Nat.mul_comm]
  have hdp : dc + 4 = dp := by unfold dc dp stageFieldDegree; omega
  have hdcPos : 0 < dc := by unfold dc stageFieldDegree; omega
  have hdpPos : 0 < dp := by unfold dp stageFieldDegree; omega
  have hle : dc ≤ dp := by omega
  have hmodFit : Fits W (x.regs 14 + dp) := hready.modAddress
  have hcMod : x.mem (x.regs 14 + dc) = stageModulus j := hready.logical.modWords dc hdcPos hle
  have hpMod : x.mem (x.regs 14 + dp) = stageModulus (j + 1) := hready.logical.modWords dp hdpPos le_rfl
  have hbound : dp < W := hready.degree
  have hchildModFit : Fits W (x.regs 14 + dc) := hmodFit.of_le (by omega)
  have hdcFit : Fits W dc := hmodFit.of_le (by omega)
  have hdpFit : Fits W dp := hmodFit.of_le (by omega)
  have hdpMinusFit : Fits W (dp - 1) := hdpFit.of_le (by omega)
  have hjFit : Fits W (j + 1) := hdcFit.of_le (by unfold dc stageFieldDegree; omega)
  have hone : Fits W 1 := haddr.of_le (by omega)
  have hfour : Fits W 4 := haddr.of_le (by omega)
  have hsix : Fits W 6 := haddr.of_le (by omega)
  have hseven : Fits W 7 := haddr.of_le (by omega)
  have hbasisAddr : Fits W (x.regs 0 + 6) := haddr.of_le (by omega)
  have hpointAddr : Fits W (x.regs 0 + 7) := haddr.of_le (by omega)
  have hpointAddr' : Fits W (x.regs 0 + 7 + x.regs 10) := haddr.of_le (by omega)
  have hpow : Fits W (1 <<< j) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by unfold dp stageFieldDegree at hbound; omega)
  have hcountCap : childOtherCount j ≤ x.regs 19 := hready.logical.children j (by omega)
  have hscratchFit : Fits W (x.regs 17 + (x.regs 19 + 1)) := hready.writeAddress
  have hcountFit : Fits W (childOtherCount j) := hscratchFit.of_le (by omega)
  have hcountCalc : (1 <<< j) * (dp - 1) = childOtherCount j := by
    simp only [childOtherCount, Nat.shiftLeft_eq, one_mul, dp]
  let y := (((((((((((((((((((((x.set 25 1).set 26 4).set 27 6).set 28 7).set
    29 (j + 1)).set 24 dc).set 61 dp).set 30 (x.regs 14 + dc)).set 23 (stageModulus j)).set
    30 (x.regs 14 + dp)).set 60 (stageModulus (j + 1))).set 31 (1 <<< j)).set 32 (dp - 1)).set
    21 (childOtherCount j)).set 20 (x.regs 15)).set 22 (x.regs 16)).set 57 (x.regs 17)).set
    30 (x.regs 0 + 6)).set 62 basis).set 30 (x.regs 0 + 7)).set
    30 (x.regs 0 + 7 + x.regs 10)).set 56 point
  have hdpBound : x.regs 14 + dp < L := hmodFrontier
  have hdcBound : x.regs 14 + dc < L := by omega
  have hBasisBound : x.regs 0 + 6 < L := by omega
  have hPointBound : x.regs 0 + 7 + x.regs 10 < L := by omega
  have hy : ExecBounded W L childInterpolationSetup x y 22 := by
    unfold childInterpolationSetup
    refine execBounded_of_linear ?_ (Nat.le_refl _)
    iterate 21
      refine' execBoundedExact_linearSeq (y := _) ?_ ?_
      case refine'_2 =>
        refine execBoundedExact_op_of_exec ?_ ?_
        · wram_exec [y, hstage, hcMod, hpMod, hdc, hdp, hbasis, hpoint, hmodFit, hchildModFit, hdcFit,
            hdpFit, hdpMinusFit, hjFit, hone, hfour, hsix, hseven, hbasisAddr, hpointAddr, hpointAddr',
            hpow, hcountFit, hcountCalc, hdpBound, hdcBound, hBasisBound, hPointBound]
          rfl
        · first | exact True.intro | exact hdcBound | exact hdpBound | exact hBasisBound
    refine execBoundedExact_op_of_exec ?_ ?_
    · wram_exec [y, hstage, hcMod, hpMod, hdc, hdp, hbasis, hpoint, hmodFit, hchildModFit, hdcFit,
        hdpFit, hdpMinusFit, hjFit, hone, hfour, hsix, hseven, hbasisAddr, hpointAddr, hpointAddr',
        hpow, hcountFit, hcountCalc, hdpBound, hdcBound, hBasisBound, hPointBound]
    · exact hPointBound
  refine ⟨y, hy, ChildInterpolationInputs.mk ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro r hr
    have hn (s : Fin 64) (hs : 20 ≤ s.val) : r ≠ s := by
      intro h
      have hh := h ▸ hr
      omega
    simp only [y, Data.set_regs_of_ne (hn 25 (by decide)), Data.set_regs_of_ne (hn 26 (by decide)),
      Data.set_regs_of_ne (hn 27 (by decide)), Data.set_regs_of_ne (hn 28 (by decide)),
      Data.set_regs_of_ne (hn 29 (by decide)), Data.set_regs_of_ne (hn 24 (by decide)),
      Data.set_regs_of_ne (hn 61 (by decide)), Data.set_regs_of_ne (hn 30 (by decide)),
      Data.set_regs_of_ne (hn 23 (by decide)), Data.set_regs_of_ne (hn 60 (by decide)),
      Data.set_regs_of_ne (hn 31 (by decide)), Data.set_regs_of_ne (hn 32 (by decide)),
      Data.set_regs_of_ne (hn 21 (by decide)), Data.set_regs_of_ne (hn 20 (by decide)),
      Data.set_regs_of_ne (hn 22 (by decide)), Data.set_regs_of_ne (hn 57 (by decide)),
      Data.set_regs_of_ne (hn 62 (by decide)), Data.set_regs_of_ne (hn 56 (by decide))]
  all_goals simp [y, Data.set_regs, dc, dp]

private theorem direct_activeInterpolationSetup_exec_bounded {W L j k point span : ℕ} (x : Data 64) (hk : k < j)
    (hx8 : x.regs 8 = j) (hx9 : x.regs 9 = k)
    (hpoint : x.mem (x.regs 13 + 4) = point) (hpointAddr : Fits W (x.regs 13 + 4))
    (hready : RootArithmeticReady W (j + 1) (x.regs 0) span (x.comap terminalAuxBank))
    (hmodBound : x.regs 14 + stageFieldDegree (j + 1) < L) (hpointBound : x.regs 13 + 4 < L) :
    let m := scheduledLoweringDegree j k
    ∃ y, ExecBounded W L activeInterpolationSetup x y 24 ∧ ActiveInterpolationInputs x y j m point := by
  let n := j + 1
  let m := scheduledLoweringDegree j k
  let d := stageFieldDegree n
  have hd : (n + 1) * 4 = d := by simp [d, stageFieldDegree, Nat.mul_comm]
  have hdegree : d < W := hready.degree
  have hm : 0 < m := by unfold m scheduledLoweringDegree; omega
  have hmN : m ≤ 2 * n - 1 := by unfold m n scheduledLoweringDegree; omega
  have hmD : m ≤ d := by unfold d stageFieldDegree; omega
  have hmodFit : Fits W (x.regs 14 + d) := hready.modAddress
  have hsrcAddr : Fits W (x.regs 14 + m) := hmodFit.of_le (by omega)
  have hsrc : x.mem (x.regs 14 + m) = galoisModulus m := hready.logical.modWords m hm hmD
  have htarget : x.mem (x.regs 14 + d) = stageModulus n := hready.logical.modWords d (by unfold d stageFieldDegree; omega) le_rfl
  have hdFit : Fits W d := hmodFit.of_le (by omega)
  have hstepFit : Fits W m := hdFit.of_le hmD
  have hmPredFit : Fits W (m - 1) := hstepFit.of_le (by omega)
  have hnFit : Fits W n := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hnSuccFit : Fits W (n + 1) := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hn2Fit : Fits W (n * 2) := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hn2PredFit : Fits W (n * 2 - 1) := hn2Fit.of_le (Nat.sub_le ..)
  have hnCalc : n * 2 - 1 - k = m := by unfold m n scheduledLoweringDegree; omega
  have hone : Fits W 1 := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have htwo : Fits W 2 := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hfour : Fits W 4 := hdFit.of_le (by unfold d stageFieldDegree; omega)
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hpow : Fits W (1 <<< n) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by unfold d stageFieldDegree at hdegree; omega)
  have hpow1 : Fits W ((1 <<< n) + 1) := by
    rw [Nat.shiftLeft_eq, one_mul]
    apply lt_of_le_of_lt (show 2 ^ n + 1 ≤ 2 ^ (n + 1) by rw [pow_succ 2 n]; have := Nat.two_pow_pos n; omega)
    exact Nat.pow_lt_pow_right one_lt_two (by unfold d stageFieldDegree at hdegree; omega)
  have hcount : loweringOtherCount n m ≤ x.regs 19 := by
    have h := hready.logical.lowerings n le_rfl m hmN
    rw [← loweringOtherCount_succ, Nat.add_sub_cancel] at h
    exact h
  have hwrite : Fits W (x.regs 17 + (x.regs 19 + 1)) := hready.writeAddress
  have hcountFit : Fits W (loweringOtherCount n m) := hwrite.of_le (by omega)
  have hcountCalc : ((1 <<< n) + 1) * (m - 1) = loweringOtherCount n m := by
    simp only [loweringOtherCount, Nat.shiftLeft_eq, one_mul]
  let y := (((((((((((((((((((((((x.set 25 1).set 26 2).set 27 4).set 28 n).set
    29 (n * 2)).set 29 (n * 2 - 1)).set 61 m).set 29 (n + 1)).set
    24 d).set 30 (x.regs 14 + d)).set 23 (stageModulus n)).set 30 (x.regs 14 + m)).set
    60 (galoisModulus m)).set 31 (1 <<< n)).set 31 ((1 <<< n) + 1)).set 32 (m - 1)).set
    21 (loweringOtherCount n m)).set 20 (x.regs 15)).set 22 (x.regs 16)).set 57 (x.regs 17)).set
    30 (x.regs 13 + 4)).set 56 point).set 62 0).set 63 1
  have hdBound : x.regs 14 + d < L := hmodBound
  have hmBound : x.regs 14 + m < L := by omega
  have hy : ExecBounded W L activeInterpolationSetup x y 24 := by
    unfold activeInterpolationSetup
    refine execBounded_of_linear ?_ (Nat.le_refl _)
    iterate 23
      refine' execBoundedExact_linearSeq (y := _) ?_ ?_
      case refine'_2 =>
        refine execBoundedExact_op_of_exec ?_ ?_
        · wram_exec [y, n, hx8, hx9, hnCalc, hd, hcountCalc, hsrc, htarget, hpoint, hmodFit, hsrcAddr,
            hdFit, hstepFit, hmPredFit, hnFit, hnSuccFit, hn2Fit, hn2PredFit, hone, htwo, hfour, hzero,
            hpow, hpow1, hcountFit, hpointAddr, hdBound, hmBound, hpointBound]
          rfl
        · first | exact True.intro | exact hdBound | exact hmBound | exact hpointBound
    refine execBoundedExact_op_of_exec ?_ ?_
    · wram_exec [y, n, hx8, hx9, hnCalc, hd, hcountCalc, hsrc, htarget, hpoint, hmodFit, hsrcAddr,
        hdFit, hstepFit, hmPredFit, hnFit, hnSuccFit, hn2Fit, hn2PredFit, hone, htwo, hfour, hzero,
        hpow, hpow1, hcountFit, hpointAddr, hdBound, hmBound, hpointBound]
    · exact True.intro
  refine ⟨y, hy, ActiveInterpolationInputs.mk ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro r hr
    have hn (s : Fin 64) (hs : 20 ≤ s.val) : r ≠ s := by
      intro h
      have hh := h ▸ hr
      omega
    simp only [y, Data.set_regs_of_ne (hn 25 (by decide)), Data.set_regs_of_ne (hn 26 (by decide)),
      Data.set_regs_of_ne (hn 27 (by decide)), Data.set_regs_of_ne (hn 28 (by decide)),
      Data.set_regs_of_ne (hn 29 (by decide)), Data.set_regs_of_ne (hn 61 (by decide)),
      Data.set_regs_of_ne (hn 24 (by decide)), Data.set_regs_of_ne (hn 30 (by decide)),
      Data.set_regs_of_ne (hn 23 (by decide)), Data.set_regs_of_ne (hn 60 (by decide)),
      Data.set_regs_of_ne (hn 31 (by decide)), Data.set_regs_of_ne (hn 32 (by decide)),
      Data.set_regs_of_ne (hn 21 (by decide)), Data.set_regs_of_ne (hn 20 (by decide)),
      Data.set_regs_of_ne (hn 22 (by decide)), Data.set_regs_of_ne (hn 57 (by decide)),
      Data.set_regs_of_ne (hn 56 (by decide)), Data.set_regs_of_ne (hn 62 (by decide)),
      Data.set_regs_of_ne (hn 63 (by decide))]
  all_goals simp [y, Data.set_regs, n, d, m]

open private loweringPowerRegisters loweringPowerRegisters_exec loweringHornerBank
  loweringHornerBank_injective compactComplement_value evalWordFrom_galois
  from DesignPIR.Lib.SummariesAlt.TerminalFunctional

private def directCompressBank : Fin 20 → Fin 38 :=
  ![0, 1, 2, 10, 11, 12, 13, 14, 16, 17, 32, 33, 34, 35, 36, 18, 19, 20, 21, 22]

private theorem directCompressBank_inj : directCompressBank.Injective := by decide

private def directPowerBank : Fin 32 → Fin 38 := Fin.castAdd 6

private def directHornerBank : Fin 16 → Fin 38 := directPowerBank ∘ loweringHornerBank

private theorem directHornerBank_inj : directHornerBank.Injective :=
  (Fin.castAdd_injective ..).comp loweringHornerBank_injective

private def directLoweringPowerCode : Code Basis.standard 38 :=
  .seq (wideCompactComplementCode.rename directCompressBank) <|
  .seq (loweringPowerRegisters.rename directPowerBank) (powerBasisCode.rename directHornerBank)

private theorem directLoweringPowerCode_exec {j W n : ℕ} (x : Data 38)
    (current subset : Finset (Fin n)) (hm : 0 < current.card)
    (hW : stageFieldDegree j < W) (hmW : current.card < W) (hnW : n ≤ 2 * W)
    (point : StageField j)
    (hx0 : x.regs 0 = min W n)
    (hx1 : x.regs 1 = finsetPositionMask current % 2 ^ W)
    (hx2 : x.regs 2 = finsetPositionMask subset % 2 ^ W)
    (hx3 : x.regs 3 = current.card)
    (hx4 : x.regs 4 = galoisModulus current.card) (hx5 : x.regs 5 = stageWord j point)
    (hx6 : x.regs 6 = stageModulus j) (hx7 : x.regs 7 = stageFieldDegree j) (hx8 : x.regs 8 = j)
    (hx32 : x.regs 32 = n - W) (hx33 : x.regs 33 = finsetPositionMask current / 2 ^ W)
    (hx34 : x.regs 34 = finsetPositionMask subset / 2 ^ W) :
    let α : GaloisField 2 current.card :=
      ∑ p : current, if p.val ∈ subset then 0 else loweringBasis current hm p
    ∃ y, ExecWithin W directLoweringPowerCode x y (loweringPowerValueBudget j current.card n + 10) ∧
      y.regs 9 = stageWord j (evaluatePowerBasis (galoisBasis current.card hm) point
        (α ^ (2 ^ current.card - 1 - 2 ^ j))) ∧ y.mem = x.mem := by
  classical
  let m := current.card
  let c := finsetPositionMask current
  let s := finsetPositionMask subset
  let compact := (compactComplement c s n).1
  let θ := loweringGenerator current
  have hw : 0 < W := by omega
  have hsum : min W n + (n - W) = n := by omega
  have hRank : (compactComplement c s n).2 = current.card := by
    rw [compactComplement_rank]
    exact depositMask_count_finset current (finsetPositionMask_bit current)
  have hhi {v : ℕ} (hv : v < 2 ^ n) : Fits W (v / 2 ^ W) := by
    rw [Fits, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    exact hv.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  let a₀ := x.comap directCompressBank
  have hValue : compactComplement (twoWordValue W (a₀.regs 1) (a₀.regs 11))
      (twoWordValue W (a₀.regs 2) (a₀.regs 12)) (a₀.regs 0 + a₀.regs 10) =
        compactComplement c s n := by
    change compactComplement (twoWordValue W (x.regs 1) (x.regs 33))
      (twoWordValue W (x.regs 2) (x.regs 34)) (x.regs 0 + x.regs 32) = _
    rw [hx1, hx2, hx33, hx34, twoWordValue_split, twoWordValue_split, hx0, hx32, hsum]
  have hLen : a₀.regs 0 + a₀.regs 10 = n := by
    change x.regs 0 + x.regs 32 = _
    rwa [hx0, hx32]
  obtain ⟨a, ha, ⟨ha10, _, haMem⟩, haFrame⟩ :=
    ExecWithin.rename_post directCompressBank_inj
      (wide_compact_complement_exec a₀ hw
        (by change x.regs 0 ≤ W; rw [hx0]; exact min_le_left ..)
        (by change x.regs 32 ≤ W; rw [hx32]; omega)
        (by change x.regs 0 < W → x.regs 32 = 0; rw [hx0, hx32]; omega)
        (hx1.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (hx33.symm ▸ hhi (finsetPositionMask_fits current))
        (hx2.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (hx34.symm ▸ hhi (finsetPositionMask_fits subset))
        (by rw [hValue, hRank]; exact hmW.le))
  change a.regs 10 = _ at ha10
  rw [hValue] at ha10
  change a.regs 10 = compact at ha10
  have haCost : ExecWithin W (wideCompactComplementCode.rename directCompressBank) x a (13 * n + 17) := by
    rwa [hLen] at ha
  have ha3 : a.regs 3 = m := (haFrame 3 (by decide)).trans hx3
  have ha4 : a.regs 4 = galoisModulus m := (haFrame 4 (by decide)).trans hx4
  have ha8 : a.regs 8 = j := (haFrame 8 (by decide)).trans hx8
  have hcompact : a.regs 10 < 2 ^ m := by
    rw [ha10]
    change (compactComplement c s n).1 < 2 ^ m
    simpa only [hRank] using (compactComplement_word_lt c s n)
  obtain ⟨b, hb, ⟨hb15, hbVal, hb3, hb5, hb6, hb7, hbMem⟩, _⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 32 6)
      (loweringPowerRegisters_exec θ hm hmW (by unfold stageFieldDegree at hW; omega)
        (a.comap directPowerBank) ha3 ha8 hcompact
        (ha4.symm ▸ le_galois_modulus m hm) (ha4.symm ▸ galois_modulus_lt m)
        (ha4.symm ▸ polynomial_word_value_galois_modulus m hm))
  have hbPoint : (b.comap directHornerBank).regs 2 = stageWord j point :=
    hb5.trans ((haFrame 5 (by decide)).trans hx5)
  have hbMod : (b.comap directHornerBank).regs 3 = stageModulus j :=
    hb6.trans ((haFrame 6 (by decide)).trans hx6)
  have hbDegree : (b.comap directHornerBank).regs 4 = stageFieldDegree j :=
    hb7.trans ((haFrame 7 (by decide)).trans hx7)
  have hbCount : (b.comap directHornerBank).regs 5 = m := hb3
  have hbFits : Fits W ((b.comap directHornerBank).regs 1) :=
    hb15.trans_le (Nat.pow_le_pow_right two_pos hmW.le)
  obtain ⟨y, hy, ⟨hy9, _, _, _, _, _, hyMem⟩, _⟩ :=
    ExecWithin.rename_post directHornerBank_inj
      (powerBasisCode_exec hW (b.comap directHornerBank) point hbPoint hbMod hbDegree hbFits
        (hbCount.symm ▸ hmW.trans Nat.lt_two_pow_self))
  rw [hbCount] at hy hy9
  change polynomialWordValue θ (b.regs 15) =
    polynomialWordValue θ (a.regs 10) ^ (2 ^ m - 1 - 2 ^ j) at hbVal
  rw [ha10] at hbVal
  refine ⟨y, (haCost.seq (hb.seq hy)).mono ?_, ?_, hyMem.trans (hbMem.trans haMem)⟩
  · simp only [loweringPowerValueBudget, m]
    omega
  · have hyWord : y.regs 9 = stageWord j (evalWordFrom (b.regs 15) point 0 current.card) := hy9
    change b.regs 15 < 2 ^ current.card at hb15
    rw [hyWord, evalWordFrom_galois hm hb15 point]
    change stageWord j (evaluatePowerBasis (galoisBasis current.card hm) point
      (polynomialWordValue θ (b.regs 15))) = _
    rw [hbVal, compactComplement_value current subset hm]

private def directEvaluationSetup : Code Basis.standard 64 :=
  .seq (.op (.copy 62 23)) <|
  .seq (.op (.copy 63 24)) <|
  .seq (.op (.const 25 1)) <|
  .seq (.op (.bin .add 28 8 25)) <|
  .seq (.op (.bin .add 29 28 25)) <|
  .seq (.op (.bin .shiftLeft 20 25 29)) <|
  .seq (.op (.bin .sub 20 20 25)) <|
  .seq (.op (.width 52)) <|
  .seq (.op (.bin .sub 52 20 52)) <|
  .seq (.op (.bin .sub 20 20 52)) <|
  .seq (.op (.bin .add 30 13 25)) <|
  .seq (.op (.load 21 30)) <|
  .seq (.op (.const 31 3)) <|
  .seq (.op (.bin .add 30 13 31)) <|
  .seq (.op (.load 22 30)) <|
  .seq (.op (.bin .mul 30 9 31)) <|
  .seq (.op (.const 31 2)) <|
  .seq (.op (.bin .add 30 30 31)) <|
  .seq (.op (.bin .add 31 0 1)) <|
  .seq (.op (.bin .add 30 31 30)) <|
  .seq (.op (.load 53 30)) <|
  .seq (.op (.const 31 2)) <|
  .seq (.op (.bin .add 30 30 31)) <|
  .seq (.op (.load 54 30)) <|
  .seq (.op (.copy 23 61)) <|
  .seq (.op (.copy 24 60)) <|
  .seq (.op (.copy 25 56)) <|
  .seq (.op (.copy 26 62)) (.op (.copy 27 63))

private def directEvaluationBank (r : Fin 38) : Fin 64 := ⟨20 + r.val, by omega⟩

private theorem directEvaluationBank_inj : directEvaluationBank.Injective := by
  intro a b h
  have h' : 20 + a.val = 20 + b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem directEvaluationBank_frame (r : Fin 64) (h : r.val < 20 ∨ 58 ≤ r.val) :
    ∀ i, directEvaluationBank i ≠ r := by
  intro i he
  have h' : 20 + i.val = r.val := congrArg Fin.val he
  have := i.isLt
  omega

private structure DirectEvaluationInputs (W j m current subset currentHi subsetHi : ℕ)
    (x y : Data 64) : Prop where
  regs : ∀ r : Fin 64, r.val < 20 ∨ r = 59 → y.regs r = x.regs r
  memory : y.mem = x.mem
  lowWidth : y.regs 20 = min W (lagrangeWidth (j + 1))
  highWidth : y.regs 52 = lagrangeWidth (j + 1) - W
  currentMask : y.regs 21 = current
  subsetMask : y.regs 22 = subset
  currentHigh : y.regs 53 = currentHi
  subsetHigh : y.regs 54 = subsetHi
  sourceDeg : y.regs 23 = m
  sourceMod : y.regs 24 = x.regs 60
  pointWord : y.regs 25 = x.regs 56
  targetMod : y.regs 26 = x.regs 23
  targetDeg : y.regs 27 = x.regs 24
  targetStage : y.regs 28 = j + 1
  savedMod : y.regs 62 = x.regs 23
  savedDeg : y.regs 63 = x.regs 24

set_option maxHeartbeats 1100000 in
private theorem directEvaluationSetup_exec {W L j m current subset currentHi subsetHi : ℕ} (x : Data 64)
    (hW : stageFieldDegree (j + 1) < W) (hx8 : x.regs 8 = j) (hx61 : x.regs 61 = m)
    (hcurrent : x.mem (x.regs 13 + 1) = current)
    (hsubset : x.mem (x.regs 13 + 3) = subset)
    (hcurrentHi : x.mem (x.regs 0 + x.regs 1 + (2 + 3 * x.regs 9)) = currentHi)
    (hsubsetHi : x.mem (x.regs 0 + x.regs 1 + (2 + 3 * x.regs 9) + 2) = subsetHi)
    (haddr : Fits W (x.regs 13 + 3)) (hbound : x.regs 13 + 3 < L)
    (haddrHi : Fits W (x.regs 0 + x.regs 1 + (2 + 3 * x.regs 9) + 2))
    (hboundHi : x.regs 0 + x.regs 1 + (2 + 3 * x.regs 9) + 2 < L) :
    ∃ y, ExecBounded W L directEvaluationSetup x y 29 ∧
      DirectEvaluationInputs W j m current subset currentHi subsetHi x y := by
  let n := j + 1
  let wd := lagrangeWidth n
  let hi := wd - W
  let lo := min W wd
  let off := 2 + 3 * x.regs 9
  let src := x.regs 0 + x.regs 1
  have hn : n + 1 < W := by unfold n stageFieldDegree at *; omega
  have hnFit : Fits W n := (show n < W by omega).trans Nat.lt_two_pow_self
  have hnSuccFit : Fits W (n + 1) := hn.trans Nat.lt_two_pow_self
  have hOne : Fits W 1 := haddr.of_le (by omega)
  have hTwo : Fits W 2 := haddr.of_le (by omega)
  have hThree : Fits W 3 := haddr.of_le (by omega)
  have hLeft : Fits W (x.regs 13 + 1) := haddr.of_le (by omega)
  have hpow : Fits W (1 <<< (n + 1)) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two hn
  have hwidth : (1 <<< (n + 1)) - 1 = wd := by simp [wd, lagrangeWidth, Nat.shiftLeft_eq]
  have hwd : Fits W wd := hwidth ▸ hpow.of_le (Nat.sub_le ..)
  have hhi : Fits W hi := hwd.of_le (Nat.sub_le ..)
  have hlo : Fits W lo := hwd.of_le (min_le_right ..)
  have hlow : wd - hi = lo := by dsimp only [hi, lo]; omega
  have h31 : Fits W (3 * x.regs 9) := haddrHi.of_le (by omega)
  have hoff : Fits W off := haddrHi.of_le (by omega)
  have hsrc : Fits W src := haddrHi.of_le (by omega)
  have hsrcOff : Fits W (src + off) := haddrHi.of_le (by omega)
  have hLeftBound : x.regs 13 + 1 < L := by omega
  have hHighBound : src + off < L := by omega
  let y := ((((((((((((((((((((((((((((x.set 62 (x.regs 23)).set 63 (x.regs 24)).set 25 1).set 28 n).set
    29 (n + 1)).set 20 (1 <<< (n + 1))).set 20 wd).set 52 W).set 52 hi).set 20 lo).set
    30 (x.regs 13 + 1)).set 21 current).set 31 3).set 30 (x.regs 13 + 3)).set 22 subset).set
    30 (3 * x.regs 9)).set 31 2).set 30 off).set 31 src).set 30 (src + off)).set 53 currentHi).set
    31 2).set 30 (src + off + 2)).set 54 subsetHi).set
    23 m).set 24 (x.regs 60)).set 25 (x.regs 56)).set 26 (x.regs 23)).set 27 (x.regs 24)
  have hy : ExecBounded W L directEvaluationSetup x y 29 := by
    unfold directEvaluationSetup
    refine execBounded_of_linear ?_ (Nat.le_refl _)
    iterate 28
      refine' execBoundedExact_linearSeq (y := _) ?_ ?_
      case refine'_2 =>
        refine execBoundedExact_op_of_exec ?_ ?_
        · wram_exec [y, n, wd, off, src, hi, hx8, hx61, hcurrent, hsubset, hcurrentHi, hsubsetHi,
            hnFit, hnSuccFit, hOne, hTwo, hThree, hLeft, haddr, hpow, hwidth, hwd, hhi, hlo, hlow,
            h31, hoff, hsrc, hsrcOff, haddrHi]
          rfl
        · first
          | exact True.intro
          | exact hLeftBound
          | exact hbound
          | simp only [Op.BoundedAccess, Data.set_regs_self]
            dsimp [src, off] at hHighBound
            omega
    refine execBoundedExact_op_of_exec ?_ ?_
    · wram_exec [y, hx61]
      rw [Nat.mul_comm (x.regs 9) 3]
      have hOff : 3 * x.regs 9 + 2 = 2 + 3 * x.regs 9 := Nat.add_comm ..
      simp only [y, src, off, n, wd, hi, hOff, hcurrentHi, hsubsetHi]
    · exact True.intro
  refine ⟨y, hy, ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    have hn (s : Fin 64) (hs : 20 ≤ s.val) (hn : s ≠ 59) : r ≠ s := by
      intro he
      subst r
      exact hr.elim (by omega) hn
    simp only [y, Data.set_regs_of_ne (hn 62 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 63 (by decide) (by decide)), Data.set_regs_of_ne (hn 25 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 28 (by decide) (by decide)), Data.set_regs_of_ne (hn 29 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 20 (by decide) (by decide)), Data.set_regs_of_ne (hn 30 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 21 (by decide) (by decide)), Data.set_regs_of_ne (hn 31 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 22 (by decide) (by decide)), Data.set_regs_of_ne (hn 23 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 24 (by decide) (by decide)), Data.set_regs_of_ne (hn 26 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 27 (by decide) (by decide)), Data.set_regs_of_ne (hn 52 (by decide) (by decide)),
      Data.set_regs_of_ne (hn 53 (by decide) (by decide)), Data.set_regs_of_ne (hn 54 (by decide) (by decide))]
  all_goals simp [y, Data.set_regs, n, lo, hi, wd]


open private activeInterpolationSetup activeLoweringFinish activeLoweringFinish_exec
  loweringFactor_active_data loweringOtherCount_fits_field loweringProjection_eq_coord
  interpolationWeight_congr_nodes childInterpolationBank childInterpolationBank_injective
  childInterpolationBank_outside canonicalInterpolationBudget_mono loweringPowerValueBudget_mono
  stageWeightKept_active stageWeightKept_of_terminalInputRegister
  from DesignPIR.Lib.SummariesAlt.TerminalFunctional

private def directActiveLoweringCode : Code Basis.standard 64 :=
  .seq activeInterpolationSetup <|
  .seq (canonicalInterpolationCode.rename childInterpolationBank) <|
  .seq directEvaluationSetup <|
  .seq (directLoweringPowerCode.rename directEvaluationBank) activeLoweringFinish

private def directActiveLoweringBudget (j : ℕ) : ℕ := activeLoweringBudget j + 22

private theorem rootReady_of_scratchFrame {W j base span : ℕ} {a b : Data 64}
    (h : RootArithmeticReady W j base span (a.comap terminalAuxBank))
    (hf : TerminalScratchFrame a b) :
    RootArithmeticReady W j base span (b.comap terminalAuxBank) :=
  root_arithmetic_frame h
    (fun r hr => hf.registers _ (by
      rcases hr with hr | rfl
      · exact Or.inl ⟨by have := r.isLt; simp [terminalAuxBank], by simpa [terminalAuxBank] using Nat.add_lt_add_left hr 14⟩
      · exact Or.inr rfl))
    (fun _ haddr => hf.memory _ haddr)

set_option maxHeartbeats 1300000 in
private theorem directActiveLoweringCode_execBounded {W L j : ℕ}
    (stage : TruncationStage j) (β : Fin stage.expansion.count) (k : Fin j)
    (acc : StageField (j + 1)) (x : Data 64)
    (hValid : stage.expansionTrace.Valid) (hUses : stage.expansionTrace.UsesNodes canonicalNodeChoice)
    (letRow : DecodedLowering := decodedLoweringOfTrace (stage.expansionTrace.label β).val k)
    (hRow : letRow = decodedLoweringOfTrace (stage.expansionTrace.label β).val k)
    (hActive : letRow.keep = false) (hx8 : x.regs 8 = j) (hx9 : x.regs 9 = k.val)
    (hxCursor : x.regs 13 = x.regs 0 + 9 + 5 * k.val)
    (hxAcc : x.regs 18 = stageWord (j + 1) acc) (hSpan : 9 + 5 * j ≤ x.regs 1)
    (hAddr : Fits W (x.regs 0 + (x.regs 1 + (2 + 3 * j))))
    (hBound : x.regs 0 + (x.regs 1 + (2 + 3 * j)) ≤ L)
    (hWords : HasWorkspaceWords x.mem (x.regs 13) (letRow.words.map (· % 2 ^ W)))
    (hHighCurrent : x.mem (x.regs 0 + x.regs 1 + (2 + 3 * k.val)) = letRow.current / 2 ^ W)
    (hHighSubset : x.mem (x.regs 0 + x.regs 1 + (2 + 3 * k.val) + 2) = letRow.subset / 2 ^ W)
    (hReady : RootArithmeticReady W (j + 1) (x.regs 0) (x.regs 1 + (2 + 3 * j))
      (x.comap terminalAuxBank))
    (hFrontier : TerminalArithmeticFrontier L (j + 1) (x.comap terminalAuxBank)) :
    ∃ y, ExecBounded W L directActiveLoweringCode x y (directActiveLoweringBudget j) ∧
      y.regs 18 = stageWord (j + 1) (acc * stageLoweringFactor stage β k) ∧
      (∀ r : Fin 64, r.val < 18 ∨ r = 19 → y.regs r = x.regs r) ∧
      TerminalScratchFrame x y := by
  classical
  subst letRow
  obtain ⟨subset, node, hChoice⟩ := loweringFactor_active_data stage β k hActive
  let trace := (stage.expansionTrace.label β).val
  let current := trace.current k.castSucc
  let m := current.card
  let M := loweringOtherCount (j + 1) m
  have hTrace : trace.choice k = some (subset, node) := hChoice
  have hStep := (stage.expansionTrace.label β).property.2.2 k
  simp only [hChoice] at hStep
  obtain ⟨hmEq, hproper, hsubset⟩ := hStep
  have hm : 0 < m := by unfold m; rw [hmEq]; have := k.isLt; omega
  have hmMax : m ≤ 2 * (j + 1) - 1 := by unfold m; rw [hmEq]; omega
  have hmDegree : m < stageFieldDegree (j + 1) := by unfold stageFieldDegree; omega
  have hmW : m < W := hmDegree.trans hReady.degree
  have hnodeSet : (stage.expansionTrace.lowerings k).nodes = initialNodes (j + 1) (M + 1) := by
    unfold M
    rw [loweringOtherCount_succ, show m = 2 * (j + 1) - 1 - k.val from hmEq]
    exact hUses k
  let point : initialNodes (j + 1) (M + 1) := ⟨node.val, hnodeSet ▸ node.property⟩
  have hpointFit : Fits W (stageWord (j + 1) point) := (stage_word_lt _ _).trans_le
    (Nat.pow_le_pow_right two_pos hReady.degree.le)
  have hpointWord : x.mem (x.regs 13 + 4) = stageWord (j + 1) point := by
    simpa [decodedLoweringOfTrace, hChoice, DecodedLowering.words, point, nodeIndex,
      Nat.mod_eq_of_lt hpointFit] using hWords 4 (by rw [List.length_map, DecodedLowering.length_words]; decide)
  have hcurrentWord : x.mem (x.regs 13 + 1) = finsetPositionMask current % 2 ^ W := by
    simpa [decodedLoweringOfTrace, hChoice, DecodedLowering.words, current, trace] using
      hWords 1 (by rw [List.length_map, DecodedLowering.length_words]; decide)
  have hsubsetWord : x.mem (x.regs 13 + 3) = finsetPositionMask subset % 2 ^ W := by
    simpa [decodedLoweringOfTrace, hChoice, DecodedLowering.words] using
      hWords 3 (by rw [List.length_map, DecodedLowering.length_words]; decide)
  rw [decodedLoweringOfTrace, hChoice] at hHighCurrent hHighSubset
  have hpointAddr : Fits W (x.regs 13 + 4) := hAddr.of_le (by rw [hxCursor]; have := k.isLt; omega)
  obtain ⟨a, ha, haInputs⟩ := direct_activeInterpolationSetup_exec_bounded (L := L) x k.isLt hx8 hx9
    hpointWord hpointAddr hReady hFrontier.modAddress (by rw [hxCursor]; have := k.isLt; omega)
  have haInput : ActiveInterpolationInputs x a j m (stageWord (j + 1) point) := by
    rw [show m = scheduledLoweringDegree j k.val from hmEq]
    exact haInputs
  obtain ⟨haRegs, haMem, haNodes, haCount, haRow, haMod, haDeg, haPoint,
    haWeights, haSourceMod, haSourceDeg, haCoord, haScale⟩ := haInput
  let q := a.comap childInterpolationBank
  have hq0 : q.regs 0 = x.regs 15 := haNodes
  have hq2 : q.regs 2 = x.regs 16 := haRow
  have hq37 : q.regs 37 = x.regs 17 := haWeights
  have hq43 : q.regs 43 = 1 := haScale
  have hcap : M ≤ x.regs 19 := by
    have h := hReady.logical.lowerings (j + 1) le_rfl m hmMax
    rw [← loweringOtherCount_succ, Nat.add_sub_cancel] at h
    exact h
  have hspace1 : x.regs 15 + x.regs 19 ≤ x.regs 16 := hReady.logical.nodeSpace
  have hspace2 : x.regs 16 + x.regs 19 + 1 ≤ x.regs 17 := hReady.logical.weightSpace
  have hwrite : Fits W (x.regs 17 + (x.regs 19 + 1)) := hReady.writeAddress
  let index : Fin m := ⟨0, hm⟩
  obtain ⟨b, hb, ⟨hbResult, hbRegs, hbMem⟩, hbFrame⟩ :=
    execBounded_rename_post childInterpolationBank_injective
      (canonicalInterpolationCode_exec_bounded (L := L) hm hmW hReady.degree
        (loweringOtherCount_fits_field (j + 1) m hmMax) q point index
        haCount haMod haDeg haPoint haSourceMod
        haSourceDeg haCoord (by rw [hq43]; exact Nat.one_lt_two_pow hm.ne')
        (by rw [hq0, hq2]; omega) (by rw [hq2, hq37]; omega)
        (by rw [hq37]; exact hwrite.of_le (by omega))
        (by
          have he : x.regs 17 + (x.regs 19 + 1) ≤ L := hFrontier.writeEnd
          rw [hq37]
          omega))
  let θ := loweringGenerator current
  let weight := interpolationWeight θ (loweringProjection current hm)
      ((stage.expansionTrace.lowerings k).nodes) node
  have hψ : ((galoisBasis m hm).coord index).comp
      (LinearMap.mulLeft F2 (polynomialWordValue (galoisPowerBasis m).1.gen (q.regs 43))) =
      loweringProjection current hm := by
    rw [hq43, loweringProjection_eq_coord]
    ext z
    simp [index, polynomialWordValue, Cslib.polyOfCode_one]
    rfl
  change b.regs 59 = _ at hbResult
  rw [hψ] at hbResult
  have hb59 : b.regs 59 = stageWord (j + 1) weight := by
    change _ = stageWord (j + 1) (interpolationWeight θ (loweringProjection current hm) _ _)
    rw [interpolationWeight_congr_nodes θ (loweringProjection current hm) hnodeSet node point rfl]
    exact hbResult
  have hbMod : b.regs 23 = stageModulus (j + 1) :=
    (hbRegs 3 (by decide)).trans haMod
  have hbDeg : b.regs 24 = stageFieldDegree (j + 1) :=
    (hbRegs 4 (by decide)).trans haDeg
  have hbPoint : b.regs 56 = stageWord (j + 1) point := (hbRegs 36 (by decide)).trans haPoint
  have hbSourceMod : b.regs 60 = galoisModulus m := (hbRegs 40 (by decide)).trans haSourceMod
  have hbSourceDeg : b.regs 61 = m := (hbRegs 41 (by decide)).trans haSourceDeg
  have hbKeep (r : Fin 64) (hr : r.val < 20) : b.regs r = x.regs r :=
    (hbFrame r (childInterpolationBank_outside r hr)).trans (haRegs r hr)
  have hbMemory (addr : ℕ) (hf : addr < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ addr) :
      b.mem addr = x.mem addr := by
    apply Eq.trans (hbMem addr ?_) (congrFun haMem addr)
    rw [hq0, hq37]
    omega
  have hbWorkspace (addr : ℕ) (h0 : x.regs 0 ≤ addr) (h1 : addr < x.regs 0 + (x.regs 1 + (2 + 3 * j))) :
      b.mem addr = x.mem addr := by
    have h : x.regs 0 + (x.regs 1 + (2 + 3 * j)) ≤ x.regs 15 ∨
        x.regs 17 + (x.regs 19 + 1) ≤ x.regs 0 := hReady.logical.workspaceFrame
    exact hbMemory addr (by omega)
  have hspanRow (i : ℕ) (hi : i < 5) :
      x.regs 0 ≤ x.regs 13 + i ∧ x.regs 13 + i < x.regs 0 + (x.regs 1 + (2 + 3 * j)) := by
    rw [hxCursor]
    have := k.isLt
    omega
  have hhighRow (i : ℕ) (hi : i < 3) :
      x.regs 0 ≤ x.regs 0 + x.regs 1 + (2 + 3 * k.val) + i ∧
      x.regs 0 + x.regs 1 + (2 + 3 * k.val) + i < x.regs 0 + (x.regs 1 + (2 + 3 * j)) := by
    have := k.isLt
    omega
  have hhighCurrent := hhighRow 0 (by decide)
  rw [Nat.add_zero] at hhighCurrent
  have hhighSubset := hhighRow 2 (by decide)
  obtain ⟨c, hc, hcInput⟩ := directEvaluationSetup_exec (L := L)
    (current := finsetPositionMask current % 2 ^ W) (subset := finsetPositionMask subset % 2 ^ W)
    (currentHi := finsetPositionMask current / 2 ^ W) (subsetHi := finsetPositionMask subset / 2 ^ W)
    b hReady.degree
    ((hbKeep 8 (by decide)).trans hx8) hbSourceDeg
    (by rw [hbKeep 13 (by decide), hbWorkspace _ (hspanRow 1 (by decide)).1 (hspanRow 1 (by decide)).2]; exact hcurrentWord)
    (by rw [hbKeep 13 (by decide), hbWorkspace _ (hspanRow 3 (by decide)).1 (hspanRow 3 (by decide)).2]; exact hsubsetWord)
    (by rw [hbKeep 0 (by decide), hbKeep 1 (by decide), hbKeep 9 (by decide), hx9,
            hbWorkspace _ hhighCurrent.1 hhighCurrent.2]; exact hHighCurrent)
    (by rw [hbKeep 0 (by decide), hbKeep 1 (by decide), hbKeep 9 (by decide), hx9,
            hbWorkspace _ hhighSubset.1 hhighSubset.2]; exact hHighSubset)
    (by rw [hbKeep 13 (by decide)]; exact hpointAddr.of_le (by omega))
    (by rw [hbKeep 13 (by decide)]; exact ((hspanRow 3 (by decide)).2).trans_le hBound)
    (by rw [hbKeep 0 (by decide), hbKeep 1 (by decide), hbKeep 9 (by decide), hx9]
        exact hAddr.of_le hhighSubset.2.le)
    (by rw [hbKeep 0 (by decide), hbKeep 1 (by decide), hbKeep 9 (by decide), hx9]
        exact hhighSubset.2.trans_le hBound)
  let α : GaloisField 2 m := ∑ p : current, if p.val ∈ subset then 0 else loweringBasis current hm p
  let eval := evaluatePowerBasis (galoisBasis m hm) point.val (α ^ (2 ^ m - 1 - 2 ^ (j + 1)))
  obtain ⟨d, hd, ⟨hd29, hdMem⟩, hdFrame⟩ :=
    ExecWithin.rename_post directEvaluationBank_inj
      (directLoweringPowerCode_exec (c.comap directEvaluationBank) current subset hm hReady.degree
        hmW hReady.logical.width point.val hcInput.lowWidth hcInput.currentMask hcInput.subsetMask
        hcInput.sourceDeg (hcInput.sourceMod.trans hbSourceMod) (hcInput.pointWord.trans hbPoint)
        (hcInput.targetMod.trans hbMod) (hcInput.targetDeg.trans hbDeg) hcInput.targetStage
        hcInput.highWidth hcInput.currentHigh hcInput.subsetHigh)
  have hdKeep (r : Fin 64) (hr : r.val < 20) : d.regs r = x.regs r :=
    (hdFrame r (directEvaluationBank_frame r (Or.inl hr))).trans <|
      (hcInput.regs r (Or.inl hr)).trans (hbKeep r hr)
  have hd59 : d.regs 59 = stageWord (j + 1) weight :=
    (hdFrame 59 (directEvaluationBank_frame 59 (by decide))).trans
      ((hcInput.regs 59 (by decide)).trans hb59)
  have hd62 : d.regs 62 = stageModulus (j + 1) :=
    (hdFrame 62 (directEvaluationBank_frame 62 (by decide))).trans (hcInput.savedMod.trans hbMod)
  have hd63 : d.regs 63 = stageFieldDegree (j + 1) :=
    (hdFrame 63 (directEvaluationBank_frame 63 (by decide))).trans (hcInput.savedDeg.trans hbDeg)
  obtain ⟨y, hy, hy18, hyRegs, hyMem⟩ := activeLoweringFinish_exec hReady.degree d acc weight eval
    ((hdKeep 18 (by decide)).trans hxAcc) hd59 hd29 hd62 hd63
  have hfactor : stageLoweringFactor stage β k = weight * eval := by
    have he := ((hValid.1 k).2 current hmEq hm (trace.current k.succ) hproper subset hsubset node).1
    simpa only [stageLoweringFactor, hChoice, weight, eval, θ, α, trace, current, point, m] using he
  have hyControl (r : Fin 64) (hr : r.val < 18 ∨ r = 19) : y.regs r = x.regs r := by
    have hsmall : r.val < 20 := by rcases hr with hr | rfl <;> omega
    have hne : r ≠ 18 := by
      intro h
      subst r
      exact (by decide : ¬ ((18 : Fin 64).val < 18 ∨ (18 : Fin 64) = 19)) hr
    exact (hyRegs r ⟨hsmall, hne⟩).trans (hdKeep r hsmall)
  have hyFrame (addr : ℕ) (hf : addr < x.regs 15 ∨ x.regs 17 + (x.regs 19 + 1) ≤ addr) :
      y.mem addr = x.mem addr :=
    (congrFun (hyMem.trans (hdMem.trans hcInput.memory)) addr).trans (hbMemory addr hf)
  refine ⟨y, (ha.seq (hb.seq (hc.seq ((ExecBounded.of_execWithin_regOnly (by decide) hd).seq
      (ExecBounded.of_execWithin_regOnly (by decide) hy))))).mono ?_,
    ?_, hyControl, ?_⟩
  · have hMmax : M ≤ loweringOtherCount (j + 1) (2 * (j + 1) - 1) := by
      unfold M loweringOtherCount
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmMax 1)
    have hInterp := canonicalInterpolationBudget_mono (j + 1) hMmax
    have hPow : loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) ≤
        loweringPowerValueBudget (j + 1) (2 * (j + 1) - 1) (lagrangeWidth (j + 1)) :=
      loweringPowerValueBudget_mono (j + 1) (lagrangeWidth (j + 1)) hmMax
    change 24 + (canonicalInterpolationBudget (j + 1) M +
      (29 + (loweringPowerValueBudget (j + 1) m (lagrangeWidth (j + 1)) + 10 +
      (22 * stageFieldDegree (j + 1) + 13)))) ≤ _
    simp only [directActiveLoweringBudget, activeLoweringBudget]
    omega
  · rwa [hfactor]
  · exact ⟨fun r hr => hyControl r
      (stageWeightKept_active r (stageWeightKept_of_terminalInputRegister hr)), hyFrame⟩


open private holds_list_get_some root_workspace_raw_lowering
  from DesignPIR.Lib.RTwoTime.DirectEntryGenerator

open private stageWeightKept stageLoweringBody stageLoweringGuard stageLoweringInit
  stageLoweringAdvance_exec filterFin_succ stageWeightFormula_eq_prod stageLoweringFactor_keep
  workspaceWords_node TerminalArithmeticFrontier.of_frame
  from DesignPIR.Lib.SummariesAlt.TerminalFunctional

private theorem split_root_memory {W stage base span : ℕ} {x y : Data 64}
    (frame : TerminalScratchFrame x y)
    (h : RootArithmeticReady W stage base span (x.comap terminalAuxBank))
    {addr : ℕ} (hlo : base ≤ addr) (hhi : addr < base + span) :
    y.mem addr = x.mem addr := by
  have hdisj : base + span ≤ x.regs 15 ∨
      x.regs 17 + (x.regs 19 + 1) ≤ base := h.logical.workspaceFrame
  exact frame.memory addr (by omega)

private theorem directRootWidthIndex {W j : ℕ} (hw : stageFieldDegree (j + 1) < W) :
    j < 2 ^ W :=
  (show j < W by unfold stageFieldDegree at hw; omega).trans Nat.lt_two_pow_self

private theorem directRootHeader_get {W i v : ℕ} {row : DecodedNode} {left right : DecodedPath}
    {x : Data 64} (hi : i < row.words.length) (hv : row.words[i]? = some v)
    (hws : Block.HoldsList (x.regs 0) (wideRootWorkspaceWords W (.node row left right)) x.mem) :
    x.mem (x.regs 0 + i) = v % 2 ^ W := by
  apply holds_list_get_some hws
  apply wideRootWorkspaceWords_low
  rwa [workspaceWords_node, List.append_assoc, List.getElem?_append_left hi]

set_option maxHeartbeats 1300000 in
private theorem directStageLoweringProduct_execBounded {W L j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (left right : DecodedPath) (x : Data 64)
    (hNode : CanonicalFunctionalNode stage ρ (decodedNodeOfTrace stage ρ))
    (hx8 : x.regs 8 = j) (hspan' : 9 + 5 * j ≤ x.regs 1)
    (hLength : (DecodedPath.node (decodedNodeOfTrace stage ρ) left right).workspaceWords.length = x.regs 1)
    (haddr : Fits W (x.regs 0 + (x.regs 1 + (2 + 3 * j))))
    (hbound : x.regs 0 + (x.regs 1 + (2 + 3 * j)) ≤ L)
    (hwords : Block.HoldsList (x.regs 0)
      (wideRootWorkspaceWords W (.node (decodedNodeOfTrace stage ρ) left right)) x.mem)
    (hxReady : RootArithmeticReady W (j + 1) (x.regs 0) (x.regs 1 + (2 + 3 * j)) (x.comap terminalAuxBank))
    (hxFrontier : TerminalArithmeticFrontier L (j + 1) (x.comap terminalAuxBank)) :
    ∃ y, ExecBounded W L (stageLoweringProductCode directActiveLoweringCode) x y
      (stageLoweringProductBudget directActiveLoweringBudget j) ∧
      y.regs 18 = stageWord (j + 1) (stageWeightFormula stage (stage.childLabels.parent ρ)) ∧
      (∀ r, stageWeightKept r → y.regs r = x.regs r) ∧ TerminalScratchFrame x y := by
  classical
  obtain ⟨_, hValid, hChild, hNodes, _⟩ := hNode
  let β := stage.childLabels.parent ρ
  let trace := (stage.expansionTrace.label β).val
  let acc (i : ℕ) := ∏ k ∈ (Finset.univ.filter (fun k : Fin j => k.val < i)),
    stageLoweringFactor stage β k
  have hacc (i : ℕ) (hi : i < j) :
      acc (i + 1) = acc i * stageLoweringFactor stage β ⟨i, hi⟩ := by
    unfold acc
    rw [filterFin_succ hi, Finset.prod_insert (by simp), mul_comm]
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hone : Fits W 1 := haddr.of_le (by omega)
  have hfive : Fits W 5 := haddr.of_le (by omega)
  have hnine : Fits W 9 := haddr.of_le (by omega)
  let P (i : ℕ) (a : Data 64) :=
    (∀ r, stageWeightKept r → a.regs r = x.regs r) ∧
    TerminalScratchFrame x a ∧
    RootArithmeticReady W (j + 1) (x.regs 0) (x.regs 1 + (2 + 3 * j)) (a.comap terminalAuxBank) ∧
    a.regs 13 = x.regs 0 + 9 + 5 * i ∧ a.regs 18 = stageWord (j + 1) (acc i)
  have hbody (a : Data 64) (ha : P (a.regs 9) a) (hi : a.regs 9 < j) :
      ∃ b, ExecBounded W L (stageLoweringBody directActiveLoweringCode) a b (directActiveLoweringBudget j + 8) ∧
        P (a.regs 9 + 1) b ∧ b.regs 9 = a.regs 9 + 1 := by
    obtain ⟨haRegs, haMem, haReady, haCursor, haAcc⟩ := ha
    let k : Fin j := ⟨a.regs 9, hi⟩
    let row := decodedLoweringOfTrace trace k
    have ha0 : a.regs 0 = x.regs 0 := haRegs 0 (by decide)
    have ha1 : a.regs 1 = x.regs 1 := haRegs 1 (by decide)
    have ha8 : a.regs 8 = j := (haRegs 8 (by decide)).trans hx8
    have hrow : (decodedNodeOfTrace stage ρ).lowerings[k.val]? = some row := by
      have hβ := hChild.2 ρ
      dsimp [row, trace, β]
      rw [hβ]
      rcases hlabel : stage.childTrace.label ρ with ⟨β', i, l, r⟩
      simp [decodedNodeOfTrace, hlabel, k.isLt]
    have haRow : HasWorkspaceWords a.mem (a.regs 13) (row.words.map (· % 2 ^ W)) := by
      intro z hz
      have hz' : z < 5 := by simpa only [List.length_map, DecodedLowering.length_words] using hz
      have hz0 : z < row.words.length := by simpa using hz
      have hh := root_workspace_raw_lowering (left := left) (right := right) hrow ⟨z, hz'⟩
      change (DecodedPath.node (decodedNodeOfTrace stage ρ) left right).workspaceWords[9 + 5 * k.val + z]? =
        row.words[z]? at hh
      rw [List.getElem?_eq_getElem hz0] at hh
      have hlow := holds_list_get_some hwords (wideRootWorkspaceWords_low (W := W) hh)
      have hsum : a.regs 13 + z = x.regs 0 + (9 + 5 * k.val + z) := by dsimp [k]; omega
      rw [hsum, split_root_memory haMem hxReady (by omega) (by have := k.isLt; omega), hlow, List.getElem_map]
    have hhigh (field : Fin 3) :
        a.mem (x.regs 0 + x.regs 1 + (2 + 3 * k.val) + field.val) =
          ![row.current / 2 ^ W, row.next / 2 ^ W, row.subset / 2 ^ W] field := by
      have hh := wideRootWorkspaceWords_high (W := W)
        (path := .node (decodedNodeOfTrace stage ρ) left right) (rootLoweringHighOffset k.val field)
      rw [rootMaskSuffixWords_lowering hrow field, hLength] at hh
      have hm := holds_list_get_some hwords hh
      have hidx : x.regs 0 + (x.regs 1 + rootLoweringHighOffset k.val field) =
          x.regs 0 + x.regs 1 + (2 + 3 * k.val) + field.val := by unfold rootLoweringHighOffset; omega
      rw [hidx] at hm
      rw [split_root_memory haMem hxReady (by omega) (by have := k.isLt; have := field.isLt; omega)]
      exact hm
    have haKeep : a.mem (a.regs 13) = row.keep.toNat := by
      have hfit : Fits W row.keep.toNat := (fits_one (by have := hxReady.degree; omega)).of_le
        (by cases row.keep <;> decide)
      simpa [DecodedLowering.words, Nat.mod_eq_of_lt hfit] using
        haRow 0 (by rw [List.length_map, DecodedLowering.length_words]; decide)
    let q := (a.set 20 row.keep.toNat).set 21 1
    have hq : ExecBounded W L stageLoweringGuard a q 2 := by
      unfold stageLoweringGuard
      have haLoad : a.regs 13 < L := by omega
      have hload := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (d := 20)
        (x := a) (a := 13) haLoad
      rw [haKeep] at hload
      exact hload.seq (ExecBounded.const hone)
    have hqRegs (r : Fin 64) (hr : r.val < 20) : q.regs r = a.regs r := by
      have hn (s : Fin 64) (hs : 20 ≤ s.val) : r ≠ s := by
        intro h
        have hh := h ▸ hr
        omega
      simp only [q, Data.set_regs_of_ne (hn 20 (by decide)), Data.set_regs_of_ne (hn 21 (by decide))]
    have hqFrame : TerminalScratchFrame a q :=
      TerminalScratchFrame.of_memory_eq (fun r hr => hqRegs r (by
        rcases hr with ⟨_, hlt⟩ | rfl
        · omega
        · decide)) rfl
    have hqReady := rootReady_of_scratchFrame haReady hqFrame
    have hqKeep : q.regs 20 = row.keep.toNat := by simp [q, Data.set_regs]
    have hqOne : q.regs 21 = 1 := Data.set_regs_self _ _ _
    have hNext : ∃ d, ExecBounded W L (.branch (.eq 20 21) (.op (.copy 18 18)) directActiveLoweringCode) q d (directActiveLoweringBudget j + 2) ∧
        d.regs 18 = stageWord (j + 1) (acc (a.regs 9 + 1)) ∧
        (∀ r : Fin 64, r.val < 18 ∨ r = 19 → d.regs r = a.regs r) ∧
        TerminalScratchFrame x d ∧
        RootArithmeticReady W (j + 1) (x.regs 0) (x.regs 1 + (2 + 3 * j)) (d.comap terminalAuxBank) := by
      cases hkeep : row.keep
      · have hc : ¬ (Cond.eq 20 21).Holds q := by simp [Cond.holds_eq, hqKeep, hqOne, hkeep]
        have hq0 : q.regs 0 = x.regs 0 := (hqRegs 0 (by decide)).trans ha0
        have hq1 : q.regs 1 = x.regs 1 := (hqRegs 1 (by decide)).trans ha1
        have hq13 : q.regs 13 = a.regs 13 := hqRegs 13 (by decide)
        have hq9 : q.regs 9 = a.regs 9 := hqRegs 9 (by decide)
        have hcurrent := hhigh 0
        simp only [Fin.val_zero, Nat.add_zero] at hcurrent
        have hsubset := hhigh 2
        obtain ⟨d, hd, hd18, hdRegs, hdMem⟩ :=
          directActiveLoweringCode_execBounded (L := L) stage β k (acc (a.regs 9)) q hValid hNodes row rfl hkeep
            ((hqRegs 8 (by decide)).trans ha8) hq9 (by rw [hq0, hq13, haCursor])
            ((hqRegs 18 (by decide)).trans haAcc) (by rwa [hq1])
            (by rwa [hq0, hq1]) (by rwa [hq0, hq1]) (by rwa [hq13])
            (by rw [hq0, hq1]; exact hcurrent)
            (by rw [hq0, hq1]; exact hsubset)
            (by rwa [hq0, hq1]) (TerminalArithmeticFrontier.of_frame hxFrontier (haMem.trans hqFrame))
        refine ⟨d, ExecBounded.branch_neg hc hd, ?_, ?_, (haMem.trans hqFrame).trans hdMem,
          rootReady_of_scratchFrame hqReady hdMem⟩
        · rwa [hacc (a.regs 9) hi]
        · intro r hr
          exact (hdRegs r hr).trans (hqRegs r (by rcases hr with he | rfl <;> omega))
      · have hc : (Cond.eq 20 21).Holds q := by simp [Cond.holds_eq, hqKeep, hqOne, hkeep]
        have he : ExecBounded (B := Basis.standard) W L (.op (.copy 18 18)) q q 1 := by
          have hset : q.set 18 (q.regs 18) = q :=
            Data.ext (by rw [Data.set_regs, Function.update_eq_self]) rfl
          have he := ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := q) (d := 18) (s := 18)
          rwa [hset] at he
        refine ⟨q, (ExecBounded.branch_pos hc he).mono (by omega), ?_, ?_, haMem.trans hqFrame, hqReady⟩
        · rw [hacc (a.regs 9) hi, stageLoweringFactor_keep stage β k hkeep, mul_one]
          exact (hqRegs 18 (by decide)).trans haAcc
        · intro r hr
          exact hqRegs r (by rcases hr with he | rfl <;> omega)
    obtain ⟨d, hd, hdAcc, hdRegs, hdMem, hdReady⟩ := hNext
    have hd13 := hdRegs 13 (by decide) |>.trans haCursor
    have hd9 := hdRegs 9 (by decide)
    have hcursor : Fits W (d.regs 13 + 5) := haddr.of_le (by rw [hd13]; omega)
    have hindex : Fits W (d.regs 9 + 1) := haddr.of_le (by rw [hd9]; omega)
    let b := ((((d.set 20 5).set 13 (d.regs 13 + 5)).set 20 1).set 9 (d.regs 9 + 1))
    obtain ⟨hb, hbRegs, hbAcc⟩ := stageLoweringAdvance_exec d hfive hcursor hindex
    refine ⟨b, (hq.seq (hd.seq (ExecBounded.of_execWithin_regOnly (by decide) hb))).mono (by omega), ⟨?_, ?_, ?_, ?_, hbAcc.trans hdAcc⟩, ?_⟩
    · intro r hr
      exact (hbRegs r hr).trans ((hdRegs r (stageWeightKept_active r hr)).trans (haRegs r hr))
    · exact hdMem.trans (TerminalScratchFrame.of_memory_eq
        (fun r hr => hbRegs r (stageWeightKept_of_terminalInputRegister hr)) rfl)
    · exact rootReady_of_scratchFrame hdReady (TerminalScratchFrame.of_memory_eq
        (fun r hr => hbRegs r (stageWeightKept_of_terminalInputRegister hr)) rfl)
    · simp only [b, Data.set_regs_of_ne (by decide : (13 : Fin 64) ≠ 9),
        Data.set_regs_of_ne (by decide : (13 : Fin 64) ≠ 20), Data.set_regs_self, hd13, Nat.mul_succ,
        Nat.add_assoc]
    · exact (Data.set_regs_self _ _ _).trans (congrArg (· + 1) hd9)
  let a := (((x.set 18 1).set 9 0).set 20 9).set 13 (x.regs 0 + 9)
  have ha : ExecBounded W L stageLoweringInit x a 4 := by
    have hinitAddr : Fits W (x.regs 0 + 9) := haddr.of_le (by omega)
    unfold stageLoweringInit
    refine ExecBounded.of_execWithin_regOnly (by decide) ?_
    wram_exec [a, hone, hzero, hnine, hinitAddr]
  have hinit9 : a.regs 9 = 0 := by simp [a, Data.set_regs]
  have haP : P (a.regs 9) a := by
    have hRegs (r : Fin 64) (hr : stageWeightKept r) : a.regs r = x.regs r := by
      have hn9 : r ≠ 9 := fun h => (by decide : ¬ stageWeightKept 9) (h ▸ hr)
      have hn13 : r ≠ 13 := fun h => (by decide : ¬ stageWeightKept 13) (h ▸ hr)
      have hn18 : r ≠ 18 := fun h => (by decide : ¬ stageWeightKept 18) (h ▸ hr)
      have hn20 : r ≠ 20 := fun h => (by decide : ¬ stageWeightKept 20) (h ▸ hr)
      simp only [a, Data.set_regs_of_ne hn9, Data.set_regs_of_ne hn13,
        Data.set_regs_of_ne hn18, Data.set_regs_of_ne hn20]
    refine ⟨hRegs, TerminalScratchFrame.of_memory_eq
      (fun r hr => hRegs r (stageWeightKept_of_terminalInputRegister hr)) rfl,
      rootReady_of_scratchFrame hxReady (TerminalScratchFrame.of_memory_eq
        (fun r hr => hRegs r (stageWeightKept_of_terminalInputRegister hr)) rfl), ?_, ?_⟩
    · simp [a, Data.set_regs]
    · simp [a, Data.set_regs, acc, stage_word_one]
  obtain ⟨y, hy, ⟨hyRegs, hyMem, hyReady, _, hyAcc⟩, _⟩ :=
    execBounded_loop_count (index := 9) (limit := 8) P
      (fun t ht => (ht.1 8 (by decide)).trans hx8) hbody
      (by rw [hinit9]; exact Nat.zero_le _) haP
  have hprod : acc j = stageWeightFormula stage β := by
    rw [stageWeightFormula_eq_prod stage hValid β]
    unfold acc
    rw [Finset.filter_true_of_mem (fun t _ => t.isLt)]
  have hresult : y.regs 18 = stageWord (j + 1) (stageWeightFormula stage β) := by
    rwa [hprod] at hyAcc
  refine ⟨y, (ha.seq hy).mono ?_, hresult, hyRegs, hyMem⟩
  rw [hinit9, Nat.sub_zero, stageLoweringProductBudget]
  exact le_of_eq (by ring)


open private childScaleCode childScaleCode_exec childCoordinate childOtherCount_fits_field
  childWeightFormula_eq_prefix auxReg_childScaleKept terminalInputRegister_ge
  from DesignPIR.Lib.SummariesAlt.TerminalFunctional

private def directRootChildStepCode : Code Basis.standard 64 :=
  terminalChildStepCode (stageLoweringProductCode directActiveLoweringCode)

private def directRootChildStepBudget : ℕ → ℕ :=
  terminalChildStepBudget (stageLoweringProductBudget directActiveLoweringBudget)

set_option maxHeartbeats 1350000 in
private theorem directRootChildStep_execBounded {W L j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (left right : DecodedPath)
    (side : Bool) (ζ : StageField (j + 1)) (x : Data 64)
    (hNode : CanonicalFunctionalNode stage ρ (decodedNodeOfTrace stage ρ))
    (hx8 : x.regs 8 = j) (hx10 : x.regs 10 = side.toNat)
    (hx4 : x.regs 4 = stageWord (j + 1) ζ) (hspan : 9 + 5 * j ≤ x.regs 1)
    (hLength : (DecodedPath.node (decodedNodeOfTrace stage ρ) left right).workspaceWords.length = x.regs 1)
    (hxAddr : Fits W (x.regs 0 + (x.regs 1 + (2 + 3 * j))))
    (hxBound : x.regs 0 + (x.regs 1 + (2 + 3 * j)) ≤ L)
    (hxWords : Block.HoldsList (x.regs 0)
      (wideRootWorkspaceWords W (.node (decodedNodeOfTrace stage ρ) left right)) x.mem)
    (hxReady : RootArithmeticReady W (j + 1) (x.regs 0) (x.regs 1 + (2 + 3 * j)) (x.comap terminalAuxBank))
    (hxArithmeticFrontier : TerminalArithmeticFrontier L (j + 1) (x.comap terminalAuxBank)) :
    ∃ y, ExecBounded W L directRootChildStepCode x y (directRootChildStepBudget j) ∧
      y.regs 4 = stageWord j (childWeightFormula stage ρ side ζ) ∧
      (∀ r : Fin 64, (r.val < 8 ∧ r ≠ 4) ∨ r = 11 ∨ r = 12 → y.regs r = x.regs r) ∧
      TerminalScratchFrame x y := by
  classical
  obtain ⟨a, ha, haWeight, haReg, haFrame⟩ :=
    directStageLoweringProduct_execBounded (L := L) stage ρ left right x hNode hx8 hspan hLength hxAddr
      hxBound hxWords hxReady hxArithmeticFrontier
  have haReady := rootReady_of_scratchFrame hxReady haFrame
  have ha0 := haReg 0 (by decide)
  have ha1 := haReg 1 (by decide)
  have ha8 := (haReg 8 (by decide)).trans hx8
  have ha10 := (haReg 10 (by decide)).trans hx10
  have ha4 := (haReg 4 (by decide)).trans hx4
  have haAddr : Fits W (a.regs 0 + a.regs 1) := by rw [ha0, ha1]; exact hxAddr.of_le (by omega)
  have haBound : a.regs 0 + a.regs 1 ≤ L := by omega
  have haFrontier := TerminalArithmeticFrontier.of_frame hxArithmeticFrontier haFrame
  have haReady' : RootArithmeticReady W (j + 1) (a.regs 0) (a.regs 1 + (2 + 3 * j))
      (a.comap terminalAuxBank) := by rwa [ha0, ha1]
  obtain ⟨_, _, _, _, hChildNodes⟩ := hNode
  rcases hlabel : stage.childTrace.label ρ with ⟨β, index, l, r⟩
  let selected := if side then r else l
  have hs : stage.childTrace.nodes = initialNodes j (childOtherCount j + 1) := by
    rw [childOtherCount_succ]
    exact hChildNodes
  let point : initialNodes j (childOtherCount j + 1) := ⟨selected.val, hs ▸ selected.property⟩
  have hpoint : point.val = if side then r.val else l.val := by cases side <;> rfl
  have hrole (i : ℕ) (hi : i < 9) (v : ℕ)
      (hv : (decodedNodeOfTrace stage ρ).words[i]? = some v) (hfit : Fits W v) :
      a.mem (a.regs 0 + i) = v := by
    rw [ha0, split_root_memory haFrame hxReady (by omega) (by omega),
      directRootHeader_get (row := decodedNodeOfTrace stage ρ)
        (by rw [DecodedNode.length_words]; omega) hv hxWords, Nat.mod_eq_of_lt hfit]
  have hindex : Fits W index.val :=
    (index.isLt.le.trans haReady'.degree.le).trans_lt Nat.lt_two_pow_self
  have hpointFit : Fits W (stageWord j point) :=
    (stage_word_lt _ _).trans_le (Nat.pow_le_pow_right two_pos (by
      have := haReady'.degree
      unfold stageFieldDegree at *
      omega))
  have haReadBasis : a.mem (a.regs 0 + 6) = index.val := by
    apply hrole 6 (by decide) _ _ hindex
    simp [decodedNodeOfTrace, hlabel, DecodedNode.words]
  have haReadPoint : a.mem (a.regs 0 + 7 + a.regs 10) = stageWord j point := by
    rw [ha10, Nat.add_assoc]
    cases side
    · apply hrole 7 (by decide) _ _ hpointFit
      simp [decodedNodeOfTrace, hlabel, DecodedNode.words, point, selected, nodeIndex]
    · apply hrole 8 (by decide) _ _ hpointFit
      simp [decodedNodeOfTrace, hlabel, DecodedNode.words, point, selected, nodeIndex]
  have haMinSpan : 9 ≤ a.regs 1 := by omega
  obtain ⟨b, hb, hbInput⟩ := direct_childInterpolationSetup_exec_bounded (L := L) a ha8
    (by rw [ha10]; cases side <;> decide) haMinSpan haAddr haReadBasis haReadPoint haReady' haBound haFrontier.modAddress
  obtain ⟨hbRegs, hbMem, hbNodes, hbCount, hbRow, hbChildMod, hbChildDeg, hbOne,
    hbPointWord, hbWeights, hbParentMod, hbParentDeg, hbBasis⟩ := hbInput
  let s := stageWeightFormula stage (stage.childLabels.parent ρ)
  let scale := if side then ζ * (s * stageFieldGenerator (j + 1) ^ index.val) else 1
  let coordinate := childCoordinate side index
  obtain ⟨c, hc, hcRegs, hcMem, hcIndex, hcScale⟩ :=
    childScaleCode_exec b haReady'.degree side ζ s index
      ((hbRegs 10 (by decide)).trans ha10) ((hbRegs 4 (by decide)).trans ha4)
      ((hbRegs 18 (by decide)).trans haWeight) hbOne
      hbBasis hbParentMod hbParentDeg
  let q := c.comap childInterpolationBank
  have hq0 : q.regs 0 = a.regs 15 := (hcRegs 20 (by decide)).trans hbNodes
  have hq1 : q.regs 1 = childOtherCount j := (hcRegs 21 (by decide)).trans hbCount
  have hq2 : q.regs 2 = a.regs 16 := (hcRegs 22 (by decide)).trans hbRow
  have hq3 : q.regs 3 = stageModulus j := (hcRegs 23 (by decide)).trans hbChildMod
  have hq4 : q.regs 4 = stageFieldDegree j := (hcRegs 24 (by decide)).trans hbChildDeg
  have hq36 : q.regs 36 = stageWord j point := (hcRegs 56 (by decide)).trans hbPointWord
  have hq37 : q.regs 37 = a.regs 17 := (hcRegs 57 (by decide)).trans hbWeights
  have hq40 : q.regs 40 = galoisModulus (stageFieldDegree (j + 1)) :=
    (hcRegs 60 (by decide)).trans hbParentMod
  have hq41 : q.regs 41 = stageFieldDegree (j + 1) := (hcRegs 61 (by decide)).trans hbParentDeg
  have hq42 : q.regs 42 = coordinate.val := hcIndex
  have hq43 : q.regs 43 = stageWord (j + 1) scale := hcScale
  have hcap : childOtherCount j ≤ a.regs 19 := haReady'.logical.children j (by omega)
  have hmodWidth : stageFieldDegree j < W :=
    (show stageFieldDegree j ≤ stageFieldDegree (j + 1) by unfold stageFieldDegree; omega).trans_lt haReady'.degree
  have hspace1 : a.regs 15 + a.regs 19 ≤ a.regs 16 := haReady'.logical.nodeSpace
  have hspace2 : a.regs 16 + a.regs 19 + 1 ≤ a.regs 17 := haReady'.logical.weightSpace
  have hwrite : Fits W (a.regs 17 + (a.regs 19 + 1)) := haReady'.writeAddress
  have hm : 0 < stageFieldDegree (j + 1) := by unfold stageFieldDegree; omega
  obtain ⟨d, hd, ⟨hd39, _, hdFrame⟩, hdRegFrame⟩ :=
    execBounded_rename_post childInterpolationBank_injective
      (canonicalInterpolationCode_exec_bounded (L := L) hm haReady'.degree hmodWidth
        (childOtherCount_fits_field j) q point coordinate hq1 hq3 hq4 hq36 hq40 hq41 hq42
        (hq43.symm ▸ stage_word_lt _ scale) (by rw [hq0, hq2]; omega)
        (by rw [hq2, hq37]; omega) (by rw [hq37]; exact hwrite.of_le (by omega))
        (by
          have he : a.regs 17 + (a.regs 19 + 1) ≤ L := haFrontier.writeEnd
          rw [hq37]
          omega))
  have hdFrame' (addr : ℕ) (h : addr < a.regs 15 ∨ a.regs 17 + (a.regs 19 + 1) ≤ addr) :
      d.mem addr = a.mem addr := by
    have he : d.mem addr = c.mem addr := by
      apply hdFrame
      rw [hq0, hq37]
      omega
    exact he.trans (congrFun (hcMem.trans hbMem) addr)
  have hscaleValue : polynomialWordValue (galoisPowerBasis (stageFieldDegree (j + 1))).1.gen
      (q.regs 43) = scale := by
    change polynomialWordValue (stageFieldGenerator (j + 1)) (q.regs 43) = scale
    rw [hq43, polynomial_word_value_eq_stage_element _ (stage_word_lt _ _), stage_element_stage_word]
  change d.regs 59 = _ at hd39
  rw [hscaleValue] at hd39
  have hψ : ((galoisBasis _ hm).coord coordinate).comp (LinearMap.mulLeft F2 scale) =
      if side then (stageProjection (j + 1)).comp
        (LinearMap.mulLeft F2
          (ζ * (stageWeightFormula stage (stage.childLabels.parent ρ) * stageFieldGenerator (j + 1) ^ index.val)))
        else (stageFieldBasis (j + 1)).coord index := by
    cases side
    · ext v
      simp [coordinate, childCoordinate, scale, stageFieldBasis]
    · rfl
  have hresult : d.regs 59 = stageWord j (childWeightFormula stage ρ side ζ) := by
    rw [childWeightFormula_eq_prefix stage ρ side ζ hChildNodes hlabel point hpoint, ← hψ]
    exact hd39
  let y := d.set 4 (d.regs 59)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 4 59)) d y 1 := ExecBounded.copy
  have hyKeep (r : Fin 64) (hr : r.val < 20) (h4 : r ≠ 4) (h18 : r ≠ 18) :
      y.regs r = a.regs r :=
    (Data.set_regs_of_ne h4 _).trans <|
      (hdRegFrame r (childInterpolationBank_outside r hr)).trans <|
        (hcRegs r (Or.inl ⟨by omega, h4, h18⟩)).trans (hbRegs r hr)
  have hInterpolationFrame : TerminalScratchFrame a y := by
    refine ⟨?_, hdFrame'⟩
    intro r hr
    have h14 := terminalInputRegister_ge hr
    apply hyKeep r
    · rcases hr with ⟨_, hlt⟩ | rfl
      · omega
      · decide
    · intro h
      subst r
      contradiction
    · intro h
      subst r
      exact (by decide : ¬TerminalInputRegister 18) hr
  refine ⟨y, (ha.seq (hb.seq ((ExecBounded.of_execWithin_regOnly (by decide) hc).seq (hd.seq hy)))).mono ?_,
    (Data.set_regs_self _ _ _).trans hresult, ?_, haFrame.trans hInterpolationFrame⟩
  · unfold directRootChildStepBudget terminalChildStepBudget
    omega
  · intro r hr
    have hsmall : r.val < 18 := by
      rcases hr with ⟨hr8, _⟩ | rfl | rfl <;> omega
    have hne (k : Fin 64) (hk : 18 ≤ k.val) : r ≠ k := by
      intro h
      have hh := h ▸ hsmall
      omega
    have hne4 : r ≠ 4 := by
      rcases hr with ⟨_, hn⟩ | rfl | rfl <;> first | exact hn | decide
    have hn9 : r ≠ 9 := by
      intro he
      subst r
      exact (by decide : ¬ (((9 : Fin 64).val < 8 ∧ (9 : Fin 64) ≠ 4) ∨
        (9 : Fin 64) = 11 ∨ (9 : Fin 64) = 12)) hr
    have hn13 : r ≠ 13 := by
      intro he
      subst r
      exact (by decide : ¬ (((13 : Fin 64).val < 8 ∧ (13 : Fin 64) ≠ 4) ∨
        (13 : Fin 64) = 11 ∨ (13 : Fin 64) = 12)) hr
    exact (hyKeep r (by omega) hne4 (hne 18 (by decide))).trans
      (haReg r (Or.inl ⟨hsmall, hn9, hn13⟩))

open private entry_path_shape_words from DesignPIR.Lib.SummariesAlt.EntryLevels

open private terminalLoopInit terminalSelectBranch terminalSelectBranch_exec_bounded terminalAdvance
  terminalAdvance_exec terminalWeight_step
    terminalLoopBudget from DesignPIR.Lib.SummariesAlt.TerminalFunctional

/-- Evaluate the two-word root once, then use the one-word evaluator in the selected subtree. -/
def directDecodedTerminalFunctionalCode : Code Basis.standard 64 :=
  .seq (.op (.const 6 0)) <|
  .branch (.lt 6 2)
    (.seq terminalLoopInit <|
    .seq terminalSelectBranch <|
    .seq directRootChildStepCode <|
    .seq terminalAdvance decodedTerminalFunctionalCode)
    (.op (.copy 4 4))

/-- Instruction bound for the root branch and the selected narrow subtree. -/
def directDecodedTerminalFunctionalBudget (jStar : ℕ) : ℕ → ℕ
  | 0 => 4
  | depth + 1 =>
    23 + directRootChildStepBudget (jStar + depth) + decodedTerminalFunctionalBudget jStar depth

/-- The wider root adds at most one legacy traversal budget. -/
theorem directDecodedTerminalFunctionalBudget_le (jStar depth : ℕ) :
    directDecodedTerminalFunctionalBudget jStar depth ≤ 2 * decodedTerminalFunctionalBudget jStar depth := by
  cases depth with
  | zero =>
    simp [directDecodedTerminalFunctionalBudget, decodedTerminalFunctionalBudget,
      terminalFunctionalBudget, terminalLoopBudget]
  | succ depth =>
    let j := jStar + depth
    let legacy := terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget) j
    let child := decodedTerminalFunctionalBudget jStar depth
    have hDiff : directRootChildStepBudget j = legacy + 22 * j := by
      unfold directRootChildStepBudget legacy terminalChildStepBudget stageLoweringProductBudget
        directActiveLoweringBudget
      ring
    have hBase : 22 * j ≤ legacy := by
      have hCost : 22 ≤ activeLoweringBudget j + 10 := by dsimp [activeLoweringBudget]; omega
      have h := Nat.mul_le_mul_left j hCost
      unfold legacy terminalChildStepBudget stageLoweringProductBudget
      omega
    have hRec : decodedTerminalFunctionalBudget jStar (depth + 1) = legacy + child + 19 := by
      change 3 + terminalLoopBudget
        (terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget)) jStar (depth + 1) =
        legacy + (3 + terminalLoopBudget
          (terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget)) jStar depth) + 19
      rw [terminalLoopBudget]
      change 3 + (legacy + 19 + terminalLoopBudget
        (terminalChildStepBudget (stageLoweringProductBudget activeLoweringBudget)) jStar depth) = _
      omega
    rw [directDecodedTerminalFunctionalBudget, hRec, hDiff]
    change 23 + (legacy + 22 * j) + child ≤ _
    omega

set_option maxHeartbeats 1500000 in
theorem directDecodedTerminalFunctionalCode_execBounded {W L jStar : ℕ}
    (depth : ℕ) {stages : TruncationStages jStar depth}
    (hstages : TruncationStages.Valid depth stages)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) (ζ : StageField (jStar + depth)) (x : Data 64)
    (hx1 : x.regs 1 = nodeWorkspaceWords jStar depth) (hx2 : x.regs 2 = depth)
    (hx3 : x.regs 3 = ν.val) (hx4 : x.regs 4 = stageWord (jStar + depth) ζ)
    (haddr : Fits W (x.regs 0 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth))
    (hcount : Fits W (2 ^ depth))
    (hfrontier : x.regs 0 + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth ≤ L)
    (hmodFrontier : x.regs 14 + stageFieldDegree (jStar + depth) < L)
    (hscratchFrontier : x.regs 17 + (x.regs 19 + 1) ≤ L)
    (hwords : Block.HoldsList (x.regs 0) (wideRootWorkspaceWords W (decodedPathOfTrace depth trace)) x.mem)
    (hready : TerminalArithmeticReady (2 * W) (jStar + depth) (x.regs 0)
      (nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth) (x.comap terminalAuxBank))
    (hdegree : stageFieldDegree (jStar + depth) < W)
    (hmodFit : Fits W (x.regs 14 + stageFieldDegree (jStar + depth)))
    (hscratchFit : Fits W (x.regs 17 + (x.regs 19 + 1)))
    (hchildWidth : lagrangeWidth (jStar + (depth - 1)) ≤ W) :
    ∃ y, ExecBounded W L directDecodedTerminalFunctionalCode x y
      (directDecodedTerminalFunctionalBudget jStar depth) ∧
      y.regs 4 = stageWord jStar (terminalWeightFormula depth trace ν ζ) ∧ TerminalScratchFrame x y := by
  let a := x.set 6 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 6 0)) x a 1 := ExecBounded.const (fits_zero W)
  have haRegs (r : Fin 64) (hr : r ≠ 6) : a.regs r = x.regs r :=
    Data.set_regs_of_ne hr _
  have hframeA : TerminalScratchFrame x a := TerminalScratchFrame.of_memory_eq
    (fun r hr => haRegs r (by rintro rfl; exact (by decide : ¬ TerminalInputRegister 6) hr)) rfl
  have ha2 := (haRegs 2 (by decide)).trans hx2
  have ha6 : a.regs 6 = 0 := Data.set_regs_self ..
  cases depth with
  | zero =>
    have hcond : ¬ (Cond.lt 6 2).Holds a := by simp [Cond.holds_lt, ha6, ha2]
    have hcopy : ExecBounded (B := Basis.standard) W L (.op (.copy 4 4)) a a 1 := by
      have he : a.set 4 (a.regs 4) = a :=
        Data.ext (by rw [Data.set_regs, Function.update_eq_self]) rfl
      simpa only [he] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a) (d := 4) (s := 4))
    exact ⟨a, ha.seq (ExecBounded.branch_neg hcond hcopy), (haRegs 4 (by decide)).trans hx4, hframeA⟩
  | succ depth =>
    obtain ⟨stage, earlier⟩ := stages
    obtain ⟨ρ, left, right⟩ := trace
    let row := decodedNodeOfTrace stage ρ
    let l := decodedPathOfTrace depth left
    let r := decodedPathOfTrace depth right
    let fullSpan := nodeWorkspaceWords jStar (depth + 1) + (2 + 3 * (jStar + depth))
    have hWord : Block.HoldsList (x.regs 0) (wideRootWorkspaceWords W (.node row l r)) x.mem :=
      hwords
    have hxReady : RootArithmeticReady W (jStar + depth + 1) (x.regs 0) fullSpan
        (x.comap terminalAuxBank) := ⟨hready, hdegree, hmodFit, hscratchFit⟩
    have hxFrontier : TerminalArithmeticFrontier L (jStar + depth + 1) (x.comap terminalAuxBank) :=
      ⟨hmodFrontier, hscratchFrontier⟩
    have hxFit : Fits W (x.regs 0 + fullSpan) := by
      simpa only [fullSpan, rootMaskSuffixSize, Nat.add_assoc] using haddr
    have hxBound : x.regs 0 + fullSpan ≤ L := by
      simpa only [fullSpan, rootMaskSuffixSize, Nat.add_assoc] using hfrontier
    have hshape := entry_path_shape_of_trace (depth + 1) (stages := (stage, earlier)) (ρ, left, right)
    have hLength : (DecodedPath.node row l r).workspaceWords.length = nodeWorkspaceWords jStar (depth + 1) :=
      entry_path_shape_words hshape
    have hcond : (Cond.lt 6 2).Holds a := by simp [Cond.holds_lt, ha6, ha2]
    let s := ((a.set 6 0).set 7 1).set 5 (2 ^ (depth + 1))
    have hOne : Fits W 1 := hcount.of_le Nat.one_le_two_pow
    have hShift : 1 <<< (depth + 1) = 2 ^ (depth + 1) := by rw [Nat.shiftLeft_eq, one_mul]
    have hs : ExecBounded W L terminalLoopInit a s 3 := by
      unfold terminalLoopInit
      refine ExecBounded.of_execWithin_regOnly (by decide) ?_
      wram_exec [s, ha2, fits_zero W, hOne, hcount, hShift]
    have hsRegs (i : Fin 64) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) :
        s.regs i = a.regs i := by
      simp only [s, Data.set_regs_of_ne h5, Data.set_regs_of_ne h6, Data.set_regs_of_ne h7]
    have hframeS : TerminalScratchFrame a s := TerminalScratchFrame.of_memory_eq
      (fun i hi => hsRegs i (by rintro rfl; exact (by decide : ¬ TerminalInputRegister 5) hi)
        (by rintro rfl; exact (by decide : ¬ TerminalInputRegister 6) hi)
        (by rintro rfl; exact (by decide : ¬ TerminalInputRegister 7) hi)) rfl
    have hs0 := (hsRegs 0 (by decide) (by decide) (by decide)).trans (haRegs 0 (by decide))
    have hs1 := (hsRegs 1 (by decide) (by decide) (by decide)).trans hx1
    have hs2 := (hsRegs 2 (by decide) (by decide) (by decide)).trans ha2
    have hs3 := (hsRegs 3 (by decide) (by decide) (by decide)).trans ((haRegs 3 (by decide)).trans hx3)
    have hs4 := (hsRegs 4 (by decide) (by decide) (by decide)).trans ((haRegs 4 (by decide)).trans hx4)
    have hs5 : s.regs 5 = 2 ^ (depth + 1) := Data.set_regs_self ..
    have hs7 : s.regs 7 = 1 := by simp [s, Data.set_regs]
    have hsHead : s.mem (s.regs 0) = row.precedingStage := by
      have hfit : Fits W row.precedingStage :=
        (decodedNodeOfTrace_stage stage ρ).symm ▸ directRootWidthIndex hdegree
      have hGet : row.words[0]? = some row.precedingStage := rfl
      have hb := directRootHeader_get (i := 0) (by rw [DecodedNode.length_words]; omega) hGet hWord
      rw [Nat.add_zero, Nat.mod_eq_of_lt hfit] at hb
      exact hs0.symm ▸ hb
    obtain ⟨b, hb, hbRegs, hb3, hb5, hb8, hb10, hb11, hb12, hbMem⟩ :=
      terminalSelectBranch_exec_bounded (L := L) s ν row hs1 hs3 hs5 hs7 hsHead
        (decodedNodeOfTrace_stage stage ρ)
        (by rw [hs0]; exact hxFit.of_le (by dsimp [fullSpan]; omega))
        (by rw [hs0]; dsimp [fullSpan] at hxBound; omega) hcount
    rcases hsplit : splitTerminalIndex depth ν with ⟨side, childIndex⟩
    simp only [hsplit] at hb3 hb10 hb12
    have hframeB : TerminalScratchFrame s b := TerminalScratchFrame.of_memory_eq
      (fun i hi => hbRegs i (Or.inr (terminalInputRegister_ge hi))) hbMem
    have hframeXB := (hframeA.trans hframeS).trans hframeB
    have hb0 := (hbRegs 0 (by decide)).trans hs0
    have hb1 := (hbRegs 1 (by decide)).trans hs1
    have hb2 := (hbRegs 2 (by decide)).trans hs2
    have hb4 := (hbRegs 4 (by decide)).trans hs4
    have hb7 := (hbRegs 7 (by decide)).trans hs7
    have hbSpan : 9 + 5 * (jStar + depth) ≤ b.regs 1 := by rw [hb1, nodeWorkspaceWords]; omega
    have hbLength := hLength.trans hb1.symm
    have hbWords : Block.HoldsList (b.regs 0) (wideRootWorkspaceWords W (.node row l r)) b.mem := by
      rw [hb0, hbMem]; exact hWord
    have hbReady := rootReady_of_scratchFrame hxReady hframeXB
    have hbFrontier := TerminalArithmeticFrontier.of_frame hxFrontier hframeXB
    have hNode := (canonicalFunctionalWorkspace (depth + 1) hstages hnodes (ρ, left, right)).2.2.1
    obtain ⟨c, hc, hc4, hcRegs, hframeC⟩ :=
      directRootChildStep_execBounded (L := L) stage ρ l r side ζ b hNode hb8 hb10 hb4 hbSpan hbLength
        (by rw [hb0, hb1]; exact hxFit) (by rw [hb0, hb1]; exact hxBound) hbWords
        (by rw [hb0, hb1]; exact hbReady) hbFrontier
    have hDepthFit : Fits W depth := hcount.of_le
      ((Nat.lt_two_pow_self (n := depth)).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨d, hd, hd0, hd1, hd2, hdRegs, hdMem⟩ :=
      terminalAdvance_exec c ((hcRegs 2 (by decide)).trans hb2)
        ((hcRegs 7 (by decide)).trans hb7) hDepthFit
    have hdBase : d.regs 0 = directEntryChildBase (x.regs 0) jStar depth side :=
      (hd0.trans ((hcRegs 12 (by decide)).trans hb12)).trans (by rw [hs0]; rfl)
    have hdSpan := hd1.trans ((hcRegs 11 (by decide)).trans hb11)
    have hd3 := (hdRegs 3 (by decide)).trans ((hcRegs 3 (by decide)).trans hb3)
    have hd4 := (hdRegs 4 (by decide)).trans hc4
    have hframeD : TerminalScratchFrame c d := TerminalScratchFrame.of_memory_eq
      (fun i hi => hdRegs i (by have := terminalInputRegister_ge hi; omega)) hdMem
    have hframeXD := hframeXB.trans (hframeC.trans hframeD)
    have hchildlo : x.regs 0 ≤ d.regs 0 := by rw [hdBase]; unfold directEntryChildBase; omega
    have hchildhi : d.regs 0 + d.regs 1 ≤ x.regs 0 + fullSpan := by
      rw [hdBase, hdSpan]
      unfold directEntryChildBase fullSpan
      rw [nodeWorkspaceWords]
      cases side <;> simp <;> omega
    have hchildReady := root_arithmetic_child (rootReady_of_scratchFrame hxReady hframeXD)
      (by simpa only [Nat.succ_sub_one] using hchildWidth) hchildlo hchildhi
    have hchildDeg : stageFieldDegree (jStar + depth) < W := by
      unfold stageFieldDegree at *
      omega
    have hchildTraceValid := hstages.2.2.2
    have hchildTraceNodes := hnodes.2.2
    let child := if side then right else left
    have hchildPath : decodedPathOfTrace depth child = if side then r else l := by
      cases side <;> rfl
    have hchildFits : ∀ v ∈ (if side then r else l).workspaceWords, Fits W v := by
      rw [← hchildPath]
      exact entry_decoded_path_words_fit depth child (by simpa only [Nat.succ_sub_one] using hchildWidth)
        hchildDeg.le
    have hchildWords := direct_entry_child_workspace side hshape hWord hchildFits
    have hdWords : HasWorkspaceWords d.mem (d.regs 0) (decodedPathOfTrace depth child).workspaceWords := by
      rw [hchildPath]
      intro i hi
      have hLen : (if side then r else l).workspaceWords.length = nodeWorkspaceWords jStar depth := by
        obtain ⟨_, _, hLeft, hRight⟩ := hshape
        cases side
        · exact entry_path_shape_words hLeft
        · exact entry_path_shape_words hRight
      have hlt : d.regs 0 + i < x.regs 0 + fullSpan := by rw [hLen] at hi; omega
      rw [split_root_memory hframeXD hxReady (by omega) hlt, hdBase]
      exact hchildWords.get i hi
    have hdFrontier := TerminalArithmeticFrontier.of_frame hxFrontier hframeXD
    have hdDegreeBound : d.regs 14 + stageFieldDegree (jStar + depth) < L := by
      have hD := hdFrontier.modAddress
      change d.regs 14 + stageFieldDegree (jStar + depth + 1) < L at hD
      unfold stageFieldDegree at *
      omega
    obtain ⟨y, hy, hy4, hyFrame, _⟩ :=
      decodedTerminalFunctionalCode_execBounded depth hchildTraceValid hchildTraceNodes child childIndex
        (childWeightFormula stage ρ side ζ) d hdSpan hd2 hd3 hd4
        (hxFit.of_le (by rwa [← hdSpan])) (hcount.of_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
        (by rw [← hdSpan]; exact hchildhi.trans hxBound) hdDegreeBound hdFrontier.writeEnd hdWords
        hchildReady
    have hdExec : ExecBounded W L terminalAdvance c d 3 := ExecBounded.of_execWithin_regOnly (by decide) hd
    refine ⟨y, (ha.seq (ExecBounded.branch_pos hcond (hs.seq (hb.seq (hc.seq (hdExec.seq hy)))))).mono ?_,
      ?_, hframeXD.trans hyFrame⟩
    · simp only [directDecodedTerminalFunctionalBudget]
      omega
    · rwa [terminalWeight_step stage ρ left right ν ζ side childIndex hsplit]

end DesignPIR.Lib.RTwoTime
