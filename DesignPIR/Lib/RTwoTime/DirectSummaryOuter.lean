import DesignPIR.Lib.RTwoTime.DirectSummaryPrepare
import DesignPIR.Lib.RAddr.WideDirectRoot
import DesignPIR.Lib.TwoServers.WideSummarySetup

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers RamKit RAddr Summaries SummariesAlt Tables

private def directSummaryOuterBank (i : Fin 93) : Fin 160 :=
  ⟨64 + i.val, by have := i.isLt; omega⟩

private theorem directSummaryOuterBank_inj : Function.Injective directSummaryOuterBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private def directSummaryHighArgs : Code Basis.standard 160 :=
  .seq (.op (.copy 154 58)) (.op (.copy 155 59))

/-- Prepare and run the terminal summary loop, with the high two words copied
after the modulus and interpreter stack setup. -/
noncomputable def directSummaryOuterCode (jStar : ℕ)
    (scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83)
    (eval : Code Basis.standard 83) : Code Basis.standard 160 :=
  .seq (wideSummarySetupCode jStar) <|
    .seq wideSummaryMemoryCode <|
      .seq directSummaryHighArgs ((directSummaryCode jStar scatter eval).rename directSummaryOuterBank)

def directSummaryOuterTime (J jStar evalTime : ℕ) : ℕ :=
  31 + (wideSummaryMemoryTime J + (2 + directSummaryTime J jStar evalTime))

set_option maxHeartbeats 2400000 in
/-- Initialize the legacy summary workspace and pass both halves of the root data to
the bounded summary producer. The retained terminal data and server input lie below the
summary output. -/
theorem directSummaryOuterCode_execBounded {W L J jStar base evalTime : ℕ}
    {T : TwoBuild.Truncation J jStar} {p : TabulationPair F2 T.labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 160}
    {scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83} {eval : Code Basis.standard 83}
    (hCut : 1 ≤ jStar) (hJ : jStar ≤ J) (hWidth : lagrangeWidth J ≤ 2 * W)
    (hCutWidth : lagrangeWidth jStar ≤ W) (hDegree : stageFieldDegree J < W)
    (hSummary : summaryLength jStar 2 ≤ W)
    (h5 : x.regs 5 = 1) (h11 : x.regs 11 = J) (h14 : x.regs 14 = truncationBlocks J jStar)
    (h29 : x.regs 29 = base)
    (hMask : twoWordValue W (x.regs 26) (x.regs 58) = finsetPositionMask (T.labels.path p.1).sharedPositions)
    (hShared : twoWordValue W (x.regs 27) (x.regs 59) = wordOfBits (summarySharedBits p.2))
    (hMaskFit : Fits W (x.regs 26)) (hSharedFit : Fits W (x.regs 27))
    (hQuery : 3 + (pack W q).length ≤ base) (hPack : Block.HoldsList 3 (pack W q) x.mem)
    (hPos : x.regs 24 + TwoSummaryPositionWords J jStar ≤ base)
    (hPositions : TwoSummaryPositionsAt (x.regs 24) (T.labels.path p.1) x.mem)
    (hFit : Fits W (twoSummaryWorkspaceEnd J jStar base))
    (hBelow : twoSummaryWorkspaceEnd J jStar base ≤ L)
    (hLoop : let ws := twoSummaryWorkspace J jStar base (x.regs 30) (x.regs 24)
      DirectSummaryScatterSpec W L ws p scatter ∧ DirectSummaryEvalSpec W L evalTime ws T p q ready eval ∧
      (∀ mem, (∀ a < base, mem a = x.mem a) → EntryModuliAt ws.moduli J mem → ready mem) ∧
      (∀ mem mem', ready mem →
        (∀ a, OutsideWords ws.scratch ws.scratchWords a → mem' a = mem a) → ready mem') ∧
      ∀ mem a v, ready mem → base ≤ a → a < base + truncationBlocks J jStar →
        Fits W v → ready (Function.update mem a v)) :
    ∃ y, ExecBounded W L (directSummaryOuterCode jStar scatter eval) x y
        (directSummaryOuterTime J jStar evalTime) ∧
      (∀ ν : Fin (truncationBlocks J jStar), y.mem (base + ν.val) =
        (TwoBuild.bitCode ((TwoBuild.summaries T p ν).summarize
          (fun u => q (TwoBuild.queryCoord J u)))).val) ∧
      (∀ a < base, y.mem a = x.mem a) ∧
      ∀ r : Fin 160, r.val < 32 ∨ r = 58 ∨ r = 59 → y.regs r = x.regs r := by
  let d := truncationBlocks J jStar
  let first := base + d
  let slot := twoSummarySlotWords J
  let ws := twoSummaryWorkspace J jStar base (x.regs 30) (x.regs 24)
  obtain ⟨hScatter, hEval, hReady, hStable, hStore⟩ := hLoop
  have hJ1 := hCut.trans hJ
  have hJC : J ≤ J ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hJ1 (show 1 ≤ 3 by decide)
  have hroom : J + 1 + stageFieldDegree J < slot := by
    change J + 1 + 4 * (J + 1) < 2 ^ (64 * J ^ 3)
    exact (show J + 1 + 4 * (J + 1) ≤ 64 * J ^ 3 by omega).trans_lt Nat.lt_two_pow_self
  have hFit' : Fits W (first + 5 * slot) := hFit
  have hSlot := hFit'.of_le (show slot ≤ first + 5 * slot by omega)
  have hSetupWide : Fits W (2 ^ (J + 1)) := hSlot.of_le (Nat.pow_le_pow_right two_pos (by omega))
  have hSetupCap : Fits W (J * (J - 1)) := hSlot.of_le (by
    have h := (Nat.mul_le_mul_left J (Nat.sub_le J 1)).trans (show J * J ≤ J ^ 3 by
      rw [← pow_two]
      exact Nat.pow_le_pow_right hJ1 (by decide))
    exact (h.trans (by omega : J ^ 3 ≤ 64 * J ^ 3)).trans Nat.lt_two_pow_self.le)
  have hSetupDegree : Fits W (stageFieldDegree jStar) := hSlot.of_le (by
    unfold stageFieldDegree at hroom ⊢
    omega)
  have hSetupCount : Fits W (twoSummaryCount jStar) := hSlot.of_le (twoSummary_count_le_slot hJ1 hJ)
  have hEnd : Fits W (x.regs 29 + d + 5 * slot) := h29.symm ▸ hFit'
  obtain ⟨a, ha, ha64, ha65, ha66, ha67, ha140, ha141, ha142, ha143, ha144, ha145, ha146, ha147,
    ha148, ha149, ha150, ha151, ha152, ha157, ha32, ha33, haMem, haRegs⟩ :=
    wideSummarySetupCode_execBounded (L := L) hJ1 h5 h11 h14 hSetupCount hSetupDegree hSetupWide
      hSetupCap hEnd hroom
  simp only [h29] at ha64 ha141 ha142 ha143 ha144 ha145 ha32
  obtain ⟨b, hb, hbMod, hbZero, hbMem, hbRegs⟩ := wideSummaryMemoryCode_execBounded
    (L := L) (J := J) (first := first) hDegree hFit' hBelow hroom
    ((haRegs 5 (by decide)).trans h5) ha32 ha33 ha141 ha145 ha157
  let c := (b.set 154 (b.regs 58)).set 155 (b.regs 59)
  have hc : ExecBounded W L directSummaryHighArgs b c 2 := by
    let z := b.set 154 (b.regs 58)
    have h₁ : ExecBounded W L (.op (.copy 154 58) : Code Basis.standard 160) b z 1 :=
      ExecBounded.copy
    have h : z.regs 59 = b.regs 59 := Data.set_regs_of_ne (by decide) _
    have h₂ : ExecBounded W L (.op (.copy 155 59) : Code Basis.standard 160) z (z.set 155 (z.regs 59)) 1 :=
      ExecBounded.copy
    rw [h] at h₂
    exact h₁.seq h₂
  have hcFrame (r : Fin 160) (h154 : r ≠ 154) (h155 : r ≠ 155) :
      c.regs r = b.regs r :=
    (Data.set_regs_of_ne h155 _).trans (Data.set_regs_of_ne h154 _)
  have hcMem : c.mem = b.mem := rfl
  have keep (r : Fin 160) (hr : 64 ≤ r.val) (hr' : r.val < 154) : c.regs r = a.regs r :=
    (hcFrame r (by rintro rfl; omega) (by rintro rfl; omega)).trans (hbRegs r (Or.inr hr) hr')
  have hBefore (i : ℕ) (hi : i < base) : c.mem i = x.mem i := by
    rw [hcMem]
    exact (hbMem i (hi.trans_le (Nat.le_add_right _ _))).trans (congrFun haMem i)
  have hMaskLo : x.regs 26 = finsetPositionMask (T.labels.path p.1).sharedPositions % 2 ^ W := by
    rw [← hMask, twoWordValue_low hMaskFit]
  have hMaskHi : x.regs 58 = finsetPositionMask (T.labels.path p.1).sharedPositions / 2 ^ W := by
    rw [← hMask, twoWordValue_high hMaskFit]
  have hWordLo : x.regs 27 = wordOfBits (summarySharedBits p.2) % 2 ^ W := by
    rw [← hShared, twoWordValue_low hSharedFit]
  have hWordHi : x.regs 59 = wordOfBits (summarySharedBits p.2) / 2 ^ W := by
    rw [← hShared, twoWordValue_high hSharedFit]
  have ha58 : a.regs 58 = x.regs 58 := ha.regs_eq (by simp [wideSummarySetupCode, Code.Preserves, Op.dest, Op.bin])
  have ha59 : a.regs 59 = x.regs 59 := ha.regs_eq (by simp [wideSummarySetupCode, Code.Preserves, Op.dest, Op.bin])
  have hb58 : b.regs 58 = x.regs 58 := (hb.regs_eq (by decide)).trans ha58
  have hb59 : b.regs 59 = x.regs 59 := (hb.regs_eq (by decide)).trans ha59
  let v := c.comap directSummaryOuterBank
  let u := v.comap (summaryWordsBank 83)
  have hFixed : DirectSummaryFixed (J := J) W ws (finsetPositionMask (T.labels.path p.1).sharedPositions)
      (wordOfBits (summarySharedBits p.2)) u := by
    refine ⟨⟨(keep 140 (by decide) (by decide)).trans ha140, (keep 141 (by decide) (by decide)).trans ha141,
      (keep 142 (by decide) (by decide)).trans ha142, (keep 143 (by decide) (by decide)).trans ha143,
      (keep 144 (by decide) (by decide)).trans ha144, (keep 145 (by decide) (by decide)).trans ha145,
      (keep 146 (by decide) (by decide)).trans ha146, (keep 147 (by decide) (by decide)).trans (ha147.trans hMaskLo),
      (keep 148 (by decide) (by decide)).trans (ha148.trans hWordLo), (keep 149 (by decide) (by decide)).trans ha149,
      (keep 150 (by decide) (by decide)).trans ha150, (keep 151 (by decide) (by decide)).trans ha151,
      (keep 152 (by decide) (by decide)).trans ha152⟩, ?_, ?_⟩
    · change c.regs 154 = _
      exact (Data.set_regs_of_ne (by decide : (154 : Fin 160) ≠ 155) _).trans
        ((Data.set_regs_self _ _ _).trans (hb58.trans hMaskHi))
    · change c.regs 155 = _
      exact (Data.set_regs_self _ _ _).trans (hb59.trans hWordHi)
  have hBounds : DirectSummaryBounds W L J jStar base ws q :=
    directSummaryBounds_of_workspace (tree := x.regs 30) q hCut hJ hWidth hCutWidth hSummary
      hQuery hPos hFit hBelow
  have hcReady : DirectSummaryReady W ws p q ready u := by
    refine ⟨hFixed, hReady _ hBefore (hcMem.symm ▸ hbMod), ?_, ?_, ?_⟩
    · intro i
      change c.mem (3 + i.val) = _
      have hi : i.val < (pack W q).length := i.isLt
      exact (hBefore _ (by omega)).trans (hPack i)
    · intro ν i
      change c.mem (x.regs 24 + ν.val * lagrangeWidth jStar + i.val) = _
      have hmul := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
      rw [Nat.succ_mul] at hmul
      have hi : i.val < lagrangeWidth jStar := i.isLt
      change x.regs 24 + truncationBlocks J jStar * lagrangeWidth jStar ≤ base at hPos
      rw [hBefore _ (by omega)]
      exact hPositions ν i
    · intro i hi
      change Fits W (c.mem (first + 3 * slot + i))
      have hz : b.mem (first + 3 * slot + i) = 0 := hbZero i hi
      rw [hcMem, hz]
      exact fits_zero W
  have hvBase : v.regs 0 = base := (keep 64 (by decide) (by decide)).trans ha64
  have hvD : v.regs 1 = d := (keep 65 (by decide) (by decide)).trans ha65
  have hvCount : v.regs 2 = twoSummaryCount jStar := (keep 66 (by decide) (by decide)).trans ha66
  have hvDegree : v.regs 3 = stageFieldDegree jStar := (keep 67 (by decide) (by decide)).trans ha67
  obtain ⟨y, hy, ⟨hySummaries, hyMem⟩, hyKeep⟩ := TreeMain.execBounded_rename_post
    (x := c) directSummaryOuterBank_inj (Q := fun z =>
      (∀ ν : Fin d, z.mem (base + ν.val) =
        (TwoBuild.bitCode ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord J u)))).val) ∧
      SummaryWordsFrame v z base d ws.scratch ws.scratchWords) (by
        obtain ⟨z, hz, hzOut, hzMem, _⟩ :=
          directSummaryCode_execBounded hScatter hEval hStable hStore hBounds hvBase hvD hvCount hvDegree hcReady
        exact ⟨z, hz, hzOut, hzMem⟩)
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)), hySummaries, ?_, ?_⟩
  · intro i hi
    exact (hyMem i (Or.inl hi) (Or.inl (hi.trans_le (Nat.le_add_right _ _)))).trans (hBefore i hi)
  · intro r hr
    have hr64 : r.val < 64 := by
      rcases hr with h | rfl | rfl <;> omega
    have hOut : ∀ i, directSummaryOuterBank i ≠ r := by
      intro i he
      have hv := congrArg Fin.val he
      change 64 + i.val = r.val at hv
      omega
    refine (hyKeep r hOut).trans ((hcFrame r (by rintro rfl; omega) (by rintro rfl; omega)).trans ?_)
    rcases hr with h | rfl | rfl
    · exact (hbRegs r (Or.inl h) (by omega)).trans (haRegs r h)
    · exact hb58
    · exact hb59

end DesignPIR.Lib.RTwoTime
