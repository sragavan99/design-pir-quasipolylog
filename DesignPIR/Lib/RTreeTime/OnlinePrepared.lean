import DesignPIR.Lib.RTreeTime.OnlineMemory
import DesignPIR.Lib.RTreeTime.OnlineProbe

/-! Read a translated leaf from the physical packed input after the existing scratch routine. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild

/-- Supply the physical summary base and the leaf's logical bit offset before the weighted read. -/
def commonOnlineProbeAfterGapCode {r : ℕ}
    (native : Fin 18 → Fin r) (leafBitOffset : Fin (r + 3)) : Code Basis.standard (r + 3) :=
  let realBank := (Fin.castAdd 3) ∘ native
  .seq (.op (.copy (realBank 5) leafBitOffset)) <|
  .seq (.op (.bin .add (realBank 11) (realBank 11) gapSizeReg))
    (commonPackedOnlineProbeCode.rename realBank)

/-- Read the unchanged physical common input using summaries left in the relocated scratch.
The old preparation's register and memory results suffice after translating its summary base. -/
theorem common_online_probe_after_gap_execBounded
    {r W L virtualLimit start gap C d μ base summaryBase bitOffset total : ℕ}
    {x : Data r} {y : Data (r + 3)}
    (native : Fin 18 → Fin r) (hNative : native.Injective)
    (leafBitOffset : Fin (r + 3))
    (hxy : MemoryGapMatches start gap virtualLimit x y)
    (slot : Fin C) (h : Fin d → Bits μ) (stored : Bits total) (weight : F2)
    (hIndex : bitOffset + timingTabulationIndex slot.val h < total)
    (hW : 0 < W) (hd : 0 < d)
    (hFitVirtual : Fits W (virtualLimit + gap)) (hLimit : virtualLimit + gap ≤ L)
    (hBaseBelow : start ≤ summaryBase) (hSummaryBelow : summaryBase + d ≤ virtualLimit)
    (hBitOffset : y.regs leafBitOffset = bitOffset)
    (hBase : x.regs (native 0) = base) (hSlot : x.regs (native 1) = slot.val)
    (hSize : x.regs (native 2) = 2 ^ (d * μ)) (hWeight : x.regs (native 10) = weight.val)
    (hSummaryBase : x.regs (native 11) = summaryBase) (hCount : x.regs (native 12) = d)
    (hWidth : x.regs (native 13) = μ)
    (hFit : Fits W total) (hRegion : Fits W (2 ^ (d * μ)))
    (hAddr : Fits W (base + packedWordCount W total))
    (hBelow : base + packedWordCount W total ≤ L)
    (hmem : Block.HoldsList base (pack W stored) y.mem)
    (hSummary : ∀ ν : Fin d, x.mem (summaryBase + ν.val) = (leafSummaryCode (h ν)).val) :
    ∃ z, ExecBounded W L (commonOnlineProbeAfterGapCode native leafBitOffset) y z (9 * d + 21) ∧
      z.regs ((native 4).castAdd 3) =
        (weight * stored ⟨bitOffset + timingTabulationIndex slot.val h, hIndex⟩).val ∧
      z.mem = y.mem ∧
      ∀ i, (∀ j, (native j).castAdd 3 ≠ i) → z.regs i = y.regs i := by
  let bank := (Fin.castAdd 3) ∘ native
  have hBank : bank.Injective := (Fin.castAdd_injective _ _).comp hNative
  have hDistinct {i j : Fin 18} (hij : i ≠ j) : bank i ≠ bank j := fun h => hij (hBank h)
  let a := y.set (bank 5) bitOffset
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy (bank 5) leafBitOffset)) y a 1 := by
    simpa only [a, hBitOffset] using (ExecBounded.copy (x := y) (d := bank 5) (s := leafBitOffset))
  have haBase : a.regs (bank 11) = summaryBase :=
    (Data.set_regs_of_ne (hDistinct (by decide)) _).trans ((hxy.regs (native 11)).trans hSummaryBase)
  have haGap : a.regs gapSizeReg = gap := by
    have hne : gapSizeReg ≠ bank 5 := by
      intro e
      have e' : r = (native 5).val := congrArg Fin.val e
      exact (Nat.ne_of_gt (native 5).isLt) e'
    exact (Data.set_regs_of_ne hne _).trans hxy.size_eq
  let v := a.set (bank 11) (summaryBase + gap)
  have hFullSummary : summaryBase + gap + d ≤ virtualLimit + gap := by omega
  have hvBaseFits : Fits W (summaryBase + gap) := hFitVirtual.of_le (by omega)
  have hv : ExecBounded (B := Basis.standard) W L
      (.op (.bin .add (bank 11) (bank 11) gapSizeReg)) a v 1 := by
    simpa only [v, BinOp.eval, haBase, haGap] using
      (ExecBounded.bin (f := .add) (x := a) (d := bank 11) (i := bank 11) (j := gapSizeReg)
        (show Fits W (BinOp.add.eval (a.regs (bank 11)) (a.regs gapSizeReg)) by
          simpa only [BinOp.eval, haBase, haGap] using hvBaseFits))
  have hFrame (i : Fin 18) (h₁ : i ≠ 5) (h₂ : i ≠ 11) :
      v.regs (bank i) = x.regs (native i) :=
    (Data.set_regs_of_ne (hDistinct h₂) _).trans
      ((Data.set_regs_of_ne (hDistinct h₁) _).trans (hxy.regs (native i)))
  have hWords (ν : Fin d) : v.mem (summaryBase + gap + ν.val) = (leafSummaryCode (h ν)).val := by
    have haVirtual : summaryBase + ν.val < virtualLimit := by have := ν.isLt; omega
    have he : addressWithGap start gap (summaryBase + ν.val) = summaryBase + gap + ν.val := by
      rw [addressWithGap, ite_eq_right (by omega)]
      ac_rfl
    exact (he ▸ hxy.mem _ haVirtual).trans (hSummary ν)
  obtain ⟨z, hz, ⟨hzBit, hzMem⟩, hzFrame⟩ :=
    TreeMain.execBounded_rename_post (x := v) hBank
      (Q := fun q : Data 18 => q.regs 4 =
        (weight * stored ⟨bitOffset + timingTabulationIndex slot.val h, hIndex⟩).val ∧ q.mem = y.mem)
      (common_packed_online_probe_execBounded (x := v.comap bank) (summaryBase := summaryBase + gap)
        slot h stored weight hIndex hW hd
        ((hFrame 0 (by decide) (by decide)).trans hBase)
        ((hFrame 1 (by decide) (by decide)).trans hSlot)
        ((hFrame 2 (by decide) (by decide)).trans hSize)
        (show v.regs (bank 5) = bitOffset from
          (Data.set_regs_of_ne (hDistinct (i := 5) (j := 11) (by decide)) _).trans
            (Data.set_regs_self ..))
        ((hFrame 10 (by decide) (by decide)).trans hWeight)
        (Data.set_regs_self ..) ((hFrame 12 (by decide) (by decide)).trans hCount)
        ((hFrame 13 (by decide) (by decide)).trans hWidth)
        hFit hRegion hAddr hBelow (hFitVirtual.of_le hFullSummary) (hFullSummary.trans hLimit) hmem hWords)
  refine ⟨z, (ha.seq (hv.seq hz)).mono (by omega), hzBit, hzMem, ?_⟩
  intro i hi
  exact (hzFrame i hi).trans
    ((Data.set_regs_of_ne (hi 11).symm _).trans (Data.set_regs_of_ne (hi 5).symm _))

end DesignPIR.Lib.RTreeTime
