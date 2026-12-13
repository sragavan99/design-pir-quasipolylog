import DesignPIR.Lib.TreeServers.SummaryOffset
import DesignPIR.Lib.TreeServers.DirectOracle

/-! Feed the prepared terminal words and decoding weight into the two leaf probes. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RamKit

private def onlineReaderBank : Fin 11 → Fin 18 := Fin.castAdd 7
private def onlineSummaryBank : Fin 8 → Fin 18 := ![11, 12, 13, 3, 14, 15, 16, 17]

/-- Pack the terminal words at the base in register 11 with count and width in 12 and 13.
The remaining inputs and the result use the stored probe's register layout. -/
def packedOnlineProbeCode : Code Basis.standard 18 :=
  .seq (summaryOffsetCode.rename onlineSummaryBank) (storedWeightedProbeCode.rename onlineReaderBank)

/-- The online probe reads exactly one stored bit after forming its actual terminal address. -/
theorem packed_online_probe_execBounded {W L C d μ base summaryBase : ℕ} {x : Data 18}
    (slot : Fin C) (h : Fin d → Bits μ) (stored : Bits (C * 2 ^ (d * μ))) (weight : F2)
    (hW : 0 < W) (hbase : x.regs 0 = base) (hslot : x.regs 1 = slot.val)
    (hsize : x.regs 2 = 2 ^ (d * μ)) (hweight : x.regs 10 = weight.val)
    (hSummaryBase : x.regs 11 = summaryBase) (hCount : x.regs 12 = d) (hWidth : x.regs 13 = μ)
    (hFit : Fits W (C * 2 ^ (d * μ)))
    (hAddr : Fits W (base + packedWordCount W (C * 2 ^ (d * μ))))
    (hL : base + packedWordCount W (C * 2 ^ (d * μ)) ≤ L)
    (hSummaryFit : Fits W (summaryBase + d)) (hSummaryL : summaryBase + d ≤ L)
    (hOffsetFit : Fits W (μ * d)) (hOffsetWidth : μ * d ≤ W)
    (hmem : Block.HoldsList base (pack W stored) x.mem)
    (hsummary : ∀ ν : Fin d, x.mem (summaryBase + ν.val) = (leafSummaryCode (h ν)).val) :
    ∃ y, ExecBounded W L packedOnlineProbeCode x y (8 * d + 16) ∧
      y.regs 4 = (weight * stored (finProdFinEquiv (slot, leafSummaryTupleCode h))).val ∧ y.mem = x.mem := by
  obtain ⟨a, ha, ⟨haOffset, haMem⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post (x := x) (show onlineSummaryBank.Injective by decide)
      (Q := fun s : Data 8 => s.regs 3 = (leafSummaryTupleCode h).val ∧ s.mem = x.mem)
      (summary_offset_code_execBounded h hW hSummaryBase hCount hWidth hSummaryFit hSummaryL
        hOffsetFit hOffsetWidth (show ∀ ν : Fin d,
          (x.comap onlineSummaryBank).mem (summaryBase + ν.val) = (leafSummaryCode (h ν)).val from hsummary))
  have haBase : a.regs 0 = base := (haFrame 0 (by decide)).trans hbase
  have haSlot : a.regs 1 = slot.val := (haFrame 1 (by decide)).trans hslot
  have haSize : a.regs 2 = 2 ^ (d * μ) := (haFrame 2 (by decide)).trans hsize
  have haWeight : a.regs 10 = weight.val := (haFrame 10 (by decide)).trans hweight
  have haPack : Block.HoldsList base (pack W stored) (a.comap onlineReaderBank).mem := haMem.symm ▸ hmem
  obtain ⟨y, hy, ⟨hyBit, hyMem⟩, _⟩ := TreeMain.execBounded_rename_post (x := a)
    (Fin.castAdd_injective 11 7)
    (Q := fun s : Data 11 => s.regs 4 = (weight * stored (finProdFinEquiv (slot, leafSummaryTupleCode h))).val ∧
      s.mem = a.mem)
    (stored_weighted_probe_execBounded slot (leafSummaryTupleCode h) stored weight hW
      haBase haSlot haSize haOffset haWeight hFit hAddr hL haPack)
  exact ⟨y, (ha.seq hy).mono (by omega), hyBit, hyMem.trans haMem⟩

/-- Use the already verified weighted stored probe on the frozen address at a used leaf slot. -/
theorem packed_online_probe_exec_leaf {Alphabet X I O : Type} [Fintype Alphabet]
    {W L j jStar e q a C base summaryBase : ℕ} {stage : DepirStageData j jStar} {x : Data 18}
    (layout : LeafLayout Alphabet X I O e q a C stage) (p : I × TabulationPair Alphabet stage.labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (stored : Bits (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (weight : F2) (hW : 0 < W) (hbase : x.regs 0 = base)
    (hslot : x.regs 1 = (layout.componentCoord p).val)
    (hsize : x.regs 2 = 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))
    (hweight : x.regs 10 = weight.val) (hSummaryBase : x.regs 11 = summaryBase)
    (hCount : x.regs 12 = truncationBlocks j jStar)
    (hWidth : x.regs 13 = summaryLength jStar (Fintype.card Alphabet))
    (hFit : Fits W (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))))
    (hAddr : Fits W (base + packedWordCount W
      (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)))))
    (hL : base + packedWordCount W
      (C * 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))) ≤ L)
    (hSummaryFit : Fits W (summaryBase + truncationBlocks j jStar))
    (hSummaryL : summaryBase + truncationBlocks j jStar ≤ L)
    (hOffsetFit : Fits W (summaryLength jStar (Fintype.card Alphabet) * truncationBlocks j jStar))
    (hOffsetWidth : summaryLength jStar (Fintype.card Alphabet) * truncationBlocks j jStar ≤ W)
    (hmem : Block.HoldsList base (pack W stored) x.mem)
    (hsummary : ∀ ν : Fin (truncationBlocks j jStar),
      x.mem (summaryBase + ν.val) = (leafSummaryCode (h ν)).val) :
    ∃ y, ExecBounded W L packedOnlineProbeCode x y (8 * truncationBlocks j jStar + 16) ∧
      y.regs 4 = (weight * stored (leafAddress layout (p.1, p.2, h))).val ∧ y.mem = x.mem := by
  rw [leafAddress_apply]
  exact packed_online_probe_execBounded (layout.componentCoord p) h stored weight hW hbase hslot hsize hweight
    hSummaryBase hCount hWidth hFit hAddr hL hSummaryFit hSummaryL hOffsetFit hOffsetWidth hmem hsummary

private def directScanBank : Fin 68 → Fin 76 := Fin.castAdd 8
private def directSummaryBank : Fin 8 → Fin 76 := ![68, 69, 70, 67, 71, 72, 73, 74]
private def weightedScanResult : Fin 76 := directScanBank (scanDatabaseReg 59 2)

/-- Pack the terminal summary words into the direct scanner's argument register. After
scanning the database, multiply the result in register 2 by the coefficient in register 75.
The summary base, count and width are in registers 68–70. -/
def packedDirectProbeCode (scan : Code Basis.standard 68) : Code Basis.standard 76 :=
  .seq (summaryOffsetCode.rename directSummaryBank) <|
  .seq (scan.rename directScanBank) (.op (.bin .mul weightedScanResult weightedScanResult 75))

private theorem direct_summary_bank_intersection (i : Fin 68) (j : Fin 8)
    (h : directSummaryBank j = directScanBank i) : i = 67 := by
  have hlt : (directSummaryBank j).val < 68 := by rw [h]; exact i.isLt
  have he := (show ∀ k : Fin 8, (directSummaryBank k).val < 68 → directSummaryBank k = directScanBank 67
    by decide) j hlt
  exact (Fin.castAdd_injective 68 8) (h.symm.trans he)

private theorem f2_mul_val : ∀ x y : F2, (x * y).val = x.val * y.val := by decide

/-- Execute a direct database scan on the packed terminal words, then weight its exact bit.
The scanner's theorem is invoked on the same state with the summary argument installed. -/
theorem packed_direct_probe_execBounded {W L d μ T summaryBase : ℕ} {x : Data 76}
    (scan : Code Basis.standard 68) (h : Fin d → Bits μ) (probe weight : F2)
    (hW : 0 < W) (hBase : x.regs 68 = summaryBase) (hCount : x.regs 69 = d) (hWidth : x.regs 70 = μ)
    (hWeight : x.regs 75 = weight.val) (hAddr : Fits W (summaryBase + d)) (hL : summaryBase + d ≤ L)
    (hSize : Fits W (μ * d)) (hWord : μ * d ≤ W)
    (hsummary : ∀ ν : Fin d, x.mem (summaryBase + ν.val) = (leafSummaryCode (h ν)).val)
    (hScan : ∃ y, ExecBounded W L scan
        ((x.comap directScanBank).set 67 (recordCode leafSummaryCode h).val) y T ∧
      y.regs (scanDatabaseReg 59 2) = probe.val ∧ y.mem = x.mem) :
    ∃ y, ExecBounded W L (packedDirectProbeCode scan) x y (8 * d + 6 + T) ∧
      y.regs 2 = (weight * probe).val ∧ y.mem = x.mem := by
  obtain ⟨a, ha, ⟨haOffset, haMem⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post (x := x) (show directSummaryBank.Injective by decide)
      (Q := fun s : Data 8 => s.regs 3 = (leafSummaryTupleCode h).val ∧ s.mem = x.mem)
      (summary_offset_code_execBounded h hW hBase hCount hWidth hAddr hL hSize hWord
        (show ∀ ν : Fin d, (x.comap directSummaryBank).mem (summaryBase + ν.val) =
          (leafSummaryCode (h ν)).val from hsummary))
  have haWork : a.comap directScanBank = (x.comap directScanBank).set 67 (recordCode leafSummaryCode h).val := by
    apply Data.ext
    · funext i
      by_cases hi : i = 67
      · subst i
        change a.regs 67 = (Function.update (x.comap directScanBank).regs 67 (recordCode leafSummaryCode h).val) 67
        rw [Function.update_self, packed_summary_offset]
        exact haOffset
      · change a.regs (directScanBank i) =
          (Function.update (x.comap directScanBank).regs 67 (recordCode leafSummaryCode h).val) i
        rw [Function.update_of_ne hi]
        exact haFrame (directScanBank i) (fun j he => hi (direct_summary_bank_intersection i j he))
    · exact haMem
  obtain ⟨b, hb, ⟨hbBit, hbMem⟩, hbFrame⟩ :=
    TreeMain.execBounded_rename_post (x := a) (Fin.castAdd_injective 68 8)
      (Q := fun s : Data 68 => s.regs (scanDatabaseReg 59 2) = probe.val ∧ s.mem = x.mem)
      (haWork.symm ▸ hScan)
  have hbWeight : b.regs 75 = weight.val := (hbFrame 75 (by decide)).trans
    ((haFrame 75 (by decide)).trans hWeight)
  have hbit : BinOp.mul.eval (b.regs weightedScanResult) (b.regs 75) = (weight * probe).val := by
    change b.regs weightedScanResult = probe.val at hbBit
    rw [hbBit, hbWeight, f2_mul_val, Nat.mul_comm]
    rfl
  let y := b.set weightedScanResult (weight * probe).val
  have hFit : Fits W ((weight * probe).val) :=
    (fits_one hW.ne').of_le (Nat.le_of_lt_succ (ZMod.val_lt _))
  have hy : ExecBounded W L (.op (.bin .mul weightedScanResult weightedScanResult 75)) b y 1 := by
    dsimp only [y]
    rw [← hbit]
    exact ExecBounded.bin (hbit.symm ▸ hFit)
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), ?_, hbMem⟩
  exact Data.set_regs_self _ _ _

end DesignPIR.Lib.TreeServers
