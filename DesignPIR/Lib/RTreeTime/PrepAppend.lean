import DesignPIR.Lib.RAddr.MemoryWindow
import DesignPIR.Lib.RTreeTime.PermuteLeaf
import DesignPIR.Lib.RTreeTime.PrepFold
import DesignPIR.Lib.RTreeTime.Shape
import DesignPIR.Lib.TreeClient.TraversalBounds

/-! Install one locally prepared leaf in the common packed output. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts TreeServers RamKit

/-- Run the local preparation in a private window and install it in the common layout. -/
def prepLeafAppendCode {r s : ℕ} (leafBank : Fin (r + 2) → Fin s)
    (copyBank : Fin 24 → Fin s) (localCode : Code Basis.standard r) : Code Basis.standard s :=
  .seq ((RAddr.rebaseCode localCode).rename leafBank) (permutePackedLeafCode copyBank)

/-- A local bounded execution and its addressed output give the next common packed prefix.
The caller supplies the already initialized window, and the source and destination metadata. -/
theorem prepLeafAppendCode_execBounded
    {r s W B L window localOut dstBase dstOffset c d μ length T : ℕ}
    {localCode : Code Basis.standard r} {localInput localResult : Data r}
    {src : Bits (c * 2 ^ (d * μ))} {dst : Bits length} {x : Data s}
    (leafBank : Fin (r + 2) → Fin s) (copyBank : Fin 24 → Fin s)
    (hLeafBank : leafBank.Injective) (hCopyBank : copyBank.Injective)
    (hSep : ∀ i j, leafBank i ≠ copyBank j)
    (heLocal : ExecBounded W L localCode localInput localResult T)
    (hLocal : Block.HoldsList (localOut + 1) (pack W src) localResult.mem)
    (hLocalEnd : localOut + (pack W src).length < L)
    (hWindow : RAddr.WindowMatches window L localInput (x.comap leafBank))
    (hWindowEnd : window + L ≤ B) (hB : B ≤ 2 ^ W)
    (hW : 0 < W) (hc : 0 < c) (hd : 0 < d) (hμ : 0 < μ)
    (hSrcBase : x.regs (copyBank 0) = window + localOut + 1)
    (hDstBase : x.regs (copyBank 1) = dstBase)
    (hOffset : x.regs (copyBank 2) = dstOffset)
    (hComponents : x.regs (copyBank 3) = c)
    (hBlocks : x.regs (copyBank 4) = d)
    (hSummary : x.regs (copyBank 5) = μ)
    (hDst : Block.HoldsList dstBase (pack W dst) x.mem)
    (hDstEnd : dstBase + (pack W dst).length ≤ window)
    (hRegion : dstOffset + c * 2 ^ (d * μ) ≤ length) (hFit : Fits W length) :
    ∃ y, ExecBounded W B (prepLeafAppendCode leafBank copyBank localCode) x y
        (2 * T + (32 * (d + 1) * (c * 2 ^ (d * μ)) + 32)) ∧
      Block.HoldsList dstBase
        (pack W (overwritePackedRegion dst dstOffset (src ∘ reverseRegionOffsets c d μ))) y.mem ∧
      (∀ a, (a < window ∨ window + L ≤ a) →
        a ∉ (Block.mk dstBase (pack W dst).length).footprint → y.mem a = x.mem a) ∧
      ∀ i, (∀ j, leafBank j ≠ i) → (∀ j, copyBank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨z, hz, ⟨hzWindow, hzMem⟩, hzRegs⟩ := TreeMain.execBounded_rename_post (x := x) hLeafBank
    (RAddr.execBounded_rebase heLocal (hWindowEnd.trans hB) hWindow)
  have hSrc : Block.HoldsList (window + localOut + 1) (pack W src) z.mem := by
    intro i
    have hiWord : i.val < (pack W src).length := i.isLt
    have hi : localOut + 1 + i.val < L := by omega
    change z.mem (window + localOut + 1 + i.val) = _
    rw [show window + localOut + 1 + i.val = window + (localOut + 1 + i.val) by omega]
    exact (hzWindow.mem _ hi).trans (hLocal.get _ i.isLt)
  have hDst' : Block.HoldsList dstBase (pack W dst) z.mem :=
    hDst.frame fun a _ hi => hzMem a (Or.inl (hi.trans_le hDstEnd))
  have hBlocksDisjoint : Disjoint (Block.mk (window + localOut + 1) (pack W src).length).footprint
      (Block.mk dstBase (pack W dst).length).footprint := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    rw [Block.mem_footprint] at ha hb
    exact (not_lt_of_ge ((Nat.le_add_right window _).trans ((Nat.le_add_right _ _).trans ha.1)))
      (hb.2.trans_le hDstEnd)
  have hLocalEnd' : window + localOut + 1 + (pack W src).length ≤ B := by omega
  have hPreserve (j : Fin 24) : z.regs (copyBank j) = x.regs (copyBank j) :=
    hzRegs _ (fun i => hSep i j)
  obtain ⟨y, hy, hOut, hyMem, _, hyRegs⟩ := permutePackedLeafCode_execBounded copyBank hCopyBank
    hW hc hd hμ ((hPreserve 0).trans hSrcBase) ((hPreserve 1).trans hDstBase)
    ((hPreserve 2).trans hOffset) ((hPreserve 3).trans hComponents) ((hPreserve 4).trans hBlocks)
    ((hPreserve 5).trans hSummary) hSrc hDst' hRegion hFit hBlocksDisjoint hLocalEnd'
    (hDstEnd.trans (Nat.le_add_right ..) |>.trans hWindowEnd) hB
  exact ⟨y, (hz.mono_bound hWindowEnd).seq hy, hOut, fun a ha hb => (hyMem a hb).trans (hzMem a ha),
    fun i hi hj => (hyRegs i hj).trans (hzRegs i hi)⟩

/-- Reinterpret a local low-first table using the exact component and summary dimensions. -/
noncomputable def treeLeafLegacyBits {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (db : Bits n) :
    Bits (timingTreeLeafStorage (firstTreeStage n) jStar (treeParentLevel b)) :=
  fun i => (treeLegacy n t jStar hn ht hStar hJ).prep b db
    (Fin.cast (treeLegacy_storageLength n t jStar hn ht hStar hJ b).symm i)

theorem pack_treeLeafLegacyBits {n t jStar W : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (db : Bits n) :
    pack W (treeLeafLegacyBits hn ht hStar hJ b db) =
      pack W ((treeLegacy n t jStar hn ht hStar hJ).prep b db) := by
  unfold treeLeafLegacyBits
  exact TreeClient.pack_cast_bits W (treeLegacy_storageLength n t jStar hn ht hStar hJ b)
    ((treeLegacy n t jStar hn ht hStar hJ).prep b db)

/-- At a canonical leaf, permutation of the region digits is the exact high-first table
used by the common scheme. -/
theorem tree_layout_table_eq_permuted {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (db : Bits n) :
    let level := treeParentLevel b
    let J := firstTreeStage n
    let c := (depirLevelBounds J jStar (level + 1)).componentCount
    let d := truncationBlocks (J - level * jStar) jStar
    let μ := summaryLength jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog)
    (treeLayout n t jStar hn ht hStar hJ).table b db =
      fun i => treeLeafLegacyBits hn ht hStar hJ b db
        (reverseRegionOffsets c d μ
          (Fin.cast (treeLegacy_storageLength n t jStar hn ht hStar hJ b) i)) :=
  rfl

end DesignPIR.Lib.RTreeTime
