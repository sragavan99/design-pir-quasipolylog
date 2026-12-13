import DesignPIR.Lib.TreeServers.PrepRegionSource
import DesignPIR.Lib.TreeServers.RegionAssignments

/-! Read the selected terminal's mask and position row from a decoded component. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables

/-- The position rows follow the terminal answer masks in a decoded component. -/
def terminalSelectorPositionBase (geometry j jStar ordinal : ℕ) : ℕ :=
  geometry + truncationBlocks j jStar + ordinal * lagrangeWidth jStar

/-- Registers 0–3 hold the geometry base, terminal ordinal, terminal count and
cutoff width. Register 4 returns the position row base and register 5 the answer mask. -/
def terminalSelectorInputsCode : Code Basis.standard 6 :=
  .seq (.op (.bin .mul 4 1 3)) <|
  .seq (.op (.bin .add 4 2 4)) <|
  .seq (.op (.bin .add 4 0 4)) <|
  .seq (.op (.bin .add 5 0 1)) (.op (.load 5 5))

private theorem terminal_selector_bin {W L v : ℕ} {x : Data 6} {op : BinOp} {dst left right : Fin 6}
    (h : op.eval (x.regs left) (x.regs right) = v) (hFit : Fits W v) :
    ExecBounded W L (.op (.bin op dst left right)) x (x.set dst v) 1 := by
  have he := ExecBounded.bin (d := dst) (L := L) (h.symm ▸ hFit)
  rw [h] at he
  exact he

private theorem terminal_selector_inputs_exec {W L base ordinal count width : ℕ} {x : Data 6}
    (hBase : x.regs 0 = base) (hOrdinal : x.regs 1 = ordinal)
    (hCount : x.regs 2 = count) (hWidth : x.regs 3 = width)
    (hν : ordinal < count) (hFit : Fits W (base + count + ordinal * width))
    (hBelow : base + ordinal < L) :
    ∃ y, ExecBounded W L terminalSelectorInputsCode x y 5 ∧
      y.regs 4 = base + count + ordinal * width ∧
      y.regs 5 = x.mem (base + ordinal) ∧ y.mem = x.mem ∧
      ∀ k : Fin 6, k ≠ 4 → k ≠ 5 → y.regs k = x.regs k := by
  let a := x.set 4 (ordinal * width)
  let b := a.set 4 (count + ordinal * width)
  let c := b.set 4 (base + count + ordinal * width)
  let d := c.set 5 (base + ordinal)
  let y := d.set 5 (x.mem (base + ordinal))
  have haFit : Fits W (ordinal * width) := hFit.of_le (Nat.le_add_left _ _)
  have hbFit : Fits W (count + ordinal * width) := hFit.of_le (by omega)
  have hdFit : Fits W (base + ordinal) := hFit.of_le (by omega)
  have ha : ExecBounded W L (.op (.bin .mul 4 1 3) : Code Basis.standard 6) x a 1 :=
    terminal_selector_bin (by simp [BinOp.eval, hOrdinal, hWidth]) haFit
  have hb : ExecBounded W L (.op (.bin .add 4 2 4) : Code Basis.standard 6) a b 1 :=
    terminal_selector_bin (by simp [BinOp.eval, a, Data.set, hCount]) hbFit
  have hc : ExecBounded W L (.op (.bin .add 4 0 4) : Code Basis.standard 6) b c 1 :=
    terminal_selector_bin (by simp [BinOp.eval, a, b, Data.set, hBase, Nat.add_assoc]) hFit
  have hd : ExecBounded W L (.op (.bin .add 5 0 1) : Code Basis.standard 6) c d 1 :=
    terminal_selector_bin (by simp [BinOp.eval, a, b, c, Data.set, hBase, hOrdinal]) hdFit
  have hy : ExecBounded W L (.op (.load 5 5) : Code Basis.standard 6) d y 1 := by
    have he := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := d) (a := 5) (d := 5)
    simpa [a, b, c, d, y, Data.set] using he hBelow
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), ?_, ?_, rfl, ?_⟩
  · simp [y, d, c, Data.set]
  · simp [y, Data.set]
  · intro k h4 h5
    simp [y, d, c, b, a, Data.set, h4, h5]

/-- Select one terminal in the existing decoded geometry block. The banked
adapter preserves memory and every register except the two result registers. -/
theorem terminal_selector_inputs_execBounded {r W L j jStar base : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hValid : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (bank : Fin 6 → Fin r) (hBank : bank.Injective) {x : Data r}
    (hBase : x.regs (bank 0) = base) (hOrdinal : x.regs (bank 1) = ν.val)
    (hCount : x.regs (bank 2) = truncationBlocks j jStar)
    (hWidth : x.regs (bank 3) = lagrangeWidth jStar)
    (hGeometry : Block.HoldsList base
      ((decodedPathOfTrace (j - jStar) (construction.label η).val).geometryWords jStar) x.mem)
    (hFit : Fits W (base + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar))
    (hBelow : base + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar ≤ L) :
    let row := terminalSelectorPositionBase base j jStar ν.val
    ∃ y, ExecBounded W L (terminalSelectorInputsCode.rename bank) x y 5 ∧
      y.regs (bank 4) = row ∧
      y.regs (bank 5) = terminalAnswerMask ((labels.path η).terminalAnswerSet ν) ∧
      (∀ i : Fin (lagrangeWidth jStar), y.mem (row + i.val) = ((labels.path η).terminalEmbedding ν i).val) ∧
      Fits W (row + lagrangeWidth jStar) ∧ row + lagrangeWidth jStar ≤ L ∧
      y.mem = x.mem ∧ ∀ k, k ≠ bank 4 → k ≠ bank 5 → y.regs k = x.regs k := by
  let row := terminalSelectorPositionBase base j jStar ν.val
  have hMaskBelow : base + ν.val < L := by have := ν.isLt; omega
  have hRowEnd : row + lagrangeWidth jStar ≤
      base + truncationBlocks j jStar + truncationBlocks j jStar * lagrangeWidth jStar := by
    have hMul := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
    unfold row terminalSelectorPositionBase
    rw [Nat.succ_mul] at hMul
    omega
  have hRowFit := hFit.of_le hRowEnd
  have hDecoded := decodedPathOfLabel_geometry construction hValid η
  have hMask := prep_terminal_mask_of_geometry η (hDecoded.2.2 ▸ hGeometry) ν
  have hPositions := (TreeMain.inverse_decoded_geometry_layout construction hValid η x.mem hGeometry).2.2 ν
  obtain ⟨y, hy, ⟨hyRow, hyMask, hyMem, hyRegs⟩, hyOutside⟩ :=
    TreeMain.execBounded_rename_post (x := x) hBank
      (terminal_selector_inputs_exec hBase hOrdinal hCount hWidth ν.isLt
        (hRowFit.of_le (Nat.le_add_right _ _)) hMaskBelow)
  change y.mem = x.mem at hyMem
  refine ⟨y, hy, hyRow, hyMask.trans hMask, ?_, hRowFit, hRowEnd.trans hBelow, hyMem, ?_⟩
  · intro i
    rw [hyMem]
    simpa only [row, terminalSelectorPositionBase, Nat.add_assoc] using hPositions i
  · intro k h4 h5
    by_cases hk : ∃ l, bank l = k
    · obtain ⟨l, rfl⟩ := hk
      exact hyRegs l (fun he => h4 (congrArg bank he)) (fun he => h5 (congrArg bank he))
    · exact hyOutside k (fun l he => hk ⟨l, he⟩)

/-- The selected geometry row and the runtime words give the input contract
for the completion routine's first eight registers. -/
theorem terminal_region_assignments_call {Alphabet : Type} {W pairBase geom j jStar m : ℕ}
    {labels : TruncationLabels j jStar} (letter : Alphabet ≃ Fin (2 ^ m))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) (positions : ℕ → ℕ) {x : Data 18}
    (hPair : x.regs 0 = pairBase) (hGeom : x.regs 1 = geom)
    (hCount : x.regs 2 = lagrangeWidth jStar) (hWidth : x.regs 3 = lagrangeWidth j)
    (hBits : x.regs 4 = m) (hTerminal : x.regs 5 = (recordCode letter σ).val)
    (hMask : x.regs 6 = recordPositionMask (labels.path p.1).sharedPositions)
    (hShared : x.regs 7 = (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val)
    (hRow : ∀ i : Fin (lagrangeWidth jStar), x.mem (geom + i.val) = ((labels.path p.1).terminalEmbedding ν i).val)
    (hPositions : ∀ i : Fin (lagrangeWidth jStar), positions i.val = ((labels.path p.1).terminalEmbedding ν i).val)
    (hGeomFit : Fits W (geom + lagrangeWidth jStar))
    (hPairFit : Fits W (pairBase + 2 * (lagrangeWidth jStar + lagrangeWidth j)))
    (hDigit : m < W) (hMaskWidth : lagrangeWidth j ≤ W)
    (hTotalBits : m * max (lagrangeWidth jStar) (lagrangeWidth j) ≤ W)
    (hDisjoint : DisjointWords geom (lagrangeWidth jStar) pairBase (2 * (lagrangeWidth jStar + lagrangeWidth j))) :
    RegionAssignmentsCall W pairBase geom (lagrangeWidth jStar) (lagrangeWidth j) m
      (recordCode letter σ).val (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val positions x := by
  have hTerminalWidth := (Nat.mul_le_mul_left m (le_max_left (lagrangeWidth jStar) (lagrangeWidth j))).trans hTotalBits
  have hSharedCount : (labels.path p.1).sharedPositions.card ≤ lagrangeWidth j := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (labels.path p.1).sharedPositions
  have hSharedWidth := (Nat.mul_le_mul_left m (hSharedCount.trans (le_max_right ..))).trans hTotalBits
  refine ⟨hPair, hGeom, hCount, hWidth, hBits, hTerminal, hMask, hShared, ?_, hGeomFit, hPairFit,
    (recordCode letter σ).isLt.trans_le (Nat.pow_le_pow_right two_pos hTerminalWidth), ?_,
    (packedSharedCode letter (labels.path p.1).sharedPositions p.2).isLt.trans_le
      (Nat.pow_le_pow_right two_pos hSharedWidth), Nat.pow_lt_pow_right (by decide) hDigit,
    hTotalBits, ?_⟩
  · intro i hi
    exact (hRow ⟨i, hi⟩).trans (hPositions ⟨i, hi⟩).symm
  · rw [← TreeMain.finset_position_mask_eq_record_position_mask]
    exact (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hMaskWidth)
  · intro i hi
    exact hDisjoint.imp (fun h => by omega) (fun h => by omega)

end DesignPIR.Lib.TreeServers
