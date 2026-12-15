import DesignPIR.Lib.TreeServers.LeafTerminalSummaryInit

/-! Set the address and dimensions of the direct terminal summary loop. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeServers

set_option autoImplicit false

/-- Set the loop's summary base, terminal count, coordinate count and field degree.
The first four loop registers also hold the intermediate values. -/
noncomputable def directFinalSummaryPlacementCode {r : ℕ}
    (header : Fin 7 → Fin r) (output : Fin 4 → Fin r) (jStar level : ℕ) :
    Code Basis.standard r :=
  .seq (.op (.bin .add (output 0) (header 4) (header 4))) <|
  .seq (.op (.bin .add (output 0) (output 0) (output 0))) <|
  .seq (.op (.bin .add (output 0) (output 0) (output 0))) <|
  .seq (.op (.bin .add (output 0) (header 3) (output 0))) <|
  .seq (.op (.const (output 3) ((level + 1) * jStar))) <|
  .seq (.op (.bin .sub (output 1) (header 0) (output 3))) <|
  .seq (.op (.const (output 2) 1)) <|
  .seq (.op (.bin .shiftLeft (output 1) (output 2) (output 1))) <|
  .seq (.op (.const (output 2) (leafTerminalCoordinateCount jStar (alphabetBits jStar level))))
    (.op (.copy (output 3) (header 2)))

/-- Install the terminal summary loop's four registers at any memory frontier.
The frame covers the input header and any disjoint coordinate and entry banks. -/
theorem direct_final_summary_placement_execBounded
    {r W L H J jStar level stride : ℕ} {x : Data r}
    (header : Fin 7 → Fin r) (output : Fin 4 → Fin r)
    (hOutput : output.Injective) (hSeparate : ∀ i k, header i ≠ output k)
    (hx : LeafPreparationHeaderAt header J jStar H stride x)
    (hStage : (level + 1) * jStar ≤ J) (hJ : Fits W J)
    (hBase : Fits W (H + 8 * stride))
    (hCount : Fits W (truncationBlocks (J - level * jStar) jStar))
    (hCoordinates : Fits W (leafTerminalCoordinateCount jStar (alphabetBits jStar level))) :
    ∃ y, ExecBounded W L (directFinalSummaryPlacementCode header output jStar level) x y 10 ∧
      y.regs (output 0) = H + 8 * stride ∧
      y.regs (output 1) = truncationBlocks (J - level * jStar) jStar ∧
      y.regs (output 2) = leafTerminalCoordinateCount jStar (alphabetBits jStar level) ∧
      y.regs (output 3) = stageFieldDegree jStar ∧ y.mem = x.mem ∧
      ∀ k, (∀ i, output i ≠ k) → y.regs k = x.regs k := by
  have hTwo : Fits W (stride + stride) := hBase.of_le (by omega)
  have hFour : Fits W (stride + stride + (stride + stride)) := hBase.of_le (by omega)
  have hEight : Fits W (stride + stride + (stride + stride) + (stride + stride + (stride + stride))) :=
    hBase.of_le (by omega)
  have hBase' : H + (stride + stride + (stride + stride) + (stride + stride + (stride + stride))) =
      H + 8 * stride := by omega
  have hCut : Fits W ((level + 1) * jStar) := hJ.of_le hStage
  have hDepth : Fits W (J - (level + 1) * jStar) := hJ.of_le (Nat.sub_le ..)
  have hPower : 1 <<< (J - (level + 1) * jStar) = truncationBlocks (J - level * jStar) jStar := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, truncationBlocks, Nat.sub_sub, Nat.succ_mul]
  have hOne : Fits W 1 := hCount.of_le (Nat.one_le_pow _ _ (by decide))
  have hDst (i k : Fin 4) (h : i ≠ k) : output i ≠ output k := fun e => h (hOutput e)
  have hRun : ∃ y, Exec W (directFinalSummaryPlacementCode header output jStar level) x y 10 ∧
      y.regs (output 0) = H + 8 * stride ∧
      y.regs (output 1) = truncationBlocks (J - level * jStar) jStar ∧
      y.regs (output 2) = leafTerminalCoordinateCount jStar (alphabetBits jStar level) ∧
      y.regs (output 3) = stageFieldDegree jStar ∧ y.mem = x.mem ∧
      ∀ k, (∀ i, output i ≠ k) → y.regs k = x.regs k := by
    unfold directFinalSummaryPlacementCode
    wram_exec [hx.sliceWidth, hx.scratchBase, hx.initialStage, hx.degree, hTwo, hFour, hEight,
      hBase', hBase, hCut, hDepth, hPower, hCount, hOne, hCoordinates,
      Data.set_regs_of_ne (hSeparate 3 0), Data.set_regs_of_ne (hSeparate 0 3),
      Data.set_regs_of_ne (hSeparate 0 0), Data.set_regs_of_ne (hSeparate 2 0),
      Data.set_regs_of_ne (hSeparate 2 1), Data.set_regs_of_ne (hSeparate 2 2),
      Data.set_regs_of_ne (hSeparate 2 3), Data.set_regs_of_ne (hDst 1 2 (by decide))]
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
    · wram_simp [hBase', Data.set_regs_of_ne (hDst 0 1 (by decide)),
        Data.set_regs_of_ne (hDst 0 2 (by decide)), Data.set_regs_of_ne (hDst 0 3 (by decide))]
    · wram_simp [hPower, Data.set_regs_of_ne (hDst 1 2 (by decide)),
        Data.set_regs_of_ne (hDst 1 3 (by decide))]
    · wram_simp [Data.set_regs_of_ne (hDst 2 3 (by decide))]
    · wram_simp [hx.degree, Data.set_regs_of_ne (hSeparate 2 0), Data.set_regs_of_ne (hSeparate 2 1),
        Data.set_regs_of_ne (hSeparate 2 2), Data.set_regs_of_ne (hSeparate 2 3)]
    · intro k hk
      simp only [Data.set_regs_of_ne (hk 0).symm, Data.set_regs_of_ne (hk 1).symm,
        Data.set_regs_of_ne (hk 2).symm, Data.set_regs_of_ne (hk 3).symm]
  obtain ⟨y, hy, hPost⟩ := hRun
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold directFinalSummaryPlacementCode; repeat' constructor)
    hy.within, hPost⟩

end DesignPIR.Lib.RTreeTime
