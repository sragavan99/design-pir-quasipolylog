import DesignPIR.Lib.TwoServers.RegionCompatibility
import DesignPIR.Lib.TwoServers.RegionFactors
import DesignPIR.Lib.TwoServers.TerminalKey

/-! # Generate the terminal factor tables from the canonical masks and multipliers -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Tables

/-- The summation routine visits terminal factors in reverse block order for TWO. -/
noncomputable def terminalFactorTables {d : ℕ} (j : ℕ) (ζ : Fin d → StageField j)
    (masks : Fin d → Finset (Fin (lagrangeWidth j))) :
    Fin d → Bits (2 ^ summaryLength j 2 * 2 ^ lagrangeWidth j) :=
  fun ν j' => let (h, σ) := finProdFinEquiv.symm j'
    terminalValue j (terminalArguments j (ζ (Fin.rev ν)) (TwoBuild.bitCode.symm h)
      (TwoBuild.bitCode.symm σ) (masks (Fin.rev ν)))

set_option maxHeartbeats 600000 in
/-- The consistent entries suffice for tabulation against the true fiber array. -/
theorem terminalFactorTables_tabulate {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels)
    (ξ : Bits (lagrangeWidth J) → F2) (ζ : Fin (truncationBlocks J jStar) → StageField jStar)
    (hζ : ∀ ν x, T.data.functional p.1 ν x = stageProjection jStar (ζ ν * x))
    (h : Fin (truncationBlocks J jStar) → Bits (summaryLength jStar 2)) :
    tabulateResult
      ((regionTablesHigh (TwoBuild.summaries T) p ξ TwoBuild.bitCode).1,
        terminalFactorTables jStar ζ (T.labels.path p.1).terminalAnswerSet) (highSummaryIndex h) =
      tabulatedDatabase (TwoBuild.summaries T) ξ (p, h) := by
  refine tabulate_result_high_eq_of_consistent_block (Alphabet := F2)
    (TwoBuild.summaries T) p ξ TwoBuild.bitCode
    (terminalFactorTables jStar ζ (T.labels.path p.1).terminalAnswerSet) ?_ h
  intro ν h' σ hc
  change Bits (summaryLength jStar 2) at h'
  change terminalFactorTables jStar ζ (T.labels.path p.1).terminalAnswerSet ν
    (finProdFinEquiv (TwoBuild.bitCode h', TwoBuild.bitCode σ)) = _
  rw [terminalFactorTables]
  simp only [Equiv.symm_apply_apply]
  exact terminalValue_eq_evaluate T p (Fin.rev ν) (ζ (Fin.rev ν)) h' σ (hζ (Fin.rev ν)) hc

/-- Inputs 0–2 are the reversed block index, summary code and letter code. The terminal
count, mask base and multiplier base are held in 4–6. Register 3 returns the bit. -/
def terminalTableSlots : RegionFactorOracleRegs 12 := ⟨0, 1, 2, 3⟩

private def terminalTableBank : Fin 7 → Fin 12 := ![10, 1, 2, 9, 3, 8, 11]

private def terminalTableFetchCode : Code Basis.standard 12 :=
  .seq (.op (.const 7 1)) <|
  .seq (.op (Op.bin .sub 7 4 7)) <|
  .seq (.op (Op.bin .sub 7 7 0)) <|
  .seq (.op (Op.bin .add 8 5 7)) <|
  .seq (.op (.load 9 8)) <|
  .seq (.op (Op.bin .add 8 6 7)) (.op (.load 10 8))

/-- Load the original block's multiplier and mask, then evaluate its fixed terminal bit. -/
noncomputable def terminalTableOracle (j : ℕ) : Code Basis.standard 12 :=
  .seq terminalTableFetchCode ((evalTerminalCode j).rename terminalTableBank)

/-- The read-only terminal data needed by the factor table generator. -/
structure TerminalTableData (j d g weights : ℕ) (ζ : Fin d → StageField j)
    (masks : Fin d → Finset (Fin (lagrangeWidth j))) (x : Data 12) : Prop where
  degree : x.regs 4 = d
  maskBase : x.regs 5 = g
  weightBase : x.regs 6 = weights
  masksAt : ∀ ν, x.mem (g + ν.val) = (TwoBuild.bitCode (setMask (masks ν))).val
  weightsAt : ∀ ν, x.mem (weights + ν.val) = RamKit.stageWord j (ζ ν)

private theorem TerminalTableData.of_frame {j d g weights : ℕ} {ζ} {masks} {x y : Data 12}
    (h : TerminalTableData j d g weights ζ masks x)
    (hfour : y.regs 4 = x.regs 4) (hfive : y.regs 5 = x.regs 5) (hsix : y.regs 6 = x.regs 6)
    (hmem : y.mem = x.mem) :
    TerminalTableData j d g weights ζ masks y :=
  ⟨hfour.trans h.degree, hfive.trans h.maskBase, hsix.trans h.weightBase,
    fun ν => (congrFun hmem _).trans (h.masksAt ν), fun ν => (congrFun hmem _).trans (h.weightsAt ν)⟩

private theorem terminalTableFetchCode_exec {W j d g wt : ℕ} {ζ} {masks} {x : Data 12}
    (hW : 0 < W) (hg : Fits W (g + d)) (hw : Fits W (wt + d))
    (hx : TerminalTableData j d g wt ζ masks x) (ν : Fin d) (hν : x.regs 0 = ν.val) :
    ∃ y, Exec W terminalTableFetchCode x y 7 ∧ y.regs 10 = RamKit.stageWord j (ζ (Fin.rev ν)) ∧
      y.regs 9 = (TwoBuild.bitCode (setMask (masks (Fin.rev ν)))).val ∧
      y.mem = x.mem ∧ (∀ i : Fin 12, i.val < 7 → y.regs i = x.regs i) := by
  have h1 : Fits W 1 := fits_one hW.ne'
  have hd : Fits W d := hg.of_le (Nat.le_add_left _ _)
  have hd1 : Fits W (d - 1) := hd.of_le (Nat.sub_le ..)
  have hr : d - 1 - ν.val = (Fin.rev ν).val := by rw [Fin.val_rev]; omega
  have hl : ν.val ≤ d - 1 := by have := ν.isLt; omega
  have hsub : Fits W (d - 1 - ν.val) := hd1.of_le (Nat.sub_le ..)
  have hm : Fits W (g + (Fin.rev ν).val) := hg.of_le (by have := (Fin.rev ν).isLt; omega)
  have hs : Fits W (wt + (Fin.rev ν).val) := hw.of_le (by have := (Fin.rev ν).isLt; omega)
  unfold terminalTableFetchCode
  wram_exec [h1, hx.degree, hx.maskBase, hx.weightBase, hd1, hl, hν, hr, hsub, hm, hs]
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [Data.set]
    exact hx.weightsAt (Fin.rev ν)
  · simp [Data.set]
    exact hx.masksAt (Fin.rev ν)
  · intro i hi
    have hne (r : Fin 12) (hr : 7 ≤ r.val) : i ≠ r := by rintro rfl; omega
    simp [Data.set, hne 7 (by decide), hne 8 (by decide), hne 9 (by decide), hne 10 (by decide)]

/-- Instantiate the packed factor table emitter's evaluator contract. Mask and multiplier
arrays precede the factor output, so none of the table's stores change an oracle input. -/
theorem terminalTableOracle_spec {W j d g wt phi : ℕ} (ζ : Fin d → StageField j)
    (masks : Fin d → Finset (Fin (lagrangeWidth j))) (hW : 0 < W)
    (hsize : terminalTableSize j ≤ W)
    (hg : Fits W (g + d)) (hw : Fits W (wt + d))
    (hmask : g + d ≤ phi) (hweight : wt + d ≤ phi)
    (hbits : Fits W (2 ^ summaryLength j 2 * 2 ^ lagrangeWidth j))
    (hout : Fits W (phi + d * tableWords W (2 ^ summaryLength j 2 * 2 ^ lagrangeWidth j))) :
    RegionFactorSpec W d (2 ^ lagrangeWidth j) (summaryLength j 2) phi 0 0 19
      (terminalFactorTables j ζ masks) (terminalTableOracle j) terminalTableSlots
      (TerminalTableData j d g wt ζ masks) := by
  refine ⟨hW, Nat.two_pow_pos _, hg.of_le (Nat.le_add_left _ _), hbits, hout,
    Or.inl (Nat.zero_le _), ?_, ?_⟩
  · intro z ν h σ hz
    let x := setFactorArgs terminalTableSlots z ν.val h.val σ.val
    have hmem : x.mem = z.mem := rfl
    have hframe (i : Fin 12) (hi : 3 ≤ i.val) : x.regs i = z.regs i := by
      have hn (r : Fin 12) (hr : r.val < 3) : i ≠ r := by rintro rfl; omega
      simp [x, setFactorArgs, terminalTableSlots, Data.set, hn 0 (by decide), hn 1 (by decide), hn 2 (by decide)]
    have hx := hz.of_frame (hframe 4 (by decide)) (hframe 5 (by decide)) (hframe 6 (by decide)) hmem
    have hν : x.regs 0 = ν.val := by simp [x, setFactorArgs, terminalTableSlots, Data.set]
    have hh : x.regs 1 = h.val := by simp [x, setFactorArgs, terminalTableSlots, Data.set]
    have hσ : x.regs 2 = σ.val := by simp [x, setFactorArgs, terminalTableSlots, Data.set]
    obtain ⟨y, hy, hyζ, hys, hymem, hyframe⟩ := terminalTableFetchCode_exec hW hg hw hx ν hν
    let a := terminalArguments j (ζ (Fin.rev ν)) (TwoBuild.bitCode.symm h)
      (TwoBuild.bitCode.symm σ) (masks (Fin.rev ν))
    have ha₀ : (y.comap terminalTableBank).regs 0 = a.1.val := hyζ
    have ha₁ : (y.comap terminalTableBank).regs 1 = a.2.1.val := by
      change y.regs 1 = (TwoBuild.bitCode (TwoBuild.bitCode.symm h)).val
      rw [Equiv.apply_symm_apply, hyframe 1 (by decide), hh]
    have ha₂ : (y.comap terminalTableBank).regs 2 = a.2.2.1.val := by
      change y.regs 2 = (TwoBuild.bitCode (TwoBuild.bitCode.symm σ)).val
      rw [Equiv.apply_symm_apply, hyframe 2 (by decide), hσ]
    have ha₃ : (y.comap terminalTableBank).regs 3 = a.2.2.2.val := hys
    obtain ⟨v, hv, ⟨hvout, hvmem, _⟩, hvframe⟩ := Exec.rename_post
      (by decide : Function.Injective terminalTableBank) (evalTerminalCode_exec hW hsize a ha₀ ha₁ ha₂ ha₃)
    have hvm : v.mem = z.mem := hvmem.trans (hymem.trans hmem)
    refine ⟨v, 19, hy.seq hv, le_rfl, ?_, hz.of_frame ?_ ?_ ?_ hvm, fun p _ => congrFun hvm p⟩
    · simp only [terminalFactorTables, Equiv.symm_apply_apply]
      exact hvout
    · exact (hvframe 4 (by decide)).trans ((hyframe 4 (by decide)).trans (hframe 4 (by decide)))
    · exact (hvframe 5 (by decide)).trans ((hyframe 5 (by decide)).trans (hframe 5 (by decide)))
    · exact (hvframe 6 (by decide)).trans ((hyframe 6 (by decide)).trans (hframe 6 (by decide)))
  · intro z a v hz hphi _ _
    refine ⟨hz.degree, hz.maskBase, hz.weightBase, ?_, ?_⟩
    · intro ν
      have hlt := ν.isLt
      rw [Data.write_mem, Function.update_of_ne (by omega : g + ν.val ≠ a), hz.masksAt]
    · intro ν
      have hlt := ν.isLt
      rw [Data.write_mem, Function.update_of_ne (by omega : wt + ν.val ≠ a), hz.weightsAt]

/-- Fill all reversed factor tables with the fixed terminal oracle. Inputs 0–3 have the
standard emitter layout, and slots 20–22 hold the oracle's degree, mask base and weight base. -/
noncomputable def terminalTablesCode (j : ℕ) : Code Basis.standard (12 + 16) :=
  regionFactorsCode (terminalTableOracle j) terminalTableSlots

end DesignPIR.Lib.TwoServers
