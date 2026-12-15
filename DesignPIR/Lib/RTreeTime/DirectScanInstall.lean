import DesignPIR.Lib.RTreeTime.DirectScalarAssembly

/-! Install the prepared input in the direct scanner's register bank. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM TreeBuild TreeMain TreeServers

/-- The scanner's descriptor, two buffers, masks, scalars, summaries, count and weight. -/
def directScanInstallOracleReg : Fin 8 → Fin 64 := ![54, 55, 56, 57, 58, 59, 60, 63]

private def directScanInstallSources {r : ℕ} (fold : Fin 64 → Fin r) (src : Fin 8 → Fin r) :
    Fin 10 → Fin r :=
  Fin.append ![fold 28, fold 26] src

private def directScanInstallSlots : Fin 10 → Fin 73 :=
  Fin.append ![scanDatabaseReg 64 0, scanDatabaseReg 64 1]
    (scanOracleBank 64 ∘ directScanInstallOracleReg)

/-- Copy the packed database location and the staged evaluator arguments to the scanner. -/
def directScanInstallCode {r : ℕ} (fold : Fin 64 → Fin r) (src : Fin 8 → Fin r)
    (native : Fin 73 → Fin r) : Code Basis.standard r :=
  copyBank (directScanInstallSources fold src) (native ∘ directScanInstallSlots) (fold 28)

open Classical in
/-- Installation preserves the fold and validity registers and all memory. The copied oracle
registers identify the same descriptor, buffers and terminal arrays as in the preparation state. -/
theorem direct_scan_install_execBounded {n jStar level j W L r : ℕ} {x : Data r}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (fold : Fin 64 → Fin r) (src : Fin 8 → Fin r) (native : Fin 73 → Fin r) (valid : Fin r)
    (hNative : native.Injective) (hFoldSep : ∀ k i, native k ≠ fold i)
    (hSrcSep : ∀ k i, native k ≠ src i) (hValidSep : ∀ k, native k ≠ valid)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    (hDbBase : x.regs (fold 28) =
      serverPayloadBase .direct W (targetLength (firstTreeStage n) jStar (level + 1)))
    (hDbLen : x.regs (fold 26) = n)
    (hSummaryFit : Fits W (x.regs (src 5) + truncationBlocks j jStar))
    (hSummaryBelow : x.regs (src 5) + truncationBlocks j jStar ≤ L)
    (hSummaryWord : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs (src 5) + ν.val) =
      (leafSummaryCode ((directLeafTerminalAddress u cfg h query κ p).2 ν)).val)
    (hWeight : x.regs (src 7) = (directScalarWeight u cfg h κ p o s).val) :
    ∃ y, ExecBounded W L (directScanInstallCode fold src native) x y 11 ∧
      DirectScanReady (q := 64) u cfg h W L 59 63 query κ p o s (y.comap native) ∧
      (∀ i, (y.comap native).regs (scanOracleBank 64 (directScanInstallOracleReg i)) = x.regs (src i)) ∧
      y.mem = x.mem ∧ (∀ i, y.regs (fold i) = x.regs (fold i)) ∧ y.regs valid = x.regs valid := by
  have hSlots : directScanInstallSlots.Injective := by decide
  have hSep (i k : Fin 10) :
      directScanInstallSources fold src i ≠ native (directScanInstallSlots k) := by
    refine Fin.addCases (m := 2) (n := 8) ?_ ?_ i
    · intro a
      fin_cases a
      · exact (hFoldSep _ 28).symm
      · exact (hFoldSep _ 26).symm
    · intro a
      simpa only [directScanInstallSources, Fin.append_right] using (hSrcSep (directScanInstallSlots k) a).symm
  obtain ⟨y, hy, hMem, hCopy, hKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (directScanInstallSources fold src) (native ∘ directScanInstallSlots) (fold 28)
    (hNative.comp hSlots) hSep W L x
  have hOracle (i : Fin 8) :
      (y.comap native).regs (scanOracleBank 64 (directScanInstallOracleReg i)) = x.regs (src i) := by
    simpa only [directScanInstallSlots, directScanInstallSources, Function.comp_apply,
      Fin.append_right, Data.comap] using hCopy (Fin.natAdd 2 i)
  have hBase : (y.comap native).regs (scanDatabaseReg 64 0) = x.regs (fold 28) := hCopy 0
  have hLength : (y.comap native).regs (scanDatabaseReg 64 1) = x.regs (fold 26) := hCopy 1
  have hSummary : (y.comap native).regs (scanOracleBank 64 59) = x.regs (src 5) := hOracle 5
  refine ⟨y, hy, ⟨hBase.trans hDbBase, hLength.trans hDbLen, ?_, ?_, ?_, (hOracle 7).trans hWeight⟩,
    hOracle, hMem, fun i => hKeep (fold i) (fun k => hFoldSep (directScanInstallSlots k) i),
    hKeep valid (fun k => hValidSep (directScanInstallSlots k))⟩
  · rwa [hSummary]
  · rwa [hSummary]
  · intro ν
    rw [hSummary]
    exact (congrFun hMem _).trans (hSummaryWord ν)

end DesignPIR.Lib.RTreeTime
