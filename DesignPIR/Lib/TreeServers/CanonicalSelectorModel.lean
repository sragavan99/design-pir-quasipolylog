import DesignPIR.Lib.TreeServers.CanonicalSelectorChildSetup
import DesignPIR.Lib.TreeServers.CanonicalGenuineFactor

/-! Expose the factor's initialized register and memory interfaces after child setup. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeBuild TreeClient

set_option autoImplicit false

set_option maxRecDepth 2048 in
/-- The mounted stage setup has installed the normalized shared record and the
canonical term product address for the actual child task. -/
theorem CanonicalSelectorChildSetupAt.factor_model
    {Alphabet X : Type} [Fintype X] [DecidableEq X]
    {W J jStar d H base stride moduli count m e : ℕ}
    {labels : TruncationLabels (J - d * jStar) jStar}
    {x v y : Data (CanonicalNonrootRegisters d)} {row : InverseDescriptor}
    (h : CanonicalSelectorChildSetupAt W J jStar d H base stride moduli count row x v y)
    (p : TabulationPair Alphabet labels) (letter : Alphabet ≃ Fin (2 ^ m))
    (position : SelectorTarget X e (J - d * jStar) ≃ Fin (targetLength J jStar (d + 1)))
    (hBits : (depirLevelBounds J jStar d).alphabetLog = m)
    (hSharedMask : row.sharedMask = recordPositionMask (labels.path p.1).sharedPositions)
    (hShared : row.sharedWord = (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val) :
    let R := canonicalSelectorFactorRegions base stride (d + 1)
    let tws := canonicalSelectorTermWorkspace base stride (d + 1)
    CanonicalGenuineFactorModel (N := targetLength J jStar (d + 1)) (recursiveSelectorProviderSlots 7 d) p letter
      (prepComponentGeometryBase H J jStar count d)
      (canonicalSelectorSlice base stride (d + 1) 10) (canonicalSelectorSlice base stride (d + 1) 11)
      (selectorLinearTermCallBase jStar R.rows tws position) (y.comap (canonicalSelectorFactorMount d)) := by
  intro R tws
  refine ⟨h.installed 17, h.installed 18, h.installed 19, h.installed 26, h.installed 29, h.installed 20,
    h.installed 21, h.installed 22, (h.installed 23).trans hBits, (h.installed 24).trans hSharedMask,
    (h.installed 25).trans hShared, h.term.writer position, ?_, h.installed 27, h.installed 28⟩
  have hLen : selectorDegree jStar (d + 1) = 2 ^ jStar := by simp [selectorDegree]
  exact (h.installed 31).trans (congrArg (maskLength (targetLength J jStar (d + 1))) hLen)

end DesignPIR.Lib.TreeServers
