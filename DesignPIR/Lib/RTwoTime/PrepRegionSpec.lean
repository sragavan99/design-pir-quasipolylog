import DesignPIR.Lib.TwoServers.WidePreprocess
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! The address-bounded callback used by the two-server preprocessing fold. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers

/-- An address-bounded callback retains the preprocessing metadata in the designated register bank
and produces the next prefix in the same output layout. -/
def WidePrepRegionSpecBounded {r : ℕ} (bank : Fin 64 → Fin r) (W L n jStar T len : ℕ)
    (input : List ℕ) (written : ℕ → Bits len) (emit : Code Basis.standard r) : Prop :=
  let base := prepOutputBase W n
  let N := scannedPairs (firstTreeStage n) jStar
  ∀ i (s : Data r), i < N → ContributionRegs i N base (s.comap bank) →
    PrepInputInvariant W n jStar input (s.comap bank) →
    Block.HoldsList base (pack W (written i)) s.mem →
    ∃ x, ExecBounded W L emit s x T ∧ ContributionRegs i N base (x.comap bank) ∧
      PrepInputInvariant W n jStar input (x.comap bank) ∧
      Block.HoldsList base (pack W (written (i + 1))) x.mem

end DesignPIR.Lib.RTwoTime
