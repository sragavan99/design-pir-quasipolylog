import DesignPIR.Lib.TwoBuild.Construction
import DesignPIR.Lib.TwoServers.Lengths
import DesignPIR.Lib.DepirTwo.Assembly
import DesignPIR.Lib.Lagrange.Communication

/-! # The full lengths program of the fixed two-server scheme -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- The fixed two-server scheme's full lengths take at most an absolute constant times the
communication and query cap. The cutoff affects the program, width, and threshold. -/
theorem two_server_lengths (truncation : Legacy.Statements.prop_truncation) :
    ∃ Klengths : ℝ, ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar),
      ∃ (rL : ℕ) (pL : Program Basis.standard rL) (kL n₀ : ℕ), ∀ n ≥ n₀,
        let P := TwoBuild.scheme truncation n jStar hjStar
        LengthsWithin pL kL P
          ⌊Klengths * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ := by
  refine ⟨100, fun jStar hjStar => ?_⟩
  obtain ⟨nFit, hnFit, hfit⟩ := eventually_fullLengths_fits jStar
  refine ⟨16, fullLengthsProgram jStar, max 4 (storageStride jStar + 1),
    max nFit (2 ^ (lagrangeWidth jStar + 1)), ?_⟩
  intro n hn
  have hsize : nFit ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := hnFit.trans hsize
  have hj := DepirTwo.lt_firstTreeStage_of_large (le_of_max_le_right hn)
    (Lagrange.first_tree_stage_bounds hn2).1
  let P := TwoBuild.scheme truncation n jStar hjStar
  have hclient : clientLengths P = clientLengths (TwoBuild.directScheme n) := rfl
  have hcomm : P.toPIRScheme.comm = (TwoBuild.directScheme n).toPIRScheme.comm := rfl
  have hd (b : Fin 2) : P.dlen b = 2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar) := by
    rw [TwoBuild.scheme_dlen, ite_eq_right (Nat.not_le_of_gt hj), TwoBuild.paddedLength, padded_length_eq]
  have h := lengthsWithin_fullLengthsProgram hn2 hj (fun _ hw => hfit n hsize hw) hclient hd
  have hT : ⌊(100 : ℝ) * (P.toPIRScheme.comm : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ =
      100 * (TwoBuild.directScheme n).toPIRScheme.comm * lagrangeQueryCap (firstTreeStage n) := by
    rw [hcomm, ← Nat.cast_ofNat (R := ℝ) (n := 100), ← Nat.cast_mul, ← Nat.cast_mul, Nat.floor_natCast]
  change LengthsWithin _ _ P _
  exact hT ▸ h

end DesignPIR.Lib.TwoServers
