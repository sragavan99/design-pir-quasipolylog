import DesignPIR.Lib.RTreeTime.Contracts
import DesignPIR.Lib.RTreeTime.PrepAppend

/-! The local packed preprocessing calls and their common tree program. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts

/-- The same bounded per-leaf RAM code at each sufficiently large input length. -/
def LocalTreePrepPrograms {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  ∃ (Kwork Ktime Kwidth N r : ℕ) (code : Fin (t + 1) → Code Basis.standard r),
    ∀ n ≥ N, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (W : ℕ),
      let P := TREE n t jStar hn ht hStar hJ
      let L := treeLayout n t jStar hn ht hStar hJ
      let frontier := Kwork * (n + P.dlen)
      n + storedAddressBound n P.dlen (Kwidth : ℝ) ≤ 2 ^ W →
      ∀ (b : Fin (t + 1)) (db : Bits n), ∃ y,
        ExecBounded W frontier (code b) (.init (n :: b.val :: pack W db)) y
          (Ktime * L.length b * (Nat.log 2 n + 1)) ∧
        outputList y.mem (3 + (pack W db).length) = pack W (treeLeafLegacyBits hn ht hStar hJ b db) ∧
        3 + (pack W db).length + (pack W (treeLeafLegacyBits hn ht hStar hJ b db)).length < frontier

/-- The fixed preprocessing program on the tree family above an absolute input threshold. -/
def TreePrepProgramsFrom {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  ∃ (Kprep Kaddr : ℝ) (rP N : ℕ) (pP : Program Basis.standard rP),
    ∀ n ≥ N, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := TREE n t jStar hn ht hStar hJ
      PrepWithinAddressBound pP P (storedAddressBound n P.dlen Kaddr)
        ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊

end DesignPIR.Lib.RTreeTime
