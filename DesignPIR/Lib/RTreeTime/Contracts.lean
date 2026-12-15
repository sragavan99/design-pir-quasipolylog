import DesignPIR.Defs.AddressBoundedRAM
import DesignPIR.Lib.RTimingFacts.Tree

/-! The packed programs used on the common timed tree. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts

/-- The two fixed client programs at one tree size and cutoff. -/
def TreeClientPrograms (Kclient KclientAddr : ℝ) (degree : ℕ) {t jStar : ℕ}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  ∃ (rQ rR : ℕ) (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR),
    ∀ {n : ℕ} (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := TREE n t jStar hn ht hStar hJ
      let C := P.toPIRScheme.comm
      let B := clientAddressBound C KclientAddr degree
      let T := ⌊Kclient * (t : ℝ) * (2 : ℝ) ^ jStar * (firstTreeStage n : ℝ) ^ 2 * C⌋₊
      ClientQueryWithinAddressBound pQ P B T ∧ ClientReconstructWithinAddressBound pR P B T

/-- The fixed preprocessing program returns all the leaf tables in one packed list. -/
def TreePrepPrograms {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  ∃ (Kprep Kaddr : ℝ) (rP : ℕ) (pP : Program Basis.standard rP),
    ∀ {n : ℕ} (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := TREE n t jStar hn ht hStar hJ
      PrepWithinAddressBound pP P (storedAddressBound n P.dlen Kaddr)
        ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊

/-- The fixed lengths program returns the client dimensions and the common stored length. -/
def TreeLengthsPrograms (Klengths : ℝ) {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  ∃ (Kaddr : ℝ) (rL : ℕ) (pL : Program Basis.standard rL),
    ∀ {n : ℕ} (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := TREE n t jStar hn ht hStar hJ
      LengthsWithinAddressBound pL P (storedAddressBound n P.dlen Kaddr)
        ⌊Klengths * (t : ℝ) * (2 : ℝ) ^ jStar * (firstTreeStage n : ℝ) ^ 2 * P.toPIRScheme.comm⌋₊

/-- The online server's common-string lookup at each leaf of the chosen stage. -/
def TreeOnlinePrograms {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  let jStar := leastStage t ε hε
  ∃ (Cserver Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS),
    ∀ {n : ℕ} (hn : 2 ≤ n) (hRange : depirTreeRange t ε (firstTreeStage n) jStar),
      let P := TREE n t jStar hn ht (leastStage_pos t ε hε) hRange.1
      ∀ (b : Fin (t + 1)) (ℓ : Fin (Nat.clog 2 (t + 1))),
        (tree t).leafDepth (leaves t b) = ℓ.val + 1 →
        ServerAtWithinAddressBound pS P b (storedAddressBound n P.dlen Kaddr)
          ⌊((depirLevelBounds (firstTreeStage n) jStar (ℓ.val + 1)).componentCount : ℝ) *
            (2 : ℝ) ^ (Cserver * (firstTreeStage n : ℝ) ^ (2 * ℓ.val + 3))⌋₊

/-- The direct server at the chosen cutoff, before attaching the finite fallback. -/
def TreeDirectPrograms {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  let jStar := leastStage t ε hε
  ∃ (Kserver Kaddr : ℝ) (rS n₀ : ℕ) (pS : Program Basis.standard rS),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := TREE n t jStar hn ht (leastStage_pos t ε hε) hJ
      ServerFromDBWithinAddressBound pS P ⌊Kaddr * (n : ℝ)⌋₊
        ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊

/-- Construction agreement for the common tree at any positive allowed cutoff. -/
def TreeCanonical : Prop :=
  ∀ {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
    (TREE n t jStar hn ht hStar hJ).FollowsCanonicalTreeAt (treeLayout n t jStar hn ht hStar hJ) jStar

end DesignPIR.Lib.RTreeTime
