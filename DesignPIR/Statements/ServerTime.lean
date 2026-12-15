import DesignPIR.Defs.TimingSmallTree
import DesignPIR.Defs.AddressBoundedRAM

/-! # Server and preprocessing time in doubly-efficient PIR -/

namespace DesignPIR.Statements

open Cslib.WordRAM DesignPIR.WordRAM Classical
open scoped BigOperators

/-- `lem:depir-two-time`. In the ordered scheme of `H_J`, with both layouts in “Running
times”, the server takes `O_ε(n^ε)` steps. The preprocessing and lengths algorithms describe
that same common string and use server-scale addresses. The storage and probe bounds of
`thm:depir-two` apply from the stated threshold. -/
def lem_depir_two_time : Prop :=
  ∃ Cα Ccomm Cclient : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer Kserver Kprep Kaddr Klengths : ℝ) (rS rP rL n₀ : ℕ)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL),
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ 2, ∃ P : CommonPreprocessedPIRScheme n 2,
        let B := storedAddressBound n P.dlen Kaddr
        P.FollowsCanonicalTwo ε ∧ P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
        (n₀ ≤ n → P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer) ∧
        ServerWithinAddressBound pS P B ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithinAddressBound pP P B ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithinAddressBound pL P B ⌊Klengths * (2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊

/-- `lem:depir-t-time`. In the masked-tree range of `thm:depir-t`, each leaf in the
ordered balanced tree uses the common concatenation and answers within
`I_(ℓ+1) · 2^{O_{t,ε}(J^{2ℓ+3})}` steps, where its parent is at depth `ℓ`.
Preprocessing makes the entire string within `O_{t,ε}(|DB'| log₂ n)` steps. -/
def lem_depir_t_time : Prop :=
  ∃ Klengths : ℝ, ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    let r := Nat.clog 2 (t + 1)
    let T := timingBalancedTree (t + 1)
    ∃ (jStar : ℕ) (hLeaves : T.numLeaves = t + 1) (Cserver Kprep Kaddr : ℝ)
      (rS rP rL n₀ : ℕ) (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL),
      IsLeast (treeTimingStages t ε) jStar ∧ T.height ≤ r ∧ 2 ≤ n₀ ∧
      ∀ n ≥ 2,
        let J := firstTreeStage n
        (n₀ ≤ n → depirTreeRange t ε J jStar) ∧
        (depirTreeRange t ε J jStar →
          ∃ (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1))
            (hStored : P.dlen = L.storageLength),
            let B := storedAddressBound n P.dlen Kaddr
            P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
            P.FollowsCanonicalTree L ε ∧
            PrepWithinAddressBound pP P B ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
            LengthsWithinAddressBound pL P B
              ⌊Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm⌋₊ ∧
            ∀ b : Fin (t + 1), ∃ ℓ : Fin r,
              T.leafDepth (timingLeafNumber hLeaves b) = ℓ.val + 1 ∧
              P.TimingLeafBounds L hStored b J jStar ℓ.val ∧
              let next := depirLevelBounds J jStar (ℓ.val + 1)
              ServerAtWithinAddressBound pS P b B
                ⌊(next.componentCount : ℝ) * (2 : ℝ) ^ (Cserver * (J : ℝ) ^ (2 * ℓ.val + 3))⌋₊)

/-- `lem:preprocess-time`. One program prepares the common string in the timed layouts
of `thm:depir-two` or `thm:depir-t` within `O_{t,ε}(|DB'| log₂ n)` steps. This includes the dense
answer tables at the small lengths. For `t = 1` the two-server clause is used at `min 1 ε`.
The many-server programs use the supplied admissible family of fallback designs. The lengths
program uses a finite constant allowance in the small tree branch. -/
def lem_preprocess_time : Prop :=
  (∃ Cα Ccomm Cclient : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer Kprep Kaddr Klengths : ℝ) (rP rL n₀ : ℕ)
      (pP : Program Basis.standard rP) (pL : Program Basis.standard rL),
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ 2, ∃ P : CommonPreprocessedPIRScheme n 2,
        let B := storedAddressBound n P.dlen Kaddr
        P.FollowsCanonicalTwo ε ∧ P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
        (n₀ ≤ n → P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer) ∧
        PrepWithinAddressBound pP P B ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithinAddressBound pL P B ⌊Klengths * (2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊) ∧
  (∃ Klengths : ℝ, ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Kprep Kaddr KsmallLengths : ℝ) (jStar n₀ : ℕ),
      IsLeast (treeTimingStages t ε) jStar ∧ 2 ≤ n₀ ∧
      (∀ n ≥ n₀, depirTreeRange t ε (firstTreeStage n) jStar) ∧
      ∀ (fallback : TimingFallbackFamily t), fallback.Admissible ε →
        ∃ (rP rL : ℕ) (pP : Program Basis.standard rP) (pL : Program Basis.standard rL),
          ∀ n ≥ 2, ∃ (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1)),
            let J := firstTreeStage n
            let B := storedAddressBound n P.dlen Kaddr
            let lengthsTime := if depirTreeRange t ε J jStar then
              Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm
            else KsmallLengths
            P.FollowsTimedDepirTree L ε (fallback n) ∧
            P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
            (n₀ ≤ n → P.DepirTConclusion α ε Ccomm Kstorage Kanswer) ∧
            PrepWithinAddressBound pP P B ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
            LengthsWithinAddressBound pL P B ⌊lengthsTime⌋₊)

/-- `lem:depir-no-prep-time`. The answers of the ordered two-server construction in both
branches can be computed directly from the database within `O_ε(n^{1+ε})` steps with
`O_ε(n)` addresses. The preprocessing and lengths programs still describe the stored
version of the same scheme. -/
def lem_depir_no_prep_time : Prop :=
  ∃ Cα Ccomm Cclient : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (α Kstorage Kanswer Kserver KdirectAddr Kprep Kaddr Klengths : ℝ) (rS rP rL n₀ : ℕ)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL),
      α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
      ∀ n ≥ 2, ∃ P : CommonPreprocessedPIRScheme n 2,
        let B := storedAddressBound n P.dlen Kaddr
        P.FollowsCanonicalTwo ε ∧ P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
        (n₀ ≤ n → P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer) ∧
        ServerFromDBWithinAddressBound pS P ⌊KdirectAddr * (n : ℝ)⌋₊
          ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ∧
        PrepWithinAddressBound pP P B ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
        LengthsWithinAddressBound pL P B ⌊Klengths * (2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊

/-- `lem:depir-no-prep-t-time`. The two-server clause at `min 1 ε` gives the result for
`t = 1`. For `t ≥ 2` the direct server computes the same answer as the ordered construction,
within `O_{t,ε}(n^{1+ε})` steps with `O_{t,ε}(n)` addresses. The programs use the supplied
admissible family of fallback designs. The preprocessing and lengths programs describe the
common layout of that scheme. -/
def lem_depir_no_prep_t_time : Prop :=
  lem_depir_no_prep_time ∧
  ∃ Klengths : ℝ, ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Kserver KdirectAddr Kprep Kaddr KsmallLengths : ℝ) (jStar n₀ : ℕ),
      IsLeast (treeTimingStages t ε) jStar ∧ 2 ≤ n₀ ∧
      (∀ n ≥ n₀, depirTreeRange t ε (firstTreeStage n) jStar) ∧
      ∀ (fallback : TimingFallbackFamily t), fallback.Admissible ε →
        ∃ (rS rP rL : ℕ) (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
          (pL : Program Basis.standard rL),
          ∀ n ≥ 2, ∃ (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1)),
            let J := firstTreeStage n
            let B := storedAddressBound n P.dlen Kaddr
            let lengthsTime := if depirTreeRange t ε J jStar then
              Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm
            else KsmallLengths
            P.FollowsTimedDepirTree L ε (fallback n) ∧
            P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
            (n₀ ≤ n → P.DepirTConclusion α ε Ccomm Kstorage Kanswer) ∧
            ServerFromDBWithinAddressBound pS P ⌊KdirectAddr * (n : ℝ)⌋₊
              ⌊Kserver * (n : ℝ) ^ (1 + ε)⌋₊ ∧
            PrepWithinAddressBound pP P B ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
            LengthsWithinAddressBound pL P B ⌊lengthsTime⌋₊

end DesignPIR.Statements
