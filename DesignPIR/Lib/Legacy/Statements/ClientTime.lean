import DesignPIR.Defs.DepirTree
import DesignPIR.Defs.WordRAM

/-! # Running times of the doubly-efficient PIR clients -/

/-!
Earlier forms of some statements, kept with their proofs so that later proofs can reuse
them. The current statements are in `DesignPIR/Statements/`.
-/

namespace DesignPIR.Legacy.Statements

open Cslib.WordRAM DesignPIR.WordRAM
open scoped BigOperators

/-- `lem:client-time` (1). The two-server scheme of `H_J` has total communication at most
`2^((J³ + J²)/2 + 4)` and client time `O(C k_J)` for its actual total communication `C`.
Both client programs, the program for the client's lengths, their width constant, and the
client time constant are independent of `ε`. The threshold for `n` may depend on `ε`.
The same scheme also has the conclusion of `thm:depir-two`, a preprocessing program within
`O(n^α log₂ n)` and a full lengths program (fixed after `ε`) within the client allowance. That
the client does not use `H_J` is not a property of this statement: the time predicates
constrain only inputs, outputs and step counts. -/
def lem_client_time_1 : Prop :=
  ∃ (Cα Ccomm Kclient : ℝ) (rQ rR rCL : ℕ)
    (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
    (pCL : Program Basis.standard rCL) (kClient : ℕ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage Kanswer Kprep : ℝ) (rP rL : ℕ)
        (pP : Program Basis.standard rP) (pL : Program Basis.standard rL) (k n₀ : ℕ),
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
          let J := firstTreeStage n
          let C := P.toPIRScheme.comm
          let clientTime := ⌊Kclient * (C : ℝ) * lagrangeQueryCap J⌋₊
          P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer ∧
          IsLagrangePIRScheme J P.toPIRScheme ∧
          C ≤ 2 ^ ((J ^ 3 + J ^ 2) / 2 + 4) ∧
          ClientQueryWithin pQ kClient P clientTime ∧
          ClientReconstructWithin pR kClient P clientTime ∧
          ClientLengthsWithin pCL kClient P clientTime ∧
          PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
          LengthsWithin pL k P clientTime

/-- `lem:client-time` (2). In the per-leaf variant of the masked tree, each leaf stores its
own padded tabulated string. For fixed `t`, positive truncation stage `jStar` and sufficiently
large `n` in the range `r * jStar < J`, the client takes `O(t 2^jStar J² C)` steps, with an
absolute constant and with `C` the actual total communication of the same scheme. The tree
and the left-to-right assignment of servers to its leaves are fixed independently of `n`; the
statement asserts some tree with `t + 1` leaves and height at most `r`, not the balanced tree of
the Conventions. The same scheme is correct and `t`-private, follows the masked tree, and has at
each leaf the bounds of `lem:depir-tree` with the exact padded stored length; its preprocessing
runs within `O(|DB'_b| log₂ n)` at each server `b` and its lengths program within the client
allowance. That the client uses neither the designs nor the tasks' selectors and coefficients
is not a property of this statement. -/
def lem_client_time_2 : Prop :=
  ∃ Kclient : ℝ, ∀ t jStar : ℕ, 2 ≤ t → 1 ≤ jStar →
    let r := Nat.clog 2 (t + 1)
    ∃ (T : ServerTree) (hLeaves : T.numLeaves = t + 1) (Kprep : ℝ) (rQ rR rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pP : Program Basis.standard rP) (pL : Program Basis.standard rL) (k n₀ : ℕ),
      T.height ≤ r ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀,
        let J := firstTreeStage n
        r * jStar < J ∧ ∃ P : PreprocessedPIRScheme n (t + 1),
          let leaves := finCongr hLeaves.symm
          let clientTime := ⌊Kclient * (t : ℝ) * 2 ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm⌋₊
          P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
          P.followsMaskedTree T leaves J jStar ∧
          ClientQueryWithin pQ k P clientTime ∧
          ClientReconstructWithin pR k P clientTime ∧
          (∀ b : Fin (t + 1), RunsWithin pP k n (prepInput P b) (fun W x => pack W (P.prep b x))
            ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊) ∧
          LengthsWithin pL k P clientTime ∧
          ∀ b : Fin (t + 1), ∃ ℓ : Fin r, T.leafDepth (leaves b) = ℓ.val + 1 ∧
            let prev := depirLevelBounds J jStar ℓ.val
            let next := depirLevelBounds J jStar (ℓ.val + 1)
            let d := truncationBlocks (J - ℓ.val * jStar) jStar
            P.qlen b ≤ next.targetLength ∧ P.alen b ≤ next.outputCount ∧
            P.dlen b = next.componentCount * 2 ^ (d * summaryLength jStar (2 ^ prev.alphabetLog)) ∧
            ∃ p g : ℕ, p ≤ next.componentCount ∧ g ≤ next.outputCount * next.componentCount ∧
              ReadsWithXor (P.prep b) (P.toPIRScheme.answer b) p g

end DesignPIR.Legacy.Statements
