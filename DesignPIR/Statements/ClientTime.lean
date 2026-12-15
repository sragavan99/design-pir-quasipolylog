import DesignPIR.Defs.TimingConstruction
import DesignPIR.Defs.AddressBoundedRAM

/-! # Running times of the doubly-efficient PIR clients -/

namespace DesignPIR.Statements

open Cslib.WordRAM DesignPIR.WordRAM
open scoped BigOperators

/-- `lem:client-time` (1). The ordered scheme of `H_J` has total communication at most
`2^((J³ + J²)/2 + 4)` and client time `O(C k_J)` for its actual total communication `C`.
The client programs, their timing constant and their polynomial address allowance are
fixed before `ε`. The two lengths programs use server-scale addresses. -/
def lem_client_time_1 : Prop :=
  ∃ (Cα Ccomm Kclient KclientAddr : ℝ) (degree rQ rR rCL : ℕ)
    (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
    (pCL : Program Basis.standard rCL),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage Kanswer Kprep Kaddr : ℝ) (rP rL n₀ : ℕ)
        (pP : Program Basis.standard rP) (pL : Program Basis.standard rL),
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ 2, ∃ P : CommonPreprocessedPIRScheme n 2,
          let J := firstTreeStage n
          let C := P.toPIRScheme.comm
          let clientTime := ⌊Kclient * (C : ℝ) * lagrangeQueryCap J⌋₊
          let clientB := clientAddressBound C KclientAddr degree
          let storedB := storedAddressBound n P.dlen Kaddr
          P.FollowsCanonicalTwo ε ∧ P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
          (n₀ ≤ n → P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer) ∧
          C ≤ 2 ^ ((J ^ 3 + J ^ 2) / 2 + 4) ∧
          ClientQueryWithinAddressBound pQ P clientB clientTime ∧
          ClientReconstructWithinAddressBound pR P clientB clientTime ∧
          ClientLengthsWithinAddressBound pCL P storedB clientTime ∧
          PrepWithinAddressBound pP P storedB ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
          LengthsWithinAddressBound pL P storedB clientTime

/-- `lem:client-time` (2). In the ordered masked tree at a fixed positive `jStar`, the
client takes `O(t 2^jStar J² C)` steps with an absolute constant and with `C` the actual
communication. It uses an absolute polynomial address allowance in `C`. The leaf bounds
hold for the single common layout and preprocessing and lengths use server-scale addresses. -/
def lem_client_time_2 : Prop :=
  ∃ (Kclient KclientAddr : ℝ) (degree : ℕ), ∀ t jStar : ℕ, 2 ≤ t → 1 ≤ jStar →
    let r := Nat.clog 2 (t + 1)
    let T := timingBalancedTree (t + 1)
    ∃ (hLeaves : T.numLeaves = t + 1) (Kprep Kaddr : ℝ)
      (rQ rR rP rL n₀ : ℕ) (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pP : Program Basis.standard rP) (pL : Program Basis.standard rL),
      T.height ≤ r ∧ 2 ≤ n₀ ∧
      ∀ n ≥ 2,
        let J := firstTreeStage n
        (n₀ ≤ n → r * jStar < J) ∧
        (r * jStar < J →
          ∃ (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1))
            (hStored : P.dlen = L.storageLength),
            let clientTime := ⌊Kclient * (t : ℝ) * 2 ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm⌋₊
            let clientB := clientAddressBound P.toPIRScheme.comm KclientAddr degree
            let storedB := storedAddressBound n P.dlen Kaddr
            P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
            P.FollowsCanonicalTreeAt L jStar ∧
            ClientQueryWithinAddressBound pQ P clientB clientTime ∧
            ClientReconstructWithinAddressBound pR P clientB clientTime ∧
            PrepWithinAddressBound pP P storedB ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
            LengthsWithinAddressBound pL P storedB clientTime ∧
            ∀ b : Fin (t + 1), ∃ ℓ : Fin r,
              T.leafDepth (timingLeafNumber hLeaves b) = ℓ.val + 1 ∧
              P.TimingLeafBounds L hStored b J jStar ℓ.val)

end DesignPIR.Statements
