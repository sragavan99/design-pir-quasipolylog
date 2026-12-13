import DesignPIR.Lib.TreeServers.Tabulation
import DesignPIR.Lib.TwoBuild.Address

/-! Adapt the frozen tabulation routine to TWO's high-first summary order. -/

namespace DesignPIR.Lib.TwoServers

open Finset

private def reverseTabulationDigits (d q : ℕ) : (Fin d → Fin q) ≃ (Fin d → Fin q) :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl _)

/-- Reverse the digits of an encoded array index. -/
def reverseTabulationDigitIndex (d q : ℕ) : Fin (q ^ d) ≃ Fin (q ^ d) :=
  finFunctionFinEquiv.symm.trans ((reverseTabulationDigits d q).trans finFunctionFinEquiv)

theorem reverseTabulationDigitIndex_encode {d q : ℕ} (σ : Fin d → Fin q) :
    reverseTabulationDigitIndex d q (finFunctionFinEquiv σ) =
      finFunctionFinEquiv (σ ∘ Fin.rev) := by
  change finFunctionFinEquiv (reverseTabulationDigits d q (finFunctionFinEquiv.symm
    (finFunctionFinEquiv σ))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem reverseTabulationDigitIndex_decode {d q : ℕ} (a : Fin (q ^ d)) (ν : Fin d) :
    finFunctionFinEquiv.symm (reverseTabulationDigitIndex d q a) ν =
      finFunctionFinEquiv.symm a (Fin.rev ν) := by
  change finFunctionFinEquiv.symm
    (finFunctionFinEquiv (reverseTabulationDigits d q (finFunctionFinEquiv.symm a))) ν = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Present A in reversed digit order and list the block evaluation tables in reverse order. -/
def reverseTabulationTables {d q μ : ℕ}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) :
    Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)) :=
  (tables.1 ∘ reverseTabulationDigitIndex d q, tables.2 ∘ Fin.rev)

/-- Reversing the input blocks reverses the output's summary digits. -/
theorem tabulate_result_reverse {d q μ : ℕ}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (summary : Bits μ ≃ Fin (2 ^ μ)) (h : Fin d → Bits μ) :
    tabulateResult (reverseTabulationTables tables) (TreeServers.regionIndex summary (h ∘ Fin.rev)) =
      tabulateResult tables (TreeServers.regionIndex summary h) := by
  have hdecode (k : Fin d → Bits μ) :
      finFunctionFinEquiv.symm (Fin.cast (pow_mul 2 μ d) (TreeServers.regionIndex summary k)) =
        summary ∘ k := by
    simp [TreeServers.regionIndex]
  simp only [tabulateResult, hdecode]
  apply Fintype.sum_equiv (reverseTabulationDigits d q)
  intro σ
  simp only [reverseTabulationTables, Function.comp_apply, reverseTabulationDigitIndex_encode]
  change tables.1 (finFunctionFinEquiv (σ ∘ Fin.rev)) *
      (∏ ν, tables.2 (Fin.rev ν) (finProdFinEquiv (summary (h (Fin.rev ν)), σ ν))) =
    tables.1 (finFunctionFinEquiv (σ ∘ Fin.rev)) *
      (∏ ν, tables.2 ν (finProdFinEquiv (summary (h ν), σ (Fin.rev ν))))
  congr 1
  apply Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin d))
  intro ν
  change tables.2 (Fin.rev ν) (finProdFinEquiv (summary (h (Fin.rev ν)), σ ν)) =
    tables.2 (Fin.rev ν) (finProdFinEquiv (summary (h (Fin.rev ν)), σ (Fin.rev (Fin.rev ν))))
  rw [Fin.rev_rev]

/-- TWO's region offset, cast to the output type of the frozen routine. -/
def highSummaryIndex {d μ : ℕ} (h : Fin d → Bits μ) : Fin (2 ^ (μ * d)) :=
  Fin.cast (congrArg (2 ^ ·) (Nat.mul_comm d μ)) (TwoBuild.summaryTupleCode d μ h)

theorem highSummaryIndex_eq_regionIndex_reverse {d μ : ℕ} (h : Fin d → Bits μ) :
    highSummaryIndex h = TreeServers.regionIndex TwoBuild.bitCode (h ∘ Fin.rev) := by
  apply Fin.ext
  change (TwoBuild.summaryTupleCode d μ h).val =
    (finFunctionFinEquiv (TwoBuild.bitCode ∘ (h ∘ Fin.rev))).val
  rw [TwoBuild.summaryTupleCode_val, finFunctionFinEquiv_apply]
  rfl

/-- The input tables for tabulating one region in TWO's stored-string order. -/
noncomputable def regionTablesHigh {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar q : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q) :
    let d := truncationBlocks j jStar
    let μ := summaryLength jStar (Fintype.card Alphabet)
    Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)) :=
  reverseTabulationTables (TreeServers.regionTables S p ξ letter TwoBuild.bitCode)

/-- The array at a routine index collects records with the decoded terminal words,
read from the highest digit to the lowest. -/
theorem regionTablesHigh_array {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar q : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q)
    (i : Fin (q ^ truncationBlocks j jStar)) :
    (regionTablesHigh S p ξ letter).1 i =
      TreeServers.fiberArray p ξ (fun ν => letter.symm (finFunctionFinEquiv.symm i (Fin.rev ν))) := by
  simp only [regionTablesHigh, reverseTabulationTables, Function.comp_apply, TreeServers.regionTables,
    reverseTabulationDigitIndex_decode]

/-- The routine's block evaluation table for slot `ν` is the evaluation for block `Fin.rev ν`. -/
theorem regionTablesHigh_block {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar q : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q)
    (ν : Fin (truncationBlocks j jStar)) (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) :
    (regionTablesHigh S p ξ letter).2 ν (finProdFinEquiv (TwoBuild.bitCode h, letter σ)) =
      (S p (Fin.rev ν)).evaluate h σ := by
  simp only [regionTablesHigh, reverseTabulationTables, Function.comp_apply, TreeServers.regionTables,
    Equiv.symm_apply_apply]

/-- The unmodified routine writes exactly the bit stored at TWO's high-first region address. -/
theorem tabulate_result_high_eq_tabulated_database {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] {j jStar q : ℕ} {labels : TruncationLabels j jStar}
    (S : BlockSummaryFamily Alphabet labels) (p : TabulationPair Alphabet labels)
    (ξ : (Fin (lagrangeWidth j) → Alphabet) → F2)
    (letter : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin q)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet))) :
    tabulateResult (regionTablesHigh S p ξ letter) (highSummaryIndex h) =
      tabulatedDatabase S ξ (p, h) := by
  rw [regionTablesHigh, highSummaryIndex_eq_regionIndex_reverse, tabulate_result_reverse,
    TreeServers.tabulate_result_eq_tabulated_database]

end DesignPIR.Lib.TwoServers
