import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.OneSplit

namespace DesignPIR

open Finset

theorem lem_split_direction : Statements.lem_split_direction := by
  classical
  intro V I _ _ _ _ flag σ w p hp hc
  let flag' : Lib.RowPoly.DualFlag V :=
    ⟨flag.subspace, flag.monotone_subspace, flag.finrank_subspace⟩
  obtain ⟨v, μ, hμ, hμv, hμw, hv⟩ := Lib.RowPoly.exists_split_direction flag' σ w hp
    (by
      convert hc using 1
      · unfold outsideCount Lib.RowPoly.outsideCount
        congr 1
      · unfold detectionCount hammingWeight Lib.RowPoly.hammingWeight hammingNorm
        congr 1)
  have hout : ∀ i, σ i v = 1 → σ i ∉ flag.subspace p := fun i hi hin => by
    have := hv (σ i) hin
    rw [hi] at this
    exact one_ne_zero this
  refine ⟨v, μ, hμ, hμv, hμw, hout, ?_⟩
  simp only [detectionCount, hammingWeight, hammingNorm, outsideCount]
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hout i (Lib.RowPoly.f2_eq_one_of_ne_zero hi)

end DesignPIR
