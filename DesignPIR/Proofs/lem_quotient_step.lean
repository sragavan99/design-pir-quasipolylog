import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.QuotientStep

namespace DesignPIR

theorem lem_quotient_step : Statements.lem_quotient_step := by
  intro V I _ _ _ _ k hk δ hw hc ⟨Lq, hdet, hagree⟩
  let δ' : Lib.RowPoly.Difference V I := ⟨δ.x, δ.y, δ.forms⟩
  obtain ⟨L, hL1, hL2⟩ := Lib.RowPoly.quotient_step (k := k - 1) (δ := δ') hw
    (by simpa [δ', Lib.RowPoly.Difference.count, Difference.count, detectionCount,
      hammingWeight, Lib.RowPoly.hammingWeight, hammingNorm, Lib.RowPoly.Difference.direction,
      Difference.direction] using hc) Lq
    ⟨fun t ht => by
      have := hdet t ht
      convert this using 1
      unfold detectionCount Lib.RowPoly.detectionCount hammingWeight Lib.RowPoly.hammingWeight
        hammingNorm
      congr 1,
     fun X _ _ g hg => by
      have := hagree X g hg
      simp only [evaluationSum, Lib.RowPoly.evaluationSum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at this ⊢
      exact this⟩
  have hk' : k - 1 + 1 = k := by omega
  refine ⟨L, fun t ht => ?_, fun X _ _ g hg => ?_⟩
  · have := hL1 t ht
    rw [hk'] at this
    simpa [detectionCount, Lib.RowPoly.detectionCount, hammingWeight,
      Lib.RowPoly.hammingWeight, hammingNorm] using this
  · have := hL2 X g (by rw [hk']; exact hg)
    simpa [evaluationSum, Lib.RowPoly.evaluationSum, Difference.apply,
      Lib.RowPoly.Difference.apply] using this

end DesignPIR
