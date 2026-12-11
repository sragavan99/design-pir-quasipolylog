import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.LetterWeights

namespace DesignPIR

theorem lem_id_to_table : Statements.lem_id_to_table := by
  intro h D m hh hD hm φ hφ ⟨L, _, _, _, hdet, hagree⟩
  obtain ⟨W, hW⟩ := Lib.RowPoly.exists_word_family_of_interpolation_identity hh hD hm φ hφ L
    ⟨fun t ht => by
      have := hdet t ht
      simpa [detectionCount, Lib.RowPoly.detectionCount, hammingWeight,
        Lib.RowPoly.hammingWeight, hammingNorm] using this,
     fun X _ _ g hg => by
      have := hagree X g hg
      simpa [evaluationSum, Lib.RowPoly.evaluationSum] using this⟩
  exact ⟨W, hh, hD, hm, hW⟩

end DesignPIR
