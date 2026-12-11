import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPoly.OneSplit

namespace DesignPIR

open Finset

theorem lem_one_split : Statements.lem_one_split := by
  classical
  intro V I _ _ _ _ _ flag δ p hU hp hc
  let flag' : Lib.RowPoly.DualFlag V :=
    ⟨flag.subspace, flag.monotone_subspace, flag.finrank_subspace⟩
  let δ' : Lib.RowPoly.Difference V I := ⟨δ.x, δ.y, δ.forms⟩
  have hcount : δ'.count = δ.count := by
    simp [δ', Lib.RowPoly.Difference.count, Difference.count, detectionCount, hammingWeight,
      Lib.RowPoly.hammingWeight, hammingNorm, Lib.RowPoly.Difference.direction,
      Difference.direction]
  obtain ⟨μ, hμ, children, hch, hsum⟩ := Lib.RowPoly.exists_bounded_split flag' δ' hp
    (by omega) (by rw [hcount]; exact hc)
  refine ⟨μ, hμ, children.map (fun c => ⟨c.x, c.y, c.forms⟩), ⟨?_, ?_⟩⟩
  · intro k X _ _ g _
    have := hsum X g
    simp only [Difference.listSum, Difference.apply, List.map_map]
    simpa [Lib.RowPoly.Difference.listSum, Lib.RowPoly.Difference.apply, δ',
      Function.comp_def] using this
  · intro child hchild
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hchild
    obtain ⟨hcc, hunch, halt⟩ := hch c hc
    refine ⟨?_, ?_, ?_⟩
    · have : c.count = (⟨c.x, c.y, c.forms⟩ : Difference V I).count := by
        simp [Lib.RowPoly.Difference.count, Difference.count, detectionCount, hammingWeight,
          Lib.RowPoly.hammingWeight, hammingNorm, Lib.RowPoly.Difference.direction,
          Difference.direction]
      rw [← this]
      simpa [hcount, splitCount, Lib.RowPoly.splitCount] using hcc
    · intro i hi
      apply hunch i
      intro hi'
      apply hi
      simp only [Difference.detectedRows, mem_filter, mem_univ, true_and]
      rw [Lib.RowPoly.Difference.mem_detectedRows] at hi'
      have := Lib.RowPoly.f2_eq_one_of_ne_zero hi'
      exact this
    · intro i _
      rcases halt i with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by show c.forms i = _; rw [h, add_comm]))
      · exact Or.inr (Or.inr h)

end DesignPIR
