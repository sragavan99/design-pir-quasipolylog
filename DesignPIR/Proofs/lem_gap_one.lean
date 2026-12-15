import DesignPIR.Statements.Tower
import DesignPIR.Lib.RTower.GapOne
import DesignPIR.Lib.TowerRows.GapOne

namespace DesignPIR

open Finset DesignPIR.Lib.RTower DesignPIR.Lib.TowerRows

theorem lem_gap_one : Statements.lem_gap_one := by
  intro w a S ha B _ hcard hiso
  dsimp only
  refine ⟨diff_gapOneLoweringWith a ha B S, fun u hu v hv hne =>
    disjoint_loweringRow_one hiso hu hv hne, ?_⟩
  intro m hm
  have hproper := ssubset_of_mem_gapOneLoweringWith_terms hcard hm
  obtain ⟨v, hv, hvrow⟩ := exists_image_of_mem_gapOneLoweringWith_terms hm
  have hvInj : Set.InjOn v (↑S : Set (Finset (Fin w))) := by
    intro u hu u' hu' h
    by_contra hne
    exact disjoint_left.mp (disjoint_loweringRow_one hiso hu hu' hne) (hvrow u hu)
      (h ▸ hvrow u' hu')
  refine ⟨hproper, ?_, fun u => v u.1, ?_, ?_, ?_⟩
  · rw [← hv, card_image_of_injOn hvInj]
  · rw [← hv]
    ext b
    simp only [mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
  · exact fun u => mem_loweringRow_one_iff.mp (hvrow u.1 u.2)
  · intro u p hp
    refine ⟨hv ▸ mem_image_of_mem v u.2, (mem_iff_mem_of_mem_loweringRow_one (hvrow u.1 u.2)
      hp.2.2.1).mpr hp.2.1, fun h => hp.2.2.1 (hproper.le h),
      ?_⟩
    intro b hb hne
    obtain ⟨r, hr, rfl⟩ := mem_image.mp (hv.symm ▸ hb)
    have hru : r ≠ u.1 := fun h => hne (congrArg v h)
    exact fun h => hp.2.2.2 r hr hru ((mem_iff_mem_of_mem_loweringRow_one (hvrow r hr)
      hp.2.2.1).mp h)

end DesignPIR
