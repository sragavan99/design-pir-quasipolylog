import DesignPIR.Statements.BlockSummary
import DesignPIR.Lib.Block.Degree
import DesignPIR.Lib.Block.Summary
import DesignPIR.Proofs.lem_tower
import DesignPIR.Proofs.cor_lagrange_tower

namespace DesignPIR

open Lib.Block

theorem lem_block_summary : Statements.lem_block_summary := by
  intro j jStar _ _ Alphabet _ _ hq labels data hd
  have hcap : (lagrangeTower jStar).querySets ⊆ lagrangeQueryDictionary jStar := by
    intro u hu
    simpa [lagrangeQueryDictionary, cappedDictionary] using (lem_tower jStar).2.1 u hu
  have hdeg : (lagrangeTower jStar).HasTableDegree (2 ^ jStar) :=
    fun m hm => ((lem_tower jStar).2.2.2.1 m hm).1.le
  have valid := valid_of_hasEntryLayout (Alphabet := Alphabet) data hcap hdeg
  have : Nonempty Alphabet := Fintype.card_pos_iff.mp (by omega)
  let layout : BlockSummaryLayout Alphabet jStar :=
    entryLayout jStar (cor_lagrange_tower.1 _ _) (by omega)
  let S := summaryFamily data layout
  have hS : S.HasEntryLayout data := summaryFamily_hasEntryLayout hd layout
  exact ⟨⟨S, valid S hS, hS⟩, valid⟩

end DesignPIR
