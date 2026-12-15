import DesignPIR.Proofs.thm_main_design
import DesignPIR.Statements.Codes
import DesignPIR.Lib.Legacy.Statements.Codes
import DesignPIR.Lib.CodeCors.MainDesign
import DesignPIR.Lib.CodeCors.FourDPF

namespace DesignPIR

open Lib.CodeCors

theorem cor_4dpf : Statements.cor_4dpf := by
  obtain ⟨K, n₀, hK, hDesign⟩ := exists_bounded_design thm_main_design
  refine ⟨K, n₀, hK, ?_⟩
  intro n hn
  obtain ⟨w, G, record, hG, hCost⟩ := hDesign n hn
  refine ⟨cost 2 G.querySets, cost 2 G.answerSets, hCost, ?_⟩
  intro ℓ hℓ
  exact Doubling.exists_four_dpf (by omega : 1 ≤ n) ℓ
    (designReply G record) (designShift G record) (designSelect G record)
    (fun db Y i => design_shift_identity G record hG db i Y)

end DesignPIR
