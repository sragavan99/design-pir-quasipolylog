import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPolyInterp.WordParity

namespace DesignPIR

open Finset Lib.RowPolyInterp

theorem lem_words_parity : Statements.lem_words_parity := by
  intro h D m ℓ _ _ hm W hW b Q
  constructor
  · dsimp only [Q]
    rw [coeff_sum_shifted_words, matchingWords_zero, hW.2.2.2.1,
      Finsupp.support_zero, sdiff_empty, one_mul]
  · intro β hβ hwt
    have hnonzero : β ≠ 0 := by
      rintro rfl
      simpa [wt] using hwt.1
    have hcoeff := MvPolynomial.mem_support_iff.mp hβ
    apply hcoeff
    dsimp only [Q]
    rw [coeff_sum_shifted_words, matchingWords_even ℓ hm W hW β hnonzero hwt.2, zero_mul]

end DesignPIR
