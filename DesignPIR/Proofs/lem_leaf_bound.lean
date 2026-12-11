import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPolySplit.LeafBound
import DesignPIR.Proofs.lem_chain_inv

namespace DesignPIR

open Lib.RowPolySplit

theorem lem_leaf_bound : Statements.lem_leaf_bound := by
  intro V I _ _ _ _ k hk flag ρ x L hL hb r chain hchain _ j hj
  have hbase := outsideCount_mul_pow_le_profile flag ρ hj
  have hclaim (s : Fin (r + 1)) :
      outsideCount flag j (chain s).forms ≤ outsideCount flag j ρ ∨
        reservedProfile flag (chain s) j < 166 * L := by
    induction s using Fin.induction with
    | zero => rw [hchain.1]; exact Or.inl le_rfl
    | succ s ih =>
      obtain ⟨hn, μ, hμ, hc, hsame, hforms⟩ := split_chain_step hchain s
      have hdec := reservedProfile_child_le flag j hn hc hsame
      rcases ih with hroot | hres
      · let p := (splitLevel L (chain s.castSucc).count hL hn).toNat
        by_cases hjp : j ≤ p
        · right
          have hp := (lem_chain_inv V I k hk flag ρ x hL hb r chain hchain s.castSucc hn).1
          change 1 ≤ splitLevel L (chain s.castSucc).count hL hn at hp
          have hentry := split_reserve_entry_lt (is_split_level_toNat hL hn (by omega))
            (by omega) hjp
          apply hdec.trans_lt
          calc
            reservedProfile flag (chain s.castSucc) j
                ≤ L + Lib.RowPoly.splitReserve * (((chain s.castSucc).count - 1 : ℕ) : ℝ) *
                  (Real.sqrt 2) ^ j := by
              unfold reservedProfile
              rw [add_mul]
              exact add_le_add
                ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hroot) (by positivity)).trans hbase) le_rfl
            _ < 166 * L := hentry
        · left
          have hμj : μ ∈ flag.subspace j := flag.monotone_subspace (show p + 1 ≤ j by omega) hμ
          exact (outsideCount_child_le_of_mem flag hμj hforms).trans hroot
      · exact Or.inr (hdec.trans_lt hres)
  apply (lt_div_iff₀ (by positivity : 0 < (Real.sqrt 2) ^ j)).mpr
  rcases hclaim (Fin.last r) with hroot | hres
  · apply ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hroot) (by positivity)).trans hbase).trans_lt
    linarith only [hL]
  · exact (outsideCount_mul_pow_le_reservedProfile flag _ j).trans_lt hres

end DesignPIR
