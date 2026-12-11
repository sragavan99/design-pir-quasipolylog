import DesignPIR.Statements.RowPolyMore
import DesignPIR.Lib.RowPolySplit.Chain

namespace DesignPIR

open Lib.RowPolySplit

theorem lem_chain_inv : Statements.lem_chain_inv := by
  intro V I _ _ _ _ k hk flag ρ x L hL hb r chain hchain
  have hb₁ : 256 * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V := by
    have hk' : (256 : ℝ) ≤ 256 ^ k := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 256) hk)
    exact (mul_le_mul_of_nonneg_right hk' hL.le).trans hb
  have hcount (s : Fin (r + 1)) : ((chain s).count : ℝ) ≤ L := by
    induction s using Fin.induction with
    | zero => rw [hchain.1]; exact root_count_le_profile flag ρ x
    | succ s ih =>
      obtain ⟨hn, _, _, hc, _, _⟩ := split_chain_step hchain s
      exact (Nat.cast_le.mpr (split_child_count_lt hn hc).le).trans ih
  have hbounds (s : Fin (r + 1)) (hn : 2 ≤ (chain s).count) :
      1 ≤ splitLevel (L) (chain s).count hL hn ∧
      splitLevel (L) (chain s).count hL hn ≤ (Module.finrank F2 V : ℤ) - 7 :=
    splitLevel_bounds hL hn (hcount s) hb₁
  have hstep (s : Fin r) (hn : 2 ≤ (chain s.succ).count)
      (hn' : 2 ≤ (chain s.castSucc).count) :
      splitLevel (L) (chain s.castSucc).count hL hn' <
        splitLevel (L) (chain s.succ).count hL hn := by
    obtain ⟨_, _, _, hc, _, _⟩ := split_chain_step hchain s
    have hp := (hbounds s.castSucc hn').1
    have hq := (hbounds s.succ hn).1
    have hlt := Lib.RowPoly.split_level_lt_of_count_decay
      (is_split_level_toNat hL hn' (by omega)) (is_split_level_toNat hL hn (by omega))
      (by omega) (split_child_decay hn' hc)
    omega
  have hprev (s : Fin (r + 1)) : ∀ (hn : 2 ≤ (chain s).count) (t : Fin (r + 1)), t < s →
      ∃ ht : 2 ≤ (chain t).count,
        splitLevel (L) (chain t).count hL ht <
          splitLevel (L) (chain s).count hL hn := by
    induction s using Fin.induction with
    | zero =>
      intro _ t ht
      change t.val < 0 at ht
      omega
    | succ s ih =>
      intro hn t ht
      obtain ⟨hn', _, _, _, _, _⟩ := split_chain_step hchain s
      have hlevel := hstep s hn hn'
      have ht' : t ≤ s.castSucc := by
        change t.val ≤ s.val
        change t.val < s.val + 1 at ht
        omega
      rcases ht'.eq_or_lt with rfl | hlt
      · exact ⟨hn', hlevel⟩
      · obtain ⟨ht, htlevel⟩ := ih hn' t hlt
        exact ⟨ht, htlevel.trans hlevel⟩
  have halign (s : Fin (r + 1)) : ∀ (hn : 2 ≤ (chain s).count) (i : I),
      let p := (splitLevel (L) (chain s).count hL hn).toNat
      (chain s).forms i ∈ flag.subspace p ∨ (chain s).forms i - ρ i ∈ flag.subspace p := by
    induction s using Fin.induction with
    | zero =>
      intro hn i
      right
      simp only [hchain.1, sub_self, Submodule.zero_mem]
    | succ s ih =>
      intro hn i
      dsimp only
      obtain ⟨hn', μ, hμ, _, _, hforms⟩ := split_chain_step hchain s
      have hp := (hbounds s.castSucc hn').1
      have hq := (hbounds s.succ hn).1
      have hlevel := hstep s hn hn'
      let q := (splitLevel (L) (chain s.succ).count hL hn).toNat
      change μ ∈ flag.subspace ((splitLevel L (chain s.castSucc).count hL hn').toNat + 1) at hμ
      have hμq : μ ∈ flag.subspace q := flag.monotone_subspace (by omega) hμ
      have hle : (splitLevel L (chain s.castSucc).count hL hn').toNat ≤ q := by omega
      have hmove : (chain s.castSucc).forms i ∈ flag.subspace q ∨
          (chain s.castSucc).forms i - ρ i ∈ flag.subspace q :=
        (ih hn' i).imp (fun h => flag.monotone_subspace hle h) (fun h => flag.monotone_subspace hle h)
      rcases hforms i with h | h | h
      · rw [h]; exact hmove
      · rw [h]
        rcases hmove with hσ | hdiff
        · exact Or.inl ((flag.subspace q).add_mem hσ hμq)
        · right
          rw [add_comm _ μ, add_sub_assoc]
          exact (flag.subspace q).add_mem hμq hdiff
      · exact Or.inl (h ▸ hμq)
  intro s hn
  obtain ⟨hp, hpm⟩ := hbounds s hn
  refine ⟨hp, hpm, hprev s hn, halign s hn, ?_⟩
  let p := (splitLevel (L) (chain s).count hL hn).toNat
  have hpn : p ≤ Module.finrank F2 V := by omega
  have hout := outsideCount_le_of_aligned flag (halign s hn)
  apply Lib.RowPoly.le_split_allowance_of_profile (is_split_level_toNat hL hn (by omega))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hout) (by positivity)).trans
    (outsideCount_mul_pow_le_profile flag ρ hpn)

end DesignPIR
