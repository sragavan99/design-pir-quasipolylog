import DesignPIR.Defs.RowPolyMore
import DesignPIR.Lib.RowPoly.Flags
import DesignPIR.Lib.RowPoly.SplitArithmetic

/-! Split levels, child counts, and the invariants used along a split chain. -/

namespace DesignPIR.Lib.RowPolySplit

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]

lemma outsideCount_mul_pow_le_profile (flag : DualFlag V) (ρ : I → Dual V)
    {j : ℕ} (hj : j ≤ Module.finrank F2 V) :
    (outsideCount flag j ρ : ℝ) * (Real.sqrt 2) ^ j ≤ flagProfile flag ρ := by
  rw [mul_comm]
  exact le_sup' (fun j => (Real.sqrt 2) ^ j * (outsideCount flag j ρ : ℝ)) (mem_range.mpr (Nat.lt_succ_of_le hj))

lemma root_count_le_profile (flag : DualFlag V) (ρ : I → Dual V) (x : V) :
    ((Difference.mk x 0 ρ).count : ℝ) ≤ flagProfile flag ρ := by
  classical
  let flag' : RowPoly.DualFlag V :=
    ⟨flag.subspace, flag.monotone_subspace, flag.finrank_subspace⟩
  have hzero : flag.subspace 0 = ⊥ := flag'.subspace_zero
  have hcount : (Difference.mk x 0 ρ).count ≤ outsideCount flag 0 ρ := by
    unfold Difference.count detectionCount hammingWeight hammingNorm outsideCount
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and, hzero, Submodule.mem_bot] at hi ⊢
    intro hρi
    exact hi (by simp [hρi])
  exact (Nat.cast_le.mpr hcount).trans (by
    simpa only [pow_zero, mul_one] using
      outsideCount_mul_pow_le_profile flag ρ (Nat.zero_le _))

lemma splitLevel_le_nat_iff {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 2 ≤ n) (p : ℕ) :
    splitLevel L n hL hn ≤ (p : ℤ) ↔
      17 * L ≤ ((n - 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ p := by
  have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have harg : 0 < 17 * L / ((n - 1 : ℕ) : ℝ) := by positivity
  rw [splitLevel, Int.ceil_le, Real.logb_le_iff_le_rpow Real.one_lt_sqrt_two harg,
    Int.cast_natCast, Real.rpow_natCast, div_le_iff₀ hden, mul_comm ((Real.sqrt 2) ^ p)]

lemma is_split_level_toNat {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 2 ≤ n)
    (hp : 0 ≤ splitLevel L n hL hn) :
    RowPoly.is_split_level L n (splitLevel L n hL hn).toNat := by
  refine ⟨(splitLevel_le_nat_iff hL hn _).mp (by omega), ?_⟩
  intro j hj
  exact lt_of_not_ge (fun h => by
    have := (splitLevel_le_nat_iff hL hn j).mpr h
    omega)

lemma splitLevel_bounds {L : ℝ} {n m : ℕ} (hL : 0 < L) (hn : 2 ≤ n) (hnL : (n : ℝ) ≤ L)
    (hb : 256 * L ≤ (Real.sqrt 2) ^ m) :
    1 ≤ splitLevel L n hL hn ∧ splitLevel L n hL hn ≤ (m : ℤ) - 7 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp6 : (Real.sqrt 2) ^ 6 = 8 := by
    change (Real.sqrt 2) ^ (2 * 3 : ℕ) = 8
    rw [pow_mul, hs]
    norm_num
  have hp7 : (Real.sqrt 2) ^ 7 = 8 * Real.sqrt 2 := by
    change (Real.sqrt 2) ^ (6 + 1 : ℕ) = 8 * Real.sqrt 2
    rw [pow_succ, hp6]
  have hm : 7 ≤ m := by
    by_contra! hm
    have hpow := pow_le_pow_right₀ Real.one_lt_sqrt_two.le (show m ≤ 6 by omega)
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hb, hpow, hp6, hn', hnL]
  constructor
  · have hlt : ((n - 1 : ℕ) : ℝ) < 17 * L := by
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
      linarith only [hcast, hnL, hL]
    by_contra! hp
    have h := (splitLevel_le_nat_iff hL hn 0).mp (by omega)
    simp only [pow_zero, mul_one, not_le.mpr hlt] at h
  · suffices hp : splitLevel L n hL hn ≤ ((m - 7 : ℕ) : ℤ) by omega
    apply (splitLevel_le_nat_iff hL hn (m - 7)).mpr
    have hcoef : (17 : ℝ) * (Real.sqrt 2) ^ 7 ≤ 256 := by
      rw [hp7]
      linarith only [Real.sqrt_two_lt_three_halves]
    have hpow : 17 * L ≤ (Real.sqrt 2) ^ (m - 7) := by
      apply (mul_le_mul_iff_left₀ (show 0 < (Real.sqrt 2) ^ 7 by positivity)).mp
      rw [← pow_add, Nat.sub_add_cancel hm]
      calc
        17 * L * (Real.sqrt 2) ^ 7 = (17 * (Real.sqrt 2) ^ 7) * L := by ring
        _ ≤ 256 * L := mul_le_mul_of_nonneg_right hcoef hL.le
        _ ≤ (Real.sqrt 2) ^ m := hb
    have hn' : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n - 1 by omega)
    exact hpow.trans (le_mul_of_one_le_left (by positivity) hn')

lemma split_child_count_lt {n c : ℕ} (hn : 2 ≤ n) (hc : c ≤ splitCount n hn) : c < n :=
  hc.trans_lt (RowPoly.split_parameters hn).2.1

lemma split_child_decay {n c : ℕ} (hn : 2 ≤ n) (hc : c ≤ splitCount n hn) :
    ((c - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ ((n - 1 : ℕ) : ℝ) := by
  refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg 2)).trans
    (RowPoly.split_parameters hn).2.2.1
  exact_mod_cast Nat.sub_le_sub_right hc 1

lemma split_chain_step {flag : DualFlag V} {ρ : I → Dual V} {x : V} {r : ℕ}
    {hL : 0 < flagProfile flag ρ} {chain : Fin (r + 1) → Difference V I}
    (hchain : is_split_chain flag x ρ hL chain) (s : Fin r) :
    ∃ (hn : 2 ≤ (chain s.castSucc).count) (μ : Dual V),
      μ ∈ flag.subspace ((splitLevel (flagProfile flag ρ) (chain s.castSucc).count hL hn).toNat + 1) ∧
      (chain s.succ).count ≤ splitCount (chain s.castSucc).count hn ∧
      (∀ i ∉ (chain s.castSucc).detectedRows, (chain s.succ).forms i = (chain s.castSucc).forms i) ∧
      (∀ i, (chain s.succ).forms i = (chain s.castSucc).forms i ∨
        (chain s.succ).forms i = (chain s.castSucc).forms i + μ ∨
        (chain s.succ).forms i = μ) := by
  obtain ⟨hn, _, _, _, μ, hμ, children, hsplit, hmem⟩ := hchain.2 s
  obtain ⟨hcount, hsame, hform⟩ := hsplit.2 _ hmem
  refine ⟨hn, μ, hμ, hcount, hsame, fun i => ?_⟩
  by_cases hi : i ∈ (chain s.castSucc).detectedRows
  · exact hform i hi
  · exact Or.inl (hsame i hi)

lemma outsideCount_le_of_aligned (flag : DualFlag V) {j : ℕ} {σ ρ : I → Dual V}
    (halign : ∀ i, σ i ∈ flag.subspace j ∨ σ i - ρ i ∈ flag.subspace j) :
    outsideCount flag j σ ≤ outsideCount flag j ρ := by
  classical
  unfold outsideCount
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  intro hρ
  rcases halign i with hσ | hdiff
  · exact hi hσ
  · exact hi (by simpa only [sub_add_cancel] using (flag.subspace j).add_mem hdiff hρ)

lemma is_split_chain_snoc {flag : DualFlag V} {ρ : I → Dual V} {x : V} {r : ℕ}
    {hL : 0 < flagProfile flag ρ} {chain : Fin (r + 1) → Difference V I}
    (hchain : is_split_chain flag x ρ hL chain) {d : Difference V I}
    {hn : 2 ≤ (chain (Fin.last r)).count} {μ : Dual V} {children : List (Difference V I)}
    (hp : 0 ≤ splitLevel (flagProfile flag ρ) (chain (Fin.last r)).count hL hn)
    (hpdim : (splitLevel (flagProfile flag ρ) (chain (Fin.last r)).count hL hn).toNat <
      Module.finrank F2 V)
    (hout : outsideCount flag (splitLevel (flagProfile flag ρ) (chain (Fin.last r)).count hL hn).toNat
      (chain (Fin.last r)).forms ≤ splitAllowance (chain (Fin.last r)).count hn)
    (hμ : μ ∈ flag.subspace ((splitLevel (flagProfile flag ρ) (chain (Fin.last r)).count hL hn).toNat + 1))
    (hsplit : is_split_sum (chain (Fin.last r)) hn μ children) (hd : d ∈ children) :
    is_split_chain flag x ρ hL (Fin.snoc chain d) := by
  refine ⟨by rw [Fin.snoc_apply_zero, hchain.1], fun s => ?_⟩
  refine Fin.lastCases ?_ (fun t => ?_) s
  · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    exact ⟨hn, hp, hpdim, hout, μ, hμ, children, hsplit, hd⟩
  · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hchain.2 t

end DesignPIR.Lib.RowPolySplit
