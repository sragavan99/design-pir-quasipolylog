import DesignPIR.Lib.Legacy.Proofs.thm_cds_split
import DesignPIR.Proofs.thm_main_design
import DesignPIR.Lib.Main.CommunicationBound
import DesignPIR.Lib.PrivateProduct.Reductions

namespace DesignPIR

open Filter Lib.PrivateProduct

theorem cor_cds_pparty : Statements.cor_cds_pparty := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have ha : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
      (p : ℕ) (hp : 1 ≤ p) (part : Fin ℓ → Fin p),
      ∃ P : SplitIndexCDS F2 hℓ hp part,
        P.Correct (splitIndexPredicate hℓ hp part) ∧
        P.Private (splitIndexPredicate hℓ hp part) ∧
        (P.comm : ℝ) ≤ C * (p : ℝ) ^ 3 * (2 : ℝ) ^ (K * (Real.logb 2 ℓ) ^ 2) := by
    obtain ⟨err, herr, hdesign⟩ := thm_main_design
    have hevent := (Lib.Main.add_one_isLittleO_of_isBigO herr).bound
      (c := 1) zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
    let L := max 1 N
    let K := |gamma 24 / 2| + 1
    have hK : 0 < K := by dsimp [K]; positivity
    let C := 7 * (2 : ℝ) ^ (K * (Real.logb 2 L) ^ 2)
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C, K, hC, hK, ?_⟩
    intro ℓ hℓ p hp part
    let m := max ℓ L
    let n := 2 ^ m
    have hℓm : ℓ ≤ m := le_max_left _ _
    have hm : 1 ≤ m := hℓ.trans hℓm
    have hn : 2 ≤ n := by
      change 2 ^ 1 ≤ 2 ^ m
      exact Nat.pow_le_pow_right (by decide) hm
    have hNn : N ≤ n := (le_max_right 1 N).trans ((le_max_right ℓ L).trans m.lt_two_pow_self.le)
    have hlog : Real.logb 2 (n : ℝ) = m := by
      simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
    have hllog : loglog n = Real.logb 2 m := by
      unfold loglog
      rw [hlog]
    obtain ⟨w, hw, F, hF, hsize⟩ := hdesign n hn
    have hmw : m ≤ w := by
      rw [hlog] at hw
      exact_mod_cast hw
    have hw' : ℓ ≤ w := hℓm.trans hmw
    let D := cost 2 F.querySets + cost 2 F.answerSets
    have herr' : err n ≤ loglog n ^ 2 := by
      have h := hN n hNn
      have hnorm : |err n + 1| ≤ loglog n ^ 2 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (loglog n))] using h
      linarith only [le_abs_self (err n + 1), hnorm]
    have hsize' : Real.logb 2 (D : ℝ) ≤ K * (Real.logb 2 m) ^ 2 := by
      have hk : gamma 24 / 2 ≤ |gamma 24 / 2| := le_abs_self _
      rw [← hllog]
      calc
        _ ≤ gamma 24 / 2 * loglog n ^ 2 + err n := by simpa [D] using hsize
        _ ≤ |gamma 24 / 2| * loglog n ^ 2 + loglog n ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) herr'
        _ = _ := by rw [show K = |gamma 24 / 2| + 1 from rfl, add_mul, one_mul]
    have hD : (D : ℝ) ≤ (2 : ℝ) ^ (K * (Real.logb 2 m) ^ 2) := by
      by_cases hzero : D = 0
      · simp only [hzero, Nat.cast_zero]
        positivity
      · exact (Real.logb_le_iff_le_rpow hb (by exact_mod_cast Nat.pos_of_ne_zero hzero)).mp hsize'
    obtain ⟨G, _, _, _, hCompile⟩ := Legacy.thm_cds_split p hp
    have hpad : ∀ part' : Fin w → Fin p, ∃ P : SplitIndexCDS F2 (hℓ.trans hw') hp part',
        P.Correct (splitIndexPredicate (hℓ.trans hw') hp part') ∧
        P.Private (splitIndexPredicate (hℓ.trans hw') hp part') ∧ P.comm ≤ 7 * p ^ 3 * D := by
      intro part'
      obtain ⟨P, hPc, hPp, _, _, hcost⟩ := hCompile w (hℓ.trans hw') F
        F.querySets F.answerSets hF (by rfl) (by rfl) F2 (by simp) part'
      exact ⟨P, hPc, hPp, by simpa [D, ZMod.card] using hcost⟩
    obtain ⟨P, hPc, hPp, hcost⟩ := exists_padded_protocol hℓ hp hw' part _ hpad
    have hsq : (Real.logb 2 m) ^ 2 ≤ (Real.logb 2 L) ^ 2 + (Real.logb 2 ℓ) ^ 2 := by
      rcases le_total ℓ L with h | h
      · rw [show m = L from max_eq_right h]
        linarith only [sq_nonneg (Real.logb 2 ℓ)]
      · rw [show m = ℓ from max_eq_left h]
        linarith only [sq_nonneg (Real.logb 2 L)]
    have hpow := (Real.rpow_le_rpow_left_iff hb).2 (mul_le_mul_of_nonneg_left hsq hK.le)
    rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hpow
    refine ⟨P, hPc, hPp, ?_⟩
    calc
      (P.comm : ℝ) ≤ 7 * (p : ℝ) ^ 3 * (D : ℝ) := by exact_mod_cast hcost
      _ ≤ 7 * (p : ℝ) ^ 3 *
          ((2 : ℝ) ^ (K * (Real.logb 2 L) ^ 2) * (2 : ℝ) ^ (K * (Real.logb 2 ℓ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hD.trans hpow) (by positivity)
      _ = _ := by dsimp [C]; ring
  refine ⟨ha, ?_⟩
  obtain ⟨C, K, hC, hK, hSplit⟩ := ha
  refine ⟨C, K, hC, hK, ?_⟩
  intro p hp v hv f
  cases p with
  | zero => omega
  | succ q =>
      have hq : 1 ≤ q := by omega
      have hℓpos : 0 < q * v := by positivity
      have hℓ : 1 ≤ q * v := hℓpos
      obtain ⟨P, hc, hP, hcost⟩ := exists_truth_table_protocol hq hℓ f _
        (hSplit (q * v) hℓ q hq)
      have hℓ' : (1 : ℝ) ≤ ((q * v : ℕ) : ℝ) := by exact_mod_cast hℓ
      have harg : ((q * v : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * v := by
        exact_mod_cast Nat.mul_le_mul_right v (Nat.le_succ q)
      have hlog := Real.logb_le_logb_of_le hb (zero_lt_one.trans_le hℓ') harg
      have hsq := pow_le_pow_left₀ (Real.logb_nonneg hb hℓ') hlog 2
      have hpow := (Real.rpow_le_rpow_left_iff hb).2 (mul_le_mul_of_nonneg_left hsq hK.le)
      refine ⟨P, hc, hP, hcost.trans ?_⟩
      have hq' : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ q
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg q) hq' 3) hC.le) hpow (by positivity) (by positivity)

end DesignPIR
