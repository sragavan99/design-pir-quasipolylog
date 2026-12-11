import DesignPIR.Proofs.thm_linear_lb

namespace DesignPIR

theorem thm_linear_lb_4 : Statements.thm_linear_lb_4 := by
  refine ⟨17, by norm_num, ?_⟩
  intro F _ _ n P _ _ code hn hpriv hrec
  let a := P.queryLogCard
  let ℓ := P.answerCap
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨q, _⟩ := (P.law i).support_nonempty
  let _ : Nonempty (P.Query 0) := ⟨q 0⟩
  let _ : Nonempty (P.Query 1) := ⟨q 1⟩
  have hc0 : 0 < Nat.card (P.Query 0) := Nat.card_pos
  have hc1 : 0 < Nat.card (P.Query 1) := Nat.card_pos
  have ha : 1 ≤ a := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast (show 2 ≤ Nat.card (P.Query 0) + Nat.card (P.Query 1) by omega))
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  let A := a + (ℓ : ℝ)
  have hA : 2 ≤ A := by dsimp only [A]; linarith only [ha, hℓR]
  have hAp : 0 < A := by linarith only [hA]
  let k := ⌈a⌉₊
  have hak : a ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 1 ≤ k := by exact_mod_cast ha.trans hak
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkhi : (k : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith only [ha])
  have hA2 : A + 1 ≤ A ^ 2 := by
    nlinarith only [hA, mul_nonneg (sub_nonneg.mpr hA) hAp.le]
  have hkle : ((k + 1 : ℕ) : ℝ) ≤ A ^ 2 := by
    apply le_trans ?_ hA2
    push_cast
    dsimp only [A]
    linarith only [hkhi, hℓR]
  have hℓkle : ((ℓ + k : ℕ) : ℝ) ≤ A ^ 2 := by
    apply le_trans ?_ hA2
    push_cast
    dsimp only [A]
    linarith only [hkhi]
  have hlogB : Real.logb 2 ((ℓ + k).choose k) ≤ (ℓ : ℝ) * (2 * Real.logb 2 A) := by
    have hBn : (ℓ + k).choose k ≤ (k + 1) ^ ℓ := by
      rw [← Nat.choose_symm_add, Nat.add_comm]
      exact Nat.choose_add_le_add_one_pow k ℓ
    have hBp : (0 : ℝ) < (ℓ + k).choose k := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left k ℓ)
    have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hBp
      (show ((ℓ + k).choose k : ℝ) ≤ (↑(k + 1 : ℕ) : ℝ) ^ ℓ by exact_mod_cast hBn)
    rw [Real.logb_pow] at hb
    have hklog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hkle
    rw [Real.logb_pow] at hklog
    exact hb.trans (mul_le_mul_of_nonneg_left hklog (Nat.cast_nonneg ℓ))
  have hloglk := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hℓkle
  rw [Real.logb_pow, Nat.cast_ofNat] at hloglk
  have hlogA : 1 ≤ Real.logb 2 A := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hA
  have hlogAℓ := le_mul_of_one_le_left (zero_le_one.trans hlogA) hℓR
  have hnd : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change (n : ℝ) ≤ A ^ ((17 : ℝ) * (ℓ : ℝ))
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hnd (Real.rpow_pos_of_pos hAp _)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hAp]
  have hmaster := thm_linear_lb F n P code hn hpriv hrec k hk
  change Real.logb 2 n ≤ a / k + Real.logb 2 ((ℓ + k).choose k) + 7 * Real.logb 2 (ℓ + k : ℕ) at hmaster
  have hdiv : a / k ≤ 1 := (div_le_one hkR).mpr hak
  nlinarith only [hmaster, hdiv, hlogB, hloglk, hlogAℓ, hlogA]

end DesignPIR
