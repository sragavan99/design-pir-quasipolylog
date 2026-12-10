import DesignPIR.Defs.Schedule

/-! Counting and communication estimates for the schedule of “A schedule for any slope”. -/

namespace DesignPIR.Lib.GeneralSchedule

open Finset

private theorem rot_class_card_le {m : ℕ} (u : Finset (Fin (m + 1))) :
    (rotClass u).card ≤ m + 1 := by
  unfold rotClass
  exact card_image_le.trans_eq (by simp)

theorem query_sets_card_le {m : ℕ} (G : MLPoly (Fin (m + 1))) :
    G.querySets.card ≤ (m + 1) * rot G := by
  let classes := G.querySets.image rotClass
  calc
    G.querySets.card ≤ (classes.biUnion id).card := by
      apply card_le_card
      intro u hu
      apply mem_biUnion.mpr
      refine ⟨rotClass u, mem_image_of_mem _ hu, ?_⟩
      unfold rotClass rotateSet
      exact mem_image.mpr ⟨0, mem_univ _, by simp⟩
    _ ≤ ∑ c ∈ classes, c.card := card_biUnion_le
    _ ≤ ∑ _ ∈ classes, (m + 1) := by
      apply sum_le_sum
      intro c hc
      obtain ⟨u, _, rfl⟩ := mem_image.mp hc
      exact rot_class_card_le u
    _ = (m + 1) * rot G := by simp [classes, rot, Nat.mul_comm]

private theorem nat_le_rpow_logb (x : ℕ) :
    (x : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hx)]

theorem query_cost_le_rpow {m k l : ℕ} (G : MLPoly (Fin (m + 1)))
    (hcap : G.HasQueryCap k) (hwidth : m + 1 ≤ 2 ^ l) :
    (cost 2 G.querySets : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) + Real.logb 2 (rot G) + k) := by
  have hcost : cost 2 G.querySets ≤ G.querySets.card * 2 ^ k := by
    unfold cost
    calc
      (∑ u ∈ G.querySets, 2 ^ u.card) ≤ ∑ _ ∈ G.querySets, 2 ^ k := by
        exact sum_le_sum fun u hu => Nat.pow_le_pow_right (by decide) (hcap u hu)
      _ = _ := by simp
  have hwidth' : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (l : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hwidth
  calc
    (cost 2 G.querySets : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * rot G * 2 ^ k := by
      exact_mod_cast hcost.trans (Nat.mul_le_mul_right _ (query_sets_card_le G))
    _ ≤ (2 : ℝ) ^ (l : ℝ) * (2 : ℝ) ^ Real.logb 2 (rot G) * 2 ^ k := by
      gcongr
      exact nat_le_rpow_logb (rot G)
    _ = _ := by
      simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]

theorem logb_nat_le_of_le_rpow {x : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (h : (x : ℝ) ≤ (2 : ℝ) ^ y) : Real.logb 2 x ≤ y := by
  by_cases hx : x = 0
  · simpa [hx] using hy
  · exact (Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast Nat.pos_of_ne_zero hx)).2 h

theorem logb_nat_le_self (n : ℕ) : Real.logb 2 n ≤ n := by
  apply logb_nat_le_of_le_rpow (by positivity)
  rw [Real.rpow_natCast]
  exact_mod_cast n.lt_two_pow_self.le

theorem six_le_gamma {A : ℝ} (hA : 10 ≤ A) : 6 ≤ gamma A := by
  have hpos : 0 < A - 1 := by linarith
  have hratio : 1 < A / (A - 1) := (lt_div_iff₀ hpos).2 (by linarith)
  have hratio' : A / (A - 1) ≤ 10 / 9 := (div_le_iff₀ hpos).2 (by linarith)
  have hpow : (A / (A - 1)) ^ 6 ≤ 2 := calc
    (A / (A - 1)) ^ 6 ≤ (10 / 9 : ℝ) ^ 6 := by gcongr
    _ ≤ 2 := by norm_num
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hlog
  unfold gamma
  apply (le_div_iff₀ (Real.logb_pos one_lt_two hratio)).2
  norm_num at hlog
  exact hlog

theorem stage_ge_27 {S : SchedParams} (hS : SchedSetup S) : 27 ≤ S.J := by
  rcases hS with ⟨hA, hc, hJ⟩
  have hceil : (10 : ℕ) ≤ ⌈S.A + S.c₀⌉₊ := by
    have h := Nat.le_ceil (S.A + S.c₀)
    exact_mod_cast (show (10 : ℝ) ≤ ⌈S.A + S.c₀⌉₊ by linarith)
  unfold schedJ₀ at hJ
  omega

theorem final_cap_le {S : SchedParams} (hS : SchedSetup S) :
    (S.T : ℝ) ≤ 3 * (S.J : ℝ) + S.A + S.c₀ + 17 := by
  have hM : 0 ≤ S.M := by
    unfold SchedParams.M
    have hA : 0 ≤ S.A := le_trans (by norm_num) hS.1
    have hc := hS.2.1
    positivity
  have hT := Nat.ceil_lt_add_one hM
  unfold SchedParams.T
  unfold SchedParams.M at hT ⊢
  linarith

/-- Each pass in stage `j` is counted in the tails for stages `1` through `j`. -/
private theorem sum_tails (J : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 J, ∑ j ∈ Icc i J, f j) =
      ∑ j ∈ Icc 1 J, (j : ℝ) * f j := by
  calc
    (∑ i ∈ Icc 1 J, ∑ j ∈ Icc i J, f j) =
        ∑ j ∈ Icc 1 J, ∑ _ ∈ Icc 1 j, f j := by
      simp only [← Ico_add_one_right_eq_Icc]
      exact sum_Ico_Ico_comm 1 (J + 1) fun _ j => f j
    _ = _ := by simp [nsmul_eq_mul]

private theorem sum_Icc_one_id (J : ℕ) :
    (∑ j ∈ Icc 1 J, (j : ℝ)) = (J : ℝ) * ((J : ℝ) + 1) / 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le J)), ih]
    push_cast
    ring

private theorem sum_Icc_pass_count_bound (J : ℕ) :
    (∑ j ∈ Icc 1 J, ((J : ℝ) - j + 14)) = (J : ℝ) ^ 2 / 2 + 27 * (J : ℝ) / 2 := by
  rw [sum_add_distrib, sum_sub_distrib, sum_Icc_one_id]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

theorem weighted_pass_count_le (S : SchedParams) (hS : SchedSetup S)
    (htail : ∀ j ∈ Icc 1 S.J, (S.NGe j : ℝ) ≤ gamma S.A * ((S.J : ℝ) - j + 14)) :
    (∑ j ∈ Icc 1 S.J, ((j : ℝ) + 1) * S.ν j) ≤
      gamma S.A / 2 * (S.J : ℝ) ^ 2 + 15 * gamma S.A * S.J := by
  have hJ := stage_ge_27 hS
  have h1 : 1 ∈ Icc 1 S.J := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hcount := htail 1 h1
  norm_num at hcount
  have hsum :
      (∑ j ∈ Icc 1 S.J, ((j : ℝ) + 1) * S.ν j) =
        (S.NGe 1 : ℝ) + ∑ j ∈ Icc 1 S.J, (S.NGe j : ℝ) := by
    simp only [SchedParams.NGe, Nat.cast_sum]
    rw [sum_tails]
    simp only [add_mul, one_mul, sum_add_distrib]
    exact add_comm _ _
  have hJ' : (27 : ℝ) ≤ S.J := by exact_mod_cast hJ
  have hgamma : 0 ≤ gamma S.A := le_trans (by norm_num) (six_le_gamma hS.1)
  have hremainder : 13 * gamma S.A ≤ gamma S.A * S.J / 2 := by
    nlinarith only [mul_nonneg hgamma (show (0 : ℝ) ≤ (S.J : ℝ) - 26 by linarith)]
  calc
    (∑ j ∈ Icc 1 S.J, ((j : ℝ) + 1) * S.ν j) =
        (S.NGe 1 : ℝ) + ∑ j ∈ Icc 1 S.J, (S.NGe j : ℝ) := hsum
    _ ≤ gamma S.A * ((S.J : ℝ) - 1 + 14) +
        ∑ j ∈ Icc 1 S.J, gamma S.A * ((S.J : ℝ) - j + 14) :=
      add_le_add hcount (sum_le_sum htail)
    _ ≤ _ := by
      rw [← mul_sum, sum_Icc_pass_count_bound]
      linarith only [hremainder]

/-- The positive-width form used in the rotation lemma has one fewer position than `2^(J+1)`. -/
theorem stage_width_add_one (J : ℕ) :
    (2 ^ (J + 1) - 2 + 1 : ℕ) + 1 = 2 ^ (J + 1) := by
  have hp : 0 < (2 : ℕ) ^ J := pow_pos (by decide) _
  rw [pow_succ]
  omega

/-- A coefficient for the `J * log₂ J` term in the upload bound. -/
noncomputable def uploadCoefficient (A : ℝ) : ℝ :=
  23 * gamma A + 7 + Real.logb 2 (4 * gamma A + 2)

theorem upload_coefficient_nonneg {A : ℝ} (hA : 10 ≤ A) :
    0 ≤ uploadCoefficient A := by
  have hγ := six_le_gamma hA
  have hlog := Real.logb_nonneg one_lt_two (show 1 ≤ 4 * gamma A + 2 by linarith)
  unfold uploadCoefficient
  linarith

private theorem query_cap_le {J k N f : ℕ} {g : ℝ} (hJ : 27 ≤ (J : ℝ))
    (hg : 0 ≤ g) (hk : k = 1 + N + f) (hN : (N : ℝ) ≤ g * ((J : ℝ) - 1 + 14))
    (hf : (f : ℝ) ≤ 2 * g * Real.logb 2 J + 1) :
    (k : ℝ) ≤ (4 * g + 2) * (J : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_left (show (J : ℝ) - 1 + 14 ≤ 2 * J by linarith) hg
  have h₂ := mul_le_mul_of_nonneg_left (logb_nat_le_self J) (show 0 ≤ 2 * g by positivity)
  rw [hk]
  push_cast
  linarith

theorem upload_le_rpow (S : SchedParams) (hS : SchedSetup S)
    (G : MLPoly (Fin (2 ^ (S.J + 1) - 2 + 1))) (k : ℕ) (hk : k = 1 + S.NGe 1 + S.νStar)
    (hcap : G.HasQueryCap k)
    (hrot : Real.logb 2 (rot G) ≤ (S.J : ℝ) * Real.logb 2 k +
      (∑ j ∈ Icc 1 S.J, ((j : ℝ) + 1) * S.ν j) + ((S.J : ℝ) + 1) * S.νStar)
    (htail : ∀ j ∈ Icc 1 S.J, (S.NGe j : ℝ) ≤ gamma S.A * ((S.J : ℝ) - j + 14))
    (hfinal : (S.νStar : ℝ) ≤ 2 * gamma S.A * Real.logb 2 S.J + 1) :
    (cost 2 G.querySets : ℝ) ≤
      (2 : ℝ) ^ (gamma S.A / 2 * (S.J : ℝ) ^ 2 +
        uploadCoefficient S.A * (S.J : ℝ) * Real.logb 2 S.J) := by
  have hJ := stage_ge_27 hS
  have hJ' : (27 : ℝ) ≤ S.J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) ≤ S.J := by positivity
  have hγ := six_le_gamma hS.1
  have hγ₀ : 0 ≤ gamma S.A := by linarith
  have hC : 1 ≤ 4 * gamma S.A + 2 := by linarith
  have hlogC := Real.logb_nonneg one_lt_two hC
  have hlogJ : 1 ≤ Real.logb 2 S.J := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
  have hJlogJ : (S.J : ℝ) ≤ S.J * Real.logb 2 S.J := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogJ hJpos
  have hwidth : 2 ^ (S.J + 1) - 2 + 1 ≤ 2 ^ (S.J + 1) := by
    have h := stage_width_add_one S.J
    omega
  have h1 : 1 ∈ Icc 1 S.J := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have htail₁ := htail 1 h1
  norm_num at htail₁
  have hkle := query_cap_le hJ' hγ₀ hk htail₁ hfinal
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k by omega)
  have hlogk : Real.logb 2 k ≤ Real.logb 2 (4 * gamma S.A + 2) + Real.logb 2 S.J := by
    have h := Real.logb_le_logb_of_le one_lt_two hkpos hkle
    rw [Real.logb_mul (by linarith : 4 * gamma S.A + 2 ≠ 0)
      (by linarith : (S.J : ℝ) ≠ 0)] at h
    exact h
  have hJlogk := mul_le_mul_of_nonneg_left hlogk hJpos
  have hinter := weighted_pass_count_le S hS htail
  have hfinal' : ((S.J : ℝ) + 1) * S.νStar ≤
      4 * gamma S.A * ((S.J : ℝ) * Real.logb 2 S.J) + 2 * S.J := calc
    _ ≤ (2 * (S.J : ℝ)) * (2 * gamma S.A * Real.logb 2 S.J + 1) := by
      apply mul_le_mul (by linarith) hfinal (by positivity)
      linarith
    _ = _ := by ring
  have habsorb := mul_le_mul_of_nonneg_left hJlogJ
    (show 19 * gamma S.A + 6 + Real.logb 2 (4 * gamma S.A + 2) ≥ 0 by linarith)
  apply (query_cost_le_rpow G hcap hwidth).trans
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  push_cast
  unfold uploadCoefficient
  linarith only [hrot, hkle, hJlogk, hinter, hfinal', habsorb, hJ']

theorem download_le_rpow (S : SchedParams) (hS : SchedSetup S)
    (G : MLPoly (Fin (2 ^ (S.J + 1) - 2 + 1)))
    (hcost : cost 2 G.answerSets ≤ (1 + 2 * (2 ^ (S.J + 1) - 2 + 1)) ^ S.T) :
    (cost 2 G.answerSets : ℝ) ≤
      (2 : ℝ) ^ (gamma S.A / 2 * (S.J : ℝ) ^ 2 +
        (S.A + S.c₀ + 23) * ((S.J : ℝ) + 2)) := by
  have hbase : 1 + 2 * (2 ^ (S.J + 1) - 2 + 1) ≤ (2 : ℕ) ^ (S.J + 2) := by
    have h := stage_width_add_one S.J
    rw [show S.J + 2 = (S.J + 1) + 1 by omega, pow_succ]
    omega
  have hpow := pow_le_pow_left' hbase S.T
  have hT := final_cap_le hS
  have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ (S.J : ℝ) + 2 by positivity)
  have hγ := six_le_gamma hS.1
  have hmain := mul_le_mul_of_nonneg_right (show 3 ≤ gamma S.A / 2 by linarith)
    (sq_nonneg (S.J : ℝ))
  calc
    (cost 2 G.answerSets : ℝ) ≤ ((2 : ℝ) ^ (S.J + 2)) ^ S.T := by
      exact_mod_cast hcost.trans hpow
    _ = (2 : ℝ) ^ (((S.J : ℝ) + 2) * S.T) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rfl
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      linarith only [hT', hmain]

theorem logb_cost_add_le {q a : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hq : (q : ℝ) ≤ (2 : ℝ) ^ E) (ha : (a : ℝ) ≤ (2 : ℝ) ^ E) :
    Real.logb 2 (q + a : ℕ) ≤ E + 1 := by
  apply logb_nat_le_of_le_rpow (by linarith)
  rw [Nat.cast_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_two]
  exact add_le_add hq ha

end DesignPIR.Lib.GeneralSchedule
