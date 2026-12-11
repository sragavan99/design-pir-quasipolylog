import DesignPIR.Statements.MultiServer
import DesignPIR.Proofs.cor_lifted_seed
import DesignPIR.Proofs.thm_row_poly
import DesignPIR.Proofs.lem_pass

namespace DesignPIR

private theorem row_poly_slope_twenty_four : RowPolySlope 24 0 := by
  intro h D hh hD
  obtain ⟨P, hrow, hdeg, hentry⟩ := thm_row_poly h D hh hD
  refine ⟨P, hrow, ?_, hentry⟩
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hD_real : (1 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases hzero : P.totalDegree = 0
  · simp only [hzero, Nat.cast_zero, Real.logb_zero, add_zero]
    have hlogD : 0 ≤ Real.logb 2 D := Real.logb_nonneg hbase hD_real
    positivity
  · have hdeg_pos : (0 : ℝ) < P.totalDegree := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hdeg_real : (P.totalDegree : ℝ) ≤ (2 : ℝ) ^ (24 * h) * (D : ℝ) ^ 3 := by
      exact_mod_cast hdeg
    have hD_pos : (0 : ℝ) < D := zero_lt_one.trans_le hD_real
    calc
      Real.logb 2 P.totalDegree ≤ Real.logb 2 ((2 : ℝ) ^ (24 * h) * (D : ℝ) ^ 3) :=
        Real.logb_le_logb_of_le hbase hdeg_pos hdeg_real
      _ = 24 * h + 3 * Real.logb 2 D + 0 := by
        rw [Real.logb_mul (by positivity) (pow_ne_zero _ hD_pos.ne')]
        simp only [Real.logb_pow, Real.logb_self_eq_one hbase, mul_one, Nat.cast_mul,
          Nat.cast_ofNat, add_zero]

theorem lem_Eh_designs : Statements.lem_Eh_designs := by
  intro c x hc hx
  let B : ℕ := 2 ^ (x - 4)
  have hB : 0 < B := by dsimp [B]; positivity
  have hpower : 2 ^ x = 16 * B := by
    conv_lhs => rw [show x = 4 + (x - 4) by omega, pow_add]
    rfl
  let W := (15 + 1) * B - 1
  let θ : ℝ := 3 * (x : ℝ) + 24
  let ρ : ℝ := 23 / 24
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hρ : 0 ≤ ρ := by norm_num [ρ]
  have stages (i : ℕ) : ∃ (F : MLPoly (Fin W)) (T : ℕ),
      IsDesign F ∧ F.HasQueryCap (15 + i) ∧ F.HasAnswerCap T ∧
      F.HasTableDegree (B + 8 * (B - 1 - T)) ∧ T ≤ B - 1 ∧
      (T : ℝ) ≤ θ + ρ ^ i * B := by
    induction i with
    | zero =>
      let F : MLPoly (Fin W) :=
        iteratedLift (fun _ y => y (Finset.univ : Finset (Fin 15))) (x - 4)
      have hF : IsDesign F ∧ F.HasQueryCap 15 ∧ F.HasAnswerCap (B - 1) ∧ F.HasTableDegree B :=
        cor_lifted_seed 15 (x - 4) (by decide)
      refine ⟨F, B - 1, hF.1, hF.2.1, hF.2.2.1, ?_, le_rfl, ?_⟩
      · simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hF.2.2.2
      · rw [pow_zero, one_mul]
        have ht : ((B - 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.sub_le B 1
        linarith only [ht, hθ]
    | succ i ih =>
      obtain ⟨F, T, hF, hQ, hT, hD, hTB, hgeom⟩ := ih
      let U := min T ((23 * T + 3 * x + 24) / 24)
      have hUT : U ≤ T := min_le_left _ _
      have hUB := hUT.trans hTB
      have hupper : 24 * U ≤ 23 * T + 3 * x + 24 :=
        (Nat.mul_le_mul_left 24 (min_le_right _ _)).trans (Nat.mul_div_le _ _)
      have hstep : (U : ℝ) ≤ θ + ρ ^ (i + 1) * B := by
        have hu : 24 * (U : ℝ) ≤ 23 * (T : ℝ) + θ := by
          dsimp [θ]
          exact_mod_cast hupper
        have hρB : ρ ^ (i + 1) * (B : ℝ) = ρ * (ρ ^ i * (B : ℝ)) := by
          rw [pow_succ]
          ring
        rw [hρB]
        dsimp [ρ] at *
        linarith only [hu, hgeom]
      by_cases heq : U = T
      · refine ⟨F, U, hF, fun a ha => (hQ a ha).trans (by omega), heq ▸ hT,
          heq ▸ hD, hUB, hstep⟩
      · have hlt : U < T := lt_of_le_of_ne hUT heq
        have hUeq : U = (23 * T + 3 * x + 24) / 24 :=
          min_eq_right (by unfold U at hlt; omega)
        have hlower : 23 * T + 3 * x + 1 ≤ 24 * U := by omega
        let D := B + 8 * (B - 1 - T)
        have hDpos : 1 ≤ D := by dsimp [D]; omega
        have hDx : D < 2 ^ x := by rw [hpower]; dsimp [D]; omega
        have hlog : Real.logb 2 D < x := by
          rw [← Real.logb_rpow (show (0 : ℝ) < 2 by norm_num) (by norm_num) (x := (x : ℝ)),
            Real.rpow_natCast]
          exact Real.logb_lt_logb (by norm_num) (by exact_mod_cast hDpos) (by exact_mod_cast hDx)
        have hlowerR : 23 * (T : ℝ) + 3 * (x : ℝ) + 1 ≤ 24 * (U : ℝ) := by
          exact_mod_cast hlower
        have hpass : 24 * ((T : ℝ) - U) + 3 * Real.logb 2 D + 0 < T := by
          linarith only [hlowerR, hlog]
        obtain ⟨G, hG, hGT, hGD, _, hGQ⟩ :=
          lem_pass 24 0 (by norm_num) (by norm_num) row_poly_slope_twenty_four
            (Fin W) F T D U hF hT hD hDpos hlt hpass
        refine ⟨G, U, hG, hGQ (15 + i) hQ, hGT, ?_, hUB, hstep⟩
        have hD' : D + 8 * (T - U) = B + 8 * (B - 1 - U) := by dsimp [D]; omega
        rwa [hD'] at hGD
  obtain ⟨F, T, hF, hQ, hT, _, _, hgeom⟩ := stages (17 * (c - 3))
  have hw : W = 2 ^ x - 1 := by dsimp [W]; rw [hpower]
  rw [← hw]
  refine ⟨F, T, hF, ?_, hT, ?_⟩
  · rwa [show 17 * c - 36 = 15 + 17 * (c - 3) by omega]
  · have hsmall : ρ ^ 17 ≤ (2 : ℝ)⁻¹ := by norm_num [ρ]
    have hdecay : ρ ^ (17 * (c - 3)) ≤ ((2 : ℝ)⁻¹) ^ (c - 3) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hρ _) hsmall _
    have hmerge : ((2 : ℝ)⁻¹) ^ (c - 3) * (B : ℝ) =
        (2 : ℝ) ^ ((x : ℤ) - c - 1) := by
      have he : (x : ℤ) - c - 1 = ((x - 4 : ℕ) : ℤ) - ((c - 3 : ℕ) : ℤ) := by omega
      rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      push_cast [B]
      simp only [zpow_natCast]
      rw [inv_pow, div_eq_mul_inv, mul_comm]
    have hfinal := mul_le_mul_of_nonneg_right hdecay (show 0 ≤ (B : ℝ) by positivity)
    rw [hmerge] at hfinal
    dsimp [θ] at hgeom
    linarith only [hgeom, hfinal]

end DesignPIR
