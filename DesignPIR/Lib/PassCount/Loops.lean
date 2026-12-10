import DesignPIR.Statements.Main

/-! Termination and the stage endpoints of the loops in “A schedule for any slope”. -/

namespace DesignPIR.Lib.PassCount

open Function Finset

variable {S : SchedParams}

theorem setup_le_top (hS : SchedSetup S) : S.A + S.c₀ + 17 ≤ (S.J : ℝ) := by
  have h := Nat.le_ceil (S.A + S.c₀)
  have hJ : (⌈S.A + S.c₀⌉₊ : ℝ) + 17 ≤ (S.J : ℝ) := by
    exact_mod_cast hS.2.2
  linarith

theorem top_ge_twenty_seven (hS : SchedSetup S) : 27 ≤ S.J := by
  have h : (27 : ℝ) ≤ S.J := by
    linarith [setup_le_top hS, hS.1, hS.2.1]
  exact_mod_cast h

theorem threshold_pos (hS : SchedSetup S) : 0 < S.M := by
  unfold SchedParams.M
  linarith [hS.1, hS.2.1, Nat.cast_nonneg (α := ℝ) S.J]

theorem threshold_add_one_le (hS : SchedSetup S) : S.M + 1 ≤ 4 * (S.J : ℝ) := by
  unfold SchedParams.M
  linarith [setup_le_top hS]

theorem intermediate_cap_pos (hS : SchedSetup S) : 0 < (S.B : ℝ) := by
  have hJ : 0 < S.J := by have := top_ge_twenty_seven hS; omega
  unfold SchedParams.B
  positivity

theorem four_mul_threshold_add_two_le (hS : SchedSetup S) : 4 * S.M + 2 ≤ (S.B : ℝ) := by
  have hJ : (27 : ℝ) ≤ S.J := by exact_mod_cast top_ge_twenty_seven hS
  have hsq : 16 * (S.J : ℝ) ≤ (S.B : ℝ) := by
    rw [SchedParams.B, Nat.cast_pow]
    nlinarith [mul_nonneg (show 0 ≤ (S.J : ℝ) by positivity)
      (show 0 ≤ (S.J : ℝ) - 16 by linarith)]
  linarith [threshold_add_one_le hS]

theorem threshold_lt_quarter_intermediate_cap (hS : SchedSetup S) : S.M < (S.B : ℝ) / 4 := by
  linarith [four_mul_threshold_add_two_le hS]

theorem threshold_lt_intermediate_cap (hS : SchedSetup S) : S.M < (S.B : ℝ) := by
  linarith [threshold_lt_quarter_intermediate_cap hS, intermediate_cap_pos hS]

theorem threshold_le_final_cap (S : SchedParams) : S.M ≤ (S.T : ℝ) :=
  Nat.le_ceil _

theorem nine_tenths_le_rho (hS : SchedSetup S) : (9 : ℝ) / 10 ≤ S.ρ := by
  have hA : 0 < S.A := by linarith [hS.1]
  have hdiv : (1 : ℝ) / S.A ≤ 1 / 10 := by
    apply (div_le_iff₀ hA).2
    linarith [hS.1]
  unfold SchedParams.ρ
  linarith

theorem rho_pos (hS : SchedSetup S) : 0 < S.ρ := by
  linarith [nine_tenths_le_rho hS]

theorem rho_lt_one (hS : SchedSetup S) : S.ρ < 1 := by
  have hA : 0 < S.A := by linarith [hS.1]
  unfold SchedParams.ρ
  linarith [one_div_pos.mpr hA]

/-- Strict descent above the stopping threshold gives a terminating iteration. -/
theorem exists_iterate_apply_le_of_drop {f : ℕ → ℕ} {t : ℕ}
    (hdrop : ∀ b > t, f b < b) (b : ℕ) : ∃ k, f^[k] b ≤ t := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b ≤ t
    · exact ⟨0, hb⟩
    · obtain ⟨k, hk⟩ := ih (f b) (hdrop b (lt_of_not_ge hb))
      exact ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩

theorem iterate_apply_passCount_le {f : ℕ → ℕ} {t b : ℕ}
    (h : ∃ k, f^[k] b ≤ t) : f^[passCount f t b] b ≤ t :=
  Nat.sInf_mem (s := {k | f^[k] b ≤ t}) h

theorem lt_iterate_apply_of_lt_passCount {f : ℕ → ℕ} {t b k : ℕ}
    (hk : k < passCount f t b) : t < f^[k] b :=
  lt_of_not_ge fun h => Nat.notMem_of_lt_sInf hk h

theorem passCount_eq_zero_of_le {f : ℕ → ℕ} {t b : ℕ} (hb : b ≤ t) :
    passCount f t b = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {k | f^[k] b ≤ t}) (m := 0) hb)

theorem phi_drop (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) {b : ℕ}
    (hb : S.B < b) : S.φ b < b :=
  (hsteps S hS b ((threshold_lt_intermediate_cap hS).trans (by exact_mod_cast hb))).2.1

theorem psi_drop (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) {b : ℕ}
    (hb : S.T < b) : S.ψ b < b := by
  have hMb : S.M < (b : ℝ) := (threshold_le_final_cap S).trans_lt (by exact_mod_cast hb)
  exact max_lt (hsteps S hS b hMb).2.1 hb

theorem intermediate_loop_terminates (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) (j : ℕ) :
    ∃ k, S.φ^[k] (S.liftCap j) ≤ S.B :=
  exists_iterate_apply_le_of_drop (fun _ => phi_drop hsteps hS) (S.liftCap j)

theorem final_loop_terminates (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) :
    ∃ k, S.ψ^[k] (S.midCap S.J) ≤ S.T :=
  exists_iterate_apply_le_of_drop (fun _ => psi_drop hsteps hS) (S.midCap S.J)

theorem midCap_eq_iterate_liftCap {j : ℕ} (hj : 0 < j) :
    S.midCap j = S.φ^[S.ν j] (S.liftCap j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [SchedParams.midCap, SchedParams.ν, SchedParams.liftCap, Nat.succ_sub_one]

theorem midCap_le (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) (j : ℕ) :
    S.midCap j ≤ S.B := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Nat.zero_le _
  · rw [midCap_eq_iterate_liftCap hj]
    exact iterate_apply_passCount_le (intermediate_loop_terminates hsteps hS j)

theorem capEnd_le_of_lt (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) {j : ℕ}
    (hj : j < S.J) : S.capEnd j ≤ S.B := by
  simpa only [SchedParams.capEnd, ite_eq_right hj.ne] using midCap_le hsteps hS j

theorem capEnd_le (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) :
    S.capEnd S.J ≤ S.T := by
  rw [SchedParams.capEnd, ite_eq_left rfl]
  exact iterate_apply_passCount_le (final_loop_terminates hsteps hS)

private theorem stageCap_eq_iterate_psi {j k : ℕ} (hj : 0 < j) (hk : S.ν j ≤ k) :
    S.stageCap j k = S.ψ^[k - S.ν j] (S.midCap j) := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · simp only [SchedParams.stageCap, ite_eq_left le_rfl, Nat.sub_self, iterate_zero_apply]
    exact (midCap_eq_iterate_liftCap hj).symm
  · simp only [SchedParams.stageCap, ite_eq_right hk.not_ge]

/-- Every pass up to the stopping time strictly lowers the answer cap. -/
theorem stageCap_drop (hsteps : Statements.lem_cap_steps) (hS : SchedSetup S) {j k : ℕ}
    (hj : 0 < j) (hk : k < S.stagePasses j) :
    let b := S.stageCap j k
    let b' := S.stageCap j (k + 1)
    S.M < b ∧ b' < b ∧ S.A * ((b : ℝ) - b') + S.M - S.A < b := by
  dsimp only
  by_cases hmid : k < S.ν j
  · rw [SchedParams.stageCap, ite_eq_left hmid.le, SchedParams.stageCap,
      ite_eq_left (Nat.succ_le_of_lt hmid), iterate_succ_apply']
    have hb : S.B < S.φ^[k] (S.liftCap j) := lt_iterate_apply_of_lt_passCount hmid
    have hMb : S.M < (S.φ^[k] (S.liftCap j) : ℝ) :=
      (threshold_lt_intermediate_cap hS).trans (by exact_mod_cast hb)
    have h := hsteps S hS _ hMb
    exact ⟨hMb, h.2.1, h.2.2.2 _ le_rfl⟩
  · have hge : S.ν j ≤ k := Nat.le_of_not_gt hmid
    have hjJ : j = S.J := by
      by_contra hne
      simp only [SchedParams.stagePasses, ite_eq_right hne, add_zero] at hk
      exact hmid hk
    subst j
    have hfinal : k - S.ν S.J < S.νStar := by
      rw [SchedParams.stagePasses, ite_eq_left rfl] at hk
      omega
    rw [stageCap_eq_iterate_psi hj hge, stageCap_eq_iterate_psi hj (by omega),
      show k + 1 - S.ν S.J = k - S.ν S.J + 1 by omega, iterate_succ_apply']
    have hb : S.T < S.ψ^[k - S.ν S.J] (S.midCap S.J) :=
      lt_iterate_apply_of_lt_passCount hfinal
    have hMb : S.M < (S.ψ^[k - S.ν S.J] (S.midCap S.J) : ℝ) :=
      (threshold_le_final_cap S).trans_lt (by exact_mod_cast hb)
    have h := hsteps S hS _ hMb
    exact ⟨hMb, psi_drop hsteps hS hb, h.2.2.2 _ (le_max_left _ _)⟩

end DesignPIR.Lib.PassCount
