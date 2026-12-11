import DesignPIR.Statements.Main
import DesignPIR.Statements.MainMore

/-! The cap schedule and degree estimates for the stage designs. -/

namespace DesignPIR.Lib.Stages

theorem stage_table_degree_pos (j : ℕ) : 1 ≤ stageTableDegree j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [stageTableDegree]
    omega

/-- The recurrence solves to `d_j = 1025 * 2^j - 512 * (j+2)`. -/
theorem stage_table_degree_lt (j : ℕ) : stageTableDegree j < 2 ^ (j + 11) := by
  have h (a : ℕ) : stageTableDegree a + 512 * (a + 2) = 1025 * 2 ^ a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      calc
        stageTableDegree (a + 1) + 512 * (a + 1 + 2) =
            2 * (stageTableDegree a + 512 * (a + 2)) := by
          rw [stageTableDegree]
          ring
        _ = 1025 * 2 ^ (a + 1) := by rw [ih, pow_succ]; ring
  have hpow : 0 < (2 : ℕ) ^ j := by positivity
  calc
    stageTableDegree j ≤ 1025 * 2 ^ j := h j ▸ Nat.le_add_right _ _
    _ < 2 ^ 11 * 2 ^ j := Nat.mul_lt_mul_of_pos_right (by decide) hpow
    _ = 2 ^ (j + 11) := by rw [pow_add, mul_comm]

/-- The cycle lift has exactly the width of the next stage. -/
theorem stage_width_succ (j : ℕ) :
    2 * (2 ^ (j + 1) - 1) + 1 = 2 ^ (j + 1 + 1) - 1 := by
  rw [pow_succ]
  have hpow : 0 < (2 : ℕ) ^ (j + 1) := by positivity
  omega

/-- The polynomial bounds in `thm:row-poly` give slope 24. -/
theorem row_poly_slope_twenty_four (hRow : Statements.thm_row_poly) : RowPolySlope 24 0 := by
  intro h D hh hD
  obtain ⟨P, hrow, hdeg, hentry⟩ := hRow h D hh hD
  refine ⟨P, hrow, ?_, hentry⟩
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hD_real : (1 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases hzero : P.totalDegree = 0
  · simp only [hzero, Nat.cast_zero, Real.logb_zero, add_zero]
    have hlogD := Real.logb_nonneg hbase hD_real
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

private theorem stage_pass_allowed (j b b' d : ℕ) (hcap : 64 * (j + 2) ≤ b)
    (hdrop : b - b' ≤ j + 1) (hmono : b' ≤ b)
    (hd : 1 ≤ d) (hdeg : d ≤ stageTableDegree (j + 1)) :
    24 * ((b : ℝ) - b') + 3 * Real.logb 2 d + 0 < b := by
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hbound : d < 2 ^ (j + 1 + 11) := hdeg.trans_lt (stage_table_degree_lt (j + 1))
  have hbound_real : (d : ℝ) < (2 : ℝ) ^ (j + 1 + 11) := by exact_mod_cast hbound
  have hlog := Real.logb_lt_logb hbase hpos hbound_real
  rw [Real.logb_pow, Real.logb_self_eq_one hbase, mul_one] at hlog
  have hdrop_real : ((b - b' : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hdrop
  have hcap_real : ((64 * (j + 2) : ℕ) : ℝ) ≤ b := by exact_mod_cast hcap
  rw [Nat.cast_sub hmono] at hdrop_real
  push_cast at hlog hdrop_real hcap_real
  linarith only [hlog, hdrop_real, hcap_real, Nat.cast_nonneg (α := ℝ) j]

/-- At stage `j + 1` successive passes lower the excess above the target cap by `j + 1`
until the remaining excess vanishes. The degree increase is eight times the total drop. -/
theorem finish_stage {X : Type} [Fintype X] [DecidableEq X] (hPass : Statements.lem_pass)
    (hSlope : RowPolySlope 24 0) (j : ℕ) (F : MLPoly X) (hD : IsDesign F)
    (hQ : F.HasQueryCap (1 + 64 * j)) (hA : F.HasAnswerCap (2 * (64 * (j + 1)) + 1))
    (hT : F.HasTableDegree (2 * stageTableDegree j)) :
    ∃ G : MLPoly X, IsDesign G ∧ G.HasQueryCap (1 + 64 * (j + 1)) ∧
      G.HasAnswerCap (64 * (j + 2)) ∧ G.HasTableDegree (stageTableDegree (j + 1)) := by
  let δ := 64 * (j + 1) - 63
  let cap (i : ℕ) := 64 * (j + 2) + (δ - i * (j + 1))
  let deg (i : ℕ) := 2 * stageTableDegree j + 8 * (δ - (δ - i * (j + 1)))
  have hdeg (i : ℕ) : deg i ≤ stageTableDegree (j + 1) := by
    rw [stageTableDegree]
    unfold deg δ
    omega
  have hpasses (i : ℕ) : ∃ G : MLPoly X, IsDesign G ∧ G.HasQueryCap (1 + 64 * j + i) ∧
      G.HasAnswerCap (cap i) ∧ G.HasTableDegree (deg i) := by
    induction i with
    | zero =>
      have hc : cap 0 = 2 * (64 * (j + 1)) + 1 := by unfold cap δ; omega
      exact ⟨F, hD, by simpa only [add_zero] using hQ, hc ▸ hA,
        by simpa only [deg, zero_mul, Nat.sub_zero, Nat.sub_self, mul_zero, add_zero] using hT⟩
    | succ i ih =>
      obtain ⟨H, hHD, hHQ, hHA, hHT⟩ := ih
      have hdrop : cap (i + 1) ≤ cap i ∧ cap i - cap (i + 1) ≤ j + 1 ∧
          deg (i + 1) = deg i + 8 * (cap i - cap (i + 1)) := by
        unfold cap deg
        simp only [Nat.succ_mul]
        omega
      by_cases hsame : cap (i + 1) = cap i
      · refine ⟨H, hHD, (fun u hu => (hHQ u hu).trans (Nat.le_succ _)), hsame ▸ hHA, ?_⟩
        rw [hdrop.2.2, hsame, Nat.sub_self, mul_zero, add_zero]
        exact hHT
      · have hdpos : 1 ≤ deg i := by
          have hj := stage_table_degree_pos j
          unfold deg
          omega
        have hcap : 64 * (j + 2) ≤ cap i := Nat.le_add_right _ _
        obtain ⟨G, hGD, hGA, hGT, _, hGQ⟩ := hPass 24 0 (by norm_num) le_rfl hSlope
          X H (cap i) (deg i) (cap (i + 1)) hHD hHA hHT hdpos
          (lt_of_le_of_ne hdrop.1 hsame)
          (stage_pass_allowed j _ _ _ hcap hdrop.2.1 hdrop.1 hdpos (hdeg i))
        exact ⟨G, hGD, hGQ _ hHQ, hGA, hdrop.2.2 ▸ hGT⟩
  obtain ⟨G, hGD, hGQ, hGA, hGT⟩ := hpasses 64
  have hc : cap 64 = 64 * (j + 2) := by unfold cap δ; omega
  refine ⟨G, hGD, ?_, hc ▸ hGA, fun m hm => (hGT m hm).trans (hdeg 64)⟩
  simpa only [Nat.mul_succ, add_assoc] using hGQ

end DesignPIR.Lib.Stages
