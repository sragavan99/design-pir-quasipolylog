import DesignPIR.Statements.MainMore
import DesignPIR.Statements.Designs
import DesignPIR.Lib.Legacy.Statements.Designs
import DesignPIR.Lib.TPrivate.Communication
import DesignPIR.Lib.CodeCors.Bounds

/-! The stage design and query bound for the two levels of answer recursion. -/

namespace DesignPIR.Lib.CodeCors

open Finset

/-- The first stage of adequate width takes degree `w` to its answer cap `k`.
The seed design on `k` positions then takes degree `k` to zero. -/
theorem exists_two_step_design_chain (stages : Statements.thm_stages)
    (seedDesign : Statements.lem_seed_design) {n : ℕ} (hn : 2 ≤ n) :
    let w := Nat.clog 2 n
    let k := 64 * (firstTreeStage n + 1)
    ∃ T : Fin 3 → ℕ, T 0 = w ∧ T (Fin.last 2) = 0 ∧
      ∀ r : Fin 2, ∃ w' : ℕ, T r.castSucc ≤ w' ∧ ∃ F : MLPoly (Fin w'),
        IsDesign F ∧ F.HasQueryCap k ∧ F.HasAnswerCap (T r.succ) := by
  dsimp only
  let w := Nat.clog 2 n
  let j := firstTreeStage n
  let k := 64 * (j + 1)
  have hwidth : w ≤ 2 ^ (j + 1) - 1 := Lib.TPrivate.clog_le_first_stage_width hn
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨G, hG, hquery, hanswer, _⟩ := (stages j).1
  have hquery' : G.HasQueryCap k := by
    intro u hu
    exact (hquery u hu).trans (by dsimp [k]; omega)
  have hseed := seedDesign (Fin k) (by simpa only [Fintype.card_fin] using hk)
  rw [Fintype.card_fin] at hseed
  let S : MLPoly (Fin k) := fun _ y => y univ
  have hS : IsDesign S ∧ S.HasQueryCap k ∧ S.HasAnswerCap 0 :=
    ⟨hseed.1, hseed.2.1, hseed.2.2.1⟩
  refine ⟨![w, k, 0], rfl, rfl, ?_⟩
  intro r
  fin_cases r
  · exact ⟨2 ^ (j + 1) - 1, hwidth, G, hG, hquery', hanswer⟩
  · exact ⟨k, le_rfl, S, hS⟩

/-- The query-length bound for two levels of answer recursion with the first stage
of adequate width and a seed design. -/
theorem two_step_query_bound {n : ℕ} (hn : 4 ≤ n) :
    let w := Nat.clog 2 n
    let k := 64 * (firstTreeStage n + 1)
    ((2 * (w + 1) ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (385 * loglog n ^ 2) := by
  dsimp only
  let x := Real.logb 2 n
  let y := loglog n
  let w := Nat.clog 2 n
  let j := firstTreeStage n
  let k := 64 * (j + 1)
  have hx : 2 ≤ x := Lib.CodeCors.two_le_log_two hn
  have hy : 1 ≤ y := Lib.CodeCors.one_le_loglog hn
  have hwpos : 0 < w := Nat.clog_pos (by decide) (by omega)
  have hwceil : (w : ℝ) < x + 1 := by
    have hc : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith only [hx])
    simpa [x, w, ← Real.natCeil_logb_natCast 2 n] using hc
  have hlarge : ((w + 1 : ℕ) : ℝ) ≤ 2 * x := by
    push_cast
    linarith only [hwceil, hx]
  have hlog : Real.logb 2 ((w + 1 : ℕ) : ℝ) ≤ 1 + y := by
    calc
      _ ≤ Real.logb 2 (2 * x) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hlarge
      _ = _ := by
        rw [Real.logb_mul (by norm_num) (by linarith : x ≠ 0),
          Real.logb_self_eq_one (by norm_num)]
        rfl
  have hj : j + 1 = Nat.clog 2 (w + 1) := by
    have hclog : 0 < Nat.clog 2 (w + 1) := Nat.clog_pos (by decide) (by omega)
    exact Nat.sub_add_cancel hclog
  have hjceil : ((j + 1 : ℕ) : ℝ) < Real.logb 2 ((w + 1 : ℕ) : ℝ) + 1 := by
    rw [hj, ← Real.natCeil_logb_natCast 2 (w + 1)]
    exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos w))
  have hk : (k : ℝ) ≤ 192 * y := by
    dsimp only [k]
    push_cast at hlog hjceil ⊢
    linarith only [hlog, hjceil, hy]
  have hbase : Real.logb 2 ((w + 1 : ℕ) : ℝ) ≤ 2 * y := by linarith only [hlog, hy]
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp
  change Real.logb 2 ((2 * (w + 1) ^ k : ℕ) : ℝ) ≤ 385 * y ^ 2
  have hy2 : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ hy
  calc
    _ = 1 + (k : ℝ) * Real.logb 2 ((w + 1 : ℕ) : ℝ) := by
      push_cast
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num), Real.logb_pow]
    _ ≤ 1 + (k : ℝ) * (2 * y) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)) _
    _ ≤ 1 + (192 * y) * (2 * y) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hk (by positivity)) _
    _ ≤ _ := by nlinarith only [hy2]

end DesignPIR.Lib.CodeCors

