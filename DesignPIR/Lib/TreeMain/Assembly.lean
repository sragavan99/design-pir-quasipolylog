import DesignPIR.Lib.DepirT.Assembly
import DesignPIR.Lib.TwoMain.Bounds

/-! Assemble the time predicates on a single scheme. -/

namespace DesignPIR.Lib.TreeMain

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.Statements

/-- Increasing the width constant and the time and address allowances preserves a direct
server's specification. -/
theorem serverFromDBWithin_mono {n s r k k' T T' A A' : ℕ}
    {P : PreprocessedPIRScheme n s} {p : Program Basis.standard r}
    (h : ServerFromDBWithin p k P T A) (hk : k ≤ k') (hT : T ≤ T') (hA : A ≤ A') :
    ServerFromDBWithin p k' P T' A' := by
  intro b
  refine ⟨TwoMain.runsWithin_mono (h b).1 hk hT, fun a W hW hfit st m hrun => ?_⟩
  obtain ⟨hload, hstore⟩ := (h b).2 a W ((logWidth_mono hk le_rfl).trans hW) hfit st m hrun
  exact ⟨fun d a' hop => (hload d a' hop).trans_le hA,
    fun a' v hop => (hstore a' v hop).trans_le hA⟩

/-- Raise the database exponent and take the nonnegative part of the leading constant. -/
theorem mul_rpow_le_max_zero {n : ℕ} (hn : 1 ≤ n) {a b K : ℝ} (hab : a ≤ b) :
    K * (n : ℝ) ^ a ≤ max K 0 * (n : ℝ) ^ b := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' hab) (le_max_right _ _))

/-- The depth-one case of the timed theorem uses the same two-server scheme at
`min 1 ε`, with the same client width constant. -/
theorem thm_depir_t_one_of_thm_depir_two (htwo : Legacy.Statements.thm_depir_two) :
    ∀ ε : ℝ, 0 < ε →
    ∃ (α Ccomm Kstorage Kanswer Cclient Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k kC n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n (1 + 1),
        let depth := Nat.clog 2 (1 + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime := by
  intro ε hε
  obtain ⟨_, Ccomm, Cclient, kC, h⟩ := htwo
  obtain ⟨α, Ks, Ka, Kse, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, k, n₀, -, hn₀, hn⟩ :=
    h (min 1 ε) (lt_min one_pos hε) (min_le_left _ _)
  refine ⟨α, Ccomm + 1, Ks, max Ka 0, Cclient, max Kse 0, Kp, rQ, rR, rS, rP, rL, pQ, pR, pS,
    pP, pL, k, kC, max n₀ 4, le_max_of_le_left hn₀, fun n hn' => ?_⟩
  obtain ⟨P, hc, hq, hr, hs, hp, hl⟩ := hn n (le_of_max_le_left hn')
  have hn4 : 4 ≤ n := le_of_max_le_right hn'
  have e3 : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
  refine ⟨P, ?_⟩
  simp only [e3]
  refine ⟨DepirT.depirTConclusion_of_two hn4 P (min_le_right _ _) hc, hq, hr, fun b => ?_, hp, hl⟩
  exact TwoMain.runsWithin_mono (hs b) le_rfl
    (Nat.floor_le_floor (mul_rpow_le_max_zero (by omega) (min_le_right _ _)))

/-- A bound for the largest stored string converts exact per-server preprocessing to the
global storage-based time allowance. -/
theorem prepWithin_of_storage {n s r k : ℕ} {α ε C Ks Ka Kp : ℝ}
    {P : PreprocessedPIRScheme n (s + 1)} {p : Program Basis.standard r}
    (hn : 2 ≤ n)
    (hP : P.DepirTConclusion α ε C Ks Ka)
    (hprep : ∀ b, RunsWithin p k n (prepInput P b) (fun W x => pack W (P.prep b x))
      ⌊Kp * (P.dlen b : ℝ) * Real.logb 2 n⌋₊) :
    PrepWithin p k P ⌊(max Kp 0 * Ks) * (n : ℝ) ^ α * Real.logb 2 n⌋₊ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn'
  intro b
  refine TwoMain.runsWithin_mono (hprep b) le_rfl (Nat.floor_le_floor ?_)
  calc
    Kp * (P.dlen b : ℝ) * Real.logb 2 n
        ≤ max Kp 0 * (P.dlen b : ℝ) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlog
    _ ≤ max Kp 0 * (Ks * (n : ℝ) ^ α) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hP.2.2.2 b).1 (le_max_right _ _)) hlog
    _ = (max Kp 0 * Ks) * (n : ℝ) ^ α * Real.logb 2 n := by ring

/-- A uniform leaf work bound gives a uniform server budget. -/
theorem serverWithin_of_leaf_work {n s r k k' jStar : ℕ} {C ε : ℝ}
    {P : PreprocessedPIRScheme n s} {p : Program Basis.standard r} (hk : k ≤ k')
    (hleaves : ∀ b : Fin s, ∃ ℓ : Fin (Nat.clog 2 s),
      let J := firstTreeStage n
      let I := (depirLevelBounds J jStar (ℓ.val + 1)).componentCount
      RunsWithin p k n (serverInput P b) (fun W a => pack W (P.answer b (P.prep b a.1) a.2))
        ⌊(I : ℝ) * (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * ℓ.val + 3))⌋₊)
    (hbudget : ∀ ℓ : Fin (Nat.clog 2 s),
      let J := firstTreeStage n
      let I := (depirLevelBounds J jStar (ℓ.val + 1)).componentCount
      (I : ℝ) * (2 : ℝ) ^ (C * (J : ℝ) ^ (2 * ℓ.val + 3)) ≤ 2 * (n : ℝ) ^ ε) :
    ServerWithin p k' P ⌊2 * (n : ℝ) ^ ε⌋₊ := by
  intro b
  obtain ⟨ℓ, hb⟩ := hleaves b
  exact TwoMain.runsWithin_mono hb hk (Nat.floor_le_floor (hbudget ℓ))

end DesignPIR.Lib.TreeMain
