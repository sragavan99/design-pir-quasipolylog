import DesignPIR.Lib.TwoServers.CanonicalDirect
import DesignPIR.Lib.TwoServers.DirectPairScan

/-! # Connect query-dependent pair preparation to the bounded database scan -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- The direct callback needs only the data for the current pair. The subsequent scan
reads the original records and computes the contribution within the same address frontier. -/
def CanonicalDirectPrepare (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (prepare : Code Basis.standard 64) (cost : ℕ → ℕ) (k n₀ frontier : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    (serverOutputHeader true W n jStar + 1 +
      RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) ≤ frontier * n) ∧
      ∀ (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))),
        let T := TwoBuild.canonicalTruncation truncation hjStar hJ
        DirectPairPreparationSpecBounded W (frontier * n) n jStar (cost n) _
          ([n, b.val] ++ pack W q ++ pack W db) db
          (directContribution hjStar hJ T db q) prepare

/-- Cost of the complete direct contribution after the checked pair preparation. -/
def directPreparedCost (jStar : ℕ) (cost : ℕ → ℕ) (n : ℕ) : ℕ :=
  cost n + (directPairScanSteps jStar n (truncationBlocks (firstTreeStage n) jStar) + 2)

theorem canonicalDirectEmitter_of_prepare (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {prepare : Code Basis.standard 64}
    {cost : ℕ → ℕ} {k n₀ frontier : ℕ}
    (hprep : CanonicalDirectPrepare truncation jStar hjStar prepare cost k n₀ frontier) :
    ∃ k' n', CanonicalDirectEmitter truncation jStar hjStar (directPairContributionCode jStar prepare)
      (directPreparedCost jStar cost) k' n' frontier := by
  let K := max 3 (storageStride jStar + 1) + 3
  let k' := max k (max K (terminalTableSize jStar))
  obtain ⟨N, _, hN⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  refine ⟨k', max n₀ N, fun n hn hJ W hW => ?_⟩
  have hW₀ : logWidth k n ≤ W := (logWidth_mono (le_max_left k _) le_rfl).trans hW
  have hW₁ : logWidth K n ≤ W :=
    (logWidth_mono ((le_max_left K _).trans (le_max_right k _)) le_rfl).trans hW
  have hTable : terminalTableSize jStar ≤ W := by
    have hk : terminalTableSize jStar ≤ k' := (le_max_right K _).trans (le_max_right k _)
    exact (hk.trans (Nat.le_mul_of_pos_right k' (Nat.succ_pos _))).trans hW
  obtain ⟨hwidth, hsize, _, _, _⟩ := hN n (le_of_max_le_right hn) true hW₁
  have hfit : Fits W n := hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  obtain ⟨hbelow, hcall⟩ := hprep n (le_of_max_le_left hn) hJ W hW₀
  exact ⟨hbelow, fun b db q => directPairContribution_specBounded hwidth hTable hfit (hcall b db q)⟩

/-- The scan adds one linear pass over the database with a fixed amount of work per
terminal block per record. This fits the pair count's subpolynomial slack. -/
theorem eventually_directPreparedCost_bound (jStar : ℕ) (cost : ℕ → ℕ) {m : ℕ} {C : ℝ}
    (hprep : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ m)) :
    ∃ (m' : ℕ) (C' : ℝ), ∀ᶠ n : ℕ in atTop,
      (directPreparedCost jStar cost n + 11 : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (C' * (firstTreeStage n : ℝ) ^ m') := by
  let A := 12 * lagrangeWidth jStar + 33
  let K := A + 40
  let B : ℝ := max (max C 0) (K + 2)
  refine ⟨m + 1, B + 1, ?_⟩
  filter_upwards [hprep, eventually_ge_atTop (1 : ℕ),
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop 1] with n hC hn hJ
  let J := firstTreeStage n
  let d := truncationBlocks J jStar
  have hA : d ≤ 2 ^ J := Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
  have hAd : d + 1 ≤ 2 ^ (J + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := J)
    omega
  have hscan : directPairScanSteps jStar n d + 13 ≤ n * 2 ^ (J + 1 + K) := by
    unfold directPairScanSteps recordFactorProductSteps
    change n * (d * A + 8 + 14) + 5 + 13 ≤ _
    calc
      _ ≤ n * (d * A + 22) + n * 18 := by
        rw [show d * A + 8 + 14 = d * A + 22 by omega]
        have := Nat.le_mul_of_pos_left 18 hn
        omega
      _ = n * (d * A + 40) := by ring
      _ ≤ n * ((d + 1) * K) := by apply Nat.mul_le_mul_left; dsimp [K]; nlinarith
      _ ≤ n * (2 ^ (J + 1) * 2 ^ K) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hAd (Nat.lt_two_pow_self (n := K)).le)
      _ = _ := by rw [← pow_add]
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJn : 0 ≤ (J : ℝ) := by positivity
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have hB : 0 ≤ B := (show (0 : ℝ) ≤ max C 0 from le_max_right _ _).trans (le_max_left _ _)
  have hJm : (1 : ℝ) ≤ (J : ℝ) ^ (m + 1) := one_le_pow₀ hJr
  have hm : (J : ℝ) ^ m ≤ (J : ℝ) ^ (m + 1) := pow_le_pow_right₀ hJr (Nat.le_succ _)
  have hJm' : (J : ℝ) ≤ (J : ℝ) ^ (m + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hJr (show 1 ≤ m + 1 by omega)
  have hp : C * (J : ℝ) ^ m ≤ B * (J : ℝ) ^ (m + 1) := by
    calc
      _ ≤ B * (J : ℝ) ^ m := mul_le_mul_of_nonneg_right
        ((le_max_left C 0).trans (le_max_left _ _)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hB
  have hR : (J : ℝ) + 1 + K ≤ B * (J : ℝ) ^ (m + 1) := by
    have hKR : (0 : ℝ) ≤ (K : ℝ) + 2 := by positivity
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right (max C 0) ((K : ℝ) + 2)) hJn
    have h₂ := mul_le_mul_of_nonneg_left hJm' hB
    have h₃ := mul_le_mul_of_nonneg_left hJr (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity)
    linarith
  let E : ℝ := B * (J : ℝ) ^ (m + 1)
  have h₁ : (cost n : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ E := hC.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hp) hnR)
  have h₂ : (directPairScanSteps jStar n d + 13 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ E := by
    calc
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (J + 1 + K : ℕ) := by exact_mod_cast hscan
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        push_cast
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hR) hnR
  have hE : E + 1 ≤ (B + 1) * (J : ℝ) ^ (m + 1) := by rw [add_mul, one_mul]; exact add_le_add le_rfl hJm
  calc
    _ = (cost n : ℝ) + ((directPairScanSteps jStar n d : ℝ) + 13) := by
      unfold directPreparedCost
      push_cast
      ring
    _ ≤ (n : ℝ) * (2 : ℝ) ^ E + (n : ℝ) * (2 : ℝ) ^ E := add_le_add h₁ h₂
    _ = (n : ℝ) * (2 : ℝ) ^ (E + 1) := by
      rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hE) hnR

end DesignPIR.Lib.TwoServers
