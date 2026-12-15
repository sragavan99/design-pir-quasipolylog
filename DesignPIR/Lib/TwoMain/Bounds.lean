import DesignPIR.Lib.DepirTwo.Intro
import DesignPIR.Lib.DepirT.Stage
import DesignPIR.Statements.DepirTime
import DesignPIR.Lib.Legacy.Statements.DepirTime

/-! # Word-RAM bounds for the two-server assembly -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM DesignPIR.WordRAM

/-- A program's bound also holds at a larger minimum width and a larger time budget. -/
theorem runsWithin_mono {A : Type} {r n k k' T T' : ℕ} {p : Program Basis.standard r}
    {enc f : ℕ → A → List ℕ} (h : RunsWithin p k n enc f T) (hk : k ≤ k') (hT : T ≤ T') :
    RunsWithin p k' n enc f T' := by
  intro W hW
  obtain ⟨hfit, hrun⟩ := h W ((logWidth_mono hk le_rfl).trans hW)
  exact ⟨hfit, hrun.mono (fun _ _ => hT) (fun _ _ hw => hw)⟩

private theorem queryCap_le_two_pow (J : ℕ) :
    (lagrangeQueryCap J : ℝ) ≤ (2 : ℝ) ^ (2 * (J : ℝ)) := by
  have hJ : (J : ℝ) + 1 ≤ (2 : ℝ) ^ J := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := J)))
  calc
    (lagrangeQueryCap J : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := by
      rw [lagrangeQueryCap, Nat.cast_add, Nat.cast_one, Nat.cast_choose_two]
      nlinarith only [Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
    _ ≤ ((2 : ℝ) ^ J) ^ 2 := pow_le_pow_left₀ (by positivity) hJ 2
    _ = (2 : ℝ) ^ (2 * (J : ℝ)) := by
      rw [← pow_mul, mul_comm J, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]

/-- The communication bound absorbs the client coefficient and the query cap into an
absolute exponent constant. -/
theorem exists_client_time_exponent (Ccomm K : ℝ) :
    ∃ Cclient : ℝ, ∀ n ≥ 4, ∀ C : ℕ,
      (C : ℝ) ≤ (2 : ℝ) ^ (Ccomm * loglog n ^ 3) →
      ⌊K * (C : ℝ) * lagrangeQueryCap (firstTreeStage n)⌋₊ ≤
        ⌊(2 : ℝ) ^ (Cclient * loglog n ^ 3)⌋₊ := by
  obtain ⟨m, hm⟩ := exists_nat_ge K
  have hK : K ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact hm.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
  refine ⟨m + Ccomm + 4, ?_⟩
  intro n hn C hC
  let L := loglog n
  let J := firstTreeStage n
  have hL : 1 ≤ L := DepirTwo.one_le_loglog hn
  have hL3 : L ≤ L ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  have hJ : (J : ℝ) ≤ 2 * L := DepirT.firstTreeStage_le_two_loglog hn
  have hmL : (m : ℝ) ≤ (m : ℝ) * L ^ 3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  apply Nat.floor_le_floor
  calc
    K * (C : ℝ) * lagrangeQueryCap J
        ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (Ccomm * L ^ 3) * (2 : ℝ) ^ (2 * (J : ℝ)) :=
      mul_le_mul (mul_le_mul hK hC (by positivity) (by positivity)) (queryCap_le_two_pow J)
        (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((m : ℝ) + Ccomm * L ^ 3 + 2 * (J : ℝ)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ (((m : ℝ) + Ccomm + 4) * L ^ 3) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hmL, hL3, hJ])

/-- A preprocessing bound proportional to the common stored length gives the main
theorem's database-size bound, using the storage clause for server zero. -/
theorem prepWithin_of_storage_bound {n r k k' : ℕ} {p : Program Basis.standard r}
    {P : PreprocessedPIRScheme n 2} {α Kstorage Kprep : ℝ} (hn : 2 ≤ n) (hk : k ≤ k')
    (hstorage : (P.dlen 0 : ℝ) ≤ Kstorage * (n : ℝ) ^ α)
    (h : PrepWithin p k P ⌊Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊) :
    PrepWithin p k' P ⌊(max Kprep 0 * Kstorage) * (n : ℝ) ^ α * Real.logb 2 n⌋₊ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
  intro b
  apply runsWithin_mono (h b) hk
  apply Nat.floor_le_floor
  calc
    Kprep * (P.dlen 0 : ℝ) * Real.logb 2 n
        ≤ max Kprep 0 * (P.dlen 0 : ℝ) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Kprep 0) (by positivity)) hlog
    _ ≤ max Kprep 0 * (Kstorage * (n : ℝ) ^ α) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstorage (le_max_right Kprep 0)) hlog
    _ = (max Kprep 0 * Kstorage) * (n : ℝ) ^ α * Real.logb 2 n := by simp only [mul_assoc]

end DesignPIR.Lib.TwoMain
