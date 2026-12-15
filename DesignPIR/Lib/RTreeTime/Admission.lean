import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.RTreeTime.Shape
import DesignPIR.Lib.TreeServers.LengthBounds
import DesignPIR.Lib.TreeServers.StoredLength

/-! Numerical consequences of the actual common storage and linear admission. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM WordRAM TreeServers RTimingFacts

private theorem stage_pow_le_width (j : ℕ) : 2 ^ j ≤ lagrangeWidth j := by
  unfold lagrangeWidth
  rw [pow_succ]
  have := Nat.two_pow_pos j
  omega

private theorem alphabet_lower (jStar level : ℕ) : 2 ^ (level * jStar) ≤ alphabetBits jStar level := by
  rw [Nat.mul_comm level jStar, pow_mul]
  exact Nat.pow_le_pow_left (stage_pow_le_width _) _

/-- A summary has enough bits to dominate the power-sized alphabet and the stage width. -/
theorem tree_summary_length_lower (jStar level : ℕ) :
    stageFieldDegree jStar * 2 ^ ((level + 1) * jStar + 1) ≤
      summaryLength jStar (2 ^ alphabetBits jStar level) := by
  have hCap : 1 ≤ lagrangeQueryCap jStar := by simp [lagrangeQueryCap]
  have hPos : 1 ≤ 2 ^ alphabetBits jStar level := Nat.one_le_two_pow
  have hq : 2 ^ (level * jStar) ≤ (2 ^ alphabetBits jStar level) ^ lagrangeQueryCap jStar := by
    calc
      _ ≤ alphabetBits jStar level := alphabet_lower ..
      _ ≤ 2 ^ alphabetBits jStar level := Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_one (2 ^ alphabetBits jStar level)] at ⊢
        simpa only [pow_one] using (pow_le_pow_right₀ hPos hCap)
  have hw : 2 ^ (jStar + 1) ≤ (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar := by
    rw [show 2 ^ (jStar + 1) = lagrangeWidth jStar + 1 by
      unfold lagrangeWidth
      have := Nat.two_pow_pos (jStar + 1)
      omega]
    simpa only [pow_one] using (pow_le_pow_right₀ (by omega : 1 ≤ lagrangeWidth jStar + 1) hCap)
  unfold summaryLength
  rw [show (level + 1) * jStar + 1 = (jStar + 1) + level * jStar by
    rw [Nat.add_mul, Nat.one_mul]
    omega, pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hq)

/-- Every region length dominates a fixed power of the database length. -/
theorem database_power_le_tree_region {n jStar level : ℕ} (hn : 2 ≤ n)
    (hStage : (level + 1) * jStar ≤ firstTreeStage n) :
    n ^ stageFieldDegree jStar ≤
      2 ^ (truncationBlocks (firstTreeStage n - level * jStar) jStar *
        summaryLength jStar (2 ^ alphabetBits jStar level)) := by
  let J := firstTreeStage n
  let exponent := stageFieldDegree jStar
  have hN : n ≤ 2 ^ 2 ^ (J + 1) := (Lagrange.records_le_width hn).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have hsub : (J - level * jStar - jStar) + ((level + 1) * jStar + 1) = J + 1 := by
    rw [Nat.add_mul, Nat.one_mul] at hStage ⊢
    omega
  calc
    n ^ exponent ≤ (2 ^ 2 ^ (J + 1)) ^ exponent := Nat.pow_le_pow_left hN _
    _ = 2 ^ (2 ^ (J + 1) * exponent) := (pow_mul ..).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [← hsub, pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ ((level + 1) * jStar + 1))]
      exact Nat.mul_le_mul_left _ (tree_summary_length_lower ..)

/-- The admitted words fit low-degree polynomial workspace quantities already dominated by
one actual block of the common stored string. -/
theorem tree_storage_fits_power {n t jStar W B k : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hB : (TREE n t jStar hn ht hStar hJ).dlen ≤ B) (hW : n + B ≤ 2 ^ W)
    (hk : k ≤ stageFieldDegree jStar) :
    Fits W (n ^ k) := by
  let b : Fin (t + 1) := 0
  let ℓ := treeParentLevel b
  let L := treeLayout n t jStar hn ht hStar hJ
  have hLevel : ℓ + 1 ≤ Nat.clog 2 (t + 1) := by
    have h := leaf_depth_le_height (TreeBuild.tree t) (TreeBuild.leaves t b)
    rw [tree_leafDepth ht b] at h
    exact h.trans (TreeBuild.tree_height_le t)
  have hStage := (Nat.mul_le_mul_right jStar hLevel).trans hJ.le
  have hBlock : n ^ stageFieldDegree jStar ≤ L.length b := by
    change n ^ stageFieldDegree jStar ≤ (treeLegacy n t jStar hn ht hStar hJ).dlen b
    rw [treeLegacy_storageLength]
    unfold timingTreeLeafStorage
    dsimp only
    rw [alphabet_bits_eq]
    refine (database_power_le_tree_region hn hStage).trans ?_
    rw [component_count_eq_two_pow]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hLen : L.length b ≤ (TREE n t jStar hn ht hStar hJ).dlen :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  exact RAddr.fits_of_address_admission hW (by
    have hk' := Nat.pow_le_pow_right (by omega : 0 < n) hk
    omega)

/-- At arbitrarily large powers of two the direct admission may be narrower than the
legacy packed root record. -/
theorem linear_admission_below_root_width (K J : ℕ)
    (h : Nat.clog 2 (K + 1) + 1 ≤ 2 ^ J) :
    let n := 2 ^ (2 ^ J)
    let W := 2 ^ J + Nat.clog 2 (K + 1)
    n + K * n ≤ 2 ^ W ∧ W ≤ lagrangeWidth (firstTreeStage n) := by
  dsimp only
  have hn : 2 ≤ 2 ^ (2 ^ J) := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.two_pow_pos J))
  refine ⟨?_, ?_⟩
  · rw [pow_add, Nat.add_comm (2 ^ (2 ^ J)), ← Nat.succ_mul, Nat.mul_comm (K + 1)]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  · rw [TwoClient.first_tree_stage_eq_log_clog hn, Nat.clog_pow _ _ (by decide), Nat.log_pow (by decide),
      lagrangeWidth, pow_succ]
    omega

end DesignPIR.Lib.RTreeTime
