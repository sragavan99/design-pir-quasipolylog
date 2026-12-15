import DesignPIR.Lib.TwoServers.PrepDecoderBounds
import DesignPIR.Lib.TwoServers.CanonicalRegions

/-! The width required for packed geometry follows from the stored size in the padded branch. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM TwoServers

private theorem paddedStride_ge (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    16 * 2 ^ jStar ≤ storageStride jStar := by
  have hcap : 1 ≤ lagrangeQueryCap jStar := by unfold lagrangeQueryCap; omega
  have hw : lagrangeWidth jStar + 1 = 2 ^ (jStar + 1) := by
    unfold lagrangeWidth
    exact Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hp : (lagrangeWidth jStar + 1) ≤ (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 0 < lagrangeWidth jStar + 1 by omega) hcap
  have hdeg : 8 ≤ stageFieldDegree jStar := by unfold stageFieldDegree; omega
  have htwo : 1 ≤ 2 ^ lagrangeQueryCap jStar := Nat.one_le_two_pow
  have hb := Nat.mul_le_mul (Nat.mul_le_mul hdeg hp) htwo
  rw [Nat.mul_one, hw, pow_succ] at hb
  calc
    16 * 2 ^ jStar = 8 * (2 ^ jStar * 2) := by ring
    _ ≤ summaryLength jStar 2 := by rw [summaryLength, hw, pow_succ (2 : ℕ) jStar]; exact hb
    _ ≤ storageStride jStar := by unfold storageStride; omega

private theorem paddedExponent_ge {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hJ : jStar ≤ J) :
    16 * 2 ^ J ≤ storageStride jStar * truncationBlocks J jStar := by
  let d := truncationBlocks J jStar
  have hprod : 2 ^ jStar * d = 2 ^ J := by
    rw [show d = 2 ^ (J - jStar) by rfl, ← pow_add, Nat.add_sub_of_le hJ]
  rw [← hprod, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (paddedStride_ge jStar hjStar)

private theorem clog_lt_stage_power {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n < 2 ^ (firstTreeStage n + 1) := by
  rw [TwoClient.first_tree_stage_eq_log_clog hn]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- The original database has at most as many bits as the padded output. -/
theorem database_le_paddedLength {n jStar : ℕ} (hn : 2 ≤ n)
    (hjStar : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n) :
    n ≤ payloadLength false n jStar := by
  have hc := clog_lt_stage_power hn
  have he := paddedExponent_ge hjStar hJ
  rw [pow_succ] at hc
  exact (Nat.le_pow_clog (by decide) n).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem scannedPairs_le_payload (n jStar : ℕ) :
    scannedPairs (firstTreeStage n) jStar ≤ payloadLength false n jStar := by
  let J := firstTreeStage n
  have h := Nat.mul_le_mul_left (scannedPairs J jStar) (regionBits_pos J jStar)
  have hs : scannedPairs J jStar ≤ scannedPairs J jStar * regionBits J jStar := by
    simpa only [Nat.mul_one] using h
  have hp := scannedPairs_mul_regionBits_le J jStar
  rw [TwoBuild.paddedLength, padded_length_eq] at hp
  exact hs.trans hp

/-- In the padded branch the actual bit length gives the fivefold logarithmic width
used by the geometry routines. This does not use a logarithmic admission multiplier
depending on the padded stride. -/
theorem logWidth_five_le_of_padded_length_fits {W n jStar : ℕ} (hn : 2 ≤ n)
    (hjStar : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hfit : Fits W (payloadLength false n jStar)) : logWidth 5 n ≤ W := by
  let J := firstTreeStage n
  let d := truncationBlocks J jStar
  have hClog : Nat.clog 2 n < 2 ^ (J + 1) := clog_lt_stage_power hn
  have hlog := Nat.log_le_clog 2 n
  have hS : Nat.log 2 n + 1 ≤ 2 ^ (J + 1) := by omega
  have hE : 16 * 2 ^ J ≤ storageStride jStar * d := paddedExponent_ge hjStar hJ
  have hW : storageStride jStar * d < W := by
    change 2 ^ (storageStride jStar * d) < 2 ^ W at hfit
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hfit
  unfold logWidth
  rw [pow_succ] at hS
  omega

end DesignPIR.Lib.RTwoTime
