import DesignPIR.Lib.TwoServers.CanonicalContributions
import DesignPIR.Lib.TwoServers.RegionCompatibility
import DesignPIR.Lib.TwoBuild.AddressFacts
import DesignPIR.Lib.TreeServers.RegionCopy

/-! # The preprocessing prefix in the canonical padded storage order -/

namespace DesignPIR.Lib.TwoServers

open Summaries
open scoped Classical

/-- Number of logical bits in one two-server storage region. -/
def regionBits (J jStar : ℕ) : ℕ := 2 ^ (truncationBlocks J jStar * summaryLength jStar 2)

theorem regionBits_pos (J jStar : ℕ) : 0 < regionBits J jStar := Nat.two_pow_pos _

theorem scannedPairs_mul_regionBits_le (J jStar : ℕ) :
    scannedPairs J jStar * regionBits J jStar ≤ TwoBuild.paddedLength J jStar := by
  apply Nat.mul_le_mul_right
  exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (truncationBlocks J jStar))).trans
    (scannedPairs_mul_slack_le J jStar)

theorem canonicalAddress_eq_region {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) (a : TabulationAddress F2 T.labels) :
    (TwoBuild.canonicalAddress hjStar hj T a).val =
      (canonicalPairIndex hjStar hj T a.1).val * regionBits J jStar +
        (TwoBuild.summaryTupleCode _ _ a.2).val := by
  rw [TwoBuild.canonicalAddress_val]
  change _ = (TwoBuild.pairAddress T.construction hjStar T.dataValid.labels_valid
    (pathCode_injective T.construction hj T.usesNodes) 1 TwoBuild.binaryLetter.toEmbedding a.1).val *
      regionBits J jStar + _
  rw [TwoBuild.pairAddress_val]
  simp only [pow_one, regionBits]
  ac_rfl

/-- The mathematical contents of one region, agreed with the high-first tabulation order. -/
noncomputable def canonicalRegion {n jStar : ℕ} (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (p : TabulationPair F2 T.labels) : Bits (regionBits (firstTreeStage n) jStar) :=
  fun i => tabulatedDatabase (TwoBuild.summaries T) (DepirTwo.extendDatabase (TwoBuild.record n) db)
    (p, (TwoBuild.summaryTupleCode _ _).symm i)

theorem canonicalRegion_eq_tabulate {n jStar : ℕ} (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (p : TabulationPair F2 T.labels) (i : Fin (regionBits (firstTreeStage n) jStar)) :
    canonicalRegion T db p i =
      tabulateResult (regionTablesHigh (TwoBuild.summaries T) p
        (DepirTwo.extendDatabase (TwoBuild.record n) db) TwoBuild.bitCode)
        (Fin.cast (congrArg (2 ^ ·) (Nat.mul_comm _ _)) i) := by
  let h := (TwoBuild.summaryTupleCode (truncationBlocks (firstTreeStage n) jStar)
    (summaryLength jStar 2)).symm i
  change tabulatedDatabase _ _ (p, h) = _
  rw [← tabulate_result_high_eq_tabulated_database _ _ _ TwoBuild.bitCode h]
  congr 1
  apply Fin.ext
  change (TwoBuild.summaryTupleCode _ _ h).val = i.val
  exact congrArg Fin.val ((TwoBuild.summaryTupleCode _ _).apply_symm_apply i)

private theorem pairAt_some_iff {α β : Type} {code : α ↪ β} {i : β} {p : α} :
    pairAt code i = some p ↔ code p = i := by
  constructor
  · intro h
    unfold pairAt at h
    split at h
    next hp => exact (congrArg code (Option.some.inj h)).symm.trans hp.choose_spec
    next => cases h
  · rintro rfl
    exact pairAt_apply _ _

/-- The output agrees with the canonical storage on the processed regions. Later regions
and unused padding start at zero. -/
noncomputable def canonicalStoragePrefix {n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (k : ℕ) : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar) :=
  fun i => if i.val < k * regionBits (firstTreeStage n) jStar then
    DepirTwo.paddedTabulation (TwoBuild.summaries T) (TwoBuild.record n)
      (TwoBuild.canonicalAddress hjStar hJ T) db i
  else 0

@[simp]
theorem canonicalStoragePrefix_zero {n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) :
    canonicalStoragePrefix hjStar hJ T db 0 = fun _ => 0 := by
  funext i
  simp [canonicalStoragePrefix]

/-- Finishing the scanned prefix fills every used storage address. -/
theorem canonicalStoragePrefix_complete {n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) :
    canonicalStoragePrefix hjStar hJ T db (scannedPairs (firstTreeStage n) jStar) =
      (TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
        (TwoBuild.canonicalAddress hjStar hJ T)).preprocess db := by
  funext i
  unfold canonicalStoragePrefix
  split
  next => rfl
  next h =>
    change 0 = DepirTwo.paddedTabulation _ _ _ _ _
    unfold DepirTwo.paddedTabulation
    have hnone : ¬ ∃ a, TwoBuild.canonicalAddress hjStar hJ T a = i := by
      rintro ⟨a, rfl⟩
      apply h
      rw [canonicalAddress_eq_region]
      have hsum := (TwoBuild.summaryTupleCode _ _ a.2).isLt
      have hidx := (canonicalPairIndex hjStar hJ T a.1).isLt
      calc
        _ < ((canonicalPairIndex hjStar hJ T a.1).val + 1) * regionBits (firstTreeStage n) jStar := by
          rw [Nat.add_mul, one_mul]
          exact Nat.add_lt_add_left hsum _
        _ ≤ _ := Nat.mul_le_mul_right _ hidx
    rw [dite_eq_right hnone]

/-- Copying the current region advances the storage prefix. A fake pair is precisely a
zero region, so its copy can also be skipped. -/
theorem canonicalStoragePrefix_step {n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (k : Fin (scannedPairs (firstTreeStage n) jStar)) :
    TreeServers.overwritePackedRegion (canonicalStoragePrefix hjStar hJ T db k.val)
      (k.val * regionBits (firstTreeStage n) jStar)
      ((pairAt (canonicalPairIndex hjStar hJ T) k).elim (fun _ => 0) (canonicalRegion T db)) =
        canonicalStoragePrefix hjStar hJ T db (k.val + 1) := by
  let B := regionBits (firstTreeStage n) jStar
  let code := canonicalPairIndex hjStar hJ T
  let addr := TwoBuild.canonicalAddress hjStar hJ T
  let stored := DepirTwo.paddedTabulation (TwoBuild.summaries T) (TwoBuild.record n) addr db
  funext i
  have hsucc : (k.val + 1) * B = k.val * B + B := by rw [Nat.add_mul, one_mul]
  unfold TreeServers.overwritePackedRegion
  by_cases hi : k.val * B ≤ i.val ∧ i.val < k.val * B + B
  · rw [dite_eq_left hi]
    have hib : i.val < (k.val + 1) * B := hsucc.symm ▸ hi.2
    have offset : i.val - k.val * B < B := by omega
    let j : Fin (2 ^ (truncationBlocks (firstTreeStage n) jStar * summaryLength jStar 2)) :=
      ⟨i.val - k.val * B, offset⟩
    change (pairAt code k).elim (fun _ => 0) (canonicalRegion T db) j =
      (if i.val < (k.val + 1) * B then stored i else 0)
    rw [ite_eq_left hib]
    cases hpair : pairAt code k with
    | none =>
      change 0 = stored i
      unfold stored DepirTwo.paddedTabulation
      have hnone : ¬ ∃ a, addr a = i := by
        rintro ⟨a, ha⟩
        have hval : (code a.1).val * B + (TwoBuild.summaryTupleCode _ _ a.2).val = i.val := by
          rw [← ha, canonicalAddress_eq_region]
        have hpos : 0 < B := regionBits_pos _ _
        have hdiv : i.val / B = (code a.1).val := by
          let e := (TwoBuild.summaryTupleCode _ _ a.2).val
          have hsmall : e < B := (TwoBuild.summaryTupleCode _ _ a.2).isLt
          have hzero : e / B = 0 := Nat.div_eq_of_lt hsmall
          rw [← hval, Nat.mul_comm (code a.1).val B, Nat.add_comm, Nat.add_mul_div_left _ _ hpos]
          change e / B + (code a.1).val = _
          rw [hzero, zero_add]
        have hk : i.val / B = k.val := by
          rw [Nat.div_eq_iff hpos]
          exact ⟨hi.1, by omega⟩
        have hc : code a.1 = k := Fin.ext (hdiv.symm.trans hk)
        rw [pairAt_some_iff.mpr hc] at hpair
        cases hpair
      rw [dite_eq_right hnone]
    | some p =>
      let a : TabulationAddress F2 T.labels := (p, (TwoBuild.summaryTupleCode _ _).symm j)
      have he : addr a = i := by
        apply Fin.ext
        rw [canonicalAddress_eq_region]
        change (code p).val * B + (TwoBuild.summaryTupleCode _ _
          ((TwoBuild.summaryTupleCode _ _).symm j)).val = i.val
        rw [pairAt_some_iff.mp hpair, Equiv.apply_symm_apply]
        dsimp only [j]
        omega
      change canonicalRegion T db p j = stored i
      rw [← he]
      unfold stored
      rw [DepirTwo.paddedTabulation_apply_address]
      rfl
  · rw [dite_eq_right hi]
    change (if i.val < k.val * B then stored i else 0) =
      (if i.val < (k.val + 1) * B then stored i else 0)
    have hh : i.val < k.val * B ↔ i.val < (k.val + 1) * B := by rw [hsucc]; omega
    exact if_congr hh rfl rfl

end DesignPIR.Lib.TwoServers
