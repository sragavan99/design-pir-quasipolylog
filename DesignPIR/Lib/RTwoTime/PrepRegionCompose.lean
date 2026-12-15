import DesignPIR.Lib.RTwoTime.PrepRegionDecode
import DesignPIR.Lib.RTwoTime.PrepRegionEmit
import DesignPIR.Lib.RTwoTime.PrepRegionTables
import DesignPIR.Lib.RTwoTime.PrepRegionSpec
import DesignPIR.Lib.Legacy.Proofs.prop_truncation

/-! Assemble the address-bounded preprocessing emitter and its original time allowance. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers Summaries SummariesAlt Filter

private def preparedRegionOverhead (jStar : ℕ) : ℕ :=
  let w := lagrangeWidth jStar
  12 * (w + 1) + 26 * w + 76 + 110 * 2 ^ w + 109

private theorem preparedRegionSteps_le {n jStar time : ℕ}
    (hJ : jStar + 2 ≤ firstTreeStage n) :
    preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar time) ≤
      time + preparedRegionOverhead jStar *
        (truncationBlocks (firstTreeStage n) jStar * regionBits (firstTreeStage n) jStar) := by
  let d := truncationBlocks (firstTreeStage n) jStar
  let w := lagrangeWidth jStar
  let A := 12 * (w + 1) + 26 * w + 76
  let q := 2 ^ w
  let B := regionBits (firstTreeStage n) jStar
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hB : 1 ≤ B := regionBits_pos _ _
  have hdB : 1 ≤ d * B := Nat.mul_pos hd hB
  have hB_le : B ≤ d * B := Nat.le_mul_of_pos_left _ hd
  have hArray : prepRegionArrayUniformSteps n jStar ≤ A * (d * B) :=
    prepRegionArrayUniformSteps_le (by omega)
  have hd4 : 4 ≤ d := Nat.pow_le_pow_right two_pos (by omega : 2 ≤ firstTreeStage n - jStar)
  have hFactor : prepRegionFactorsSteps n jStar ≤ 67 * (d * B) := by
    have hFactorBits : d * (2 ^ summaryLength jStar 2 * q) ≤ B := prepRegion_factorBits_le hd4
    change 8 + d * (2 ^ summaryLength jStar 2 * q) * 59 ≤ _
    have hWork := Nat.mul_le_mul_right 59 (hFactorBits.trans hB_le)
    have hStart := Nat.mul_le_mul_left 8 hdB
    omega
  have hCopy := Nat.mul_le_mul_left 24 hB_le
  have hBranch := Nat.mul_le_mul_left 9 hdB
  change time + (prepRegionArrayUniformSteps n jStar + prepRegionFactorsSteps n jStar + 9) +
    110 * (d * q * B) + 24 * B + 9 ≤ time + (A + 110 * q + 109) * (d * B)
  calc
    _ ≤ time + (A * (d * B) + 67 * (d * B) + 9 * (d * B)) + 110 * (d * q * B) +
        24 * (d * B) + 9 * (d * B) := by omega
    _ = _ := by ring

private theorem eventually_preparedRegionSteps_le (jStar : ℕ) {K : ℝ} {cost : ℕ → ℕ}
    (hcost : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
      truncationBlocks (firstTreeStage n) jStar) :
    ∀ᶠ n : ℕ in atTop,
      (preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar (cost n)) : ℝ) ≤
        (K + (preparedRegionOverhead jStar : ℝ)) * (regionBits (firstTreeStage n) jStar : ℝ) *
          truncationBlocks (firstTreeStage n) jStar := by
  filter_upwards [hcost, Lib.DepirT.tendsto_firstTreeStage.eventually_ge_atTop (jStar + 2)] with n hcost hJ
  let d := truncationBlocks (firstTreeStage n) jStar
  let B := regionBits (firstTreeStage n) jStar
  let C := preparedRegionOverhead jStar
  calc
    _ ≤ (cost n : ℝ) + (C : ℝ) * (d * (B : ℝ)) := by
      exact_mod_cast preparedRegionSteps_le (time := cost n) hJ
    _ ≤ K * (B : ℝ) * d + (C : ℝ) * (d * (B : ℝ)) := add_le_add hcost le_rfl
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- A bounded decoder and the region workspace give the original wide emitter's next prefix. -/
theorem wideDecodedRegionCode_bounded {W L n jStar time : ℕ}
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (b : Fin 2) (decode : Code Basis.standard 160)
    (hw : RegionWorkspace W n jStar) (hn : Fits W n) (hL : prepRegionWorkspaceEnd W n jStar ≤ L)
    (hdecode : WideRegionDecodeSpecBounded twoServerBank W L time hjStar hJ T db
      ([n, b.val] ++ pack W db) decode) :
    WidePrepRegionSpecBounded twoServerBank W L n jStar
      (preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar time))
      _ ([n, b.val] ++ pack W db) (canonicalStoragePrefix hjStar hJ T db)
      (wideDecodedRegionCode twoServerBank jStar decode) := by
  intro i s hi hs hI hp
  let k : Fin (scannedPairs (firstTreeStage n) jStar) := ⟨i, hi⟩
  let input := [n, b.val] ++ pack W db
  obtain ⟨x, he, hx, hxI, hxp, hready⟩ := hdecode k s hs hI hp
  obtain ⟨y, hy, ⟨hyRegs, hyI, hyP⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) twoServerBank_inj
      (Q := fun z => ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar)
        (prepOutputBase W n) z ∧ PrepInputInvariant W n jStar input z ∧
        Block.HoldsList (prepOutputBase W n)
          (pack W (canonicalStoragePrefix hjStar hJ T db (k.val + 1))) z.mem) (by
      obtain ⟨a, ha, haR, haI, haP, haData⟩ :=
        prepDecodedTablesCode_bounded
          hjStar hJ T db b hw hn hL k (x.comap twoServerBank) hx hxI hxp hready
      obtain ⟨z, hz, hzR, hzI, hzP⟩ :=
        emitPreparedRegionCode_bounded hjStar hJ T db input k a haR haI haP hw hL haData
      exact ⟨z, ha.seq hz, hzR, hzI, hzP⟩)
  refine ⟨y, (he.seq hy).mono ?_, hyRegs, hyI, hyP⟩
  dsimp [preparedRegionSteps, prepDecodedRegionSteps]
  omega

private theorem eventually_decode_cost_le (jStar : ℕ) :
    ∀ᶠ n : ℕ in atTop, (wideRegionDecodeSteps n jStar : ℝ) ≤
      1 * (regionBits (firstTreeStage n) jStar : ℝ) *
        truncationBlocks (firstTreeStage n) jStar := by
  have hsteps : ∀ᶠ n : ℕ in atTop, wideRegionDecodeSteps n jStar ≤ prepRegionBits n jStar := by
    simpa only [wideRegionDecodeSteps, terminalWeightArrayBudget] using
      eventually_twoPrepDecoderSteps_le_region_with_weights jStar 500
  filter_upwards [hsteps] with n hn
  have hcost : (wideRegionDecodeSteps n jStar : ℝ) ≤
      (regionBits (firstTreeStage n) jStar : ℝ) := by exact_mod_cast hn
  have hblocks : (1 : ℝ) ≤ truncationBlocks (firstTreeStage n) jStar := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ truncationBlocks (firstTreeStage n) jStar)
  simpa only [one_mul] using hcost.trans (le_mul_of_one_le_right (by positivity) hblocks)

set_option maxHeartbeats 1000000 in
/-- A fixed emitter fills one canonical preprocessing region at a time under address admission. -/
theorem twoPrepEmitterBounds
    (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ (K : ℝ) (emit : Code Basis.standard 160) (cost : ℕ → ℕ) (Kaddr N : ℕ),
      (∀ n ≥ N, ∀ (hJ : jStar < firstTreeStage n) (W L : ℕ),
        Kaddr * (n + TwoBuild.paddedLength (firstTreeStage n) jStar) ≤ L →
        n + L ≤ 2 ^ W → ∀ db : Bits n,
        let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hJ
        WidePrepRegionSpecBounded twoServerBank W L n jStar (cost n)
          _ ([n, 0] ++ pack W db) (canonicalStoragePrefix hjStar hJ T db) emit) ∧
      ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤
        K * (regionBits (firstTreeStage n) jStar : ℝ) * truncationBlocks (firstTreeStage n) jStar := by
  obtain ⟨N, hN, hWorkspace⟩ := eventually_prepRegionWorkspace_bounded jStar hjStar
  refine ⟨1 + (preparedRegionOverhead jStar : ℝ),
    wideDecodedRegionCode twoServerBank jStar (wideRegionDecodeCode jStar),
    fun n => preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar (wideRegionDecodeSteps n jStar)),
    10, N, ?_, eventually_preparedRegionSteps_le jStar (eventually_decode_cost_le jStar)⟩
  intro n hn hJ W L haddr hadmit db T
  obtain ⟨hw, hL, hdegree, hwidth, hscan, hLayout⟩ := hWorkspace n hn W L haddr hadmit
  have hfit : Fits W n := RAddr.fits_of_address_admission hadmit (by omega)
  exact wideDecodedRegionCode_bounded hjStar hJ T db 0
    (wideRegionDecodeCode jStar) hw hfit hL
    (wideRegionDecodeCode_bounded hjStar hJ T 0 db hwidth hdegree hscan hw hL hLayout)

end DesignPIR.Lib.RTwoTime
