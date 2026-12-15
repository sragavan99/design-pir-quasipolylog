import DesignPIR.Lib.RTwoTime.PaddedWidths
import DesignPIR.Lib.RTwoTime.PrepInput
import DesignPIR.Lib.RTwoTime.PrepFold
import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.RAddr.TwoClientWidths

/-! Prepare the one padded string from the common one-field input. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit TwoServers RTimingFacts

/-- Adapt the common input format and then run the legacy region fold. -/
def paddedPrepCode (jStar : ℕ) (emit : Code Basis.standard 160) : Code Basis.standard 160 :=
  .seq normalizePrepInputCode (widePrepFoldCode twoServerBank jStar emit)

private theorem prepTail_threshold {jStar : ℕ} (hjStar : 1 ≤ jStar)
    (N₀ : ℕ) (K : ℝ) (cost : ℕ → ℕ)
    (hcost : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
      truncationBlocks (firstTreeStage n) jStar) :
    ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n ∧ N₀ ≤ n ∧ jStar < firstTreeStage n ∧
      prepFoldSteps n jStar (cost n) ≤
        ⌊(max K 0 + 4) * (TwoBuild.paddedLength (firstTreeStage n) jStar : ℝ) * Real.logb 2 n⌋₊ := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (max 2 N₀), TwoBuild.eventually_lt_firstTreeStage jStar,
    eventually_prepFold_steps_le jStar hjStar K cost hcost] with n hn hJ htime
  exact ⟨le_of_max_le_left hn, le_of_max_le_right hn, hJ, htime⟩

private theorem padded_prep_exec
    {n jStar W L cost : ℕ} {K : ℝ} {emit : Code Basis.standard 160}
    (P : CommonPreprocessedPIRScheme n 2) (db : Bits n) (written : ℕ → Bits P.dlen)
    (hn2 : 2 ≤ n) (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (hd : P.dlen = payloadLength false n jStar)
    (hdPad : P.dlen = TwoBuild.paddedLength (firstTreeStage n) jStar)
    (hW : n + L ≤ 2 ^ W) (hSpace : 8 * (n + payloadLength false n jStar) ≤ L)
    (hSizeL : 8 * TwoClient.clientSizesWordBound n ≤ L)
    (hsteps : prepFoldSteps n jStar cost ≤
      ⌊(max K 0 + 4) * (TwoBuild.paddedLength (firstTreeStage n) jStar : ℝ) * Real.logb 2 n⌋₊)
    (hZero : written 0 = fun _ => 0)
    (hDone : written (scannedPairs (firstTreeStage n) jStar) = P.prep db)
    (hem : WidePrepRegionSpecBounded twoServerBank W L n jStar cost P.dlen
      ([n, 0] ++ pack W db) written emit) :
    let input := [n] ++ pack W db
    let result := pack W (P.prep db)
    InputFits W input ∧ ∀ (x : Data 160), x.mem = (Data.init input : Data 160).mem →
      ∃ y steps, ExecBoundedExact W L (paddedPrepCode jStar emit) x y steps ∧
        steps + 1 ≤ ⌊(max K 0 + 16) * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
        outputList y.mem (y.regs (twoServerBank 22)) = result ∧
        y.regs (twoServerBank 22) + result.length < L := by
  let J := firstTreeStage n
  let D := payloadLength false n jStar
  have hWpos : 0 < W := by
    by_contra! h
    have hw0 : W = 0 := by omega
    simp [hw0] at hW
    omega
  have hfit (u : ℕ) (hu : u ≤ L) : Fits W u :=
    RAddr.fits_of_address_admission hW (by omega)
  have hD : Fits W D := hfit D (by omega)
  have hscratchL : prepScratchBase W n jStar ≤ L := by
    have hwordsN := packed_word_count_le hWpos n
    have hwordsD := packed_word_count_le hWpos D
    change 3 + packedWordCount W n + 1 + packedWordCount W D ≤ L
    omega
  have hSize : Fits W (TwoClient.clientSizesWordBound n) := hfit _ (by omega)
  have hPolyLe : J * J + 2 ≤ TwoClient.clientSizesWordBound n :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hPolyL : 8 * J ^ 2 + 8 ≤ L := by
    have h := (Nat.mul_le_mul_left 8 hPolyLe).trans hSizeL
    rw [pow_two]
    omega
  have hscan : Fits W (max (8 * J ^ 2 + 8) (scannedPairs J jStar)) :=
    hfit _ (max_le hPolyL ((scannedPairs_le_payload n jStar).trans (by omega)))
  let words := pack W db
  let input := n :: words
  let amended := n :: 0 :: words
  have hWords : words.length ≤ n := length_pack_le hWpos db
  have hAmend : words.length + 2 < L := by omega
  have hi : InputFits W input := by
    refine ⟨hfit _ (by change words.length + 1 ≤ L; omega), fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact RAddr.fits_of_address_admission hW (by omega)
    · exact pack_fits db hv
  refine ⟨hi, ?_⟩
  intro x hxmem
  change x.mem = (Data.init input : Data 160).mem at hxmem
  obtain ⟨z, hz, hzMem⟩ :=
    normalizePrepInputCode_exec hxmem hAmend (hfit _ hAmend.le)
  have hZ : z.mem 1 = n := by rw [hzMem]; rfl
  have hlen : amended.length + 1 ≤ prepOutputHeader W n := by
    change (pack W db).length + 1 + 1 + 1 ≤ 3 + packedWordCount W n
    rw [length_pack hWpos]
    omega
  obtain ⟨y, steps, he, ht, hout, hreturn⟩ := widePrepFoldCode_execBounded
    (W := W) (L := L) (n := n) (jStar := jStar) (T := cost) (initial := z) (input := amended)
    twoServerBank twoServerBank_inj emit written hWpos hn2 hjStar hJ.le hzMem hZ hlen
    hd hZero hSize hscan hD (hfit _ hscratchL) hscratchL hem
  obtain ⟨stepsNorm, htNorm, heNorm⟩ := hz
  rw [hDone] at hout hreturn
  refine ⟨y, stepsNorm + steps, heNorm.seq he, ?_, hout, hreturn⟩
  have hRealLog : 1 ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by
      rw [Real.rpow_one]
      exact_mod_cast hn2)
  have hRealDen : (n : ℝ) ≤ P.dlen := by
    rw [hd]
    exact_mod_cast database_le_paddedLength hn2 hjStar hJ.le
  have hTime : steps + 1 ≤ ⌊(max K 0 + 4) * (P.dlen : ℝ) * Real.logb 2 n⌋₊ :=
    ht.trans (hdPad.symm ▸ hsteps)
  have hTimeR : (steps : ℝ) + 1 ≤ (max K 0 + 4) * (P.dlen : ℝ) * Real.logb 2 n := by
    have h := (Nat.le_floor_iff (by positivity)).mp hTime
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hNormR : (stepsNorm : ℝ) ≤ 12 * (P.dlen : ℝ) * Real.logb 2 n := by
    calc
      _ ≤ (12 : ℝ) * n := by
        exact_mod_cast (show stepsNorm ≤ 12 * n by omega)
      _ ≤ 12 * (P.dlen : ℝ) := mul_le_mul_of_nonneg_left hRealDen (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hRealLog
  apply (Nat.le_floor_iff (by positivity)).mpr
  push_cast
  calc
    _ ≤ (12 * (P.dlen : ℝ) * Real.logb 2 n) +
        ((max K 0 + 4) * (P.dlen : ℝ) * Real.logb 2 n) := by linarith
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- A bounded region emitter suffices for the one-string preprocessing on the whole
padded range above a fixed threshold. The added input shim runs in linear time in
the number of packed database words. -/
theorem paddedPrepTail_of_emitter (jStar : ℕ) (hjStar : 1 ≤ jStar)
    {emit : Code Basis.standard 160} {cost : ℕ → ℕ} {Kaddr N₀ : ℕ} {K : ℝ}
    (hcallback : ∀ n ≥ N₀, ∀ (hJ : jStar < firstTreeStage n) (W L : ℕ),
        Kaddr * (n + TwoBuild.paddedLength (firstTreeStage n) jStar) ≤ L →
        n + L ≤ 2 ^ W → ∀ db : Bits n,
          let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hJ
          WidePrepRegionSpecBounded twoServerBank W L n jStar (cost n) _
            ([n, 0] ++ pack W db) (canonicalStoragePrefix hjStar hJ T db) emit)
    (hcost : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
      truncationBlocks (firstTreeStage n) jStar) :
    ∃ K' N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ W L : ℕ,
      let P := commonTwoScheme n jStar hjStar
      K' * (n + P.dlen) ≤ L → n + L ≤ 2 ^ W → ∀ db : Bits n,
        let input := [n] ++ pack W db
        let result := pack W (P.prep db)
        InputFits W input ∧ ∀ (x : Data 160), x.mem = (Data.init input : Data 160).mem →
          ∃ y steps, ExecBoundedExact W L (paddedPrepCode jStar emit) x y steps ∧
            steps + 1 ≤ ⌊(max K 0 + 16) * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
            outputList y.mem (y.regs (twoServerBank 22)) = result ∧
            y.regs (twoServerBank 22) + result.length < L := by
  obtain ⟨Kd, hKd⟩ := RAddr.exists_clientSizesWordBound_linear
  let K' := max Kaddr (8 * (Kd + 1))
  obtain ⟨N, hN⟩ := prepTail_threshold hjStar N₀ K cost hcost
  refine ⟨K', N, (hN N le_rfl).1, ?_⟩
  intro n hn W L
  obtain ⟨hn2, hN₀n, hJ, hsteps⟩ := hN n hn
  let J := firstTreeStage n
  let T := TwoBuild.canonicalTruncation Legacy.prop_truncation hjStar hJ
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hJ T)
  let P := commonTwoStorageScheme s
  have hEq : commonTwoScheme n jStar hjStar = P := commonTwoScheme_eq_padded n jStar hjStar hJ
  have hdPad : P.dlen = TwoBuild.paddedLength J jStar :=
    (TwoBuild.canonicalPaddedStorage Legacy.prop_truncation n jStar hjStar hJ).property
  have hd : P.dlen = payloadLength false n jStar :=
    hdPad.trans (padded_length_eq J jStar)
  dsimp only
  rw [hEq]
  intro hL hW db
  have hK₈ : 8 ≤ K' := (Nat.mul_le_mul_left 8 (Nat.succ_pos Kd)).trans (le_max_right _ _)
  have hSpace : 8 * (n + payloadLength false n jStar) ≤ L := by
    rw [← hd]
    exact (Nat.mul_le_mul_right _ hK₈).trans hL
  have hSizeL : 8 * TwoClient.clientSizesWordBound n ≤ L := by
    calc
      _ ≤ 8 * (Kd * n) := Nat.mul_le_mul_left _ (hKd n hn2)
      _ ≤ K' * (n + P.dlen) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul ((Nat.mul_le_mul_left 8 (Nat.le_succ _)).trans (le_max_right _ _))
          (Nat.le_add_right _ _)
      _ ≤ L := hL
  have hCallL : Kaddr * (n + TwoBuild.paddedLength J jStar) ≤ L := by
    rw [← hdPad]
    exact (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hL
  let written : ℕ → Bits P.dlen := canonicalStoragePrefix hjStar hJ T db
  have hZero : written 0 = fun _ => 0 := canonicalStoragePrefix_zero hjStar hJ T db
  have hDone : written (scannedPairs J jStar) = P.prep db :=
    canonicalStoragePrefix_complete hjStar hJ T db
  have hEmit : WidePrepRegionSpecBounded twoServerBank W L n jStar (cost n) P.dlen
      ([n, 0] ++ pack W db) written emit := hcallback n hN₀n hJ W L hCallL hW db
  exact padded_prep_exec (K := K) P db written hn2 hjStar hJ hd hdPad hW hSpace hSizeL
    hsteps hZero hDone hEmit

end DesignPIR.Lib.RTwoTime
