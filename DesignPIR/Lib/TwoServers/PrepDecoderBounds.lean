import DesignPIR.Lib.TwoServers.WidePathInput
import DesignPIR.Lib.TwoServers.RegionWorkspace
import DesignPIR.Lib.SummariesAlt.EmitPathGeometry

/-! # Scratch bounds for the two-server preprocessing decoder -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries Filter

/-- Geometry starts immediately after the packed path, preorder and worklist. -/
def twoPrepGeometryBase (H J jStar : ℕ) : ℕ := twoPathEnd H J jStar

/-- The temporary ancestry rows follow the retained geometry. -/
def twoPrepAncestryBase (H J jStar : ℕ) : ℕ :=
  twoPrepGeometryBase H J jStar + emitPathGeometryWords jStar (J - jStar)

/-- The first free address after decoding the geometry. -/
def twoPrepGeometryEnd (H J jStar : ℕ) : ℕ :=
  twoPrepAncestryBase H J jStar + 2 * (J - jStar)

private theorem eventually_blocks_ge (jStar k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k ≤ truncationBlocks (firstTreeStage n) jStar := by
  filter_upwards [DepirT.tendsto_firstTreeStage.eventually_ge_atTop (jStar + k)] with n hn
  exact (show k ≤ firstTreeStage n - jStar by omega).trans Nat.lt_two_pow_self.le

/-- A fixed polynomial in the number of terminals fits in one region's word allocation. -/
theorem eventually_prepDecoder_polynomial_le_region (jStar C m : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * truncationBlocks (firstTreeStage n) jStar ^ m ≤
      prepRegionBits n jStar := by
  let c := max C 1
  have hc : (0 : ℝ) < c := by
    exact_mod_cast (show 0 < c from lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have h := tendsto_natCast_atTop_atTop.eventually
    (DepirT.eventually_pow_le_mul_two_rpow m (div_pos (one_pos : (0 : ℝ) < 1) hc))
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  filter_upwards [eventually_blocks_ge jStar k] with n hn
  let d := truncationBlocks (firstTreeStage n) jStar
  have hd := hk d hn
  change (d : ℝ) ^ m ≤ (1 / (c : ℝ)) * (2 : ℝ) ^ (d : ℝ) at hd
  rw [Real.rpow_natCast, one_div, inv_mul_eq_div] at hd
  have hmul := (le_div_iff₀ hc).mp hd
  have hnat : d ^ m * c ≤ 2 ^ d := by exact_mod_cast hmul
  have hSummary : 0 < summaryLength jStar 2 := by
    unfold summaryLength stageFieldDegree
    positivity
  calc
    C * d ^ m ≤ c * d ^ m := Nat.mul_le_mul_right _ (le_max_left _ _)
    _ ≤ 2 ^ d := by simpa only [Nat.mul_comm (d ^ m)] using hnat
    _ ≤ prepRegionBits n jStar :=
      Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right d hSummary)

theorem twoPow_stage_eq (J jStar : ℕ) (hj : jStar ≤ J) :
    2 ^ J = 2 ^ jStar * truncationBlocks J jStar := by
  rw [truncationBlocks, ← pow_add, Nat.add_sub_of_le hj]

private theorem stage_succ_le_blocks (J jStar : ℕ) (hj : jStar ≤ J) :
    J + 1 ≤ 2 ^ jStar * truncationBlocks J jStar := by
  rw [← twoPow_stage_eq J jStar hj]
  exact Nat.lt_two_pow_self

/-- The packed candidate, preorder, worklist, geometry and ancestry occupy at most
a quadratic number of words in the number of terminals. -/
theorem twoPrepGeometryEnd_le (H J jStar : ℕ) (hj : jStar ≤ J) :
    twoPrepGeometryEnd H J jStar ≤ H + (16 + 9 * 2 ^ jStar) * truncationBlocks J jStar ^ 2 := by
  let d := truncationBlocks J jStar
  let p := 2 ^ jStar
  let depth := J - jStar
  have hd : 0 < d := Nat.two_pow_pos _
  have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
  have h1 : 1 ≤ d ^ 2 := hd.trans_le hd2
  have hJ := stage_succ_le_blocks J jStar hj
  change J + 1 ≤ p * d at hJ
  have hstack : pathDecodeTaskCount depth ≤ 2 * d := by
    rw [pathDecodeTaskCount_eq, pow_succ, Nat.mul_comm]
    exact Nat.sub_le _ _
  have hgeom : emitPathGeometryWords jStar depth ≤ 2 * p * d := by
    rw [emitPathGeometryWords_eq, Nat.add_sub_of_le hj, lagrangeWidth,
      Nat.sub_add_cancel (Nat.two_pow_pos (J + 1)), pow_succ, twoPow_stage_eq J jStar hj]
    change p * d * 2 ≤ 2 * p * d
    rw [Nat.mul_comm (p * d) 2, ← Nat.mul_assoc]
  have hdepth : depth ≤ p * d := (Nat.sub_le J jStar).trans ((Nat.le_add_right J 1).trans hJ)
  have hnode : (9 + 5 * J) * d ≤ (9 + 5 * p) * d ^ 2 := by
    calc
      _ ≤ (9 + 5 * (p * d)) * d := Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.le_add_right J 1).trans hJ)) _)
      _ = 9 * d + (5 * p) * d ^ 2 := by ring
      _ ≤ 9 * d ^ 2 + (5 * p) * d ^ 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hd2) _
      _ = _ := by ring
  have hp := Nat.mul_le_mul_left (2 * p) hd2
  have hdepth' : 2 * depth ≤ (2 * p) * d ^ 2 := by
    calc
      _ ≤ 2 * (p * d) := Nat.mul_le_mul_left _ hdepth
      _ = (2 * p) * d := by ring
      _ ≤ _ := hp
  have hstack' : 3 * pathDecodeTaskCount depth ≤ 6 * d ^ 2 := by
    have h := Nat.mul_le_mul_left 3 hstack
    have h6 := Nat.mul_le_mul_left 6 hd2
    omega
  have hGeom' := hgeom.trans hp
  change H + 1 + (9 + 5 * J) * d + 3 * pathDecodeTaskCount depth +
    emitPathGeometryWords jStar depth + 2 * depth ≤ H + (16 + 9 * p) * d ^ 2
  calc
    _ ≤ H + d ^ 2 + (9 + 5 * p) * d ^ 2 + 6 * d ^ 2 +
        (2 * p) * d ^ 2 + (2 * p) * d ^ 2 := by omega
    _ = H + (16 + 9 * p) * d ^ 2 := by ring

/-- The path and geometry buffers, with a further polynomial-sized block, stay
below the preprocessing input-array base at every width. -/
theorem eventually_twoPrepDecoder_before_array (jStar C m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W,
      twoPrepGeometryEnd (prepScratchBase W n jStar) (firstTreeStage n) jStar +
        C * truncationBlocks (firstTreeStage n) jStar ^ m ≤ prepRegionArrayBase W n jStar := by
  let k := max 2 m
  let A := 16 + 9 * 2 ^ jStar
  filter_upwards [eventually_prepDecoder_polynomial_le_region jStar (A + C) k,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar] with n hn hj
  intro W
  let H := prepScratchBase W n jStar
  let J := firstTreeStage n
  let d := truncationBlocks J jStar
  have hd : 0 < d := Nat.two_pow_pos _
  calc
    _ ≤ H + A * d ^ 2 + C * d ^ m := Nat.add_le_add_right (twoPrepGeometryEnd_le H J jStar hj) _
    _ ≤ H + ((A + C) * d ^ k) := by
      simp only [Nat.add_mul, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (le_max_right _ _)))) _
    _ ≤ _ := Nat.add_le_add_left hn _

/-- The standard preprocessing width also satisfies the strict decoder shift bounds. -/
theorem prepDecoder_width {n W : ℕ} (hn : 2 ≤ n) (hW : logWidth 5 n ≤ W) :
    stageFieldDegree (firstTreeStage n) < W ∧ lagrangeWidth (firstTreeStage n) < W := by
  have hpow := stage_power_le_log_succ hn
  have hJ : firstTreeStage n + 1 ≤ 2 ^ firstTreeStage n := Nat.lt_two_pow_self
  have hw₀ : lagrangeWidth (firstTreeStage n) + 1 = 2 ^ (firstTreeStage n + 1) := by
    unfold lagrangeWidth
    exact Nat.sub_add_cancel (Nat.two_pow_pos _)
  rw [pow_succ] at hw₀
  unfold logWidth at hW
  unfold stageFieldDegree
  omega

/-- A single threshold supplies the tabulation buffers, the strict parser width
conditions, and the decoder's entire scratch allocation. -/
theorem eventually_prepDecoderWorkspace (jStar C m : ℕ) (hjStar : 1 ≤ jStar) :
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N, ∀ {W : ℕ}, logWidth (prepRegionWidth jStar) n ≤ W →
      jStar < firstTreeStage n ∧ Fits W (TwoClient.clientSizesWordBound n) ∧
      Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)) ∧
      RegionWorkspace W n jStar ∧ stageFieldDegree (firstTreeStage n) < W ∧
      lagrangeWidth (firstTreeStage n) < W ∧
      twoPrepGeometryEnd (prepScratchBase W n jStar) (firstTreeStage n) jStar +
        C * truncationBlocks (firstTreeStage n) jStar ^ m ≤ prepRegionArrayBase W n jStar := by
  obtain ⟨N, hN, hw⟩ := eventually_prepRegionWorkspace jStar hjStar
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_twoPrepDecoder_before_array jStar C m)
  refine ⟨max N M, hN.trans (le_max_left _ _), fun n hn W hwidth => ?_⟩
  have hNn := (le_max_left N M).trans hn
  obtain ⟨hj, hsize, hscan, hws⟩ := hw n hNn hwidth
  have hk : 5 ≤ prepRegionWidth jStar :=
    (show 5 ≤ max 3 (storageStride jStar + 1) + 9 by omega).trans (le_max_right _ _)
  obtain ⟨hField, hPositions⟩ := prepDecoder_width (hN.trans hNn)
    ((logWidth_mono hk (le_rfl : n ≤ n)).trans hwidth)
  exact ⟨hj, hsize, hscan, hws, hField, hPositions, hM n ((le_max_right N M).trans hn) W⟩

private theorem readNodeBudget_le {j J : ℕ} (hj : j < J) :
    readNodeBudget j + 40 ≤ 800 * (2 ^ J) ^ 2 := by
  let t := 2 ^ J
  have ht : 1 ≤ t := Nat.two_pow_pos _
  have hj1 : j + 1 ≤ t := (Nat.succ_le_of_lt hj).trans Nat.lt_two_pow_self.le
  have hj2 : j + 2 ≤ 2 * t := by omega
  have hwidth : lagrangeWidth (j + 1) ≤ 2 * t := by
    unfold lagrangeWidth
    rw [pow_succ]
    exact (Nat.sub_le _ _).trans (by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt hj)))
  unfold readNodeBudget
  calc
    _ ≤ (14 * (2 * t) + 2 * (t * (14 * t + 19)) + 55) +
        (t * (84 * t + 24 * (2 * t) + 82) + 5) + (14 * (5 * t + 12) + 26) + 67 + 40 := by
      have hj0 : j ≤ t := (Nat.le_add_right _ _).trans hj1
      gcongr
    _ ≤ 800 * t ^ 2 := by
      have ht2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
      nlinarith

private theorem readPathSubtreeBudget_add_le (jStar depth B : ℕ)
    (hB : ∀ j < jStar + depth, readNodeBudget j + 40 ≤ B) :
    readPathSubtreeBudget jStar depth + B ≤ 2 ^ depth * (B + 10) := by
  induction depth with
  | zero => simp [readPathSubtreeBudget, Nat.add_comm]
  | succ depth ih =>
    have hnode := hB (jStar + depth) (by omega)
    have hrec := ih (fun j hj => hB j (by omega))
    rw [readPathSubtreeBudget, pow_succ]
    rw [Nat.mul_comm (2 ^ depth) 2, Nat.mul_assoc]
    omega

/-- The checked preorder writer costs at most a cubic polynomial in the terminal count. -/
theorem readPathBudget_le_blocks (J jStar : ℕ) (hj : jStar ≤ J) :
    readPathBudget jStar (J - jStar) ≤
      (800 * (2 ^ jStar) ^ 2 + 26) * truncationBlocks J jStar ^ 3 := by
  let d := truncationBlocks J jStar
  let p := 2 ^ jStar
  let B := 800 * (2 ^ J) ^ 2
  have hB (j : ℕ) (ht : j < jStar + (J - jStar)) : readNodeBudget j + 40 ≤ B := by
    apply readNodeBudget_le
    rwa [Nat.add_sub_of_le hj] at ht
  have h := readPathSubtreeBudget_add_le _ _ B hB
  change readPathSubtreeBudget jStar (J - jStar) + B ≤ d * (B + 10) at h
  have hB' : B = (800 * p ^ 2) * d ^ 2 := by
    dsimp [B]
    rw [twoPow_stage_eq J jStar hj]
    change 800 * (p * d) ^ 2 = _
    ring
  have hd1 : 1 ≤ d := Nat.two_pow_pos _
  have hd3 : d ≤ d ^ 3 := Nat.le_self_pow (by decide) _
  unfold readPathBudget
  calc
    _ ≤ d * (B + 10) + 16 := by omega
    _ = (800 * p ^ 2) * d ^ 3 + 10 * d + 16 := by rw [hB']; ring
    _ ≤ (800 * p ^ 2) * d ^ 3 + 10 * d ^ 3 + 16 * d ^ 3 := by
      have h16 := Nat.mul_le_mul_left 16 (hd1.trans hd3)
      have h10 := Nat.mul_le_mul_left 10 hd3
      omega
    _ = _ := by ring

/-- Geometry follows a branch of the decoded tree for each terminal. -/
theorem emitPathGeometryBudget_le_blocks (J jStar : ℕ) :
    emitPathGeometryBudget jStar (J - jStar) ≤ (97 + 13 * lagrangeWidth jStar) *
      truncationBlocks J jStar ^ 2 := by
  let depth := J - jStar
  let d := truncationBlocks J jStar
  let w := lagrangeWidth jStar
  have hd : 1 ≤ d := Nat.two_pow_pos _
  have hdepth : depth ≤ d := Nat.lt_two_pow_self.le
  have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
  change 15 + d * (24 + 5 * w + depth * (58 + 8 * w)) ≤ (97 + 13 * w) * d ^ 2
  calc
    _ ≤ 15 + d * (24 + 5 * w + d * (58 + 8 * w)) := by gcongr
    _ = 15 + (24 + 5 * w) * d + (58 + 8 * w) * d ^ 2 := by ring
    _ ≤ 15 * d ^ 2 + (24 + 5 * w) * d ^ 2 + (58 + 8 * w) * d ^ 2 := by
      have h15 := Nat.mul_le_mul_left 15 (hd.trans hd2)
      have hm := Nat.mul_le_mul_left (24 + 5 * w) hd2
      omega
    _ = _ := by ring

/-- The fixed parser and geometry code, with further polynomial work for the per-pair
setup and terminal data, eventually take at most one step per bit of a padded region. -/
theorem eventually_twoPrepDecoderSteps_le_region (jStar C m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      readPathBudget jStar (firstTreeStage n - jStar) +
        emitPathGeometryBudget jStar (firstTreeStage n - jStar) +
        C * truncationBlocks (firstTreeStage n) jStar ^ m ≤ prepRegionBits n jStar := by
  let k := max 3 m
  let A := 800 * (2 ^ jStar) ^ 2 + 26
  let G := 97 + 13 * lagrangeWidth jStar
  filter_upwards [eventually_prepDecoder_polynomial_le_region jStar (A + G + C) k,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar] with n hn hj
  let J := firstTreeStage n
  let d := truncationBlocks J jStar
  have hd : 0 < d := Nat.two_pow_pos _
  have hm₃ : d ^ 3 ≤ d ^ k := Nat.pow_le_pow_right hd (le_max_left _ _)
  have hm₂ : d ^ 2 ≤ d ^ k := Nat.pow_le_pow_right hd ((by decide : 2 ≤ 3).trans (le_max_left _ _))
  have hm : d ^ m ≤ d ^ k := Nat.pow_le_pow_right hd (le_max_right _ _)
  calc
    _ ≤ A * d ^ 3 + G * d ^ 2 + C * d ^ m := Nat.add_le_add_right
      (Nat.add_le_add (readPathBudget_le_blocks J jStar hj) (emitPathGeometryBudget_le_blocks J jStar)) _
    _ ≤ (A + G + C) * d ^ k := by
      simp only [Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hm₃)
        (Nat.mul_le_mul_left _ hm₂)) (Nat.mul_le_mul_left _ hm)
    _ ≤ _ := hn

end DesignPIR.Lib.TwoServers
