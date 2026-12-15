import DesignPIR.Lib.RTreeTime.Admission
import DesignPIR.Lib.RTreeTime.Lengths
import DesignPIR.Lib.TreeServers.PrepRegionSource

/-! The common stored string gives the word widths and address limits of its local preparation. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeServers RTimingFacts RamKit TwoServers

open private canonicalPrepFactorKeyWidth from DesignPIR.Lib.TreeServers.PrepRegionSource

private theorem num_leaves_le_height_power (T : ServerTree) : T.numLeaves ≤ 2 ^ T.height := by
  induction T with
  | nil => decide
  | node a left right ihL ihR =>
    rw [BinaryTree.height, pow_succ, Nat.mul_two]
    change left.numLeaves + right.numLeaves ≤ _
    exact Nat.add_le_add (ihL.trans (Nat.pow_le_pow_right two_pos (le_max_left ..)))
      (ihR.trans (Nat.pow_le_pow_right two_pos (le_max_right ..)))

theorem tree_height_eq_clog (t : ℕ) : (tree t).height = Nat.clog 2 (t + 1) := by
  refine le_antisymm (tree_height_le t) (Nat.clog_le_of_le_pow ?_)
  simpa only [tree_numLeaves] using num_leaves_le_height_power (tree t)

theorem log_succ_le_stage_power {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 n + 1 ≤ 2 ^ (firstTreeStage n + 1) := by
  have h := Nat.log_mono_right (b := 2) (Lagrange.records_le_width hn)
  rw [Nat.log_pow (by decide : 1 < 2), lagrangeWidth] at h
  have hPos := Nat.two_pow_pos (firstTreeStage n + 1)
  omega

private theorem alphabet_bits_linear_lower {jStar : ℕ} (hStar : 1 ≤ jStar) (level : ℕ) :
    1 + level * (jStar + 1) ≤ alphabetBits jStar level := by
  have hWidth : jStar + 2 ≤ lagrangeWidth jStar := by
    have h0 : 2 ≤ 2 ^ jStar :=
      (Nat.pow_le_pow_right two_pos hStar : 2 ^ 1 ≤ 2 ^ jStar)
    have h1 : jStar + 1 ≤ 2 ^ jStar := Nat.lt_two_pow_self
    unfold lagrangeWidth
    rw [pow_succ, Nat.mul_two]
    omega
  induction level with
  | zero => simp [alphabetBits]
  | succ level ih =>
    rw [alphabetBits, pow_succ]
    have hPos : 1 ≤ lagrangeWidth jStar ^ level := by
      change 1 ≤ alphabetBits jStar level
      exact (Nat.le_add_right 1 _).trans ih
    calc
      _ = (1 + level * (jStar + 1)) + (jStar + 1) := by ring
      _ ≤ lagrangeWidth jStar ^ level + lagrangeWidth jStar ^ level * (jStar + 1) :=
        Nat.add_le_add ih (Nat.le_mul_of_pos_left _ hPos)
      _ = lagrangeWidth jStar ^ level * (jStar + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hWidth

private theorem summary_bits_for_inverse {jStar : ℕ} (hStar : 1 ≤ jStar) (level : ℕ) :
    2 ^ ((level + 1) * jStar + 1 + (level + 2)) ≤
      summaryLength jStar (2 ^ alphabetBits jStar level) := by
  have hCap : 1 ≤ lagrangeQueryCap jStar := by simp [lagrangeQueryCap]
  have hWidth : lagrangeWidth jStar + 1 = 2 ^ (jStar + 1) :=
    Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hα : level * (jStar + 1) ≤ alphabetBits jStar level :=
    (Nat.le_add_left _ _).trans (alphabet_bits_linear_lower hStar level)
  rw [summaryLength, hWidth]
  calc
    _ = 4 * 2 ^ (jStar + 1) * 2 ^ (level * (jStar + 1)) := by
      rw [show (level + 1) * jStar + 1 + (level + 2) =
          2 + (jStar + 1) + level * (jStar + 1) by ring, pow_add, pow_add]
      rfl
    _ ≤ stageFieldDegree jStar * (2 ^ (jStar + 1)) ^ lagrangeQueryCap jStar *
          (2 ^ alphabetBits jStar level) ^ lagrangeQueryCap jStar := by
      have hp (u : ℕ) (hu : 1 ≤ u) : u ≤ u ^ lagrangeQueryCap jStar := by
        simpa using (pow_le_pow_right₀ hu hCap : u ^ 1 ≤ u ^ lagrangeQueryCap jStar)
      exact Nat.mul_le_mul (Nat.mul_le_mul (by unfold stageFieldDegree; omega) (hp _ Nat.one_le_two_pow))
        ((Nat.pow_le_pow_right two_pos hα).trans (hp _ Nat.one_le_two_pow))

/-- The deepest stored leaf supplies the width needed by inverse initialization for
all the leaves. The bound uses its own stored length, which is already in the allowance. -/
theorem prep_inverse_width_of_tree_storage {W n t jStar : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hStored : Fits W (TREE n t jStar hn ht hStar hJ).dlen) :
    logWidth (2 ^ (Nat.clog 2 (t + 1) + 1)) n ≤ W := by
  let J := firstTreeStage n
  let r := Nat.clog 2 (t + 1)
  let level := r - 1
  have hr : 0 < r := Nat.clog_pos (by decide) (by omega)
  have hLevel : level < (tree t).height := by
    rw [tree_height_eq_clog]
    change r - 1 < r
    omega
  have he : level + 1 = r := by dsimp [level]; omega
  have hStage : (level + 1) * jStar ≤ J := he ▸ hJ.le
  have hSub : J - level * jStar - jStar + ((level + 1) * jStar + 1) = J + 1 := by
    rw [Nat.add_mul, Nat.one_mul] at hStage ⊢
    omega
  have hFits := tree_dlen_fits_at_level hn ht hStar hJ hLevel hStored
  have hBits : storageBits J jStar level < W :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hFits
  have hStorage : 2 ^ (r + 1) * 2 ^ (J + 1) ≤ storageBits J jStar level := by
    calc
      _ = 2 ^ ((level + 1) * jStar + 1 + (level + 2)) *
          truncationBlocks (J - level * jStar) jStar := by
        unfold truncationBlocks
        rw [← pow_add, ← pow_add, ← hSub]
        congr 1
        omega
      _ ≤ summaryLength jStar (2 ^ alphabetBits jStar level) *
          truncationBlocks (J - level * jStar) jStar :=
        Nat.mul_le_mul_right _ (summary_bits_for_inverse hStar level)
      _ ≤ _ := Nat.le_add_left .. 
  exact ((Nat.mul_le_mul_left _ (log_succ_le_stage_power hn)).trans hStorage).trans hBits.le

private theorem prep_field_width_of_inverse {W n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hInverse : logWidth (2 ^ (Nat.clog 2 (t + 1) + 1)) n ≤ W) :
    stageFieldDegree (firstTreeStage n) < W ∧ lagrangeWidth (firstTreeStage n) < W := by
  have hr : 2 ≤ Nat.clog 2 (t + 1) := by
    by_contra! h
    have hPow := Nat.le_pow_clog (b := 2) (by decide) (t + 1)
    exact (show ¬t + 1 ≤ 2 by omega)
      (hPow.trans (Nat.pow_le_pow_right two_pos (show Nat.clog 2 (t + 1) ≤ 1 by omega)))
  have h5 : 5 ≤ 2 ^ (Nat.clog 2 (t + 1) + 1) :=
    (by decide : 5 ≤ 2 ^ (3 : ℕ)).trans (Nat.pow_le_pow_right two_pos (by omega))
  exact prepDecoder_width hn ((logWidth_mono h5 le_rfl).trans hInverse)

private theorem leaf_parent_stage {n t jStar : ℕ} (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) :
    (serverLeafLevel t b + 1) * jStar ≤ firstTreeStage n := by
  have h := leaf_depth_le_height (tree t) (leaves t b)
  rw [tree_leafDepth ht b, tree_height_eq_clog] at h
  exact (Nat.mul_le_mul_right _ h).trans hJ.le

private theorem stage_width_le_twice_database {n : ℕ} (hn : 2 ≤ n) (j : ℕ)
    (hj : j ≤ firstTreeStage n) : lagrangeWidth j ≤ 2 * n := by
  have hLog : Nat.log 2 n + 1 ≤ n := Nat.log_lt_self 2 (by omega)
  have hStage : 2 ^ j ≤ n :=
    (Nat.pow_le_pow_right two_pos hj).trans ((stage_power_le_log_succ hn).trans hLog)
  calc
    _ ≤ 2 * 2 ^ j := by unfold lagrangeWidth; rw [pow_succ, Nat.mul_comm]; exact Nat.sub_le ..
    _ ≤ _ := Nat.mul_le_mul_left _ hStage

/-- The declared local prep frontier is affine in the common allowance and provides
all per-level arithmetic fits, the regional buffers, and the exact path numerics. -/
structure LocalTreePrepAdmission (n t jStar : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (W frontier : ℕ) (b : Fin (t + 1)) : Prop where
  width : 2 ≤ W
  database : Fits W (2 * n)
  stageFits : Fits W (firstTreeStage n)
  stageBound : (serverLeafLevel t b + 1) * jStar ≤ firstTreeStage n
  levels : ∀ i ≤ serverLeafLevel t b, LevelFits W (firstTreeStage n) jStar i
  rootWidth : lagrangeWidth (firstTreeStage n) < W
  rootField : stageFieldDegree (firstTreeStage n) < W
  inverseWidth : logWidth (2 ^ (Nat.clog 2 (t + 1) + 1)) n ≤ W
  keyFits : Fits W (2 ^ canonicalPrepFactorKeyWidth jStar (serverLeafLevel t b))
  shiftFits : ∀ i : Fin (serverLeafLevel t b + 1),
    Fits W (alphabetBits jStar i.val * lagrangeWidth (firstTreeStage n - i.val * jStar))
  frontierFits : Fits W frontier
  regionEnd : let J := firstTreeStage n
    let level := serverLeafLevel t b
    let C := 2 ^ componentBits J jStar (level + 1)
    let R := prepLeafRegionLength J jStar level
    let H := 3 + packedWordCount W n + 1 + packedWordCount W (C * R)
    H + R + (prepTerminalAlphabet jStar level + 4) * R ≤ frontier

/-- A constant storage coefficient works for every leaf simultaneously, by sizing
the buffers in words from their actual lengths instead of raising the width multiplier. -/
theorem local_tree_prep_admission (hcounts : Statements.lem_depir_counts) {t jStar : ℕ}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∃ Kwork Kwidth : ℕ, ∀ n (hn : 2 ≤ n)
      (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) W,
      let D := (TREE n t jStar hn ht hStar hJ).dlen
      n + storedAddressBound n D (Kwidth : ℝ) ≤ 2 ^ W →
      ∀ b, LocalTreePrepAdmission n t jStar hn ht hStar hJ W (Kwork * (n + D)) b := by
  let q (b : Fin (t + 1)) := prepTerminalAlphabet jStar (serverLeafLevel t b)
  let key (b : Fin (t + 1)) := 2 ^ canonicalPrepFactorKeyWidth jStar (serverLeafLevel t b)
  let shift (b : Fin (t + 1)) := 2 * alphabetBits jStar (serverLeafLevel t b)
  let Kwork := Finset.univ.sup q + 10
  obtain ⟨Kcomm, hKcomm⟩ := comm_plus_one_sq_linear hcounts ht hStar
  let Kwidth := Kwork + ((2 ^ jStar + 2) * Kcomm) + Finset.univ.sup key + Finset.univ.sup shift + 3
  refine ⟨Kwork, Kwidth, fun n hn hJ W => ?_⟩
  dsimp only
  intro hW b
  let D := (TREE n t jStar hn ht hStar hJ).dlen
  let J := firstTreeStage n
  let level := serverLeafLevel t b
  let C := 2 ^ componentBits J jStar (level + 1)
  let R := prepLeafRegionLength J jStar level
  let H := 3 + packedWordCount W n + 1 + packedWordCount W (C * R)
  have hLimit : n + Kwidth * (n + D) ≤ 2 ^ W := by
    have he : storedAddressBound n D (Kwidth : ℝ) = Kwidth * (n + D) := by
      rw [storedAddressBound, ← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]
    rw [he] at hW
    exact hW
  have hU (v : ℕ) (hv : v ≤ Kwidth * (n + D)) : Fits W v :=
    (show v < n + Kwidth * (n + D) by omega).trans_le hLimit
  have hKwork : 1 ≤ Kwork := by dsimp [Kwork]; omega
  have hWork : Kwork ≤ Kwidth := by
    change Kwork ≤ Kwork + ((2 ^ jStar + 2) * Kcomm) + Finset.univ.sup key + Finset.univ.sup shift + 3
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hK : 2 ≤ Kwidth := by
    have h : 2 ≤ Kwork := (by decide : 2 ≤ 10).trans (Nat.le_add_left ..)
    exact h.trans hWork
  have hDB : Fits W (2 * n) :=
    hU _ (Nat.mul_le_mul hK (Nat.le_add_right n D))
  have hW2 : 2 ≤ W := by
    by_contra! h
    have hHi := Nat.pow_le_pow_right two_pos (show W ≤ 1 by omega)
    change 2 * n < 2 ^ W at hDB
    have hTwo : (2 : ℕ) ^ 1 = 2 := rfl
    omega
  have hWD : Fits W D := hU _ ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hStage : (level + 1) * jStar ≤ J := leaf_parent_stage ht hJ b
  have hDepth : level < (tree t).height := by
    have h := leaf_depth_le_height (tree t) (leaves t b)
    rw [tree_leafDepth ht b] at h
    change level + 1 ≤ _ at h
    omega
  have hArg : Fits W ((2 ^ jStar + 2) *
      ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm + 1) ^ 2) := by
    apply hU
    refine (Nat.mul_le_mul_left _ (hKcomm n hn hJ)).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by
      change ((2 ^ jStar + 2) * Kcomm) ≤
        Kwork + ((2 ^ jStar + 2) * Kcomm) + Finset.univ.sup key + Finset.univ.sup shift + 3
      exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))) (Nat.le_add_right ..)
  have hInverse := prep_inverse_width_of_tree_storage hn ht hStar hJ hWD
  obtain ⟨hField, hWidth⟩ := prep_field_width_of_inverse hn ht hInverse
  have hKeyBound : key b ≤ Kwidth := (Finset.le_sup (f := key) (Finset.mem_univ b)).trans
    ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hShiftBound : shift b ≤ Kwidth := (Finset.le_sup (f := shift) (Finset.mem_univ b)).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hD : C * R ≤ D := by
    change 2 ^ componentBits J jStar (level + 1) * prepLeafRegionLength J jStar level ≤ D
    rw [prep_leaf_regions_mul]
    exact storage_length_le_tree hn ht hStar hJ hDepth
  have hR : R ≤ D := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hD
  have hPackedN := packed_word_count_le (by omega : 0 < W) n
  have hPackedD := packed_word_count_le (by omega : 0 < W) (C * R)
  have hq : q b + 6 ≤ Kwork :=
    (Nat.add_le_add_right (Finset.le_sup (f := q) (Finset.mem_univ b)) _).trans
      (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
  have hJFit : Fits W J := (show J ≤ stageFieldDegree J by unfold stageFieldDegree; omega).trans_lt
    (hField.trans Nat.lt_two_pow_self)
  refine ⟨hW2, hDB, hJFit, hStage, fun i hi => level_fits_of_comm_sq hn ht hStar hJ (hi.trans_lt hDepth) hWD hArg,
    hWidth, hField, hInverse,
    hU _ (hKeyBound.trans (Nat.le_mul_of_pos_right _ (by omega))),
    ?_, hU _ (Nat.mul_le_mul_right _ hWork), ?_⟩
  · intro i
    have hi : alphabetBits jStar i.val ≤ alphabetBits jStar level :=
      pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.mpr (by
        unfold lagrangeWidth
        exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))))) (by
        have := i.isLt
        omega)
    apply hU
    calc
      _ ≤ alphabetBits jStar level * (2 * n) :=
        Nat.mul_le_mul hi (stage_width_le_twice_database hn _ (Nat.sub_le ..))
      _ = shift b * n := by dsimp only [shift]; ring
      _ ≤ _ := Nat.mul_le_mul hShiftBound (Nat.le_add_right ..)
  · change H + R + (q b + 4) * R ≤ Kwork * (n + D)
    calc
      _ ≤ n + 4 + D + (q b + 5) * D := by
        have hMul : R + (q b + 4) * R ≤ (q b + 5) * D := by
          calc
            _ ≤ D + (q b + 4) * D := Nat.add_le_add hR (Nat.mul_le_mul_left _ hR)
            _ = _ := by ring
        have hLinear : H ≤ n + 4 + D := by dsimp only [H]; omega
        omega
      _ = n + 4 + (q b + 6) * D := by ring
      _ ≤ Kwork * n + Kwork * D := by
        have hn4 : n + 4 ≤ Kwork * n := by
          have h3 : 3 ≤ Kwork := (by decide : 3 ≤ 10).trans (Nat.le_add_left ..)
          have hh := Nat.mul_le_mul_right n h3
          omega
        exact Nat.add_le_add hn4 (Nat.mul_le_mul_right _ hq)
      _ = _ := by rw [Nat.mul_add]

end DesignPIR.Lib.RTreeTime
