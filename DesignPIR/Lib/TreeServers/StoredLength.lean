import DesignPIR.Lib.TreeBuild.Parameters
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Time

/-! Compute the exact padded storage length one level at a time. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

/-- The parent alphabet carries this many bits per letter at the given depth. -/
def alphabetBits (jStar level : ℕ) : ℕ := lagrangeWidth jStar ^ level

theorem alphabet_bits_eq (J jStar level : ℕ) :
    (depirLevelBounds J jStar level).alphabetLog = alphabetBits jStar level := by
  induction level with
  | zero => rfl
  | succ level ih =>
    change (depirLevelBounds J jStar level).alphabetLog * lagrangeWidth jStar = _
    rw [ih]
    exact (pow_succ (lagrangeWidth jStar) level).symm

/-- A padded path-label code and a padded shared word use this many bits per block. -/
def pairBits (jStar level : ℕ) : ℕ :=
  truncationConstant jStar + (2 * jStar + 3) * alphabetBits jStar level

/-- The number of bits in a padded component code at depth `level`. -/
def componentBits (J jStar : ℕ) : ℕ → ℕ
  | 0 => 0
  | level + 1 => componentBits J jStar level +
      pairBits jStar level * truncationBlocks (J - level * jStar) jStar

/-- The logarithm of the stored length at a leaf whose parent is at depth `level`. -/
def storageBits (J jStar level : ℕ) : ℕ :=
  componentBits J jStar (level + 1) +
    summaryLength jStar (2 ^ alphabetBits jStar level) * truncationBlocks (J - level * jStar) jStar

theorem component_count_eq_two_pow (J jStar level : ℕ) :
    (depirLevelBounds J jStar level).componentCount = 2 ^ componentBits J jStar level := by
  induction level with
  | zero => rfl
  | succ level ih =>
    rw [depirLevelBounds, componentBits, ih, tabulationPairBound, alphabet_bits_eq, ← pow_mul]
    simp only [pairBits, add_mul, ← pow_add]
    congr 1
    ring

/-- The exact stored length equals the machine's shift of one by the address width. -/
theorem stored_length_eq_two_pow (J jStar level : ℕ) :
    (depirLevelBounds J jStar (level + 1)).componentCount *
      2 ^ (truncationBlocks (J - level * jStar) jStar *
        summaryLength jStar (2 ^ (depirLevelBounds J jStar level).alphabetLog)) =
      2 ^ storageBits J jStar level := by
  rw [component_count_eq_two_pow, alphabet_bits_eq, ← pow_add, storageBits]
  rw [Nat.mul_comm (truncationBlocks (J - level * jStar) jStar)]

private def componentSlope (jStar : ℕ) : ℕ → ℕ
  | 0 => 0
  | level + 1 => componentSlope jStar level + pairBits jStar level

/-- A width multiplier that admits the exact padded storage length at a fixed level. -/
def storageWidth (jStar level : ℕ) : ℕ :=
  componentSlope jStar (level + 1) + summaryLength jStar (2 ^ alphabetBits jStar level) + 1

private theorem truncation_blocks_le_stage_power (J jStar level : ℕ) :
    truncationBlocks (J - level * jStar) jStar ≤ 2 ^ J :=
  Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))

private theorem component_bits_le (J jStar level : ℕ) :
    componentBits J jStar level ≤ componentSlope jStar level * 2 ^ J := by
  induction level with
  | zero => simp [componentBits, componentSlope]
  | succ level ih =>
    rw [componentBits, componentSlope, Nat.add_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (truncation_blocks_le_stage_power ..))

/-- A single fixed word-width multiplier suffices at each depth, including for widths larger
than the minimum required by the running-time statements. -/
theorem stored_length_fits {W n jStar level : ℕ} (hn : 2 ≤ n)
    (hW : logWidth (storageWidth jStar level) n ≤ W) :
    Fits W (2 ^ storageBits (firstTreeStage n) jStar level) := by
  let J := firstTreeStage n
  let B := componentSlope jStar (level + 1) + summaryLength jStar (2 ^ alphabetBits jStar level)
  have hbits : storageBits J jStar level ≤ B * 2 ^ J := by
    simp only [storageBits, B, Nat.add_mul]
    exact Nat.add_le_add (component_bits_le ..)
      (Nat.mul_le_mul_left _ (truncation_blocks_le_stage_power ..))
  have hpow : 2 ^ J ≤ Nat.log 2 n + 1 := by
    let m := Nat.clog 2 n
    have hm : 0 < m := Nat.clog_pos (by decide) (by omega)
    have hc : 0 < Nat.clog 2 (m + 1) := Nat.clog_pos (by decide) (by omega)
    have hj : J < Nat.clog 2 (m + 1) := by
      change Nat.clog 2 (m + 1) - 1 < Nat.clog 2 (m + 1)
      omega
    exact (Nat.le_of_lt_succ (Nat.pow_lt_of_lt_clog hj)).trans
      (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le)
  apply Nat.pow_lt_pow_right (by decide)
  apply (hbits.trans (Nat.mul_le_mul_left B hpow)).trans_lt
  apply lt_of_lt_of_le _ hW
  change B * (Nat.log 2 n + 1) < (B + 1) * (Nat.log 2 n + 1)
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) (Nat.succ_pos _)

/-- Given the first stage in register `0` and the component code width of the parent in `1`,
advance the width to the child and place the stored length of that child in `2`. -/
def storedLengthCode (jStar level : ℕ) : Code Basis.standard 8 :=
  .seq (.op (.const 3 ((level + 1) * jStar))) <|
  .seq (.op (.bin .sub 3 0 3)) <|
  .seq (.op (.const 7 1)) <|
  .seq (.op (.bin .shiftLeft 4 7 3)) <|
  .seq (.op (.const 5 (pairBits jStar level))) <|
  .seq (.op (.bin .mul 6 5 4)) <|
  .seq (.op (.bin .add 1 1 6)) <|
  .seq (.op (.const 5 (summaryLength jStar (2 ^ alphabetBits jStar level)))) <|
  .seq (.op (.bin .mul 6 5 4)) <|
  .seq (.op (.bin .add 3 1 6)) <|
       (.op (.bin .shiftLeft 2 7 3))

/-- The successor storage lengths require only eleven operations, independently of depth
and word width. The only arithmetic values needed are the stage and the output length. -/
theorem stored_length_code_exec {W J jStar level : ℕ} {x : Data 8}
    (hJ : x.regs 0 = J) (hprefix : x.regs 1 = componentBits J jStar level)
    (hstage : (level + 1) * jStar ≤ J) (hfitJ : Fits W J)
    (hfit : Fits W (2 ^ storageBits J jStar level)) :
    ∃ y, Exec W (storedLengthCode jStar level) x y 11 ∧ y.regs 0 = J ∧
      y.regs 1 = componentBits J jStar (level + 1) ∧
      y.regs 2 = 2 ^ storageBits J jStar level ∧ y.mem = x.mem := by
  let d := truncationBlocks (J - level * jStar) jStar
  let P := pairBits jStar level
  let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
  let B := componentBits J jStar level
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hD : 2 ^ (J - (level + 1) * jStar) = d := by
    simp only [d, truncationBlocks, Nat.sub_sub, Nat.add_mul, Nat.one_mul]
  have hμ : 1 ≤ μ := Nat.succ_le_of_lt (by
    dsimp only [μ, summaryLength, stageFieldDegree]
    positivity)
  have heq : storageBits J jStar level = B + P * d + μ * d := rfl
  have hfitB : Fits W (B + P * d + μ * d) := (heq ▸ hfit).of_le Nat.lt_two_pow_self.le
  have hf (m : ℕ) (hm : m ≤ B + P * d + μ * d) : Fits W m := hfitB.of_le hm
  have hfitShift : Fits W ((level + 1) * jStar) := hfitJ.of_le hstage
  have hfitSub : Fits W (J - (level + 1) * jStar) := hfitJ.of_le (Nat.sub_le ..)
  have hPd : P ≤ P * d := Nat.le_mul_of_pos_right _ (by omega)
  have hμd : μ ≤ μ * d := Nat.le_mul_of_pos_right _ (by omega)
  have hdμ : d ≤ μ * d := Nat.le_mul_of_pos_left _ (by omega)
  unfold storedLengthCode
  have hfOne : Fits W 1 := hf 1 (by omega)
  have hfD : Fits W d := hf d (by omega)
  have hfP : Fits W P := hf P (by omega)
  have hfPd : Fits W (P * d) := hf (P * d) (by omega)
  have hfPrefix : Fits W (B + P * d) := hf (B + P * d) (by omega)
  have hfμ : Fits W μ := hf μ (by omega)
  have hfμd : Fits W (μ * d) := hf (μ * d) (by omega)
  have hfExp : Fits W (2 ^ (B + P * d + μ * d)) := heq ▸ hfit
  wram_exec (disch := assumption) [hJ, hprefix, Nat.shiftLeft_eq, Nat.one_mul, hD]
  wram_simp [hJ, hprefix, componentBits, storageBits, d]

end DesignPIR.Lib.TreeServers
