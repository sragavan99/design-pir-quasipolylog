import DesignPIR.Lib.TwoBuild.Construction
import DesignPIR.Lib.RamKit.Encoding
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Fixed-cutoff evaluation of a binary terminal factor -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM

/-- The four fields have fixed widths at the cutoff stage. The linear functional is represented
by the field multiplier `ζ` in `x ↦ π(ζ*x)`. -/
abbrev TerminalArguments (j : ℕ) :=
  Fin (2 ^ stageFieldDegree j) × Fin (2 ^ summaryLength j 2) ×
    Fin (2 ^ lagrangeWidth j) × Fin (2 ^ lagrangeWidth j)

/-- The truth-table size of a terminal evaluation, fixed with the cutoff. -/
def terminalTableSize (j : ℕ) : ℕ :=
  2 ^ stageFieldDegree j * (2 ^ summaryLength j 2 * (2 ^ lagrangeWidth j * 2 ^ lagrangeWidth j))

/-- Order the fields from low to high as the answer mask, record word, summary and multiplier. -/
def terminalArgumentCode (j : ℕ) : TerminalArguments j ≃ Fin (terminalTableSize j) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

/-- The index calculation is a mixed-radix concatenation of the four fixed fields. -/
theorem terminalArgumentCode_val (j : ℕ) (a : TerminalArguments j) :
    (terminalArgumentCode j a).val =
      a.2.2.2.val + 2 ^ lagrangeWidth j * a.2.2.1.val +
        (2 ^ lagrangeWidth j * 2 ^ lagrangeWidth j) * a.2.1.val +
        (2 ^ summaryLength j 2 * (2 ^ lagrangeWidth j * 2 ^ lagrangeWidth j)) * a.1.val := rfl

private def maskSet {w : ℕ} (mask : Bits w) : Finset (Fin w) :=
  Finset.univ.filter fun i => mask i = 1

/-- Encode a set by the indicator at each position. -/
def setMask {w : ℕ} (s : Finset (Fin w)) : Bits w :=
  fun i => if i ∈ s then 1 else 0

private theorem maskSet_setMask {w : ℕ} (s : Finset (Fin w)) : maskSet (setMask s) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [maskSet, setMask, hi]

/-- Evaluate the terminal polynomial and then the field functional, for a word whose consistency
with the path's shared positions was already checked by the caller. -/
noncomputable def terminalValue (j : ℕ) (a : TerminalArguments j) : F2 :=
  let ζ := RamKit.stageElement j a.1.val
  let h := TwoBuild.bitCode.symm a.2.1
  let σ := TwoBuild.bitCode.symm a.2.2.1
  let s := maskSet (TwoBuild.bitCode.symm a.2.2.2)
  stageProjection j (ζ * (lagrangeTower j).evalAnswerCoefficient s
    ((TwoBuild.binarySummaryLayout j).entries h σ))

/-- The fixed terminal arguments corresponding to the summary, block word, answer set, and
functional multiplier of a path. -/
noncomputable def terminalArguments (j : ℕ) (ζ : StageField j) (h : Bits (summaryLength j 2))
    (σ : Bits (lagrangeWidth j)) (s : Finset (Fin (lagrangeWidth j))) : TerminalArguments j :=
  (⟨RamKit.stageWord j ζ, RamKit.stage_word_lt j ζ⟩, TwoBuild.bitCode h,
    TwoBuild.bitCode σ, TwoBuild.bitCode (setMask s))

theorem terminalValue_arguments (j : ℕ) (ζ : StageField j) (h : Bits (summaryLength j 2))
    (σ : Bits (lagrangeWidth j)) (s : Finset (Fin (lagrangeWidth j))) :
    terminalValue j (terminalArguments j ζ h σ s) =
      stageProjection j (ζ * (lagrangeTower j).evalAnswerCoefficient s
        ((TwoBuild.binarySummaryLayout j).entries h σ)) := by
  simp only [terminalValue, terminalArguments, RamKit.stage_element_stage_word,
    Equiv.symm_apply_apply, maskSet_setMask]

/-- The terminal table uses the concrete tower at `j`. Its values and size are independent of
`n`, including the field and basis used to interpret each packed argument. -/
noncomputable def terminalTable (j : ℕ) : Bits (terminalTableSize j) :=
  fun i => terminalValue j ((terminalArgumentCode j).symm i)

/-- Read a terminal evaluation in four instructions once its numerical key is in register 0.
The table word is a fixed constant of the program. Register 1 is the result and 2 is scratch. -/
noncomputable def terminalFactorCode (j : ℕ) : Code Basis.standard 3 :=
  .seq (.op (.const 2 (RamKit.wordOfBits (terminalTable j)))) <|
  .seq (.op (Op.bin .shiftRight 1 2 0)) <|
  .seq (.op (.const 2 1))
       (.op (Op.bin .and 1 1 2))

theorem terminalFactorCode_exec {W j : ℕ} {x : Data 3} (hW : 0 < W)
    (hsize : terminalTableSize j ≤ W) (a : TerminalArguments j)
    (harg : x.regs 0 = (terminalArgumentCode j a).val) :
    ∃ y, Exec W (terminalFactorCode j) x y 4 ∧
      y.regs 1 = (terminalValue j a).val ∧ y.regs 0 = x.regs 0 ∧ y.mem = x.mem := by
  let table := RamKit.wordOfBits (terminalTable j)
  let index := terminalArgumentCode j a
  have htable : Fits W table := (RamKit.word_of_bits_lt _).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two hsize)
  have hshift : Fits W (table >>> index.val) := htable.of_le (Nat.shiftRight_le ..)
  have hone : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hbit : Fits W ((table >>> index.val) &&& 1) :=
    hone.of_le (by have := RamKit.word_bit_lt table index.val; unfold RamKit.wordBit at this; omega)
  have hval : RamKit.wordBit table index.val = (terminalValue j a).val := by
    have hi : (⟨index.val, index.isLt⟩ : Fin (terminalTableSize j)) = index := Fin.ext rfl
    rw [RamKit.word_bit_word_of_bits, dite_eq_left index.isLt, hi]
    change (terminalValue j ((terminalArgumentCode j).symm ((terminalArgumentCode j) a))).val = _
    rw [Equiv.symm_apply_apply]
  unfold terminalFactorCode
  change ∃ y, Exec W _ x y 4 ∧ _
  wram_exec [harg, htable, hshift, hone, hbit]
  unfold RamKit.wordBit at hval
  wram_simp [hval]
  exact hval

open Classical in
/-- Once the shared-letter check passes, the fixed terminal lookup returns exactly a bit of the
block-summary evaluation stored by the preprocessor. -/
theorem terminalValue_eq_evaluate {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels) (ν : Fin (truncationBlocks J jStar))
    (ζ : StageField jStar) (h : Bits (summaryLength jStar 2)) (σ : Bits (lagrangeWidth jStar))
    (hfun : ∀ x, T.data.functional p.1 ν x = stageProjection jStar (ζ * x))
    (hcons : wordConsistent ((T.labels.path p.1).terminalEmbedding ν) p.2 σ) :
    terminalValue jStar (terminalArguments jStar ζ h σ ((T.labels.path p.1).terminalAnswerSet ν)) =
      (TwoBuild.summaries T p ν).evaluate h σ := by
  rw [terminalValue_arguments]
  change _ = (Block.summaryFamily T.data (TwoBuild.binarySummaryLayout jStar) p ν).evaluate h σ
  simp [Block.summaryFamily, hcons, hfun]

end DesignPIR.Lib.TwoServers
