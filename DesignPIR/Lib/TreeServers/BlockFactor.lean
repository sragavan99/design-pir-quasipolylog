import DesignPIR.Lib.TreeServers.FixedLookup
import DesignPIR.Lib.RamKit.FieldOps
import DesignPIR.Lib.TreeBuild.Leaf
import DesignPIR.Lib.TreeBuild.Configuration
import DesignPIR.Lib.TwoBuild.Ranking
import DesignPIR.Lib.Block.Summary
import CslibFrontier.Computability.WordRAM.Call

/-! Evaluate the fixed terminal tower and apply the decoded path functional. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Finset

/-- The terminal answer set of the decoded path is represented by its position mask. -/
def terminalAnswerMask {jStar : ℕ} (a : Finset (Fin (lagrangeWidth jStar))) : ℕ :=
  wordOfBits (ind a)

theorem terminal_answer_mask_lt {jStar : ℕ} (a : Finset (Fin (lagrangeWidth jStar))) :
    terminalAnswerMask a < 2 ^ lagrangeWidth jStar := word_of_bits_lt _

private def answerOfMask (jStar mask : ℕ) : Finset (Fin (lagrangeWidth jStar)) :=
  univ.filter fun p => mask.testBit p

private theorem answer_of_mask_of_terminal_answer_mask {jStar : ℕ}
    (a : Finset (Fin (lagrangeWidth jStar))) :
    answerOfMask jStar (terminalAnswerMask a) = a := by
  ext p
  simp only [answerOfMask, mem_filter, mem_univ, true_and, terminalAnswerMask,
    test_bit_eq_decide_word_bit, word_bit_word_of_bits, dite_eq_left p.isLt, decide_eq_true_eq, ind]
  by_cases h : p ∈ a <;> simp [h, show (1 : F2).val = 1 from rfl]

/-- Width of the arguments used by the fixed terminal coefficient table. -/
def terminalFactorWidth (jStar q wordBits : ℕ) : ℕ :=
  summaryLength jStar q + wordBits + lagrangeWidth jStar

private def factorKey (μ wordBits mask h word : ℕ) : ℕ :=
  h + 2 ^ μ * (word + 2 ^ wordBits * mask)

private theorem factor_key_lt {μ wordBits mask h word w : ℕ} (ha : mask < 2 ^ w)
    (hh : h < 2 ^ μ) (hword : word < 2 ^ wordBits) :
    factorKey μ wordBits mask h word < 2 ^ (μ + wordBits + w) := by
  have hinner : word + 2 ^ wordBits * mask < 2 ^ wordBits * 2 ^ w := by
    have hs := Nat.mul_le_mul_left (2 ^ wordBits) (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at hs
    omega
  have hout := Nat.mul_le_mul_left (2 ^ μ) (Nat.succ_le_of_lt hinner)
  rw [Nat.mul_succ] at hout
  rw [factorKey, pow_add, pow_add, Nat.mul_assoc]
  omega

private noncomputable def terminalCoefficient {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) (key : ℕ) :
    StageField jStar :=
  let μ := summaryLength jStar (Fintype.card Alphabet)
  let h : Fin (2 ^ μ) := ⟨key % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let word : Fin (2 ^ wordBits) := ⟨key / 2 ^ μ % 2 ^ wordBits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  (lagrangeTower jStar).evalAnswerCoefficient
    (answerOfMask jStar (key / 2 ^ μ / 2 ^ wordBits))
    (layout.entries (TreeBuild.leafSummaryCode.symm h) (wordCode.symm word))

private theorem terminal_coefficient_eq {Alphabet : Type} [Fintype Alphabet] {jStar wordBits : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (a : Finset (Fin (lagrangeWidth jStar))) (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (lagrangeWidth jStar) → Alphabet) :
    terminalCoefficient layout wordCode
        (factorKey (summaryLength jStar (Fintype.card Alphabet)) wordBits
          (terminalAnswerMask a) (TreeBuild.leafSummaryCode h).val (wordCode word).val) =
      (lagrangeTower jStar).evalAnswerCoefficient a (layout.entries h word) := by
  let μ := summaryLength jStar (Fintype.card Alphabet)
  let x := (TreeBuild.leafSummaryCode h).val
  let y := (wordCode word).val
  let z := terminalAnswerMask a
  have hxs : x + 2 ^ μ * (y + 2 ^ wordBits * z) = factorKey μ wordBits z x y := rfl
  have hx : factorKey μ wordBits z x y % 2 ^ μ = x := by
    rw [← hxs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (TreeBuild.leafSummaryCode h).isLt]
  have hd : factorKey μ wordBits z x y / 2 ^ μ = y + 2 ^ wordBits * z := by
    rw [← hxs, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (TreeBuild.leafSummaryCode h).isLt, Nat.zero_add]
  have hy : factorKey μ wordBits z x y / 2 ^ μ % 2 ^ wordBits = y := by
    rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordCode word).isLt]
  have hz : factorKey μ wordBits z x y / 2 ^ μ / 2 ^ wordBits = z := by
    rw [hd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (wordCode word).isLt, Nat.zero_add]
  have heqH :
      (⟨factorKey μ wordBits z x y % 2 ^ μ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ μ)) =
      TreeBuild.leafSummaryCode h := Fin.ext hx
  have heqWord :
      (⟨factorKey μ wordBits z x y / 2 ^ μ % 2 ^ wordBits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
        Fin (2 ^ wordBits)) = wordCode word := Fin.ext hy
  unfold terminalCoefficient
  dsimp only
  change (lagrangeTower jStar).evalAnswerCoefficient
    (answerOfMask jStar (factorKey μ wordBits z x y / 2 ^ μ / 2 ^ wordBits))
    (layout.entries (TreeBuild.leafSummaryCode.symm _) (wordCode.symm _)) = _
  rw [hz, answer_of_mask_of_terminal_answer_mask, heqH, heqWord, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

private def factorKeyCode (μ wordBits : ℕ) : Code Basis.standard 14 :=
  .seq (.op (.const 7 (2 ^ wordBits))) <|
  .seq (.op (.bin .mul 6 7 0)) <|
  .seq (.op (.bin .add 6 2 6)) <|
  .seq (.op (.const 7 (2 ^ μ))) <|
  .seq (.op (.bin .mul 6 7 6)) <|
  .op (.bin .add 6 1 6)

private def factorMulBank : Fin 9 → Fin 14 := ![3, 5, 6, 7, 8, 9, 10, 11, 12]

private noncomputable def factorMultiplyCode (jStar : ℕ) : Code Basis.standard 14 :=
  .seq (.op (.const 6 (stageModulus jStar))) <|
  .seq (.op (.const 7 (stageFieldDegree jStar))) <|
  .seq (fieldMulCode.rename factorMulBank) <|
  .seq (.op (.const 6 1)) <|
  .op (.bin .and 5 8 6)

private noncomputable def compatibleFactorCode {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 14 :=
  .seq (factorKeyCode (summaryLength jStar (Fintype.card Alphabet)) wordBits) <|
  .seq (fixedLookupCode 6 7 5 (stageWord jStar ∘ terminalCoefficient layout wordCode)
    (terminalFactorWidth jStar (Fintype.card Alphabet) wordBits)) <|
  factorMultiplyCode jStar

/-- Assemble the fixed terminal coefficient and apply the incoming scalar functional.
Slots 0–4 are the answer-set mask, summary, block word, scalar and consistency flag.
The output is the factor bit in slot 5. -/
noncomputable def terminalFactorCode {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 14 :=
  .seq (.op (.const 13 0))
    (.branch (.eq 4 13) (.op (.copy 5 13)) (compatibleFactorCode layout wordCode))

/-- A factor evaluation uses registers only. -/
theorem terminalFactorCode_regOnly {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    IsRegOnlyCode (terminalFactorCode layout wordCode) := by
  unfold terminalFactorCode compatibleFactorCode
  refine ⟨trivial, trivial, ?_, fixedLookupCode_regOnly .., ?_⟩
  · repeat' constructor
  · repeat' constructor

private theorem factor_key_code_exec {W μ wordBits w mask h word : ℕ} {x : Data 14}
    (ha : x.regs 0 = mask) (hh : x.regs 1 = h) (hword : x.regs 2 = word)
    (ham : mask < 2 ^ w) (hhs : h < 2 ^ μ) (hws : word < 2 ^ wordBits)
    (hfit : Fits W (2 ^ (μ + wordBits + w))) :
    ∃ y, Exec W (factorKeyCode μ wordBits) x y 6 ∧
      y.regs 6 = factorKey μ wordBits mask h word ∧ y.regs 3 = x.regs 3 ∧ y.mem = x.mem := by
  let K := factorKey μ wordBits mask h word
  let B := 2 ^ wordBits
  let H := 2 ^ μ
  have hpos : 1 ≤ H := Nat.one_le_two_pow
  have hk : Fits W K := hfit.of_le (factor_key_lt ham hhs hws).le
  have hf (v : ℕ) (hv : v ≤ K) : Fits W v := hk.of_le hv
  have hfB : Fits W B := hfit.of_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hfH : Fits W H := hfit.of_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : word + B * mask ≤ H * (word + B * mask) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (word + B * mask) hpos
  have hQ : word + B * mask ≤ K := hd.trans (Nat.le_add_left _ _)
  have hf₁ : Fits W (B * mask) := hf _ ((Nat.le_add_left _ _).trans hQ)
  have hf₂ : Fits W (word + B * mask) := hf _ hQ
  have hf₃ : Fits W (H * (word + B * mask)) := hf _ (Nat.le_add_left _ _)
  unfold factorKeyCode
  change Fits W (2 ^ wordBits) at hfB
  change Fits W (2 ^ μ) at hfH
  dsimp only [B, H] at hf₁ hf₂ hf₃
  wram_exec (disch := assumption) [ha, hh, hword]
  wram_simp [factorKey]

/-- Time for one factor entry after its block code, consistency and scalar are available. -/
def terminalFactorTime (jStar q wordBits : ℕ) : ℕ :=
  3 * terminalFactorWidth jStar q wordBits + 11 * stageFieldDegree jStar + 20

private theorem factor_multiply_code_exec {W jStar : ℕ} {x : Data 14}
    (hW : stageFieldDegree jStar < W) (ζ c : StageField jStar)
    (hζ : x.regs 3 = stageWord jStar ζ) (hc : x.regs 5 = stageWord jStar c) :
    ∃ y, ExecWithin W (factorMultiplyCode jStar) x y (11 * stageFieldDegree jStar + 10) ∧
      y.regs 5 = (stageProjection jStar (ζ * c)).val ∧ y.mem = x.mem := by
  have hmod : Fits W (stageModulus jStar) :=
    (galois_modulus_lt _).trans_le (Nat.pow_le_pow_right two_pos hW)
  have hdegree : Fits W (stageFieldDegree jStar) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hW.le)
  have hOne : Fits W 1 := fits_one (by omega)
  let a := x.set 6 (stageModulus jStar)
  let b := a.set 7 (stageFieldDegree jStar)
  have ha : ExecWithin W (.op (.const 6 (stageModulus jStar)) : Code Basis.standard 14) x a 1 :=
    ExecWithin.const hmod
  have hb : ExecWithin W (.op (.const 7 (stageFieldDegree jStar)) : Code Basis.standard 14) a b 1 :=
    ExecWithin.const hdegree
  have hf : Function.Injective factorMulBank := by decide
  have hcall :
      ∃ y, ExecWithin W fieldMulCode (b.comap factorMulBank) y (11 * stageFieldDegree jStar + 6) ∧
        y.regs 4 = stageWord jStar (ζ * c) ∧ y.mem = b.mem := by
    obtain ⟨y, he, hy, _, _, hm⟩ := stage_word_mul_code_exec_within jStar (x := b.comap factorMulBank) hW ζ c
      (by change b.regs 3 = _; wram_simp [b, a, hζ]) (by change b.regs 5 = _; wram_simp [b, a, hc])
      (by change b.regs 6 = _; wram_simp [b, a]) (by change b.regs 7 = _; wram_simp [b, a])
    exact ⟨y, he, hy, hm⟩
  obtain ⟨u, hu, ⟨hu8, hum⟩, _⟩ := ExecWithin.rename_post hf hcall
  change u.regs 8 = _ at hu8
  have hbit : Fits W (stageWord jStar (ζ * c) &&& 1) := by
    change Fits W (wordBit (stageWord jStar (ζ * c)) 0)
    rw [← stage_projection_val_eq_low_bit]
    exact (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ W))
  obtain ⟨y, hy, hy5, hym⟩ :
      ∃ y, Exec W (.seq (.op (.const 6 1)) (.op (.bin .and 5 8 6))) u y 2 ∧
        y.regs 5 = (stageProjection jStar (ζ * c)).val ∧ y.mem = u.mem := by
    wram_exec (disch := assumption) [hu8]
    wram_simp [hu8, stage_projection_val_eq_low_bit, wordBit, Nat.shiftRight_zero]
  refine ⟨y, (ha.seq (hb.seq (hu.seq hy.within))).mono (by omega), hy5, hym.trans hum⟩

/-- Correctness for any fixed terminal layout. The scalar represents the decoded
functional, and the consistency test precedes evaluation on the supplied word. -/
theorem terminal_factor_code_exec {Alphabet : Type} [Fintype Alphabet]
    {W jStar wordBits : ℕ} {x : Data 14} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (a : Finset (Fin (lagrangeWidth jStar))) (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (lagrangeWidth jStar) → Alphabet) (ζ : StageField jStar) (agree : Bool)
    (hW : stageFieldDegree jStar < W)
    (hfit : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits))
    (ha : x.regs 0 = terminalAnswerMask a) (hh : x.regs 1 = (TreeBuild.leafSummaryCode h).val)
    (hw : x.regs 2 = (wordCode word).val) (hζ : x.regs 3 = stageWord jStar ζ)
    (hag : x.regs 4 = agree.toNat) :
    ∃ y, ExecWithin W (terminalFactorCode layout wordCode) x y
        (terminalFactorTime jStar (Fintype.card Alphabet) wordBits) ∧
      y.regs 5 = (if agree then stageProjection jStar
        (ζ * (lagrangeTower jStar).evalAnswerCoefficient a (layout.entries h word)) else 0).val ∧
      y.mem = x.mem := by
  let b := x.set 13 0
  have hb : ExecWithin W (.op (.const 13 0) : Code Basis.standard 14) x b 1 :=
    ExecWithin.const (fits_zero W)
  have hb13 : b.regs 13 = 0 := by wram_simp [b]
  have hb4 : b.regs 4 = agree.toNat := by wram_simp [b, hag]
  cases agree with
  | false =>
    have hcond : (Cond.eq 4 13).Holds b := by simp [Cond.holds_eq, hb4, hb13]
    have ho : ExecWithin W (.op (.copy 5 13) : Code Basis.standard 14) b (b.set 5 0) 1 := by
      rw [← hb13]
      exact ExecWithin.copy
    exact ⟨b.set 5 0, (hb.seq (ho.branch_pos hcond)).mono (by unfold terminalFactorTime; omega),
      by simp [Data.set], rfl⟩
  | true =>
    let μ := summaryLength jStar (Fintype.card Alphabet)
    let K := factorKey μ wordBits (terminalAnswerMask a) (TreeBuild.leafSummaryCode h).val
      (wordCode word).val
    let V := terminalCoefficient layout wordCode K
    have hcond : ¬ (Cond.eq 4 13).Holds b := by simp [Cond.holds_eq, hb4, hb13]
    have hk : K < 2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits :=
      factor_key_lt (terminal_answer_mask_lt a) (TreeBuild.leafSummaryCode h).isLt (wordCode word).isLt
    obtain ⟨s, hs, hs6, hs3, hsm⟩ := factor_key_code_exec (x := b)
      (by wram_simp [b, ha]) (by wram_simp [b, hh]) (by wram_simp [b, hw])
      (terminal_answer_mask_lt a) (TreeBuild.leafSummaryCode h).isLt (wordCode word).isLt hfit
    have hfitV : Fits W (stageWord jStar V) :=
      (stage_word_lt jStar V).trans_le (Nat.pow_le_pow_right two_pos hW.le)
    obtain ⟨u, hu, hu5, hum⟩ := fixed_lookup_code_execBounded (L := 0)
      (key := 6) (scratch := 7) (result := 5) (by decide)
      (stageWord jStar ∘ terminalCoefficient layout wordCode) _ hs6 hk hfit hfitV
    have hu3 : u.regs 3 = stageWord jStar ζ := by
      rw [hu.regs_eq (fixedLookupCode_preserves (by decide) (by decide) ..), hs3]
      wram_simp [b, hζ]
    obtain ⟨y, hy, hy5, hym⟩ := factor_multiply_code_exec hW ζ V hu3 hu5
    have hc : V = (lagrangeTower jStar).evalAnswerCoefficient a (layout.entries h word) :=
      terminal_coefficient_eq layout wordCode a h word
    refine ⟨y, ?_, ?_, hym.trans (hum.trans hsm)⟩
    · unfold terminalFactorCode compatibleFactorCode terminalFactorTime
      exact (hb.seq ((hs.within.seq (hu.toExecWithin.seq hy)).branch_neg hcond)).mono (by omega)
    · simpa [hc] using hy5

/-- The fixed evaluator computes one entry of the concrete block factor table. -/
theorem terminal_factor_code_exec_eval {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W j jStar wordBits : ℕ} {x : Data 14} {labels : TruncationLabels j jStar}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (lagrangeWidth jStar) → Alphabet) (ζ : StageField jStar) (agree : Bool)
    (hfun : ∀ c, data.functional p.1 ν c = stageProjection jStar (ζ * c))
    (hagree : agree = true ↔ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 word)
    (hW : stageFieldDegree jStar < W)
    (hfit : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits))
    (ha : x.regs 0 = terminalAnswerMask ((labels.path p.1).terminalAnswerSet ν))
    (hh : x.regs 1 = (TreeBuild.leafSummaryCode h).val)
    (hw : x.regs 2 = (wordCode word).val) (hζ : x.regs 3 = stageWord jStar ζ)
    (hag : x.regs 4 = agree.toNat) :
    ∃ y, ExecWithin W (terminalFactorCode layout wordCode) x y
        (terminalFactorTime jStar (Fintype.card Alphabet) wordBits) ∧
      y.regs 5 = ((Block.summaryFamily data layout p ν).evaluate h word).val ∧ y.mem = x.mem := by
  classical
  obtain ⟨y, he, hy, hm⟩ := terminal_factor_code_exec layout wordCode
    ((labels.path p.1).terminalAnswerSet ν) h word ζ agree hW hfit ha hh hw hζ hag
  refine ⟨y, he, ?_, hm⟩
  change y.regs 5 = (if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 word then
    data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
      ((labels.path p.1).terminalAnswerSet ν) (layout.entries h word)) else 0).val
  rw [hfun, ← hagree]
  by_cases ht : agree = true <;> simpa [ht] using hy

/-- The factor evaluator can run below any memory frontier. -/
theorem terminal_factor_code_exec_evalBounded {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W L j jStar wordBits : ℕ} {x : Data 14} {labels : TruncationLabels j jStar}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (lagrangeWidth jStar) → Alphabet) (ζ : StageField jStar) (agree : Bool)
    (hfun : ∀ c, data.functional p.1 ν c = stageProjection jStar (ζ * c))
    (hagree : agree = true ↔ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 word)
    (hW : stageFieldDegree jStar < W)
    (hfit : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits))
    (ha : x.regs 0 = terminalAnswerMask ((labels.path p.1).terminalAnswerSet ν))
    (hh : x.regs 1 = (TreeBuild.leafSummaryCode h).val)
    (hw : x.regs 2 = (wordCode word).val) (hζ : x.regs 3 = stageWord jStar ζ)
    (hag : x.regs 4 = agree.toNat) :
    ∃ y, ExecBounded W L (terminalFactorCode layout wordCode) x y
        (terminalFactorTime jStar (Fintype.card Alphabet) wordBits) ∧
      y.regs 5 = ((Block.summaryFamily data layout p ν).evaluate h word).val ∧ y.mem = x.mem := by
  obtain ⟨y, he, hy, hm⟩ := terminal_factor_code_exec_eval data layout wordCode
    p ν h word ζ agree hfun hagree hW hfit ha hh hw hζ hag
  exact ⟨y, ExecBounded.of_execWithin_regOnly (terminalFactorCode_regOnly ..) he, hy, hm⟩

private theorem decoded_child_letter_eq {A B : Type} {jStar m : ℕ}
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m))
    (k : Fin (2 ^ (m * lagrangeWidth jStar))) (i : Fin (lagrangeWidth jStar)) :
    a ((TreeBuild.childLetterCoord a).symm k i) = b ((TreeBuild.childLetterCoord b).symm k i) := by
  let x := (TreeBuild.childLetterCoord a).symm k
  let y := fun i => b.symm (a (x i))
  have hy : TreeBuild.childLetterCoord b y = k := by
    apply Fin.ext
    rw [← (TreeBuild.childLetterCoord a).apply_symm_apply k, TreeBuild.childLetterCoord_val,
      TreeBuild.childLetterCoord_val]
    simp only [x, y, Equiv.apply_symm_apply]
  have he := congrFun ((TreeBuild.childLetterCoord b).injective
    (hy.trans ((TreeBuild.childLetterCoord b).apply_symm_apply k).symm)) i
  rw [← he]
  exact (b.apply_symm_apply _).symm

private theorem canonical_summary_slot_relabel {A B : Type} [Fintype A] [Fintype B] {m j : ℕ}
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m))
    (ha : Fintype.card A = 2 ^ m) (hb : Fintype.card B = 2 ^ m)
    (u : lagrangeQueryDictionary j) (x : u.val → A) (y : u.val → B)
    (hxy : ∀ i, a (x i) = b (y i)) (i : Fin (stageFieldDegree j)) :
    (TwoBuild.summaryLayout j (a.trans (finCongr ha.symm)) (ha.symm ▸ Nat.one_le_two_pow)
      (⟨u, x⟩, i)).val =
    (TwoBuild.summaryLayout j (b.trans (finCongr hb.symm)) (hb.symm ▸ Nat.one_le_two_pow)
      (⟨u, y⟩, i)).val := by
  simp only [TwoBuild.summaryLayout_val, TwoBuild.tableCoord_val_eq_sum, TwoBuild.wordCode_val,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, ha, hb, hxy]

private theorem canonical_factor_coefficient_relabel {A B : Type} [Fintype A] [Fintype B] {m j : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m)) (key : ℕ) :
    terminalCoefficient ((TreeBuild.configuration tower trunc hj).summaryLayout a)
      (TreeBuild.childLetterCoord a) key =
    terminalCoefficient ((TreeBuild.configuration tower trunc hj).summaryLayout b)
      (TreeBuild.childLetterCoord b) key := by
  let cfg := TreeBuild.configuration tower trunc hj
  have ha : Fintype.card A = 2 ^ m := (Fintype.card_congr a).trans (Fintype.card_fin _)
  have hb : Fintype.card B = 2 ^ m := (Fintype.card_congr b).trans (Fintype.card_fin _)
  let μA := summaryLength j (Fintype.card A)
  let μB := summaryLength j (Fintype.card B)
  have hμ : μA = μB := congrArg (summaryLength j) (ha.trans hb.symm)
  let pA : Fin (2 ^ μA) := ⟨key % 2 ^ μA, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let pB : Fin (2 ^ μB) := ⟨key % 2 ^ μB, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let wA : Fin (2 ^ (m * lagrangeWidth j)) :=
    ⟨key / 2 ^ μA % 2 ^ (m * lagrangeWidth j), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let wB : Fin (2 ^ (m * lagrangeWidth j)) :=
    ⟨key / 2 ^ μB % 2 ^ (m * lagrangeWidth j), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hw : wA = wB := Fin.ext (by simp only [wA, wB, hμ])
  let eA := (cfg.summaryLayout a).entries (TreeBuild.leafSummaryCode.symm pA)
    ((TreeBuild.childLetterCoord a).symm wA)
  let eB := (cfg.summaryLayout b).entries (TreeBuild.leafSummaryCode.symm pB)
    ((TreeBuild.childLetterCoord b).symm wB)
  have hEntries : eA = eB := by
    funext u
    unfold eA eB BlockSummaryLayout.entries
    split_ifs with hu
    · unfold BlockSummaryLayout.read
      congr 1
      funext i
      have hslot := canonical_summary_slot_relabel a b ha hb ⟨u, hu⟩
        (fun r => (TreeBuild.childLetterCoord a).symm wA r)
        (fun r => (TreeBuild.childLetterCoord b).symm wB r)
        (fun r => by rw [hw]; exact decoded_child_letter_eq a b wB r) i
      have hslot' : ((cfg.summaryLayout a) (⟨⟨u, hu⟩,
          fun r => (TreeBuild.childLetterCoord a).symm wA r⟩, i)).val =
        ((cfg.summaryLayout b) (⟨⟨u, hu⟩,
          fun r => (TreeBuild.childLetterCoord b).symm wB r⟩, i)).val := hslot
      change TreeBuild.leafSummaryCode.symm pA _ = TreeBuild.leafSummaryCode.symm pB _
      apply ZMod.val_injective 2
      change pA.val / 2 ^ _ % 2 = pB.val / 2 ^ _ % 2
      simp only [Equiv.refl_apply]
      rw [hslot', show pA.val = pB.val by simp only [pA, pB, hμ]]
    · rfl
  change (lagrangeTower j).evalAnswerCoefficient (answerOfMask j (key / 2 ^ μA / 2 ^ (m * lagrangeWidth j))) eA =
    (lagrangeTower j).evalAnswerCoefficient (answerOfMask j (key / 2 ^ μB / 2 ^ (m * lagrangeWidth j))) eB
  rw [hμ, hEntries]

/-- The fixed terminal lookup depends on the alphabet code width. Relabeling symbols by their
canonical codes preserves every compiled instruction. -/
theorem terminalFactorCode_relabel {A B : Type} [Fintype A] [Fintype B] {j m : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m)) :
    terminalFactorCode ((TreeBuild.configuration tower trunc hj).summaryLayout a) (TreeBuild.childLetterCoord a) =
    terminalFactorCode ((TreeBuild.configuration tower trunc hj).summaryLayout b) (TreeBuild.childLetterCoord b) := by
  have ha : Fintype.card A = 2 ^ m := (Fintype.card_congr a).trans (Fintype.card_fin _)
  have hb : Fintype.card B = 2 ^ m := (Fintype.card_congr b).trans (Fintype.card_fin _)
  have h : Fintype.card A = Fintype.card B := ha.trans hb.symm
  have hcoef : terminalCoefficient ((TreeBuild.configuration tower trunc hj).summaryLayout a) (TreeBuild.childLetterCoord a) =
      terminalCoefficient ((TreeBuild.configuration tower trunc hj).summaryLayout b) (TreeBuild.childLetterCoord b) :=
    funext (canonical_factor_coefficient_relabel tower trunc hj a b)
  unfold terminalFactorCode compatibleFactorCode
  rw [hcoef, h]

end DesignPIR.Lib.TreeServers
