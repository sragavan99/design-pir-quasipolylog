import DesignPIR.Lib.TreeServers.BlockFactor
import DesignPIR.Lib.TreeServers.RecordEncoding
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Multiply the factors of one compatible record using the decoded terminal tables. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild RamKit Finset

private def terminalFactorBank : Fin 14 → Fin 27 := Fin.castAdd 13

private def productSetupCode (μ wordBits : ℕ) : Code Basis.standard 27 :=
  .seq (.op (.const 19 0)) <|
  .seq (.op (.const 20 1)) <|
  .seq (.op (.const 21 1)) <|
  .seq (.op (.const 22 μ)) <|
  .seq (.op (.const 23 wordBits)) <|
  .seq (.op (.bin .shiftLeft 24 21 22)) <|
  .seq (.op (.bin .sub 24 24 21)) <|
  .seq (.op (.bin .shiftLeft 25 21 23)) <|
       (.op (.bin .sub 25 25 21))

private def productExtractCode : Code Basis.standard 27 :=
  .seq (.op (.bin .mul 26 22 19)) <|
  .seq (.op (.bin .shiftRight 1 17 26)) <|
  .seq (.op (.bin .and 1 1 24)) <|
  .seq (.op (.bin .mul 26 23 19)) <|
  .seq (.op (.bin .shiftRight 2 18 26)) <|
  .seq (.op (.bin .and 2 2 25)) <|
       (.op (.copy 4 21))

private def loadAtOffsetCode (dst base : Fin 27) : Code Basis.standard 27 :=
  .seq (.op (.bin .add 26 base 19)) (.op (.load dst 26))

private def productAccumCode : Code Basis.standard 27 :=
  .seq (.op (.bin .mul 20 20 5)) (.op (.bin .add 19 19 21))

private noncomputable def productBody {Alphabet : Type} [Fintype Alphabet] {jStar wordBits : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 27 :=
  .seq productExtractCode <|
  .seq (loadAtOffsetCode 0 15) <|
  .seq (loadAtOffsetCode 3 16) <|
  .seq ((terminalFactorCode layout wordCode).rename terminalFactorBank) productAccumCode

/-- Product of the block evaluations for a record already known to match its shared word.
Inputs 14–18 hold terminal count, answer-mask base, scalar base, packed summaries and
packed terminal words. The product bit is returned in register 20. -/
noncomputable def terminalBlockProductCode {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 27 :=
  .seq (productSetupCode (summaryLength jStar (Fintype.card Alphabet)) wordBits)
    (.loop (.lt 19 14) (productBody layout wordCode))

/-- The terminal product uses code determined by the alphabet width and the cutoff. -/
theorem terminalBlockProductCode_relabel {A B : Type} [Fintype A] [Fintype B] {j m : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m)) :
    terminalBlockProductCode ((configuration tower trunc hj).summaryLayout a) (childLetterCoord a) =
    terminalBlockProductCode ((configuration tower trunc hj).summaryLayout b) (childLetterCoord b) := by
  have h : Fintype.card A = Fintype.card B := Fintype.card_congr (a.trans b.symm)
  unfold terminalBlockProductCode productBody
  rw [h, terminalFactorCode_relabel tower trunc hj a b]

/-- The prepared rows and fitting bounds for one record's product. -/
structure BlockProductCall {Alphabet : Type} [Fintype Alphabet] {j jStar wordBits : ℕ}
    {labels : TruncationLabels j jStar} (W L : ℕ)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar) (x : Data 27) : Prop where
  count_reg : x.regs 14 = truncationBlocks j jStar
  summary_reg : x.regs 17 = (recordCode leafSummaryCode h).val
  word_reg : x.regs 18 = (recordCode wordCode word).val
  answer_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 15 + ν.val) =
    terminalAnswerMask ((labels.path p.1).terminalAnswerSet ν)
  scalar_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 16 + ν.val) = stageWord jStar (ζ ν)
  answer_end : x.regs 15 + truncationBlocks j jStar ≤ L
  scalar_end : x.regs 16 + truncationBlocks j jStar ≤ L
  answer_fit : Fits W (x.regs 15 + truncationBlocks j jStar)
  scalar_fit : Fits W (x.regs 16 + truncationBlocks j jStar)
  summary_width : summaryLength jStar (Fintype.card Alphabet) * truncationBlocks j jStar ≤ W
  terminal_width : wordBits * truncationBlocks j jStar ≤ W
  stage_width : stageFieldDegree jStar < W
  coefficient_fit : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits)

private def productPrefix {d : ℕ} (f : Fin d → F2) (i : ℕ) : F2 :=
  ∏ ν ∈ range i, if hv : ν < d then f ⟨ν, hv⟩ else 1

private theorem product_prefix_succ {d : ℕ} (f : Fin d → F2) (i : Fin d) :
    productPrefix f (i.val + 1) = productPrefix f i.val * f i := by
  simp only [productPrefix, prod_range_succ, dite_eq_left i.isLt]

private theorem product_prefix_all {d : ℕ} (f : Fin d → F2) :
    productPrefix f d = ∏ ν, f ν := by
  rw [productPrefix, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl (fun i _ => dite_eq_left i.isLt)

private theorem product_setup_exec {W L μ wordBits : ℕ} {x : Data 27}
    (hμ : Fits W (2 ^ μ)) (hwordBits : Fits W (2 ^ wordBits)) :
    ∃ y, ExecBounded W L (productSetupCode μ wordBits) x y 9 ∧
      y.regs 19 = 0 ∧ y.regs 20 = 1 ∧ y.regs 21 = 1 ∧ y.regs 22 = μ ∧
      y.regs 23 = wordBits ∧ y.regs 24 = 2 ^ μ - 1 ∧ y.regs 25 = 2 ^ wordBits - 1 ∧ y.mem = x.mem := by
  have hzero := fits_zero W
  have hone := hμ.of_le Nat.one_le_two_pow
  have hμ' := hμ.of_le (Nat.lt_two_pow_self (n := μ)).le
  have hwordBits' := hwordBits.of_le (Nat.lt_two_pow_self (n := wordBits)).le
  have hmask₁ := hμ.of_le (Nat.sub_le (2 ^ μ) 1)
  have hmask₂ := hwordBits.of_le (Nat.sub_le (2 ^ wordBits) 1)
  obtain ⟨y, he, hpost⟩ : ∃ y, Exec W (productSetupCode μ wordBits) x y 9 ∧
      y.regs 19 = 0 ∧ y.regs 20 = 1 ∧ y.regs 21 = 1 ∧ y.regs 22 = μ ∧
      y.regs 23 = wordBits ∧ y.regs 24 = 2 ^ μ - 1 ∧ y.regs 25 = 2 ^ wordBits - 1 ∧ y.mem = x.mem := by
    unfold productSetupCode
    wram_exec (disch := assumption) [Nat.shiftLeft_eq, one_mul]
    wram_simp [Nat.shiftLeft_eq, one_mul]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by repeat' constructor) he.within, hpost⟩

private theorem load_at_offset_exec {W L i addr : ℕ} {x : Data 27} {dst base : Fin 27}
    (hindex : x.regs 19 = i) (hbase : x.regs base = addr)
    (hfit : Fits W (addr + i)) (hbelow : addr + i < L) :
    ∃ y, ExecBounded W L (loadAtOffsetCode dst base) x y 2 ∧
      y.regs dst = x.mem (addr + i) ∧ y.mem = x.mem := by
  have he : BinOp.add.eval (x.regs base) (x.regs 19) = addr + i := by rw [hbase, hindex]; rfl
  let a := x.set 26 (addr + i)
  have ha : ExecBounded W L (.op (.bin .add 26 base 19)) x a 1 := by
    change ExecBounded W L _ x (x.set 26 (addr + i)) 1
    rw [← he] at hfit ⊢
    exact ExecBounded.bin hfit
  let y := a.set dst (x.mem (addr + i))
  have hb : ExecBounded W L (.op (.load dst 26) : Code Basis.standard 27) a y 1 := by
    simpa [y, a, Data.set] using
      (ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := a) (d := dst) (a := 26)
        (by simpa [a, Data.set] using hbelow))
  exact ⟨y, ha.seq hb, by simp [y, Data.set], rfl⟩

private theorem product_extract_exec {W L μ wordBits hWord wWord index : ℕ} {x : Data 27}
    (h₁ : x.regs 17 = hWord) (h₂ : x.regs 18 = wWord) (hi : x.regs 19 = index)
    (hone : x.regs 21 = 1) (hμ : x.regs 22 = μ) (hw : x.regs 23 = wordBits)
    (hmask₁ : x.regs 24 = 2 ^ μ - 1) (hmask₂ : x.regs 25 = 2 ^ wordBits - 1)
    (hhFit : Fits W hWord) (hwFit : Fits W wWord)
    (hExp₁ : μ * index ≤ W) (hExp₂ : wordBits * index ≤ W)
    (hPow₁ : Fits W (2 ^ μ)) (hPow₂ : Fits W (2 ^ wordBits)) :
    ∃ y, ExecBounded W L productExtractCode x y 7 ∧
      y.regs 1 = recordDigit hWord μ index ∧ y.regs 2 = recordDigit wWord wordBits index ∧
      y.regs 4 = 1 ∧ y.mem = x.mem := by
  have hv : Fits W W := Nat.lt_two_pow_self
  have hMul₁ := hv.of_le hExp₁
  have hMul₂ := hv.of_le hExp₂
  have hShift₁ := hhFit.of_le (Nat.shiftRight_le hWord (μ * index))
  have hShift₂ := hwFit.of_le (Nat.shiftRight_le wWord (wordBits * index))
  have hField₁ : Fits W (recordDigit hWord μ index) := (record_digit_lt ..).trans hPow₁
  have hField₂ : Fits W (recordDigit wWord wordBits index) := (record_digit_lt ..).trans hPow₂
  unfold recordDigit at hField₁ hField₂
  obtain ⟨y, he, hpost⟩ : ∃ y, Exec W productExtractCode x y 7 ∧
      y.regs 1 = recordDigit hWord μ index ∧ y.regs 2 = recordDigit wWord wordBits index ∧
      y.regs 4 = 1 ∧ y.mem = x.mem := by
    unfold productExtractCode
    wram_exec (disch := assumption) [h₁, h₂, hi, hone, hμ, hw, hmask₁, hmask₂]
    wram_simp [h₁, h₂, hi, hone, hμ, hw, hmask₁, hmask₂, recordDigit]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) he.within, hpost⟩

/-- Time to multiply the prepared factors, including initialization and the last loop test. -/
def terminalBlockProductTime (jStar q wordBits d : ℕ) : ℕ :=
  d * (terminalFactorTime jStar q wordBits + 15) + 11

private structure ProductState (μ wordBits count hWord wWord : ℕ) (factor : Fin count → F2)
    (origin : Data 27) (i : ℕ) (x : Data 27) : Prop where
  count_reg : x.regs 14 = count
  answer_reg : x.regs 15 = origin.regs 15
  scalar_reg : x.regs 16 = origin.regs 16
  summary_reg : x.regs 17 = hWord
  word_reg : x.regs 18 = wWord
  index_reg : x.regs 19 = i
  product_reg : x.regs 20 = (productPrefix factor i).val
  one_reg : x.regs 21 = 1
  summaryWidth_reg : x.regs 22 = μ
  wordBits_reg : x.regs 23 = wordBits
  summaryMask_reg : x.regs 24 = 2 ^ μ - 1
  wordMask_reg : x.regs 25 = 2 ^ wordBits - 1
  memory : x.mem = origin.mem

private theorem mul_bit_value : ∀ a b : F2, (a * b).val = a.val * b.val := by decide

private theorem product_accum_exec {W L d : ℕ} {x : Data 27} (f : Fin d → F2) (i : Fin d)
    (hi : x.regs 19 = i.val) (hprod : x.regs 20 = (productPrefix f i.val).val)
    (hone : x.regs 21 = 1) (hfactor : x.regs 5 = (f i).val)
    (hW : 0 < W) (hfit : Fits W d) :
    ∃ y, ExecBounded W L productAccumCode x y 2 ∧
      y.regs 19 = i.val + 1 ∧ y.regs 20 = (productPrefix f (i.val + 1)).val ∧ y.mem = x.mem := by
  have hf : Fits W (i.val + 1) := hfit.of_le i.isLt
  have hf' : Fits W ((productPrefix f i.val).val * (f i).val) := by
    rw [← mul_bit_value]
    exact (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right two_pos hW)
  obtain ⟨y, he, hdata⟩ : ∃ y, Exec W productAccumCode x y 2 ∧
      y.regs 19 = i.val + 1 ∧ y.regs 20 = (productPrefix f (i.val + 1)).val ∧ y.mem = x.mem := by
    unfold productAccumCode
    wram_exec (disch := assumption) [hi, hprod, hone, hfactor]
    wram_simp [hi, hprod, hfactor, product_prefix_succ, mul_bit_value]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) he.within, hdata⟩

private theorem product_body_exec {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W L j jStar wordBits : ℕ} {labels : TruncationLabels j jStar} {origin x : Data 27}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (call : BlockProductCall W L wordCode p h word ζ origin)
    (hfun : ∀ ν c, data.functional p.1 ν c = stageProjection jStar (ζ ν * c))
    (hagree : ∀ ν, wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 (word ν))
    (i : Fin (truncationBlocks j jStar))
    (f : Fin (truncationBlocks j jStar) → F2)
    (hf : ∀ ν, f ν = (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν))
    (hx : ProductState (summaryLength jStar (Fintype.card Alphabet)) wordBits (truncationBlocks j jStar)
      (recordCode leafSummaryCode h).val (recordCode wordCode word).val f origin i.val x) :
    ∃ y, ExecBounded W L (productBody layout wordCode) x y
        (terminalFactorTime jStar (Fintype.card Alphabet) wordBits + 13) ∧
      ProductState (summaryLength jStar (Fintype.card Alphabet)) wordBits (truncationBlocks j jStar)
        (recordCode leafSummaryCode h).val (recordCode wordCode word).val f origin (i.val + 1) y := by
  let μ := summaryLength jStar (Fintype.card Alphabet)
  let d := truncationBlocks j jStar
  have hW : 0 < W := Nat.zero_lt_of_lt call.stage_width
  have hcount : Fits W d := call.answer_fit.of_le (Nat.le_add_left ..)
  have hμ : Fits W (2 ^ μ) := call.coefficient_fit.of_le
    (Nat.pow_le_pow_right two_pos (by unfold terminalFactorWidth; dsimp [μ]; omega))
  have hwordBits : Fits W (2 ^ wordBits) := call.coefficient_fit.of_le
    (Nat.pow_le_pow_right two_pos (by unfold terminalFactorWidth; omega))
  have h₁ : Fits W ((recordCode leafSummaryCode h).val) :=
    (recordCode leafSummaryCode h).isLt.trans_le (Nat.pow_le_pow_right two_pos call.summary_width)
  have h₂ : Fits W ((recordCode wordCode word).val) :=
    (recordCode wordCode word).isLt.trans_le (Nat.pow_le_pow_right two_pos call.terminal_width)
  obtain ⟨a, ha, haH, haWord, haFlag, haMem⟩ := product_extract_exec (L := L)
    hx.summary_reg hx.word_reg hx.index_reg hx.one_reg hx.summaryWidth_reg hx.wordBits_reg
    hx.summaryMask_reg hx.wordMask_reg h₁ h₂
    ((Nat.mul_le_mul_left μ i.isLt.le).trans call.summary_width)
    ((Nat.mul_le_mul_left wordBits i.isLt.le).trans call.terminal_width) hμ hwordBits
  have hbelowA : origin.regs 15 + i.val < L :=
    (Nat.add_lt_add_left i.isLt _).trans_le call.answer_end
  have hbelowZ : origin.regs 16 + i.val < L :=
    (Nat.add_lt_add_left i.isLt _).trans_le call.scalar_end
  obtain ⟨b, hb, hbAnswer, hbMem⟩ := load_at_offset_exec (dst := 0) (base := 15)
    ((ha.regs_eq (by decide)).trans hx.index_reg) ((ha.regs_eq (by decide)).trans hx.answer_reg)
    (call.answer_fit.of_le (Nat.add_le_add_left i.isLt.le _)) hbelowA
  obtain ⟨c, hc, hcScalar, hcMem⟩ := load_at_offset_exec (dst := 3) (base := 16)
    ((hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hx.index_reg))
    ((hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hx.scalar_reg))
    (call.scalar_fit.of_le (Nat.add_le_add_left i.isLt.le _)) hbelowZ
  have hc0 : c.regs 0 = terminalAnswerMask ((labels.path p.1).terminalAnswerSet i) := by
    rw [hc.regs_eq (by decide), hbAnswer, haMem, hx.memory, call.answer_mem]
  have hc1 : c.regs 1 = (leafSummaryCode (h i)).val := by
    rw [hc.regs_eq (by decide), hb.regs_eq (by decide), haH, record_digit_code]
  have hc2 : c.regs 2 = (wordCode (word i)).val := by
    rw [hc.regs_eq (by decide), hb.regs_eq (by decide), haWord, record_digit_code]
  have hc3 : c.regs 3 = stageWord jStar (ζ i) := by
    rw [hcScalar, hbMem, haMem, hx.memory, call.scalar_mem]
  have hc4 : c.regs 4 = true.toNat := by rw [hc.regs_eq (by decide), hb.regs_eq (by decide), haFlag]; rfl
  obtain ⟨u, hu, ⟨hu5, huMem⟩, huFrame⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 14 13) (f := terminalFactorBank)
      (terminal_factor_code_exec_evalBounded (L := L) (x := c.comap terminalFactorBank)
        data layout wordCode p i (h i) (word i) (ζ i) true (hfun i)
        (by simpa using hagree i) call.stage_width call.coefficient_fit hc0 hc1 hc2 hc3 hc4)
  have huReg (r : Fin 27) (hr : 14 ≤ r.val) : u.regs r = c.regs r := by
    apply huFrame
    intro j he
    have hj := j.isLt
    have hval := congrArg Fin.val he
    change j.val = r.val at hval
    omega
  have hui : u.regs 19 = i.val :=
    (huReg _ (by decide)).trans ((hc.regs_eq (by decide)).trans
      ((hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hx.index_reg)))
  have hup : u.regs 20 = (productPrefix f i.val).val :=
    (huReg _ (by decide)).trans ((hc.regs_eq (by decide)).trans
      ((hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hx.product_reg)))
  have huOne : u.regs 21 = 1 :=
    (huReg _ (by decide)).trans ((hc.regs_eq (by decide)).trans
      ((hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hx.one_reg)))
  have huF : u.regs 5 = (f i).val := (show u.regs 5 = _ from hu5).trans (congrArg ZMod.val (hf i).symm)
  obtain ⟨y, hy, hyIndex, hyProd, hyMem⟩ := product_accum_exec (L := L) f i hui hup huOne huF hW hcount
  have frame (r : Fin 27) (hr₁ : 14 ≤ r.val) (hr₂ : r.val < 26) (h19 : r ≠ 19) (h20 : r ≠ 20) :
      y.regs r = x.regs r := by
    have hsmall (j : Fin 27) (hj : j.val < 14) : r ≠ j := by rintro rfl; omega
    have h26 : r ≠ 26 := by rintro rfl; omega
    have ha' := ha.regs_eq (reg := r)
      (by simp [productExtractCode, Code.Preserves, Op.dest, Op.bin, h26.symm, (hsmall 1 (by decide)).symm,
        (hsmall 2 (by decide)).symm, (hsmall 4 (by decide)).symm])
    have hb' := hb.regs_eq (reg := r)
      (by simp [loadAtOffsetCode, Code.Preserves, Op.dest, Op.bin, h26.symm, (hsmall 0 (by decide)).symm])
    have hc' := hc.regs_eq (reg := r)
      (by simp [loadAtOffsetCode, Code.Preserves, Op.dest, Op.bin, h26.symm, (hsmall 3 (by decide)).symm])
    have hy' := hy.regs_eq (reg := r)
      (by simp [productAccumCode, Code.Preserves, Op.dest, Op.bin, h19.symm, h20.symm])
    exact hy'.trans ((huReg r hr₁).trans (hc'.trans (hb'.trans ha')))
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hu.seq hy)))).mono (by omega), ?_⟩
  exact ⟨(frame 14 (by decide) (by decide) (by decide) (by decide)).trans hx.count_reg,
    (frame 15 (by decide) (by decide) (by decide) (by decide)).trans hx.answer_reg,
    (frame 16 (by decide) (by decide) (by decide) (by decide)).trans hx.scalar_reg,
    (frame 17 (by decide) (by decide) (by decide) (by decide)).trans hx.summary_reg,
    (frame 18 (by decide) (by decide) (by decide) (by decide)).trans hx.word_reg,
    hyIndex, hyProd,
    (frame 21 (by decide) (by decide) (by decide) (by decide)).trans hx.one_reg,
    (frame 22 (by decide) (by decide) (by decide) (by decide)).trans hx.summaryWidth_reg,
    (frame 23 (by decide) (by decide) (by decide) (by decide)).trans hx.wordBits_reg,
    (frame 24 (by decide) (by decide) (by decide) (by decide)).trans hx.summaryMask_reg,
    (frame 25 (by decide) (by decide) (by decide) (by decide)).trans hx.wordMask_reg,
    hyMem.trans (huMem.trans (hcMem.trans (hbMem.trans (haMem.trans hx.memory))))⟩

/-- Execute the concrete terminal factor product using the prepared geometry and
functional words. The protected original database and query are preserved exactly. -/
theorem terminal_block_product_code_execBounded {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W L j jStar wordBits : ℕ} {labels : TruncationLabels j jStar} {x : Data 27}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (call : BlockProductCall W L wordCode p h word ζ x)
    (hfun : ∀ ν c, data.functional p.1 ν c = stageProjection jStar (ζ ν * c))
    (hagree : ∀ ν, wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 (word ν)) :
    ∃ y, ExecBounded W L (terminalBlockProductCode layout wordCode) x y
        (terminalBlockProductTime jStar (Fintype.card Alphabet) wordBits (truncationBlocks j jStar)) ∧
      y.regs 20 = (∏ ν, (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν)).val ∧
      y.mem = x.mem := by
  let μ := summaryLength jStar (Fintype.card Alphabet)
  let d := truncationBlocks j jStar
  let T := terminalFactorTime jStar (Fintype.card Alphabet) wordBits
  let f := fun ν => (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν)
  let S := ProductState μ wordBits d (recordCode leafSummaryCode h).val (recordCode wordCode word).val f x
  have hμ : Fits W (2 ^ μ) := call.coefficient_fit.of_le
    (Nat.pow_le_pow_right two_pos (by unfold terminalFactorWidth; dsimp [μ]; omega))
  have hwordBits : Fits W (2 ^ wordBits) := call.coefficient_fit.of_le
    (Nat.pow_le_pow_right two_pos (by unfold terminalFactorWidth; omega))
  obtain ⟨a, ha, hai, hap, haOne, haμ, haWord, haMask, haWMask, haMem⟩ :=
    product_setup_exec (L := L) (x := x) hμ hwordBits
  have haI : S 0 a :=
    ⟨(ha.regs_eq (by simp [productSetupCode, Code.Preserves, Op.dest, Op.bin])).trans call.count_reg,
      ha.regs_eq (by simp [productSetupCode, Code.Preserves, Op.dest, Op.bin]), ha.regs_eq (by simp [productSetupCode, Code.Preserves, Op.dest, Op.bin]),
      (ha.regs_eq (by simp [productSetupCode, Code.Preserves, Op.dest, Op.bin])).trans call.summary_reg,
      (ha.regs_eq (by simp [productSetupCode, Code.Preserves, Op.dest, Op.bin])).trans call.word_reg, hai,
      by simpa [productPrefix, show (1 : F2).val = 1 from rfl] using hap,
      haOne, haμ, haWord, haMask, haWMask, haMem⟩
  have hbody (s : Data 27) (hs : S (s.regs 19) s) (hi : s.regs 19 < d) :
      ∃ y, ExecBounded W L (productBody layout wordCode) s y (T + 13) ∧
        S (s.regs 19 + 1) y ∧ y.regs 19 = s.regs 19 + 1 := by
    obtain ⟨y, hy, hyData⟩ := product_body_exec data layout wordCode p h word ζ call hfun hagree
      ⟨s.regs 19, hi⟩ f (fun _ => rfl) hs
    exact ⟨y, hy, hyData, hyData.index_reg⟩
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (index := 19) (limit := 14) S
    (fun _ h => h.count_reg) hbody (x := a) (by rw [hai]; exact Nat.zero_le _)
    (by rwa [hai])
  rw [hai, Nat.sub_zero] at hy
  refine ⟨y, (ha.seq hy).mono (by
    change 9 + (d * (T + 13 + 2) + 2) ≤ d * (T + 15) + 11
    have hcost : T + 13 + 2 = T + 15 := by omega
    rw [hcost]
    omega), ?_, hyI.memory⟩
  rw [hyI.product_reg, product_prefix_all]

end DesignPIR.Lib.TreeServers
