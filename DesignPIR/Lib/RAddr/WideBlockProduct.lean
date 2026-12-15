import DesignPIR.Lib.TreeServers.BlockProduct

/-! Multiply terminal factors from arrays of individually fitting words. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM TreeBuild TreeServers RamKit Finset

open private terminalFactorBank loadAtOffsetCode load_at_offset_exec productAccumCode
  productPrefix product_prefix_all product_accum_exec from DesignPIR.Lib.TreeServers.BlockProduct

private def arrayProductSetupCode : Code Basis.standard 27 :=
  .seq (.op (.const 19 0)) (.seq (.op (.const 20 1)) (.op (.const 21 1)))

private def arrayProductLoadCode : Code Basis.standard 27 :=
  .seq (loadAtOffsetCode 0 15) <|
  .seq (loadAtOffsetCode 1 17) <|
  .seq (loadAtOffsetCode 2 18) <|
  .seq (loadAtOffsetCode 3 16) (.op (.copy 4 21))

private noncomputable def arrayProductBody {Alphabet : Type} [Fintype Alphabet] {jStar wordBits : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 27 :=
  .seq arrayProductLoadCode <|
    .seq ((terminalFactorCode layout wordCode).rename terminalFactorBank) productAccumCode

/-- Multiply all terminal factors of a matching record. Registers 14 through 18 contain the
terminal count and the bases of the answer-mask, scalar, summary and terminal-word arrays.
The product is returned in register 20. -/
noncomputable def wideBlockProductCode {Alphabet : Type} [Fintype Alphabet]
    {jStar wordBits : ℕ} (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 27 :=
  .seq arrayProductSetupCode (.loop (.lt 19 14) (arrayProductBody layout wordCode))

theorem wideBlockProductCode_relabel {A B : Type} [Fintype A] [Fintype B] {j m : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m)) :
    wideBlockProductCode ((configuration tower trunc hj).summaryLayout a) (childLetterCoord a) =
    wideBlockProductCode ((configuration tower trunc hj).summaryLayout b) (childLetterCoord b) := by
  unfold wideBlockProductCode arrayProductBody
  rw [terminalFactorCode_relabel tower trunc hj a b]

/-- The terminal cells and address bounds for a matching record. -/
structure WideBlockProductCall {Alphabet : Type} [Fintype Alphabet] {j jStar wordBits : ℕ}
    {labels : TruncationLabels j jStar} (W L : ℕ)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar) (x : Data 27) : Prop where
  count_reg : x.regs 14 = truncationBlocks j jStar
  answer_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 15 + ν.val) =
    terminalAnswerMask ((labels.path p.1).terminalAnswerSet ν)
  scalar_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 16 + ν.val) = stageWord jStar (ζ ν)
  summary_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 17 + ν.val) =
    (leafSummaryCode (h ν)).val
  word_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 18 + ν.val) = (wordCode (word ν)).val
  answer_end : x.regs 15 + truncationBlocks j jStar ≤ L
  scalar_end : x.regs 16 + truncationBlocks j jStar ≤ L
  summary_end : x.regs 17 + truncationBlocks j jStar ≤ L
  word_end : x.regs 18 + truncationBlocks j jStar ≤ L
  answer_fit : Fits W (x.regs 15 + truncationBlocks j jStar)
  scalar_fit : Fits W (x.regs 16 + truncationBlocks j jStar)
  summary_fit : Fits W (x.regs 17 + truncationBlocks j jStar)
  word_fit : Fits W (x.regs 18 + truncationBlocks j jStar)
  stage_width : stageFieldDegree jStar < W
  coefficient_fit : Fits W (2 ^ terminalFactorWidth jStar (Fintype.card Alphabet) wordBits)

/-- Initialization, one factor evaluation per terminal and the final loop test. -/
def wideBlockProductTime (jStar q wordBits d : ℕ) : ℕ :=
  d * (terminalFactorTime jStar q wordBits + 13) + 5

private structure ArrayProductState {d : ℕ} (f : Fin d → F2)
    (origin : Data 27) (i : ℕ) (x : Data 27) : Prop where
  count_reg : x.regs 14 = d
  answer_reg : x.regs 15 = origin.regs 15
  scalar_reg : x.regs 16 = origin.regs 16
  summary_reg : x.regs 17 = origin.regs 17
  word_reg : x.regs 18 = origin.regs 18
  index_reg : x.regs 19 = i
  product_reg : x.regs 20 = (productPrefix f i).val
  one_reg : x.regs 21 = 1
  memory : x.mem = origin.mem

private theorem arrayProductSetup_bounded {W L d : ℕ} {x : Data 27}
    (f : Fin d → F2) (hcount : x.regs 14 = d) (hW : 0 < W) :
    ∃ y, ExecBounded W L arrayProductSetupCode x y 3 ∧ ArrayProductState f x 0 y := by
  have hzero := fits_zero W
  have hone : Fits W 1 := (show 1 < 2 ^ 1 by decide).trans_le (Nat.pow_le_pow_right two_pos hW)
  obtain ⟨y, hy, hyi, hyp, hyo, hym⟩ : ∃ y, Exec W arrayProductSetupCode x y 3 ∧
      y.regs 19 = 0 ∧ y.regs 20 = 1 ∧ y.regs 21 = 1 ∧ y.mem = x.mem := by
    unfold arrayProductSetupCode
    wram_exec (disch := assumption) []
    wram_simp []
  have he := ExecBounded.of_execWithin_regOnly (L := L) (by decide) hy.within
  exact ⟨y, he, ⟨(he.regs_eq (by decide)).trans hcount, he.regs_eq (by decide),
    he.regs_eq (by decide), he.regs_eq (by decide), he.regs_eq (by decide), hyi,
    by simpa [productPrefix, show (1 : F2).val = 1 from rfl] using hyp, hyo, hym⟩⟩

private theorem arrayProductLoad_bounded {W L d : ℕ} {x origin : Data 27}
    (f : Fin d → F2) (i : Fin d) (hx : ArrayProductState f origin i.val x)
    (haEnd : origin.regs 15 + d ≤ L) (hzEnd : origin.regs 16 + d ≤ L)
    (hsEnd : origin.regs 17 + d ≤ L) (hwEnd : origin.regs 18 + d ≤ L)
    (haFit : Fits W (origin.regs 15 + d)) (hzFit : Fits W (origin.regs 16 + d))
    (hsFit : Fits W (origin.regs 17 + d)) (hwFit : Fits W (origin.regs 18 + d)) :
    ∃ y, ExecBounded W L arrayProductLoadCode x y 9 ∧
      y.regs 0 = origin.mem (origin.regs 15 + i.val) ∧
      y.regs 1 = origin.mem (origin.regs 17 + i.val) ∧
      y.regs 2 = origin.mem (origin.regs 18 + i.val) ∧
      y.regs 3 = origin.mem (origin.regs 16 + i.val) ∧
      y.regs 4 = 1 ∧ y.mem = origin.mem := by
  have hfit (r : Fin 27) (h : Fits W (origin.regs r + d)) :
      Fits W (origin.regs r + i.val) := h.of_le (Nat.add_le_add_left i.isLt.le _)
  have hbelow (r : Fin 27) (h : origin.regs r + d ≤ L) :
      origin.regs r + i.val < L := (Nat.add_lt_add_left i.isLt _).trans_le h
  obtain ⟨a, ha, haValue, haMem⟩ := load_at_offset_exec (dst := 0) (base := 15)
    hx.index_reg hx.answer_reg (hfit 15 haFit) (hbelow 15 haEnd)
  obtain ⟨s, hs, hsValue, hsMem⟩ := load_at_offset_exec (dst := 1) (base := 17)
    ((ha.regs_eq (by decide)).trans hx.index_reg)
    ((ha.regs_eq (by decide)).trans hx.summary_reg) (hfit 17 hsFit) (hbelow 17 hsEnd)
  have has := ha.seq hs
  obtain ⟨w, hw, hwValue, hwMem⟩ := load_at_offset_exec (dst := 2) (base := 18)
    ((has.regs_eq (by decide)).trans hx.index_reg)
    ((has.regs_eq (by decide)).trans hx.word_reg) (hfit 18 hwFit) (hbelow 18 hwEnd)
  have hasw := has.seq hw
  obtain ⟨z, hz, hzValue, hzMem⟩ := load_at_offset_exec (dst := 3) (base := 16)
    ((hasw.regs_eq (by decide)).trans hx.index_reg)
    ((hasw.regs_eq (by decide)).trans hx.scalar_reg) (hfit 16 hzFit) (hbelow 16 hzEnd)
  have hzOne : z.regs 21 = 1 := ((hasw.seq hz).regs_eq (by decide)).trans hx.one_reg
  let y := z.set 4 (z.regs 21)
  have hy : ExecBounded W L (.op (.copy 4 21) : Code Basis.standard 27) z y 1 :=
    ExecBounded.copy
  have hTail := hz.seq hy
  have hWordTail := hw.seq hTail
  have hSummaryTail := hs.seq hWordTail
  refine ⟨y, ha.seq hSummaryTail, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSummaryTail.regs_eq (by decide), haValue, hx.memory]
  · rw [hWordTail.regs_eq (by decide), hsValue, haMem, hx.memory]
  · rw [hTail.regs_eq (by decide), hwValue, hsMem, haMem, hx.memory]
  · rw [hy.regs_eq (by decide), hzValue, hwMem, hsMem, haMem, hx.memory]
  · simpa [y, Data.set] using hzOne
  · exact hzMem.trans (hwMem.trans (hsMem.trans (haMem.trans hx.memory)))

private theorem arrayProductBody_bounded {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W L j jStar wordBits : ℕ} {labels : TruncationLabels j jStar} {origin x : Data 27}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (call : WideBlockProductCall W L wordCode p h word ζ origin)
    (hfun : ∀ ν c, data.functional p.1 ν c = stageProjection jStar (ζ ν * c))
    (hagree : ∀ ν, wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 (word ν))
    (i : Fin (truncationBlocks j jStar))
    (hx : ArrayProductState (fun ν => (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν))
      origin i.val x) :
    ∃ y, ExecBounded W L (arrayProductBody layout wordCode) x y
        (terminalFactorTime jStar (Fintype.card Alphabet) wordBits + 11) ∧
      ArrayProductState (fun ν => (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν))
        origin (i.val + 1) y := by
  let f := fun ν => (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν)
  have hW : 0 < W := Nat.zero_lt_of_lt call.stage_width
  have hcount : Fits W (truncationBlocks j jStar) := call.answer_fit.of_le (Nat.le_add_left ..)
  obtain ⟨a, ha, ha0, ha1, ha2, ha3, ha4, haMem⟩ := arrayProductLoad_bounded f i hx
    call.answer_end call.scalar_end call.summary_end call.word_end
    call.answer_fit call.scalar_fit call.summary_fit call.word_fit
  obtain ⟨u, hu, ⟨hu5, huMem⟩, huFrame⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 14 13) (f := terminalFactorBank)
      (terminal_factor_code_exec_evalBounded (L := L) (x := a.comap terminalFactorBank)
        data layout wordCode p i (h i) (word i) (ζ i) true (hfun i)
        (by simpa using hagree i) call.stage_width call.coefficient_fit
        (ha0.trans (call.answer_mem i)) (ha1.trans (call.summary_mem i))
        (ha2.trans (call.word_mem i)) (ha3.trans (call.scalar_mem i)) ha4)
  have huReg (r : Fin 27) (hr₁ : 14 ≤ r.val) (hr₂ : r.val < 26) : u.regs r = x.regs r := by
    have hne (k : Fin 27) (hk : k.val < 14 ∨ 26 ≤ k.val) : k ≠ r := by
      rintro rfl
      omega
    refine (huFrame r (fun k => hne (terminalFactorBank k) (.inl k.isLt))).trans ?_
    apply ha.regs_eq
    simp [arrayProductLoadCode, loadAtOffsetCode, Code.Preserves, Op.dest, Op.bin,
      hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 26 (by decide)]
  obtain ⟨y, hy, hyIndex, hyProd, hyMem⟩ := product_accum_exec (L := L) f i
    ((huReg 19 (by decide) (by decide)).trans hx.index_reg)
    ((huReg 20 (by decide) (by decide)).trans hx.product_reg)
    ((huReg 21 (by decide) (by decide)).trans hx.one_reg) hu5 hW hcount
  have frame (r : Fin 27) (hr₁ : 14 ≤ r.val) (hr₂ : r.val < 26) (h19 : r ≠ 19) (h20 : r ≠ 20) :
      y.regs r = x.regs r :=
    (hy.regs_eq (by simp [productAccumCode, Code.Preserves, Op.dest, Op.bin, h19.symm, h20.symm])).trans
      (huReg r hr₁ hr₂)
  refine ⟨y, (ha.seq (hu.seq hy)).mono (by omega), ?_⟩
  exact ⟨(frame 14 (by decide) (by decide) (by decide) (by decide)).trans hx.count_reg,
    (frame 15 (by decide) (by decide) (by decide) (by decide)).trans hx.answer_reg,
    (frame 16 (by decide) (by decide) (by decide) (by decide)).trans hx.scalar_reg,
    (frame 17 (by decide) (by decide) (by decide) (by decide)).trans hx.summary_reg,
    (frame 18 (by decide) (by decide) (by decide) (by decide)).trans hx.word_reg,
    hyIndex, hyProd, (frame 21 (by decide) (by decide) (by decide) (by decide)).trans hx.one_reg,
    hyMem.trans (huMem.trans haMem)⟩

/-- The array-based product evaluates the same terminal summary families and preserves memory. -/
theorem wide_block_product_code_execBounded {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W L j jStar wordBits : ℕ} {labels : TruncationLabels j jStar} {x : Data 27}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (call : WideBlockProductCall W L wordCode p h word ζ x)
    (hfun : ∀ ν c, data.functional p.1 ν c = stageProjection jStar (ζ ν * c))
    (hagree : ∀ ν, wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 (word ν)) :
    ∃ y, ExecBounded W L (wideBlockProductCode layout wordCode) x y
        (wideBlockProductTime jStar (Fintype.card Alphabet) wordBits (truncationBlocks j jStar)) ∧
      y.regs 20 = (∏ ν, (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν)).val ∧
      y.mem = x.mem := by
  let d := truncationBlocks j jStar
  let T := terminalFactorTime jStar (Fintype.card Alphabet) wordBits
  let f := fun ν => (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν)
  let S := ArrayProductState f x
  obtain ⟨a, ha, haI⟩ := arrayProductSetup_bounded (L := L) f call.count_reg
    (Nat.zero_lt_of_lt call.stage_width)
  have hai := haI.index_reg
  have hbody (s : Data 27) (hs : S (s.regs 19) s) (hi : s.regs 19 < d) :
      ∃ y, ExecBounded W L (arrayProductBody layout wordCode) s y (T + 11) ∧
        S (s.regs 19 + 1) y ∧ y.regs 19 = s.regs 19 + 1 := by
    obtain ⟨y, hy, hyI⟩ := arrayProductBody_bounded data layout wordCode p h word ζ call hfun hagree
      ⟨s.regs 19, hi⟩ hs
    exact ⟨y, hy, hyI, hyI.index_reg⟩
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (index := 19) (limit := 14) S
    (fun _ h => h.count_reg) hbody (x := a) (by rw [hai]; exact Nat.zero_le _) (by rwa [hai])
  rw [hai, Nat.sub_zero] at hy
  refine ⟨y, (ha.seq hy).mono (by
    change 3 + (d * (T + 11 + 2) + 2) ≤ d * (T + 13) + 5
    have hcost : T + 11 + 2 = T + 13 := by omega
    rw [hcost]
    omega), ?_, hyI.memory⟩
  rw [hyI.product_reg, product_prefix_all]

end DesignPIR.Lib.RAddr
