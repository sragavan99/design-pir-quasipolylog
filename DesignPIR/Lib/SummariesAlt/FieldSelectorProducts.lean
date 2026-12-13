import DesignPIR.Lib.SummariesAlt.FieldSelectorRows

/-! A bounded sequence of prepared field selector convolutions. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Tables Finset RamKit

/-- One prepared convolution descriptor, in its memory order. -/
structure FieldSelectorDescriptor where
  A : ℕ
  B : ℕ
  C : ℕ
  aBase : ℕ
  bBase : ℕ
  rankBase : ℕ
  outBase : ℕ

namespace FieldSelectorDescriptor

/-- The seven words consumed by one stage. -/
def words (d : FieldSelectorDescriptor) : List ℕ :=
  [d.A, d.B, d.C, d.aBase, d.bBase, d.rankBase, d.outBase]

/-- The convolution allowance, seven loads and seven increments, a register copy, and
one iteration of the outer loop. -/
def time (j : ℕ) (d : FieldSelectorDescriptor) : ℕ :=
  5 * d.C + (11 * stageFieldDegree j + 21) * (d.A * d.B) + 26

/-- Address and word fits for the four windows of a descriptor. -/
structure Fits (d : FieldSelectorDescriptor) (W L : ℕ) : Prop where
  leftFit : Cslib.WordRAM.Fits W (d.aBase + d.A)
  rightFit : Cslib.WordRAM.Fits W (d.bBase + d.B)
  rankFit : Cslib.WordRAM.Fits W (d.rankBase + d.A * d.B)
  outputFit : Cslib.WordRAM.Fits W (d.outBase + d.C)
  leftBelow : d.aBase + d.A ≤ L
  rightBelow : d.bBase + d.B ≤ L
  rankBelow : d.rankBase + d.A * d.B ≤ L
  outputBelow : d.outBase + d.C ≤ L
  leftDisjoint : DisjointWords d.outBase d.C d.aBase d.A

end FieldSelectorDescriptor

/-- The immutable row and rank grid referenced by a descriptor. -/
structure FieldSelectorProductStage (j : ℕ) where
  descriptor : FieldSelectorDescriptor
  right : Fin descriptor.B → StageField j
  rank : Fin (descriptor.A * descriptor.B) → Fin descriptor.C

/-- A plan links the address and length of each generated row to the next left operand. The
four indices are the initial left length and base, then the final length and base. -/
inductive FieldSelectorProductPlan (j : ℕ) : ℕ → ℕ → ℕ → ℕ → Type where
  | done (A aBase : ℕ) : FieldSelectorProductPlan j A aBase A aBase
  | next {C outBase : ℕ} (s : FieldSelectorProductStage j)
      (tail : FieldSelectorProductPlan j s.descriptor.C s.descriptor.outBase C outBase) :
      FieldSelectorProductPlan j s.descriptor.A s.descriptor.aBase C outBase

namespace FieldSelectorProductPlan

variable {j A aBase C outBase : ℕ}

/-- The descriptor sequence in traversal order. -/
def stages : {A aBase C outBase : ℕ} → FieldSelectorProductPlan j A aBase C outBase →
    List (FieldSelectorProductStage j)
  | _, _, _, _, .done .. => []
  | _, _, _, _, .next s tail => s :: tail.stages

/-- Contiguous descriptor words. -/
def words (p : FieldSelectorProductPlan j A aBase C outBase) : List ℕ :=
  p.stages.flatMap fun s => s.descriptor.words

@[simp] theorem length_words (p : FieldSelectorProductPlan j A aBase C outBase) :
    p.words.length = 7 * p.stages.length := by
  induction p with
  | done => simp [words, stages]
  | next s tail ih =>
    rw [show (next s tail).words = s.descriptor.words ++ tail.words from rfl]
    simp [FieldSelectorDescriptor.words, stages, ih, Nat.add_comm]; omega

/-- The sum of the per-stage instruction allowances, including the outer iteration overhead. -/
def time (p : FieldSelectorProductPlan j A aBase C outBase) : ℕ :=
  (p.stages.map fun s => s.descriptor.time j).sum

/-- The generated coefficient row after all convolutions. -/
noncomputable def coefficients : {A aBase C outBase : ℕ} → FieldSelectorProductPlan j A aBase C outBase →
    (Fin A → StageField j) → Fin C → StageField j
  | _, _, _, _, .done .., a => a
  | _, _, _, _, .next s tail, a => tail.coefficients (fieldSelectorRowCoeff a s.right s.rank)

/-- Every stage's right operand and union-rank grid are present in memory. -/
def HoldsPrepared (p : FieldSelectorProductPlan j A aBase C outBase) (mem : ℕ → ℕ) : Prop :=
  ∀ s ∈ p.stages, (∀ i : Fin s.descriptor.B, mem (s.descriptor.bBase + i) = stageWord j (s.right i)) ∧
    ∀ i : Fin (s.descriptor.A * s.descriptor.B), mem (s.descriptor.rankBase + i) = (s.rank i).val

/-- The descriptor block and all read-only windows are disjoint from every output window.
Consecutive stages also separate their own left and output windows through `stageFits`. -/
structure Layout (W L descriptorBase : ℕ) (p : FieldSelectorProductPlan j A aBase C outBase) : Prop where
  descriptorFits : Fits W (descriptorBase + p.words.length)
  descriptorBelow : descriptorBase + p.words.length ≤ L
  stageFits : ∀ s ∈ p.stages, s.descriptor.Fits W L
  descriptorDisjoint : ∀ s ∈ p.stages,
    DisjointWords s.descriptor.outBase s.descriptor.C descriptorBase p.words.length
  preparedDisjoint : ∀ s ∈ p.stages, ∀ t ∈ p.stages,
    DisjointWords s.descriptor.outBase s.descriptor.C t.descriptor.bBase t.descriptor.B ∧
    DisjointWords s.descriptor.outBase s.descriptor.C t.descriptor.rankBase (t.descriptor.A * t.descriptor.B)

end FieldSelectorProductPlan

private abbrev descriptorPtr : Fin 28 := 25
private abbrev descriptorEnd : Fin 28 := 26
private abbrev descriptorOne : Fin 28 := 27
private def descriptorRegisters : List (Fin 28) := [0, 1, 2, 3, 4, 5, 6]
private def fieldRowsBank : Fin 25 → Fin 28 := fun i => i.castAdd 3

private def loadDescriptor : List (Fin 28) → Code Basis.standard 28
  | [] => .op (.copy descriptorOne descriptorOne)
  | r :: rs => .seq (.op (.load r descriptorPtr)) <|
      .seq (.op (.bin .add descriptorPtr descriptorPtr descriptorOne)) (loadDescriptor rs)

private def fieldSelectorProductsBody : Code Basis.standard 28 :=
  .seq (loadDescriptor descriptorRegisters) (fieldSelectorRowsCode.rename fieldRowsBank)

private def fieldSelectorProductsLoop : Code Basis.standard 28 :=
  .loop (.lt descriptorPtr descriptorEnd) fieldSelectorProductsBody

/-- Run the prepared convolutions. Slots 25 and 26 start at the first descriptor and its
exclusive end. Slots 18 and 19 hold the stage modulus and degree. The final row length and base
are in 2 and 6 after any nonempty descriptor sequence. -/
def fieldSelectorProductsCode : Code Basis.standard 28 :=
  .seq (.op (.const descriptorOne 1)) fieldSelectorProductsLoop

private theorem loadDescriptor_execBounded {W L start : ℕ} {x : Data 28}
    (registers : List (Fin 28)) (words : List ℕ) (hlen : registers.length = words.length)
    (hnodup : registers.Nodup) (hptrNot : descriptorPtr ∉ registers) (honeNot : descriptorOne ∉ registers)
    (hptr : x.regs descriptorPtr = start) (hone : x.regs descriptorOne = 1)
    (hfit : Fits W (start + words.length)) (hbelow : start + words.length ≤ L)
    (hread : Block.HoldsList start words x.mem) :
    ∃ y, ExecBounded W L (loadDescriptor registers) x y (2 * words.length + 1) ∧
      y.regs descriptorPtr = start + words.length ∧ y.mem = x.mem ∧
      (∀ i, i ∉ registers → i ≠ descriptorPtr → y.regs i = x.regs i) ∧
      ∀ i (hi : i < registers.length), y.regs registers[i] = words[i]'(hlen ▸ hi) := by
  induction registers generalizing x words start with
  | nil =>
    have hw : words = [] := List.length_eq_zero_iff.mp hlen.symm
    subst words
    have he : ExecBounded (B := Basis.standard) W L (.op (.copy descriptorOne descriptorOne)) x
        (x.set descriptorOne (x.regs descriptorOne)) 1 := ExecBounded.copy
    have hself : x.set descriptorOne (x.regs descriptorOne) = x := by
      apply Data.ext
      · funext i
        by_cases hi : i = descriptorOne
        · subst i
          exact Data.set_regs_self _ _ _
        · exact Data.set_regs_of_ne hi _
      · rfl
    rw [hself] at he
    exact ⟨x, he, hptr, rfl, fun _ _ _ => rfl, fun _ hi => by simp at hi⟩
  | cons r rs ih =>
    cases words with
    | nil => simp at hlen
    | cons word words =>
      have hptrNe : r ≠ descriptorPtr := fun hr => hptrNot (hr ▸ List.mem_cons_self)
      have honeNe : r ≠ descriptorOne := fun hr => honeNot (hr ▸ List.mem_cons_self)
      let a := x.set r word
      let b := a.set descriptorPtr (start + 1)
      have hload : ExecBounded (B := Basis.standard) W L (.op (.load r descriptorPtr)) x a 1 := by
        have hlt : x.regs descriptorPtr < L := by rw [hptr]; simp at hbelow; omega
        have hm : x.mem (x.regs descriptorPtr) = word := by
          rw [hptr]
          exact (Block.holdsList_cons_iff.mp hread).1
        simpa only [hm, a] using (ExecBounded.load (B := Basis.standard) (w := W) (d := r) hlt)
      have heval : BinOp.add.eval (a.regs descriptorPtr) (a.regs descriptorOne) = start + 1 := by
        rw [BinOp.eval, Data.set_regs_of_ne hptrNe.symm, Data.set_regs_of_ne honeNe.symm, hptr, hone]
      have hnextFit : Fits W (start + 1) := hfit.of_le (by simp)
      have hstep : ExecBounded W L (.op (.bin .add descriptorPtr descriptorPtr descriptorOne)) a b 1 := by
        have he := ExecBounded.bin (L := L) (d := descriptorPtr) (f := .add) (x := a)
          (i := descriptorPtr) (j := descriptorOne) (heval.symm ▸ hnextFit)
        rw [heval] at he
        exact he
      have htail : Block.HoldsList (start + 1) words b.mem :=
        (Block.holdsList_cons_iff.mp hread).2
      have hlen' : rs.length = words.length := by simpa using hlen
      obtain ⟨y, hy, hyPtr, hyMem, hyKeep, hyRead⟩ := ih (x := b) (start := start + 1)
        (words := words) hlen' (List.nodup_cons.mp hnodup).2
        (fun h => hptrNot (List.mem_cons_of_mem _ h)) (fun h => honeNot (List.mem_cons_of_mem _ h))
        (Data.set_regs_self _ _ _) ((Data.set_regs_of_ne (show descriptorOne ≠ descriptorPtr by decide) _).trans
          ((Data.set_regs_of_ne honeNe.symm _).trans hone))
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hfit)
        (by simpa [Nat.add_assoc, Nat.add_comm 1] using hbelow) htail
      refine ⟨y, (hload.seq (hstep.seq hy)).mono (by simp; omega), by simp at hyPtr ⊢; omega,
        hyMem, ?_, ?_⟩
      · intro i hi hiptr
        have hinot : i ∉ rs := fun h => hi (List.mem_cons_of_mem _ h)
        have hine : i ≠ r := by rintro rfl; exact hi List.mem_cons_self
        rw [hyKeep i hinot hiptr, show b.regs i = x.regs i from
          (Data.set_regs_of_ne hiptr _).trans (Data.set_regs_of_ne hine _)]
      · intro i hi
        cases i with
        | zero =>
          change y.regs r = word
          rw [hyKeep r (List.nodup_cons.mp hnodup).1 hptrNe]
          exact (Data.set_regs_of_ne hptrNe _).trans (Data.set_regs_self _ _ _)
        | succ i =>
          exact hyRead i (by simpa using hi)

private theorem fieldSelectorProductsBody_execBounded {W L j start : ℕ} {x : Data 28}
    (s : FieldSelectorProductStage j) (a : Fin s.descriptor.A → StageField j)
    (hW : stageFieldDegree j < W) (hfit : Fits W (start + 7)) (hbelow : start + 7 ≤ L)
    (hdesc : Block.HoldsList start s.descriptor.words x.mem) (hspan : s.descriptor.Fits W L)
    (hRightSep : DisjointWords s.descriptor.outBase s.descriptor.C s.descriptor.bBase s.descriptor.B)
    (hRankSep : DisjointWords s.descriptor.outBase s.descriptor.C s.descriptor.rankBase
      (s.descriptor.A * s.descriptor.B))
    (hLeft : ∀ i : Fin s.descriptor.A, x.mem (s.descriptor.aBase + i) = stageWord j (a i))
    (hRight : ∀ i : Fin s.descriptor.B, x.mem (s.descriptor.bBase + i) = stageWord j (s.right i))
    (hRank : ∀ i : Fin (s.descriptor.A * s.descriptor.B), x.mem (s.descriptor.rankBase + i) = (s.rank i).val)
    (hPtr : x.regs descriptorPtr = start) (hOne : x.regs descriptorOne = 1)
    (hModulus : x.regs 18 = stageModulus j) (hDegree : x.regs 19 = stageFieldDegree j) :
    ∃ y, ExecBounded W L fieldSelectorProductsBody x y
        (5 * s.descriptor.C + (11 * stageFieldDegree j + 21) * (s.descriptor.A * s.descriptor.B) + 24) ∧
      y.regs descriptorPtr = start + 7 ∧ y.regs descriptorEnd = x.regs descriptorEnd ∧
      y.regs descriptorOne = 1 ∧ y.regs 18 = stageModulus j ∧ y.regs 19 = stageFieldDegree j ∧
      y.regs 2 = s.descriptor.C ∧ y.regs 6 = s.descriptor.outBase ∧
      (∀ t : Fin s.descriptor.C, y.mem (s.descriptor.outBase + t) =
        stageWord j (fieldSelectorRowCoeff a s.right s.rank t)) ∧
      FrameWords x y s.descriptor.outBase s.descriptor.C := by
  obtain ⟨b, hb, hbPtr, hbMem, hbKeep, hbRead⟩ := loadDescriptor_execBounded
    descriptorRegisters s.descriptor.words rfl (by decide) (by decide) (by decide)
    hPtr hOne hfit hbelow hdesc
  have hIn : FieldSelectorRowsInput W L j s.descriptor.A s.descriptor.B s.descriptor.C
      s.descriptor.aBase s.descriptor.bBase s.descriptor.rankBase s.descriptor.outBase
      a s.right s.rank (b.comap fieldRowsBank) := by
    refine ⟨hW, hspan.leftFit, hspan.rightFit, hspan.rankFit, hspan.outputFit,
      hspan.leftBelow, hspan.rightBelow, hspan.rankBelow, hspan.outputBelow,
      hspan.leftDisjoint, hRightSep, hRankSep,
      fun t => (congrFun hbMem _).trans (hLeft t),
      fun t => (congrFun hbMem _).trans (hRight t),
      fun t => (congrFun hbMem _).trans (hRank t),
      hbRead 0 (by decide), hbRead 1 (by decide), hbRead 2 (by decide), hbRead 3 (by decide),
      hbRead 4 (by decide), hbRead 5 (by decide), hbRead 6 (by decide),
      (hbKeep 18 (by decide) (by decide)).trans hModulus,
      (hbKeep 19 (by decide) (by decide)).trans hDegree⟩
  obtain ⟨y, hy, ⟨hyOut, hyMem, hyRegs⟩, hyFrame⟩ := TreeMain.execBounded_rename_post
    (x := b) (Fin.castAdd_injective 25 3) (field_selector_rows_execBounded hIn)
  have hHigh (i : Fin 28) (hi : 25 ≤ i.val) : y.regs i = b.regs i := by
    apply hyFrame i
    intro k h
    have he := congrArg Fin.val h
    change k.val = i.val at he
    omega
  refine ⟨y, (hb.seq hy).mono ?_, (hHigh descriptorPtr (by decide)).trans hbPtr,
    (hHigh descriptorEnd (by decide)).trans (hbKeep descriptorEnd (by decide) (by decide)),
    (hHigh descriptorOne (by decide)).trans ((hbKeep descriptorOne (by decide) (by decide)).trans hOne),
    (hyRegs 18 (by decide)).trans hIn.modulus_reg, (hyRegs 19 (by decide)).trans hIn.degree_reg,
    (hyRegs 2 (by decide)).trans hIn.c_size_reg, (hyRegs 6 (by decide)).trans hIn.out_base_reg,
    hyOut, fun addr ha => (hyMem addr ha).trans (congrFun hbMem addr)⟩
  change 15 + _ ≤ _
  omega

/-- A cell left outside every output window of the chain. -/
def FieldSelectorProductPlan.OutsideOutputs {j A aBase C outBase : ℕ}
    (p : FieldSelectorProductPlan j A aBase C outBase) (addr : ℕ) : Prop :=
  ∀ s ∈ p.stages, OutsideWords s.descriptor.outBase s.descriptor.C addr

private theorem fieldSelectorProductsLoop_execBounded {W L j A aBase C outBase start : ℕ} {x : Data 28}
    (p : FieldSelectorProductPlan j A aBase C outBase) (a : Fin A → StageField j)
    (hW : stageFieldDegree j < W) (hLayout : p.Layout W L start)
    (hDesc : Block.HoldsList start p.words x.mem) (hPrepared : p.HoldsPrepared x.mem)
    (hLeft : ∀ i : Fin A, x.mem (aBase + i) = stageWord j (a i))
    (hPtr : x.regs descriptorPtr = start) (hEnd : x.regs descriptorEnd = start + p.words.length)
    (hOne : x.regs descriptorOne = 1) (hModulus : x.regs 18 = stageModulus j)
    (hDegree : x.regs 19 = stageFieldDegree j) :
    ∃ y, ExecBounded W L fieldSelectorProductsLoop x y (p.time + 2) ∧
      y.regs descriptorPtr = start + p.words.length ∧ y.regs descriptorEnd = start + p.words.length ∧
      y.regs 18 = stageModulus j ∧ y.regs 19 = stageFieldDegree j ∧
      (∀ t : Fin C, y.mem (outBase + t) = stageWord j (p.coefficients a t)) ∧
      (∀ addr, p.OutsideOutputs addr → y.mem addr = x.mem addr) ∧
      ((p.stages = [] → x.regs 2 = A ∧ x.regs 6 = aBase) → y.regs 2 = C ∧ y.regs 6 = outBase) := by
  induction p generalizing start x with
  | done A base =>
    have hend : x.regs descriptorEnd = start := hEnd
    have hstop : ¬ (Cond.lt descriptorPtr descriptorEnd).Holds x := by
      rw [Cond.holds_lt, hPtr, hend]
      exact lt_irrefl _
    exact ⟨x, ExecBounded.loop_exit hstop, hPtr, hEnd, hModulus, hDegree, hLeft,
      fun _ _ => rfl, fun h => h rfl⟩
  | next s tail ih =>
    have hhead : s ∈ (FieldSelectorProductPlan.next s tail).stages := List.mem_cons_self
    have htail (t : FieldSelectorProductStage j) (ht : t ∈ tail.stages) :
        t ∈ (FieldSelectorProductPlan.next s tail).stages := List.mem_cons_of_mem _ ht
    have hsplit : (FieldSelectorProductPlan.next s tail).words = s.descriptor.words ++ tail.words := rfl
    have hEndEq : start + (FieldSelectorProductPlan.next s tail).words.length =
        start + 7 + tail.words.length := by
      rw [hsplit, List.length_append]
      change start + (7 + tail.words.length) = _
      omega
    have hEnds : start + 7 + tail.words.length ≤ L := hEndEq ▸ hLayout.descriptorBelow
    have hEndFit : Fits W (start + 7 + tail.words.length) := hEndEq ▸ hLayout.descriptorFits
    have hLoaded : Block.HoldsList start s.descriptor.words x.mem ∧
        Block.HoldsList (start + 7) tail.words x.mem := Block.holdsList_append_iff.mp (hsplit ▸ hDesc)
    have hcond : (Cond.lt descriptorPtr descriptorEnd).Holds x := by
      rw [Cond.holds_lt, hPtr, hEnd, hEndEq]
      omega
    obtain ⟨b, hb, hbPtr, hbEnd, hbOne, hbModulus, hbDegree, hbSize, hbBase, hbLeft, hbMem⟩ :=
      fieldSelectorProductsBody_execBounded s a hW (hEndFit.of_le (Nat.le_add_right _ _))
        ((Nat.le_add_right _ _).trans hEnds) hLoaded.1 (hLayout.stageFits s hhead)
        (hLayout.preparedDisjoint s hhead s hhead).1 (hLayout.preparedDisjoint s hhead s hhead).2
        hLeft (hPrepared s hhead).1 (hPrepared s hhead).2 hPtr hOne hModulus hDegree
    have hbLayout : tail.Layout W L (start + 7) := by
      refine ⟨hEndFit, hEnds, fun t ht => hLayout.stageFits t (htail t ht), ?_,
        fun t ht u hu => hLayout.preparedDisjoint t (htail t ht) u (htail u hu)⟩
      intro t ht
      have hs := hLayout.descriptorDisjoint t (htail t ht)
      unfold DisjointWords at hs ⊢
      rw [hEndEq] at hs
      exact hs.imp (fun h => h.trans (Nat.le_add_right _ _)) id
    have hbDesc : Block.HoldsList (start + 7) tail.words b.mem := by
      apply hLoaded.2.frame
      intro addr ha hb
      apply hbMem addr
      have hs := hLayout.descriptorDisjoint s hhead
      unfold DisjointWords at hs
      unfold OutsideWords
      rw [hEndEq] at hs
      omega
    have hbPrepared : tail.HoldsPrepared b.mem := by
      intro t ht
      have hsep := hLayout.preparedDisjoint s hhead t (htail t ht)
      have hread := hPrepared t (htail t ht)
      exact ⟨fun i => (hbMem _ (outside_words_of_disjoint hsep.1 i.isLt)).trans (hread.1 i),
        fun i => (hbMem _ (outside_words_of_disjoint hsep.2 i.isLt)).trans (hread.2 i)⟩
    obtain ⟨y, hy, hyPtr, hyEnd, hyModulus, hyDegree, hyOut, hyMem, hyRegs⟩ :=
      ih (a := fieldSelectorRowCoeff a s.right s.rank) hbLayout hbDesc hbPrepared hbLeft
        hbPtr (hbEnd.trans (hEnd.trans hEndEq)) hbOne hbModulus hbDegree
    refine ⟨(y : Data 28), (ExecBounded.loop_iter hcond hb hy).mono ?_, hyPtr.trans hEndEq.symm,
      hyEnd.trans hEndEq.symm, hyModulus, hyDegree, hyOut, ?_, fun _ => hyRegs fun _ => ⟨hbSize, hbBase⟩⟩
    · change _ ≤ s.descriptor.time j + tail.time + 2
      unfold FieldSelectorDescriptor.time
      omega
    · intro addr hOutside
      exact (hyMem addr (fun t ht => hOutside t (htail t ht))).trans (hbMem addr (hOutside s hhead))

/-- Execute each prepared descriptor under the same address frontier. The output of one stage
becomes the next stage's left row. The descriptor block, right operands, and rank grids are
preserved even when nonconsecutive stages reuse output windows. -/
theorem field_selector_products_execBounded {W L j A aBase C outBase start : ℕ} {x : Data 28}
    (p : FieldSelectorProductPlan j A aBase C outBase) (a : Fin A → StageField j)
    (hW : stageFieldDegree j < W) (hLayout : p.Layout W L start)
    (hDesc : Block.HoldsList start p.words x.mem) (hPrepared : p.HoldsPrepared x.mem)
    (hLeft : ∀ i : Fin A, x.mem (aBase + i) = stageWord j (a i))
    (hPtr : x.regs descriptorPtr = start) (hEnd : x.regs descriptorEnd = start + p.words.length)
    (hModulus : x.regs 18 = stageModulus j) (hDegree : x.regs 19 = stageFieldDegree j) :
    ∃ y, ExecBounded W L fieldSelectorProductsCode x y (p.time + 3) ∧
      y.regs descriptorPtr = start + p.words.length ∧ y.regs descriptorEnd = start + p.words.length ∧
      y.regs 18 = stageModulus j ∧ y.regs 19 = stageFieldDegree j ∧
      (∀ t : Fin C, y.mem (outBase + t) = stageWord j (p.coefficients a t)) ∧
      Block.HoldsList start p.words y.mem ∧ p.HoldsPrepared y.mem ∧
      (∀ addr, p.OutsideOutputs addr → y.mem addr = x.mem addr) ∧
      ((p.stages = [] → x.regs 2 = A ∧ x.regs 6 = aBase) → y.regs 2 = C ∧ y.regs 6 = outBase) := by
  let b := x.set descriptorOne 1
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const descriptorOne 1)) x b 1 :=
    ExecBounded.const (fits_one (Nat.zero_lt_of_lt hW).ne')
  obtain ⟨y, hy, hyPtr, hyEnd, hyModulus, hyDegree, hyOut, hyMem, hyRegs⟩ :=
    fieldSelectorProductsLoop_execBounded (x := b) p a hW hLayout hDesc hPrepared hLeft
      ((Data.set_regs_of_ne (show descriptorPtr ≠ descriptorOne by decide) _).trans hPtr)
      ((Data.set_regs_of_ne (show descriptorEnd ≠ descriptorOne by decide) _).trans hEnd)
      (Data.set_regs_self _ _ _)
      ((Data.set_regs_of_ne (show (18 : Fin 28) ≠ descriptorOne by decide) _).trans hModulus)
      ((Data.set_regs_of_ne (show (19 : Fin 28) ≠ descriptorOne by decide) _).trans hDegree)
  have hfinal (h : p.stages = [] → x.regs 2 = A ∧ x.regs 6 = aBase) :
      y.regs 2 = C ∧ y.regs 6 = outBase := hyRegs fun hnil => by
    obtain ⟨hsize, hbase⟩ := h hnil
    exact ⟨(Data.set_regs_of_ne (show (2 : Fin 28) ≠ descriptorOne by decide) _).trans hsize,
      (Data.set_regs_of_ne (show (6 : Fin 28) ≠ descriptorOne by decide) _).trans hbase⟩
  refine ⟨y, (hb.seq hy).mono (by omega : 1 + (p.time + 2) ≤ p.time + 3),
    hyPtr, hyEnd, hyModulus, hyDegree, hyOut, ?_, ?_, hyMem, hfinal⟩
  · intro i
    exact (hyMem _ (fun s hs => outside_words_of_disjoint (hLayout.descriptorDisjoint s hs) i.isLt)).trans (hDesc i)
  · intro s hs
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact (hyMem _ (fun t ht => outside_words_of_disjoint (hLayout.preparedDisjoint t ht s hs).1 i.isLt)).trans
        ((hPrepared s hs).1 i)
    · exact (hyMem _ (fun t ht => outside_words_of_disjoint (hLayout.preparedDisjoint t ht s hs).2 i.isLt)).trans
        ((hPrepared s hs).2 i)

/-- A descriptor chain is ranked by ordinary monomial supports. Each intermediate dictionary
contains the unions from its descriptor, and the right operand represents its supplied factor. -/
inductive FieldSelectorProductPlan.Ranks {X : Type} [DecidableEq X] {j : ℕ} :
    {A aBase C outBase : ℕ} → FieldSelectorProductPlan j A aBase C outBase →
      (Fin A ↪ Finset X) → (Fin C ↪ Finset X) → ((X → F2) → StageField j) → Prop where
  | done {A base : ℕ} (sets : Fin A ↪ Finset X) :
      Ranks (.done A base) sets sets (fun _ => 1)
  | next {C outBase : ℕ} {s : FieldSelectorProductStage j}
      {tail : FieldSelectorProductPlan j s.descriptor.C s.descriptor.outBase C outBase}
      {left : Fin s.descriptor.A ↪ Finset X} {middle : Fin s.descriptor.C ↪ Finset X}
      {out : Fin C ↪ Finset X} (right : Fin s.descriptor.B → Finset X)
      {factor rest : (X → F2) → StageField j}
      (hFactor : ∀ x, factor x = ∑ v : Fin s.descriptor.B, cubeMono (right v) x • s.right v)
      (hRank : ∀ u v, middle (s.rank (finProdFinEquiv (u, v))) = left u ∪ right v)
      (hTail : Ranks tail middle out rest) :
      Ranks (.next s tail) left out (fun x => factor x * rest x)

private theorem fieldSelectorRowCoeff_expansion {X : Type} [Fintype X] [DecidableEq X]
    {j A B C : ℕ} (left : Fin A → Finset X) (right : Fin B → Finset X) (out : Fin C ↪ Finset X)
    (a : Fin A → StageField j) (b : Fin B → StageField j) (rank : Fin (A * B) → Fin C)
    (hRank : ∀ u v, out (rank (finProdFinEquiv (u, v))) = left u ∪ right v)
    (f g : (X → F2) → StageField j)
    (ha : ∀ x, f x = ∑ u : Fin A, cubeMono (left u) x • a u)
    (hb : ∀ x, g x = ∑ v : Fin B, cubeMono (right v) x • b v)
    (x : X → F2) :
    f x * g x = ∑ t : Fin C, cubeMono (out t) x • fieldSelectorRowCoeff a b rank t := by
  have hCoeff := fieldSelectorUnionCoeff_eq_cubeCoeff left right a b f g ha hb
  let term (t : Finset X) := cubeMono t x • fieldSelectorUnionCoeff left right a b t
  have hZero (t : Finset X) (ht : t ∉ (univ : Finset (Fin C)).map out) : term t = 0 := by
    have hn (u : Fin A) (v : Fin B) : left u ∪ right v ≠ t := by
      intro he
      exact ht (mem_map.mpr ⟨rank (finProdFinEquiv (u, v)), mem_univ _, (hRank u v).trans he⟩)
    simp [term, fieldSelectorUnionCoeff, hn]
  calc
    f x * g x = ∑ t : Finset X, term t := by
      simpa only [term, hCoeff] using BooleanCube.eq_sum_cubeMono_smul_cubeCoeff (fun x => f x * g x) x
    _ = ∑ t ∈ (univ : Finset (Fin C)).map out, term t :=
      (sum_subset (subset_univ _) (fun t _ ht => hZero t ht)).symm
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro t _
      unfold term
      rw [hCoeff, fieldSelectorRowCoeff_eq_cubeCoeff left right out a b rank hRank f g ha hb]

/-- Compose the expansions corresponding to the prepared rank descriptions. -/
theorem FieldSelectorProductPlan.Ranks.expansion {X : Type} [Fintype X] [DecidableEq X]
    {j A aBase C outBase : ℕ} {p : FieldSelectorProductPlan j A aBase C outBase}
    {left : Fin A ↪ Finset X} {out : Fin C ↪ Finset X} {factors : (X → F2) → StageField j}
    (h : p.Ranks left out factors) (a : Fin A → StageField j) (f : (X → F2) → StageField j)
    (ha : ∀ x, f x = ∑ u : Fin A, cubeMono (left u) x • a u) (x : X → F2) :
    f x * factors x = ∑ t : Fin C, cubeMono (out t) x • p.coefficients a t := by
  induction h generalizing f with
  | done => simpa only [mul_one, coefficients] using ha x
  | @next C outBase s tail left middle out right factor rest hFactor hRank _ ih =>
    rw [← mul_assoc]
    exact ih (fieldSelectorRowCoeff a s.right s.rank) (fun x => f x * factor x)
      (fieldSelectorRowCoeff_expansion left right middle a s.right s.rank hRank f factor ha hFactor)

/-- The final row consists of the coefficients of the pointwise product of the initial function
and every supplied factor, ranked by the final dictionary. -/
theorem FieldSelectorProductPlan.Ranks.coefficient {X : Type} [Fintype X] [DecidableEq X]
    {j A aBase C outBase : ℕ} {p : FieldSelectorProductPlan j A aBase C outBase}
    {left : Fin A ↪ Finset X} {out : Fin C ↪ Finset X} {factors : (X → F2) → StageField j}
    (h : p.Ranks left out factors) (a : Fin A → StageField j) (f : (X → F2) → StageField j)
    (ha : ∀ x, f x = ∑ u : Fin A, cubeMono (left u) x • a u) (t : Fin C) :
    p.coefficients a t = cubeCoeff (fun x => f x * factors x) (out t) := by
  classical
  let full (u : Finset X) : StageField j :=
    if hu : u ∈ Set.range out then p.coefficients a hu.choose else 0
  have hfull (r : Fin C) : full (out r) = p.coefficients a r := by
    have hr : out r ∈ Set.range out := ⟨r, rfl⟩
    unfold full
    rw [dite_eq_left hr, out.injective hr.choose_spec]
  have heval (x : X → F2) : f x * factors x = ∑ u : Finset X, cubeMono u x • full u := by
    rw [h.expansion a f ha x]
    calc
      _ = ∑ u ∈ (univ : Finset (Fin C)).map out, cubeMono u x • full u := by
        rw [sum_map]
        exact sum_congr rfl fun r _ => by rw [hfull r]
      _ = _ := by
        refine sum_subset (subset_univ _) fun u _ hu => ?_
        have hn : u ∉ Set.range out := by
          rintro ⟨r, rfl⟩
          exact hu (mem_map.mpr ⟨r, mem_univ _, rfl⟩)
        unfold full
        rw [dite_eq_right hn, smul_zero]
  have he := BooleanCube.eq_cubeCoeff_of_eq_sum full heval
  exact (hfull t).symm.trans (congrFun he (out t))

end DesignPIR.Lib.SummariesAlt
