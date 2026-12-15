import DesignPIR.Lib.RTwoTime.DirectEntryGenerator

/-! Bounded emission of the widened traversal's eight-word instructions. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM SummariesAlt Tables
open EntryGeneratorRegs

open private emit_entry_record_exec generator_emit_record_bounded
  from DesignPIR.Lib.SummariesAlt.EntryInterpreter

/-- The traversal's instruction writer takes the fields directly from these registers. -/
def directInstructionRegisters (x : Data 64) : Fin 8 → ℕ :=
  ![x.regs 18, x.regs 14, x.regs 19, x.regs 20, x.regs 26, x.regs 21, x.regs 22, x.regs 23]

/-- The writer advances the cursor by one instruction and leaves every other register unchanged. -/
theorem direct_emit_record_exec {W L : ℕ} {x : Data 64} (hone : x.regs 27 = 1)
    (hfit : Fits W (x.regs 9 + 8)) (hbelow : x.regs 9 + 8 ≤ L) :
    ∃ y, ExecBounded W L (directEntryRecordCode.rename directReg) x y 16 ∧
      y.regs 9 = x.regs 9 + 8 ∧ directFieldsAt y.mem (x.regs 9) (directInstructionRegisters x) ∧
      FrameWords x y (x.regs 9) 8 ∧ (∀ i : Fin 64, i ≠ 9 → y.regs i = x.regs i) := by
  obtain ⟨z, ⟨m, hm, hz⟩, hEnd, hWords, hFrame, hRegs⟩ :=
    emit_entry_record_exec (x := x.comap directReg) hone hfit
  let Q (a : Data 50) :=
    a.regs streamNext = (x.comap directReg).regs streamNext + 8 ∧
      directFieldsAt a.mem (x.regs 9) (directInstructionRegisters x) ∧
      FrameWords (x.comap directReg) a (x.regs 9) 8 ∧
      ∀ i : Fin 50, i ≠ streamNext → a.regs i = (x.comap directReg).regs i
  obtain ⟨y, hy, ⟨hyEnd, hyWords, hyFrame, hyRegs⟩, hyBank⟩ :=
    TreeMain.execBounded_rename_post (x := x) (Q := Q) (Fin.castAdd_injective 50 14)
      ⟨z, ⟨m, hm, generator_emit_record_bounded hz hone hbelow⟩, hEnd, hWords, hFrame, hRegs⟩
  refine ⟨y, hy, hyEnd, hyWords, hyFrame, ?_⟩
  intro i hi
  by_cases h : i.val < 50
  · let j : Fin 50 := ⟨i.val, h⟩
    have hj : directReg j = i := Fin.ext rfl
    have hjne : j ≠ streamNext := fun he => hi (he ▸ hj).symm
    exact hj ▸ hyRegs j hjne
  · apply hyBank
    intro j hj
    have hValue : j.val = i.val := congrArg (fun u : Fin 64 => u.val) hj
    have := j.isLt
    omega

/-- Registers shared by the traversal invariant and the emission branches. -/
def DirectEmitStable (i : Fin 64) : Prop :=
  i ∈ ([1, 6, 7, 8, 10, 27, 28, 29, 30, 32, 34, 55] : List (Fin 64))

instance (i : Fin 64) : Decidable (DirectEmitStable i) := by
  unfold DirectEmitStable
  infer_instance

/-- A terminal instruction is followed by the stack pop, with only the stream modified. -/
structure DirectEmitPopPost (x y : Data 64) (row : Fin 8 → ℕ) : Prop where
  stream : y.regs 9 = x.regs 9 + 8
  frame : y.regs 11 = if x.regs 7 < x.regs 11 then x.regs 11 - 8 else x.regs 11
  running : y.regs 35 = if x.regs 7 < x.regs 11 then x.regs 35 else 0
  words : directFieldsAt y.mem (x.regs 9) row
  memory : FrameWords x y (x.regs 9) 8
  regs : ∀ i : Fin 64, DirectEmitStable i → y.regs i = x.regs i

/-- A lowering instruction leaves its current frame at phase two. -/
structure DirectEmitResumePost (x y : Data 64) (row : Fin 8 → ℕ) : Prop where
  stream : y.regs 9 = x.regs 9 + 8
  frame : y.regs 11 = x.regs 11
  running : y.regs 35 = x.regs 35
  words : directFieldsAt y.mem (x.regs 9) row
  frame_words : directFieldsAt y.mem (x.regs 11) (directFrameRegisterWords (x.set 15 2))
  memory : EntryFrame (x.regs 11) 8 (x.regs 9) 8 x y
  regs : ∀ i : Fin 64, DirectEmitStable i → y.regs i = x.regs i

private theorem directFrameWords_congr {x y : Data 64}
    (h : ∀ i ∈ ([12, 13, 14, 15, 16, 17, 50, 51] : List (Fin 64)), y.regs i = x.regs i) :
    directFrameRegisterWords y = directFrameRegisterWords x := by
  funext i
  fin_cases i <;> exact h _ (by decide)

/-- Emit the current instruction and write the phase-two frame in its original slot. -/
theorem direct_emit_and_resume_exec {W L : ℕ} {x : Data 64}
    (hone : x.regs 27 = 1) (htwo : x.regs 29 = 2)
    (hStreamFit : Fits W (x.regs 9 + 8)) (hFrameFit : Fits W (x.regs 11 + 8))
    (hStreamBelow : x.regs 9 + 8 ≤ L) (hFrameBelow : x.regs 11 + 8 ≤ L)
    (hSep : DisjointWords (x.regs 9) 8 (x.regs 11) 8) :
    ∃ y, ExecBounded W L directEmitAndResumeCode x y 35 ∧
      DirectEmitResumePost x y (directInstructionRegisters x) := by
  obtain ⟨a, ha, haEnd, haWords, haFrame, haRegs⟩ := direct_emit_record_exec hone hStreamFit hStreamBelow
  let s := a.set 15 (a.regs 29)
  have hs : ExecBounded (B := Basis.standard) W L (.op (.copy 15 29)) a s 1 := ExecBounded.copy
  have hsReg (i : Fin 64) (h9 : i ≠ 9) (h15 : i ≠ 15) : s.regs i = x.regs i :=
    (Data.set_regs_of_ne h15 _).trans (haRegs i h9)
  have hsFrame := hsReg 11 (by decide) (by decide)
  have hsOne := (hsReg 27 (by decide) (by decide)).trans hone
  have hsTwo := (haRegs 29 (by decide)).trans htwo
  obtain ⟨y, hy, hyFrameWords, hyFrame, hyRegs⟩ := direct_write_frame_exec (x := s) (L := L) hsOne
    (by rwa [show s.regs (directReg frame) = x.regs 11 from hsFrame])
    (by rwa [show s.regs (directReg frame) = x.regs 11 from hsFrame])
  have hFrameData : directFrameRegisterWords s = directFrameRegisterWords (x.set 15 2) := by
    apply directFrameWords_congr
    intro i hI
    by_cases h15 : i = 15
    · subst i
      exact (Data.set_regs_self ..).trans (hsTwo.trans (Data.set_regs_self ..).symm)
    · have h9 : i ≠ 9 := fun he => (by decide : (9 : Fin 64) ∉ _) (he ▸ hI)
      exact (hsReg i h9 h15).trans (Data.set_regs_of_ne h15 _).symm
  refine ⟨y, ha.seq (hs.seq hy), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hyRegs 9 (by decide)).trans ((Data.set_regs_of_ne (by decide) _).trans haEnd)
  · exact (hyRegs 11 (by decide)).trans hsFrame
  · exact (hyRegs 35 (by decide)).trans (hsReg 35 (by decide) (by decide))
  · intro i
    have hSwap : DisjointWords (x.regs 11) 8 (x.regs 9) 8 := hSep.symm
    have hOutside := outside_words_of_disjoint (j := i.val) hSwap i.isLt
    rw [hyFrame _ (by rw [show s.regs (directReg frame) = x.regs 11 from hsFrame]; exact hOutside)]
    exact haWords i
  · rwa [show s.regs (directReg frame) = x.regs 11 from hsFrame, hFrameData] at hyFrameWords
  · intro p hp hf
    rw [hyFrame p (by rwa [show s.regs (directReg frame) = x.regs 11 from hsFrame]),
      show s.mem = a.mem from rfl, haFrame p hf]
  · intro i hi
    have hne : ∀ j : Fin 64, DirectEmitStable j → j ≠ 9 ∧ j ≠ 15 ∧ j ≠ 24 := by decide
    exact (hyRegs i (hne i hi).2.2).trans (hsReg i (hne i hi).1 (hne i hi).2.1)

private theorem execBoundedExact_append {B : Basis} {r W L n m : ℕ}
    {last tail : Code B r} {x y z : Data r} (cs : List (Code B r))
    (head : ExecBoundedExact W L (cs.foldr Code.seq last) x y n)
    (rest : ExecBoundedExact W L tail y z m) :
    ExecBoundedExact W L (cs.foldr Code.seq (.seq last tail)) x z (n + m) := by
  induction cs generalizing x n with
  | nil => exact .seq head rest
  | cons op cs ih =>
    cases head with
    | seq hOp hTail => simpa only [Nat.add_assoc, List.foldr_cons] using
        (ExecBoundedExact.seq hOp (ih hTail))

private theorem execBounded_append {B : Basis} {r W L T₁ T₂ : ℕ}
    {last tail : Code B r} {x y z : Data r} (cs : List (Code B r))
    (head : ExecBounded W L (cs.foldr Code.seq last) x y T₁)
    (rest : ExecBounded W L tail y z T₂) :
    ExecBounded W L (cs.foldr Code.seq (.seq last tail)) x z (T₁ + T₂) := by
  obtain ⟨n, hn, h⟩ := head
  obtain ⟨m, hm, p⟩ := rest
  exact ⟨n + m, Nat.add_le_add hn hm, execBoundedExact_append cs h p⟩

private def emitQueryPrefix : List (Code Basis.standard 64) :=
  [.op (.copy 18 28), .op (.copy 19 13), .op (.copy 20 50), .op (.copy 26 28),
    .op (.copy 21 28), .op (.copy 22 28)]

private def emitQuerySetup : Code Basis.standard 64 :=
  emitQueryPrefix.foldr Code.seq (.op (.copy 23 28))

private def emitChildPrefix : List (Code Basis.standard 64) :=
  [.op (.copy 18 27), .op (.copy 19 14), .op (.bin .add 20 21 30)]

private def emitChildSetup : Code Basis.standard 64 :=
  emitChildPrefix.foldr Code.seq (.op (.copy 26 28))

private def emitBasePrefix : List (Code Basis.standard 64) :=
  [.op (.const 18 3), .op (.copy 19 28), .op (.copy 20 28), .op (.copy 26 28),
    .op (.copy 21 28), .op (.copy 22 28)]

private def emitBaseSetup : Code Basis.standard 64 :=
  emitBasePrefix.foldr Code.seq (.op (.copy 23 28))

private def emitTermPrefix : List (Code Basis.standard 64) :=
  [.op (.copy 18 29), .op (.bin .add 19 14 29), .op (.copy 20 17)]

private def emitTermSetup : Code Basis.standard 64 :=
  emitTermPrefix.foldr Code.seq (.op (.bin .add 26 14 27))

private def emitThenPop : Code Basis.standard 64 :=
  .seq (directEntryRecordCode.rename directReg) directPopFrameCode

private def EmitSetupKeep (i : Fin 64) : Prop :=
  DirectEmitStable i ∨ i ∈ ([9, 11, 35] : List (Fin 64))

private instance (i : Fin 64) : Decidable (EmitSetupKeep i) := by
  unfold EmitSetupKeep
  infer_instance

private theorem emitReadyThenPop_bounded {W L : ℕ} {x : Data 64}
    (hone : x.regs 27 = 1) (hzero : x.regs 28 = 0) (height : x.regs 34 = 8)
    (hFrameFit : Fits W (x.regs 11)) (hStreamFit : Fits W (x.regs 9 + 8))
    (hStreamBelow : x.regs 9 + 8 ≤ L) :
    ∃ y, ExecBounded W L emitThenPop x y 19 ∧
      DirectEmitPopPost x y (directInstructionRegisters x) := by
  obtain ⟨a, ha, haNext, haWords, haFrame, haRegs⟩ := direct_emit_record_exec hone hStreamFit hStreamBelow
  have haF := haRegs 11 (by decide)
  have haB := haRegs 7 (by decide)
  have haR := haRegs 35 (by decide)
  obtain ⟨y, hy, hyMem, hyF, hyR, hyRegs⟩ := direct_pop_frame_exec (L := L)
    ((haRegs 34 (by decide)).trans height) ((haRegs 28 (by decide)).trans hzero) (haF.symm ▸ hFrameFit)
  refine ⟨y, ha.seq hy, ⟨(hyRegs 9 (by decide) (by decide)).trans haNext, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rwa [haF, haB] at hyF
  · rwa [haF, haB, haR] at hyR
  · exact hyMem.symm ▸ haWords
  · intro p hp
    rw [hyMem, haFrame p hp]
  · intro i hi
    have h : ∀ j : Fin 64, DirectEmitStable j → j ≠ 9 ∧ j ≠ 11 ∧ j ≠ 35 := by decide
    exact (hyRegs i (h i hi).2.1 (h i hi).2.2).trans (haRegs i (h i hi).1)

private theorem popPost_of_setup {x a y : Data 64} {row : Fin 8 → ℕ}
    (hMem : a.mem = x.mem) (hReg : ∀ i : Fin 64, EmitSetupKeep i → a.regs i = x.regs i)
    (hWords : directInstructionRegisters a = row)
    (hy : DirectEmitPopPost a y (directInstructionRegisters a)) :
    DirectEmitPopPost x y row := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi => (hy.regs i hi).trans (hReg i (Or.inl hi))⟩
  · simpa only [hReg 9 (by decide)] using hy.stream
  · simpa only [hReg 7 (by decide), hReg 11 (by decide)] using hy.frame
  · simpa only [hReg 7 (by decide), hReg 11 (by decide), hReg 35 (by decide)] using hy.running
  · simpa only [hReg 9 (by decide), hWords] using hy.words
  · intro p hp
    rw [hy.memory p (by rwa [hReg 9 (by decide)]), hMem]

private theorem resumePost_of_setup {x a y : Data 64} {row : Fin 8 → ℕ}
    (hMem : a.mem = x.mem) (hReg : ∀ i : Fin 64, EmitSetupKeep i → a.regs i = x.regs i)
    (hWords : directInstructionRegisters a = row)
    (hFrame : directFrameRegisterWords (a.set 15 2) = directFrameRegisterWords (x.set 15 2))
    (hy : DirectEmitResumePost a y (directInstructionRegisters a)) :
    DirectEmitResumePost x y row := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi => (hy.regs i hi).trans (hReg i (Or.inl hi))⟩
  · simpa only [hReg 9 (by decide)] using hy.stream
  · exact hy.frame.trans (hReg 11 (by decide))
  · exact hy.running.trans (hReg 35 (by decide))
  · simpa only [hReg 9 (by decide), hWords] using hy.words
  · simpa only [hReg 11 (by decide), hFrame] using hy.frame_words
  · intro p hp hf
    rw [hy.memory p (by rwa [hReg 11 (by decide)]) (by rwa [hReg 9 (by decide)]), hMem]

/-- Emit a query with independent low and high mask words and pop the traversal frame. -/
theorem direct_emit_query_exec {W L : ℕ} {x : Data 64} (hc : DirectEntryConstants x)
    (hFrameFit : Fits W (x.regs 11)) (hStreamFit : Fits W (x.regs 9 + 8))
    (hStreamBelow : x.regs 9 + 8 ≤ L) :
    ∃ y, ExecBounded W L directEmitQueryCode x y 26 ∧
      DirectEmitPopPost x y ![0, x.regs 14, x.regs 13, x.regs 50, 0, 0, 0, 0] := by
  let a := ((((((x.set 18 0).set 19 (x.regs 13)).set 20 (x.regs 50)).set 26 0).set 21 0).set 22 0).set 23 0
  have ha : ExecWithin W emitQuerySetup x a 7 := by
    simp only [emitQuerySetup, emitQueryPrefix, List.foldr_cons, List.foldr_nil]
    wram_exec [hc.zero]
  have ha := ExecBounded.of_execWithin_regOnly (L := L) (by decide) ha
  have hReg (i : Fin 64) (hi : EmitSetupKeep i) : a.regs i = x.regs i :=
    ha.regs_eq ((by decide : ∀ i : Fin 64, EmitSetupKeep i → emitQuerySetup.Preserves i) i hi)
  obtain ⟨y, hy, hyPost⟩ := emitReadyThenPop_bounded (L := L)
    ((hReg 27 (by decide)).trans hc.one) ((hReg 28 (by decide)).trans hc.zero)
    ((hReg 34 (by decide)).trans hc.eight) (by rwa [hReg 11 (by decide)])
    (by rwa [hReg 9 (by decide)]) (by rwa [hReg 9 (by decide)])
  refine ⟨y, ?_, popPost_of_setup (x := x) (a := a) rfl hReg rfl hyPost⟩
  exact execBounded_append (last := .op (.copy 23 28)) emitQueryPrefix ha hy

/-- Emit the selected child evaluation and pop the traversal frame. -/
theorem direct_finish_child_exec {W L : ℕ} {x : Data 64} (hc : DirectEntryConstants x)
    (hArgFit : Fits W (x.regs 21 + 4)) (hFrameFit : Fits W (x.regs 11))
    (hStreamFit : Fits W (x.regs 9 + 8)) (hStreamBelow : x.regs 9 + 8 ≤ L) :
    ∃ y, ExecBounded W L directFinishChildCode x y 23 ∧
      DirectEmitPopPost x y ![1, x.regs 14, x.regs 14, x.regs 21 + 4, 0,
        x.regs 21, x.regs 22, x.regs 23] := by
  let a := (((x.set 18 1).set 19 (x.regs 14)).set 20 (x.regs 21 + 4)).set 26 0
  have ha : ExecWithin W emitChildSetup x a 4 := by
    simp only [emitChildSetup, emitChildPrefix, List.foldr_cons, List.foldr_nil]
    wram_exec [hc.one, hc.zero, hc.four, hArgFit]
  have ha := ExecBounded.of_execWithin_regOnly (L := L) (by decide) ha
  have hReg (i : Fin 64) (hi : EmitSetupKeep i) : a.regs i = x.regs i :=
    ha.regs_eq ((by decide : ∀ i : Fin 64, EmitSetupKeep i → emitChildSetup.Preserves i) i hi)
  obtain ⟨y, hy, hyPost⟩ := emitReadyThenPop_bounded (L := L)
    ((hReg 27 (by decide)).trans hc.one) ((hReg 28 (by decide)).trans hc.zero)
    ((hReg 34 (by decide)).trans hc.eight) (by rwa [hReg 11 (by decide)])
    (by rwa [hReg 9 (by decide)]) (by rwa [hReg 9 (by decide)])
  refine ⟨y, ?_, popPost_of_setup (x := x) (a := a) rfl hReg rfl hyPost⟩
  exact execBounded_append (last := .op (.copy 26 28)) emitChildPrefix ha hy

/-- Clear the destination and leave the lowering frame ready to visit its first term. -/
theorem direct_finish_base_exec {W L : ℕ} {x : Data 64} (hc : DirectEntryConstants x)
    (hThree : Fits W 3) (hStreamFit : Fits W (x.regs 9 + 8)) (hFrameFit : Fits W (x.regs 11 + 8))
    (hStreamBelow : x.regs 9 + 8 ≤ L) (hFrameBelow : x.regs 11 + 8 ≤ L)
    (hSep : DisjointWords (x.regs 9) 8 (x.regs 11) 8) :
    ∃ y, ExecBounded W L directFinishBaseCode x y 42 ∧
      DirectEmitResumePost x y ![3, x.regs 14, 0, 0, 0, 0, 0, 0] := by
  let a := ((((((x.set 18 3).set 19 0).set 20 0).set 26 0).set 21 0).set 22 0).set 23 0
  have ha : ExecWithin W emitBaseSetup x a 7 := by
    simp only [emitBaseSetup, emitBasePrefix, List.foldr_cons, List.foldr_nil]
    wram_exec [hc.zero, hThree]
  have ha := ExecBounded.of_execWithin_regOnly (L := L) (by decide) ha
  have hReg (i : Fin 64) (hi : EmitSetupKeep i) : a.regs i = x.regs i :=
    ha.regs_eq ((by decide : ∀ i : Fin 64, EmitSetupKeep i → emitBaseSetup.Preserves i) i hi)
  obtain ⟨y, hy, hyPost⟩ := direct_emit_and_resume_exec (L := L)
    ((hReg 27 (by decide)).trans hc.one) ((hReg 29 (by decide)).trans hc.two)
    (by rwa [hReg 9 (by decide)]) (by rwa [hReg 11 (by decide)]) (by rwa [hReg 9 (by decide)])
    (by rwa [hReg 11 (by decide)]) (by rwa [hReg 9 (by decide), hReg 11 (by decide)])
  have hFrame : directFrameRegisterWords (a.set 15 2) = directFrameRegisterWords (x.set 15 2) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨y, ?_, resumePost_of_setup (x := x) (a := a) rfl hReg rfl hFrame hyPost⟩
  exact execBounded_append (last := .op (.copy 23 28)) emitBasePrefix ha hy

/-- Apply the selected Horner term and leave the lowering frame ready to visit the next term. -/
theorem direct_finish_term_exec {W L : ℕ} {x : Data 64} (hc : DirectEntryConstants x)
    (hArgFit : Fits W (x.regs 14 + 2)) (hStreamFit : Fits W (x.regs 9 + 8))
    (hFrameFit : Fits W (x.regs 11 + 8)) (hStreamBelow : x.regs 9 + 8 ≤ L)
    (hFrameBelow : x.regs 11 + 8 ≤ L) (hSep : DisjointWords (x.regs 9) 8 (x.regs 11) 8) :
    ∃ y, ExecBounded W L directFinishTermCode x y 39 ∧
      DirectEmitResumePost x y ![2, x.regs 14, x.regs 14 + 2, x.regs 17, x.regs 14 + 1,
        x.regs 21, x.regs 22, x.regs 23] := by
  let a := (((x.set 18 2).set 19 (x.regs 14 + 2)).set 20 (x.regs 17)).set 26 (x.regs 14 + 1)
  have hArgFit' : Fits W (x.regs 14 + 1) := hArgFit.of_le (by omega)
  have ha : ExecWithin W emitTermSetup x a 4 := by
    simp only [emitTermSetup, emitTermPrefix, List.foldr_cons, List.foldr_nil]
    wram_exec [hc.one, hc.two, hArgFit, hArgFit']
  have ha := ExecBounded.of_execWithin_regOnly (L := L) (by decide) ha
  have hReg (i : Fin 64) (hi : EmitSetupKeep i) : a.regs i = x.regs i :=
    ha.regs_eq ((by decide : ∀ i : Fin 64, EmitSetupKeep i → emitTermSetup.Preserves i) i hi)
  obtain ⟨y, hy, hyPost⟩ := direct_emit_and_resume_exec (L := L)
    ((hReg 27 (by decide)).trans hc.one) ((hReg 29 (by decide)).trans hc.two)
    (by rwa [hReg 9 (by decide)]) (by rwa [hReg 11 (by decide)]) (by rwa [hReg 9 (by decide)])
    (by rwa [hReg 11 (by decide)]) (by rwa [hReg 9 (by decide), hReg 11 (by decide)])
  have hFrame : directFrameRegisterWords (a.set 15 2) = directFrameRegisterWords (x.set 15 2) := by
    funext i
    fin_cases i <;> rfl
  refine ⟨y, ?_, resumePost_of_setup (x := x) (a := a) rfl hReg rfl hFrame hyPost⟩
  exact execBounded_append (last := .op (.bin .add 26 14 27)) emitTermPrefix ha hy

end DesignPIR.Lib.RTwoTime
