import DesignPIR.Lib.SummariesAlt.EntryInterpreterBounded
import DesignPIR.Lib.RTwoTime.DirectEntryGenerator

/-! Evaluate a packed entry stream with a two-word query mask. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.Lib.Summaries DesignPIR.Lib.SummariesAlt
  DesignPIR.Lib.RamKit DesignPIR.Lib.Tables EntryRegs

set_option autoImplicit false

open private entryReadCode_bounded entryChildCode_bounded entryHornerCode_bounded
  from DesignPIR.Lib.SummariesAlt.EntryInterpreterBounded

/-- Argument and result registers in the two-word entry oracle's bank. -/
structure DirectEntryOracleRegs (r : ℕ) where
  maskLow : Fin r
  maskHigh : Fin r
  result : Fin r

/-- An entry oracle runs below the interpreter's frontier. Its memory frame
excludes its own scratch region, and stack writes preserve its invariant. -/
structure DirectEntryOracleSpecBounded {r top : ℕ}
    (W L cap cost oracleBase oracleWords stack stackWords : ℕ)
    (oracle : Code Basis.standard r) (slots : DirectEntryOracleRegs r) (values : StageEntries top)
    (invariant : Data r → Prop) : Prop where
  exec : ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth top))), invariant x → u.card ≤ cap →
    ∃ y, ExecBounded W L oracle
      ((x.set slots.maskLow (entryMask u % 2 ^ W)).set slots.maskHigh (entryMask u / 2 ^ W)) y cost ∧
      y.regs slots.result = stageWord top (values u) ∧ invariant y ∧ FrameWords x y oracleBase oracleWords
  store : ∀ (x : Data r) {p v : ℕ}, invariant x → stack ≤ p → p < stack + stackWords →
    Fits W v → invariant (x.write p v)

private def directEntryQueryCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 32) :=
  .seq (.op (.copy (entryOracleBank r slots.maskLow) a)) <|
  .seq (.op (.copy (entryOracleBank r slots.maskHigh) b)) <|
  .seq (oracle.rename (entryOracleBank r)) (.op (.copy result (entryOracleBank r slots.result)))

private def directEntryDispatchCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 32) :=
  .branch (.eq tag zero) (directEntryQueryCode oracle slots)
    (.branch (.eq tag one) entryChildCode
      (.branch (.eq tag two) entryHornerCode (.op (.const result 0))))

private def directEntryInstructionCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 32) :=
  .seq entryReadCode (.seq (directEntryDispatchCode oracle slots) entryStoreCode)

/-- Registers 0–2 hold the stream start, exclusive end, and stack base. The
interpreter returns the first stack word in register 3. Each query copies the
low and high masks from record fields 2 and 3 into the oracle bank. -/
def directEntryInterpreterCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : DirectEntryOracleRegs r) : Code Basis.standard (r + 32) :=
  .seq (.op (.const zero 0)) <|
  .seq (.op (.const one 1)) <|
  .seq (.op (.const two 2)) <|
  .seq (.loop (.lt cursor streamEnd) (directEntryInstructionCode oracle slots)) (.op (.load result stackBase))

private theorem directEntryQueryCode_bounded {r W L top cap cost oracleBase oracleWords stack stackWords : ℕ}
    {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : DirectEntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots
      values invariant)
    (u : Finset (Fin (lagrangeWidth top))) (hu : u.card ≤ cap)
    (hx : invariant (x.comap (entryOracleBank r)))
    (hlo : x.regs a = entryMask u % 2 ^ W) (hhi : x.regs b = entryMask u / 2 ^ W) :
    ∃ y, ExecBounded W L (directEntryQueryCode oracle slots) x y (cost + 3) ∧
      y.regs result = stageWord top (values u) ∧ invariant (y.comap (entryOracleBank r)) ∧
      FrameWords x y oracleBase oracleWords ∧
      ∀ i : Fin (r + 32), i.val < 32 → i ≠ result → y.regs i = x.regs i := by
  let bank := entryOracleBank r
  let low := x.set (bank slots.maskLow) (x.regs a)
  let both := low.set (bank slots.maskHigh) (low.regs b)
  have hb : low.regs b = x.regs b := Data.set_regs_of_ne
    ((entry_oracle_bank_ne (show 7 < 32 by decide) slots.maskLow).symm) _
  have hc : both.comap bank =
      ((x.comap bank).set slots.maskLow (entryMask u % 2 ^ W)).set slots.maskHigh (entryMask u / 2 ^ W) := by
    dsimp only [both]
    rw [Data.comap_set (entry_oracle_bank_injective r), hb, hhi]
    dsimp only [low]
    rw [Data.comap_set (entry_oracle_bank_injective r), hlo]
  obtain ⟨z, hz, ⟨hResult, hInv, hFrame⟩, hRegs⟩ :=
    TreeMain.execBounded_rename_post (entry_oracle_bank_injective r)
      (x := both) (Q := fun y => y.regs slots.result = stageWord top (values u) ∧
        invariant y ∧ FrameWords (x.comap bank) y oracleBase oracleWords)
      (hc.symm ▸ h.exec (x.comap bank) u hx hu)
  let y := z.set result (z.regs (bank slots.result))
  refine ⟨y, ?_, (Data.set_regs_self ..).trans hResult, ?_, hFrame, ?_⟩
  · unfold directEntryQueryCode
    exact (ExecBounded.copy.seq (ExecBounded.copy.seq (hz.seq ExecBounded.copy))).mono (by omega)
  · dsimp only [y]
    rwa [Data.comap_set_of_forall_ne _ _ _ (entry_oracle_bank_ne (show 3 < 32 by decide))]
  · intro i hi hir
    rw [show y.regs i = z.regs i from Data.set_regs_of_ne hir _, hRegs i (entry_oracle_bank_ne hi)]
    exact (Data.set_regs_of_ne (entry_oracle_bank_ne hi slots.maskHigh).symm _).trans
      (Data.set_regs_of_ne (entry_oracle_bank_ne hi slots.maskLow).symm _)

private theorem directEntryDispatchCode_bounded {r W L top cap cost oracleBase oracleWords stack stackWords : ℕ}
    {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : DirectEntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (ins : EntryInstruction top) (hi : ins.Valid cap stackWords) (hW : stageFieldDegree top < W)
    (hstack : x.regs stackBase = stack) (hstackFit : Fits W (stack + stackWords))
    (hstackBound : stack + stackWords ≤ L)
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hzero : x.regs zero = 0) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hheader : ∀ k, x.regs (entryHeaderReg r k) = directEntryInstructionWords W ins k)
    (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecBounded W L (directEntryDispatchCode oracle slots) x y
        (entryInstructionCost top - 20 + ins.queries * cost) ∧
      y.regs result = ins.value values (fun k => x.mem (stack + k)) ∧
      invariant (y.comap (entryOracleBank r)) ∧ FrameWords x y oracleBase oracleWords ∧
      ∀ i : Fin (r + 32), i.val < 16 → i ≠ tmp → i ≠ result → i ≠ tag → y.regs i = x.regs i := by
  have hTag := hheader (0 : Fin 8)
  have hDst := hheader (1 : Fin 8)
  have hA := hheader (2 : Fin 8)
  have hB := hheader (3 : Fin 8)
  have hC := hheader (4 : Fin 8)
  have hDegree := hheader (5 : Fin 8)
  have hMod := hheader (6 : Fin 8)
  have hPoint := hheader (7 : Fin 8)
  have hAddr (k : ℕ) (hk : k < stackWords) : Fits W (stack + k) := hstackFit.of_le (by omega)
  have hBound (k : ℕ) (hk : k < stackWords) : stack + k < L :=
    (Nat.add_lt_add_left hk _).trans_le hstackBound
  have hTop (j : ℕ) (hj : j ≤ top) : stageFieldDegree j ≤ stageFieldDegree top := by
    unfold stageFieldDegree
    omega
  unfold directEntryDispatchCode
  cases ins with
  | query d u =>
    have hcond : (Cond.eq tag zero).Holds x := hTag.trans hzero.symm
    obtain ⟨y, hy, hyRes, hyInv, hyMem, hyRegs⟩ := directEntryQueryCode_bounded h u hi.2 hx hA hB
    refine ⟨y, (ExecBounded.branch_pos (neg := _) hcond hy).mono ?_, hyRes, hyInv, hyMem,
      fun i hlt _ hr _ => hyRegs i (by omega) hr⟩
    simp only [EntryInstruction.queries, one_mul, entryInstructionCost]
    omega
  | child d j pointWord =>
    have hNotZero : ¬(Cond.eq tag zero).Holds x := by
      change x.regs tag = 1 at hTag
      change x.regs tag ≠ x.regs zero
      rw [hTag, hzero]
      decide
    have hIsOne : (Cond.eq tag one).Holds x := hTag.trans hone.symm
    have hAddr' : Fits W (x.regs stackBase + x.regs a) := by
      rw [hstack, show x.regs a = d from hA]
      exact hAddr d hi.1
    have hWord' : Fits W (x.mem (x.regs stackBase + x.regs a)) := by
      rw [hstack, show x.regs a = d from hA]
      exact hmemFit d hi.1
    have hdegree := hTop j hi.2.1.le
    have hcount := hTop (j + 1) hi.2.1
    have hCountFit : Fits W (stageFieldDegree (j + 1)) :=
      (hcount.trans_lt hW).trans Nat.lt_two_pow_self
    have hpoint' : x.regs point = stageWord j (stageElement j pointWord) :=
      hPoint.trans (stage_word_stage_element j pointWord hi.2.2).symm
    obtain ⟨y, hy, hyVal, hyMem, hyRegs⟩ := entry_child_code_exec (stageElement j pointWord)
      (hdegree.trans_lt hW) hAddr' hWord' hB hCountFit hpoint' hMod hDegree
    obtain ⟨steps, hSteps, hExec⟩ := hy
    have hAccess : x.regs stackBase + x.regs a < L := by
      rw [hstack, show x.regs a = d from hA]
      exact hBound d hi.1
    have hprod := Nat.mul_le_mul hcount (show 11 * stageFieldDegree j + 14 ≤ 11 * stageFieldDegree top + 14 by omega)
    refine ⟨y, (ExecBounded.branch_neg (pos := _) hNotZero
        (ExecBounded.branch_pos (neg := _) hIsOne
          ⟨steps, hSteps, entryChildCode_bounded hExec hAccess⟩)).mono ?_, ?_, ?_,
      fun p _ => congrFun hyMem p, fun i hlt ht hr _ => hyRegs i (Or.inl hlt) ht hr⟩
    · simp only [EntryInstruction.queries, zero_mul, Nat.add_zero, entryInstructionCost]
      omega
    · rw [hyVal, hstack, show x.regs a = d from hA]
      rfl
    · rw [entry_comap_eq hyMem (fun i => hyRegs _ (Or.inr (Nat.le_add_right _ _))
        (entry_oracle_bank_ne (show 15 < 32 by decide) i)
        (entry_oracle_bank_ne (show 3 < 32 by decide) i))]
      exact hx
  | horner d j pointWord select =>
    change x.regs tag = 2 at hTag
    have hNotZero : ¬(Cond.eq tag zero).Holds x := by
      change x.regs tag ≠ x.regs zero
      rw [hTag, hzero]
      decide
    have hNotOne : ¬(Cond.eq tag one).Holds x := by
      change x.regs tag ≠ x.regs one
      rw [hTag, hone]
      decide
    have hIsTwo : (Cond.eq tag two).Holds x := hTag.trans htwo.symm
    have hD' : Fits W (x.regs stackBase + x.regs dst) := by
      rw [hstack, show x.regs dst = d from hDst]
      exact hAddr d (by have := hi.1; omega)
    have hA' : Fits W (x.regs stackBase + x.regs a) := by
      rw [hstack, show x.regs a = d + 2 from hA]
      exact hAddr _ hi.1
    have hC' : Fits W (x.regs stackBase + x.regs c) := by
      rw [hstack, show x.regs c = d + 1 from hC]
      exact hAddr _ (by have := hi.1; omega)
    have hdegree := hTop j hi.2.1
    have hpoint' : x.regs point = stageWord j (stageElement j pointWord) :=
      hPoint.trans (stage_word_stage_element j pointWord hi.2.2).symm
    obtain ⟨y, hy, hyVal, hyMem, hyRegs⟩ := entry_horner_code_exec (stageElement j pointWord)
      select (hdegree.trans_lt hW) hD' hA' hC' hB hone hpoint' hMod hDegree
    obtain ⟨steps, hSteps, hExec⟩ := hy
    have hAccessD : x.regs stackBase + x.regs dst < L := by
      rw [hstack, show x.regs dst = d from hDst]
      exact hBound d (by have := hi.1; omega)
    have hAccessA : x.regs stackBase + x.regs a < L := by
      rw [hstack, show x.regs a = d + 2 from hA]
      exact hBound _ hi.1
    have hAccessC : x.regs stackBase + x.regs c < L := by
      rw [hstack, show x.regs c = d + 1 from hC]
      exact hBound _ (by have := hi.1; omega)
    have hProd : 11 * stageFieldDegree top + 14 ≤
        stageFieldDegree top * (11 * stageFieldDegree top + 14) :=
      Nat.le_mul_of_pos_left _ (by unfold stageFieldDegree; omega)
    refine ⟨y, (ExecBounded.branch_neg (pos := _) hNotZero (ExecBounded.branch_neg (pos := _) hNotOne
        (ExecBounded.branch_pos (neg := _) hIsTwo
          ⟨steps, hSteps, entryHornerCode_bounded hExec hAccessD hAccessA hAccessC⟩))).mono ?_, ?_, ?_,
      fun p _ => congrFun hyMem p, fun i hlt ht hr hg => hyRegs i (Or.inl hlt) ht hr hg⟩
    · simp only [EntryInstruction.queries, zero_mul, Nat.add_zero, entryInstructionCost]
      omega
    · rw [hyVal, hstack, show x.regs dst = d from hDst, show x.regs a = d + 2 from hA,
        show x.regs c = d + 1 from hC]
      rfl
    · rw [entry_comap_eq hyMem (fun i => hyRegs _ (Or.inr (Nat.le_add_right _ _))
        (entry_oracle_bank_ne (show 15 < 32 by decide) i)
        (entry_oracle_bank_ne (show 3 < 32 by decide) i)
        (entry_oracle_bank_ne (show 4 < 32 by decide) i))]
      exact hx
  | clear d =>
    change x.regs tag = 3 at hTag
    have hne (k : Fin (r + 32)) (h : x.regs k < 3) : ¬(Cond.eq tag k).Holds x := by
      change x.regs tag ≠ x.regs k
      omega
    refine ⟨x.set result 0, (ExecBounded.branch_neg (pos := _) (hne zero (hzero.symm ▸ (by decide : 0 < 3)))
      (ExecBounded.branch_neg (pos := _) (hne one (hone.symm ▸ (by decide : 1 < 3)))
        (ExecBounded.branch_neg (pos := _) (hne two (htwo.symm ▸ (by decide : 2 < 3)))
          (ExecBounded.const (Nat.two_pow_pos _))))).mono ?_, rfl, ?_, fun _ _ => rfl,
       fun i _ _ hr _ => Data.set_regs_of_ne hr _⟩
    · simp only [EntryInstruction.queries, zero_mul, Nat.add_zero, entryInstructionCost]
      omega
    · rwa [Data.comap_set_of_forall_ne _ _ _ (entry_oracle_bank_ne (show 3 < 32 by decide))]

private theorem directEntryInstructionCode_execBounded {r W L top cap cost oracleBase oracleWords stack stackWords pc finish : ℕ}
    {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : DirectEntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (ins : EntryInstruction top) (hi : ins.Valid cap stackWords) (hW : stageFieldDegree top < W)
    (hr : EntryLoopRegisters x pc finish stack) (hpc : Fits W (pc + 8)) (hpcBound : pc + 8 ≤ L)
    (hstackFit : Fits W (stack + stackWords))
    (hstackBound : stack + stackWords ≤ L) (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hwords : ∀ k : Fin 8, x.mem (pc + k.val) = (directEntryInstructionWords W ins) k)
    (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecBounded W L (directEntryInstructionCode oracle slots) x y
      (entryInstructionCost top + ins.queries * cost - 2) ∧
      EntryLoopRegisters y (pc + 8) finish stack ∧ invariant (y.comap (entryOracleBank r)) ∧
      entryStack stack stackWords y = ins.step values (entryStack stack stackWords x) ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      EntryFrame stack stackWords oracleBase oracleWords x y := by
  obtain ⟨reading, heRead, hpc', hheader, hreadRegs, hReadMem⟩ := entry_read_code_exec (directEntryInstructionWords W ins) hr.one_eq
    (by rwa [hr.pc_eq]) (by simpa only [hr.pc_eq] using hwords)
  have hreadBound := entryReadCode_bounded heRead hr.one_eq (hr.pc_eq.symm ▸ hpcBound)
  have hreadInv : invariant (reading.comap (entryOracleBank r)) := by
    rw [entry_comap_eq hReadMem (fun k => hreadRegs _ (Or.inr (show 12 ≤ 32 + k.val by omega)))]
    exact hx
  have hstack' := (hreadRegs stackBase (Or.inl (show 2 ∈ ({1, 2} : Finset ℕ) by decide))).trans hr.stack_eq
  have hone' := (hreadRegs one (Or.inr (show 12 ≤ 12 by decide))).trans hr.one_eq
  have hzero' := (hreadRegs zero (Or.inr (show 12 ≤ 13 by decide))).trans hr.zero_eq
  have htwo' := (hreadRegs two (Or.inr (show 12 ≤ 14 by decide))).trans hr.two_eq
  obtain ⟨z, hz, hval, hinv, hzMem, hzRegs⟩ := directEntryDispatchCode_bounded h ins hi hW hstack' hstackFit hstackBound
    (by simpa only [hReadMem] using hmemFit) hzero' hone' htwo' hheader hreadInv
  have hzStack : z.regs stackBase = stack := by
    rw [hzRegs _ (show 2 < 16 by decide) (by intro e; have : 2 = 15 := congrArg Fin.val e; omega)
      (by intro e; have : 2 = 3 := congrArg Fin.val e; omega)
      (by intro e; have : 2 = 4 := congrArg Fin.val e; omega), hstack']
  have hzDst : z.regs dst = ins.destination := by
    have hdst := hheader 1
    rw [hzRegs _ (show 5 < 16 by decide) (by intro e; have : 5 = 15 := congrArg Fin.val e; omega)
      (by intro e; have : 5 = 3 := congrArg Fin.val e; omega)
      (by intro e; have : 5 = 4 := congrArg Fin.val e; omega)]
    cases ins <;> exact hdst
  have hd := entry_instruction_destination_lt hi
  let addr := stack + ins.destination
  let value := ins.value values (entryStack stack stackWords x)
  have haddr : Fits W addr := hstackFit.of_le (Nat.add_le_add_left hd.le _)
  have hAddrBound : addr < L := (Nat.add_lt_add_left hd _).trans_le hstackBound
  have hvfit : Fits W value := entry_stack_value_fits hW values _ ins hi
  have hvEq : z.regs result = value := by
    dsimp only [value]
    rw [entry_value_stack values x ins hi, hval, hReadMem]
  let final := (z.set tmp addr).write addr value
  have heStore : ExecBounded W L entryStoreCode z final 2 := by
    unfold entryStoreCode
    have hAddress : BinOp.add.eval (z.regs stackBase) (z.regs dst) = addr := by
      change z.regs stackBase + z.regs dst = addr
      rw [hzStack, hzDst]
    have hop : ExecBounded W L (.op (.bin .add tmp stackBase dst)) z (z.set tmp addr) 1 := by
      have e := ExecBounded.bin (L := L) (d := tmp) (hAddress.symm ▸ haddr)
      change ExecBounded W L (.op (.bin .add tmp stackBase dst)) z
        (z.set tmp (z.regs stackBase + z.regs dst)) 1 at e
      rwa [hzStack, hzDst] at e
    have hv : (z.set tmp addr).regs result = value :=
      (Data.set_regs_of_ne (by intro e; have : 3 = 15 := congrArg Fin.val e; omega) addr).trans hvEq
    have ha : (z.set tmp addr).regs tmp = addr := Data.set_regs_self _ _ _
    have hs : ExecBounded (B := Basis.standard) W L (.op (.store tmp result)) (z.set tmp addr) final 1 := by
      simpa only [final, hv, ha] using
        (ExecBounded.store (B := Basis.standard) (w := W) (L := L) (x := z.set tmp addr) (a := tmp) (s := result)
          (ha.symm ▸ hAddrBound))
    exact hop.seq hs
  have hprotected (i : Fin (r + 32)) (hlt : i.val < 16) (ht : i ≠ tmp) (hr : i ≠ result) (hg : i ≠ tag) :
      final.regs i = reading.regs i :=
    (Data.set_regs_of_ne ht addr).trans (hzRegs i hlt ht hr hg)
  have hkeep (i : Fin (r + 32)) (hl : i.val = 1 ∨ i.val = 2 ∨ 12 ≤ i.val ∧ i.val < 15) :
      final.regs i = x.regs i := by
    have ht : i ≠ tmp := fun e => by have : i.val = 15 := congrArg Fin.val e; omega
    have hres : i ≠ result := fun e => by have : i.val = 3 := congrArg Fin.val e; omega
    have hg : i ≠ tag := fun e => by have : i.val = 4 := congrArg Fin.val e; omega
    apply (hprotected i (by omega) ht hres hg).trans
    apply hreadRegs
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (show (i.val = 1 ∨ i.val = 2) ∨ 12 ≤ i.val by omega)
  have hmem (k : ℕ) (ho : OutsideWords oracleBase oracleWords k) : z.mem k = x.mem k :=
    (hzMem k ho).trans (congrFun hReadMem k)
  refine ⟨final, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold directEntryInstructionCode
    exact (hreadBound.seq (hz.seq heStore)).mono (by unfold entryInstructionCost; omega)
  · exact (hprotected cursor (show 0 < 16 by decide)
      (by intro e; have : 0 = 15 := congrArg Fin.val e; omega)
      (by intro e; have : 0 = 3 := congrArg Fin.val e; omega)
      (by intro e; have : 0 = 4 := congrArg Fin.val e; omega)).trans (hpc'.trans (by rw [hr.pc_eq]))
  · exact (hkeep streamEnd (Or.inl rfl)).trans hr.end_eq
  · exact (hkeep stackBase (Or.inr (Or.inl rfl))).trans hr.stack_eq
  · exact (hkeep one (show 12 = 1 ∨ 12 = 2 ∨ 12 ≤ 12 ∧ 12 < 15 by decide)).trans hr.one_eq
  · exact (hkeep zero (show 13 = 1 ∨ 13 = 2 ∨ 12 ≤ 13 ∧ 13 < 15 by decide)).trans hr.zero_eq
  · exact (hkeep two (show 14 = 1 ∨ 14 = 2 ∨ 12 ≤ 14 ∧ 14 < 15 by decide)).trans hr.two_eq
  · have hc := (Data.comap_set_of_forall_ne z tmp addr (entry_oracle_bank_ne (show 15 < 32 by decide)))
    have hwrite : final.comap (entryOracleBank r) = (z.comap (entryOracleBank r)).write addr value := by
      apply Data.ext
      · change ((z.set tmp addr).comap (entryOracleBank r)).regs = (z.comap (entryOracleBank r)).regs
        exact congrArg Data.regs hc
      · rfl
    rw [hwrite]
    exact h.store _ hinv (Nat.le_add_right _ _) (Nat.add_lt_add_left hd _) hvfit
  · funext k
    by_cases he : k = ins.destination
    · subst k
      simp only [entryStack, ite_eq_left hd, final, addr, Data.write_mem_self, EntryInstruction.step,
        Function.update_self, value]
    · rw [EntryInstruction.step, Function.update_of_ne he]
      by_cases hk : k < stackWords
      · simp only [entryStack, ite_eq_left hk, final, addr,
          Data.write_mem_of_ne (fun e => he (Nat.add_left_cancel e)), Data.set_mem]
        exact hmem _ (outside_words_of_disjoint hsep hk)
      · simp only [entryStack, ite_eq_right hk]
  · intro k hk
    by_cases he : k = ins.destination
    · subst k
      simpa only [final, addr, Data.write_mem_self] using hvfit
    · simp only [final, addr, Data.write_mem_of_ne (fun e => he (Nat.add_left_cancel e)), Data.set_mem]
      rw [hmem _ (outside_words_of_disjoint hsep hk)]
      exact hmemFit k hk
  · intro p hp hpo
    exact (frame_words_of_write (x := z.set tmp addr) (val := value) hd p hp).trans (hmem p hpo)

private theorem directEntryLoop_execBounded {r W L top cap cost oracleBase oracleWords stack stackWords pc : ℕ}
    {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : DirectEntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (stream : List (EntryInstruction top)) (hvalid : ∀ ins ∈ stream, ins.Valid cap stackWords)
    (hW : stageFieldDegree top < W)
    (hr : EntryLoopRegisters x pc (pc + 8 * stream.length) stack)
    (hpcFit : Fits W (pc + 8 * stream.length)) (hpcBound : pc + 8 * stream.length ≤ L)
    (hstackFit : Fits W (stack + stackWords)) (hstackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hsepStack : DisjointWords stack stackWords pc (8 * stream.length))
    (hsepOracle : DisjointWords oracleBase oracleWords pc (8 * stream.length))
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hsource : DirectEntryStreamAt W x pc stream) (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecBounded W L (.loop (.lt cursor streamEnd) (directEntryInstructionCode oracle slots)) x y
      (stream.length * entryInstructionCost top + entryStreamQueries stream * cost + 2) ∧
      y.regs streamEnd = pc + 8 * stream.length ∧ y.regs stackBase = stack ∧
      invariant (y.comap (entryOracleBank r)) ∧
      entryStack stack stackWords y = entryStreamEval values stream (entryStack stack stackWords x) ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧ EntryFrame stack stackWords oracleBase oracleWords x y := by
  induction stream generalizing pc x with
  | nil =>
    have hstop : ¬(Cond.lt cursor streamEnd).Holds x := by
      simp only [Cond.holds_lt, hr.pc_eq, hr.end_eq, List.length_nil, Nat.mul_zero, Nat.add_zero, lt_self_iff_false,
        not_false_eq_true]
    refine ⟨x, ?_, hr.end_eq, hr.stack_eq, hx, rfl, hmemFit, fun _ _ _ => rfl⟩
    simpa only [List.length_nil, entryStreamQueries, Nat.zero_mul, Nat.zero_add] using
      (ExecBounded.loop_exit (B := Basis.standard) (body := directEntryInstructionCode oracle slots) (w := W) (L := L) hstop)
  | cons ins tail ih =>
    have haddr : pc + 8 + 8 * tail.length = pc + 8 * (ins :: tail).length := by
      rw [List.length_cons, Nat.mul_succ]
      omega
    have hrun : (Cond.lt cursor streamEnd).Holds x := by
      rw [Cond.holds_lt, hr.pc_eq, hr.end_eq, ← haddr]
      omega
    have hword := hsource.head
    obtain ⟨z, hz, hzr, hzi, hzs, hzf, hframe⟩ := directEntryInstructionCode_execBounded h ins
      (hvalid _ (List.mem_cons_self ..)) hW hr (hpcFit.of_le (by omega)) (by omega)
      hstackFit hstackBound hsep hmemFit hword hx
    have hNextAddr (i : Fin tail.length) (k : Fin 8) :
        8 * (i.val + 1) + k.val < 8 * (ins :: tail).length := by
      have := i.isLt
      have := k.isLt
      simp only [List.length_cons]
      omega
    have htail : DirectEntryStreamAt W z (pc + 8) tail := by
      intro i k
      have he : pc + 8 + 8 * i.val + k.val = pc + (8 * (i.val + 1) + k.val) := by omega
      calc
        z.mem (pc + 8 + 8 * i.val + k.val) = x.mem (pc + 8 + 8 * i.val + k.val) := by
          rw [he]
          exact hframe _ (outside_words_of_disjoint hsepStack (hNextAddr i k))
            (outside_words_of_disjoint hsepOracle (hNextAddr i k))
        _ = _ := hsource.tail i k
    have htailSep {base words : ℕ} (hd : DisjointWords base words pc (8 * (ins :: tail).length)) :
        DisjointWords base words (pc + 8) (8 * tail.length) := by
      unfold DisjointWords at *
      omega
    obtain ⟨y, hy, hyEnd, hyStack, hyInv, hyEval, hyFit, hyFrame⟩ := ih
      (fun k hk => hvalid k (List.mem_cons_of_mem _ hk)) (haddr.symm ▸ hzr) (haddr.symm ▸ hpcFit)
      (haddr.symm ▸ hpcBound) (htailSep hsepStack) (htailSep hsepOracle) hzf htail hzi
    refine ⟨y, (ExecBounded.loop_iter hrun hz hy).mono ?_, hyEnd.trans haddr, hyStack, hyInv, ?_,
      hyFit, fun p hp hpo => (hyFrame p hp hpo).trans (hframe p hp hpo)⟩
    · simp only [List.length_cons, Nat.succ_mul, entryStreamQueries, Nat.add_mul]
      unfold entryInstructionCost
      omega
    · rw [hyEval, hzs, entry_stream_eval_cons]

/-- Evaluate a complete two-word entry stream with both its records and its stack below the
exclusive frontier. Oracle calls run under that same frontier. -/
theorem direct_entry_interpreter_execBounded {r W L top cap cost oracleBase oracleWords stack stackWords pc : ℕ}
    {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : DirectEntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (stream : List (EntryInstruction top)) (hvalid : ∀ ins ∈ stream, ins.Valid cap stackWords)
    (hW : stageFieldDegree top < W) (hstackPos : 0 < stackWords)
    (hpc : x.regs cursor = pc) (hEnd : x.regs streamEnd = pc + 8 * stream.length)
    (hstack : x.regs stackBase = stack)
    (hpcFit : Fits W (pc + 8 * stream.length)) (hpcBound : pc + 8 * stream.length ≤ L)
    (hstackFit : Fits W (stack + stackWords)) (hstackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hsepStack : DisjointWords stack stackWords pc (8 * stream.length))
    (hsepOracle : DisjointWords oracleBase oracleWords pc (8 * stream.length))
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hsource : DirectEntryStreamAt W x pc stream) (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecBounded W L (directEntryInterpreterCode oracle slots) x y
        (stream.length * entryInstructionCost top + entryStreamQueries stream * cost + 6) ∧
      y.regs result = entryStreamEval values stream (entryStack stack stackWords x) 0 ∧
      invariant (y.comap (entryOracleBank r)) ∧ EntryFrame stack stackWords oracleBase oracleWords x y ∧
      y.regs streamEnd = x.regs streamEnd ∧ y.regs stackBase = x.regs stackBase ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) := by
  have hconst0 : Fits W 0 := Nat.two_pow_pos _
  have hconst1 : Fits W 1 := Nat.one_lt_two_pow (by unfold stageFieldDegree at hW; omega)
  have hconst2 : Fits W 2 := by
    change 2 ^ 1 < 2 ^ W
    exact Nat.pow_lt_pow_right (by decide) (by unfold stageFieldDegree at hW; omega)
  let setup := ((x.set zero 0).set one 1).set two 2
  have hsMem : setup.mem = x.mem := rfl
  have hsRegs : EntryLoopRegisters setup pc (pc + 8 * stream.length) stack :=
    ⟨hpc, hEnd, hstack, rfl, rfl, rfl⟩
  have hsInv : invariant (setup.comap (entryOracleBank r)) := by
    rw [entry_comap_eq hsMem (fun k => ?_)]
    · exact hx
    · simp only [setup, Data.set_regs_of_ne (entry_oracle_bank_ne (i := two) (show 14 < 32 by decide) k),
        Data.set_regs_of_ne (entry_oracle_bank_ne (i := one) (show 12 < 32 by decide) k),
        Data.set_regs_of_ne (entry_oracle_bank_ne (i := zero) (show 13 < 32 by decide) k)]
  obtain ⟨z, hz, hze, hzs, hzi, hEval, hFit, hFrame⟩ :=
    directEntryLoop_execBounded h stream hvalid hW hsRegs hpcFit hpcBound hstackFit hstackBound hsep
      hsepStack hsepOracle hmemFit (hsource.of_mem_eq hsMem) hsInv
  let y := z.set result (z.mem stack)
  have hload : ExecBounded (B := Basis.standard) W L (.op (.load result stackBase)) z y 1 := by
    have hAddr : z.regs stackBase < L := by rw [hzs]; omega
    simpa only [hzs, y] using ExecBounded.load (d := result) (w := W) hAddr
  have hstackInput : entryStack stack stackWords setup = entryStack stack stackWords x := by
    funext k
    simp only [entryStack, hsMem]
  have hstackEval : z.mem stack = entryStreamEval values stream (entryStack stack stackWords x) 0 := by
    have he := congrFun hEval 0
    rw [hstackInput] at he
    simpa only [entryStack, ite_eq_left hstackPos, Nat.add_zero] using he
  refine ⟨y, ?_, (Data.set_regs_self ..).trans hstackEval, ?_, hFrame, ?_, ?_, hFit⟩
  · unfold directEntryInterpreterCode
    exact (ExecBounded.const hconst0 |>.seq
      (ExecBounded.const hconst1 |>.seq (ExecBounded.const hconst2 |>.seq (hz.seq hload)))).mono (by omega)
  · dsimp only [y]
    rwa [Data.comap_set_of_forall_ne _ _ _ (entry_oracle_bank_ne (show 3 < 32 by decide))]
  · have hne : (streamEnd : Fin (r + 32)) ≠ result := fun e => by
      have : 1 = 3 := congrArg Fin.val e
      omega
    exact (Data.set_regs_of_ne hne _).trans (hze.trans hEnd.symm)
  · have hne : (stackBase : Fin (r + 32)) ≠ result := fun e => by
      have : 2 = 3 := congrArg Fin.val e
      omega
    exact (Data.set_regs_of_ne hne _).trans (hzs.trans hstack.symm)

/-- Evaluate the canonical path plan from a stream with two-word query masks. -/
theorem direct_entry_path_plan_interpreter_execBounded {r W L j jStar cost oracleBase oracleWords stack stackWords pc : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar)))
    {oracle : Code Basis.standard r} {slots : DirectEntryOracleRegs r}
    {values : StageEntries (jStar + (j - jStar))} {invariant : Data r → Prop} {x : Data (r + 32)}
    (hjStar : 1 ≤ jStar) (hu : u.card ≤ lagrangeQueryCap jStar)
    (h : DirectEntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost oracleBase oracleWords stack stackWords
      oracle slots values invariant)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W)
    (hsize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hpc : x.regs cursor = pc) (hStack : x.regs stackBase = stack)
    (hStackFit : Fits W (stack + stackWords)) (hStackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hx : invariant (x.comap (entryOracleBank r)))
    (hstream : let stream := entryStream (pathEntryPlan construction η ν u) 0
      let words := 8 * stream.length
      x.regs streamEnd = pc + words ∧ Fits W (pc + words) ∧ pc + words ≤ L ∧
        DisjointWords stack stackWords pc words ∧ DisjointWords oracleBase oracleWords pc words ∧
        DirectEntryStreamAt W x pc stream) :
    let top := jStar + (j - jStar)
    let branch := (j - jStar) + loweringCount jStar (j - jStar)
    let calls := (2 * top) ^ (top ^ 2 / 2)
    ∃ y, ExecBounded W L (directEntryInterpreterCode oracle slots) x y
        ((branch + 1) * calls * entryInstructionCost top + calls * cost + 6) ∧
      y.regs result = stageWord jStar ((pathEntryPlan construction η ν u).eval values) ∧
      invariant (y.comap (entryOracleBank r)) ∧ EntryFrame stack stackWords oracleBase oracleWords x y ∧
      y.regs streamEnd = x.regs streamEnd ∧ y.regs stackBase = x.regs stackBase ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) := by
  let plan := pathEntryPlan construction η ν u
  let stream := entryStream plan 0
  let branch := (j - jStar) + loweringCount jStar (j - jStar)
  let top := jStar + (j - jStar)
  let calls := (2 * top) ^ (top ^ 2 / 2)
  have hDepth : entryPlanDepth plan ≤ branch := by
    simpa only [plan, pathEntryPlan, branch, Nat.zero_add] using
      (entry_terminal_plan_depth_le (B := 0) (j - jStar) (construction.label η).val ν
        EntryPlan.query (fun _ => Nat.zero_le _) u)
  have hCalls : plan.calls ≤ calls :=
    calls_terminalPlan_query_le (j - jStar) (construction.label η).val ν u
  have hQuery : plan.queriesAtMost (2 * top ^ 2) :=
    queriesAtMost_terminalPlan_query hjStar (j - jStar) (construction.label η).val ν u hu
  have hValid := entry_stream_valid plan 0 (stackWords := stackWords) (by dsimp only [branch] at hDepth; omega) hQuery
  obtain ⟨hEnd, hPcFit, hPcBound, hSepStack, hSepOracle, hSource⟩ := hstream
  obtain ⟨y, hy, hyVal, hPost⟩ := direct_entry_interpreter_execBounded h stream hValid hW (by omega) hpc hEnd
    hStack hPcFit hPcBound hStackFit hStackBound hsep hSepStack hSepOracle hmemFit hSource hx
  rw [entry_stream_queries plan] at hy
  rw [entry_stream_eval plan] at hyVal
  have hLen : stream.length ≤ (branch + 1) * calls :=
    (entry_stream_length_le plan 0).trans (Nat.mul_le_mul (by omega) hCalls)
  exact ⟨y, hy.mono (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ hLen) (Nat.mul_le_mul_right _ hCalls)) _), hyVal, hPost⟩

end DesignPIR.Lib.RTwoTime
