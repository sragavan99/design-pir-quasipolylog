import DesignPIR.Lib.Summaries.SelectorUnitEntry

/-! Marshal one decoded parent entry into the selector unit evaluator. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Summaries SummariesAlt Tables

/-- The copied arguments are ordinal, preorder base, modulus base, descriptor
base, frame base, instruction-stream base, and interpreter stack base. -/
def nonrootEntryCopyDest (r : ℕ) : Fin 7 → Fin (r + 82) :=
  ![selectorUnitGeneratorBank r EntryGeneratorRegs.ordinal,
    selectorUnitGeneratorBank r EntryGeneratorRegs.treeBase,
    selectorUnitGeneratorBank r EntryGeneratorRegs.modulusBase,
    selectorUnitGeneratorBank r EntryGeneratorRegs.levelBase,
    selectorUnitGeneratorBank r EntryGeneratorRegs.frameBase,
    selectorUnitGeneratorBank r EntryGeneratorRegs.streamBase,
    selectorUnitInterpreterBank r EntryRegs.stackBase]

/-- The caller supplies the runtime difference between the parent stage and
cutoff. The generator uses their sum as its top stage. -/
def nonrootEntryArgsCode {r s : ℕ} (bank : Fin (r + 82) → Fin s) (depthReg : Fin s)
    (src : Fin 7 → Fin s) (jStar : ℕ) : Code Basis.standard s :=
  let bottom := bank (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom)
  let top := bank (selectorUnitGeneratorBank r EntryGeneratorRegs.top)
  .seq (.op (.const bottom jStar)) <|
    .seq (.op (.bin .add top bottom depthReg)) (copyBank src (bank ∘ nonrootEntryCopyDest r) top)

/-- Generator arguments for the chosen terminal and the associated stack pointer. -/
structure NonrootEntryArgsAt {r s : ℕ} (bank : Fin (r + 82) → Fin s)
    (jStar depth ordinal preorder modulus : ℕ) (ws : SelectorUnitEntryWorkspace) (stack : ℕ)
    (x : Data s) : Prop where
  bottom : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom)) = jStar
  top : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.top)) = jStar + depth
  ordinal_eq : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.ordinal)) = ordinal
  preorder_eq : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.treeBase)) = preorder
  modulus_eq : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.modulusBase)) = modulus
  descriptors : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.levelBase)) = ws.descriptors
  frames : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.frameBase)) = ws.frames
  stream : x.regs (bank (selectorUnitGeneratorBank r EntryGeneratorRegs.streamBase)) = ws.stream
  stack_eq : x.regs (bank (selectorUnitInterpreterBank r EntryRegs.stackBase)) = stack

private theorem nonrootEntryCopyDest_injective (r : ℕ) : Function.Injective (nonrootEntryCopyDest r) := by
  intro i k h
  have hValue := congrArg Fin.val h
  fin_cases i <;> fin_cases k <;>
    simp [nonrootEntryCopyDest, selectorUnitGeneratorBank, selectorUnitInterpreterBank] at hValue ⊢

private theorem nonrootEntryCopyDest_le (r : ℕ) (i : Fin 7) : (nonrootEntryCopyDest r i).val ≤ 52 := by
  fin_cases i <;> simp [nonrootEntryCopyDest, selectorUnitGeneratorBank, selectorUnitInterpreterBank]

private theorem nonrootEntryCopyDest_ne_mask (r : ℕ) (i : Fin 7) :
    nonrootEntryCopyDest r i ≠ selectorUnitMask r := by
  intro h
  have hValue := congrArg Fin.val h
  fin_cases i <;> simp [nonrootEntryCopyDest, selectorUnitGeneratorBank, selectorUnitInterpreterBank,
    selectorUnitMask] at hValue

/-- Install the register-only entry arguments with the selected subset mask and
all registers of the unit-target oracle preserved. -/
theorem nonroot_entry_args_execBounded {r s W L jStar depth ordinal preorder modulus stack : ℕ}
    {ws : SelectorUnitEntryWorkspace} {x : Data s}
    (bank : Fin (r + 82) → Fin s) (hBank : bank.Injective) (depthReg : Fin s) (src : Fin 7 → Fin s)
    (hDepthSep : depthReg ≠ bank (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom))
    (hSrcSep : ∀ i, src i ≠ bank (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom) ∧
      src i ≠ bank (selectorUnitGeneratorBank r EntryGeneratorRegs.top) ∧
      ∀ k, src i ≠ bank (nonrootEntryCopyDest r k))
    (hDepth : x.regs depthReg = depth)
    (hSource : ∀ i, x.regs (src i) = (![ordinal, preorder, modulus, ws.descriptors,
      ws.frames, ws.stream, stack] : Fin 7 → ℕ) i)
    (hFit : Fits W (jStar + depth)) :
    ∃ y, ExecBounded W L (nonrootEntryArgsCode bank depthReg src jStar) x y 10 ∧
      NonrootEntryArgsAt bank jStar depth ordinal preorder modulus ws stack y ∧
      y.mem = x.mem ∧ y.regs (bank (selectorUnitMask r)) = x.regs (bank (selectorUnitMask r)) ∧
      y.comap (bank ∘ selectorUnitOracleBank r) = x.comap (bank ∘ selectorUnitOracleBank r) ∧
      ∀ i, i ≠ bank (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom) →
        i ≠ bank (selectorUnitGeneratorBank r EntryGeneratorRegs.top) →
        (∀ k, i ≠ bank (nonrootEntryCopyDest r k)) → y.regs i = x.regs i := by
  let bottom := bank (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom)
  let top := bank (selectorUnitGeneratorBank r EntryGeneratorRegs.top)
  let u := x.set bottom jStar
  let v := u.set top (jStar + depth)
  have hu : ExecBounded (B := Basis.standard) W L (.op (.const bottom jStar)) x u 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_right ..))
  have hAdd : BinOp.add.eval (u.regs bottom) (u.regs depthReg) = jStar + depth := by
    rw [BinOp.eval, show u.regs bottom = jStar from Data.set_regs_self x bottom jStar, Data.set_regs_of_ne hDepthSep, hDepth]
  have hv : ExecBounded (B := Basis.standard) W L (.op (.bin .add top bottom depthReg)) u v 1 := by
    have h := ExecBounded.bin (L := L) (x := u)
      (f := .add) (d := top) (i := bottom) (j := depthReg) (hAdd.symm ▸ hFit)
    simpa only [hAdd] using h
  obtain ⟨y, hy, hyMem, hyCopy, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    src (bank ∘ nonrootEntryCopyDest r) top (hBank.comp (nonrootEntryCopyDest_injective r))
    (fun i k => (hSrcSep i).2.2 k) W L v
  have hCopied (i : Fin 7) : y.regs (bank (nonrootEntryCopyDest r i)) =
      (![ordinal, preorder, modulus, ws.descriptors, ws.frames, ws.stream, stack] : Fin 7 → ℕ) i := by
    rw [show y.regs (bank (nonrootEntryCopyDest r i)) = v.regs (src i) from hyCopy i]
    exact (Data.set_regs_of_ne (hSrcSep i).2.1 _).trans
      ((Data.set_regs_of_ne (hSrcSep i).1 _).trans (hSource i))
  have hFrame (i : Fin s) (hBottom : i ≠ bottom) (hTop : i ≠ top)
      (hCopy : ∀ k, i ≠ bank (nonrootEntryCopyDest r k)) : y.regs i = x.regs i :=
    (hyKeep i (fun k => (hCopy k).symm)).trans ((Data.set_regs_of_ne hTop _).trans (Data.set_regs_of_ne hBottom _))
  have hBottomCopy : ∀ k, bank (nonrootEntryCopyDest r k) ≠ bottom := by
    intro k he
    have h := congrArg Fin.val (hBank he)
    fin_cases k <;> simp [nonrootEntryCopyDest, selectorUnitGeneratorBank, selectorUnitInterpreterBank] at h
  have hTopCopy : ∀ k, bank (nonrootEntryCopyDest r k) ≠ top := by
    intro k he
    have h := congrArg Fin.val (hBank he)
    fin_cases k <;> simp [nonrootEntryCopyDest, selectorUnitGeneratorBank, selectorUnitInterpreterBank] at h
  have hBottomTop : bottom ≠ top := fun h =>
    (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (hBank h))
  have hReady : NonrootEntryArgsAt bank jStar depth ordinal preorder modulus ws stack y := by
    constructor
    · exact (hyKeep bottom hBottomCopy).trans ((Data.set_regs_of_ne hBottomTop _).trans (Data.set_regs_self x bottom jStar))
    · exact (hyKeep top hTopCopy).trans (Data.set_regs_self u top (jStar + depth))
    · exact hCopied 0
    · exact hCopied 1
    · exact hCopied 2
    · exact hCopied 3
    · exact hCopied 4
    · exact hCopied 5
    · exact hCopied 6
  refine ⟨y, hu.seq (hv.seq hy), hReady, hyMem, ?_, ?_, hFrame⟩
  · apply hFrame
    · exact fun h => (by decide : (3 : ℕ) ≠ 0) (congrArg Fin.val (hBank h))
    · exact fun h => (by decide : (3 : ℕ) ≠ 1) (congrArg Fin.val (hBank h))
    · exact fun k h => nonrootEntryCopyDest_ne_mask r k (hBank h.symm)
  · apply Data.ext
    · funext i
      have hi : 52 < (selectorUnitOracleBank r i).val := by
        change 52 < 32 + i.val + 50
        omega
      change y.regs (bank (selectorUnitOracleBank r i)) = x.regs (bank (selectorUnitOracleBank r i))
      apply hFrame
      · intro h
        have hh : (selectorUnitOracleBank r i).val = 0 := congrArg Fin.val (hBank h)
        omega
      · intro h
        have hh : (selectorUnitOracleBank r i).val = 1 := congrArg Fin.val (hBank h)
        omega
      · intro k h
        have hh := congrArg Fin.val (hBank h)
        have hk := nonrootEntryCopyDest_le r k
        omega
    · exact hyMem

private def nonrootEntryStackClearSetup : Code Basis.standard 6 :=
  .seq (.op (.copy 2 0)) <|
  .seq (.op (.bin .add 3 0 1)) <|
  .seq (.op (.const 4 0)) (.op (.const 5 1))

/-- Clear the stack block whose base and word count are in registers 0 and 1.
The four remaining registers are local to the clearing pass. -/
def nonrootEntryStackClearCode : Code Basis.standard 6 :=
  .seq nonrootEntryStackClearSetup (zeroFill 2 3 4 5)

private theorem nonroot_entry_stack_clear_loop_exec {W L stack words : ℕ} {x : Data 6}
    (hBegin : x.regs 2 = stack) (hEnd : x.regs 3 = stack + words)
    (hZero : x.regs 4 = 0) (hOne : x.regs 5 = 1)
    (hFit : Fits W (stack + words)) (hBound : stack + words ≤ L) :
    ∃ y, ExecBounded W L (zeroFill 2 3 4 5) x y (4 * words + 2) ∧
      y.mem = clear x.mem stack words ∧ ∀ k : Fin 6, k ≠ 2 → y.regs k = x.regs k := by
  let states (i : ℕ) : Data 6 := ⟨Function.update x.regs 2 (stack + i), clear x.mem stack i⟩
  have hCur (i : ℕ) : (states i).regs 2 = stack + i := by simp [states]
  have hStop (i : ℕ) : (states i).regs 3 = stack + words := by simp [states, hEnd]
  have hZ (i : ℕ) : (states i).regs 4 = 0 := by simp [states, hZero]
  have hO (i : ℕ) : (states i).regs 5 = 1 := by simp [states, hOne]
  have hStart : states 0 = x := by ext k <;> simp [states, ← hBegin]
  refine ⟨states words, ?_, rfl, fun k hk => by simp [states, hk]⟩
  rw [← hStart, Nat.mul_comm 4]
  unfold zeroFill
  refine ExecBounded.loop (cond := .lt 2 3) states words 2
    (fun i hi => Cond.holds_lt.mpr (by rw [hCur, hStop]; omega))
    (fun h => by have h' := Cond.holds_lt.mp h; rw [hCur, hStop] at h'; omega) ?_
  intro i hi
  have hAddr : stack + i < L := by omega
  have hNext : Fits W (stack + i + 1) := hFit.of_le (by omega)
  have hState : ((states i).write (stack + i) 0).set 2 (stack + i + 1) = states (i + 1) := by
    ext k
    · simp [states, Data.set, Data.write, Nat.add_assoc]
    · simp [states, Data.set, Data.write, clear_succ, Nat.add_assoc]
  have hStore : ExecBounded (B := Basis.standard) W L (.op (.store 2 4))
      (states i) ((states i).write (stack + i) 0) 1 := by
    simpa only [hCur, hZ] using
      (ExecBounded.store (B := Basis.standard) (w := W) (x := states i) (a := 2) (s := 4)
        ((hCur i).symm ▸ hAddr))
  have hStep : ExecBounded (B := Basis.standard) W L (.op (.bin .add 2 2 5))
      ((states i).write (stack + i) 0) (states (i + 1)) 1 := by
    rw [← hState]
    simpa only [BinOp.eval, Data.write_regs, hCur, hO] using
      (ExecBounded.bin (L := L) (x := (states i).write (stack + i) 0)
        (f := .add) (d := 2) (i := 2) (j := 5)
        (by simpa only [BinOp.eval, Data.write_regs, hCur, hO] using hNext))
  exact hStore.seq hStep

private theorem nonroot_entry_stack_clear_exec {W L stack words : ℕ} {x : Data 6}
    (hW : 0 < W) (hBase : x.regs 0 = stack) (hWords : x.regs 1 = words)
    (hFit : Fits W (stack + words)) (hBound : stack + words ≤ L) :
    ∃ y, ExecBounded W L nonrootEntryStackClearCode x y (4 * words + 6) ∧
      y.mem = clear x.mem stack words ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 := by
  have hZero := fits_zero W
  have hOne := fits_one hW.ne'
  obtain ⟨u, hu, huBegin, huEnd, huZero, huOne, huMem⟩ :
      ∃ u, ExecWithin W nonrootEntryStackClearSetup x u 4 ∧
        u.regs 2 = stack ∧ u.regs 3 = stack + words ∧ u.regs 4 = 0 ∧ u.regs 5 = 1 ∧ u.mem = x.mem := by
    apply WP.exists_execWithin
    unfold nonrootEntryStackClearSetup
    wram_exec [hBase, hWords, hFit, hZero, hOne]
    wram_simp [hBase, hWords]
  have hSetup : ExecBounded W L nonrootEntryStackClearSetup x u 4 :=
    ExecBounded.of_execWithin_regOnly (by decide) hu
  obtain ⟨y, hy, hyMem, hyKeep⟩ := nonroot_entry_stack_clear_loop_exec huBegin huEnd huZero huOne hFit hBound
  refine ⟨y, (hSetup.seq hy).mono (by omega), hyMem.trans (congrArg (fun m => clear m stack words) huMem),
    (hyKeep 0 (by decide)).trans (hSetup.regs_eq (by decide)),
    (hyKeep 1 (by decide)).trans (hSetup.regs_eq (by decide))⟩

/-- A bounded initialization from arbitrary prior stack memory. Subsequent
calls can reuse the fitted-word invariant preserved by the interpreter. -/
theorem nonroot_entry_stack_clear_execBounded {s W L stack words : ℕ} {x : Data s}
    (bank : Fin 6 → Fin s) (hBank : bank.Injective)
    (hW : 0 < W) (hBase : x.regs (bank 0) = stack) (hWords : x.regs (bank 1) = words)
    (hFit : Fits W (stack + words)) (hBound : stack + words ≤ L) :
    ∃ y, ExecBounded W L (nonrootEntryStackClearCode.rename bank) x y (4 * words + 6) ∧
      (∀ k < words, y.mem (stack + k) = 0) ∧ (∀ k < words, Fits W (y.mem (stack + k))) ∧
      FrameWords x y stack words ∧ y.regs (bank 0) = x.regs (bank 0) ∧ y.regs (bank 1) = x.regs (bank 1) ∧
      ∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k := by
  obtain ⟨y, hy, ⟨hyMem, hyBase, hyWords⟩, hyKeep⟩ := TreeMain.execBounded_rename_post hBank (x := x)
    (nonroot_entry_stack_clear_exec (x := x.comap bank) hW hBase hWords hFit hBound)
  have hMem : y.mem = clear x.mem stack words := hyMem
  have hZero (k : ℕ) (hk : k < words) : y.mem (stack + k) = 0 := by
    rw [hMem]
    apply clear_of_owns
    change stack ≤ stack + k ∧ stack + k < stack + words
    omega
  refine ⟨y, hy, hZero, (fun k hk => hZero k hk ▸ fits_zero W), ?_, hyBase, hyWords, hyKeep⟩
  intro addr hAddr
  rw [hMem]
  apply clear_of_not_owns
  change stack ≤ addr ∧ addr < stack + words → False
  unfold OutsideWords at hAddr
  omega

end DesignPIR.Lib.TreeServers
