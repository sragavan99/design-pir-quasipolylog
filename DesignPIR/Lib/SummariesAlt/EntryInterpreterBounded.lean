import DesignPIR.Lib.SummariesAlt.EntryInterpreter
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! # Evaluate an entry stream below a memory frontier -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Summaries DesignPIR.Lib.RamKit DesignPIR.Lib.Tables EntryRegs

set_option autoImplicit false

/-- A query executes below the same frontier as the caller. The oracle invariant
also survives writes to the interpreter's separate stack. -/
structure EntryOracleSpecBounded {r top : ℕ} (W L cap cost oracleBase oracleWords stack stackWords : ℕ)
    (oracle : Code Basis.standard r) (slots : EntryOracleRegs r) (values : StageEntries top)
    (invariant : Data r → Prop) : Prop where
  exec : ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth top))), invariant x → u.card ≤ cap →
    ∃ y, ExecBounded W L oracle (x.set slots.mask (entryMask u)) y cost ∧
      y.regs slots.result = stageWord top (values u) ∧ invariant y ∧ FrameWords x y oracleBase oracleWords
  store : ∀ (x : Data r) {p v : ℕ}, invariant x → stack ≤ p → p < stack + stackWords →
    Fits W v → invariant (x.write p v)

private theorem EntryOracleSpecBounded.toEntryOracleSpec
    {r W L top cap cost oracleBase oracleWords stack stackWords : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop}
    (h : EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant) :
    EntryOracleSpec W cap cost oracleBase oracleWords stack stackWords oracle slots values invariant := by
  refine ⟨?_, h.store⟩
  intro x u hx hu
  obtain ⟨y, he, hpost⟩ := h.exec x u hx hu
  exact ⟨y, he.toExecWithin, hpost⟩

private theorem entryBounded_of_same_exec {r W L T S : ℕ} {code : Code Basis.standard r}
    {x y z : Data r} (h : ExecWithin W code x y T) (hBounded : ExecBounded W L code x z S) :
    ExecBounded W L code x y T := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, _, hm⟩ := hBounded
  obtain ⟨rfl, rfl⟩ := he.unique hm.toExec
  exact ⟨n, hn, hm⟩

private theorem isRegOnlyCode_rename {r s : ℕ} {code : Code Basis.standard r}
    (h : IsRegOnlyCode code) (bank : Fin r → Fin s) : IsRegOnlyCode (code.rename bank) := by
  induction code with
  | op o => cases o <;> exact h
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | loop _ _ ih => exact ih h
  | rand => exact h

private theorem entryLoadThen_bounded {r W L n : ℕ} {x y : Data r} {dest addr : Fin r}
    {rest : Code Basis.standard r}
    (he : Exec W (.seq (.op (.load dest addr)) rest) x y n) (hAddr : x.regs addr < L)
    (hRest : ∀ {m}, Exec W rest (x.set dest (x.mem (x.regs addr))) y m →
      ExecBoundedExact W L rest (x.set dest (x.mem (x.regs addr))) y m) :
    ExecBoundedExact W L (.seq (.op (.load dest addr)) rest) x y n := by
  cases he with
  | seq hLoad hTail =>
    obtain ⟨rfl, rfl⟩ := hLoad.unique Exec.load
    exact .seq (.op hAddr rfl) (hRest hTail)

private theorem entryAddThen_bounded {r W L n : ℕ} {x y : Data r} {dest arg₁ arg₂ : Fin r}
    {rest : Code Basis.standard r}
    (he : Exec W (.seq (.op (.bin .add dest arg₁ arg₂)) rest) x y n)
    (hRest : ∀ {m}, Exec W rest (x.set dest (x.regs arg₁ + x.regs arg₂)) y m →
      ExecBoundedExact W L rest (x.set dest (x.regs arg₁ + x.regs arg₂)) y m) :
    ExecBoundedExact W L (.seq (.op (.bin .add dest arg₁ arg₂)) rest) x y n := by
  cases he with
  | seq hAdd hTail =>
    cases hAdd with
    | op h =>
      rw [Op.eval_bin, Data.put_eq_some] at h
      obtain ⟨hFit, rfl⟩ := h
      exact .seq (.op trivial (Data.put_of_fits hFit)) (hRest hTail)

private def entryReadSequence {r : ℕ} (field : Fin (r + 32)) :
    List (Fin (r + 32)) → Code Basis.standard (r + 32)
  | [] => .seq (.op (.load field cursor)) (.op (.bin .add cursor cursor one))
  | head :: tail => .seq (.op (.load field cursor))
      (.seq (.op (.bin .add cursor cursor one)) (entryReadSequence head tail))

private theorem entryReadSequence_bounded {r W L n : ℕ} {x y : Data (r + 32)}
    {field : Fin (r + 32)} {fields : List (Fin (r + 32))}
    (he : Exec W (entryReadSequence field fields) x y n)
    (hfield : field ≠ one ∧ field ≠ cursor)
    (hfields : ∀ dst ∈ fields, dst ≠ one ∧ dst ≠ cursor)
    (hone : x.regs one = 1) (hend : x.regs cursor + (fields.length + 1) ≤ L) :
    ExecBoundedExact W L (entryReadSequence field fields) x y n := by
  induction fields generalizing field x n with
  | nil =>
    apply entryLoadThen_bounded he (by omega)
    intro m h
    exact .of_exec_regOnly trivial h
  | cons dst rest ih =>
    apply entryLoadThen_bounded he (by omega)
    intro m h
    apply entryAddThen_bounded h
    intro k hTail
    apply ih hTail (hfields dst (List.mem_cons_self ..))
      (fun d hd => hfields d (List.mem_cons_of_mem _ hd))
    · simp only [Data.set_regs_of_ne hfield.1.symm,
        Data.set_regs_of_ne (show (one : Fin (r + 32)) ≠ cursor from fun e => by
          have : 12 = 0 := congrArg Fin.val e
          omega), hone]
    · simp only [Data.set_regs_self, Data.set_regs_of_ne hfield.1.symm,
        Data.set_regs_of_ne hfield.2.symm, hone]
      simp only [List.length_cons] at hend
      omega

private theorem entryReadCode_bounded {r W L n : ℕ} {x y : Data (r + 32)}
    (he : ExecWithin W entryReadCode x y n) (hone : x.regs one = 1)
    (hend : x.regs cursor + 8 ≤ L) : ExecBounded W L entryReadCode x y n := by
  obtain ⟨m, hm, he⟩ := he
  change Exec W (entryReadSequence tag [dst, a, b, c, degree, modulus, point]) x y m at he
  refine ⟨m, hm, entryReadSequence_bounded he ?_ ?_ hone hend⟩
  · constructor <;> intro h <;>
      have heq := congrArg Fin.val h <;>
      norm_num [EntryRegs.tag, EntryRegs.dst, EntryRegs.a, EntryRegs.b, EntryRegs.c, EntryRegs.degree,
        EntryRegs.modulus, EntryRegs.point, EntryRegs.one, EntryRegs.cursor] at heq
  · intro dst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> intro h <;>
      have heq := congrArg Fin.val h <;>
      norm_num [EntryRegs.tag, EntryRegs.dst, EntryRegs.a, EntryRegs.b, EntryRegs.c, EntryRegs.degree,
        EntryRegs.modulus, EntryRegs.point, EntryRegs.one, EntryRegs.cursor] at heq

private def entryRegisterPrefix {r : ℕ} (parts : List (Code Basis.standard r)) (rest : Code Basis.standard r) :
    Code Basis.standard r := parts.foldr Code.seq rest

private theorem entryRegisterPrefix_bounded {r W L n : ℕ} {x y : Data r} {keep : Fin r → Prop}
    (parts : List (Code Basis.standard r)) {rest : Code Basis.standard r}
    (he : Exec W (entryRegisterPrefix parts rest) x y n)
    (hReg : ∀ part ∈ parts, IsRegOnlyCode part)
    (hKeep : ∀ part ∈ parts, ∀ i, keep i → part.Preserves i)
    (hRest : ∀ {z m}, (∀ i, keep i → z.regs i = x.regs i) →
      Exec W rest z y m → ExecBoundedExact W L rest z y m) :
    ExecBoundedExact W L (entryRegisterPrefix parts rest) x y n := by
  induction parts generalizing x n with
  | nil => exact hRest (fun _ _ => rfl) he
  | cons part more ih =>
    change Exec W (.seq part (entryRegisterPrefix more rest)) x y n at he
    cases he with
    | seq hStep hTail =>
      refine .seq (ExecBoundedExact.of_exec_regOnly (hReg part (List.mem_cons_self ..)) hStep)
        (ih hTail (fun p hp => hReg p (List.mem_cons_of_mem _ hp))
          (fun p hp => hKeep p (List.mem_cons_of_mem _ hp)) ?_)
      intro z m hz hez
      apply hRest (fun i hi => (hz i hi).trans ?_) hez
      exact hStep.regs_eq (hKeep part (List.mem_cons_self ..) i hi)

private theorem entryChildCode_bounded {r W L n : ℕ} {x y : Data (r + 32)}
    (he : Exec W entryChildCode x y n)
    (hAddr : x.regs stackBase + x.regs a < L) : ExecBoundedExact W L entryChildCode x y n := by
  unfold entryChildCode at he ⊢
  dsimp only at he ⊢
  apply entryAddThen_bounded he
  intro k h
  apply entryLoadThen_bounded h (by simpa only [Data.set_regs_self] using hAddr)
  intro k' h'
  apply ExecBoundedExact.of_exec_regOnly _ h'
  simp only [IsRegOnlyCode, IsRegOnlyOp, true_and]
  exact ⟨isRegOnlyCode_rename (by decide : IsRegOnlyCode powerBasisCode) _, trivial⟩

private theorem entryHornerCode_bounded {r W L n : ℕ} {x y : Data (r + 32)}
    (he : Exec W entryHornerCode x y n)
    (hAddrD : x.regs stackBase + x.regs dst < L)
    (hAddrA : x.regs stackBase + x.regs a < L)
    (hAddrC : x.regs stackBase + x.regs c < L) :
    ExecBoundedExact W L entryHornerCode x y n := by
  let bank := entryFieldBank r (n := 9) (by decide)
  let parts : List (Code Basis.standard (r + 32)) :=
    [.op (.bin .shiftLeft tag one degree), .op (.bin .mod (bank 0) (bank 0) tag),
      .op (.copy (bank 1) point), .op (.copy (bank 2) modulus), .op (.copy (bank 3) degree),
      fieldMulCode.rename bank]
  let keep (i : Fin (r + 32)) : Prop := i.val = 2 ∨ i.val = 6 ∨ i.val = 8
  have hTmp (i : Fin (r + 32)) (hi : keep i) : i ≠ tmp := by
    intro h
    have hv : i.val = 15 := congrArg Fin.val h
    unfold keep at hi
    omega
  have hResult (i : Fin (r + 32)) (hi : keep i) : i ≠ result := by
    intro h
    have hv : i.val = 3 := congrArg Fin.val h
    unfold keep at hi
    omega
  have hTag (i : Fin (r + 32)) (hi : keep i) : i ≠ tag := by
    intro h
    have hv : i.val = 4 := congrArg Fin.val h
    unfold keep at hi
    omega
  have hBank (i : Fin (r + 32)) (hi : keep i) (k : Fin 9) : bank k ≠ i :=
    entry_field_bank_ne (by decide) (Or.inl (by unfold keep at hi; omega)) k
  have hPure : ∀ p ∈ parts, IsRegOnlyCode p := by
    intro p h
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hKeep : ∀ p ∈ parts, ∀ i, keep i → p.Preserves i := by
    intro p hp i hi
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun he => hTag i hi (Option.some.inj he).symm
    · exact fun he => hBank i hi 0 (Option.some.inj he)
    · exact fun he => hBank i hi 1 (Option.some.inj he)
    · exact fun he => hBank i hi 2 (Option.some.inj he)
    · exact fun he => hBank i hi 3 (Option.some.inj he)
    · exact Code.preserves_rename_of_forall_ne fieldMulCode bank i (hBank i hi)
  unfold entryHornerCode at he ⊢
  dsimp only at he ⊢
  apply entryAddThen_bounded he
  intro k h
  apply entryLoadThen_bounded h (by simpa only [Data.set_regs_self] using hAddrD)
  intro k' h'
  apply entryRegisterPrefix_bounded (keep := keep) parts h' hPure hKeep
  intro z l hz hTail
  have hzRegs (i : Fin (r + 32)) (hi : keep i) : z.regs i = x.regs i := by
    rw [hz i hi, Data.set_regs_of_ne (fun h => hBank i hi 0 h.symm), Data.set_regs_of_ne (hTmp i hi)]
  have hzBase : z.regs stackBase = x.regs stackBase := hzRegs _ (Or.inl rfl)
  have hzA : z.regs a = x.regs a := hzRegs _ (Or.inr (Or.inl rfl))
  have hzC : z.regs c = x.regs c := hzRegs _ (Or.inr (Or.inr rfl))
  apply entryAddThen_bounded hTail
  intro l' ht
  apply entryLoadThen_bounded ht (by rwa [Data.set_regs_self, hzBase, hzA])
  intro l'' ht'
  cases ht' with
  | seq hMod hRest =>
    refine .seq (ExecBoundedExact.of_exec_regOnly trivial hMod) ?_
    have hModRegs (i : Fin (r + 32)) (hi : keep i) := hMod.regs_eq
      (show (Code.op (.bin .mod result result tag) : Code Basis.standard (r + 32)).Preserves i from
        fun hh => hResult i hi (Option.some.inj hh).symm)
    cases hRest with
    | seq hBranch hXor =>
      refine .seq ?_ (ExecBoundedExact.of_exec_regOnly trivial hXor)
      cases hBranch with
      | branch_neg hc heNeg => exact .branch_neg hc (ExecBoundedExact.of_exec_regOnly trivial heNeg)
      | branch_pos hc hePos =>
        refine .branch_pos hc ?_
        apply entryAddThen_bounded hePos
        intro _ hh
        apply entryLoadThen_bounded hh (by
          rw [Data.set_regs_self, hModRegs _ (Or.inl rfl), hModRegs _ (Or.inr (Or.inr rfl))]
          simpa only [Data.set_regs_of_ne (hTmp stackBase (Or.inl rfl)),
            Data.set_regs_of_ne (hTmp c (Or.inr (Or.inr rfl))),
            Data.set_regs_of_ne (hResult stackBase (Or.inl rfl)),
            Data.set_regs_of_ne (hResult c (Or.inr (Or.inr rfl))), hzBase, hzC] using hAddrC)
        intro _ hh'
        exact ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial⟩ hh'

private theorem entryBranchPos_bounded {r W L n : ℕ} {x y : Data r}
    {cond : Cond r} {pos neg : Code Basis.standard r}
    (he : Exec W (.branch cond pos neg) x y n) (hc : cond.Holds x)
    (hPos : ∀ {m}, Exec W pos x y m → ExecBoundedExact W L pos x y m) :
    ExecBoundedExact W L (.branch cond pos neg) x y n := by
  cases he with
  | branch_pos _ hp => exact .branch_pos hc (hPos hp)
  | branch_neg hn _ => exact (hn hc).elim

private theorem entryBranchNeg_bounded {r W L n : ℕ} {x y : Data r}
    {cond : Cond r} {pos neg : Code Basis.standard r}
    (he : Exec W (.branch cond pos neg) x y n) (hc : ¬ cond.Holds x)
    (hNeg : ∀ {m}, Exec W neg x y m → ExecBoundedExact W L neg x y m) :
    ExecBoundedExact W L (.branch cond pos neg) x y n := by
  cases he with
  | branch_pos hp _ => exact (hc hp).elim
  | branch_neg _ hn => exact .branch_neg hc (hNeg hn)

private theorem entryQueryCode_bounded {r W L top cap cost oracleBase oracleWords stack stackWords : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (u : Finset (Fin (lagrangeWidth top))) (hu : u.card ≤ cap)
    (hx : invariant (x.comap (entryOracleBank r))) (hm : x.regs a = entryMask u) :
    ∃ y, ExecBounded W L (entryQueryCode oracle slots) x y (cost + 2) := by
  let bank := entryOracleBank r
  let q := x.set (bank slots.mask) (x.regs a)
  have hc : q.comap bank = (x.comap bank).set slots.mask (entryMask u) := by
    dsimp only [q]
    rw [Data.comap_set (entry_oracle_bank_injective r), hm]
  obtain ⟨z, hz, _, _⟩ := TreeMain.execBounded_rename_post (entry_oracle_bank_injective r)
    (x := q) (Q := fun y => y.regs slots.result = stageWord top (values u) ∧
      invariant y ∧ FrameWords (x.comap bank) y oracleBase oracleWords)
    (hc.symm ▸ h.exec (x.comap bank) u hx hu)
  let y := z.set result (z.regs (bank slots.result))
  refine ⟨y, ?_⟩
  unfold entryQueryCode
  exact (ExecBounded.copy.seq (hz.seq ExecBounded.copy)).mono (by omega)

private theorem entryDispatchCode_bounded {r W L top cap cost oracleBase oracleWords stack stackWords n : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x y : Data (r + 32)}
    (h : EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (ins : EntryInstruction top) (hi : ins.Valid cap stackWords)
    (hstack : x.regs stackBase = stack) (hstackBound : stack + stackWords ≤ L)
    (hzero : x.regs zero = 0) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hheader : ∀ k, x.regs (entryHeaderReg r k) = ins.words k)
    (hx : invariant (x.comap (entryOracleBank r)))
    (he : ExecWithin W (entryDispatchCode oracle slots) x y n) :
    ExecBounded W L (entryDispatchCode oracle slots) x y n := by
  have hTag := hheader (0 : Fin 8)
  have hDst := hheader (1 : Fin 8)
  have hA := hheader (2 : Fin 8)
  have hC := hheader (4 : Fin 8)
  have hAddr (k : ℕ) (hk : k < stackWords) : stack + k < L :=
    (Nat.add_lt_add_left hk _).trans_le hstackBound
  have hCondNeg (reg : Fin (r + 32)) (v : ℕ) (hv : x.regs reg = v) (hne : x.regs tag ≠ v) :
      ¬ (Cond.eq tag reg).Holds x := by
    rw [Cond.holds_eq, hv]
    exact hne
  obtain ⟨m, hm, he⟩ := he
  refine ⟨m, hm, ?_⟩
  unfold entryDispatchCode at he ⊢
  cases ins with
  | query d u =>
    apply entryBranchPos_bounded he (hTag.trans hzero.symm)
    intro steps hOrd
    obtain ⟨_, ⟨_, _, hBound⟩⟩ := entryQueryCode_bounded h u hi.2 hx hA
    obtain ⟨rfl, rfl⟩ := hOrd.unique hBound.toExec
    exact hBound
  | child d j pointWord =>
    change x.regs tag = 1 at hTag
    apply entryBranchNeg_bounded he (hCondNeg zero 0 hzero (by rw [hTag]; decide))
    intro _ hChild
    apply entryBranchPos_bounded hChild (hTag.trans hone.symm)
    intro _ hRun
    apply entryChildCode_bounded hRun
    rw [hstack, show x.regs a = d from hA]
    exact hAddr _ hi.1
  | horner d j pointWord select =>
    change x.regs tag = 2 at hTag
    apply entryBranchNeg_bounded he (hCondNeg zero 0 hzero (by rw [hTag]; decide))
    intro _ hOneBranch
    apply entryBranchNeg_bounded hOneBranch (hCondNeg one 1 hone (by rw [hTag]; decide))
    intro _ hHorner
    apply entryBranchPos_bounded hHorner (hTag.trans htwo.symm)
    intro _ hRun
    apply entryHornerCode_bounded hRun
    · rw [hstack, show x.regs dst = d from hDst]
      exact hAddr _ (by have := hi.1; omega)
    · rw [hstack, show x.regs a = d + 2 from hA]
      exact hAddr _ hi.1
    · rw [hstack, show x.regs c = d + 1 from hC]
      exact hAddr _ (by have := hi.1; omega)
  | clear d =>
    change x.regs tag = 3 at hTag
    apply entryBranchNeg_bounded he (hCondNeg zero 0 hzero (by rw [hTag]; decide))
    intro _ hOneBranch
    apply entryBranchNeg_bounded hOneBranch (hCondNeg one 1 hone (by rw [hTag]; decide))
    intro _ hTwoBranch
    apply entryBranchNeg_bounded hTwoBranch (hCondNeg two 2 htwo (by rw [hTag]; decide))
    intro _ hRun
    exact ExecBoundedExact.of_exec_regOnly trivial hRun

private theorem entryInstructionCode_execBounded
    {r W L top cap cost oracleBase oracleWords stack stackWords pc finish : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (ins : EntryInstruction top) (hi : ins.Valid cap stackWords) (hW : stageFieldDegree top < W)
    (hr : EntryLoopRegisters x pc finish stack) (hpc : Fits W (pc + 8)) (hpcBound : pc + 8 ≤ L)
    (hstackFit : Fits W (stack + stackWords)) (hstackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hwords : ∀ k : Fin 8, x.mem (pc + k.val) = ins.words k)
    (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecBounded W L (entryInstructionCode oracle slots) x y
      (entryInstructionCost top + ins.queries * cost - 2) ∧
      EntryLoopRegisters y (pc + 8) finish stack ∧ invariant (y.comap (entryOracleBank r)) ∧
      entryStack stack stackWords y = ins.step values (entryStack stack stackWords x) ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      EntryFrame stack stackWords oracleBase oracleWords x y := by
  obtain ⟨y, hOrd, hPost⟩ := entry_instruction_code_exec h.toEntryOracleSpec ins hi hW hr hpc
    hstackFit hsep hmemFit hwords hx
  obtain ⟨reading, heRead, _, hheader, hreadRegs, hReadMem⟩ := entry_read_code_exec ins.words hr.one_eq
    (by rwa [hr.pc_eq]) (by simpa only [hr.pc_eq] using hwords)
  have hreadInv : invariant (reading.comap (entryOracleBank r)) := by
    rw [entry_comap_eq hReadMem (fun k => hreadRegs _ (Or.inr (show 12 ≤ 32 + k.val by omega)))]
    exact hx
  have hreadBound := entryReadCode_bounded heRead hr.one_eq (hr.pc_eq.symm ▸ hpcBound)
  have hstack' := (hreadRegs stackBase (Or.inl (show 2 ∈ ({1, 2} : Finset ℕ) by decide))).trans hr.stack_eq
  have hone' := (hreadRegs one (Or.inr (show 12 ≤ 12 by decide))).trans hr.one_eq
  have hzero' := (hreadRegs zero (Or.inr (show 12 ≤ 13 by decide))).trans hr.zero_eq
  have htwo' := (hreadRegs two (Or.inr (show 12 ≤ 14 by decide))).trans hr.two_eq
  obtain ⟨z, hz, _, _, _, hzRegs⟩ := entry_dispatch_code_exec h.toEntryOracleSpec ins hi hW hstack' hstackFit
    (by simpa only [hReadMem] using hmemFit) hzero' hone' htwo' hheader hreadInv
  have hzBound := entryDispatchCode_bounded h ins hi hstack' hstackBound hzero' hone' htwo' hheader hreadInv hz
  have hkeep (i : Fin (r + 32)) (hv : i.val = 2 ∨ i.val = 5) : z.regs i = reading.regs i :=
    hzRegs i (by omega) (by intro e; have : i.val = 15 := congrArg Fin.val e; omega)
      (by intro e; have : i.val = 3 := congrArg Fin.val e; omega)
      (by intro e; have : i.val = 4 := congrArg Fin.val e; omega)
  have hzStack : z.regs stackBase = stack := (hkeep _ (Or.inl rfl)).trans hstack'
  have hzDst : z.regs dst = ins.destination := by
    rw [hkeep _ (Or.inr rfl)]
    cases ins <;> exact hheader 1
  have hd := entry_instruction_destination_lt hi
  have haddr : Fits W (z.regs stackBase + z.regs dst) := by
    rw [hzStack, hzDst]
    exact hstackFit.of_le (Nat.add_le_add_left hd.le _)
  have haddrBound : z.regs stackBase + z.regs dst < L := by
    rw [hzStack, hzDst]
    exact (Nat.add_lt_add_left hd _).trans_le hstackBound
  let writeState := z.set tmp (z.regs stackBase + z.regs dst)
  have hAdd : ExecBounded W L (.op (.bin .add tmp stackBase dst)) z writeState 1 :=
    ExecBounded.bin haddr
  have hStore := ExecBounded.store (B := Basis.standard) (w := W) (s := result)
    (x := writeState) (a := tmp) (by simpa only [writeState, Data.set_regs_self] using haddrBound)
  exact ⟨y, entryBounded_of_same_exec hOrd (hreadBound.seq (hzBound.seq (hAdd.seq hStore))), hPost⟩

private theorem entryLoop_execBounded {r W L top cap cost oracleBase oracleWords stack stackWords pc : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (stream : List (EntryInstruction top)) (hvalid : ∀ ins ∈ stream, ins.Valid cap stackWords)
    (hW : stageFieldDegree top < W)
    (hr : EntryLoopRegisters x pc (pc + 8 * stream.length) stack)
    (hpcFit : Fits W (pc + 8 * stream.length)) (hpcBound : pc + 8 * stream.length ≤ L)
    (hstackFit : Fits W (stack + stackWords)) (hstackBound : stack + stackWords ≤ L)
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hsepStack : DisjointWords stack stackWords pc (8 * stream.length))
    (hsepOracle : DisjointWords oracleBase oracleWords pc (8 * stream.length))
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hsource : EntryStreamAt x pc stream) (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecBounded W L (.loop (.lt cursor streamEnd) (entryInstructionCode oracle slots)) x y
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
      (ExecBounded.loop_exit (B := Basis.standard) (body := entryInstructionCode oracle slots) (w := W) (L := L) hstop)
  | cons ins tail ih =>
    have haddr : pc + 8 + 8 * tail.length = pc + 8 * (ins :: tail).length := by
      rw [List.length_cons, Nat.mul_succ]
      omega
    have hrun : (Cond.lt cursor streamEnd).Holds x := by
      rw [Cond.holds_lt, hr.pc_eq, hr.end_eq, ← haddr]
      omega
    have hword (k : Fin 8) : x.mem (pc + k.val) = ins.words k := hsource ⟨0, by simp⟩ k
    obtain ⟨z, hz, hzr, hzi, hzs, hzf, hframe⟩ := entryInstructionCode_execBounded h ins
      (hvalid _ (List.mem_cons_self ..)) hW hr (hpcFit.of_le (by omega)) (by omega)
      hstackFit hstackBound hsep hmemFit hword hx
    have hNextAddr (i : Fin tail.length) (k : Fin 8) :
        8 * (i.val + 1) + k.val < 8 * (ins :: tail).length := by
      have := i.isLt
      have := k.isLt
      simp only [List.length_cons]
      omega
    have htail : EntryStreamAt z (pc + 8) tail := by
      intro i k
      have he : pc + 8 + 8 * i.val + k.val = pc + (8 * (i.val + 1) + k.val) := by omega
      rw [he, hframe _ (outside_words_of_disjoint hsepStack (hNextAddr i k))
        (outside_words_of_disjoint hsepOracle (hNextAddr i k))]
      have hword' := hsource i.succ k
      simp only [Fin.val_succ] at hword'
      rw [← Nat.add_assoc]
      exact hword'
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

/-- Evaluate a complete entry stream with both its records and its stack below the
exclusive frontier. Oracle calls run under that same frontier. -/
theorem entry_interpreter_execBounded {r W L top cap cost oracleBase oracleWords stack stackWords pc : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpecBounded W L cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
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
    (hsource : EntryStreamAt x pc stream) (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecBounded W L (entryInterpreterCode oracle slots) x y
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
    entryLoop_execBounded h stream hvalid hW hsRegs hpcFit hpcBound hstackFit hstackBound hsep
      hsepStack hsepOracle hmemFit hsource hsInv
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
  · unfold entryInterpreterCode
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

/-- Run the canonical path plan without accessing any address at or above the frontier. -/
theorem entry_path_plan_interpreter_execBounded {r W L j jStar cost oracleBase oracleWords stack stackWords pc : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar)))
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r}
    {values : StageEntries (jStar + (j - jStar))} {invariant : Data r → Prop} {x : Data (r + 32)}
    (hjStar : 1 ≤ jStar) (hu : u.card ≤ lagrangeQueryCap jStar)
    (h : EntryOracleSpecBounded W L (2 * (jStar + (j - jStar)) ^ 2) cost oracleBase oracleWords stack stackWords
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
        EntryStreamAt x pc stream) :
    let top := jStar + (j - jStar)
    let branch := (j - jStar) + loweringCount jStar (j - jStar)
    let calls := (2 * top) ^ (top ^ 2 / 2)
    ∃ y, ExecBounded W L (entryInterpreterCode oracle slots) x y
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
  obtain ⟨y, hy, hyVal, hPost⟩ := entry_interpreter_execBounded h stream hValid hW (by omega) hpc hEnd
    hStack hPcFit hPcBound hStackFit hStackBound hsep hSepStack hSepOracle hmemFit hSource hx
  rw [entry_stream_queries plan] at hy
  rw [entry_stream_eval plan] at hyVal
  have hLen : stream.length ≤ (branch + 1) * calls :=
    (entry_stream_length_le plan 0).trans (Nat.mul_le_mul (by omega) hCalls)
  exact ⟨y, hy.mono (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ hLen) (Nat.mul_le_mul_right _ hCalls)) _), hyVal, hPost⟩

end DesignPIR.Lib.SummariesAlt
