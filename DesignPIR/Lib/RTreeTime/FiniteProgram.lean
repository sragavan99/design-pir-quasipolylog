import DesignPIR.Lib.RTreeTime.FiniteGuard

/-! Attach a bounded finite branch to an already address-certified RAM program. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTwoTime

open private finiteGuardTest finiteGuardTest_exec from DesignPIR.Lib.RTreeTime.FiniteGuard
open private SafeInstruction SafeNext safe_assembly safe_of_certified_run safe_of_branch_pos
  safe_of_branch_neg from DesignPIR.Lib.TwoServers.Addresses
open private reaches_of_runs halt_state_unique from DesignPIR.Lib.RAddr.Core

private def guardAddr {r : ℕ} : Fin (r + 2) := ⟨r, by omega⟩
private def guardWord {r : ℕ} : Fin (r + 2) := Fin.last (r + 1)

private theorem guardAddr_ne_guardWord {r : ℕ} :
    (guardAddr : Fin (r + 2)) ≠ guardWord := by
  intro he
  have hv := congrArg Fin.val he
  change r = r + 1 at hv
  omega

private def initializeGuard {r : ℕ} (mask : ℕ) : Code Basis.standard (r + 2) :=
  .seq (.op (.const guardAddr 1)) <|
  .seq (.op (.load guardWord guardAddr)) <|
    finiteGuardTest guardAddr guardWord mask

private theorem initialize_guard_exec {r W B mask : ℕ} {x : Data (r + 2)}
    (hW : 0 < W) (hB : 1 < B) (hMask : Fits W mask) :
    ∃ z m, ExecBoundedExact W B (initializeGuard mask) x z m ∧ m ≤ 6 ∧
      ((Cond.eq guardAddr guardWord).Holds z ↔ wordBit mask (x.mem 1) = 1) ∧
      LookupFrame guardAddr guardWord x z := by
  let a := x.set guardAddr 1
  let b := a.set guardWord (x.mem 1)
  have ha : ExecBounded (B := Basis.standard) W B (.op (.const guardAddr 1)) x a 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hb : ExecBounded (B := Basis.standard) W B (.op (.load guardWord guardAddr)) a b 1 := by
    have haddr : a.regs guardAddr = 1 := by simp [a, Data.set]
    simpa only [b, haddr, a, Data.set_mem] using
      (ExecBounded.load (w := W) (x := a) (d := guardWord) (show a.regs guardAddr < B by rwa [haddr]))
  have hFrame : LookupFrame guardAddr guardWord x b := by
    refine ⟨rfl, fun k ha hw => ?_⟩
    simp [b, a, Data.set, ha, hw]
  have hWord : b.regs guardWord = x.mem 1 := by simp [b, Data.set]
  obtain ⟨z, hz, hA, hI, hZ⟩ :=
    finiteGuardTest_exec (x := b) guardAddr_ne_guardWord hW hMask
  have hRegOnly : IsRegOnlyCode (finiteGuardTest (guardAddr : Fin (r + 2)) guardWord mask) := by
    repeat' constructor
  have hTest : ExecBounded W B (finiteGuardTest guardAddr guardWord mask) b z 4 :=
    ExecBounded.of_execWithin_regOnly hRegOnly hz.within
  obtain ⟨m, hm, he⟩ := ha.seq (hb.seq hTest)
  exact ⟨z, m, he, hm, by simp [Cond.Holds, hA, hI, hWord], hFrame.trans hZ⟩

private def shiftInstruction {r s : ℕ} (bank : Fin r → Fin s) (base : ℕ) :
    Instr Basis.standard r → Instr Basis.standard s
  | .op o => .op (o.rename bank)
  | .jump k => .jump (base + k)
  | .branch c k => .branch (c.rename bank) (base + k)
  | .halt i => .halt (bank i)
  | .rand d i => .rand (bank d) (bank i)

private noncomputable def shiftState {r s : ℕ} (bank : Fin r → Fin s) (base : ℕ) (z : Data s)
    (u : State r) : State s :=
  ⟨base + u.pc, u.data.extend bank z⟩

private noncomputable def shiftOutcome {r s : ℕ} (bank : Fin r → Fin s) (base : ℕ) (z : Data s) :
    Outcome r → Outcome s
  | .next u => .next (shiftState bank base z u)
  | .halt v => .halt v
  | .fault => .fault

private theorem extended_register {r s : ℕ} {bank : Fin r → Fin s}
    (hbank : bank.Injective) (x : Data r) (z : Data s) (i : Fin r) :
    (x.extend bank z).regs (bank i) = x.regs i := hbank.extend_apply ..

private theorem step_shift {r s W base : ℕ} {bank : Fin r → Fin s} (hbank : bank.Injective)
    {active : Program Basis.standard r} {p : Program Basis.standard s} {z : Data s} {u : State r}
    (hp : p.Contains base (active.map (shiftInstruction bank base))) (hi : u.pc < active.length) :
    step W p (shiftState bank base z u) = shiftOutcome bank base z (step W active u) := by
  have hGet := hp.getElem? (show u.pc < (active.map (shiftInstruction bank base)).length by simpa)
  rw [List.getElem?_map] at hGet
  have hMap : (u.data.extend bank z).comap bank = u.data := Data.comap_extend hbank ..
  cases hAt : active[u.pc]? with
  | none => simp [step, shiftState, hAt, hGet, shiftOutcome]
  | some i =>
    cases i with
    | op o =>
      simp only [step, shiftState, hAt, hGet, Option.map_some, shiftInstruction,
        Op.eval_rename hbank, hMap]
      cases hEval : o.eval W u.data <;> simp [shiftOutcome, shiftState, Nat.add_assoc, Data.extend_extend hbank]
    | jump k => simp [step, shiftState, hAt, hGet, shiftInstruction, shiftOutcome]
    | branch c k =>
      simp only [step, shiftState, hAt, hGet, Option.map_some, shiftInstruction,
        Cond.holds_rename, hMap]
      split <;> simp [shiftOutcome, shiftState, Nat.add_assoc]
    | halt i =>
      simp [step, shiftState, hAt, hGet, shiftInstruction, shiftOutcome, extended_register hbank]
    | rand d i => simp [step, shiftState, hAt, hGet, shiftInstruction, shiftOutcome]

private theorem safe_instruction_shift {r s base B : ℕ} {bank : Fin r → Fin s}
    (hbank : bank.Injective) {active : Program Basis.standard r} {p : Program Basis.standard s}
    {z : Data s} {u : State r} (hp : p.Contains base (active.map (shiftInstruction bank base)))
    (hi : u.pc < active.length) (hs : SafeInstruction active B u) :
    SafeInstruction p B (shiftState bank base z u) := by
  have hGet := hp.getElem? (show u.pc < (active.map (shiftInstruction bank base)).length by simpa)
  rw [List.getElem?_map] at hGet
  intro o ho
  change p[base + u.pc]? = some (.op o) at ho
  rw [hGet] at ho
  cases hAt : active[u.pc]? with
  | none => simp [hAt] at ho
  | some i =>
    cases i <;> simp [hAt, shiftInstruction] at ho
    subst o
    have hb := hs _ hAt
    rename_i instruction
    cases instruction <;> simp only [Op.BoundedAccess, Op.rename, shiftState, extended_register hbank] at * <;> trivial

private theorem safe_run_shift {r s W base B m : ℕ} {bank : Fin r → Fin s} (hbank : bank.Injective)
    {active : Program Basis.standard r} {p : Program Basis.standard s} {z : Data s}
    {input : List ℕ} {u : State r} (hp : p.Contains base (active.map (shiftInstruction bank base)))
    (hAddr : AddressesBelow W active input B) (hr : Runs W active (.init input) u m) :
    Runs W p (shiftState bank base z (.init input)) (shiftState bank base z u) m ∧
      Relation.ReflTransGen (SafeNext W B p) (shiftState bank base z (.init input))
        (shiftState bank base z u) := by
  induction hr with
  | refl => exact ⟨.refl _, .refl⟩
  | @tail a b m hrun hnext ih =>
    have hi : a.pc < active.length := by
      by_contra! h
      simp [Next, step, List.getElem?_eq_none_iff.mpr h] at hnext
    have hStep : Next W p (shiftState bank base z a) (shiftState bank base z b) := by
      rw [Next, step_shift hbank hp hi, hnext]
      rfl
    have hSafe : SafeInstruction active B a := by
      obtain ⟨hl, hs⟩ := hAddr a _ hrun
      intro o ho
      cases o <;> simp only [Op.BoundedAccess]
      · exact hl _ _ ho
      · exact hs _ _ ho
    exact ⟨ih.1.tail _ _ _ _ hStep, ih.2.tail ⟨hStep, safe_instruction_shift hbank hp hi hSafe⟩⟩

/-- The guard tests the database length, then runs either the finite code or the relocated
certified program. The guard's two registers are outside the active program's bank. -/
def guardedProgram {r : ℕ} (mask : ℕ) (small : Code Basis.standard (r + 2))
    (out : Fin (r + 2)) (active : Program Basis.standard r) : Program Basis.standard (r + 2) :=
  let guard := initializeGuard mask
  let largePC := guard.size + 1
  let smallPC := largePC + active.length
  guard.assemble 0 ++ [.branch (.eq guardAddr guardWord) smallPC] ++
    active.map (shiftInstruction (Fin.castAdd 2) largePC) ++ small.assemble smallPC ++ [.halt out]

private theorem init_comap_guard {r : ℕ} {input : List ℕ} {z : Data (r + 2)}
    (hFrame : LookupFrame guardAddr guardWord (.init input) z) :
    z.comap (Fin.castAdd 2 : Fin r → Fin (r + 2)) = .init input := by
  apply Data.ext
  · funext i
    change z.regs (i.castAdd 2) = 0
    refine hFrame.2 _ (fun h => ?_) (fun h => ?_)
    · have hval := congrArg Fin.val h
      exact (Nat.ne_of_lt i.isLt) hval
    · have hval := congrArg Fin.val h
      change i.val = r + 1 at hval
      omega
  · exact hFrame.1

/-- At a fixed input length, a finite bounded execution on the selected side or the original
program on the active side gives the certificate for their single dispatcher. -/
theorem runsWithinAddressBound_guarded {α : Type} {r n B T mask : ℕ}
    {active : Program Basis.standard r} {small : Code Basis.standard (r + 2)}
    (out : Fin (r + 2)) {enc f : ℕ → α → List ℕ}
    (hn : 2 ≤ n) (hB : 1 < B) (hMask : mask < n + B)
    (hInput : ∀ W a, (Data.init (enc W a) : Data (r + 2)).mem 1 = n)
    (hSmall : wordBit mask n = 1 → ∀ W, n + B ≤ 2 ^ W → ∀ a,
      InputFits W (enc W a) ∧ ∀ z, LookupFrame guardAddr guardWord (.init (enc W a)) z →
        ∃ y m, ExecBoundedExact W B small z y m ∧ m + 1 ≤ T ∧
          outputList y.mem (y.regs out) = f W a ∧ y.regs out + (f W a).length < B)
    (hLarge : wordBit mask n ≠ 1 → RunsWithinAddressBound active n B enc f T) :
    RunsWithinAddressBound (guardedProgram mask small out active) n B enc f (T + 7) := by
  let guard : Code Basis.standard (r + 2) := initializeGuard mask
  let largePC := guard.size + 1
  let smallPC := largePC + active.length
  let branch : Instr Basis.standard (r + 2) := .branch (.eq guardAddr guardWord) smallPC
  let large := active.map (shiftInstruction (Fin.castAdd 2) largePC)
  let p := guardedProgram mask small out active
  have hEq : p = guard.assemble 0 ++ [branch] ++ large ++ small.assemble smallPC ++ [.halt out] := rfl
  have hGuard : p.Contains 0 (guard.assemble 0) :=
    ⟨[], [branch] ++ large ++ small.assemble smallPC ++ [.halt out], by simp [hEq], rfl⟩
  have hBranch : p[guard.size]? = some branch := by
    exact Program.Contains.head (q := large ++ small.assemble smallPC ++ [.halt out])
      ⟨guard.assemble 0, [], by simp [hEq, List.append_assoc], by simp⟩
  have hActive : p.Contains largePC large :=
    ⟨guard.assemble 0 ++ [branch], small.assemble smallPC ++ [.halt out],
      by simp [hEq, List.append_assoc], by simp [largePC]⟩
  have hSmallCode : p.Contains smallPC (small.assemble smallPC ++ [.halt out]) :=
    ⟨guard.assemble 0 ++ [branch] ++ large, [], by simp [hEq, List.append_assoc],
      by simp [smallPC, largePC, large]; omega⟩
  intro W hW
  have hWpos : 0 < W := by
    by_contra! hzero
    have he : W = 0 := by omega
    simp [he] at hW
    omega
  have hFitMask : Fits W mask := hMask.trans_le hW
  have hFitAndRun (a : α) : InputFits W (enc W a) ∧
      ∃ (v m : ℕ) (u : State (r + 2)) (i : Fin (r + 2)),
        Runs W p (.init (enc W a)) u m ∧
        Relation.ReflTransGen (SafeNext W B p) (.init (enc W a)) u ∧
        p[u.pc]? = some (.halt i) ∧ u.data.regs i = v ∧
        outputList u.data.mem v = f W a ∧ v + (f W a).length < B ∧ m + 1 ≤ T + 7 := by
    let x : Data (r + 2) := .init (enc W a)
    obtain ⟨z, k, hz, hk, hCond, hFrame⟩ := initialize_guard_exec (x := x) hWpos hB hFitMask
    rw [hInput W a] at hCond
    have hStartRuns := hz.toExec.runs hGuard
    have hStartSafe := safe_assembly (pc := 0) hz hGuard
    by_cases hSelect : wordBit mask n = 1
    · obtain ⟨hFits, hb⟩ := hSmall hSelect W hW a
      obtain ⟨y, m, hy, hm, hyList, hyB⟩ := hb z hFrame
      have hStep := safe_of_branch_pos (W := W) (L := B) (s := ⟨guard.size, z⟩)
        hBranch (hCond.mpr hSelect)
      have hEndRuns := hy.toExec.runs hSmallCode.append_left
      have hEndSafe := safe_assembly hy hSmallCode.append_left
      have hHalt := (hSmallCode.append_right (q₁ := small.assemble smallPC)).head
      exact ⟨hFits, y.regs out, k + 1 + m, ⟨smallPC + small.size, y⟩, out,
        (hStartRuns.tail _ _ _ _ hStep.1).trans hEndRuns, (hStartSafe.tail hStep).trans hEndSafe,
        by simpa using hHalt, rfl, hyList, hyB, by omega⟩
    · obtain ⟨hFits, hRun, hAddr⟩ := hLarge hSelect W hW
      obtain ⟨N, ⟨u, m, v, hu, hHalt, huList, _, rfl⟩, hN⟩ := hRun a W rfl (hFits a)
      change m + 1 ≤ T at hN
      obtain ⟨hBelow, hReturn⟩ := hAddr a
      have hOutBound := hReturn u m v hu hHalt
      rw [huList] at hOutBound
      have hi : u.pc < active.length := by
        by_contra! h
        simp [step, List.getElem?_eq_none_iff.mpr h] at hHalt
      have hFind : ∃ i, active[u.pc]? = some (.halt i) ∧ u.data.regs i = v := by
        cases hAt : active[u.pc]? with
        | none => simp [step, hAt] at hHalt
        | some i =>
          cases i <;> simp [step, hAt] at hHalt
          · split at hHalt <;> contradiction
          · exact ⟨_, rfl, hHalt⟩
      obtain ⟨i, hAt, hiVal⟩ := hFind
      have hStep := safe_of_branch_neg (W := W) (L := B) (s := ⟨guard.size, z⟩)
        hBranch (fun h => hSelect (hCond.mp h))
      have hbank := Fin.castAdd_injective r 2
      have hInit : shiftState (Fin.castAdd 2 : Fin r → Fin (r + 2)) largePC z
          (State.init (enc W a)) = ⟨largePC, z⟩ := by
        simp [shiftState, State.init, ← init_comap_guard hFrame, Data.extend_comap hbank]
      obtain ⟨hEndRuns, hEndSafe⟩ := safe_run_shift (z := z) hbank hActive hBelow hu
      rw [hInit] at hEndRuns hEndSafe
      have hAt' := hActive.getElem? (show u.pc < large.length by simpa [large] using hi)
      simp only [large, List.getElem?_map, hAt, Option.map_some, shiftInstruction] at hAt'
      exact ⟨hFits a, v, k + 1 + m, shiftState (Fin.castAdd 2) largePC z u, i.castAdd 2,
        (hStartRuns.tail _ _ _ _ hStep.1).trans hEndRuns, (hStartSafe.tail hStep).trans hEndSafe,
        hAt', by simpa [shiftState, extended_register hbank] using hiVal, huList, hOutBound, by omega⟩
  refine ⟨fun a => (hFitAndRun a).1, ?_, ?_⟩
  · intro a w hw _
    subst w
    obtain ⟨v, m, u, i, hr, _, hhalt, hv, hlist, hbound, ht⟩ := (hFitAndRun a).2
    exact ⟨m + 1, ⟨u, m, v, hr, by rw [step_halt hhalt, hv], hlist,
      hbound.trans_le ((Nat.le_add_left B n).trans hW), rfl⟩, ht⟩
  · intro a
    obtain ⟨v, m, u, i, hr, hSafe, hhalt, hv, hlist, hbound, _⟩ := (hFitAndRun a).2
    refine ⟨?_, ?_⟩
    · intro u' m' hr'
      have hInstr := safe_of_certified_run hSafe hhalt u' (reaches_of_runs hr')
      exact ⟨fun d a h => hInstr (.load d a) h, fun a v h => hInstr (.store a v) h⟩
    · intro u' m' v' hr' hhalt'
      have hh : step W p u = .halt v := by rw [step_halt hhalt, hv]
      have he := halt_state_unique hr hr' hh hhalt'
      subst u'
      have hval : v = v' := Outcome.halt.inj (hh.symm.trans hhalt')
      simpa only [← hval, hlist] using hbound

/-- Compile the active program with a finite lookup branch selected by the length mask. -/
def withFiniteRows {r : ℕ} (mask : ℕ) (rows : List (List ℕ × List ℕ))
    (active : Program Basis.standard r) : Program Basis.standard (r + 2) :=
  guardedProgram mask
    (finiteRowsCode guardAddr guardWord guardAddr (.op (.copy guardAddr guardAddr)) rows)
    guardAddr active

/-- Attach exact finite rows to an already certified active program. Row scanning is charged
only in the selected branch. -/
theorem runsWithinAddressBound_withFiniteRows {α : Type} {r n B T mask : ℕ}
    {active : Program Basis.standard r} {rows : List (List ℕ × List ℕ)} {enc f : ℕ → α → List ℕ}
    (hn : 2 ≤ n) (hB : 1 < B) (hMask : mask < n + B)
    (hInput : ∀ W a, (Data.init (enc W a) : Data (r + 2)).mem 1 = n)
    (hSmall : wordBit mask n = 1 → ∀ W, n + B ≤ 2 ^ W → ∀ a,
      InputFits W (enc W a) ∧
      ((rows.find? (fun row => row.1 == enc W a)).map Prod.snd = some (f W a)) ∧
      (∀ row ∈ rows, row.1.length < B ∧ row.2.length < B ∧
        (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v)))
    (hTime : wordBit mask n = 1 → finiteRowsSteps rows + 1 ≤ T)
    (hLarge : wordBit mask n ≠ 1 → RunsWithinAddressBound active n B enc f T) :
    RunsWithinAddressBound (withFiniteRows mask rows active) n B enc f (T + 7) := by
  apply runsWithinAddressBound_guarded guardAddr hn hB hMask hInput ?_ hLarge
  intro hSet W hW a
  obtain ⟨hFit, hFind, hRows⟩ := hSmall hSet W hW a
  refine ⟨hFit, fun z hz => ?_⟩
  have hInit : outputList z.mem 0 = enc W a := by rw [hz.1, outputList_init]
  have hFound : rows.find? (fun row => row.1 == enc W a) ≠ none := by
    intro h
    simp [h] at hFind
  obtain ⟨y, hy, hPost⟩ := finiteRowsCode_exec (addr := guardAddr) (word := guardWord)
    (out := guardAddr) (T := 0) (fallback := .op (.copy guardAddr guardAddr)) (Q := fun _ => False)
    guardAddr_ne_guardWord ((Nat.le_add_left B n).trans hW) rows hInit
    (fun h => (hFound h).elim) hRows
  rw [hFind] at hPost
  obtain ⟨m, hm, he⟩ := hy
  obtain ⟨hOut, hList, hBound⟩ := hPost
  exact ⟨y, m, he, by have ht := hTime hSet; omega,
    by rwa [hOut], by simpa [hOut] using hBound⟩

end DesignPIR.Lib.RTreeTime
