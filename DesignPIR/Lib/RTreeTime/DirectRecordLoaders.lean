import DesignPIR.Lib.RTreeTime.DirectRecordEvaluator
import DesignPIR.Lib.TreeServers.RecordDescriptor

/-! Read staged geometry for the binary root and subsequent record transitions. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RAddr TreeMain TreeServers

open private readRegisters readRegistersState read_registers_exec
  from DesignPIR.Lib.TreeServers.RecordDescriptor

/-- Registers receiving input width, shared mask, shared word or array base, positions,
active group count, group width, letter width, output width and the high shared word. -/
def directRecordLoaderTargets : Fin 9 → Fin 64 := ![1, 2, 3, 4, 5, 6, 7, 8, 10]

private def directRecordReadBank : Fin 53 → Fin 64 :=
  fun i => ((Equiv.swap (51 : Fin 53) 29) ((Equiv.swap (52 : Fin 53) 28) i)).castAdd 11

private theorem directRecordReadBank_injective : directRecordReadBank.Injective :=
  (Fin.castAdd_injective 53 11).comp
    ((Equiv.swap (51 : Fin 53) 29).injective.comp (Equiv.swap (52 : Fin 53) 28).injective)

private def directRecordReadRegisters : List (Fin 53) := [1, 2, 3, 4, 5, 6, 7, 8, 10]

/-- Read the nine-word descriptor numbered `row` from the table in register 54.
Register 29 is a temporary read cursor and register 28 holds one. -/
def directRecordLoaderCode (row : ℕ) : Code Basis.standard 64 :=
  .seq (.op (.const 29 (9 * row))) <|
  .seq (.op (.bin .add 29 54 29)) <|
  (readRegisters directRecordReadRegisters).rename directRecordReadBank

/-- The binary root is the first row of the staged descriptor table. -/
def directRecordLoadRoot : Code Basis.standard 64 := directRecordLoaderCode 0

/-- Descendants use the same physical slots, with a compact shared-letter array base
in place of the root's expanded word. -/
def directRecordLoadRow (row : ℕ) : Code Basis.standard 64 := directRecordLoaderCode row

private theorem direct_record_read_fields {base : ℕ} {x : Data 53} {words : Fin 9 → ℕ}
    (hx : x.regs 51 = base) (hmem : Block.HoldsList base (List.ofFn words) x.mem) :
    ∃ y, y = readRegistersState directRecordReadRegisters x ∧ y.mem = x.mem ∧
      ∀ i : Fin 9, y.regs (![1, 2, 3, 4, 5, 6, 7, 8, 10] i) = words i := by
  have hWord (i : Fin 9) : x.mem (base + i.val) = words i := by
    have hi : i.val < (List.ofFn words).length := by simp
    have h := hmem.get i.val hi
    simpa only [List.getElem_ofFn] using h
  have h0 : x.mem base = words 0 := by simpa using hWord 0
  have h1 : x.mem (base + 1) = words 1 := hWord 1
  have h2 : x.mem (base + 2) = words 2 := hWord 2
  have h3 : x.mem (base + 3) = words 3 := hWord 3
  have h4 : x.mem (base + 4) = words 4 := hWord 4
  have h5 : x.mem (base + 5) = words 5 := hWord 5
  have h6 : x.mem (base + 6) = words 6 := hWord 6
  have h7 : x.mem (base + 7) = words 7 := hWord 7
  have h8 : x.mem (base + 8) = words 8 := hWord 8
  refine ⟨_, rfl, rfl, ?_⟩
  intro i
  fin_cases i <;> simp +decide [directRecordReadRegisters, readRegistersState, Data.set_mem,
    Data.set_regs, hx, Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The loader reads exactly the designated row, leaves memory unchanged, and
preserves the comparison constant and the caller's preparation registers. -/
theorem direct_record_loader_execBounded {W L row : ℕ} {x : Data 64} (words : Fin 9 → ℕ)
    (hOne : x.regs 28 = 1)
    (hFit : Fits W (x.regs 54 + 9 * row + 9))
    (hBound : x.regs 54 + 9 * row + 9 ≤ L)
    (hmem : Block.HoldsList (x.regs 54 + 9 * row) (List.ofFn words) x.mem)
    (keep : ℕ → Prop) :
    ∃ a, ExecBounded W L (directRecordLoaderCode row) x a 21 ∧
      DirectRecordFrame keep x a ∧ a.regs 28 = 1 ∧ a.mem = x.mem ∧
      ∀ i, a.regs (directRecordLoaderTargets i) = words i := by
  let base := x.regs 54 + 9 * row
  let u := x.set 29 (9 * row)
  let v := u.set 29 base
  have hu : ExecBounded (B := Basis.standard) W L (.op (.const 29 (9 * row))) x u 1 :=
    ExecBounded.const (hFit.of_le (by omega))
  have hSum : BinOp.add.eval (u.regs 54) (u.regs 29) = base := by
    rw [show u.regs 54 = x.regs 54 from Data.set_regs_of_ne (by decide) _,
      show u.regs 29 = 9 * row from Data.set_regs_self ..]
    rfl
  have hv : ExecBounded W L (.op (.bin .add 29 54 29)) u v 1 := by
    dsimp only [v]
    rw [← hSum]
    exact ExecBounded.bin (hSum.symm ▸ hFit.of_le (by unfold base; omega))
  let s := v.comap directRecordReadBank
  have hsBase : s.regs 51 = base := by
    change v.regs 29 = base
    exact Data.set_regs_self ..
  have hsOne : s.regs 52 = 1 := by
    change v.regs 28 = 1
    exact (Data.set_regs_of_ne (by decide : (28 : Fin 64) ≠ 29) _).trans
      ((Data.set_regs_of_ne (by decide : (28 : Fin 64) ≠ 29) _).trans hOne)
  obtain ⟨b, hbState, hbMem, hbValues⟩ := direct_record_read_fields (x := s) hsBase hmem
  have hb : ExecBounded W L (readRegisters directRecordReadRegisters) s b 19 := by
    rw [hbState]
    exact read_registers_exec directRecordReadRegisters hsOne (by decide)
      (by rw [hsBase]; exact hFit) (by rw [hsBase]; exact hBound)
  obtain ⟨a, ha, ⟨haMem, haValues⟩, _⟩ :=
    execBounded_rename_post (x := v) directRecordReadBank_injective
      (Q := fun t => t.mem = x.mem ∧
        ∀ i : Fin 9, t.regs (![1, 2, 3, 4, 5, 6, 7, 8, 10] i) = words i)
      ⟨b, hb, hbMem, hbValues⟩
  have he : ExecBounded W L (directRecordLoaderCode row) x a 21 := hu.seq (hv.seq ha)
  have hHigh : ∀ r : Fin 64, 53 ≤ r.val → (directRecordLoaderCode 0).Preserves r := by decide
  refine ⟨a, he, ⟨fun r hr => he.regs_eq (show (directRecordLoaderCode row).Preserves r from hHigh r hr),
    fun p _ => congrFun haMem p⟩, (he.regs_eq (by
      exact (show (directRecordLoaderCode 0).Preserves 28 by decide))).trans hOne, haMem, ?_⟩
  intro i
  have hBank : directRecordReadBank (![1, 2, 3, 4, 5, 6, 7, 8, 10] i) =
      directRecordLoaderTargets i := by
    fin_cases i <;> decide
  rw [← hBank]
  exact haValues i

/-- The kernel sees the loaded row and the selected buffer addresses, with preparation
registers and the memory image unchanged. -/
structure DirectRecordLoaderState (words : Fin 9 → ℕ) (inB : Bool) (x b : Data 64) : Prop where
  fields : ∀ i, b.regs (directRecordLoaderTargets i) = words i
  memory : b.mem = x.mem
  inputBase : b.regs 0 = x.regs (directRecordBufferReg inB)
  outputBase : b.regs 9 = x.regs (directRecordBufferReg (!inB))
  registers : ∀ r : Fin 64, 53 ≤ r.val → b.regs r = x.regs r

private theorem directRecordLoaderState_of_load {words : Fin 9 → ℕ} {inB : Bool} {x a : Data 64}
    {keep : ℕ → Prop} (hf : DirectRecordFrame keep x a) (hm : a.mem = x.mem)
    (hw : ∀ i, a.regs (directRecordLoaderTargets i) = words i) :
    DirectRecordLoaderState words inB x (directBufferState inB a) := by
  refine ⟨?_, hm, ?_, ?_, ?_⟩
  · intro i
    have hne0 : directRecordLoaderTargets i ≠ 0 := by fin_cases i <;> decide
    have hne9 : directRecordLoaderTargets i ≠ 9 := by fin_cases i <;> decide
    simp only [directBufferState, Data.set_regs_of_ne hne9, Data.set_regs_of_ne hne0, hw i]
  · simp only [directBufferState, Data.set_regs_of_ne (by decide : (0 : Fin 64) ≠ 9), Data.set_regs_self]
    exact hf.regs _ (by cases inB <;> decide)
  · simp only [directBufferState, Data.set_regs_self]
    exact hf.regs _ (by cases inB <;> decide)
  · intro r hr
    have hne0 : r ≠ 0 := by rintro rfl; contradiction
    have hne9 : r ≠ 9 := by rintro rfl; contradiction
    simp only [directBufferState, Data.set_regs_of_ne hne9, Data.set_regs_of_ne hne0, hf.regs r hr]

/-- The first staged row supplies exactly the executable binary-root loader contract. -/
theorem direct_record_load_root_hload {W L kernelTime outWidth outBits : ℕ} {x : Data 64}
    {step : ForwardRecordStep} {keep : ℕ → Prop} (words : Fin 9 → ℕ) (hOne : x.regs 28 = 1)
    (hFit : Fits W (x.regs 54 + 9)) (hBound : x.regs 54 + 9 ≤ L)
    (hmem : Block.HoldsList (x.regs 54) (List.ofFn words) x.mem)
    (hReady : ∀ b, DirectRecordLoaderState words false x b →
      DirectRecordRootLoaded W L keep step b ∧ b.regs 8 = outWidth ∧ b.regs 6 = outBits ∧
      7 * b.regs 1 + 7 + letterArrayProjectTime (b.comap directTransitionBank) + 10 ≤ kernelTime) :
    ∃ a, ExecBounded W L directRecordLoadRoot x a 21 ∧ DirectRecordFrame keep x a ∧ a.regs 28 = 1 ∧
      let b := directBufferState false a
      DirectRecordRootLoaded W L keep step b ∧ b.regs 8 = outWidth ∧ b.regs 6 = outBits ∧
      7 * b.regs 1 + 7 + letterArrayProjectTime (b.comap directTransitionBank) + 10 ≤ kernelTime := by
  obtain ⟨a, ha, hf, hone, hm, hw⟩ := direct_record_loader_execBounded (row := 0) words hOne
    (by simpa using hFit) (by simpa using hBound) (by simpa using hmem) keep
  exact ⟨a, ha, hf, hone, hReady _ (directRecordLoaderState_of_load hf hm hw)⟩

/-- A staged descendant row supplies exactly the executable array-transition loader
contract, including the caller's protected output range. -/
theorem direct_record_load_row_hload {W L row kernelTime record outWidth outBits : ℕ} {x : Data 64}
    {step : ForwardRecordStep} {keep : ℕ → Prop} (words : Fin 9 → ℕ) (inB : Bool) (hOne : x.regs 28 = 1)
    (hFit : Fits W (x.regs 54 + 9 * row + 9)) (hBound : x.regs 54 + 9 * row + 9 ≤ L)
    (hmem : Block.HoldsList (x.regs 54 + 9 * row) (List.ofFn words) x.mem)
    (hReady : ∀ b, DirectRecordLoaderState words inB x b →
      WideDirectTransitionCall W L (b.comap directTransitionBank) step record ∧
      b.regs 8 = outWidth ∧ b.regs 7 * b.regs 6 = outBits ∧
      (∀ p, keep p → p < b.regs 9 ∨ b.regs 9 + b.regs 8 ≤ p) ∧
      wideDirectTransitionTime (b.comap directTransitionBank) + 3 ≤ kernelTime) :
    ∃ a, ExecBounded W L (directRecordLoadRow row) x a 21 ∧ DirectRecordFrame keep x a ∧ a.regs 28 = 1 ∧
      let b := directBufferState inB a
      WideDirectTransitionCall W L (b.comap directTransitionBank) step record ∧
      b.regs 8 = outWidth ∧ b.regs 7 * b.regs 6 = outBits ∧
      (∀ p, keep p → p < b.regs 9 ∨ b.regs 9 + b.regs 8 ≤ p) ∧
      wideDirectTransitionTime (b.comap directTransitionBank) + 3 ≤ kernelTime := by
  obtain ⟨a, ha, hf, hone, hm, hw⟩ := direct_record_loader_execBounded words hOne hFit hBound hmem keep
  exact ⟨a, ha, hf, hone, hReady _ (directRecordLoaderState_of_load hf hm hw)⟩

end DesignPIR.Lib.RTreeTime
