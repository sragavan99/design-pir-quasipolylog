import DesignPIR.Lib.Summaries.ReadField

/-! A fixed sequence of consecutive, register-sized packed fields. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM

/-- Destination and width registers for one packed field. The lower 23 registers hold
field values and widths. Register `30` holds the packed base and `31` the bit cursor. -/
abbrev FieldRegisters := Fin 23 × Fin 23

/-- Embed a field or width register in the full bank. -/
def fieldRegister (i : Fin 23) : Fin 32 := Fin.castLE (by decide) i

def fieldBank (field : FieldRegisters) : Fin 11 → Fin 32 :=
  ![fieldRegister field.1, 30, 31, fieldRegister field.2, 23, 24, 25, 26, 27, 28, 29]

theorem fieldBank_inj (field : FieldRegisters) (h : field.1 ≠ field.2) :
    (fieldBank field).Injective := by
  intro i j he
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    have hv := congrArg Fin.val he
    simp [fieldBank, fieldRegister] at hv
  all_goals omega

private theorem fieldBank_away (field : FieldRegisters) (i : Fin 23)
    (ho : i ≠ field.1) (hs : i ≠ field.2) (j : Fin 11) :
    fieldBank field j ≠ fieldRegister i := by
  intro h
  have hv := congrArg Fin.val h
  fin_cases j <;> simp [fieldBank, fieldRegister] at hv <;> omega

def readOneFieldCode (field : FieldRegisters) : Code Basis.standard 32 :=
  .seq (readFieldCode.rename (fieldBank field)) (.op (Op.bin .add 31 31 (fieldRegister field.2)))

/-- Read a static sequence of fields. Each field uses the width in its assigned register
and advances the bit cursor. Every field width is a runtime input. -/
def readFieldsCode : List FieldRegisters → Code Basis.standard 32
  | [] => .op (.copy 30 30)
  | field :: rest => .seq (readOneFieldCode field) (readFieldsCode rest)

/-- Logical register state after a single field and cursor advance. -/
def readOneField (W : ℕ) (field : FieldRegisters) (x : Data 32) : Data 32 :=
  let size := x.regs (fieldRegister field.2)
  (x.set (fieldRegister field.1) (readField W (x.regs 30) (x.regs 31) size x.mem)).set 31
    (x.regs 31 + size)

/-- The logical outputs of consecutive reads. -/
def readFields (W : ℕ) (fields : List FieldRegisters) (x : Data 32) : Data 32 :=
  fields.foldl (fun y field => readOneField W field y) x

/-- Word fit and memory access requirements for the field sequence. -/
def ReadFieldsFit (W : ℕ) : List FieldRegisters → Data 32 → Prop
  | [], _ => True
  | field :: rest, x =>
    let size := x.regs (fieldRegister field.2)
    field.1 ≠ field.2 ∧ size ≤ W ∧ Fits W (x.regs 31 + size) ∧
      (∀ i < size, Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
        Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))) ∧
      ReadFieldsFit W rest (readOneField W field x)

/-- Fourteen instructions per bit plus six per field, with one final no-op. -/
def readFieldsCost (W : ℕ) : List FieldRegisters → Data 32 → ℕ
  | [], _ => 1
  | field :: rest, x =>
    14 * x.regs (fieldRegister field.2) + 6 + readFieldsCost W rest (readOneField W field x)

/-- Agreement on the user registers, input base, cursor and memory. -/
def FieldReadState (a x : Data 32) : Prop :=
  (∀ i : Fin 23, a.regs (fieldRegister i) = x.regs (fieldRegister i)) ∧
    a.regs 30 = x.regs 30 ∧ a.regs 31 = x.regs 31 ∧ a.mem = x.mem

theorem readOneFieldCode_exec {W : ℕ} (hW : 0 < W) (field : FieldRegisters) (a x : Data 32)
    (hax : FieldReadState a x) (hregister : field.1 ≠ field.2)
    (hsize : x.regs (fieldRegister field.2) ≤ W)
    (hcursor : Fits W (x.regs 31 + x.regs (fieldRegister field.2)))
    (hmem : ∀ i < x.regs (fieldRegister field.2), Fits W (x.regs 30 + (x.regs 31 + i) / W) ∧
      Fits W (x.mem (x.regs 30 + (x.regs 31 + i) / W))) :
    ∃ z, ExecWithin W (readOneFieldCode field) a z (14 * x.regs (fieldRegister field.2) + 6) ∧
      FieldReadState z (readOneField W field x) := by
  obtain ⟨hregs, hbase, hstart, hm⟩ := hax
  have hview :
      ∃ b, ExecWithin W readFieldCode (a.comap (fieldBank field)) b
          (14 * x.regs (fieldRegister field.2) + 5) ∧
        b.regs 0 = readField W (x.regs 30) (x.regs 31) (x.regs (fieldRegister field.2)) x.mem ∧
        b.regs 1 = x.regs 30 ∧ b.regs 2 = x.regs 31 ∧
        b.regs 3 = x.regs (fieldRegister field.2) ∧ b.mem = x.mem := by
    have h1 : (a.comap (fieldBank field)).regs 1 = x.regs 30 := hbase
    have h2 : (a.comap (fieldBank field)).regs 2 = x.regs 31 := hstart
    have h3 : (a.comap (fieldBank field)).regs 3 = x.regs (fieldRegister field.2) := hregs _
    simpa only [h1, h2, h3, Data.comap_mem, hm] using
      (readFieldCode_exec hW (a.comap (fieldBank field)) (by rwa [h3]) (by rwa [h2, h3])
        (by simpa only [h1, h2, h3, Data.comap_mem, hm] using hmem))
  obtain ⟨b, hb, ⟨hbout, hbbase, hbstart, hbsize, hbmem⟩, hbframe⟩ :=
    ExecWithin.rename_post (fieldBank_inj field hregister) hview
  change b.regs (fieldRegister field.1) = _ at hbout
  change b.regs 30 = _ at hbbase
  change b.regs 31 = _ at hbstart
  change b.regs (fieldRegister field.2) = _ at hbsize
  have hsum : Fits W (b.regs 31 + b.regs (fieldRegister field.2)) := by rwa [hbstart, hbsize]
  let z := b.set 31 (x.regs 31 + x.regs (fieldRegister field.2))
  have hstep : Exec W (.op (Op.bin .add 31 31 (fieldRegister field.2))) b z 1 := by
    simpa only [z, BinOp.eval, hbstart, hbsize] using
      (Exec.bin (f := .add) (d := 31) (i := 31) (j := fieldRegister field.2) (x := b) hsum)
  have hfieldNe (i : Fin 23) : fieldRegister i ≠ 31 := by
    intro h
    have e := congrArg Fin.val h
    have hi := i.isLt
    change i.val = 31 at e
    omega
  have hInjective : fieldRegister.Injective := fun _ _ h => Fin.ext (congrArg (fun i : Fin 32 => i.val) h)
  refine ⟨z, hb.seq hstep.within, ?_, ?_, ?_, hbmem⟩
  · intro i
    rw [show z.regs (fieldRegister i) = b.regs (fieldRegister i) by simp [z, Data.set_regs, hfieldNe]]
    unfold readOneField
    simp only [Data.set_regs, Function.update_of_ne (hfieldNe i)]
    by_cases hi : i = field.1
    · subst i
      rw [Function.update_self, hbout]
    · rw [Function.update_of_ne (fun e => hi (hInjective e))]
      by_cases hs : i = field.2
      · subst i
        exact hbsize
      · exact (hbframe (fieldRegister i) (fieldBank_away field i hi hs)).trans (hregs i)
  · have hne : (30 : Fin 32) ≠ fieldRegister field.1 := by
      intro e
      have hv := congrArg Fin.val e
      have hi := field.1.isLt
      change 30 = field.1.val at hv
      omega
    simpa [z, readOneField, Data.set_regs, hne] using hbbase
  · simp [z, readOneField, Data.set_regs]

/-- Run a fixed sequence using widths supplied in registers. The cost and access hypotheses
are computed from the logical state, so callers can ignore scratch changes between reads. -/
theorem readFieldsCode_exec {W : ℕ} (hW : 0 < W) (fields : List FieldRegisters) (a x : Data 32)
    (hax : FieldReadState a x) (hfit : ReadFieldsFit W fields x) :
    ∃ z, ExecWithin W (readFieldsCode fields) a z (readFieldsCost W fields x) ∧
      FieldReadState z (readFields W fields x) := by
  induction fields generalizing a x with
  | nil =>
    have hself : a.set 30 (a.regs 30) = a := Data.ext (Function.update_eq_self _ _) rfl
    have he : Exec W (readFieldsCode []) a a 1 := by
      simpa only [readFieldsCode, hself] using
        (Exec.copy (B := Basis.standard) (d := 30) (s := 30) (x := a))
    exact ⟨a, he.within, hax⟩
  | cons field fields ih =>
    obtain ⟨hregister, hsize, hcursor, hmem, htail⟩ := hfit
    obtain ⟨b, hb, hpost⟩ := readOneFieldCode_exec hW field a x hax hregister hsize hcursor hmem
    obtain ⟨z, hz, hresult⟩ := ih b (readOneField W field x) hpost htail
    exact ⟨z, hb.seq hz, hresult⟩

end DesignPIR.Lib.Summaries
