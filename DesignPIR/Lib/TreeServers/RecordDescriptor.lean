import DesignPIR.Lib.TreeServers.ProbeRecord

/-! Load normalized geometry descriptors into the packed record routines. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

/-- A description of the shared restriction and the flat terminal-major position row. -/
structure RecordDescriptor where
  sharedMask : ℕ
  sharedWord : ℕ
  recordWidth : ℕ
  letterBits : ℕ
  geometry : ℕ
  positionCount : ℕ

/-- The descriptor's six consecutive machine words. -/
def RecordDescriptor.words (d : RecordDescriptor) : List ℕ :=
  [d.sharedMask, d.sharedWord, d.recordWidth, d.letterBits, d.geometry, d.positionCount]

private def readRegisters : List (Fin 53) → Code Basis.standard 53
  | [] => .op (.copy 51 51)
  | r :: rs =>
    .seq (.op (.load r 51)) <|
    .seq (.op (.bin .add 51 51 52)) (readRegisters rs)

private def readRegistersState : List (Fin 53) → Data 53 → Data 53
  | [], x => x.set 51 (x.regs 51)
  | r :: rs, x =>
    readRegistersState rs ((x.set r (x.mem (x.regs 51))).set 51 (x.regs 51 + 1))

/-- Read six words from the pointer in slot 51, with one in slot 52, and advance
the pointer. The loaded descriptor occupies slots 1–4 and 14–15 of the record kernel. -/
def readRecordDescriptorCode : Code Basis.standard 53 :=
  readRegisters [1, 2, 3, 4, 14, 15]

private theorem read_registers_exec {W L : ℕ} (rs : List (Fin 53)) {x : Data 53}
    (hone : x.regs 52 = 1) (hregs : ∀ r ∈ rs, r ≠ 51 ∧ r ≠ 52)
    (hfit : Fits W (x.regs 51 + rs.length)) (hL : x.regs 51 + rs.length ≤ L) :
    ExecBounded W L (readRegisters rs) x (readRegistersState rs x) (2 * rs.length + 1) := by
  induction rs generalizing x with
  | nil => exact ExecBounded.copy
  | cons r rs ih =>
    let addr := x.regs 51
    let a := x.set r (x.mem addr)
    let b := a.set 51 (addr + 1)
    have hne := hregs r (by simp)
    have ha : ExecBounded (B := Basis.standard) W L (.op (.load r 51)) x a 1 := by
      exact ExecBounded.load (by simp only [List.length_cons] at hL; omega)
    have haAddr : a.regs 51 = addr := by simp [a, addr, Data.set, hne.1.symm]
    have haOne : a.regs 52 = 1 := by simp [a, Data.set, hne.2.symm, hone]
    have hf : Fits W (addr + 1) := hfit.of_le (by simp only [List.length_cons, addr]; omega)
    have hb : ExecBounded W L (.op (.bin .add 51 51 52)) a b 1 := by
      have h : BinOp.add.eval (a.regs 51) (a.regs 52) = addr + 1 := by rw [haAddr, haOne]; rfl
      simpa only [b, h] using (ExecBounded.bin (L := L) (x := a) (f := .add)
        (d := 51) (i := 51) (j := 52) (h.symm ▸ hf))
    have hbOne : b.regs 52 = 1 := by simp [b, Data.set, haOne]
    have hbAddr : b.regs 51 = addr + 1 := by simp [b, Data.set]
    have hend : b.regs 51 + rs.length = x.regs 51 + (r :: rs).length := by
      rw [hbAddr, List.length_cons]
      dsimp only [addr]
      omega
    have htail := ih hbOne (fun s hs => hregs s (List.mem_cons_of_mem _ hs))
      (hend ▸ hfit) (hend ▸ hL)
    exact (ha.seq (hb.seq htail)).mono (by simp only [List.length_cons]; omega)

/-- Every descriptor read is below the caller's exclusive memory frontier. -/
theorem read_record_descriptor_execBounded {W L base : ℕ} {x : Data 53}
    (d : RecordDescriptor) (hbase : x.regs 51 = base) (hone : x.regs 52 = 1)
    (hfit : Fits W (base + 6)) (hL : base + 6 ≤ L)
    (hmem : Block.HoldsList base d.words x.mem) :
    ∃ y, ExecBounded W L readRecordDescriptorCode x y 13 ∧
      y.regs 1 = d.sharedMask ∧ y.regs 2 = d.sharedWord ∧ y.regs 3 = d.recordWidth ∧
      y.regs 4 = d.letterBits ∧ y.regs 14 = d.geometry ∧ y.regs 15 = d.positionCount ∧
      y.regs 51 = base + 6 ∧ y.mem = x.mem ∧
      ∀ i, i ∉ ([1, 2, 3, 4, 14, 15, 51] : List (Fin 53)) → y.regs i = x.regs i := by
  have hm (i : Fin 6) : x.mem (base + i.val) = d.words[i.val]'(by exact i.isLt) := hmem i
  have h₀ : x.mem base = d.sharedMask := by simpa [RecordDescriptor.words] using hm 0
  have h₁ : x.mem (base + 1) = d.sharedWord := hm 1
  have h₂ : x.mem (base + 2) = d.recordWidth := hm 2
  have h₃ : x.mem (base + 3) = d.letterBits := hm 3
  have h₄ : x.mem (base + 4) = d.geometry := hm 4
  have h₅ : x.mem (base + 5) = d.positionCount := hm 5
  let y := readRegistersState [1, 2, 3, 4, 14, 15] x
  have he : ExecBounded W L readRecordDescriptorCode x y 13 :=
    read_registers_exec [1, 2, 3, 4, 14, 15] hone (by decide) (hbase ▸ hfit) (hbase ▸ hL)
  have hs : y = (((((((((((((x.set 1 d.sharedMask).set 51 (base + 1)).set
      2 d.sharedWord).set 51 (base + 2)).set 3 d.recordWidth).set 51 (base + 3)).set
      4 d.letterBits).set 51 (base + 4)).set 14 d.geometry).set 51 (base + 5)).set
      15 d.positionCount).set 51 (base + 6)).set 51 (base + 6)) := by
    simp +decide [y, readRegistersState, Data.set_regs, Data.set_mem, hbase, Nat.add_assoc, h₀, h₁, h₂, h₃, h₄, h₅]
  refine ⟨y, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [hs]
  all_goals try solve | simp +decide [Data.set_regs, Data.set_mem]
  intro i hi
  have hn (r : Fin 53) (hr : r ∈ ([1, 2, 3, 4, 14, 15, 51] : List (Fin 53))) : i ≠ r := by
    rintro rfl
    exact hi hr
  simp only [Data.set_regs, Function.update_of_ne (hn 1 (by decide)),
    Function.update_of_ne (hn 2 (by decide)), Function.update_of_ne (hn 3 (by decide)),
    Function.update_of_ne (hn 4 (by decide)), Function.update_of_ne (hn 14 (by decide)),
    Function.update_of_ne (hn 15 (by decide)), Function.update_of_ne (hn 51 (by decide))]

end DesignPIR.Lib.TreeServers
