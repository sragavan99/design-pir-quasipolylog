import DesignPIR.Lib.TreeServers.DecodingWeightRows
import DesignPIR.Lib.TreeServers.TerminalQueryRows

/-! Build the stage-ordered coefficient pointers consumed by a leaf's decoding-weight gather. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeClient

/-- Convert a stage pointer table and its colex ordinals to the input of the
bounded decoding-weight gather. Each stage can have a different row dimension. -/
theorem decoding_rows_at_of_stage_rows {W L count left right limit : ℕ}
    {mem : ℕ → ℕ} {rowLength : Fin count → ℕ}
    (rowBase : Fin count → ℕ) (ordinal : (i : Fin count) → Fin (rowLength i))
    (coefficients : (i : Fin count) → Bits (rowLength i)) (weights : List F2)
    (hWeights : List.ofFn (fun i => coefficients i (ordinal i)) = weights)
    (hFit : Fits W limit) (hLimit : limit ≤ L)
    (hLeft : left + count ≤ limit) (hRight : right + count ≤ limit)
    (hPointers : ∀ i : Fin count, mem (left + i.val) = rowBase i)
    (hOrdinals : Block.HoldsList right (List.ofFn fun i : Fin count => (ordinal i).val) mem)
    (hRowEnd : ∀ i, rowBase i + rowLength i ≤ limit)
    (hRows : ∀ i, BitsAt (rowBase i) mem (coefficients i)) :
    ∃ picks, DecodingRowsAt W L left right picks mem ∧ picks.map DecodingRowPick.bit = weights := by
  let pick (i : Fin count) : DecodingRowPick :=
    ⟨rowBase i, (ordinal i).val, coefficients i (ordinal i)⟩
  let picks := List.ofFn pick
  have hLen : picks.length = count := List.length_ofFn
  refine ⟨picks, ⟨hFit.of_le (hLen.symm ▸ hLeft), hFit.of_le (hLen.symm ▸ hRight),
    (hLen.symm ▸ hLeft).trans hLimit, (hLen.symm ▸ hRight).trans hLimit, ?_, ?_, ?_⟩, ?_⟩
  · have hMap : picks.map DecodingRowPick.base = List.ofFn rowBase := by
      simp [picks, List.map_ofFn, Function.comp_def, pick]
    rw [hMap]
    intro i
    have hi : i.val < count := by simpa only [List.length_ofFn] using i.isLt
    change mem (left + i.val) = (List.ofFn rowBase)[i.val]
    rw [List.getElem_ofFn]
    exact hPointers ⟨i.val, hi⟩
  · rw [show picks.map DecodingRowPick.ordinal = List.ofFn (fun i : Fin count => (ordinal i).val) by
      simp [picks, List.map_ofFn, Function.comp_def, pick]]
    exact hOrdinals
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hi := (ordinal i).isLt
    have he := hRowEnd i
    refine ⟨hFit.of_le (by change rowBase i + (ordinal i).val ≤ limit; omega),
      by change rowBase i + (ordinal i).val < L; omega, hRows i (ordinal i)⟩
  · simpa [picks, List.map_ofFn, Function.comp_def, pick] using hWeights

/-- One row callback per stage builds the bounded decoding-weight inputs. Existing
colex answer digits lie below the pointer table and survive the whole loop. -/
theorem decoding_weight_inputs_execBounded_framed {r W L count T left right initialFrontier rowBudget limit : ℕ}
    {x : Data r} (bank : Fin 11 → Fin r) (hBank : bank.Injective) (emit : Code Basis.standard r)
    (protectedReg : Fin r → Prop) (hProtected : ∀ i, ¬protectedReg (bank i))
    (protectedAddr : ℕ → Prop)
    (hProtectedAddr : ∀ addr, protectedAddr addr → addr < left ∨ left + count ≤ addr)
    {rowLength : Fin count → ℕ}
    (ordinal : (i : Fin count) → Fin (rowLength i))
    (coefficients : (i : Fin count) → Bits (rowLength i)) (weights : List F2)
    (hWeights : List.ofFn (fun i => coefficients i (ordinal i)) = weights)
    (hCallback : TerminalQuerySizedRowCallbackFramed (W := W) (L := L) (d := count) (μ := 1)
      bank emit T left initialFrontier rowBudget protectedReg protectedAddr x
      (rowLength := fun i _ => rowLength i) (fun i _ => coefficients i))
    (hW : 0 < W) (hCount : x.regs (bank 0) = count) (hOne : x.regs (bank 1) = 1)
    (hBase : x.regs (bank 2) = left) (hFrontier : x.regs (bank 3) = initialFrontier)
    (hOrdinals : Block.HoldsList right (List.ofFn fun i : Fin count => (ordinal i).val) x.mem)
    (hReadOnly : right + count ≤ left)
    (hDisjoint : left + count ≤ initialFrontier)
    (hSpace : initialFrontier + count * rowBudget ≤ limit)
    (hFit : Fits W limit) (hLimit : limit ≤ L) :
    ∃ y, ExecBounded W L (terminalQueryRowsCode bank emit) x y (terminalQueryRowsCost count 1 T) ∧
      (∃ picks, DecodingRowsAt W L left right picks y.mem ∧ picks.map DecodingRowPick.bit = weights) ∧
      initialFrontier ≤ y.regs (bank 3) ∧ y.regs (bank 3) ≤ limit ∧
      (∀ addr, addr < left ∨ protectedAddr addr → y.mem addr = x.mem addr) ∧
      (∀ i, protectedReg i → y.regs i = x.regs i) ∧
      ∀ i : Fin 11, i.val < 3 → y.regs (bank i) = x.regs (bank i) := by
  obtain ⟨y, hy, hyLow, hyHigh, ⟨rowBase, hyRows⟩, hyMem, hyRegs, hyInputs⟩ :=
    terminal_query_sized_rows_execBounded_framed bank hBank emit protectedReg hProtected protectedAddr
      (fun addr ha => by simpa only [Nat.mul_one] using hProtectedAddr addr ha)
      (fun i (_ : Fin 1) => coefficients i) hCallback hW hCount hOne hBase hFrontier
      (by simpa using hDisjoint) (by simpa using hSpace) hFit hLimit
  have hLeft : left + count ≤ limit := by omega
  have hRight : right + count ≤ limit := hReadOnly.trans (by omega)
  have hyOrdinals : Block.HoldsList right (List.ofFn fun i : Fin count => (ordinal i).val) y.mem := by
    intro i
    have hi : i.val < count := by simpa only [List.length_ofFn] using i.isLt
    change y.mem (right + i.val) = (List.ofFn fun i : Fin count => (ordinal i).val)[i.val]
    rw [hyMem _ (Or.inl (by omega))]
    exact hOrdinals i
  have hPicks := decoding_rows_at_of_stage_rows (fun i => rowBase i 0)
    ordinal coefficients weights hWeights hFit hLimit hLeft hRight
    (fun i => by simpa using (hyRows i 0).1) hyOrdinals
    (fun i => (hyRows i 0).2.2.1.trans hyHigh) (fun i => (hyRows i 0).2.2.2)
  exact ⟨y, hy, hPicks, hyLow, hyHigh, hyMem, hyRegs, hyInputs⟩

/-- Preserve just the memory below the pointer table. -/
theorem decoding_weight_inputs_execBounded {r W L count T left right initialFrontier rowBudget limit : ℕ}
    {x : Data r} (bank : Fin 11 → Fin r) (hBank : bank.Injective) (emit : Code Basis.standard r)
    (protectedReg : Fin r → Prop) (hProtected : ∀ i, ¬protectedReg (bank i))
    {rowLength : Fin count → ℕ}
    (ordinal : (i : Fin count) → Fin (rowLength i))
    (coefficients : (i : Fin count) → Bits (rowLength i)) (weights : List F2)
    (hWeights : List.ofFn (fun i => coefficients i (ordinal i)) = weights)
    (hCallback : TerminalQuerySizedRowCallback (W := W) (L := L) (d := count) (μ := 1)
      bank emit T left initialFrontier rowBudget protectedReg x
      (rowLength := fun i _ => rowLength i) (fun i _ => coefficients i))
    (hW : 0 < W) (hCount : x.regs (bank 0) = count) (hOne : x.regs (bank 1) = 1)
    (hBase : x.regs (bank 2) = left) (hFrontier : x.regs (bank 3) = initialFrontier)
    (hOrdinals : Block.HoldsList right (List.ofFn fun i : Fin count => (ordinal i).val) x.mem)
    (hReadOnly : right + count ≤ left)
    (hDisjoint : left + count ≤ initialFrontier)
    (hSpace : initialFrontier + count * rowBudget ≤ limit)
    (hFit : Fits W limit) (hLimit : limit ≤ L) :
    ∃ y, ExecBounded W L (terminalQueryRowsCode bank emit) x y (terminalQueryRowsCost count 1 T) ∧
      (∃ picks, DecodingRowsAt W L left right picks y.mem ∧ picks.map DecodingRowPick.bit = weights) ∧
      initialFrontier ≤ y.regs (bank 3) ∧ y.regs (bank 3) ≤ limit ∧
      (∀ addr < left, y.mem addr = x.mem addr) ∧
      (∀ i, protectedReg i → y.regs i = x.regs i) ∧
      ∀ i : Fin 11, i.val < 3 → y.regs (bank i) = x.regs (bank i) := by
  obtain ⟨y, hy, hyPicks, hyLow, hyHigh, hyMem, hyRegs, hyInputs⟩ :=
    decoding_weight_inputs_execBounded_framed bank hBank emit protectedReg hProtected
      (fun _ => False) (fun _ h => h.elim) ordinal coefficients weights hWeights hCallback.toFramed
      hW hCount hOne hBase hFrontier hOrdinals hReadOnly hDisjoint hSpace hFit hLimit
  exact ⟨y, hy, hyPicks, hyLow, hyHigh, fun addr ha => hyMem addr (Or.inl ha), hyRegs, hyInputs⟩

end DesignPIR.Lib.TreeServers
