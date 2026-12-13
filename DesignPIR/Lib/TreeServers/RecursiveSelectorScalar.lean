import DesignPIR.Lib.TreeServers.AnswerScratchSlices
import DesignPIR.Lib.TreeServers.RecursiveSelectorBanks
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Read the selected terminal multiplier for one genuine selector factor. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit

/-- Scalar rows occupy the third global slice at stride equal to the root
terminal count. The selected ancestor and terminal determine a single address. -/
def selectorScalarAddress (scratch sliceWidth J jStar ancestor terminal : ℕ) : ℕ :=
  scratch + 2 * sliceWidth + ancestor * truncationBlocks J jStar + terminal

private def selectorScalarAddressCode (jStar ancestor : ℕ) : Code Basis.standard 8 :=
  .seq (.op (.const 4 jStar)) <|
  .seq (.op (.bin .sub 4 0 4)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (.bin .shiftLeft 4 5 4)) <|
  .seq (.op (.const 5 ancestor)) <|
  .seq (.op (.bin .mul 4 5 4)) <|
  .seq (.op (.const 5 2)) <|
  .seq (.op (.bin .mul 5 5 2)) <|
  .seq (.op (.bin .add 6 1 5)) <|
  .seq (.op (.bin .add 6 6 4)) (.op (.bin .add 6 6 3))

/-- Registers 0–3 supply the root stage, scratch base, slice width and selected
terminal ordinal. Register 7 returns the stored cutoff-field word. -/
def selectorScalarReadCode (jStar ancestor : ℕ) : Code Basis.standard 8 :=
  .seq (selectorScalarAddressCode jStar ancestor) (.op (.load 7 6))

private theorem selector_scalar_address_exec {W J jStar ancestor scratch sliceWidth terminal : ℕ}
    {x : Data 8} (hJ : x.regs 0 = J) (hScratch : x.regs 1 = scratch) (hWidth : x.regs 2 = sliceWidth)
    (hOrdinal : x.regs 3 = terminal) (hCutoff : Fits W jStar) (hAncestor : Fits W ancestor)
    (hTwo : Fits W 2) (hDiff : Fits W (J - jStar))
    (hBlocks : Fits W (truncationBlocks J jStar))
    (hFit : Fits W (selectorScalarAddress scratch sliceWidth J jStar ancestor terminal)) :
    ∃ y, ExecWithin W (selectorScalarAddressCode jStar ancestor) x y 11 ∧
      y.regs 6 = selectorScalarAddress scratch sliceWidth J jStar ancestor terminal ∧
      y.mem = x.mem ∧ ∀ i : Fin 8, i.val < 4 → y.regs i = x.regs i := by
  have hOne := hTwo.of_le (by decide : 1 ≤ 2)
  have hShift : Fits W (1 <<< (J - jStar)) := by
    simpa [Nat.shiftLeft_eq, truncationBlocks] using hBlocks
  have hStart : Fits W (scratch + 2 * sliceWidth) := hFit.of_le (by unfold selectorScalarAddress; omega)
  have hRow : Fits W (ancestor * truncationBlocks J jStar) := hFit.of_le (by
    unfold selectorScalarAddress
    omega)
  have hSlice : Fits W (2 * sliceWidth) := hStart.of_le (by omega)
  have hBase : Fits W (scratch + 2 * sliceWidth + ancestor * truncationBlocks J jStar) :=
    hFit.of_le (Nat.le_add_right ..)
  have hMul : Fits W (ancestor * 2 ^ (J - jStar)) := hRow
  have hPartial : Fits W (scratch + 2 * sliceWidth + ancestor * 2 ^ (J - jStar)) := hBase
  have hAddress : Fits W (scratch + 2 * sliceWidth + ancestor * 2 ^ (J - jStar) + terminal) := hFit
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (selectorScalarAddressCode jStar ancestor) x y 11 ∧
      y.regs 6 = selectorScalarAddress scratch sliceWidth J jStar ancestor terminal ∧
      y.mem = x.mem ∧ ∀ i : Fin 8, i.val < 4 → y.regs i = x.regs i := by
    unfold selectorScalarAddressCode
    wram_exec [hJ, hScratch, hWidth, hOrdinal, hCutoff, hAncestor, hTwo, hOne,
      hDiff, hShift, hAddress, hMul, hSlice, hStart, hPartial, Nat.shiftLeft_eq, one_mul, truncationBlocks,
      selectorScalarAddress]
    refine ⟨?_, rfl, ?_⟩
    · wram_simp [hJ, hScratch, hWidth, hOrdinal, selectorScalarAddress, truncationBlocks, Nat.shiftLeft_eq]
    · intro i hi
      have h4 : i ≠ 4 := by rintro rfl; omega
      have h5 : i ≠ 5 := by rintro rfl; omega
      have h6 : i ≠ 6 := by rintro rfl; omega
      wram_simp [h4, h5, h6]
  exact ⟨y, hy.within, hPost⟩

/-- Read the certified multiplier without changing any memory. The inactive
prefix registers and every register outside the bank remain intact. -/
theorem selector_scalar_read_execBounded {r W L J jStar ancestor scratch sliceWidth terminal scaled : ℕ}
    (bank : Fin 8 → Fin r) (hBank : bank.Injective) {x : Data r}
    (hJ : x.regs (bank 0) = J) (hScratch : x.regs (bank 1) = scratch)
    (hWidth : x.regs (bank 2) = sliceWidth) (hOrdinal : x.regs (bank 3) = terminal)
    (hCutoff : Fits W jStar) (hAncestor : Fits W ancestor) (hTwo : Fits W 2)
    (hDiff : Fits W (J - jStar)) (hBlocks : Fits W (truncationBlocks J jStar))
    (hFit : Fits W (selectorScalarAddress scratch sliceWidth J jStar ancestor terminal))
    (hAddr : selectorScalarAddress scratch sliceWidth J jStar ancestor terminal < L)
    (hWord : x.mem (selectorScalarAddress scratch sliceWidth J jStar ancestor terminal) = scaled) :
    ∃ y, ExecBounded W L ((selectorScalarReadCode jStar ancestor).rename bank) x y 12 ∧
      y.regs (bank 7) = scaled ∧ y.mem = x.mem ∧
      (∀ i : Fin 8, i.val < 4 → y.regs (bank i) = x.regs (bank i)) ∧
      (∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k) := by
  have hNative : ∃ y : Data 8, ExecBounded W L (selectorScalarReadCode jStar ancestor) (x.comap bank) y 12 ∧
      y.regs 7 = scaled ∧ y.mem = (x.comap bank).mem ∧
      ∀ i : Fin 8, i.val < 4 → y.regs i = (x.comap bank).regs i := by
    obtain ⟨a, ha, haAddr, haMem, haRegs⟩ :=
      selector_scalar_address_exec (x := x.comap bank) hJ hScratch hWidth hOrdinal hCutoff hAncestor hTwo
        hDiff hBlocks hFit
    let y := a.set 7 scaled
    have hy : ExecBounded (B := Basis.standard) W L (.op (.load 7 6)) a y 1 := by
      have hLoad := ExecBounded.load (B := Basis.standard) (w := W) (L := L) (x := a) (d := 7) (a := 6)
        (haAddr.symm ▸ hAddr)
      rwa [haAddr, haMem, Data.comap_mem, hWord] at hLoad
    refine ⟨y, (ExecBounded.of_execWithin_regOnly ?_ ha).seq hy, Data.set_regs_self .., haMem, ?_⟩
    · unfold selectorScalarAddressCode
      repeat' constructor
    · intro i hi
      exact (Data.set_regs_of_ne (by rintro rfl; omega) _).trans (haRegs i hi)
  obtain ⟨y, hy, ⟨hyScalar, hyMem, hyRegs⟩, hyOuter⟩ := TreeMain.execBounded_rename_post hBank hNative
  exact ⟨y, hy, hyScalar, hyMem, hyRegs, hyOuter⟩

private def selectorScalarBank {parent : ℕ} (native : RecursiveSelectorProviderSlots 7 parent)
    (i : Fin 8) : Fin (recursiveSelectorFactorRegisters 7 parent) :=
  (recursiveSelectorFactorBanks native).term ⟨1 + i.val, by
    have := i.isLt
    change 1 + i.val < (recursiveSelectorOracleRegisters 7 parent + 82) + 82
    omega⟩

private def selectorScalarSources {parent : ℕ} (native : RecursiveSelectorProviderSlots 7 parent)
    : Fin 4 → Fin (recursiveSelectorFactorRegisters 7 parent) :=
  let banks := recursiveSelectorFactorBanks native
  let global := banks.oracleRegister ∘ recursiveSelectorOracleGlobal 7 parent
  ![global 0, global 3, global 4, banks.slots.position]

private theorem selectorScalarBank_val {parent : ℕ}
    (native : RecursiveSelectorProviderSlots 7 parent) (i : Fin 8) :
    (selectorScalarBank native i).val = 135 + i.val := by
  change 134 + (1 + i.val) = _
  omega

private theorem selectorScalarBank_injective {parent : ℕ}
    (native : RecursiveSelectorProviderSlots 7 parent) : (selectorScalarBank native).Injective := by
  intro i k h
  apply Fin.ext
  have hEq := congrArg Fin.val h
  simp only [selectorScalarBank_val] at hEq
  omega

/-- Populate the writer's scalar register using the current factor position. -/
def recursiveSelectorScalarCode {parent : ℕ}
    (native : RecursiveSelectorProviderSlots 7 parent) (jStar ancestor : ℕ) :
    Code Basis.standard (recursiveSelectorFactorRegisters 7 parent) :=
  let banks := recursiveSelectorFactorBanks native
  let bank := selectorScalarBank native
  .seq (copyBank (selectorScalarSources native) (fun i => bank (i.castLE (by decide))) (bank 4))
    (.seq ((selectorScalarReadCode jStar ancestor).rename bank)
      (.op (.copy (banks.writer 12) (bank 7))))

/-- The scalar call has a fixed cost and keeps all registers outside its local
bank and its writer destination. -/
theorem recursive_selector_scalar_execBounded {parent W L J jStar ancestor scratch sliceWidth terminal scaled : ℕ}
    (native : RecursiveSelectorProviderSlots 7 parent)
    {x : Data (recursiveSelectorFactorRegisters 7 parent)}
    (hJ : x.regs ((recursiveSelectorFactorBanks native).oracleRegister
      (recursiveSelectorOracleGlobal 7 parent 0)) = J)
    (hScratch : x.regs ((recursiveSelectorFactorBanks native).oracleRegister
      (recursiveSelectorOracleGlobal 7 parent 3)) = scratch)
    (hStride : x.regs ((recursiveSelectorFactorBanks native).oracleRegister
      (recursiveSelectorOracleGlobal 7 parent 4)) = sliceWidth)
    (hTerminal : x.regs (recursiveSelectorFactorBanks native).slots.position = terminal)
    (hCutoff : Fits W jStar) (hAncestor : Fits W ancestor) (hTwo : Fits W 2)
    (hDiff : Fits W (J - jStar)) (hBlocks : Fits W (truncationBlocks J jStar))
    (hFit : Fits W (selectorScalarAddress scratch sliceWidth J jStar ancestor terminal))
    (hAddr : selectorScalarAddress scratch sliceWidth J jStar ancestor terminal < L)
    (hWord : x.mem (selectorScalarAddress scratch sliceWidth J jStar ancestor terminal) = scaled) :
    let banks := recursiveSelectorFactorBanks native
    ∃ y, ExecBounded W L (recursiveSelectorScalarCode native jStar ancestor) x y 18 ∧
      y.regs (banks.writer 12) = scaled ∧ y.mem = x.mem ∧
      ∀ i, (i.val < 135 ∨ 143 ≤ i.val) → i ≠ banks.writer 12 → y.regs i = x.regs i := by
  intro banks
  let bank := selectorScalarBank native
  let dst (i : Fin 4) := bank (i.castLE (by decide))
  have hDst : dst.Injective := (selectorScalarBank_injective native).comp (fun _ _ => Fin.ext ∘ congrArg Fin.val)
  have hSrc (i : Fin 4) (k : Fin 4) : selectorScalarSources native i ≠ dst k := by
    intro h
    have hv := congrArg Fin.val h
    change (selectorScalarSources native i).val = (selectorScalarBank native _).val at hv
    rw [selectorScalarBank_val] at hv
    fin_cases i <;> change _ = 135 + k.val at hv
    all_goals first
      | change 257 = _ at hv
        omega
      | change 260 = _ at hv
        omega
      | change 261 = _ at hv
        omega
      | change 0 = _ at hv
        omega
  obtain ⟨a, ha, haMem, haReg, haKeep⟩ :=
    copyBank_execBounded (B := Basis.standard) (selectorScalarSources native) dst (bank 4) hDst hSrc W L x
  obtain ⟨b, hb, hbScalar, hbMem, _, hbKeep⟩ :=
    selector_scalar_read_execBounded bank (selectorScalarBank_injective native)
      ((haReg 0).trans hJ) ((haReg 1).trans hScratch) ((haReg 2).trans hStride) ((haReg 3).trans hTerminal)
      hCutoff hAncestor hTwo hDiff hBlocks hFit hAddr ((congrFun haMem _).trans hWord)
  let y := b.set (banks.writer 12) (b.regs (bank 7))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy (banks.writer 12) (bank 7))) b y 1 :=
    ExecBounded.copy
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by decide), (Data.set_regs_self ..).trans hbScalar,
    hbMem.trans haMem, ?_⟩
  intro i hi hw
  have hBank (k : Fin 8) : bank k ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    change (selectorScalarBank native k).val = i.val at hv
    rw [selectorScalarBank_val] at hv
    have := k.isLt
    omega
  exact (Data.set_regs_of_ne hw _).trans ((hbKeep i hBank).trans (haKeep i (fun k => hBank _)))

end DesignPIR.Lib.TreeServers
