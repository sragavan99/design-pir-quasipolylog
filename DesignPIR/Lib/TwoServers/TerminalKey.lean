import DesignPIR.Lib.TwoServers.TerminalFactor
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Assemble the packed terminal key and evaluate the fixed-cutoff factor -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM

private def terminalKeyCode (j : ℕ) : Code Basis.standard 7 :=
  .seq (.op (.const 6 (summaryLength j 2))) <|
  .seq (.op (Op.bin .shiftLeft 5 0 6)) <|
  .seq (.op (Op.bin .add 5 5 1)) <|
  .seq (.op (.const 6 (lagrangeWidth j))) <|
  .seq (.op (Op.bin .shiftLeft 5 5 6)) <|
  .seq (.op (Op.bin .add 5 5 2)) <|
  .seq (.op (Op.bin .shiftLeft 5 5 6))
       (.op (Op.bin .add 5 5 3))

private def terminalLookupBank : Fin 3 → Fin 7 := ![5, 4, 6]

/-- Inputs 0–3 are the field multiplier, summary, terminal record word and answer mask.
Register 4 returns the factor bit. Registers 5 and 6 are scratch. -/
noncomputable def evalTerminalCode (j : ℕ) : Code Basis.standard 7 :=
  .seq (terminalKeyCode j) ((terminalFactorCode j).rename terminalLookupBank)

private theorem terminalKeyCode_exec {W j : ℕ} {x : Data 7}
    (hsize : terminalTableSize j ≤ W) (a : TerminalArguments j)
    (hζ : x.regs 0 = a.1.val) (hh : x.regs 1 = a.2.1.val)
    (hσ : x.regs 2 = a.2.2.1.val) (hs : x.regs 3 = a.2.2.2.val) :
    ∃ y, Exec W (terminalKeyCode j) x y 8 ∧
      y.regs 5 = (terminalArgumentCode j a).val ∧ y.mem = x.mem := by
  let μ := summaryLength j 2
  let w := lagrangeWidth j
  let A := a.1.val * 2 ^ μ
  let B := A + a.2.1.val
  let C := B * 2 ^ w
  let D := C + a.2.2.1.val
  let E := D * 2 ^ w
  let K := E + a.2.2.2.val
  have hK : K = (terminalArgumentCode j a).val := by rw [terminalArgumentCode_val]; dsimp [K, E, D, C, B, A, μ, w]; ring
  have hfit : Fits W K := by
    rw [hK]
    exact (terminalArgumentCode j a).isLt.trans_le (hsize.trans (Nat.lt_two_pow_self (n := W)).le)
  have hone : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hA : A ≤ B := Nat.le_add_right ..
  have hB : B ≤ C := by simpa only [mul_one] using Nat.mul_le_mul_left B hone
  have hC : C ≤ D := Nat.le_add_right ..
  have hD : D ≤ E := by simpa only [mul_one] using Nat.mul_le_mul_left D hone
  have hE : E ≤ K := Nat.le_add_right ..
  have hFE : Fits W E := hfit.of_le hE
  have hFD : Fits W D := hFE.of_le hD
  have hFC : Fits W C := hFD.of_le hC
  have hFB : Fits W B := hFC.of_le hB
  have hFA : Fits W A := hFB.of_le hA
  have hμ : Fits W μ := by
    have hle : 2 ^ μ ≤ terminalTableSize j := by
      dsimp only [terminalTableSize, μ]
      have hrow : 2 ^ summaryLength j 2 ≤ 2 ^ summaryLength j 2 *
          (2 ^ lagrangeWidth j * 2 ^ lagrangeWidth j) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      exact hrow.trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact (Nat.lt_two_pow_self (n := μ)).trans_le (hle.trans (hsize.trans (Nat.lt_two_pow_self (n := W)).le))
  have hw : Fits W w := by
    have hle : 2 ^ w ≤ terminalTableSize j := by
      dsimp only [terminalTableSize, w]
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans
        ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    exact (Nat.lt_two_pow_self (n := w)).trans_le (hle.trans (hsize.trans (Nat.lt_two_pow_self (n := W)).le))
  unfold terminalKeyCode
  wram_exec [hζ, hh, hσ, hs, hμ, hw, Nat.shiftLeft_eq, hFA, hFB, hFC, hFD, hFE, hfit]
  exact ⟨hK, rfl⟩

/-- Evaluate a concrete terminal factor from four packed arguments in twelve instructions. -/
theorem evalTerminalCode_exec {W j : ℕ} {x : Data 7} (hW : 0 < W)
    (hsize : terminalTableSize j ≤ W) (a : TerminalArguments j)
    (hζ : x.regs 0 = a.1.val) (hh : x.regs 1 = a.2.1.val)
    (hσ : x.regs 2 = a.2.2.1.val) (hs : x.regs 3 = a.2.2.2.val) :
    ∃ y, Exec W (evalTerminalCode j) x y 12 ∧ y.regs 4 = (terminalValue j a).val ∧
      y.mem = x.mem ∧ ∀ i : Fin 7, i.val < 4 → y.regs i = x.regs i := by
  obtain ⟨z, hz, hk, hm⟩ := terminalKeyCode_exec hsize a hζ hh hσ hs
  obtain ⟨y, hy, ⟨hv, _, hmem⟩, hf⟩ := Exec.rename_post
    (by decide : Function.Injective terminalLookupBank)
    (terminalFactorCode_exec (x := z.comap terminalLookupBank) hW hsize a hk)
  refine ⟨y, hz.seq hy, hv, hmem.trans hm, fun i hi => ?_⟩
  have hne (k : Fin 7) (hk : 4 ≤ k.val) : k ≠ i := by
    rintro rfl
    omega
  have hframe (k : Fin 3) : terminalLookupBank k ≠ i := by
    apply hne
    fin_cases k <;> decide
  rw [hf i hframe]
  have h5 : (5 : Fin 7) ≠ i := hne _ (by decide)
  have h6 : (6 : Fin 7) ≠ i := hne _ (by decide)
  apply hz.regs_eq
  simp [terminalKeyCode, Code.Preserves, Op.dest, Op.bin, h5, h6]

/-- The entire factor evaluator operates in registers, with no memory access. -/
theorem evalTerminalCode_isRegOnly (j : ℕ) : IsRegOnlyCode (evalTerminalCode j) := by
  unfold evalTerminalCode terminalKeyCode terminalFactorCode
  repeat' constructor

end DesignPIR.Lib.TwoServers
