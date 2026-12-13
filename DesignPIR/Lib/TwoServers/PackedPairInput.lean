import DesignPIR.Lib.TwoServers.PairSplit
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Supply the decoder with the current pair's packed path word -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

private def packedPairBank : Fin 6 → Fin 64 := ![0, 16, 5, 28, 27, 29]

/-- The scan index in r0 splits at the shared width in r16. Store its high field at
the scratch base in r20 and leave the low field in r27 for the shared-word decoder. -/
def packedPairInputCode : Code Basis.standard 64 :=
  .seq (pairSplitCode.rename packedPairBank) (.op (.store 20 28))

/-- The only store writes the packed candidate at the scratch base, within the supplied
address frontier. The low field remains available throughout path decoding. -/
theorem packedPairInputCode_execBounded {W L J jStar : ℕ} {x : Data 64}
    (hi : x.regs 0 < scannedPairs J jStar)
    (hscan : Fits W (scannedPairs J jStar)) (hAddr : x.regs 20 < L)
    (hone : x.regs 5 = 1)
    (hwidth : x.regs 16 = (2 * jStar + 3) * truncationBlocks J jStar) :
    let path := x.regs 0 / 2 ^ x.regs 16
    let gamma := x.regs 0 % 2 ^ x.regs 16
    ∃ y, ExecBounded W L packedPairInputCode x y 5 ∧
      y.regs 27 = gamma ∧ y.regs 28 = path ∧
      path < 2 ^ pathCodeLength J jStar ∧ pathCodeLength J jStar ≤ W ∧
      y.mem (x.regs 20) = path ∧ (∀ a ≠ x.regs 20, y.mem a = x.mem a) ∧
      (∀ r : Fin 64, r.val ≤ 26 → y.regs r = x.regs r) := by
  let path := x.regs 0 / 2 ^ x.regs 16
  let gamma := x.regs 0 % 2 ^ x.regs 16
  have hcount : scannedPairs J jStar = 2 ^ (pathCodeLength J jStar + x.regs 16) := by
    rw [scannedPairs, hwidth]
  have hbits : Fits W (2 ^ x.regs 16) := hscan.of_le (by
    rw [hcount]
    exact Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  have hw := hscan
  rw [hcount, Fits, pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))] at hw
  have hPath : path < 2 ^ pathCodeLength J jStar := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add, ← hcount]
    exact hi
  obtain ⟨z, hsplit, ⟨hzPath, hzGamma, hz0, hz16, hz5, hzMem⟩, hzFrame⟩ :=
    Exec.rename_post (by decide : Function.Injective packedPairBank)
      (pairSplitCode_exec (x := x.comap packedPairBank) hone hbits (hscan.of_le hi.le))
  have hSlots : ∀ i : Fin 6, (packedPairBank i).val > 26 ∨ packedPairBank i = 0 ∨
      packedPairBank i = 16 ∨ packedPairBank i = 5 := by decide
  have hzLow (r : Fin 64) (hr : r.val ≤ 26) : z.regs r = x.regs r := by
    by_cases h0 : r = 0
    · subst r; exact hz0
    by_cases h16 : r = 16
    · subst r; exact hz16
    by_cases h5 : r = 5
    · subst r; exact hz5
    apply hzFrame
    intro i hi
    rcases hSlots i with hh | hh | hh | hh
    · rw [hi] at hh
      omega
    · exact h0 (hi.symm.trans hh)
    · exact h16 (hi.symm.trans hh)
    · exact h5 (hi.symm.trans hh)
  let y := z.write (z.regs 20) (z.regs 28)
  have hwrite : ExecBounded (B := Basis.standard) W L (.op (.store 20 28)) z y 1 :=
    ExecBounded.store (by rw [hzLow 20 (by decide)]; exact hAddr)
  have hregOnly : IsRegOnlyCode (B := Basis.standard) (pairSplitCode.rename packedPairBank) := by
    simp [pairSplitCode, Code.rename, IsRegOnlyCode, Op.rename, Op.bin, IsRegOnlyOp]
  refine ⟨y, (ExecBounded.of_execWithin_regOnly hregOnly hsplit.within).seq hwrite,
    hzGamma, hzPath, hPath, by omega, ?_, ?_, hzLow⟩
  · rw [show y.mem = Function.update z.mem (z.regs 20) (z.regs 28) by rfl,
      hzLow 20 (by decide), Function.update_self]
    exact hzPath
  · intro a ha
    rw [show y.mem = Function.update z.mem (z.regs 20) (z.regs 28) by rfl,
      hzLow 20 (by decide), Function.update_of_ne ha]
    exact congrFun hzMem a

/-- For a nonterminal root, the stored word is the packed candidate read by the
fixed-length trace decoder at bit offset zero. -/
theorem holds_packedPathWord {W J jStar base path : ℕ} {mem : ℕ → ℕ}
    (hJ : jStar < J) (hwidth : pathCodeLength J jStar ≤ W)
    (hPath : path < 2 ^ pathCodeLength J jStar) (hm : mem base = path) :
    Block.HoldsList base (pack W (bitsOfList (binaryDigits (pathCodeLength J jStar) path))) mem := by
  have hpos : 0 < pathCodeLength J jStar := by
    unfold pathCodeLength
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hJ)
    rw [hd, traceCodeLength]
    unfold stageCodeLength
    omega
  rw [pack_binaryDigits_single hpos hwidth hPath]
  intro i
  simp [Block.read, hm]

end DesignPIR.Lib.TwoServers
