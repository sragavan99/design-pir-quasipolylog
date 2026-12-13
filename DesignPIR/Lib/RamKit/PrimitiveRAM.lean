import DesignPIR.Lib.RamKit.PrimitiveSpec
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Test one candidate primitive polynomial on the word RAM -/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM

private def periodShiftRegs : Fin 4 → Fin 7 := ![0, 1, 2, 3]

private def periodShiftCode : Code Basis.standard 7 :=
  fieldShiftCode.rename periodShiftRegs

private theorem period_shift_code_exec {m W : ℕ} {x : Data 7}
    (hW : m < W) (hv : x.regs 0 < 2 ^ m)
    (hlo : 2 ^ m ≤ x.regs 1) (hhi : x.regs 1 < 2 ^ (m + 1))
    (htop : x.regs 2 = 2 ^ m) (h1 : x.regs 3 = 1) :
    ExecWithin W periodShiftCode x (x.set 0 (fieldShift m (x.regs 1) (x.regs 0))) 4 := by
  have hf : Function.Injective periodShiftRegs := by decide
  have he := field_shift_code_exec_within (x := x.comap periodShiftRegs) hW hv hlo hhi htop h1
  have h := he.rename hf
  rw [Data.extend_set hf, Data.extend_comap hf] at h
  exact h

private def periodSetupCode : Code Basis.standard 7 :=
  .seq (.op (.const 0 1)) <|
  .seq (.op (.const 3 1)) <|
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (Op.bin .sub 5 2 3)) <|
  .op (Op.bin .sub 5 5 3)

private def markEarlyReturnCode : Code Basis.standard 7 :=
  .branch (.eq 0 3) (.op (.const 6 0)) (.op (.copy 6 6))

private def markMissingReturnCode : Code Basis.standard 7 :=
  .branch (.eq 0 3) (.op (.copy 6 6)) (.op (.const 6 0))

private def periodIncrementCode : Code Basis.standard 7 :=
  .op (Op.bin .add 4 4 3)

private def periodIterationCode : Code Basis.standard 7 :=
  .seq periodShiftCode (.seq markEarlyReturnCode periodIncrementCode)

/-- Test a candidate modulus. Register 1 holds the full candidate polynomial code, and
register 2 holds its leading bit `2^m`. Register 6 receives one exactly when the candidate's
first positive return to one is at exponent `2^m-1`. -/
def primitiveTestCode : Code Basis.standard 7 :=
  .seq periodSetupCode <|
  .seq (.loop (.lt 4 5) periodIterationCode) <|
  .seq periodShiftCode markMissingReturnCode

private theorem mark_early_return_code_exec {W : ℕ} {x : Data 7} (h1 : x.regs 3 = 1) :
    ExecWithin W markEarlyReturnCode x
      (x.set 6 (if x.regs 0 = 1 then 0 else x.regs 6)) 3 := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  unfold markEarlyReturnCode
  by_cases h : x.regs 0 = 1
  · wram_exec [h1, h0, h]
    rw [ite_eq_left h]
  · wram_exec [h1, h0, h]
    rw [ite_eq_right h]

private theorem mark_missing_return_code_exec {W : ℕ} {x : Data 7} (h1 : x.regs 3 = 1) :
    ExecWithin W markMissingReturnCode x
      (x.set 6 (if x.regs 0 = 1 then x.regs 6 else 0)) 3 := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  unfold markMissingReturnCode
  by_cases h : x.regs 0 = 1
  · wram_exec [h1, h0, h]
    rw [ite_eq_left h]
  · wram_exec [h1, h0, h]
    rw [ite_eq_right h]

private structure PeriodState (m modulus : ℕ) (mem : ℕ → ℕ) (i : ℕ) (x : Data 7) : Prop where
  power_eq : x.regs 0 = generatorPower m modulus i
  modulus_eq : x.regs 1 = modulus
  top_eq : x.regs 2 = 2 ^ m
  one_eq : x.regs 3 = 1
  limit_eq : x.regs 5 = 2 ^ m - 2
  flag_le : x.regs 6 ≤ 1
  flag_eq : x.regs 6 = 1 ↔ ∀ k, 0 < k → k ≤ i → generatorPower m modulus k ≠ 1
  mem_eq : x.mem = mem

private theorem period_iteration_code_exec {W m modulus : ℕ} {mem : ℕ → ℕ} {x : Data 7}
    (hW : m < W) (hm : 0 < m) (hlo : 2 ^ m ≤ modulus) (hhi : modulus < 2 ^ (m + 1))
    (h : PeriodState m modulus mem (x.regs 4) x) (hi : x.regs 4 < 2 ^ m - 2) :
    ∃ y, ExecWithin W periodIterationCode x y 8 ∧
      PeriodState m modulus mem (x.regs 4 + 1) y ∧ y.regs 4 = x.regs 4 + 1 := by
  let new := generatorPower m modulus (x.regs 4 + 1)
  let a := x.set 0 new
  have h0 : x.regs 0 < 2 ^ m := h.power_eq.symm ▸ generator_power_lt hm hlo hhi _
  have hshift := period_shift_code_exec hW h0 (h.modulus_eq.symm ▸ hlo)
    (h.modulus_eq.symm ▸ hhi) h.top_eq h.one_eq
  have ha : ExecWithin W periodShiftCode x a 4 := by
    simpa only [a, new, generatorPower, h.power_eq, h.modulus_eq] using hshift
  let flag := if new = 1 then 0 else x.regs 6
  let b := a.set 6 flag
  have hb : ExecWithin W markEarlyReturnCode a b 3 := mark_early_return_code_exec h.one_eq
  let y := b.set 4 (x.regs 4 + 1)
  have hincr : b.regs 4 + b.regs 3 = x.regs 4 + 1 := by
    change x.regs 4 + x.regs 3 = x.regs 4 + 1
    rw [h.one_eq]
  have hfit : Fits W (x.regs 4 + 1) :=
    (show x.regs 4 + 1 ≤ 2 ^ m by omega).trans_lt (Nat.pow_lt_pow_right one_lt_two hW)
  have hy : ExecWithin W periodIncrementCode b y 1 := by
    unfold periodIncrementCode
    have hfit' : Fits W (b.regs 4 + b.regs 3) := by rwa [hincr]
    simpa only [BinOp.eval, hincr] using
      (ExecWithin.bin (f := .add) (d := 4) (i := 4) (j := 3) (x := b) hfit')
  refine ⟨y, ha.seq (hb.seq hy), ⟨rfl, h.modulus_eq, h.top_eq, h.one_eq, h.limit_eq,
    ?_, ?_, h.mem_eq⟩, rfl⟩
  · change flag ≤ 1
    unfold flag
    split_ifs
    · exact Nat.zero_le _
    · exact h.flag_le
  · change flag = 1 ↔ _
    unfold flag
    by_cases hr : new = 1
    · rw [ite_eq_left hr]
      refine ⟨fun h' => by omega, fun hall => ?_⟩
      exact (hall _ (by omega) le_rfl hr).elim
    · rw [ite_eq_right hr, h.flag_eq]
      constructor
      · intro hf k hk hki
        rcases lt_or_eq_of_le hki with hlt | rfl
        · exact hf k hk (by omega)
        · exact hr
      · exact fun hf k hk hki => hf k hk (by omega)

/-- Verify one candidate in `10 * (2^m - 2) + 15` steps, without allocating a table
of residues. The flag is a bit and is one if and only if `primitiveReturn m modulus`. -/
theorem primitive_test_code_exec_within {m W : ℕ} {x : Data 7}
    (hm : 0 < m) (hW : m < W) (htop : x.regs 2 = 2 ^ m)
    (hlo : 2 ^ m ≤ x.regs 1) (hhi : x.regs 1 < 2 ^ (m + 1)) :
    ∃ y, ExecWithin W primitiveTestCode x y (10 * (2 ^ m - 2) + 15) ∧
      y.regs 6 ≤ 1 ∧ (y.regs 6 = 1 ↔ primitiveReturn m (x.regs 1)) ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.mem = x.mem := by
  have hzero : Fits W 0 := Nat.two_pow_pos W
  have hone : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have htp : Fits W (2 ^ m) := Nat.pow_lt_pow_right one_lt_two hW
  have hf1 := htp.of_le (Nat.sub_le (2 ^ m) 1)
  have hf2 := hf1.of_le (Nat.sub_le (2 ^ m - 1) 1)
  let z := ((((x.set 0 1).set 3 1).set 4 0).set 6 1).set 5 (2 ^ m - 2)
  have hz : ExecWithin W periodSetupCode x z 6 := by
    unfold periodSetupCode
    wram_exec [hzero, hone, htop, hf1, hf2]
    simp only [z, Data.set_set, Nat.sub_sub]
  let P := PeriodState m (x.regs 1) x.mem
  have hinit : P (z.regs 4) z := by
    refine ⟨rfl, rfl, htop, rfl, rfl, le_rfl, ?_, rfl⟩
    change 1 = 1 ↔ ∀ k, 0 < k → k ≤ 0 → generatorPower m (x.regs 1) k ≠ 1
    exact ⟨fun _ _ h hk => by omega, fun _ => rfl⟩
  obtain ⟨s, hs, hP, _⟩ := ExecWithin.loop_count (index := 4) (limit := 5) (T := 8)
      (body := periodIterationCode) P (fun _ p => p.limit_eq)
      (fun _ p h => period_iteration_code_exec hW hm hlo hhi p h) (x := z)
      (by change 0 ≤ _; omega) hinit
  let a := s.set 0 (generatorPower m (x.regs 1) (2 ^ m - 1))
  have hlarge := Nat.one_lt_two_pow hm.ne'
  have hsval : s.regs 0 < 2 ^ m :=
    hP.power_eq.symm ▸ generator_power_lt hm hlo hhi (2 ^ m - 2)
  have ha : ExecWithin W periodShiftCode s a 4 := by
    have hstep := period_shift_code_exec hW hsval (hP.modulus_eq.symm ▸ hlo)
      (hP.modulus_eq.symm ▸ hhi) hP.top_eq hP.one_eq
    have he : Nat.succ (2 ^ m - 2) = 2 ^ m - 1 := by omega
    rw [hP.modulus_eq, hP.power_eq, ← generatorPower, he] at hstep
    exact hstep
  let flag := if generatorPower m (x.regs 1) (2 ^ m - 1) = 1 then s.regs 6 else 0
  let y := a.set 6 flag
  have hy : ExecWithin W markMissingReturnCode a y 3 := mark_missing_return_code_exec hP.one_eq
  refine ⟨y, (hz.seq (hs.seq (ha.seq hy))).mono ?_, ?_, ?_, hP.modulus_eq, hP.top_eq.trans htop.symm,
    hP.mem_eq⟩
  · change 6 + ((2 ^ m - 2 - 0) * (8 + 2) + 2 + (4 + 3)) ≤ 10 * (2 ^ m - 2) + 15
    omega
  · change flag ≤ 1
    unfold flag
    split_ifs
    · exact hP.flag_le
    · exact Nat.zero_le _
  · change flag = 1 ↔ primitiveReturn m (x.regs 1)
    unfold flag primitiveReturn
    by_cases hlast : generatorPower m (x.regs 1) (2 ^ m - 1) = 1
    · rw [ite_eq_left hlast, hP.flag_eq, eq_true hlast, true_and]
      exact forall_congr' fun k => imp_congr_right fun _ =>
        imp_congr_left (by omega)
    · rw [ite_eq_right hlast]
      exact iff_of_false zero_ne_one (fun h => hlast h.1)

end DesignPIR.Lib.RamKit
