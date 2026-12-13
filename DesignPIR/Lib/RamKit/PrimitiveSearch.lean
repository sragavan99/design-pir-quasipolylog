import DesignPIR.Lib.RamKit.PrimitiveRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.GhostLoop

/-! # Uniform construction of the frozen primitive modulus -/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM

private def searchTestRegisters (j : Fin 7) : Fin 10 := j.castLE (by decide)

private theorem search_test_registers_injective : Function.Injective searchTestRegisters :=
  by decide

private def searchSetupCode : Code Basis.standard 10 :=
  .seq (.op (.const 8 1)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (Op.bin .shiftLeft 2 8 7)) <|
  .seq (.op (.copy 1 2)) <|
  .op (.const 6 0)

private def searchAdvanceCode : Code Basis.standard 10 :=
  .branch (.eq 6 9) (.op (Op.bin .add 1 1 8)) (.op (.copy 1 1))

private def searchStepCode : Code Basis.standard 10 :=
  .seq (primitiveTestCode.rename searchTestRegisters) searchAdvanceCode

/-- Enumerate monic candidate words in increasing order. Register 7 supplies the positive
degree. Register 1 receives the frozen primitive polynomial's code and register 2 its
leading bit. No table in memory is used. -/
def findPrimitiveModulusCode : Code Basis.standard 10 :=
  .seq searchSetupCode (.loop (.eq 6 9) searchStepCode)

private structure ModulusSearchState (m : ℕ) (mem : ℕ → ℕ) (x : Data 10) : Prop where
  candidate_lo : 2 ^ m ≤ x.regs 1
  candidate_hi : x.regs 1 ≤ galoisModulus m
  top_eq : x.regs 2 = 2 ^ m
  flag_le : x.regs 6 ≤ 1
  flag_ok : x.regs 6 = 1 → primitiveReturn m (x.regs 1)
  degree_eq : x.regs 7 = m
  one_eq : x.regs 8 = 1
  zero_eq : x.regs 9 = 0
  mem_eq : x.mem = mem

private noncomputable def searchRemaining (m : ℕ) (x : Data 10) : ℕ :=
  if x.regs 6 = 1 then 0 else galoisModulus m + 1 - x.regs 1

private theorem search_step_code_exec {W m : ℕ} {x : Data 10} {mem : ℕ → ℕ}
    (hm : 0 < m) (hW : m < W) (hx : ModulusSearchState m mem x)
    (hc : x.regs 6 = 0) :
    ∃ y, ExecWithin W searchStepCode x y (10 * (2 ^ m - 2) + 18) ∧
      ModulusSearchState m mem y ∧ searchRemaining m y < searchRemaining m x := by
  have hvalid : x.regs 1 < 2 ^ (m + 1) := hx.candidate_hi.trans_lt (galois_modulus_lt m)
  have htest := primitive_test_code_exec_within (x := x.comap searchTestRegisters)
    hm hW hx.top_eq hx.candidate_lo hvalid
  obtain ⟨y, hy, ⟨hyflag, hyacc, hycand, hytop, hymem⟩, hyframe⟩ :=
    ExecWithin.rename_post search_test_registers_injective htest
  change y.regs 6 ≤ 1 at hyflag
  change y.regs 6 = 1 ↔ primitiveReturn m (x.regs 1) at hyacc
  change y.regs 1 = x.regs 1 at hycand
  change y.regs 2 = x.regs 2 at hytop
  change y.mem = x.mem at hymem
  have hconst {i : Fin 10} (hi : 7 ≤ i.val) : y.regs i = x.regs i := by
    apply hyframe
    intro j hj
    have he : j.val = i.val := congrArg Fin.val hj
    have hlt := j.isLt
    omega
  have hym : y.regs 7 = m := (hconst (by decide)).trans hx.degree_eq
  have hy1 : y.regs 8 = 1 := (hconst (by decide)).trans hx.one_eq
  have hy0 : y.regs 9 = 0 := (hconst (by decide)).trans hx.zero_eq
  by_cases haccept : y.regs 6 = 1
  · have he : ExecWithin W searchAdvanceCode y y 3 := by
      unfold searchAdvanceCode
      wram_exec [haccept, hy0]
      exact Data.ext (Function.update_eq_self _ _) rfl
    refine ⟨y, (hy.seq he).mono (by omega),
      ⟨hycand.symm ▸ hx.candidate_lo, hycand.symm ▸ hx.candidate_hi,
        hytop.trans hx.top_eq, hyflag, fun h => hycand.symm ▸ hyacc.mp h,
        hym, hy1, hy0, hymem.trans hx.mem_eq⟩, ?_⟩
    have hle := hx.candidate_hi
    simp only [searchRemaining, haccept, hc, zero_ne_one, ite_true, ite_false]
    omega
  · have hfail : y.regs 6 = 0 := by omega
    have hlt : x.regs 1 < galoisModulus m := by
      refine lt_of_le_of_ne hx.candidate_hi fun heq => ?_
      exact haccept (hyacc.mpr (heq.symm ▸ primitive_return_galois_modulus hm))
    have hstep : Fits W (x.regs 1 + 1) :=
      ((Nat.succ_le_of_lt hlt).trans_lt (galois_modulus_lt m)).trans_le
        (Nat.pow_le_pow_right two_pos hW)
    let z := y.set 1 (x.regs 1 + 1)
    have he : ExecWithin W searchAdvanceCode y z 3 := by
      unfold searchAdvanceCode
      wram_exec [hycand, hy1, hy0, hfail, hstep]
    refine ⟨z, (hy.seq he).mono (by omega), ⟨?_, ?_, hytop.trans hx.top_eq, hyflag, ?_,
      hym, hy1, hy0, hymem.trans hx.mem_eq⟩, ?_⟩
    · exact hx.candidate_lo.trans (Nat.le_succ _)
    · exact Nat.succ_le_of_lt hlt
    · exact fun hbad => (haccept hbad).elim
    · change (if y.regs 6 = 1 then 0 else galoisModulus m + 1 - (x.regs 1 + 1)) <
        (if x.regs 6 = 1 then 0 else galoisModulus m + 1 - x.regs 1)
      simp only [hfail, hc, zero_ne_one, ite_false]
      omega

/-- For every positive degree strictly below the physical width, construct precisely the
modulus fixed by `galoisPowerBasis`, within ten times the squared field size plus seven
steps. The routine determines the modulus from the degree, preserving memory. -/
theorem find_primitive_modulus_code_exec_within {m W : ℕ} {x : Data 10}
    (hm : 0 < m) (hW : m < W) (hx : x.regs 7 = m) :
    ∃ y, ExecWithin W findPrimitiveModulusCode x y (10 * (2 ^ m) ^ 2 + 7) ∧
      y.regs 1 = galoisModulus m ∧ y.regs 2 = 2 ^ m ∧ y.regs 7 = m ∧ y.mem = x.mem := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have htop : Fits W (1 <<< m) := by
    rw [Fits, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right one_lt_two hW
  let z := ((((x.set 8 1).set 9 0).set 2 (2 ^ m)).set 1 (2 ^ m)).set 6 0
  have hz : ExecWithin W searchSetupCode x z 5 := by
    unfold searchSetupCode
    wram_exec [h0, h1, hx, htop]
    simp only [z, Nat.shiftLeft_eq, one_mul]
  have hin : ModulusSearchState m x.mem z :=
    ⟨le_rfl, le_galois_modulus m hm, rfl, Nat.zero_le _, (by rintro ⟨⟩), hx, rfl, rfl, rfl⟩
  obtain ⟨y, hy, hyI, hyEnd⟩ := ExecWithin.loop_invariant
    (cond := .eq 6 9) (body := searchStepCode) (T := 10 * (2 ^ m - 2) + 18)
    (ModulusSearchState m x.mem) (searchRemaining m) (by
      intro s h hc
      exact search_step_code_exec hm hW h (hc.trans h.zero_eq)) hin
  have hfinish : y.regs 6 = 1 := by
    simp only [Cond.holds_eq, hyI.zero_eq] at hyEnd
    have hh := hyI.flag_le
    omega
  have hlo := galois_modulus_le_of_primitive_return hm hyI.candidate_lo
    (hyI.candidate_hi.trans_lt (galois_modulus_lt m)) (hyI.flag_ok hfinish)
  refine ⟨y, (hz.seq hy).mono ?_, hyI.candidate_hi.antisymm hlo, hyI.top_eq, hyI.degree_eq,
    hyI.mem_eq⟩
  have hlarge := Nat.one_lt_two_pow hm.ne'
  have hgm := galois_modulus_lt m
  have hrem : searchRemaining m z ≤ 2 ^ m := by
    change (if (0 : ℕ) = 1 then 0 else galoisModulus m + 1 - 2 ^ m) ≤ 2 ^ m
    rw [ite_eq_right zero_ne_one]
    rw [pow_succ] at hgm
    omega
  have hfactor : 10 * (2 ^ m - 2) + 18 + 2 = 10 * 2 ^ m := by omega
  change 5 + (searchRemaining m z * (10 * (2 ^ m - 2) + 18 + 2) + 2) ≤ 10 * (2 ^ m) ^ 2 + 7
  rw [hfactor, pow_two]
  have hmul := Nat.mul_le_mul_right (10 * 2 ^ m) hrem
  have hcomm : 2 ^ m * (10 * 2 ^ m) = 10 * (2 ^ m * 2 ^ m) := by ac_rfl
  rw [hcomm] at hmul
  omega

theorem find_stage_modulus_code_exec_within (j : ℕ) {W : ℕ} {x : Data 10}
    (hW : stageFieldDegree j < W) (hx : x.regs 7 = stageFieldDegree j) :
    ∃ y, ExecWithin W findPrimitiveModulusCode x y (10 * (2 ^ stageFieldDegree j) ^ 2 + 7) ∧
      y.regs 1 = stageModulus j ∧ y.regs 2 = 2 ^ stageFieldDegree j ∧
      y.regs 7 = stageFieldDegree j ∧ y.mem = x.mem :=
  find_primitive_modulus_code_exec_within (by unfold stageFieldDegree; omega) hW hx

end DesignPIR.Lib.RamKit
