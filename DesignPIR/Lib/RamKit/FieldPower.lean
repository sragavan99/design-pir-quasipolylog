import DesignPIR.Lib.RamKit.FieldOps
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Binary powering with the same finite-field word representation -/

namespace DesignPIR.Lib.RamKit

open Cslib Cslib.WordRAM

private def powerMultiplyRegisters : Fin 9 → Fin 16 := ![9, 10, 2, 3, 11, 12, 13, 14, 15]

private theorem power_multiply_registers_injective : Function.Injective powerMultiplyRegisters :=
  by decide

private theorem power_multiply_registers_range (i : Fin 9) :
    powerMultiplyRegisters i = 2 ∨ powerMultiplyRegisters i = 3 ∨
      9 ≤ (powerMultiplyRegisters i).val := by
  fin_cases i <;> decide

private def powerCallSetupCode (lhs rhs : Fin 16) : Code Basis.standard 16 :=
  .seq (.op (.copy 9 lhs)) (.op (.copy 10 rhs))

private def powerCallCode (lhs rhs : Fin 16) : Code Basis.standard 16 :=
  .seq (powerCallSetupCode lhs rhs) (fieldMulCode.rename powerMultiplyRegisters)

private theorem power_call_code_exec {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    {m W : ℕ} {x : Data 16} (lhs rhs : Fin 16) (hR : rhs.val < 9)
    (hW : m < W) (ha : x.regs lhs < 2 ^ m) (hb : x.regs rhs < 2 ^ m)
    (hlo : 2 ^ m ≤ x.regs 2) (hhi : x.regs 2 < 2 ^ (m + 1)) (hm : x.regs 3 = m)
    (hroot : polynomialWordValue θ (x.regs 2) = 0) :
    ∃ y, ExecWithin W (powerCallCode lhs rhs) x y (11 * m + 8) ∧
      y.regs 11 < 2 ^ m ∧ polynomialWordValue θ (y.regs 11) =
        polynomialWordValue θ (x.regs lhs) * polynomialWordValue θ (x.regs rhs) ∧
      (∀ i : Fin 16, i.val < 9 → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  let z := (x.set 9 (x.regs lhs)).set 10 (x.regs rhs)
  have hne {i : Fin 16} (hi : i.val < 9) {j : Fin 16} (hj : 9 ≤ j.val) : i ≠ j := by
    intro h
    rw [h] at hi
    omega
  have hrhs : (x.set 9 (x.regs lhs)).regs rhs = x.regs rhs :=
    Data.set_regs_of_ne (hne hR (show 9 ≤ (9 : Fin 16).val by decide)) _
  have hz : ExecWithin W (powerCallSetupCode lhs rhs) x z 2 := by
    unfold powerCallSetupCode
    exact ExecWithin.copy.seq (by simpa only [hrhs] using
      (ExecWithin.copy (w := W) (x := x.set 9 (x.regs lhs)) (B := Basis.standard) (d := 10) (s := rhs)))
  have hzL : z.regs 9 = x.regs lhs := rfl
  have hzR : z.regs 10 = x.regs rhs := rfl
  have hstable (i : Fin 16) (hi : i.val < 9) : z.regs i = x.regs i := by
    simp only [z, Data.set_regs_of_ne (hne hi (show 9 ≤ (9 : Fin 16).val by decide)),
      Data.set_regs_of_ne (hne hi (show 9 ≤ (10 : Fin 16).val by decide))]
  have hmul := field_mul_code_exec_within θ (x := z.comap powerMultiplyRegisters) hW
    (show z.regs 9 < 2 ^ m from hzL.symm ▸ ha) (show z.regs 10 < 2 ^ m from hzR.symm ▸ hb)
    (show 2 ^ m ≤ z.regs 2 from (hstable 2 (by decide)).symm ▸ hlo)
    (show z.regs 2 < 2 ^ (m + 1) from (hstable 2 (by decide)).symm ▸ hhi)
    (show z.regs 3 = m from (hstable 3 (by decide)).trans hm)
    (show polynomialWordValue θ (z.regs 2) = 0 from (hstable 2 (by decide)).symm ▸ hroot)
  obtain ⟨y, hy, ⟨hval, hmul, hy2, hy3, hmem⟩, hframe⟩ :=
    ExecWithin.rename_post power_multiply_registers_injective hmul
  have hprod : polynomialWordValue θ (y.regs 11) =
      polynomialWordValue θ (x.regs lhs) * polynomialWordValue θ (x.regs rhs) := hmul
  refine ⟨y, (hz.seq hy).mono (by omega), hval, hprod, ?_, hmem⟩
  intro i hi
  by_cases hi2 : i = 2
  · subst i
    exact (show y.regs 2 = z.regs 2 from hy2).trans (hstable _ hi)
  by_cases hi3 : i = 3
  · subst i
    exact (show y.regs 3 = m from hy3).trans hm.symm
  refine (hframe i fun j hj => ?_).trans (hstable _ hi)
  rcases power_multiply_registers_range j with h | h | h
  · exact hi2 (hj.symm.trans h)
  · exact hi3 (hj.symm.trans h)
  · rw [hj] at h
    omega

private def selectPowerFactorCode : Code Basis.standard 16 :=
  .seq (.op (Op.bin .and 8 1 7)) <|
  .branch (.eq 8 7) (.op (.copy 8 0)) (.op (.copy 8 7))

private theorem select_power_factor_code_exec {W : ℕ} {x : Data 16}
    (hW : 0 < W) (h1 : x.regs 7 = 1) :
    ExecWithin W selectPowerFactorCode x
      (x.set 8 (if x.regs 1 &&& 1 = 1 then x.regs 0 else 1)) 4 := by
  have hlow : x.regs 1 &&& 1 < 2 := word_bit_lt (x.regs 1) 0
  have hfit : Fits W (x.regs 1 &&& 1) :=
    Fits.of_le (show Fits W 1 from Nat.one_lt_two_pow hW.ne') (Nat.le_of_lt_succ hlow)
  unfold selectPowerFactorCode
  by_cases h : x.regs 1 &&& 1 = 1
  · wram_exec [h1, hfit, h]
    simp only [Data.set_set, ite_eq_left h]
  · wram_exec [h1, hfit, h]
    simp only [Data.set_set, ite_eq_right h]

private theorem power_split {K : Type*} [CommMonoid K] (a : K) (n : ℕ) :
    (if n &&& 1 = 1 then a else 1) * (a * a) ^ (n >>> 1) = a ^ n := by
  have hlow : n &&& 1 = n % 2 := Nat.and_two_pow_sub_one_eq_mod n 1
  have hshr : n >>> 1 = n / 2 := Nat.shiftRight_eq_div_pow n 1
  have hb : (if n % 2 = 1 then a else 1) = a ^ (n % 2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h, zero_ne_one, ite_false,
      ite_true, pow_zero, pow_one]
  rw [hlow, hshr, hb, ← pow_two, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod n 2
  omega

private def powerSetupCode : Code Basis.standard 16 :=
  .seq (.op (.const 4 1)) (.seq (.op (.const 5 0)) (.op (.const 7 1)))

private def powerFinishStepCode : Code Basis.standard 16 :=
  .seq (.op (.copy 0 11)) <|
  .seq (.op (Op.bin .shiftRight 1 1 7)) (.op (Op.bin .add 5 5 7))

private def powerStepCode : Code Basis.standard 16 :=
  .seq selectPowerFactorCode <|
  .seq (powerCallCode 4 8) <|
  .seq (.op (.copy 4 11)) <|
  .seq (powerCallCode 0 0) powerFinishStepCode

/-- Low-to-high binary exponentiation. Registers 0–3 hold the base, exponent, full monic
modulus and degree, while register 6 holds the logical exponent bit length. Register 4 receives
the powered word. After initialization, each exponent bit costs two multiplications and a
fixed number of ordinary instructions. -/
def fieldPowerCode : Code Basis.standard 16 :=
  .seq powerSetupCode (.loop (.lt 5 6) powerStepCode)

private structure PowerState {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    (m modulus e len : ℕ) (value : K) (mem : ℕ → ℕ) (i : ℕ) (x : Data 16) : Prop where
  base_lt : x.regs 0 < 2 ^ m
  exp_eq : x.regs 1 = e >>> i
  modulus_eq : x.regs 2 = modulus
  degree_eq : x.regs 3 = m
  acc_lt : x.regs 4 < 2 ^ m
  len_eq : x.regs 6 = len
  one_eq : x.regs 7 = 1
  value_eq : polynomialWordValue θ (x.regs 4) *
    polynomialWordValue θ (x.regs 0) ^ (x.regs 1) = value
  mem_eq : x.mem = mem


private theorem power_step_code_exec {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    {m W modulus exp len : ℕ} {value : K} {mem : ℕ → ℕ} {x : Data 16}
    (hm : 0 < m) (hW : m < W) (hlo : 2 ^ m ≤ modulus) (hhi : modulus < 2 ^ (m + 1))
    (hroot : polynomialWordValue θ modulus = 0) (hExp : Fits W exp) (hLen : Fits W len)
    (h : PowerState θ m modulus exp len value mem (x.regs 5) x) (hi : x.regs 5 < len) :
    ∃ y, ExecWithin W powerStepCode x y (22 * m + 24) ∧
      PowerState θ m modulus exp len value mem (x.regs 5 + 1) y ∧
      y.regs 5 = x.regs 5 + 1 := by
  let factor := if x.regs 1 &&& 1 = 1 then x.regs 0 else 1
  let a := x.set 8 factor
  have hsel : ExecWithin W selectPowerFactorCode x a 4 :=
    select_power_factor_code_exec (by omega) h.one_eq
  have ha : a.regs 8 < 2 ^ m := by
    change factor < 2 ^ m
    unfold factor
    split_ifs
    · exact h.base_lt
    · exact Nat.one_lt_two_pow hm.ne'
  obtain ⟨b, hb, hbfit, hbprod, hbframe, hbmem⟩ := power_call_code_exec θ 4 8
    (by decide) hW (show a.regs 4 < 2 ^ m from h.acc_lt) ha
    (show 2 ^ m ≤ a.regs 2 from h.modulus_eq.symm ▸ hlo)
    (show a.regs 2 < 2 ^ (m + 1) from h.modulus_eq.symm ▸ hhi) (show a.regs 3 = m from h.degree_eq)
    (show polynomialWordValue θ (a.regs 2) = 0 from h.modulus_eq.symm ▸ hroot)
  let c := b.set 4 (b.regs 11)
  have hc : ExecWithin (B := Basis.standard) W (.op (.copy 4 11)) b c 1 := ExecWithin.copy
  have hc0 : c.regs 0 = x.regs 0 := hbframe 0 (by decide)
  have hc2 : c.regs 2 = modulus := (hbframe 2 (by decide)).trans h.modulus_eq
  have hc3 : c.regs 3 = m := (hbframe 3 (by decide)).trans h.degree_eq
  have hbase : c.regs 0 < 2 ^ m := hc0.symm ▸ h.base_lt
  obtain ⟨d, hd, hdfit, hdprod, hdframe, hdmem⟩ := power_call_code_exec θ 0 0
    (by decide) hW hbase hbase (hc2.symm ▸ hlo) (hc2.symm ▸ hhi) hc3
    (hc2.symm ▸ hroot)
  have hstable {i : Fin 16} (hi : i.val < 8) (hi4 : i ≠ 4) : d.regs i = x.regs i := by
    have hi8 : i ≠ 8 := by intro he; rw [he] at hi; omega
    rw [hdframe i (by omega)]
    change (b.set 4 (b.regs 11)).regs i = x.regs i
    rw [Data.set_regs_of_ne hi4, hbframe i (by omega)]
    exact Data.set_regs_of_ne hi8 _
  have h1 : d.regs 1 = x.regs 1 := hstable (by decide) (by decide)
  have h5 : d.regs 5 = x.regs 5 := hstable (by decide) (by decide)
  have h7 : d.regs 7 = 1 := (hstable (by decide) (by decide)).trans h.one_eq
  have hshrFit : Fits W (x.regs 1 >>> 1) := by
    apply hExp.of_le
    rw [h.exp_eq]
    exact (Nat.shiftRight_le _ _).trans (Nat.shiftRight_le _ _)
  have hincFit : Fits W (x.regs 5 + 1) := hLen.of_le (Nat.succ_le_of_lt hi)
  let y := ((d.set 0 (d.regs 11)).set 1 (x.regs 1 >>> 1)).set 5 (x.regs 5 + 1)
  have hy : ExecWithin W powerFinishStepCode d y 3 := by
    unfold powerFinishStepCode
    wram_exec [h1, h5, h7, hshrFit, hincFit]
  have hy4 : y.regs 4 = b.regs 11 := hdframe 4 (by decide)
  have hvalueFactor : polynomialWordValue θ factor =
      if x.regs 1 &&& 1 = 1 then polynomialWordValue θ (x.regs 0) else 1 := by
    unfold factor
    split_ifs
    · rfl
    · simp only [polynomialWordValue, Cslib.polyOfCode_one, map_one]
  refine ⟨y, (hsel.seq (hb.seq (hc.seq (hd.seq hy)))).mono (by omega),
    ⟨hdfit, ?_, (hstable (i := 2) (by decide) (by decide)).trans h.modulus_eq,
      (hstable (i := 3) (by decide) (by decide)).trans h.degree_eq, hy4.symm ▸ hbfit,
      (hstable (i := 6) (by decide) (by decide)).trans h.len_eq, h7, ?_,
      hdmem.trans (hbmem.trans h.mem_eq)⟩, rfl⟩
  · change x.regs 1 >>> 1 = exp >>> (x.regs 5 + 1)
    rw [h.exp_eq, ← Nat.shiftRight_add]
  · change polynomialWordValue θ (y.regs 4) *
      polynomialWordValue θ (d.regs 11) ^ (x.regs 1 >>> 1) = value
    rw [hy4, hbprod, hdprod, hc0]
    change (polynomialWordValue θ (x.regs 4) * polynomialWordValue θ factor) *
      (polynomialWordValue θ (x.regs 0) * polynomialWordValue θ (x.regs 0)) ^ (x.regs 1 >>> 1) =
        value
    rw [hvalueFactor, mul_assoc, power_split]
    exact h.value_eq

/-- Binary powering uses a fixed program and costs `(22 * m + 26) * len + 5` steps, where
`len` bounds the logical exponent length and `m` is the coefficient-field degree. -/
theorem field_power_code_exec_within {K : Type*} [CommRing K] [Algebra F2 K] (θ : K)
    {m W len : ℕ} {x : Data 16} (hm : 0 < m) (hW : m < W)
    (ha : x.regs 0 < 2 ^ m) (he : x.regs 1 < 2 ^ len) (hExp : Fits W (x.regs 1))
    (hlo : 2 ^ m ≤ x.regs 2) (hhi : x.regs 2 < 2 ^ (m + 1)) (hdeg : x.regs 3 = m)
    (hlen : x.regs 6 = len) (hLen : Fits W len) (hroot : polynomialWordValue θ (x.regs 2) = 0) :
    ∃ y, ExecWithin W fieldPowerCode x y ((22 * m + 26) * len + 5) ∧
      y.regs 4 < 2 ^ m ∧ polynomialWordValue θ (y.regs 4) =
        polynomialWordValue θ (x.regs 0) ^ (x.regs 1) ∧
      y.regs 2 = x.regs 2 ∧ y.regs 3 = m ∧ y.regs 6 = len ∧ y.mem = x.mem := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  let z := ((x.set 4 1).set 5 0).set 7 1
  have hz : ExecWithin W powerSetupCode x z 3 := by
    unfold powerSetupCode
    wram_exec [h0, h1]
  let P := PowerState θ m (x.regs 2) (x.regs 1) len
    (polynomialWordValue θ (x.regs 0) ^ (x.regs 1)) x.mem
  have hinit : P (z.regs 5) z := by
    refine ⟨ha, Nat.shiftRight_zero.symm, rfl, hdeg, Nat.one_lt_two_pow hm.ne', hlen, rfl, ?_, rfl⟩
    change polynomialWordValue θ 1 * _ = _
    simp only [polynomialWordValue, Cslib.polyOfCode_one, map_one, one_mul]
    rfl
  obtain ⟨y, hy, h, _⟩ := ExecWithin.loop_count (body := powerStepCode) (index := 5)
    (limit := 6) (T := 22 * m + 24) P (fun _ h => h.len_eq)
    (fun _ h hi => power_step_code_exec θ hm hW hlo hhi hroot hExp hLen h hi)
    (x := z) (by change 0 ≤ _; omega) hinit
  have hdone : y.regs 1 = 0 := by rw [h.exp_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt he]
  have hval := h.value_eq
  rw [hdone, pow_zero, mul_one] at hval
  refine ⟨y, (hz.seq hy).mono ?_, h.acc_lt, hval, h.modulus_eq, h.degree_eq, h.len_eq, h.mem_eq⟩
  change 3 + ((len - 0) * (22 * m + 24 + 2) + 2) ≤ (22 * m + 26) * len + 5
  have hfactor : 22 * m + 24 + 2 = 22 * m + 26 := by omega
  rw [Nat.sub_zero, hfactor, Nat.mul_comm len]
  omega

theorem stage_word_power_code_exec_within (j : ℕ) {W len : ℕ} {x : Data 16}
    (hW : stageFieldDegree j < W) (a : StageField j) (ha : x.regs 0 = stageWord j a)
    (he : x.regs 1 < 2 ^ len) (hExp : Fits W (x.regs 1))
    (hg : x.regs 2 = stageModulus j) (hm : x.regs 3 = stageFieldDegree j)
    (hlen : x.regs 6 = len) (hLen : Fits W len) :
    ∃ y, ExecWithin W fieldPowerCode x y ((22 * stageFieldDegree j + 26) * len + 5) ∧
      y.regs 4 = stageWord j (a ^ (x.regs 1)) ∧ y.regs 2 = stageModulus j ∧
      y.regs 3 = stageFieldDegree j ∧ y.regs 6 = len ∧ y.mem = x.mem := by
  have hpos : 0 < stageFieldDegree j := by unfold stageFieldDegree; omega
  have ha' : x.regs 0 < 2 ^ stageFieldDegree j := ha.symm ▸ stage_word_lt j a
  have hlow : 2 ^ stageFieldDegree j ≤ x.regs 2 := by
    rw [hg, stageModulus]
    exact le_galois_modulus _ hpos
  have hhi : x.regs 2 < 2 ^ (stageFieldDegree j + 1) := by
    rw [hg, stageModulus]
    exact galois_modulus_lt _
  have hroot : polynomialWordValue (stageFieldGenerator j) (x.regs 2) = 0 := by
    rw [hg, stageModulus, stageFieldGenerator]
    exact polynomial_word_value_galois_modulus _ hpos
  obtain ⟨y, hy, hy4, hv, hy2, hy3, hy6, hym⟩ :=
    field_power_code_exec_within (stageFieldGenerator j) hpos hW ha' he hExp hlow hhi hm hlen hLen hroot
  refine ⟨y, hy, ?_, hy2.trans hg, hy3, hy6, hym⟩
  rw [polynomial_word_value_eq_stage_element j hy4, polynomial_word_value_eq_stage_element j ha',
    ha, stage_element_stage_word] at hv
  rw [← stage_word_stage_element j _ hy4, hv]


private def fieldInverseSetupCode : Code Basis.standard 16 :=
  .seq (.op (.const 7 1)) <|
  .seq (.op (Op.bin .shiftLeft 1 7 3)) <|
  .seq (.op (Op.bin .sub 1 1 7)) <|
  .seq (.op (Op.bin .sub 1 1 7)) <|
  .op (.copy 6 3)

/-- Invert a nonzero field word. Register 0 contains the element, register 2 the full modulus,
and register 3 the field degree. Register 4 receives the multiplicative inverse. -/
def fieldInverseCode : Code Basis.standard 16 :=
  .seq fieldInverseSetupCode fieldPowerCode

private theorem pow_field_order_sub_two {K : Type*} [Field K] [Finite K] {m : ℕ}
    (hm : 0 < m) (hcard : Nat.card K = 2 ^ m) (a : K) (ha : a ≠ 0) :
    a ^ (2 ^ m - 2) = a⁻¹ := by
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2 ^ m := Nat.card_eq_fintype_card.symm.trans hcard
  have hpow := FiniteField.pow_card_sub_one_eq_one a ha
  rw [hc] at hpow
  have hlarge := Nat.one_lt_two_pow hm.ne'
  calc
    _ = (a ^ (2 ^ m - 2) * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
    _ = _ := by rw [← pow_succ, show 2 ^ m - 2 + 1 = 2 ^ m - 1 by omega, hpow, one_mul]

theorem field_inverse_code_exec_within {K : Type*} [Field K] [Algebra F2 K] [Finite K] (θ : K)
    {m W : ℕ} {x : Data 16} (hm : 0 < m) (hW : m < W) (hcard : Nat.card K = 2 ^ m)
    (ha : x.regs 0 < 2 ^ m) (hane : polynomialWordValue θ (x.regs 0) ≠ 0)
    (hlo : 2 ^ m ≤ x.regs 2) (hhi : x.regs 2 < 2 ^ (m + 1)) (hd : x.regs 3 = m)
    (hroot : polynomialWordValue θ (x.regs 2) = 0) :
    ∃ y, ExecWithin W fieldInverseCode x y ((22 * m + 26) * m + 10) ∧
      y.regs 4 < 2 ^ m ∧
      polynomialWordValue θ (y.regs 4) = (polynomialWordValue θ (x.regs 0))⁻¹ ∧
      y.regs 2 = x.regs 2 ∧ y.regs 3 = m ∧ y.mem = x.mem := by
  let z := (((x.set 7 1).set 1 (2 ^ m)).set 1 (2 ^ m - 1)).set 1 (2 ^ m - 2) |>.set 6 m
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have htop : Fits W (2 ^ m) := Nat.pow_lt_pow_right one_lt_two hW
  have htop' : Fits W (1 <<< m) := by simpa only [Nat.shiftLeft_eq, one_mul] using htop
  have hz : ExecWithin W fieldInverseSetupCode x z 5 := by
    unfold fieldInverseSetupCode
    wram_exec [h1, htop', hd]
    simp only [z, Nat.shiftLeft_eq, one_mul, Nat.sub_sub]
  have hExp : z.regs 1 < 2 ^ m := by
    change 2 ^ m - 2 < 2 ^ m
    have := Nat.two_pow_pos m
    omega
  have hLen : Fits W m := hW.trans Nat.lt_two_pow_self
  obtain ⟨y, he, hy, hv, hmod, hdeg, _, hmem⟩ :=
    field_power_code_exec_within θ (x := z) hm hW ha hExp (hExp.trans htop) hlo hhi hd rfl hLen hroot
  refine ⟨y, (hz.seq he).mono (by omega), hy, ?_, hmod, hdeg, hmem⟩
  rw [hv]
  exact pow_field_order_sub_two hm hcard _ hane

theorem stage_word_inverse_code_exec_within (j : ℕ) {W : ℕ} {x : Data 16}
    (hW : stageFieldDegree j < W) (a : StageField j) (ha : x.regs 0 = stageWord j a) (hane : a ≠ 0)
    (hg : x.regs 2 = stageModulus j) (hm : x.regs 3 = stageFieldDegree j) :
    ∃ y, ExecWithin W fieldInverseCode x y ((22 * stageFieldDegree j + 26) * stageFieldDegree j + 10) ∧
      y.regs 4 = stageWord j a⁻¹ ∧ y.regs 2 = stageModulus j ∧
      y.regs 3 = stageFieldDegree j ∧ y.mem = x.mem := by
  have hp : 0 < stageFieldDegree j := by unfold stageFieldDegree; omega
  have hcard := GaloisField.card 2 (stageFieldDegree j) hp.ne'
  have ha' : x.regs 0 < 2 ^ stageFieldDegree j := ha.symm ▸ stage_word_lt j a
  have hane' : polynomialWordValue (stageFieldGenerator j) (x.regs 0) ≠ 0 := by
    rw [polynomial_word_value_eq_stage_element j ha', ha, stage_element_stage_word]
    exact hane
  have hlo : 2 ^ stageFieldDegree j ≤ x.regs 2 := by
    rw [hg, stageModulus]
    exact le_galois_modulus _ hp
  have hhi : x.regs 2 < 2 ^ (stageFieldDegree j + 1) := by
    rw [hg, stageModulus]
    exact galois_modulus_lt _
  have hroot : polynomialWordValue (stageFieldGenerator j) (x.regs 2) = 0 := by
    rw [hg, stageModulus, stageFieldGenerator]
    exact polynomial_word_value_galois_modulus _ hp
  obtain ⟨y, he, hy, hv, hmod, hdeg, hmem⟩ :=
    field_inverse_code_exec_within (stageFieldGenerator j) hp hW hcard ha' hane' hlo hhi hm hroot
  refine ⟨y, he, ?_, hmod.trans hg, hdeg, hmem⟩
  rw [polynomial_word_value_eq_stage_element j hy, polynomial_word_value_eq_stage_element j ha',
    ha, stage_element_stage_word] at hv
  rw [← stage_word_stage_element j _ hy, hv]

end DesignPIR.Lib.RamKit
