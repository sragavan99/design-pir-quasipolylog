import DesignPIR.Lib.RamKit.FieldOps

/-! # The primitive-polynomial test by consecutive powers of the generator -/

namespace DesignPIR.Lib.RamKit

open Cslib Polynomial

/-- Compute the residue of the indicated power of the polynomial variable. -/
def generatorPower (degree modulus : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => fieldShift degree modulus (generatorPower degree modulus e)

theorem generator_power_lt {m modulus : ℕ} (hm : 0 < m) (hlo : 2 ^ m ≤ modulus)
    (hhi : modulus < 2 ^ (m + 1)) (i : ℕ) : generatorPower m modulus i < 2 ^ m := by
  induction i with
  | zero => exact Nat.one_lt_two_pow hm.ne'
  | succ i ih => exact field_shift_lt ih hlo hhi

theorem polynomial_word_value_generator_power {K : Type*} [CommRing K] [Algebra F2 K]
    (θ : K) (m modulus : ℕ) (hroot : polynomialWordValue θ modulus = 0) (i : ℕ) :
    polynomialWordValue θ (generatorPower m modulus i) = θ ^ i := by
  induction i with
  | zero => simp only [generatorPower, polynomialWordValue, polyOfCode_one, map_one, pow_zero]
  | succ i ih =>
    rw [generatorPower, polynomial_word_value_field_shift _ _ _ _ hroot, ih, pow_succ']

/-- The finite test used to recognize a primitive polynomial. The first positive exponent
giving residue one must be the size of the nonzero residue set. -/
def primitiveReturn (m modulus : ℕ) : Prop :=
  generatorPower m modulus (2 ^ m - 1) = 1 ∧
    ∀ i, 0 < i → i < 2 ^ m - 1 → generatorPower m modulus i ≠ 1

theorem degree_poly_of_code_of_top {m g : ℕ} (hlo : 2 ^ m ≤ g) (hhi : g < 2 ^ (m + 1)) :
    (polyOfCode g).degree = m := by
  have hg : g ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos m) hlo).ne'
  rw [degree_eq_natDegree (polyOfCode_ne_zero_and_natDegree hg).1, natDegree_polyOfCode hg]
  congr 1
  exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hg hhi))
    (Nat.le_log_of_pow_le one_lt_two hlo)

private theorem word_eq_of_quotient_eq {p : F2[X]} {m u v : ℕ} (hp : p.degree = m)
    (hu : u < 2 ^ m) (hv : v < 2 ^ m)
    (h : AdjoinRoot.mk p (polyOfCode u) = AdjoinRoot.mk p (polyOfCode v)) : u = v := by
  have h0 : AdjoinRoot.mk p (polyOfCode u - polyOfCode v) = 0 := by rw [map_sub, h, sub_self]
  have hd : (polyOfCode u - polyOfCode v).degree < p.degree := by
    rw [hp]
    exact (degree_sub_le _ _).trans_lt (max_lt (degree_polyOfCode_lt hu) (degree_polyOfCode_lt hv))
  exact polyOfCode_injective (sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt
    (AdjoinRoot.mk_eq_zero.mp h0) hd))

theorem primitive_return_iff_order_of {m g : ℕ} (hm : 0 < m)
    (hlo : 2 ^ m ≤ g) (hhi : g < 2 ^ (m + 1)) :
    primitiveReturn m g ↔ orderOf (AdjoinRoot.root (polyOfCode g)) = 2 ^ m - 1 := by
  have hm1 := Nat.one_lt_two_pow hm.ne'
  let p := polyOfCode g
  have hp : p.degree = m := degree_poly_of_code_of_top hlo hhi
  have hr : polynomialWordValue (AdjoinRoot.root p) g = 0 := by
    rw [polynomialWordValue, AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_self
  have hpow (i : ℕ) : (AdjoinRoot.root p) ^ i = 1 ↔ generatorPower m g i = 1 := by
    constructor
    · intro hi
      apply word_eq_of_quotient_eq hp (generator_power_lt hm hlo hhi i) hm1
      have h := polynomial_word_value_generator_power (AdjoinRoot.root p) m g hr i
      rw [polynomialWordValue, AdjoinRoot.aeval_eq, hi] at h
      rw [h, polyOfCode_one, map_one]
    · intro hi
      have h := polynomial_word_value_generator_power (AdjoinRoot.root p) m g hr i
      rw [hi, polynomialWordValue, polyOfCode_one, map_one] at h
      exact h.symm
  change primitiveReturn m g ↔ orderOf (AdjoinRoot.root p) = 2 ^ m - 1
  rw [orderOf_eq_iff (by omega : 0 < 2 ^ m - 1), primitiveReturn]
  simp only [ne_eq, hpow]
  exact and_congr_right fun _ => ⟨fun h i hi hj => h i hj hi, fun h i hi hj => h i hj hi⟩

private theorem polynomial_word_value_galois_inj {m u v : ℕ} (hm : 0 < m)
    (hu : u < 2 ^ m) (hv : v < 2 ^ m)
    (h : polynomialWordValue (galoisPowerBasis m).1.gen u =
      polynomialWordValue (galoisPowerBasis m).1.gen v) : u = v := by
  rw [polynomial_word_value_eq_galois_basis m hm hu, polynomial_word_value_eq_galois_basis m hm hv] at h
  have hbits := (galoisBasis m hm).equivFun.symm.injective h
  have hword := congrArg wordOfBits hbits
  rwa [word_of_bits_bits_of_word m u hu, word_of_bits_bits_of_word m v hv] at hword

theorem primitive_return_galois_modulus {m : ℕ} (hm : 0 < m) :
    primitiveReturn m (galoisModulus m) := by
  let θ := (galoisPowerBasis m).1.gen
  obtain ⟨unit, he, hall⟩ := (galoisPowerBasis m).2.1
  have horder : orderOf θ = 2 ^ m - 1 := by
    change θ = (unit : GaloisField 2 m) at he
    rw [he, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hall,
      Nat.card_units, GaloisField.card 2 m hm.ne']
  have hlo := le_galois_modulus m hm
  have hhi := galois_modulus_lt m
  have h1 := Nat.one_lt_two_pow hm.ne'
  have hpow (i : ℕ) : θ ^ i = 1 ↔ generatorPower m (galoisModulus m) i = 1 := by
    constructor
    · intro hi
      apply polynomial_word_value_galois_inj hm (generator_power_lt hm hlo hhi i) h1
      rw [polynomial_word_value_generator_power _ _ _ (polynomial_word_value_galois_modulus m hm),
        hi, polynomialWordValue, polyOfCode_one, map_one]
    · intro hi
      have h := polynomial_word_value_generator_power θ m (galoisModulus m)
        (polynomial_word_value_galois_modulus m hm) i
      rw [hi, polynomialWordValue, polyOfCode_one, map_one] at h
      exact h.symm
  obtain ⟨h1', hbefore⟩ := (orderOf_eq_iff (by omega : 0 < 2 ^ m - 1)).mp horder
  refine ⟨(hpow _).mp h1', fun i hi hj h => hbefore i hj hi ((hpow i).mpr h)⟩


private theorem binary_polynomial_code_poly_of_code (g : ℕ) :
    binaryPolynomialCode (polyOfCode g) = g := by
  let p := polyOfCode g
  let len := p.natDegree + 1
  have hfit : g < 2 ^ len := by
    rcases eq_or_ne g 0 with rfl | h
    · exact Nat.two_pow_pos _
    · dsimp only [len, p]
      rw [natDegree_polyOfCode h]
      exact Nat.lt_pow_succ_log_self one_lt_two _
  have hs : p.support ⊆ Finset.range len := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))
  have he : binaryPolynomialCode p = wordOfBits (fun i : Fin len => p.coeff i) := by
    unfold binaryPolynomialCode wordOfBits
    rw [Fin.sum_univ_eq_sum_range (fun i => (p.coeff i).val * 2 ^ i)]
    rw [← Finset.sum_subset hs (fun i _ h => by rw [notMem_support_iff.1 h, ZMod.val_zero, zero_mul])]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : p.coeff i ≠ 0 := mem_support_iff.1 hi
    have hv : (p.coeff i).val < 2 := ZMod.val_lt _
    have hnv : (p.coeff i).val ≠ 0 := fun e => hne ((ZMod.val_eq_zero _).1 e)
    rw [show (p.coeff i).val = 1 by omega, one_mul]
  rw [he, ← word_of_bits_bits_of_word len g hfit]
  congr 1
  ext i
  exact coeff_poly_of_code_eq_word_bit g i

/-- A candidate passing the first-return test is the minimal polynomial of a generator of
the units in the pinned degree-`m` field. The residue powers exhaust all nonzero elements
of the quotient, so the quotient is a field of the required order. -/
theorem primitive_return_exists_generator {m g : ℕ} (hm : 0 < m)
    (hlo : 2 ^ m ≤ g) (hhi : g < 2 ^ (m + 1)) (htest : primitiveReturn m g) :
    ∃ B : PowerBasis F2 (GaloisField 2 m), GeneratesFieldUnits B.gen ∧
      polyOfCode g = minpoly F2 B.gen := by
  classical
  let p := polyOfCode g
  have hdeg : p.degree = m := degree_poly_of_code_of_top hlo hhi
  have hndeg : p.natDegree = m := natDegree_eq_of_degree_eq_some hdeg
  have hmonic : p.Monic :=
    monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree ((Nat.two_pow_pos m).trans_le hlo).ne').1
  let pb := AdjoinRoot.powerBasis' hmonic
  let θ := AdjoinRoot.root p
  have horder : orderOf θ = 2 ^ m - 1 := (primitive_return_iff_order_of hm hlo hhi).mp htest
  have hlarge := Nat.one_lt_two_pow hm.ne'
  have hpow : θ ^ (2 ^ m - 1) = 1 := horder ▸ pow_orderOf_eq_one θ
  have hne : (1 : AdjoinRoot p) ≠ 0 := by
    intro h
    have h1 : AdjoinRoot.mk p (polyOfCode 1) = AdjoinRoot.mk p (polyOfCode 0) := by
      simpa only [polyOfCode_one, polyOfCode_zero, map_one, map_zero] using h
    exact one_ne_zero (word_eq_of_quotient_eq hdeg hlarge (Nat.two_pow_pos _) h1)
  let _ : Nontrivial (AdjoinRoot p) := ⟨⟨1, 0, hne⟩⟩
  have hupow : θ * θ ^ (2 ^ m - 2) = 1 := by
    rw [← pow_succ', show 2 ^ m - 2 + 1 = 2 ^ m - 1 by omega]
    exact hpow
  let unit : (AdjoinRoot p)ˣ := Units.mkOfMulEqOne θ _ hupow
  have unit_eq : (unit : AdjoinRoot p) = θ := rfl
  let _ : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot p) = 2 ^ m := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    change 2 ^ p.natDegree = 2 ^ m
    rw [hndeg]
  let pows : Fin (2 ^ m - 1) → {a : AdjoinRoot p // a ≠ 0} := fun i =>
    ⟨θ ^ i.val, by
      rw [← unit_eq]
      change (Units.coeHom (AdjoinRoot p) unit) ^ i.val ≠ 0
      rw [← map_pow]
      exact Units.ne_zero (unit ^ i.val)⟩
  have hpows : Function.Surjective pows := by
    apply ((Fintype.bijective_iff_injective_and_card pows).2 ⟨?_, ?_⟩).2
    · intro i j hij
      apply Fin.ext
      have hv := congrArg Subtype.val hij
      exact pow_injOn_Iio_orderOf (x := θ) (by rw [Set.mem_Iio, horder]; exact i.isLt)
        (by rw [Set.mem_Iio, horder]; exact j.isLt) hv
    · rw [Fintype.card_fin, Fintype.card_subtype_compl (fun a : AdjoinRoot p => a = 0),
        Fintype.card_subtype_eq, hcard]
  have hf : IsField (AdjoinRoot p) := by
    refine ⟨⟨1, 0, hne⟩, mul_comm, ?_⟩
    intro a ha
    obtain ⟨i, hi⟩ := hpows ⟨a, ha⟩
    have he : θ ^ i.val = a := congrArg Subtype.val hi
    have hh : a * θ ^ (2 ^ m - 1 - i.val) = 1 := by
      rw [← he, ← pow_add, Nat.add_sub_of_le i.isLt.le]
      exact hpow
    exact ⟨θ ^ (2 ^ m - 1 - i.val), hh⟩
  let _ : Field (AdjoinRoot p) := hf.toField
  let e := GaloisField.algEquivGaloisField 2 m (Nat.card_eq_fintype_card.trans hcard)
  let B := pb.map e
  have hB : B.gen = e θ := rfl
  have hroot : aeval B.gen p = 0 := by
    rw [hB]
    exact AdjoinRoot.aeval_algHom_eq_zero p e.toAlgHom
  have hminpoly : p = minpoly F2 B.gen := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic B.isIntegral_gen) hmonic
      (minpoly.dvd F2 B.gen hroot)
    rw [B.natDegree_minpoly]
    exact le_rfl
  refine ⟨B, ?_, hminpoly⟩
  let u : (GaloisField 2 m)ˣ := Units.map e.toMonoidHom unit
  refine ⟨u, hB, ?_⟩
  intro y
  have hneq : e.symm (y : GaloisField 2 m) ≠ 0 :=
    fun h => Units.ne_zero y (e.symm.injective (h.trans (map_zero e.symm).symm))
  obtain ⟨i, hi⟩ := hpows ⟨e.symm (y : GaloisField 2 m), hneq⟩
  have he : θ ^ i.val = e.symm (y : GaloisField 2 m) := congrArg Subtype.val hi
  refine ⟨(i.val : ℤ), ?_⟩
  change u ^ (i.val : ℤ) = y
  rw [zpow_natCast]
  apply Units.ext
  change (e θ) ^ i.val = (y : GaloisField 2 m)
  rw [← map_pow, he, e.apply_symm_apply]

/-- No smaller candidate can pass the same test, because the frozen basis chooses the
least binary code among the generators of the units. -/
theorem galois_modulus_le_of_primitive_return {m g : ℕ} (hm : 0 < m)
    (hlo : 2 ^ m ≤ g) (hhi : g < 2 ^ (m + 1)) (htest : primitiveReturn m g) :
    galoisModulus m ≤ g := by
  obtain ⟨B, hB, hmin⟩ := primitive_return_exists_generator hm hlo hhi htest
  have h := (galoisPowerBasis m).2.2 B hB
  rw [galois_modulus_eq_binary_polynomial_code m hm]
  rwa [← hmin, binary_polynomial_code_poly_of_code] at h

end DesignPIR.Lib.RamKit
