import DesignPIR.Statements.LowerBound

/-! Squarefree polynomials and their coefficients along the moment curve. -/

namespace DesignPIR.Lib.TranscendenceBound

open Finset Polynomial

/-- The value of a squarefree polynomial, represented by its coefficients on subsets. -/
def multilinearEval {R A : Type*} [CommSemiring R] [CommSemiring A] {d : ℕ}
    (f : R →+* A) (p : Finset (Fin d) → R) (z : Fin d → A) : A :=
  ∑ s, f (p s) * ∏ j ∈ s, z j

/-- A squarefree coefficient family is homogeneous if only subsets of one size contribute. -/
def Homogeneous {R : Type*} [Zero R] {d : ℕ} (m : ℕ) (p : Finset (Fin d) → R) : Prop :=
  ∀ s, s.card ≠ m → p s = 0

/-- Differentiation in the coordinate `ν` removes that coordinate from each monomial. -/
def multilinearDerivative {R : Type*} [Zero R] {d : ℕ} (ν : Fin d)
    (p : Finset (Fin d) → R) (s : Finset (Fin d)) : R :=
  if ν ∈ s then 0 else p (insert ν s)

/-- The restriction of a squarefree polynomial to the moment curve translated by `-z`. -/
noncomputable def curveRestriction {R : Type*} [CommRing R] {d : ℕ}
    (p : Finset (Fin d) → R) (z : Fin d → R) : R[X] :=
  multilinearEval C p (fun j => X ^ (d + j.val) + C (-z j))

private theorem sum_curve_exponents_eq_iff {d : ℕ} (ν : Fin d) (s : Finset (Fin d)) :
    (∑ j ∈ s, (d + j.val)) = d + ν.val ↔ s = {ν} := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hpos : 0 < d := Nat.zero_lt_of_lt ν.isLt
  have hbound : d * s.card ≤ ∑ j ∈ s, (d + j.val) := by
    rw [mul_comm, ← sum_const_nat (fun _ _ => rfl : ∀ _ ∈ s, d = d)]
    exact sum_le_sum fun j _ => Nat.le_add_right _ _
  have hcard : s.card = 1 := by
    by_contra hn
    rcases Nat.eq_zero_or_pos s.card with hz | hp
    · rw [card_eq_zero.mp hz, sum_empty] at h
      omega
    have htwo : 2 ≤ s.card := by omega
    have hh := Nat.mul_le_mul_left d htwo
    omega
  obtain ⟨j, rfl⟩ := card_eq_one.mp hcard
  simp only [sum_singleton, Nat.add_left_cancel_iff] at h
  rw [Fin.ext h]

private theorem coeff_curve_product {R : Type*} [CommRing R] {d : ℕ}
    (ν : Fin d) (z : Fin d → R) (s : Finset (Fin d)) :
    (∏ j ∈ s, (X ^ (d + j.val) + C (-z j))).coeff (d + ν.val) =
      if ν ∈ s then ∏ j ∈ s.erase ν, -z j else 0 := by
  rw [Finset.prod_add, Polynomial.finsetSum_coeff]
  simp_rw [Finset.prod_pow_eq_pow_sum, ← map_prod C, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow, show ∀ t : Finset (Fin d),
      (d + ν.val = ∑ j ∈ t, (d + j.val)) ↔ t = {ν} from
        fun t => eq_comm.trans (sum_curve_exponents_eq_iff ν t)]
  by_cases hν : ν ∈ s
  · rw [ite_eq_left hν, Finset.sum_eq_single_of_mem {ν}, ite_eq_left rfl, one_mul,
      Finset.sdiff_singleton_eq_erase]
    · exact mem_powerset.mpr (singleton_subset_iff.mpr hν)
    · intro t _ ht
      rw [ite_eq_right ht, zero_mul]
  · rw [ite_eq_right hν]
    apply Finset.sum_eq_zero
    intro t ht
    have hne : t ≠ {ν} := by
      rintro rfl
      exact hν (mem_powerset.mp ht (mem_singleton_self ν))
    rw [ite_eq_right hne, zero_mul]

/-- `lem:curve-coefficient`. The coefficient at `d + ν` along the translated moment curve
is the value of the squarefree derivative in coordinate `ν` at the point `-z`. -/
theorem curve_coefficient {R : Type*} [CommRing R] {d : ℕ} (ν : Fin d)
    (p : Finset (Fin d) → R) (z : Fin d → R) :
    (curveRestriction p z).coeff (d + ν.val) =
      multilinearEval (RingHom.id R) (multilinearDerivative ν p) (fun j => -z j) := by
  simp only [curveRestriction, multilinearEval, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, coeff_curve_product, RingHom.id_apply, multilinearDerivative]
  simp_rw [mul_ite, mul_zero, ite_mul, zero_mul]
  have hite (s : Finset (Fin d)) :
      (if ν ∈ s then (0 : R) else p (insert ν s) * ∏ j ∈ s, -z j) =
        if ν ∉ s then p (insert ν s) * ∏ j ∈ s, -z j else 0 := by
    by_cases hν : ν ∈ s <;> simp [hν]
  simp_rw [hite, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun s _ => s.erase ν) (fun t _ => insert ν t) ?_ ?_ ?_ ?_ ?_
  · intro s _
    exact mem_filter.mpr ⟨mem_univ _, notMem_erase _ _⟩
  · intro s _
    exact mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩
  · intro s hs
    exact insert_erase (mem_filter.mp hs).2
  · intro s hs
    exact erase_insert (mem_filter.mp hs).2
  · intro s hs
    rw [insert_erase (mem_filter.mp hs).2]

theorem map_multilinearEval {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    {d : ℕ} (f : R →+* A) (g : A →+* B) (p : Finset (Fin d) → R) (z : Fin d → A) :
    g (multilinearEval f p z) = multilinearEval (g.comp f) p (fun j => g (z j)) := by
  simp only [multilinearEval, map_sum, map_mul, map_prod, RingHom.comp_apply]

theorem multilinearEval_neg {R : Type*} [CommRing R] {d k : ℕ}
    {p : Finset (Fin d) → R} (hp : Homogeneous k p) (z : Fin d → R) :
    multilinearEval (RingHom.id R) p (fun j => -z j) =
      (-1 : R) ^ k * multilinearEval (RingHom.id R) p z := by
  simp only [multilinearEval, RingHom.id_apply, mul_sum, Finset.prod_neg]
  apply sum_congr rfl
  intro s _
  by_cases hs : s.card = k
  · rw [hs]
    ac_rfl
  · simp only [hp s hs, zero_mul, mul_zero]

private theorem homogeneous_derivative {R : Type*} [Zero R] {d k : ℕ}
    {p : Finset (Fin d) → R} (hp : Homogeneous (k + 1) p) (ν : Fin d) :
    Homogeneous k (multilinearDerivative ν p) := by
  intro s hs
  by_cases hν : ν ∈ s
  · rw [multilinearDerivative, ite_eq_left hν]
  · rw [multilinearDerivative, ite_eq_right hν]
    apply hp
    rw [card_insert_of_notMem hν]
    exact fun h => hs (Nat.add_right_cancel h)

private theorem multilinearEval_degree_zero {R : Type*} [CommRing R] {d : ℕ}
    {p : Finset (Fin d) → R} (hp : Homogeneous 0 p) (z : Fin d → R) :
    multilinearEval (RingHom.id R) p z = p ∅ := by
  simp only [multilinearEval, RingHom.id_apply]
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [prod_empty, mul_one]
  · intro s _ hs
    rw [hp s (mt card_eq_zero.mp hs), zero_mul]

/-- Starting with a nonzero homogeneous squarefree polynomial of degree `k`, differentiate
one variable at a time until the final polynomial is a nonzero constant. -/
theorem exists_derivative_chain {R : Type*} [CommRing R] {d k : ℕ}
    (p : Finset (Fin d) → R) (hp : Homogeneous k p) (hnz : p ≠ 0) :
    ∃ (chain : Fin (k + 1) → Finset (Fin d) → R) (ν : Fin k → Fin d),
      chain 0 = p ∧
      (∀ r : Fin k, chain r.succ = multilinearDerivative (ν r) (chain r.castSucc)) ∧
      (∀ r : Fin (k + 1), Homogeneous (k - r.val) (chain r)) ∧
      (∀ z, multilinearEval (RingHom.id R) (chain (Fin.last k)) z ≠ 0) := by
  induction k generalizing p with
  | zero =>
    refine ⟨fun _ => p, Fin.elim0, rfl, (fun r => r.elim0), ?_, fun z => ?_⟩
    · intro r
      simpa only [Nat.zero_sub] using hp
    · rw [multilinearEval_degree_zero hp]
      intro he
      apply hnz
      funext s
      by_cases hs : s = ∅
      · simpa [hs] using he
      · exact hp s (mt card_eq_zero.mp hs)
  | succ k ih =>
    have hex : ∃ s, p s ≠ 0 := by
      by_contra! h
      exact hnz (funext h)
    obtain ⟨s, hs⟩ := hex
    have hcard : s.card = k + 1 := by
      by_contra hne
      exact hs (hp s hne)
    obtain ⟨j, hj⟩ := card_pos.mp (hcard ▸ Nat.succ_pos k : 0 < s.card)
    have hd : multilinearDerivative j p ≠ 0 := by
      intro hd
      have he := congrFun hd (s.erase j)
      exact hs (by simpa only [multilinearDerivative, notMem_erase, ite_false,
        insert_erase hj, Pi.zero_apply] using he)
    obtain ⟨chain, ν, hfirst, hstep, hh, hlast⟩ :=
      ih _ (homogeneous_derivative hp j) hd
    refine ⟨Fin.cons p chain, Fin.cons j ν, Fin.cons_zero .., ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases ?_ (fun r => ?_) r
      · simpa only [show (0 : Fin (k + 1)).castSucc = 0 from rfl, Fin.cons_zero,
          Fin.cons_succ] using hfirst
      · simpa only [Fin.cons_succ, Fin.castSucc_succ] using hstep r
    · intro r
      refine Fin.cases ?_ (fun r => ?_) r
      · simpa only [Fin.cons_zero, Fin.val_zero, Nat.sub_zero] using hp
      · simpa only [Fin.cons_succ, Fin.val_succ, Nat.succ_sub_succ_eq_sub] using hh r
    · simpa only [Fin.cons_last] using hlast

end DesignPIR.Lib.TranscendenceBound
