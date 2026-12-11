import DesignPIR.Lib.CodeCors.DPF

/-! Four-party DPF keys from an explicit two-server scheme with one selector. -/

namespace DesignPIR.Lib.CodeCors.Doubling

open Finset
open DesignPIR.Lib.CodeCors

private abbrev Seed (Q A ℓ : ℕ) := Bits Q × (Fin ℓ → Bits A)

private def keyEncoding (Q A ℓ : ℕ) : Seed Q A ℓ ≃ Bits (Q + ℓ * A) :=
  let maskEncoding : (Fin ℓ → Bits A) ≃ Bits (ℓ * A) :=
    (Equiv.curry (Fin ℓ) (Fin A) F2).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl F2))
  ((Equiv.refl (Bits Q)).prodCongr maskEncoding).trans (Fin.appendEquiv Q (ℓ * A))

private def party : Fin 2 × F2 ≃ Fin 4 :=
  ((Equiv.refl (Fin 2)).prodCongr (ZMod.finEquiv 2).toEquiv.symm).trans finProdFinEquiv

private def keyShift {n Q A ℓ : ℕ} (δ : Fin n → Bits Q) (sel : Fin n → Bits A)
    (i : Fin n) (g : Bits ℓ) (be : Fin 2 × F2) : Seed Q A ℓ :=
  (if be.1 = 0 then 0 else δ i, fun ν => (be.2 * g ν) • sel i)

private def evalKey {n Q A ℓ : ℕ} (answer : Bits n → Bits Q → Bits A)
    (key : Seed Q A ℓ) (z : Fin n) : Bits ℓ :=
  fun ν => dotProduct (key.2 ν) (answer (Pi.single z 1) key.1)

private theorem sum_f2 (f : F2 → F2) : (∑ e, f e) = f 0 + f 1 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]
  rfl

private theorem sum_evalKey {n Q A ℓ : ℕ} (answer : Bits n → Bits Q → Bits A)
    (δ : Fin n → Bits Q) (sel : Fin n → Bits A)
    (hshift : ∀ db Y i, dotProduct (sel i) (answer db (Y + δ i)) +
      dotProduct (sel i) (answer db Y) = db i)
    (i z : Fin n) (g : Bits ℓ) (ρ : Seed Q A ℓ) (ν : Fin ℓ) :
    (∑ be : Fin 2 × F2, evalKey answer (ρ + keyShift δ sel i g be) z ν) =
      pointFunction i g z ν := by
  let db : Bits n := Pi.single z 1
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ b : Fin 2, g ν * dotProduct (sel i)
        (answer db (ρ.1 + if b = 0 then 0 else δ i)) := by
      apply sum_congr rfl
      intro b _
      rw [sum_f2]
      simp only [evalKey, keyShift, Prod.fst_add, Prod.snd_add, Pi.add_apply, zero_mul, one_mul,
        zero_smul, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [← add_assoc, ZModModule.add_self, zero_add]
    _ = g ν * db i := by
      rw [Fin.sum_univ_two]
      simp only [ite_true,
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), add_zero]
      rw [← mul_add, add_comm (dotProduct (sel i) (answer db ρ.1)), hshift]
    _ = _ := by
      by_cases h : z = i
      · subst z
        simp [db, pointFunction]
      · simp [db, pointFunction, h, Ne.symm h]

/-- The common two-server selector can be masked independently for each point-value coordinate. -/
theorem exists_four_dpf {n Q A : ℕ} (hn : 1 ≤ n) (ℓ : ℕ)
    (answer : Bits n → Bits Q → Bits A) (δ : Fin n → Bits Q) (sel : Fin n → Bits A)
    (hshift : ∀ db Y i, dotProduct (sel i) (answer db (Y + δ i)) +
      dotProduct (sel i) (answer db Y) = db i) :
    ∃ D : DPF n 4 (Bits ℓ) hn (by decide),
      D.Correct ∧ D.PerfectlySecure ∧
      ∀ b i g ω, (D.gen i g ω b).val.length = Q + ℓ * A := by
  classical
  let encode := keyEncoding Q A ℓ
  let len : Fin 4 → ℕ := fun _ => Q + ℓ * A
  let query (i : Fin n) (g : Bits ℓ) (ρ : Seed Q A ℓ) (b : Fin 4) : Bits (len b) :=
    encode (ρ + keyShift δ sel i g (party.symm b))
  let eval (b : Fin 4) (q : Bits (len b)) (z : Fin n) : Bits ℓ :=
    evalKey answer (encode.symm q) z
  refine ⟨dpfOfQueries hn (by decide) len query eval, ?_, ?_, ?_⟩
  · apply dpfOfQueries_correct
    intro i g ρ z
    funext ν
    simp only [eval, query, Equiv.symm_apply_apply, Finset.sum_apply]
    let f (be : Fin 2 × F2) := evalKey answer (ρ + keyShift δ sel i g be) z ν
    change (∑ b : Fin 4, f (party.symm b)) = _
    rw [party.symm.sum_comp f]
    exact sum_evalKey answer δ sel hshift i z g ρ ν
  · apply dpfOfQueries_secure
    intro b i i' g g' q
    let δ₁ := keyShift δ sel i g (party.symm b)
    let δ₂ := keyShift δ sel i' g' (party.symm b)
    apply Finset.card_equiv (Equiv.addRight (δ₁ - δ₂))
    intro ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change encode (ρ + δ₁) = q ↔ encode (ρ + (δ₁ - δ₂) + δ₂) = q
    rw [add_assoc, sub_add_cancel]
  · intro b i g ω
    exact dpfOfQueries_gen_length hn (by decide) len query eval i g ω b

end DesignPIR.Lib.CodeCors.Doubling

