import DesignPIR.Defs.DesignsMore
import DesignPIR.Lib.PrivateProduct.Uniform

/-! The two-party conditional disclosure protocol of a design. -/

namespace DesignPIR.Lib.CdsIndex

open Finset

variable {w : ℕ} {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
variable {U A : Finset (Finset (Fin w))}

private abbrev Tables (Alphabet : Type) (D : Finset (Finset (Fin w))) :=
  TableCoordinate Alphabet D → F2

private abbrev MessageLength (Alphabet : Type) [Fintype Alphabet]
    (U A : Finset (Finset (Fin w))) : Option (Fin 1) → ℕ
  | none => cost (Fintype.card Alphabet) A
  | some _ => cost (Fintype.card Alphabet) U + 1

omit [DecidableEq Alphabet] in
private theorem card_tableCoordinate (D : Finset (Finset (Fin w))) :
    Fintype.card (TableCoordinate Alphabet D) = cost (Fintype.card Alphabet) D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  exact Finset.sum_attach D (fun d => Fintype.card Alphabet ^ d.card)

private noncomputable def tableEquiv (D : Finset (Finset (Fin w))) :
    Tables Alphabet D ≃ Bits (cost (Fintype.card Alphabet) D) :=
  Equiv.arrowCongr (Fintype.equivFinOfCardEq (card_tableCoordinate D)) (Equiv.refl F2)

private def holderWord {j : Fin 1} (input : {_k : Fin w // (0 : Fin 1) = j} → Alphabet) :
    Fin w → Alphabet :=
  fun k => input ⟨k, Subsingleton.elim _ _⟩

private noncomputable def protocol (hw : 1 ≤ w) (F : MLPoly (Fin w))
    (U A : Finset (Finset (Fin w))) :
    SplitIndexCDS Alphabet hw le_rfl (fun _ => 0) where
  Seed := Tables Alphabet U × Tables Alphabet A
  len := MessageLength Alphabet U A
  send
    | none, db, _, (Y, r) => tableEquiv A (designAnswer F db Y + r)
    | some _, input, σ, (Y, r) =>
      let τ := pointSelectors (holderWord input)
      Fin.snoc (tableEquiv U (Y + σ • selectorVector τ)) (dotProduct r (selectorVector τ))
  referee x m :=
    let τ := pointSelectors (holderWord (x (some 0)))
    let Y' := (tableEquiv U).symm (Fin.init (m (some 0)))
    dotProduct ((tableEquiv A).symm (m none) + designAnswer F (x none) Y') (selectorVector τ) +
      m (some 0) (Fin.last _)

private theorem unmask {κ : Type} [Fintype κ] (a b r s : κ → F2) :
    dotProduct ((a + r) + b) s + dotProduct r s = dotProduct (b + a) s := by
  rw [← add_dotProduct, show a + r + b + r = (b + a) + (r + r) by abel,
    ZModModule.add_self, add_zero]

private theorem protocol_correct (hw : 1 ≤ w) (F : MLPoly (Fin w))
    (hshift : ∀ (db : (Fin w → Alphabet) → F2) (Y : Tables Alphabet U) (σ : F2)
      (i : Fin w → Alphabet),
      dotProduct (designAnswer (A := A) F db (Y + σ • selectorVector (pointSelectors i)) +
        designAnswer F db Y) (selectorVector (pointSelectors i)) = σ * db i) :
    (protocol (Alphabet := Alphabet) hw F U A).Correct (splitIndexPredicate hw le_rfl _) := by
  intro x hx σ (ρ : Tables Alphabet U × Tables Alphabet A)
  rcases ρ with ⟨Y, r⟩
  change x none (holderWord (x (some 0))) = 1 at hx
  simp only [CDSProtocol.transcript, protocol, Equiv.symm_apply_apply, Fin.init_snoc, Fin.snoc_last]
  rw [unmask, hshift, hx, mul_one]

private theorem protocol_private (hw : 1 ≤ w) (F : MLPoly (Fin w))
    (hshift : ∀ (db : (Fin w → Alphabet) → F2) (Y : Tables Alphabet U) (σ : F2)
      (i : Fin w → Alphabet),
      dotProduct (designAnswer (A := A) F db (Y + σ • selectorVector (pointSelectors i)) +
        designAnswer F db Y) (selectorVector (pointSelectors i)) = σ * db i) :
    (protocol (Alphabet := Alphabet) hw F U A).Private (splitIndexPredicate hw le_rfl _) := by
  let P := protocol (Alphabet := Alphabet) hw F U A
  intro x hx m
  let i := holderWord (x (some 0))
  let δ := selectorVector (S := U) (pointSelectors i)
  let sel := selectorVector (S := A) (pointSelectors i)
  let ans (Y : Tables Alphabet U) : Tables Alphabet A := designAnswer F (x none) Y
  change x none i = 0 at hx
  let e (σ : F2) : P.Seed ≃ P.Seed :=
    (Equiv.prodCongrRight fun Y => Equiv.addLeft (ans Y)).trans
      (Equiv.prodCongr (Equiv.addRight (σ • δ)) (Equiv.refl _))
  let simulate (ρ : P.Seed) : (j : Option (Fin 1)) → Bits (P.len j)
    | none => tableEquiv A ρ.2
    | some _ => Fin.snoc (tableEquiv U ρ.1) (dotProduct (ρ.2 + ans ρ.1) sel)
  have hsim (σ : F2) (ρ : P.Seed) : P.transcript x σ ρ = simulate (e σ ρ) := by
    have he : e σ ρ = (ρ.1 + σ • δ, ans ρ.1 + ρ.2) := rfl
    rw [he]
    funext j
    cases j with
    | none => rfl
    | some j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change @Fin.snoc _ (fun _ => F2) (tableEquiv U (ρ.1 + σ • δ)) (dotProduct ρ.2 sel) =
        @Fin.snoc _ (fun _ => F2) (tableEquiv U (ρ.1 + σ • δ))
          (dotProduct ((ans ρ.1 + ρ.2) + ans (ρ.1 + σ • δ)) sel)
      have hmask := unmask (ans ρ.1) (ans (ρ.1 + σ • δ)) ρ.2 sel
      have hzero : dotProduct (ans (ρ.1 + σ • δ) + ans ρ.1) sel = 0 := by
        simpa only [hx, mul_zero] using hshift (x none) ρ.1 σ i
      rw [hzero, add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hmask
      rw [hmask]
  exact (Lib.PrivateProduct.uniformFiberProb_eq_of_equiv (e 0) (hsim 0) m).trans
    (Lib.PrivateProduct.uniformFiberProb_eq_of_equiv (e 1) (hsim 1) m).symm

/-- The masked design answer and the shifted query give the paper's two-party protocol. -/
theorem exists_protocol (hw : 1 ≤ w) (F : MLPoly (Fin w))
    (hshift : ∀ (db : (Fin w → Alphabet) → F2) (Y : Tables Alphabet U) (σ : F2)
      (i : Fin w → Alphabet),
      dotProduct (designAnswer (A := A) F db (Y + σ • selectorVector (pointSelectors i)) +
        designAnswer F db Y) (selectorVector (pointSelectors i)) = σ * db i) :
    ∃ P : SplitIndexCDS Alphabet hw le_rfl (fun _ => 0),
      P.Correct (splitIndexPredicate hw le_rfl _) ∧ P.Private (splitIndexPredicate hw le_rfl _) ∧
      P.len none = cost (Fintype.card Alphabet) A ∧
      P.len (some 0) = cost (Fintype.card Alphabet) U + 1 :=
  ⟨protocol hw F U A, protocol_correct hw F hshift, protocol_private hw F hshift, rfl, rfl⟩

end DesignPIR.Lib.CdsIndex
