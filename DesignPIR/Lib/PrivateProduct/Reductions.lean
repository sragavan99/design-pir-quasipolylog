import DesignPIR.Lib.PrivateProduct.Uniform

/-! Local input maps for zero padding and the many-party truth-table reduction. -/

namespace DesignPIR.Lib.PrivateProduct

private def mapInputs {Party New : Type} {Input : Party → Type} {Input' : New → Type}
    (e : New ≃ Party) (localInput : (j : Party) → Input' (e.symm j) → Input j)
    (x : (j : New) → Input' j) : (j : Party) → Input j :=
  fun j => localInput j (x (e.symm j))

private abbrev pullback {Party New : Type} [Fintype Party] [Fintype New]
    {Input : Party → Type} {Input' : New → Type} (P : CDSProtocol Input)
    (e : New ≃ Party) (localInput : (j : Party) → Input' (e.symm j) → Input j) :
    CDSProtocol Input' where
  Seed := P.Seed
  len j := P.len (e j)
  send j x := P.send (e j) (localInput (e j) ((e.symm_apply_apply j).symm ▸ x))
  referee x m := P.referee (mapInputs e localInput x) (Equiv.piCongrLeft _ e m)

private theorem pullback_transcript {Party New : Type} [Fintype Party] [Fintype New]
    {Input : Party → Type} {Input' : New → Type} (P : CDSProtocol Input)
    (e : New ≃ Party) (localInput : (j : Party) → Input' (e.symm j) → Input j)
    (x : (j : New) → Input' j) (σ : F2) (s : P.Seed) :
    Equiv.piCongrLeft (fun j => Bits (P.len j)) e ((pullback P e localInput).transcript x σ s) =
      P.transcript (mapInputs e localInput x) σ s := by
  funext j
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [Equiv.piCongrLeft_apply_apply]
  have hx (a b : New) (h : a = b) : h ▸ x a = x b := by
    subst b
    rfl
  change P.send _ (localInput _ ((e.symm_apply_apply j).symm ▸ x j)) σ s =
    P.send _ (localInput _ (x (e.symm (e j)))) σ s
  rw [hx j (e.symm (e j)) (e.symm_apply_apply j).symm]

private theorem pullback_valid {Party New : Type} [Fintype Party] [Fintype New]
    {Input : Party → Type} {Input' : New → Type} (P : CDSProtocol Input)
    (e : New ≃ Party) (localInput : (j : Party) → Input' (e.symm j) → Input j)
    (f : ((j : Party) → Input j) → F2) (f' : ((j : New) → Input' j) → F2)
    (hf : ∀ x, f (mapInputs e localInput x) = f' x) (hc : P.Correct f) (hp : P.Private f) :
    (pullback P e localInput).Correct f' ∧ (pullback P e localInput).Private f' ∧
    (pullback P e localInput).comm = P.comm := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx σ s
    change P.referee (mapInputs e localInput x)
      (Equiv.piCongrLeft _ e ((pullback P e localInput).transcript x σ s)) = σ
    rw [pullback_transcript]
    exact hc _ ((hf x).trans hx) _ _
  · intro x hx m
    obtain ⟨eSeed, hSeed⟩ := exists_equiv_of_uniformFiberProb_eq (hp _ ((hf x).trans hx))
    apply uniformFiberProb_eq_of_equiv eSeed
    intro s
    apply (Equiv.piCongrLeft (fun j => Bits (P.len j)) e).injective
    rw [pullback_transcript, pullback_transcript]
    exact hSeed s
  · unfold CDSProtocol.comm
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private def paddedPart {ℓ w p : ℕ} (hp : 1 ≤ p) (part : Fin ℓ → Fin p) (k : Fin w) :
    Fin p :=
  if h : k.val < ℓ then part ⟨k.val, h⟩ else ⟨0, by omega⟩

private def paddedInput {ℓ w p : ℕ} (hℓ : 1 ≤ ℓ) (hp : 1 ≤ p) (h : ℓ ≤ w)
    (part : Fin ℓ → Fin p) :
    (j : Option (Fin p)) → SplitIndexInputs F2 hℓ hp part j →
      SplitIndexInputs F2 (hℓ.trans h) hp (paddedPart hp part) j
  | none => fun db z =>
      if ∀ k : Fin w, ℓ ≤ k.val → z k = 0 then db (fun k => z (Fin.castLE h k)) else 0
  | some j => fun word k =>
      if hk : k.val.val < ℓ then
        word ⟨⟨k.val.val, hk⟩, by simpa [paddedPart, hk] using k.2⟩
      else 0

private theorem paddedInput_predicate {ℓ w p : ℕ} (hℓ : 1 ≤ ℓ) (hp : 1 ≤ p) (h : ℓ ≤ w)
    (part : Fin ℓ → Fin p) (x : (j : Option (Fin p)) → SplitIndexInputs F2 hℓ hp part j) :
    splitIndexPredicate (hℓ.trans h) hp (paddedPart hp part) (fun j => paddedInput hℓ hp h part j (x j)) =
      splitIndexPredicate hℓ hp part x := by
  let i : Fin w → F2 := fun k =>
    paddedInput hℓ hp h part (some (paddedPart hp part k)) (x (some (paddedPart hp part k))) ⟨k, rfl⟩
  have hz (k : Fin w) (hk : ℓ ≤ k.val) : i k = 0 := by
    simp [i, paddedInput, hk.not_gt]
  change (if ∀ k : Fin w, ℓ ≤ k.val → i k = 0 then x none (fun k => i (Fin.castLE h k)) else 0) =
    splitIndexPredicate hℓ hp part x
  rw [ite_eq_left hz]
  change x none (fun k => i (Fin.castLE h k)) = x none (fun k => x (some (part k)) ⟨k, rfl⟩)
  apply congrArg (x none)
  funext k
  have hlocal (j : Fin p) (hj : part k = j) :
      x (some j) ⟨k, hj⟩ = x (some (part k)) ⟨k, rfl⟩ := by
    subst j
    rfl
  simp [i, paddedInput, paddedPart, k.is_lt]
  apply hlocal

/-- Extra zero positions may all be assigned to the first holder. -/
theorem exists_padded_protocol {ℓ w p : ℕ} (hℓ : 1 ≤ ℓ) (hp : 1 ≤ p) (h : ℓ ≤ w)
    (part : Fin ℓ → Fin p) (B : ℕ)
    (compile : ∀ part' : Fin w → Fin p, ∃ P : SplitIndexCDS F2 (hℓ.trans h) hp part',
      P.Correct (splitIndexPredicate (hℓ.trans h) hp part') ∧
      P.Private (splitIndexPredicate (hℓ.trans h) hp part') ∧ P.comm ≤ B) :
    ∃ P : SplitIndexCDS F2 hℓ hp part, P.Correct (splitIndexPredicate hℓ hp part) ∧
      P.Private (splitIndexPredicate hℓ hp part) ∧ P.comm ≤ B := by
  obtain ⟨P, hc, hP, hB⟩ := compile (paddedPart hp part)
  let e : Option (Fin p) ≃ Option (Fin p) := Equiv.refl _
  obtain ⟨hc', hP', hB'⟩ := pullback_valid P e (paddedInput hℓ hp h part)
    _ _ (paddedInput_predicate hℓ hp h part) hc hP
  exact ⟨pullback P e (paddedInput hℓ hp h part), hc', hP', hB'.le.trans hB⟩

private def blockPart {p v : ℕ} (k : Fin (p * v)) : Fin p :=
  (finProdFinEquiv.symm k).1

private def truthTableInput {p v : ℕ} (hp : 1 ≤ p) (hℓ : 1 ≤ p * v)
    (f : (Fin (p + 1) → Bits v) → F2) :
    (j : Option (Fin p)) → Bits v → SplitIndexInputs F2 hℓ hp blockPart j
  | none => fun alice word =>
      f (Fin.cons alice fun j k => word (finProdFinEquiv (j, k)))
  | some _ => fun word k => word (finProdFinEquiv.symm k.1).2

private theorem truthTable_predicate {p v : ℕ} (hp : 1 ≤ p) (hℓ : 1 ≤ p * v)
    (f : (Fin (p + 1) → Bits v) → F2) (x : Fin (p + 1) → Bits v) :
    splitIndexPredicate hℓ hp blockPart
      (mapInputs (finSuccEquiv p) (truthTableInput hp hℓ f) x) = f x := by
  change f (Fin.cons (x 0) (fun j k =>
    x ((finSuccEquiv p).symm (some (blockPart (finProdFinEquiv (j, k)))))
      (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2)) = f x
  congr 1
  funext j
  induction j using Fin.cases with
  | zero => rfl
  | succ j =>
      funext k
      simp [blockPart, finSuccEquiv]

/-- Party zero acts as Alice and the other parties each hold one index block. -/
theorem exists_truth_table_protocol {p v : ℕ} (hp : 1 ≤ p) (hℓ : 1 ≤ p * v)
    (f : (Fin (p + 1) → Bits v) → F2) (B : ℝ)
    (compile : ∀ part : Fin (p * v) → Fin p, ∃ P : SplitIndexCDS F2 hℓ hp part,
      P.Correct (splitIndexPredicate hℓ hp part) ∧ P.Private (splitIndexPredicate hℓ hp part) ∧
      (P.comm : ℝ) ≤ B) :
    ∃ P : CDSProtocol (fun _ : Fin (p + 1) => Bits v),
      P.Correct f ∧ P.Private f ∧ (P.comm : ℝ) ≤ B := by
  obtain ⟨P, hc, hP, hB⟩ := compile blockPart
  obtain ⟨hc', hP', hB'⟩ := pullback_valid (Input' := fun _ : Fin (p + 1) => Bits v) P (finSuccEquiv p) (truthTableInput hp hℓ f)
    _ _ (truthTable_predicate hp hℓ f) hc hP
  exact ⟨pullback (Input' := fun _ : Fin (p + 1) => Bits v) P (finSuccEquiv p) (truthTableInput hp hℓ f), hc', hP', by rwa [hB']⟩

end DesignPIR.Lib.PrivateProduct
