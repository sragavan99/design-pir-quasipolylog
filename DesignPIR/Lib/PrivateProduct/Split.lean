import DesignPIR.Lib.PrivateProduct.Uniform
import DesignPIR.Lib.Tasks.Shift

/-! Split-index disclosure from the point-selector shift identity. -/

namespace DesignPIR.Lib.PrivateProduct

open Finset

variable {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
variable {w p : ℕ} {U A : Finset (Finset (Fin w))}

private abbrev Query (Alphabet : Type) (U : Finset (Finset (Fin w))) :=
  TableCoordinate Alphabet U → F2

private abbrev Answer (Alphabet : Type) (A : Finset (Finset (Fin w))) :=
  TableCoordinate Alphabet A → F2

private abbrev Coord (Alphabet : Type) (U A : Finset (Finset (Fin w))) :=
  TableCoordinate Alphabet U ⊕ TableCoordinate Alphabet A

private abbrev Common (Alphabet : Type) [Fintype Alphabet] (U A : Finset (Finset (Fin w))) :=
  (Query Alphabet U × Answer Alphabet A) × zeroSum (TableCoordinate Alphabet A) F2

private abbrev SplitSeed (G : PrivateProductProtocol p) (Alphabet : Type) [Fintype Alphabet]
    (U A : Finset (Finset (Fin w))) :=
  Common Alphabet U A × (Coord Alphabet U A → G.Seed)

private abbrev SplitInput (Alphabet : Type) [Fintype Alphabet] {w p : ℕ}
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) :=
  (j : Option (Fin p)) → SplitIndexInputs Alphabet hw hp part j

private def assemble {hw : 1 ≤ w} {hp : 1 ≤ p} {part : Fin w → Fin p}
    (x : SplitInput Alphabet hw hp part) : Fin w → Alphabet :=
  fun k => x (some (part k)) ⟨k, rfl⟩

/-- An empty part contributes the unit to the selector product. -/
private def localShare (part : Fin w → Fin p) (j : Fin p)
    (word : {k : Fin w // part k = j} → Alphabet) {D : Finset (Finset (Fin w))}
    (c : TableCoordinate Alphabet D) : F2 :=
  ∏ k : (c.1 : Finset (Fin w)),
    if h : part k = j then (if c.2 k = word ⟨k, h⟩ then 1 else 0) else 1

private theorem prod_localShare {hw : 1 ≤ w} {hp : 1 ≤ p} {part : Fin w → Fin p}
    (x : SplitInput Alphabet hw hp part) {D : Finset (Finset (Fin w))}
    (c : TableCoordinate Alphabet D) :
    (∏ j, localShare part j (x (some j)) c) =
      selectorVector (pointSelectors (assemble x)) c := by
  unfold localShare selectorVector
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.prod_eq_single (part k)]
  · simp [pointSelectors, assemble]; rfl
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private def runBit (part : Fin w → Fin p) (j : Fin p)
    (word : {k : Fin w // part k = j} → Alphabet) (c : Coord Alphabet U A) : F2 :=
  c.elim (localShare part j word) (localShare part j word)

private def multiplier (s : Common Alphabet U A) (σ : F2) (c : Coord Alphabet U A) : F2 :=
  c.elim (fun _ => σ) s.1.2

private def summand (s : Common Alphabet U A) (c : Coord Alphabet U A) : F2 :=
  c.elim s.1.1 s.2.1

private def out {hw : 1 ≤ w} {hp : 1 ≤ p} {part : Fin w → Fin p}
    (x : SplitInput Alphabet hw hp part) (s : Common Alphabet U A)
    (σ : F2) (c : Coord Alphabet U A) : F2 :=
  PrivateProductProtocol.output (fun j => runBit part j (x (some j)) c)
    (multiplier s σ c) (summand s c)

private theorem out_inl {hw : 1 ≤ w} {hp : 1 ≤ p} {part : Fin w → Fin p}
    (x : SplitInput Alphabet hw hp part) (s : Common Alphabet U A) (σ : F2)
    (c : TableCoordinate Alphabet U) :
    out x s σ (.inl c) = (s.1.1 + σ • selectorVector (S := U) (pointSelectors (assemble x)) : Query Alphabet U) c := by
  simp [out, PrivateProductProtocol.output, multiplier, summand, runBit,
    prod_localShare x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem out_inr {hw : 1 ≤ w} {hp : 1 ≤ p} {part : Fin w → Fin p}
    (x : SplitInput Alphabet hw hp part) (s : Common Alphabet U A) (σ : F2)
    (c : TableCoordinate Alphabet A) :
    out x s σ (.inr c) = s.2.1 c + s.1.2 c * selectorVector (pointSelectors (assemble x)) c := by
  simp [out, PrivateProductProtocol.output, multiplier, summand, runBit, prod_localShare x]

omit [DecidableEq Alphabet] in
private theorem card_tableCoordinate (D : Finset (Finset (Fin w))) :
    Fintype.card (TableCoordinate Alphabet D) = cost (Fintype.card Alphabet) D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  exact Finset.sum_attach D (fun d => Fintype.card Alphabet ^ d.card)

private noncomputable def bitsEquiv (κ : Type) [Fintype κ] :
    (κ → F2) ≃ Bits (Fintype.card κ) :=
  Equiv.arrowCongr (Fintype.equivFin κ) (Equiv.refl F2)

private noncomputable def holderEquiv (Alphabet : Type) [Fintype Alphabet]
    (U A : Finset (Finset (Fin w))) (n : ℕ) :
    (Coord Alphabet U A → Bits n) ≃ Bits (Fintype.card (Coord Alphabet U A) * n) :=
  (Equiv.curry (Coord Alphabet U A) (Fin n) F2).symm.trans
    (Equiv.arrowCongr
      ((Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)).trans finProdFinEquiv)
      (Equiv.refl F2))

private noncomputable def splitProtocol (G : PrivateProductProtocol p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) (F : MLPoly (Fin w))
    (U A : Finset (Finset (Fin w))) : SplitIndexCDS Alphabet hw hp part where
  Seed := SplitSeed G Alphabet U A
  seedFintype := Fintype.ofFinite _
  len
    | none => Fintype.card (TableCoordinate Alphabet A)
    | some j => Fintype.card (Coord Alphabet U A) * G.len j
  send
    | none => fun db _ ρ =>
        bitsEquiv _ (designAnswer F db ρ.1.1.1 + ρ.1.1.2)
    | some j => fun word σ ρ =>
        holderEquiv Alphabet U A (G.len j) fun c =>
          G.send j (runBit part j word c) (multiplier ρ.1 σ c) (summand ρ.1 c) (ρ.2 c)
  referee x m :=
    let runs c := G.referee fun j => (holderEquiv Alphabet U A (G.len j)).symm (m (some j)) c
    let y := fun c => runs (.inl c)
    let a := (bitsEquiv _).symm (m none)
    dotProduct (a + designAnswer F (x none) y) (selectorVector (pointSelectors (assemble x))) +
      ∑ c : TableCoordinate Alphabet A, runs (.inr c)

private theorem pointShift (F : MLPoly (Fin w)) (hF : IsDesign F)
    (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A)
    (db : (Fin w → Alphabet) → F2) (y : Query Alphabet U) (σ : F2)
    (i : Fin w → Alphabet) :
    dotProduct (designAnswer (A := A) F db (y + σ • selectorVector (S := U) (pointSelectors i)) +
      designAnswer (A := A) F db y) (selectorVector (pointSelectors i)) = σ * db i := by
  rw [Lib.Tasks.shift_identity F hF hU hA db y σ]
  simp only [Lib.Tasks.prod_pointSelectors, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem splitProtocol_correct (G : PrivateProductProtocol p) (hG : G.Correct)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) (F : MLPoly (Fin w))
    (hF : IsDesign F) (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A) :
    (splitProtocol (Alphabet := Alphabet) G hw hp part F U A).Correct
      (splitIndexPredicate hw hp part) := by
  let P := splitProtocol (Alphabet := Alphabet) G hw hp part F U A
  intro x hx σ (ρ : SplitSeed G Alphabet U A)
  let runs c := G.referee fun j => (holderEquiv Alphabet U A (G.len j)).symm
    (P.transcript x σ ρ (some j)) c
  have hruns (c : Coord Alphabet U A) : runs c = out x ρ.1 σ c := by
    unfold runs
    have htuple : (fun j => (holderEquiv Alphabet U A (G.len j)).symm
        (P.transcript x σ ρ (some j)) c) =
        G.transcript (fun j => runBit part j (x (some j)) c)
          (multiplier ρ.1 σ c) (summand ρ.1 c) (ρ.2 c) := by
      funext j
      change (holderEquiv Alphabet U A (G.len j)).symm
        (holderEquiv Alphabet U A (G.len j) (fun d =>
          G.send j (runBit part j (x (some j)) d) (multiplier ρ.1 σ d)
            (summand ρ.1 d) (ρ.2 d))) c = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [htuple]
    exact hG _ _ _ _
  let sel := selectorVector (S := A) (pointSelectors (assemble x))
  let y := ρ.1.1.1 + σ • selectorVector (S := U) (pointSelectors (assemble x))
  let r := ρ.1.1.2
  have hy : (fun c => runs (.inl c)) = y := by
    funext c
    rw [hruns, out_inl]
  have hη : (∑ c, ρ.1.2.1 c) = 0 := ρ.1.2.2
  have hs : (∑ c : TableCoordinate Alphabet A, runs (.inr c)) = dotProduct r sel := by
    simp_rw [hruns, out_inr, Finset.sum_add_distrib, hη, zero_add]
    rfl
  have ha : (bitsEquiv _).symm (P.transcript x σ ρ none) =
      designAnswer (A := A) F (x none) ρ.1.1.1 + r :=
    Equiv.symm_apply_apply _ _
  change dotProduct ((bitsEquiv _).symm (P.transcript x σ ρ none) +
      designAnswer (A := A) F (x none) (fun c => runs (.inl c))) sel +
      (∑ c : TableCoordinate Alphabet A, runs (.inr c)) = σ
  rw [ha, hy, hs]
  rw [show (designAnswer (A := A) F (x none) ρ.1.1.1 + r) + designAnswer F (x none) y =
      (designAnswer F (x none) y + designAnswer F (x none) ρ.1.1.1) + r by abel,
    add_dotProduct, add_assoc, ZModModule.add_self, add_zero]
  change x none (assemble x) = 1 at hx
  rw [pointShift F hF hU hA (x none) ρ.1.1.1 σ (assemble x), hx, mul_one]

private theorem splitProtocol_private (G : PrivateProductProtocol p) (hG : G.Private)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) (F : MLPoly (Fin w))
    (hF : IsDesign F) (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A) :
    (splitProtocol (Alphabet := Alphabet) G hw hp part F U A).Private
      (splitIndexPredicate hw hp part) := by
  classical
  let P := splitProtocol (Alphabet := Alphabet) G hw hp part F U A
  intro x hx m
  change x none (assemble x) = 0 at hx
  let i := assemble x
  let delta := selectorVector (S := U) (pointSelectors i)
  let sel := selectorVector (S := A) (pointSelectors i)
  let ans (y : Query Alphabet U) : Answer Alphabet A := designAnswer F (x none) y
  let diffAns (y : Query Alphabet U) : Answer Alphabet A := ans (y + delta) + ans y
  have hdiff (y : Query Alphabet U) : dotProduct (diffAns y) sel = 0 := by
    simpa [diffAns, ans, delta, sel, i, hx] using
      pointShift F hF hU hA (x none) y 1 i
  let t (b : Query Alphabet U × Answer Alphabet A) : Answer Alphabet A :=
    fun c => b.2 c * sel c
  let eBase : Query Alphabet U × Answer Alphabet A ≃ Query Alphabet U × Answer Alphabet A :=
    (Equiv.prodCongrRight fun y => Equiv.addRight (diffAns y)).trans
      (Equiv.prodCongr (Equiv.addRight delta) (Equiv.refl _))
  have hBase (b : Query Alphabet U × Answer Alphabet A) :
      eBase b = (b.1 + delta, b.2 + diffAns b.1) := rfl
  have hsum (b : Query Alphabet U × Answer Alphabet A) :
      ∑ c, t b c = ∑ c, t (eBase b) c := by
    change dotProduct b.2 sel = dotProduct (eBase b).2 sel
    rw [hBase, add_dotProduct, hdiff, add_zero]
  let pad b := compensate (t b) (t (eBase b)) (hsum b)
  let eCommon : Common Alphabet U A ≃ Common Alphabet U A :=
    (Equiv.prodCongrRight pad).trans (Equiv.prodCongr eBase (Equiv.refl _))
  have hCommon (s : Common Alphabet U A) :
      eCommon s = (eBase s.1, pad s.1 s.2) := rfl
  have hAlice (s : Common Alphabet U A) :
      ans s.1.1 + s.1.2 = ans (eCommon s).1.1 + (eCommon s).1.2 := by
    rw [hCommon, hBase]
    change ans s.1.1 + s.1.2 = ans (s.1.1 + delta) + (s.1.2 + diffAns s.1.1)
    rw [show ans (s.1.1 + delta) + (s.1.2 + diffAns s.1.1) =
      (ans s.1.1 + s.1.2) + (ans (s.1.1 + delta) + ans (s.1.1 + delta)) by
        dsimp only [diffAns]
        abel, ZModModule.add_self, add_zero]
  have hOut (s : Common Alphabet U A) (c : Coord Alphabet U A) :
      out x s 0 c = out x (eCommon s) 1 c := by
    cases c with
    | inl c =>
        rw [out_inl, out_inl, zero_smul, one_smul, add_zero, hCommon, hBase]
        change s.1.1 c = ((s.1.1 + delta) + delta) c
        rw [add_assoc, ZModModule.add_self, add_zero]
    | inr c =>
        rw [out_inr, out_inr, hCommon]
        change s.2.1 c + t s.1 c = (pad s.1 s.2).1 c + t (eBase s.1) c
        calc
          _ = t s.1 c + s.2.1 c := add_comm _ _
          _ = t (eBase s.1) c + (pad s.1 s.2).1 c :=
            (compensate_apply (t s.1) (t (eBase s.1)) (hsum s.1) s.2 c).symm
          _ = _ := add_comm _ _
  obtain ⟨simulate, hsim⟩ := hG
  let run (s : Common Alphabet U A) (σ : F2) (c : Coord Alphabet U A) :=
    G.transcript (fun j => runBit part j (x (some j)) c) (multiplier s σ c) (summand s c)
  have hRun (s : Common Alphabet U A) (c : Coord Alphabet U A) :
      ∃ e : G.Seed ≃ G.Seed, ∀ ρ, run s 0 c ρ = run (eCommon s) 1 c (e ρ) := by
    apply exists_equiv_of_uniformFiberProb_eq
    intro v
    calc
      _ = uniformFiberProb (simulate (out x s 0 c)) v := hsim _ _ _ _
      _ = uniformFiberProb (simulate (out x (eCommon s) 1 c)) v := by rw [hOut]
      _ = _ := (hsim _ _ _ _).symm
  let eRun (s : Common Alphabet U A) (c : Coord Alphabet U A) :=
    Classical.choose (hRun s c)
  let eSeed : SplitSeed G Alphabet U A ≃ SplitSeed G Alphabet U A :=
    (Equiv.prodCongrRight fun s => Equiv.piCongrRight (eRun s)).trans
      (Equiv.prodCongr eCommon (Equiv.refl _))
  let _ : Fintype (SplitSeed G Alphabet U A) := P.seedFintype
  apply uniformFiberProb_eq_of_equiv eSeed
  intro ρ
  funext j
  cases j with
  | none =>
      exact congrArg (bitsEquiv _) (hAlice ρ.1)
  | some j =>
      apply congrArg (holderEquiv Alphabet U A (G.len j))
      funext c
      exact congrFun (Classical.choose_spec (hRun ρ.1 c) (ρ.2 c)) j

/-- The split-index protocol has one private-product run for every table or answer coordinate. -/
theorem exists_split_protocol (G : PrivateProductProtocol p)
    (hG : G.Correct) (hP : G.Private) (hGc : G.comm ≤ 6 * p ^ 3)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (part : Fin w → Fin p) (F : MLPoly (Fin w))
    (hF : IsDesign F) (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A) :
    let Q := cost (Fintype.card Alphabet) U
    let B := cost (Fintype.card Alphabet) A
    ∃ P : SplitIndexCDS Alphabet hw hp part,
      P.Correct (splitIndexPredicate hw hp part) ∧ P.Private (splitIndexPredicate hw hp part) ∧
      P.len none = B ∧ (∑ j : Fin p, P.len (some j)) = G.comm * (Q + B) ∧
      P.comm ≤ 7 * p ^ 3 * (Q + B) := by
  let P := splitProtocol (Alphabet := Alphabet) G hw hp part F U A
  have hNone : P.len none = cost (Fintype.card Alphabet) A := card_tableCoordinate (Alphabet := Alphabet) A
  have hLen : (∑ j : Fin p, P.len (some j)) =
      G.comm * (cost (Fintype.card Alphabet) U + cost (Fintype.card Alphabet) A) := by
    change (∑ j : Fin p, Fintype.card (Coord Alphabet U A) * G.len j) = _
    rw [Fintype.card_sum, card_tableCoordinate, card_tableCoordinate, ← Finset.mul_sum,
      mul_comm]
    rfl
  refine ⟨P, splitProtocol_correct G hG hw hp part F hF hU hA,
    splitProtocol_private G hP hw hp part F hF hU hA, hNone, hLen, ?_⟩
  unfold CDSProtocol.comm
  rw [Fintype.sum_option, hNone, hLen]
  let B := cost (Fintype.card Alphabet) A
  let Q := cost (Fintype.card Alphabet) U
  change B + G.comm * (Q + B) ≤ _
  calc
    _ ≤ (Q + B) + (6 * p ^ 3) * (Q + B) := by gcongr; omega
    _ = (1 + 6 * p ^ 3) * (Q + B) := by rw [add_mul, one_mul]
    _ ≤ _ := by
      have hp3 : 0 < p ^ 3 := by positivity
      exact Nat.mul_le_mul_right _ (by omega)

end DesignPIR.Lib.PrivateProduct
