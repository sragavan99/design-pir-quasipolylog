import DesignPIR.Defs.BlockSummary

/-! # Numerical encodings for the tables of the Lagrange tower -/

namespace DesignPIR.Lib.TwoBuild

open Finset

/-- Read a tuple of digits as a number, starting with the least significant digit. -/
def radixCode (q : ℕ) : (m : ℕ) → (Fin m → Fin q) ≃ Fin (q ^ m)
  | 0 => (Equiv.ofUnique (Fin 0 → Fin q) (Fin 1)).trans (finCongr (pow_zero q).symm)
  | m + 1 =>
    (Fin.consEquiv (fun _ : Fin (m + 1) => Fin q)).symm.trans
      ((Equiv.prodComm _ _).trans
        ((Equiv.prodCongr (radixCode q m) (Equiv.refl _)).trans
          (finProdFinEquiv.trans (finCongr (pow_succ q m).symm))))

/-- The code is the weighted sum of the digits. -/
theorem radixCode_val (q m : ℕ) (x : Fin m → Fin q) :
    (radixCode q m x).val = ∑ i : Fin m, (x i).val * q ^ (i : ℕ) := by
  induction m with
  | zero =>
    have h : (radixCode q 0 x).val < 1 := by
      simpa only [pow_zero] using (radixCode q 0 x).isLt
    simp only [univ_eq_empty, sum_empty]
    omega
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    change (x 0).val + q * (radixCode q m (fun i => x i.succ)).val = _
    rw [ih, mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ac_rfl

/-- The binary alphabet in its numerical order. -/
def binaryLetter : F2 ≃ Fin 2 where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : F2)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

theorem binaryLetter_val (x : F2) : (binaryLetter x).val = x.val := rfl

/-- The binary number of a fixed-length string, with the first bit least significant. -/
def bitCode {m : ℕ} : Bits m ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl _) binaryLetter).trans (radixCode 2 m)

theorem bitCode_val {m : ℕ} (x : Bits m) :
    (bitCode x).val = ∑ i : Fin m, (x i).val * 2 ^ (i : ℕ) := by
  change (radixCode 2 m (fun i => binaryLetter (x i))).val = _
  simp only [radixCode_val, binaryLetter_val]

/-- The numerical code of a word on a set of positions, in increasing position order. -/
def wordCode {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet)) (s : Finset (Fin w)) :
    (s → Alphabet) ≃ Fin (Fintype.card Alphabet ^ s.card) :=
  (Equiv.arrowCongr (s.orderIsoOfFin rfl).toEquiv.symm letterCode).trans
    (radixCode (Fintype.card Alphabet) s.card)

theorem wordCode_val {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet)) (s : Finset (Fin w))
    (x : s → Alphabet) :
    (wordCode letterCode s x).val = ∑ i : Fin s.card,
      (letterCode (x (s.orderIsoOfFin rfl i))).val * Fintype.card Alphabet ^ (i : ℕ) := by
  change (radixCode _ _ (fun i => letterCode (x (((s.orderIsoOfFin rfl).toEquiv).symm.symm i)))).val = _
  rw [radixCode_val]
  rfl

/-- The ordering key compares size, then position set in colex order, then word number. -/
def tableKey {Alphabet : Type} [Fintype Alphabet] {w : ℕ} {U : Finset (Finset (Fin w))}
    (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet)) (c : TableCoordinate Alphabet U) :
    Lex (ℕ × Lex (Colex (Finset (Fin w)) × ℕ)) :=
  toLex (c.1.val.card, toLex (toColex c.1.val, (wordCode letterCode c.1.val c.2).val))

private theorem tableKey_injective {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet)) :
    Function.Injective (tableKey (U := U) letterCode) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ h
  have hsets : u = v := Subtype.ext (toColex.injective
    (congrArg (fun z => (ofLex (ofLex z).2).1) h))
  subst v
  have hwords : x = y := (wordCode letterCode u.val).injective (Fin.ext
    (congrArg (fun z => (ofLex (ofLex z).2).2) h))
  subst y
  rfl

private def equivUniv (α : Type) [Fintype α] : α ≃ (univ : Finset α) where
  toFun x := ⟨x, mem_univ x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- The order of the table bits is the order of their size/colex/word keys. -/
noncomputable def tableCoord {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    (U : Finset (Finset (Fin w))) (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet)) :
    TableCoordinate Alphabet U ≃ Fin (Fintype.card (TableCoordinate Alphabet U)) := by
  classical
  let e : TableCoordinate Alphabet U ↪ Lex (ℕ × Lex (Colex (Finset (Fin w)) × ℕ)) :=
    ⟨tableKey letterCode, tableKey_injective (U := U) letterCode⟩
  let s := (univ : Finset (TableCoordinate Alphabet U)).map e
  have h : s.card = Fintype.card (TableCoordinate Alphabet U) := by simp [s]
  exact (equivUniv _).trans ((Finset.equivMap e univ).trans (s.orderIsoOfFin h).toEquiv.symm)

/-- Comparison between two table positions is comparison of their numerical ordering keys. -/
theorem tableCoord_lt_tableCoord_iff {Alphabet : Type} [Fintype Alphabet] {w : ℕ}
    {U : Finset (Finset (Fin w))} (letterCode : Alphabet ≃ Fin (Fintype.card Alphabet))
    (x y : TableCoordinate Alphabet U) :
    tableCoord U letterCode x < tableCoord U letterCode y ↔ tableKey letterCode x < tableKey letterCode y := by
  classical
  let e : TableCoordinate Alphabet U ↪ Lex (ℕ × Lex (Colex (Finset (Fin w)) × ℕ)) :=
    ⟨tableKey letterCode, tableKey_injective (U := U) letterCode⟩
  let s := (univ : Finset (TableCoordinate Alphabet U)).map e
  have h : s.card = Fintype.card (TableCoordinate Alphabet U) := by simp [s]
  let ix : s := (Finset.equivMap e univ) ((equivUniv _) x)
  let iy : s := (Finset.equivMap e univ) ((equivUniv _) y)
  change (s.orderIsoOfFin h).symm ix < (s.orderIsoOfFin h).symm iy ↔ ix < iy
  exact (s.orderIsoOfFin h).symm.lt_iff_lt

end DesignPIR.Lib.TwoBuild
