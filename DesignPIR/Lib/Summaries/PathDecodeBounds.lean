import DesignPIR.Lib.Summaries.ReadPathGeometry

/-! Polynomial overhead for the bounded preorder path writer. -/

namespace DesignPIR.Lib.Summaries

private theorem readNodeBudget_le (j : ℕ) :
    readNodeBudget j + 40 ≤ 450 * (j + 1) ^ 2 * 2 ^ (j + 2) := by
  let w := lagrangeWidth (j + 1)
  have hw : w + 1 = 2 ^ (j + 2) := by
    unfold w lagrangeWidth
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  have h₁ : 24 * j ≤ 450 * (j + 1) ^ 2 := by nlinarith
  have h₂ := Nat.mul_le_mul_right w h₁
  have h₃ : 14 * (j + 2) + 2 * (j * (14 * (j + 1) + 19)) + 55 +
      (j * (84 * (j + 1) + 82) + 5) + (14 * (5 * j + 12) + 26) + 67 + 40 ≤
      450 * (j + 1) ^ 2 := by nlinarith
  calc
    readNodeBudget j + 40 =
        14 * (j + 2) + 2 * (j * (14 * (j + 1) + 19)) + 55 +
          (j * (84 * (j + 1) + 82) + 5) + (14 * (5 * j + 12) + 26) + 67 + 40 + (24 * j) * w := by
      unfold readNodeBudget w
      ring
    _ ≤ 450 * (j + 1) ^ 2 + 450 * (j + 1) ^ 2 * w := Nat.add_le_add h₃ h₂
    _ = 450 * (j + 1) ^ 2 * 2 ^ (j + 2) := by rw [← hw]; ring

private theorem readPathSubtreeBudget_le (jStar depth : ℕ) :
    readPathSubtreeBudget jStar depth ≤
      (depth + 1) * (450 * (jStar + depth + 1) ^ 2 * 2 ^ (jStar + depth + 1)) := by
  induction depth with
  | zero =>
    have h₁ : 1 ≤ (jStar + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h₂ := Nat.mul_le_mul_left 450 h₁
    have h₃ : 450 * (jStar + 1) ^ 2 ≤ 450 * (jStar + 1) ^ 2 * 2 ^ (jStar + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    simp only [readPathSubtreeBudget, Nat.zero_add, Nat.add_zero, one_mul, Nat.mul_one] at *
    omega
  | succ d ih =>
    let j := jStar + d
    have hp : (j + 1) ^ 2 ≤ (j + 2) ^ 2 := by
      exact Nat.pow_le_pow_left (by omega) 2
    have hdouble :
        2 * ((d + 1) * (450 * (j + 1) ^ 2 * 2 ^ (j + 1))) ≤
          (d + 1) * (450 * (j + 2) ^ 2 * 2 ^ (j + 2)) := by
      rw [pow_succ 2 (j + 1)]
      have h := Nat.mul_le_mul_right ((d + 1) * 450 * 2 ^ (j + 1) * 2) hp
      convert h using 1 <;> ring
    have hnode : readNodeBudget j + 40 ≤ 450 * (j + 2) ^ 2 * 2 ^ (j + 2) :=
      (readNodeBudget_le j).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    have hrec := (Nat.mul_le_mul_left 2 ih).trans hdouble
    change readNodeBudget j + 40 + 2 * readPathSubtreeBudget jStar d ≤
      (d + 2) * (450 * (j + 2) ^ 2 * 2 ^ (j + 2))
    calc
      _ ≤ 450 * (j + 2) ^ 2 * 2 ^ (j + 2) + (d + 1) * (450 * (j + 2) ^ 2 * 2 ^ (j + 2)) :=
        Nat.add_le_add hnode hrec
      _ = _ := by ring

/-- The label decoder is polynomial in the top stage times the top design width.
The proof charges each node using its own stage width. -/
theorem readPathBudget_le (jStar depth : ℕ) :
    readPathBudget jStar depth ≤
      (depth + 2) * (450 * (jStar + depth + 1) ^ 2 * (lagrangeWidth (jStar + depth) + 1)) := by
  let j := jStar + depth
  have hw : lagrangeWidth j + 1 = 2 ^ (j + 1) := by
    unfold lagrangeWidth
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  have hpow : 1 ≤ (j + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hmul := Nat.mul_le_mul_left 450 hpow
  have hwidth : 450 * (j + 1) ^ 2 ≤ 450 * (j + 1) ^ 2 * 2 ^ (j + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hsmall : 16 ≤ 450 * (j + 1) ^ 2 * 2 ^ (j + 1) := by omega
  have h := readPathSubtreeBudget_le jStar depth
  change readPathSubtreeBudget jStar depth + 16 ≤
    (depth + 2) * (450 * (j + 1) ^ 2 * (lagrangeWidth j + 1))
  rw [hw, show depth + 2 = (depth + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add h hsmall

private theorem emitPathGeometryBudget_le (jStar depth : ℕ) :
    emitPathGeometryBudget jStar depth + 9 ≤
      90 * (depth + 1) * (lagrangeWidth (jStar + depth) + 1) := by
  let w := lagrangeWidth jStar
  have hterm : 48 + 5 * w + depth * (58 + 8 * w) ≤ 90 * (depth + 1) * (w + 1) := by
    have h₀ : 0 ≤ depth * w := Nat.zero_le _
    nlinarith
  have hbase : 24 ≤ 2 ^ depth * 24 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [← emitPathGeometryWords_eq, emitPathGeometryWords, emitPathGeometryBudget]
  change 15 + 2 ^ depth * (24 + 5 * w + depth * (58 + 8 * w)) + 9 ≤
    90 * (depth + 1) * (2 ^ depth + 2 ^ depth * w)
  calc
    _ ≤ 2 ^ depth * 24 + 2 ^ depth * (24 + 5 * w + depth * (58 + 8 * w)) := by omega
    _ = 2 ^ depth * (48 + 5 * w + depth * (58 + 8 * w)) := by ring
    _ ≤ 2 ^ depth * (90 * (depth + 1) * (w + 1)) := Nat.mul_le_mul_left _ hterm
    _ = _ := by ring

/-- Combined packed path decoding and geometry uses a polynomial in the top stage
times the top design width. -/
theorem readPathGeometryBudget_le (jStar depth : ℕ) :
    readPathGeometryBudget jStar depth ≤
      (depth + 2) * (540 * (jStar + depth + 1) ^ 2 * (lagrangeWidth (jStar + depth) + 1)) := by
  let width := lagrangeWidth (jStar + depth) + 1
  let degreeBound := (jStar + depth + 1) ^ 2
  have hb : 1 ≤ degreeBound := Nat.one_le_pow _ _ (by omega)
  have h₁ : 90 * (depth + 1) * width ≤ 90 * (depth + 2) * width :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h₂ : 90 * (depth + 2) * width ≤ (depth + 2) * (90 * degreeBound * width) := by
    have h := Nat.mul_le_mul_left ((depth + 2) * (90 * width)) hb
    convert h using 1 <;> ring
  have hgeom := (emitPathGeometryBudget_le jStar depth).trans (h₁.trans h₂)
  unfold readPathGeometryBudget
  rw [Nat.add_assoc]
  calc
    _ ≤ (depth + 2) * (450 * degreeBound * width) + (depth + 2) * (90 * degreeBound * width) :=
      Nat.add_le_add (readPathBudget_le jStar depth) hgeom
    _ = _ := by dsimp [degreeBound, width]; ring

end DesignPIR.Lib.Summaries
