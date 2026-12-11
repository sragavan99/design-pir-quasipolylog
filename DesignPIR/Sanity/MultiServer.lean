import DesignPIR.Defs.MultiServer

/-! # Sanity checks for table recursion and XOR reconstruction (“More servers”) -/

namespace DesignPIR.Sanity

open Finset

/-- `𝒫₁` on two positions includes the empty set. -/
example : Nonempty (BoundedSubset 2 1) := ⟨⟨∅, by simp⟩⟩

/-- The two-element subset is outside `𝒫₁`. -/
example : ¬ ∃ u : BoundedSubset 2 1, u.val = univ := by
  rintro ⟨u, hu⟩
  have h := u.property
  rw [hu, card_univ, Fintype.card_fin] at h
  omega

/-- The empty monomial is one even at the zero point. -/
example : monomialTable (w := 2) (k := 1) (fun _ => 0) ⟨∅, by simp⟩ = 1 := by
  simp [monomialTable, shift]

example : monomialTable (w := 2) (k := 1) ![1, 0] ⟨{1}, by simp⟩ ≠ 1 := by
  decide

/-- A single variable placed on the second of two positions. -/
private def placeOnSecond : ({0} : Finset (Fin 1)) ↪ Fin 2 :=
  ⟨fun _ => 1, fun p q _ => Subtype.ext (Subsingleton.elim p.val q.val)⟩

example : placedVariables placeOnSecond (fun _ => 0) 0 = 1 := by
  decide

example : placedVariables placeOnSecond (fun _ => 0) 1 ≠ 1 := by
  decide

/-- The entry at the image singleton reads the singleton's original value. -/
example : placedEntries placeOnSecond
    (fun (u : BoundedSubset 1 1) => if u.val = {0} then 1 else 0) {1} = 1 := by
  classical
  have h : (({1} : Finset (Fin 2)).preimage placeOnSecond placeOnSecond.injective.injOn).map
      (Function.Embedding.subtype (· ∈ ({0} : Finset (Fin 1)))) = {0} := by
    ext p
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    refine iff_of_true ?_ (by simp)
    exact mem_map.mpr ⟨⟨0, by simp⟩, mem_preimage.mpr (mem_singleton_self (1 : Fin 2)), rfl⟩
  simp [placedEntries, h]

/-- An out-of-cap index is filled with zero, even in an all-ones table. -/
example : placedEntries (k := 1) placeOnSecond (fun _ => 1) univ ≠ 1 := by
  simp [placedEntries]

/-- The identity placement of each set in `𝒫₁` on one position. -/
private def placeOnSelf (a : BoundedSubset 1 1) : a.val ↪ Fin 1 :=
  Function.Embedding.subtype (· ∈ a.val)

/-- With the constant polynomial `F ≡ 1`, `g_Y` is the sum of the coefficients, here `c_∅ = 1`.
These two checks exercise only the outer sum over `𝒫_{w'}`; `F` reads neither the placed
variables nor the placed entries. -/
example : answerRecursionStep (k := 1) (fun _ _ => 1) placeOnSelf (fun _ => 0)
    (fun a => if a.val = ∅ then 1 else 0) (fun _ => 0) = 1 := by
  decide

example : answerRecursionStep (k := 1) (fun _ _ => 1) placeOnSelf (fun _ => 0)
    (fun _ => 0) (fun _ => 0) ≠ 1 := by
  simp [answerRecursionStep]

/-- Under the identity placement on one position, the placed entry at the full set is `Y_s`. -/
private theorem placedEntries_placeOnSelf_univ (s : BoundedSubset 1 1) (Y : RecursionTable 1 1) :
    placedEntries (placeOnSelf s) Y univ = Y s := by
  classical
  unfold placedEntries
  rw [dite_eq_left (by simp)]
  congr 1
  apply Subtype.ext
  ext p
  obtain rfl : p = 0 := Subsingleton.elim _ _
  simp [placeOnSelf]

/-- Under the identity placement on one position, the placed entry at the empty set is `Y_∅`. -/
private theorem placedEntries_placeOnSelf_empty (s : BoundedSubset 1 1) (Y : RecursionTable 1 1) :
    placedEntries (placeOnSelf s) Y ∅ = Y ⟨∅, by simp⟩ := by
  classical
  unfold placedEntries
  rw [dite_eq_left (by simp)]
  congr 1
  apply Subtype.ext
  simp

/-- The one-step identity `g_Y(x) + g_{Y+μ(x)}(x) = ∑_a c_a x^a` of `lem:one-step-deg` at
`w = w' = k = 1` for the seed design `F = y_[1]`, for every table, coefficient vector and
point. It reads the placed entry at `[1]`, so it fails if `placedEntries` ignored the
preimage (always reading `Y_∅`), or if `monomialTable` were the all-ones table. -/
example (Y c : RecursionTable 1 1) (x : Bits 1) :
    answerRecursionStep (fun _ y => y univ) placeOnSelf Y c x +
      answerRecursionStep (fun _ y => y univ) placeOnSelf (Y + monomialTable x) c x =
      ∑ a, c a * cubeMono a.val x := by
  simp only [answerRecursionStep, placedEntries_placeOnSelf_univ, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, monomialTable, shift, cubeMono]
  rw [mul_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The same identity for the design `F = λ_0 y_∅` on one position, which reads the placed
variables. Here `g_Y(x) = Y_∅ ∑_s c_s λ_s(x)_0`, so the identity fails if `placedVariables`
left `x` unplaced (giving `x_0` rather than `1` for `s = ∅`) or gave positions that no
variable is placed at the value `0` rather than `1`. -/
example (Y c : RecursionTable 1 1) (x : Bits 1) :
    answerRecursionStep (fun l y => l 0 * y ∅) placeOnSelf Y c x +
      answerRecursionStep (fun l y => l 0 * y ∅) placeOnSelf (Y + monomialTable x) c x =
      ∑ a, c a * cubeMono a.val x := by
  simp only [answerRecursionStep, placedEntries_placeOnSelf_empty, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hplace (p : a.val) : placeOnSelf a p = 0 := Subsingleton.elim _ _
  simp only [Pi.add_apply, monomialTable, shift, cubeMono, placedVariables, hplace, ite_true,
    prod_empty, prod_coe_sort]
  rw [mul_add, mul_one, mul_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The double ceiling logarithm implements the least exponent in `thm:s-servers`. -/
example (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {x : ℕ | 1 ≤ x ∧ Real.logb 2 n ≤ (2 : ℝ) ^ x - 1} (binaryRecursionStart n) := by
  have hwidth (x : ℕ) : Nat.clog 2 n + 1 ≤ 2 ^ x ↔ Real.logb 2 n ≤ (2 : ℝ) ^ x - 1 := by
    have hpow : (0 : ℕ) < 2 ^ x := pow_pos (by decide) x
    calc
      Nat.clog 2 n + 1 ≤ 2 ^ x ↔ Nat.clog 2 n ≤ 2 ^ x - 1 := by omega
      _ ↔ Real.logb 2 n ≤ ((2 ^ x - 1 : ℕ) : ℝ) := by
        rw [← Real.natCeil_logb_natCast]
        exact Nat.ceil_le
      _ ↔ Real.logb 2 n ≤ (2 : ℝ) ^ x - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have hpos : 1 ≤ binaryRecursionStart n := by
    have hn' : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    exact Nat.clog_pos (by decide) (by omega)
  refine ⟨⟨hpos, (hwidth _).mp (Nat.le_pow_clog (by decide) _)⟩, ?_⟩
  intro x hx
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr ((hwidth x).mpr hx.2)

example : binaryRecursionStart 8 = 2 := by decide

example : binaryRecursionStart 9 ≠ 2 := by decide

/-- `lem:Eh-designs` uses an integer exponent and permits a negative value. -/
example : (2 : ℝ) ^ ((4 : ℤ) - 5 - 1) = 1 / 4 := by norm_num

example : (23 / 24 : ℚ) ^ 17 < 1 / 2 := by norm_num

/-- A quadratic table accepts pairs. -/
example : (fun y : QuadraticTable 2 => y ⟨univ, by decide⟩) (fun _ => 1) = 1 := rfl

/-- The empty set is outside the quadratic coordinates. -/
example : ¬ (1 ≤ (∅ : Finset (Fin 2)).card ∧ (∅ : Finset (Fin 2)).card ≤ 2) := by decide

/-- On one position the full-set entry gives a one-sided step of cap zero. -/
example : IsOneSidedStep (fun y : QuadraticTable 1 => y ⟨univ, by simp⟩) 0 := by
  classical
  refine ⟨by decide, fun y => ?_⟩
  let δ (x : Bits 1) : QuadraticTable 1 := fun u => shift x u.val
  have h : (fun x : Bits 1 => (y + δ x) ⟨univ, by simp⟩ + shift x univ) =
      fun _ => y ⟨univ, by simp⟩ := by
    funext x
    simp [δ, add_assoc, CharTwo.add_self_eq_zero]
  change cubeDeg (fun x : Bits 1 => (y + δ x) ⟨univ, by simp⟩ + shift x univ) ≤ _
  rw [h]
  unfold cubeDeg
  refine Finset.sup_le fun s hs => ?_
  by_cases hm : (0 : Fin 1) ∈ s
  · have hfull : s = univ := by
      ext p
      have hp : p = 0 := Subsingleton.elim _ _
      simp [hp, hm]
    subst s
    have htwo : (univ : Finset (Fin 1)).powerset.card = 2 := by simp
    have hc : cubeCoeff (fun _ : Bits 1 => y ⟨univ, by simp⟩) univ = 0 := by
      simp only [cubeCoeff, sum_const, htwo, two_nsmul, CharTwo.add_self_eq_zero]
    simp only [mem_filter, mem_univ, true_and] at hs
    exact (hs hc).elim
  · have hempty : s = ∅ := by
      ext p
      have hp : p = 0 := Subsingleton.elim _ _
      simp [hp, hm]
    simp [hempty]

/-- The zero function leaves the degree-one monomial on one position. -/
example : ¬ IsOneSidedStep (fun _ : QuadraticTable 1 => 0) 0 := by
  classical
  intro h
  have hd : cubeDeg (fun x : Bits 1 => shift x univ) ≤ (0 : WithBot ℕ) := by
    simpa only [zero_add, Nat.cast_zero] using h.2 0
  have hc : cubeCoeff (fun x : Bits 1 => shift x univ) univ ≠ 0 := by decide
  rw [cubeDeg, Finset.sup_le_iff] at hd
  have hle := hd (univ : Finset (Fin 1)) (by
    simp only [mem_filter, mem_univ, true_and]
    exact hc)
  norm_num at hle

/-- On two positions, a cube polynomial with zero top coefficient has degree at most one. -/
private theorem cubeDeg_le_one_of_top_eq_zero {g : Bits 2 → F2} (h : cubeCoeff g univ = 0) :
    cubeDeg g ≤ (1 : WithBot ℕ) := by
  classical
  unfold cubeDeg
  refine Finset.sup_le fun R hR => ?_
  simp only [mem_filter, mem_univ, true_and] at hR
  have hcard : R.card ≤ 1 := by
    by_contra hc
    have hle := R.card_le_univ
    rw [Fintype.card_fin] at hle
    exact hR (Finset.eq_univ_of_card R (by rw [Fintype.card_fin]; omega) ▸ h)
  exact_mod_cast hcard

/-- The product `y_{0} y_{1}` of the two singleton entries on two positions. -/
private def singletonProduct (y : QuadraticTable 2) : F2 :=
  y ⟨{0}, by decide⟩ * y ⟨{1}, by decide⟩

/-- `lem:elementary-onesided` at `w' = 2`: the product of the singleton entries is a one-sided
step of cap `w' - 1 = 1`, since `(y_{0} + λ_0)(y_{1} + λ_1) + λ_0 λ_1` is affine in `λ`. It fails if
`IsOneSidedStep` dropped the `+ λ^[w]` term (the degree would be two). -/
example : IsOneSidedStep singletonProduct 1 := by
  refine ⟨by decide, fun y => cubeDeg_le_one_of_top_eq_zero ?_⟩
  have key : ∀ a b : F2,
      cubeCoeff (fun x : Bits 2 => (a + x 0) * (b + x 1) + x 0 * x 1) univ = 0 := by
    decide
  have hg : (fun x : Bits 2 => singletonProduct (y + fun u => shift x u.val) + shift x univ) =
      fun x => (y ⟨{0}, by decide⟩ + x 0) * (y ⟨{1}, by decide⟩ + x 1) + x 0 * x 1 := by
    funext x
    simp [singletonProduct, shift, Fin.prod_univ_two]
  rw [hg]
  exact key _ _

/-- The same step is not of cap zero: at the table with `y_{0} = 1` and other entries zero,
the function is `λ_1`. At the zero table the function vanishes, so this fails if
`IsOneSidedStep` checked only the zero table rather than every table. -/
example : ¬ IsOneSidedStep singletonProduct 0 := by
  classical
  intro h
  let y : QuadraticTable 2 := fun u => if u.val = {0} then 1 else 0
  have hd := h.2 y
  have hc : cubeCoeff (fun x : Bits 2 => singletonProduct (y + fun u => shift x u.val) +
      shift x univ) {1} ≠ 0 := by
    decide
  rw [cubeDeg, Finset.sup_le_iff] at hd
  have hle := hd {1} (by
    simp only [mem_filter, mem_univ, true_and]
    exact hc)
  norm_num at hle

/-- Two servers answering with the same one-bit algorithm and XOR reconstruction. -/
private def commonAnswerScheme : Scheme (Bits 1) Unit F2 2 where
  Seed := Unit
  State := Unit
  qlen := fun _ => 1
  alen := fun _ => 1
  query := fun _ _ => ((), fun _ _ => 0)
  answer := fun _ db q _ => db 0 + q 0
  reconstruct := fun _ a => ∑ b, a b 0

/-- Two different answer algorithms, with reconstruction that always returns zero. -/
private def differentAnswerScheme : Scheme (Bits 1) Unit F2 2 :=
  { commonAnswerScheme with
    answer := fun b _ _ _ => if b = 0 then 1 else 0
    reconstruct := fun _ _ => 0 }

example : commonAnswerScheme.XorReconstruction := by
  refine ⟨fun _ => rfl, ?_⟩
  change ∀ (_ : Unit) (a : Fin 2 → Bits 1),
    (∑ b : Fin 2, a b 0) = ∑ b : Fin 2, ∑ j : Fin 1, a b j
  intro st a
  simp only [Fin.sum_univ_one]

example : ¬ differentAnswerScheme.XorReconstruction := by
  intro h
  have hh := h.2 () (fun b _ => if b = 0 then 1 else 0)
  change (0 : F2) = ∑ b : Fin 2, ∑ _j : Fin 1, if b = 0 then 1 else 0 at hh
  have hone : (∑ b : Fin 2, ∑ _j : Fin 1, if b = 0 then (1 : F2) else 0) = 1 := by decide
  exact zero_ne_one (hh.trans hone)

example {DB Tgt : Type} {s : ℕ} (P : Scheme DB Tgt F2 s) (h : P.XorReconstruction) :
    P.LinearReconstruction := by
  intro st
  refine ⟨fun _ _ => 1, fun a => ?_⟩
  simpa only [one_mul] using h.2 st a

example : commonAnswerScheme.HasCommonBitAnswer 1 (fun db q => db 0 + q 0) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

example : ¬ ∃ answer, differentAnswerScheme.HasCommonBitAnswer 1 answer := by
  rintro ⟨answer, hQ, hA, h⟩
  have h₀ : (1 : F2) = answer 0 0 := h 0 0 0
  have h₁ : (0 : F2) = answer 0 0 := h 1 0 0
  exact one_ne_zero (h₀.trans h₁.symm)

end DesignPIR.Sanity
