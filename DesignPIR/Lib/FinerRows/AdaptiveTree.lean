import DesignPIR.Defs.Finer
import DesignPIR.Lib.BooleanCube.Coefficients

/-! The adaptive check procedure for `lem:adaptive-tree`. -/

namespace DesignPIR.Lib.FinerRows

open Finset MvPolynomial
open BooleanCube (bit_eq_zero_or_one)
open scoped Classical

variable {n D L : ℕ}

private noncomputable def checkPolynomial (B : Matrix (Fin n) (Fin D) F2)
    (i : Fin n) (j : Fin L) : MvPolynomial (Fin L × Fin D) F2 :=
  ∑ k, C (B i k) * (X (j, k) + 1)

private theorem eval_checkPolynomial (B : Matrix (Fin n) (Fin D) F2)
    (i : Fin n) (j : Fin L) (v : Fin L → Bits D) :
    MvPolynomial.eval (fun x => v x.1 x.2) (checkPolynomial B i j) =
      B.mulVec (v j + 1) i := by
  simp only [checkPolynomial, map_sum, map_mul, map_add, map_one, eval_C, eval_X,
    Matrix.mulVec_apply_eq_sum, Pi.add_apply, Pi.one_apply]

/-- The remaining row count and the remaining number of ones determine the next step.
A zero advances to the next row, and a one consumes one of the required ones. -/
private noncomputable def checkTree (B : Matrix (Fin n) (Fin D) F2) (rows ones : ℕ)
    (hr : rows ≤ n) (hbudget : rows + ones ≤ L + 1) : MvPolynomial (Fin L × Fin D) F2 :=
  match rows, ones with
  | _, 0 => 0
  | 0, _ + 1 => 1
  | r + 1, c + 1 =>
    let i : Fin n := ⟨n - (r + 1), by omega⟩
    let j : Fin L := ⟨L + 1 - ((r + 1) + (c + 1)), by omega⟩
    let f₀ := checkTree B r (c + 1) (by omega) (by omega)
    let f₁ := checkTree B (r + 1) c hr (by omega)
    f₀ + checkPolynomial B i j * (f₀ + f₁)
termination_by rows + ones

private noncomputable def tailCount {m : ℕ} (p : Fin m → Prop) (start : ℕ) : ℕ := by
  classical
  exact (univ.filter fun i => start ≤ i.val ∧ p i).card

private theorem tailCount_zero {m : ℕ} (p : Fin m → Prop) :
    tailCount p 0 = (univ.filter p).card := by
  classical
  simp [tailCount]

private theorem tailCount_end {m : ℕ} (p : Fin m → Prop) : tailCount p m = 0 := by
  classical
  unfold tailCount
  have hempty : (univ.filter fun i : Fin m => m ≤ i.val ∧ p i) = ∅ :=
    filter_eq_empty_iff.mpr fun i _ h => (not_le_of_gt i.isLt) h.1
  rw [hempty, card_empty]

private theorem tailCount_antitone {m : ℕ} (p : Fin m → Prop) : Antitone (tailCount p) := by
  classical
  intro i j hij
  apply card_le_card
  intro k hk
  obtain ⟨hval, hp⟩ := (mem_filter.mp hk).2
  exact mem_filter.mpr ⟨mem_univ _, hij.trans hval, hp⟩

private theorem tailCount_step {m : ℕ} (p : Fin m → Prop) (i : Fin m) :
    tailCount p i.val = tailCount p (i.val + 1) + if p i then 1 else 0 := by
  classical
  unfold tailCount
  by_cases hp : p i
  · rw [ite_eq_left hp]
    have hset : (univ.filter fun j => i.val ≤ j.val ∧ p j) =
        insert i (univ.filter fun j => i.val + 1 ≤ j.val ∧ p j) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases he : j = i
      · simp [he, hp]
      · have hval : j.val ≠ i.val := fun h => he (Fin.ext h)
        simp only [he, false_or]
        exact ⟨fun ⟨hle, hj⟩ => ⟨by omega, hj⟩, fun ⟨hle, hj⟩ => ⟨by omega, hj⟩⟩
    rw [hset, card_insert_of_notMem]
    simp
  · rw [ite_eq_right hp, add_zero]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    by_cases he : j = i
    · simp [he, hp]
    · have hval : j.val ≠ i.val := fun h => he (Fin.ext h)
      exact ⟨fun ⟨hle, hj⟩ => ⟨by omega, hj⟩, fun ⟨hle, hj⟩ => ⟨by omega, hj⟩⟩

/-- The remaining number of incorrect copies is a budget on misleading answers.
A zero input succeeds if that budget is less than the remaining one threshold.
A nonzero input is rejected if the budget is less than the number of its remaining
nonzero checks. -/
private theorem eval_checkTree (B : Matrix (Fin n) (Fin D) F2) (b : Bits D)
    (v : Fin L → Bits D) (r c : ℕ) (hr : r ≤ n) (hb : r + c ≤ L + 1) :
    let bad := tailCount (fun j => v j ≠ b) (L + 1 - (r + c))
    let checks := tailCount (fun i => B.mulVec (b + 1) i ≠ 0) (n - r)
    let output := MvPolynomial.eval (fun x => v x.1 x.2) (checkTree B r c hr hb)
    (B.mulVec (b + 1) = 0 → bad < c → output = 1) ∧ (bad < checks → output = 0) := by
  classical
  dsimp only
  cases c with
  | zero =>
    rw [checkTree]
    simp
  | succ c =>
    cases r with
    | zero =>
      rw [checkTree, Nat.sub_zero, tailCount_end]
      simp
    | succ r =>
      let i : Fin n := ⟨n - (r + 1), by omega⟩
      let j : Fin L := ⟨L + 1 - ((r + 1) + (c + 1)), by omega⟩
      have hj₀ : L + 1 - (r + (c + 1)) = j.val + 1 := by dsimp [j]; omega
      have hj₁ : L + 1 - ((r + 1) + c) = j.val + 1 := by dsimp [j]; omega
      have hi : n - r = i.val + 1 := by dsimp [i]; omega
      have hleft := eval_checkTree B b v r (c + 1) (by omega) (by omega)
      have hright := eval_checkTree B b v (r + 1) c hr (by omega)
      dsimp only at hleft hright
      rw [hj₀, hi] at hleft
      rw [hj₁] at hright
      have hright' : n - (r + 1) = i.val := rfl
      rw [hright'] at hright
      let a := B.mulVec (v j + 1) i
      have hsame (hv : v j = b) : a = B.mulVec (b + 1) i :=
        congrArg (fun z : Bits D => B.mulVec (z + 1) i) hv
      have hbad := tailCount_step (fun k => v k ≠ b) j
      have hchecks := tailCount_step (fun k => B.mulVec (b + 1) k ≠ 0) i
      have hbadmono := tailCount_antitone (fun k => v k ≠ b) (Nat.le_succ j.val)
      rw [checkTree]
      simp only [map_add, map_mul, eval_checkPolynomial]
      change (B.mulVec (b + 1) = 0 → tailCount (fun k => v k ≠ b) j.val < c + 1 →
          _ + a * (_ + _) = 1) ∧
        (tailCount (fun k => v k ≠ b) j.val <
          tailCount (fun k => B.mulVec (b + 1) k ≠ 0) i.val → _ + a * (_ + _) = 0)
      rcases bit_eq_zero_or_one a with ha | ha
      · simp only [ha, zero_mul, add_zero]
        refine ⟨fun hz herr => hleft.1 hz (hbadmono.trans_lt herr), ?_⟩
        intro herr
        apply hleft.2
        by_cases hz : B.mulVec (b + 1) i = 0
        · rw [ite_eq_right (not_not_intro hz), add_zero] at hchecks
          omega
        · have hv : v j ≠ b := fun he => hz ((hsame he).symm.trans ha)
          rw [ite_eq_left hz] at hchecks
          rw [ite_eq_left hv] at hbad
          omega
      · simp only [ha, one_mul, ← add_assoc, ZModModule.add_self, zero_add]
        refine ⟨?_, fun herr => hright.2 (hbadmono.trans_lt herr)⟩
        intro hz herr
        have hv : v j ≠ b := by
          intro he
          have h := (hsame he).trans (congrFun hz i)
          exact one_ne_zero (ha.symm.trans h)
        rw [ite_eq_left hv] at hbad
        exact hright.1 hz (by omega)
termination_by r + c

private theorem robust_checkTree {h : ℕ} (hh : 1 ≤ h)
    (B : Matrix (Fin n) (Fin D) F2) (hB : ∀ z, z ≠ 0 → h ≤ hammingWeight (B.mulVec z))
    (hb : n + h ≤ L + 1) (hL : L + 1 = n + h) :
    copies_compute_product h (checkTree B n h le_rfl hb) := by
  classical
  intro b v hv
  have heval := eval_checkTree B b v n h le_rfl hb
  dsimp only at heval
  simp only [hL, Nat.sub_self] at heval
  have hbad : tailCount (fun j => v j ≠ b) 0 = hammingDist v (fun _ => b) := by
    simp only [tailCount_zero, hammingDist]
    apply congrArg Finset.card
    ext i
    simp only [mem_filter]
  have hchecks : tailCount (fun i => B.mulVec (b + 1) i ≠ 0) 0 =
      hammingWeight (B.mulVec (b + 1)) := by
    simp only [tailCount_zero, hammingNorm]
    apply congrArg Finset.card
    ext i
    simp only [mem_filter]
  rw [hbad, hchecks] at heval
  have hprod : (∏ i, b i) = 1 ↔ b + 1 = 0 := by
    constructor
    · intro he
      funext i
      rcases bit_eq_zero_or_one (b i) with hi | hi
      · rw [prod_eq_zero (mem_univ i) hi] at he
        exact (zero_ne_one he).elim
      · simp [hi, ZModModule.add_self]
    · intro he
      have hi (i : Fin D) : b i = 1 := by
        rcases bit_eq_zero_or_one (b i) with hi | hi
        · have hz := congrFun he i
          change b i + 1 = 0 at hz
          simp [hi] at hz
        · exact hi
      simp [hi]
  have hwrong : hammingDist v (fun _ => b) < h := by omega
  by_cases hz : b + 1 = 0
  · rw [hprod.mpr hz]
    exact heval.1 (by rw [hz, Matrix.mulVec_zero]) hwrong
  · have hp : (∏ i, b i) = 0 := (bit_eq_zero_or_one _).resolve_right (fun he => hz (hprod.mp he))
    rw [hp]
    apply heval.2
    exact hwrong.trans_le (hB (b + 1) hz)

/-- The maximum permitted sum of exponents in a single block. -/
private def BlockDegreeLE (j : Fin L) (P : MvPolynomial (Fin L × Fin D) F2) (d : ℕ) : Prop :=
  ∀ β ∈ P.support, (∑ k : Fin D, β (j, k)) ≤ d

private theorem blockDegreeLE_mono {j : Fin L} {P : MvPolynomial (Fin L × Fin D) F2} {d e : ℕ}
    (hP : BlockDegreeLE j P d) (hde : d ≤ e) : BlockDegreeLE j P e :=
  fun β hβ => (hP β hβ).trans hde

private theorem blockDegreeLE_C (j : Fin L) (c : F2) :
    BlockDegreeLE (D := D) j (C c) 0 := by
  intro β hβ
  rw [MvPolynomial.support_C] at hβ
  by_cases hc : c = 0
  · simp [hc] at hβ
  · rw [ite_eq_right hc, mem_singleton] at hβ
    subst β
    simp

private theorem blockDegreeLE_X (j j' : Fin L) (k : Fin D) :
    BlockDegreeLE j (X (j', k)) (if j = j' then 1 else 0) := by
  intro β hβ
  rw [MvPolynomial.support_X, mem_singleton] at hβ
  subst β
  by_cases h : j = j'
  · subst j'
    simp [Finsupp.single_apply]
  · simp [Prod.ext_iff, h]

private theorem blockDegreeLE_add {j : Fin L} {P Q : MvPolynomial (Fin L × Fin D) F2} {d : ℕ}
    (hP : BlockDegreeLE j P d) (hQ : BlockDegreeLE j Q d) : BlockDegreeLE j (P + Q) d := by
  intro β hβ
  rcases mem_union.mp (MvPolynomial.support_add hβ) with h | h
  · exact hP β h
  · exact hQ β h

private theorem blockDegreeLE_mul {j : Fin L} {P Q : MvPolynomial (Fin L × Fin D) F2} {d e : ℕ}
    (hP : BlockDegreeLE j P d) (hQ : BlockDegreeLE j Q e) : BlockDegreeLE j (P * Q) (d + e) := by
  intro β hβ
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp (MvPolynomial.support_mul P Q hβ)
  simpa only [Finsupp.add_apply, sum_add_distrib] using Nat.add_le_add (hP p hp) (hQ q hq)

private theorem blockDegreeLE_sum {ι : Type*} (s : Finset ι) {j : Fin L}
    {f : ι → MvPolynomial (Fin L × Fin D) F2} {d : ℕ}
    (hf : ∀ i ∈ s, BlockDegreeLE j (f i) d) : BlockDegreeLE j (∑ i ∈ s, f i) d := by
  intro β hβ
  obtain ⟨i, hi, hβi⟩ := mem_biUnion.mp (MvPolynomial.support_sum hβ)
  exact hf i hi β hβi

private theorem blockDegreeLE_checkPolynomial (B : Matrix (Fin n) (Fin D) F2)
    (i : Fin n) (j k : Fin L) :
    BlockDegreeLE k (checkPolynomial B i j) (if k = j then 1 else 0) := by
  apply blockDegreeLE_sum
  intro u _
  simpa only [map_one, Nat.zero_add] using
    blockDegreeLE_mul (blockDegreeLE_C k (B i u))
    (blockDegreeLE_add (blockDegreeLE_X k j u)
      (blockDegreeLE_mono (blockDegreeLE_C k 1) (Nat.zero_le _)))

/-- The polynomial for a state uses at most one variable in each remaining copy. -/
private theorem blockDegreeLE_checkTree (B : Matrix (Fin n) (Fin D) F2)
    (r c : ℕ) (hr : r ≤ n) (hb : r + c ≤ L + 1) (k : Fin L) :
    BlockDegreeLE k (checkTree B r c hr hb) (if L + 1 - (r + c) ≤ k.val then 1 else 0) := by
  cases c with
  | zero =>
    rw [checkTree]
    rw [← map_zero (C : F2 →+* MvPolynomial (Fin L × Fin D) F2)]
    exact blockDegreeLE_mono (blockDegreeLE_C k 0) (Nat.zero_le _)
  | succ c =>
    cases r with
    | zero =>
      rw [checkTree]
      exact blockDegreeLE_mono (blockDegreeLE_C k 1) (Nat.zero_le _)
    | succ r =>
      let i : Fin n := ⟨n - (r + 1), by omega⟩
      let j : Fin L := ⟨L + 1 - ((r + 1) + (c + 1)), by omega⟩
      have hj₀ : L + 1 - (r + (c + 1)) = j.val + 1 := by dsimp [j]; omega
      have hj₁ : L + 1 - ((r + 1) + c) = j.val + 1 := by dsimp [j]; omega
      have hleft := blockDegreeLE_checkTree B r (c + 1) (by omega) (by omega) k
      have hright := blockDegreeLE_checkTree B (r + 1) c hr (by omega) k
      rw [hj₀] at hleft
      rw [hj₁] at hright
      rw [checkTree]
      change BlockDegreeLE k (_ + checkPolynomial B i j * (_ + _))
        (if j.val ≤ k.val then 1 else 0)
      apply blockDegreeLE_add
      · apply blockDegreeLE_mono hleft
        split_ifs <;> omega
      · have hmul := blockDegreeLE_mul (blockDegreeLE_checkPolynomial B i j k)
          (blockDegreeLE_add hleft hright)
        apply blockDegreeLE_mono hmul
        by_cases hk : k = j
        · simp [hk]
        · have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
          simp only [hk, ite_false, zero_add]
          split_ifs <;> omega
termination_by r + c

/-- Run the check procedure from the first row with its counter initially zero. -/
theorem exists_adaptive_tree_polynomial {h : ℕ} (hh : 1 ≤ h)
    (B : Matrix (Fin n) (Fin D) F2) (hB : ∀ z, z ≠ 0 → h ≤ hammingWeight (B.mulVec z)) :
    ∃ F : MvPolynomial (Fin (n + h - 1) × Fin D) F2,
      one_variable_per_block F ∧ copies_compute_product h F := by
  have hL : n + h - 1 + 1 = n + h := by omega
  let F := checkTree (L := n + h - 1) B n h le_rfl hL.ge
  refine ⟨F, ?_, robust_checkTree hh B hB hL.ge hL⟩
  intro β hβ j
  have hj := blockDegreeLE_checkTree B n h le_rfl hL.ge j β hβ
  rwa [hL, Nat.sub_self, ite_eq_left (Nat.zero_le _)] at hj

end DesignPIR.Lib.FinerRows
