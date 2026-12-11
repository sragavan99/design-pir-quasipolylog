import DesignPIR.Lib.SServers.Placing

/-! # Prefix recursion and the binary PIR scheme -/

namespace DesignPIR.Lib.SServers

open Finset

theorem card_bits (w : ℕ) : Fintype.card (Bits w) = 2 ^ w := by
  simp [Bits, ZMod.card]

theorem card_boundedSubset_le (w k : ℕ) : Fintype.card (BoundedSubset w k) ≤ (w + 1) ^ k := by
  let encode (s : BoundedSubset w k) (j : Fin k) : Option (Fin w) :=
    if h : j.val < s.val.card then some (s.val.orderEmbOfFin rfl ⟨j.val, h⟩) else none
  have hmem (s : BoundedSubset w k) (x : Fin w) :
      x ∈ s.val ↔ some x ∈ Set.range (encode s) := by
    constructor
    · intro hx
      have hr : x ∈ Set.range (s.val.orderEmbOfFin (k := s.val.card) rfl) := by
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨j, hj⟩ := hr
      refine ⟨j.castLE s.property, ?_⟩
      simp only [encode, Fin.val_castLE, dite_eq_left j.isLt, Option.some.injEq]
      exact hj
    · rintro ⟨j, hj⟩
      unfold encode at hj
      split at hj
      · rw [← Option.some.inj hj]
        exact s.val.orderEmbOfFin_mem _ _
      · contradiction
  have h : Function.Injective encode := by
    intro s t hst
    apply Subtype.ext
    ext x
    rw [hmem, hmem, hst]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode h

/-- Extending the database by zero on the other points gives its initial cube function. -/
def initialCube {n w : ℕ} (record : Fin n ↪ Bits w) (db : Bits n) (x : Bits w) : F2 :=
  ∑ i : Fin n, if record i = x then db i else 0

theorem initial_cube_record {n w : ℕ} (record : Fin n ↪ Bits w) (db : Bits n) (i : Fin n) :
    initialCube record db (record i) = db i := by
  simp [initialCube, record.injective.eq_iff]

theorem cube_deg_le_dimension {w : ℕ} (f : Bits w → F2) :
    cubeDeg f ≤ (w : WithBot ℕ) := by
  classical
  apply Finset.sup_le
  intro a _
  exact WithBot.coe_le_coe.mpr (a.card_le_univ.trans_eq (Fintype.card_fin w))

/-- A cube function of degree at most `d` is recovered from its coefficients of size at most `d`. -/
theorem sum_truncated_cube_coeff {w d : ℕ} {f : Bits w → F2}
    (h : cubeDeg f ≤ (d : WithBot ℕ)) (x : Bits w) :
    (∑ s : BoundedSubset w d, cubeCoeff f s.val * cubeMono s.val x) = f x := by
  classical
  rw [BooleanCube.eq_sum_cubeMono_smul_cubeCoeff f x]
  change _ = ∑ a : Finset (Fin w), cubeMono a x * cubeCoeff f a
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun a : Finset (Fin w) => a.card ≤ d)]
  have hzero : (∑ a ∈ univ.filter (fun a : Finset (Fin w) => ¬ a.card ≤ d),
      cubeMono a x * cubeCoeff f a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hlarge : ¬ a.card ≤ d := (Finset.mem_filter.mp ha).2
    have hc : cubeCoeff f a = 0 := by
      by_contra hn
      exact hlarge (WithBot.coe_le_coe.mp ((BooleanCube.card_le_cubeDeg hn).trans h))
    rw [hc, mul_zero]
  rw [hzero, add_zero, Finset.sum_subtype _ (fun a => by simp : ∀ a,
    a ∈ univ.filter (fun b : Finset (Fin w) => b.card ≤ d) ↔ a.card ≤ d)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem cube_eq_of_degree_le_zero {w : ℕ} {f : Bits w → F2}
    (h : cubeDeg f ≤ (0 : WithBot ℕ)) (x : Bits w) :
    f x = cubeCoeff f ∅ := by
  classical
  rw [← sum_truncated_cube_coeff h x]
  have hempty : ∀ s : BoundedSubset w 0, s.val = ∅ :=
    fun s => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero s.property)
  let _ : Unique (BoundedSubset w 0) :=
    { default := ⟨∅, by simp⟩
      uniq := fun s => Subtype.ext (hempty s) }
  simp only [Fintype.sum_unique, hempty, cubeMono, Finset.prod_empty, mul_one]

variable {n w k R : ℕ} (record : Fin n ↪ Bits w)
variable (width : Fin R → ℕ) (F : (j : Fin R) → MLPoly (Fin (width j)))
variable (place : (j : Fin R) → (s : BoundedSubset w (width j)) → s.val ↪ Fin (width j))

/-- The level-`j` cube function computed from its prefix of `j` tables. -/
noncomputable def recursionStage (db : Bits n) :
    (j : Fin (R + 1)) → (Fin j.val → RecursionTable w k) → Bits w → F2 :=
  Fin.induction (fun _ => initialCube record db) fun j prev Y =>
    answerRecursionStep (F j) (place j) (Y (Fin.last j.val))
      (fun s => cubeCoeff (prev (Y ∘ Fin.castSucc)) s.val)

@[simp]
theorem recursion_stage_zero (db : Bits n) (Y : Fin (0 : Fin (R + 1)).val → RecursionTable w k) :
    recursionStage record width F place db 0 Y = initialCube record db := rfl

@[simp]
theorem recursion_stage_succ (db : Bits n) (j : Fin R)
    (Y : Fin (j.val + 1) → RecursionTable w k) :
    recursionStage record width F place db j.succ Y =
      answerRecursionStep (F j) (place j) (Y (Fin.last j.val))
        (fun s => cubeCoeff
          (recursionStage record width F place db j.castSucc (Y ∘ Fin.castSucc)) s.val) := rfl

/-- At every prefix the degree is bounded by the corresponding cap. -/
theorem recursion_stage_degree
    (T : Fin (R + 1) → ℕ) (h0 : T 0 = w)
    (hT : ∀ j : Fin R, (F j).HasAnswerCap (T j.succ)) (db : Bits n)
    (j : Fin (R + 1)) (Y : Fin j.val → RecursionTable w k) :
    cubeDeg (recursionStage record width F place db j Y) ≤ (T j : WithBot ℕ) := by
  cases j using Fin.cases with
  | zero => rw [recursion_stage_zero, h0]; exact cube_deg_le_dimension _
  | succ j => rw [recursion_stage_succ]; exact answer_recursion_step_degree _ (hT j) _ _ _

/-- The prefix of the query for a path of shift bits. -/
def shiftedPrefix (Y : Fin R → RecursionTable w k) (x : Bits w)
    (j : Fin (R + 1)) (b : Bits j.val) : Fin j.val → RecursionTable w k :=
  fun p => Y (p.castLE (Nat.le_of_lt_succ j.isLt)) + b p • monomialTable x

private theorem shifted_prefix_succ (Y : Fin R → RecursionTable w k) (x : Bits w)
    (j : Fin R) (b : Bits j.val) (c : F2) :
    shiftedPrefix Y x j.succ (Fin.snoc b c) ∘ Fin.castSucc = shiftedPrefix Y x j.castSucc b := by
  funext p
  simp only [Function.comp_apply, shiftedPrefix, Fin.snoc_castSucc]
  rfl

private theorem shifted_prefix_last (Y : Fin R → RecursionTable w k) (x : Bits w)
    (j : Fin R) (b : Bits j.val) (c : F2) :
    shiftedPrefix Y x j.succ (Fin.snoc b c) (Fin.last j.val) =
      Y j + c • monomialTable x := by
  simp only [shiftedPrefix, Fin.snoc_last]
  rfl

/-- Summing over the two branches of each prefix recovers the preceding cube function. -/
theorem sum_recursion_stage
    (T : Fin (R + 1) → ℕ) (h0 : T 0 = w)
    (hw : ∀ j : Fin R, T j.castSucc ≤ width j)
    (hF : ∀ j : Fin R, IsDesign (F j))
    (hk : ∀ j : Fin R, (F j).HasQueryCap k)
    (hT : ∀ j : Fin R, (F j).HasAnswerCap (T j.succ)) (db : Bits n)
    (Y : Fin R → RecursionTable w k) (x : Bits w) (j : Fin (R + 1)) :
    (∑ b : Bits j.val,
      recursionStage record width F place db j (shiftedPrefix Y x j b) x) =
        initialCube record db x := by
  induction j using Fin.induction with
  | zero =>
    simp only [recursion_stage_zero, Finset.sum_const, Finset.card_univ]
    change Fintype.card (Bits 0) • initialCube record db x = _
    rw [card_bits, pow_zero, one_nsmul]
  | succ j ih =>
    rw [← ih]
    change (∑ b : Bits (j.val + 1),
      recursionStage record width F place db j.succ (shiftedPrefix Y x j.succ b) x) = _
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (j.val + 1) => F2))
      (fun cb => recursionStage record width F place db j.succ
        (shiftedPrefix Y x j.succ (Fin.snoc cb.2 cb.1)) x)
      (fun b => recursionStage record width F place db j.succ (shiftedPrefix Y x j.succ b) x)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [recursion_stage_succ, shifted_prefix_last]
    let prev := recursionStage record width F place db j.castSucc (shiftedPrefix Y x j.castSucc b)
    have hdeg : cubeDeg prev ≤ (width j : WithBot ℕ) :=
      (recursion_stage_degree record width F place T h0 hT db _ _).trans
        (WithBot.coe_le_coe.mpr (hw j))
    have hsum (f : F2 → F2) : ∑ c, f c = f 0 + f 1 := by
      apply Finset.sum_eq_add
      · decide
      · intro c _ hc
        exact ((BooleanCube.bit_eq_zero_or_one c).elim hc.1 hc.2).elim
      · simp
      · simp
    rw [hsum]
    simp only [zero_smul, one_smul, add_zero]
    rw [shifted_prefix_succ Y x j b 0, shifted_prefix_succ Y x j b 1]
    rw [answer_recursion_step_add _ (hF j) (hk j)]
    exact sum_truncated_cube_coeff hdeg x

end DesignPIR.Lib.SServers
