import DesignPIR.Lib.DesignToPir.Coefficients

/-!
# The point-selector shift identity (“The scheme of a design”)

A table or answer coordinate consists of a dictionary set and a binary word on that set.
The summation runs over embedded database records, which implements zero padding to the cube.
-/

namespace DesignPIR.Lib.DesignToPir

open Finset

variable {X : Type} [DecidableEq X]

/-- A coordinate of the tables associated with a dictionary of position sets. -/
abbrev Coordinate (D : Finset (Finset X)) := Σ s : D, (s.val → F2)

/-- Table families, represented as vectors indexed by their coordinates. -/
abbrev Tables (D : Finset (Finset X)) := Coordinate D → F2

/-- The table coordinate count is the binary cost of the dictionary. -/
theorem card_coordinate (D : Finset (Finset X)) :
    Fintype.card (Coordinate D) = cost 2 D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  exact Finset.sum_attach D (fun s => 2 ^ s.card)

/-- The point selector is supported on the coordinate matching the target's restriction. -/
def selector {D : Finset (Finset X)} (i : X → F2) : Tables D :=
  fun c => if c.2 = c.1.val.restrict i then 1 else 0

/-- A record reads each table at its restriction and reads zero outside the query dictionary. -/
def readTables {U : Finset (Finset X)} (Y : Tables U) (z : X → F2) : Finset X → F2 :=
  fun u => if hu : u ∈ U then Y ⟨⟨u, hu⟩, u.restrict z⟩ else 0

/-- The position bits recording agreement with a target. -/
def agreement (i z : X → F2) : X → F2 :=
  fun p => if z p = i p then 1 else 0

omit [DecidableEq X] in
private theorem cubeMono_agreement (s : Finset X) (i z : X → F2) :
    cubeMono s (agreement i z) = if s.restrict z = s.restrict i then 1 else 0 := by
  have h : (∀ p ∈ s, z p = i p) ↔ s.restrict z = s.restrict i :=
    ⟨fun h => funext fun p => h p p.2, fun h p hp => congrFun h ⟨p, hp⟩⟩
  simp only [cubeMono, agreement, Finset.prod_boole, h]

variable [Fintype X]

omit [DecidableEq X] in
private theorem prod_agreement (i z : X → F2) :
    (∏ p, agreement i z p) = if z = i then 1 else 0 := by
  simp only [agreement, Fintype.prod_boole, funext_iff]

private theorem eval_readTables_add_selector (F : MLPoly X) {U : Finset (Finset X)}
    (hU : F.querySets ⊆ U) (Y : Tables U) (i z : X → F2) :
    F (agreement i z) (readTables (Y + selector i) z) =
      F (agreement i z) (readTables Y z + shift (agreement i z)) := by
  apply eval_eq_of_eq_on_querySets
  intro u hu
  have hmem : u ∈ U := hU hu
  simp only [readTables, dite_eq_left hmem, Pi.add_apply]
  change Y _ + selector i _ = Y _ + cubeMono u (agreement i z)
  rw [cubeMono_agreement]
  rfl

variable {U A : Finset (Finset X)} {n : ℕ}

/-- Each answer coordinate sums the weighted database bits of the records matching that word. -/
def answer (F : MLPoly X) (e : Fin n ↪ (X → F2)) (db : Bits n) (Y : Tables U) : Tables A :=
  fun c => ∑ k, (selector (e k) c * answerCoeff F c.1.val (readTables Y (e k))) * db k

/-- The selector inner product used to extract a contribution from one server's answer. -/
def selectAnswer (i : X → F2) (a : Tables A) : F2 :=
  ∑ c, selector i c * a c

omit [Fintype X] in
private theorem sum_selector_mul_selector (i z : X → F2) (s : A) :
    (∑ γ : s.val → F2, selector i (⟨s, γ⟩ : Coordinate A) * selector z ⟨s, γ⟩) =
      cubeMono s.val (agreement i z) := by
  simp only [selector, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, cubeMono_agreement]
  by_cases h : s.val.restrict z = s.val.restrict i
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false]

/-- Evaluating a selected answer moves the selector to the position bits in the design. -/
theorem selectAnswer_answer (F : MLPoly X) (hA : F.answerSets ⊆ A)
    (e : Fin n ↪ (X → F2)) (db : Bits n) (Y : Tables U) (i : X → F2) :
    selectAnswer i (answer (A := A) F e db Y) =
      ∑ k, db k * F (agreement i (e k)) (readTables Y (e k)) := by
  unfold selectAnswer answer
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  let l := agreement i (e k)
  let y := readTables Y (e k)
  have hselect :
      (∑ c : Coordinate A, (selector i c * selector (e k) c) * answerCoeff F c.1.val y) =
        F l y := by
    rw [Fintype.sum_sigma, ← sum_cubeMono_mul_answerCoeff F A hA l y,
      ← Finset.sum_attach A (fun a => cubeMono a l * answerCoeff F a y), Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro s _
    change (∑ γ : s.val → F2,
      (selector i (⟨s, γ⟩ : Coordinate A) * selector (e k) ⟨s, γ⟩) *
        answerCoeff F s.val y) = _
    rw [← Finset.sum_mul, sum_selector_mul_selector]
  rw [← hselect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ac_rfl

/-- The shift identity of “The scheme of a design” with point selectors and `σ = 1`. -/
theorem shift_identity (F : MLPoly X) (hF : IsDesign F) (hU : F.querySets ⊆ U)
    (hA : F.answerSets ⊆ A) (e : Fin n ↪ (X → F2)) (db : Bits n) (i : Fin n)
    (Y : Tables U) :
    selectAnswer (e i) (answer (A := A) F e db (Y + selector (e i))) +
      selectAnswer (e i) (answer (A := A) F e db Y) = db i := by
  rw [selectAnswer_answer F hA, selectAnswer_answer F hA, ← Finset.sum_add_distrib]
  calc
    _ = ∑ k : Fin n, if k = i then db k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [eval_readTables_add_selector F hU, ← mul_add]
      change db k * diff F (agreement (e i) (e k)) (readTables Y (e k)) = _
      rw [hF]
      change db k * (∏ p, agreement (e i) (e k) p) = _
      rw [prod_agreement]
      simp only [e.injective.eq_iff, mul_ite, mul_one, mul_zero]
    _ = db i := by simp

end DesignPIR.Lib.DesignToPir
