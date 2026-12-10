import DesignPIR.Lib.DesignToPir.Shift

/-!
# The two-server scheme of a design (“The scheme of a design”)

Both messages are bit strings with one bit per table coordinate. The random query is translated
by the target's point selector for the second server. Both servers use the same answer map.
-/

namespace DesignPIR.Lib.DesignToPir

open Finset

private noncomputable def coordinateEquiv {w : ℕ} (D : Finset (Finset (Fin w))) :
    Coordinate D ≃ Fin (cost 2 D) :=
  Fintype.equivFinOfCardEq (card_coordinate D)

private noncomputable def encodeTables {w : ℕ} (D : Finset (Finset (Fin w))) (Y : Tables D) :
    Bits (cost 2 D) :=
  Y ∘ (coordinateEquiv D).symm

private noncomputable def decodeTables {w : ℕ} (D : Finset (Finset (Fin w)))
    (q : Bits (cost 2 D)) : Tables D :=
  q ∘ coordinateEquiv D

private theorem decodeTables_encodeTables {w : ℕ} (D : Finset (Finset (Fin w))) (Y : Tables D) :
    decodeTables D (encodeTables D Y) = Y := by
  funext c
  simp only [decodeTables, encodeTables, Function.comp_apply, Equiv.symm_apply_apply]

private theorem decodeTables_add {w : ℕ} (D : Finset (Finset (Fin w))) (q q' : Bits (cost 2 D)) :
    decodeTables D (q + q') = decodeTables D q + decodeTables D q' :=
  rfl

/-- The scheme sends one random table family and its translate by the target's point selector. -/
noncomputable def scheme {w n : ℕ} (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
    (e : Fin n ↪ Bits w) : PIRScheme n 2 where
  Seed := Bits (cost 2 U)
  State := Fin n
  qlen := fun _ => cost 2 U
  alen := fun _ => cost 2 A
  query := fun i seed =>
    (i, fun b => if b = 0 then seed else seed + encodeTables U (selector (e i)))
  answer := fun _ db q => encodeTables A (answer F e db (decodeTables U q))
  reconstruct := fun i ans => ∑ b, selectAnswer (e i) (decodeTables A (ans b))

/-- Correctness follows from the shift identity for the two queries. -/
theorem scheme_correct {w n : ℕ} (F : MLPoly (Fin w)) (hF : IsDesign F)
    (U A : Finset (Finset (Fin w))) (hU : F.querySets ⊆ U) (hA : F.answerSets ⊆ A)
    (e : Fin n ↪ Bits w) :
    (scheme F U A e).Correct (pirTask n) := by
  intro db i (seed : Bits (cost 2 U))
  let q : Fin 2 → Bits (cost 2 U) :=
    fun b => if b = 0 then seed else seed + encodeTables U (selector (e i))
  change (∑ b : Fin 2, selectAnswer (e i)
    (decodeTables A (encodeTables A (answer F e db (decodeTables U (q b)))))) = db i
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, q, ite_eq_right h1, decodeTables_encodeTables,
    decodeTables_add]
  rw [add_comm]
  exact shift_identity F hF hU hA e db i (decodeTables U seed)

private theorem tPrivate_one_of_query_bijective {DB Tgt Val : Type} (P : Scheme DB Tgt Val 2)
    (h : ∀ i b, Function.Bijective (fun ω => (P.query i ω).2 b)) : P.TPrivate 1 := by
  classical
  intro K hK i i' v
  obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp hK
  rcases Finset.subset_singleton_iff.mp hb with rfl | rfl
  · have hEmpty (j : Tgt) (ω : P.Seed) : P.coalitionQuery ∅ j ω = v :=
      funext fun c => absurd c.2 (Finset.notMem_empty _)
    simp only [hEmpty]
  · have hOne (j : Tgt) :
        (univ.filter fun ω => P.coalitionQuery {b} j ω = v).card = 1 := by
      let c : ({b} : Finset (Fin 2)) := ⟨b, Finset.mem_singleton_self b⟩
      obtain ⟨seed, hseed⟩ := (h j b).surjective (v c)
      rw [Finset.card_eq_one]
      refine ⟨seed, ?_⟩
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hω
        exact (h j b).injective ((congrFun hω c).trans hseed.symm)
      · rintro rfl
        funext c'
        have hc' : c' = c := Subtype.ext (Finset.mem_singleton.mp c'.2)
        subst c'
        exact hseed
    rw [hOne i, hOne i']

/-- For each target the query to each server is uniform, since translation is a permutation. -/
theorem scheme_tPrivate {w n : ℕ} (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
    (e : Fin n ↪ Bits w) : (scheme F U A e).TPrivate 1 := by
  apply tPrivate_one_of_query_bijective
  intro i b
  change Function.Bijective (fun seed : Bits (cost 2 U) =>
    if b = 0 then seed else seed + encodeTables U (selector (e i)))
  by_cases hb : b = 0
  · simp only [ite_eq_left hb]
    exact Function.bijective_id
  · simpa only [ite_eq_right hb, Equiv.coe_addRight] using
      (Equiv.addRight (encodeTables U (selector (e i)))).bijective

/-- For a fixed query the answer is linear in the database. -/
theorem scheme_linearAnswers {w n : ℕ} (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
    (e : Fin n ↪ Bits w) : (scheme F U A e).LinearAnswers := by
  intro _ (q : Bits (cost 2 U))
  have linear_at (c : Coordinate A) :
      IsLinearMap F2 (fun db : Bits n => answer F e db (decodeTables U q) c) := by
    constructor
    · intro x y
      simp only [answer, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · intro a x
      simp only [answer, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  exact ⟨fun x y => funext fun j => (linear_at ((coordinateEquiv A).symm j)).map_add x y,
    fun c x => funext fun j => (linear_at ((coordinateEquiv A).symm j)).map_smul c x⟩

/-- Reconstruction is a sum of inner products with the client's selector. -/
theorem scheme_linearReconstruction {w n : ℕ} (F : MLPoly (Fin w)) (U A : Finset (Finset (Fin w)))
    (e : Fin n ↪ Bits w) : (scheme F U A e).LinearReconstruction := by
  intro (i : Fin n)
  refine ⟨fun _ => encodeTables A (selector (e i)), fun (x : Fin 2 → Bits (cost 2 A)) => ?_⟩
  change (∑ b : Fin 2, selectAnswer (e i) (decodeTables A (x b))) = _
  apply Finset.sum_congr rfl
  intro b _
  unfold selectAnswer decodeTables encodeTables
  apply Fintype.sum_equiv (coordinateEquiv A)
  intro c
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end DesignPIR.Lib.DesignToPir
