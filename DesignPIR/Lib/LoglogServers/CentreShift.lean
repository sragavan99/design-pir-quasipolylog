import DesignPIR.Lib.LoglogServers.CentreCode
import DesignPIR.Lib.LoglogServers.CubeDegree
import DesignPIR.Lib.BooleanCube.Affine
import DesignPIR.Defs.MultiServer

/-! The degree calculation for an individual centre set. -/

namespace DesignPIR.Lib.LoglogServers

open Finset BooleanCube RowPoly

variable {w h : ℕ}

/-- Coordinates outside a centre set. -/
abbrev Outside (c : Finset (Fin w)) := ↥(univ \ c : Finset (Fin w))

private def outsideEmbedding (c : Finset (Fin w)) : Outside c ↪ Fin w :=
  Function.Embedding.subtype _

/-- The subsets of the specified ambient set of cardinality less than `h`. -/
def shortSubsets {α : Type} [DecidableEq α] (E : Finset α) (h : ℕ) : Finset (Finset α) :=
  E.powerset.filter fun r => r.card < h

/-- The value of the pair coordinate, extended by zero when the positions coincide. -/
def pairEntry (y : QuadraticTable w) (q p : Fin w) : F2 :=
  if hqp : q ≠ p then y ⟨{q, p}, by rw [card_pair hqp]; decide⟩ else 0

/-- The high-degree term with omitted coordinates `r` common to the relevant centres. -/
def centreTerm (pivot : Fin w) (y : QuadraticTable w) (x : Bits w) (r : Finset (Fin w)) : F2 :=
  (∏ q ∈ r, pairEntry y q pivot) * cubeMono (univ \ r) x

private theorem pairEntry_shift (y : QuadraticTable w) (x : Bits w) {q p : Fin w}
    (hp : q ≠ p) :
    pairEntry (y + fun u => shift x u.val) q p = pairEntry y q p + x q * x p := by
  simp only [pairEntry, dite_eq_left hp, Pi.add_apply, shift, prod_pair hp]

private def centreForm {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (v : Bits h) (y : QuadraticTable w) :
    Outside c → F2 :=
  fun q => centreAction pivot A v (fun p => pairEntry y q.val p.val) q

private theorem centreForm_shift {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (v : Bits h) (y : QuadraticTable w) (x : Bits w)
    (q : Outside c) :
    centreForm pivot A v (y + fun u => shift x u.val) q =
      centreForm pivot A v y q + x q.val * centreAction pivot A v (fun p => x p.val) q := by
  have hentries : (fun p : c => pairEntry (y + fun u => shift x u.val) q.val p.val) =
      (fun p : c => pairEntry y q.val p.val) + x q.val • (fun p : c => x p.val) := by
    funext p
    have hp : q.val ≠ p.val := fun heq => (mem_sdiff.mp q.property).2 (heq.symm ▸ p.property)
    exact pairEntry_shift y x hp
  unfold centreForm
  rw [hentries, centreAction_add, centreAction_smul]
  rfl

private def centreFunction {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (y : QuadraticTable w) : F2 :=
  ∑ v ∈ (univ : Finset (Bits h)).erase 0, ∏ q, centreForm pivot A v y q

private def centrePower {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (v : Bits h) (r : Finset (Outside c))
    (x : Bits w) : F2 :=
  ∏ q ∈ univ \ r, x q.val * centreAction pivot A v (fun p => x p.val) q

private theorem mul_bits_eq_one {a b : F2} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  have h : ∀ a b : F2, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  exact h a b

private theorem prod_bits_eq_one {I : Type} (r : Finset I) (g : I → F2) :
    (∏ i ∈ r, g i) = 1 ↔ ∀ i ∈ r, g i = 1 := by
  constructor
  · intro h i hi
    rcases bit_eq_zero_or_one (g i) with h0 | h1
    · exact (zero_ne_one ((prod_eq_zero hi h0).symm.trans h)).elim
    · exact h1
  · exact prod_eq_one

private theorem outside_map_disjoint {c : Finset (Fin w)} (r : Finset (Outside c)) :
    Disjoint (r.map (outsideEmbedding c)) c := by
  refine disjoint_left.mpr fun p hp hpc => ?_
  obtain ⟨q, _, rfl⟩ := mem_map.mp hp
  exact (mem_sdiff.mp q.property).2 hpc

private theorem centrePower_small {c : Finset (Fin w)} {pivot : c}
    {A : Matrix (Outside c) (Fin h × c) F2} {v : Bits h}
    (hA : ∀ z : c → F2, z ≠ 0 → h ≤ hammingWeight (centreAction pivot A v z))
    (r : Finset (Outside c)) (hr : r.card < h) (x : Bits w) :
    centrePower pivot A v r x = cubeMono (univ \ r.map (outsideEmbedding c)) x := by
  let z : c → F2 := fun p => x p.val
  have hiff : centrePower pivot A v r x = 1 ↔
      cubeMono (univ \ r.map (outsideEmbedding c)) x = 1 := by
    unfold centrePower cubeMono
    rw [prod_bits_eq_one, prod_bits_eq_one]
    constructor
    · intro hx
      have hz : z + 1 = 0 := by
        by_contra hne
        have hsub : (univ.filter fun q =>
            centreAction pivot A v (z + 1) q ≠ 0) ⊆ r := by
          intro q hq
          by_contra hqr
          have hval := (mul_bits_eq_one.mp
            (hx q (mem_sdiff.mpr ⟨mem_univ q, hqr⟩))).2
          change centreAction pivot A v z q = 1 at hval
          exact (mem_filter.mp hq).2 (by
            rw [centreAction_add, centreAction_one, Pi.add_apply, hval, Pi.one_apply,
              ZModModule.add_self])
        exact (not_le_of_gt hr) ((hA _ hne).trans (card_le_card hsub))
      have hz₁ : z = 1 := by
        calc
          z = (z + 1) + 1 := by rw [add_assoc, ZModModule.add_self, add_zero]
          _ = 1 := by rw [hz, zero_add]
      intro p hp
      by_cases hc : p ∈ c
      · exact congrFun hz₁ ⟨p, hc⟩
      · let q : Outside c := ⟨p, mem_sdiff.mpr ⟨mem_univ p, hc⟩⟩
        have hqr : q ∉ r := fun hq =>
          (mem_sdiff.mp hp).2 (mem_map.mpr ⟨q, hq, rfl⟩)
        exact (mul_bits_eq_one.mp (hx q (mem_sdiff.mpr ⟨mem_univ q, hqr⟩))).1
    · intro hx q hq
      have hz : z = 1 := by
        funext p
        exact hx p.val (mem_sdiff.mpr ⟨mem_univ _, fun hr' =>
          disjoint_left.mp (outside_map_disjoint r) hr' p.property⟩)
      have hq' : q.val ∉ r.map (outsideEmbedding c) := by
        intro hmem
        obtain ⟨p, hp, heq⟩ := mem_map.mp hmem
        exact (mem_sdiff.mp hq).2 ((Subtype.ext heq) ▸ hp)
      change x q.val * centreAction pivot A v z q = 1
      rw [hz, centreAction_one, Pi.one_apply, mul_one]
      exact hx q.val (mem_sdiff.mpr ⟨mem_univ _, hq'⟩)
  rcases bit_eq_zero_or_one (centrePower pivot A v r x) with hl | hl
  · rcases bit_eq_zero_or_one (cubeMono (univ \ r.map (outsideEmbedding c)) x) with hr' | hr'
    · exact hl.trans hr'.symm
    · exact (zero_ne_one (hl.symm.trans (hiff.mpr hr'))).elim
  · exact hl.trans (hiff.mp hl).symm

private theorem centrePower_degree {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (v : Bits h) (r : Finset (Outside c))
    (hr : h ≤ r.card) : cubeDeg (centrePower pivot A v r) ≤ ((w - h : ℕ) : WithBot ℕ) := by
  let s := univ \ r.map (outsideEmbedding c)
  refine (cubeDeg_le_of_eqOn s ?_).trans (WithBot.coe_le_coe.mpr ?_)
  · intro x x' he
    have hc : (fun p : c => x p.val) = fun p : c => x' p.val := by
      funext p
      exact he p.val (mem_sdiff.mpr ⟨mem_univ _, fun hm =>
        disjoint_left.mp (outside_map_disjoint r) hm p.property⟩)
    unfold centrePower
    refine prod_congr rfl fun q hq => ?_
    have hq' : q.val ∉ r.map (outsideEmbedding c) := by
      intro hm
      obtain ⟨p, hp, heq⟩ := mem_map.mp hm
      exact (mem_sdiff.mp hq).2 ((Subtype.ext heq) ▸ hp)
    rw [he _ (mem_sdiff.mpr ⟨mem_univ _, hq'⟩), hc]
  · change (univ \ r.map (outsideEmbedding c)).card ≤ _
    rw [card_sdiff_of_subset (subset_univ _), card_map, card_fin]
    exact Nat.sub_le_sub_left hr w

private def centreSeedLinear {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (y : QuadraticTable w) :
    Bits h →ₗ[F2] (Outside c → F2) where
  toFun v q := (A.mulVec (centreDifference pivot v (fun p : c => pairEntry y q.val p.val))) q
  map_add' v v' := by
    funext q
    have he (x : c → F2) : centreDifference pivot (v + v') x =
        centreDifference pivot v x + centreDifference pivot v' x := by
      funext p
      simp only [centreDifference, Pi.add_apply, add_mul]
    rw [he, Matrix.mulVec_add]
    rfl
  map_smul' a v := by
    funext q
    have he (x : c → F2) : centreDifference pivot (a • v) x =
        a • centreDifference pivot v x := by
      funext p
      simp only [centreDifference, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [he, Matrix.mulVec_smul]
    rfl

private def centreSeedAffine {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (y : QuadraticTable w) :
    Bits h →ᵃ[F2] (Outside c → F2) where
  toFun v := centreForm pivot A v y
  linear := centreSeedLinear pivot A y
  map_vadd' p v := by
    change centreForm pivot A (v + p) y = centreSeedLinear pivot A y v + centreForm pivot A p y
    have h (u : Bits h) : centreForm pivot A u y =
        (fun q : Outside c => pairEntry y q.val pivot.val) + centreSeedLinear pivot A y u := rfl
    simp only [h, map_add]
    abel

private theorem sum_seed_prod {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (y : QuadraticTable w) (r : Finset (Outside c))
    (hr : r.card < h) :
    (∑ v ∈ (univ : Finset (Bits h)).erase 0, ∏ q ∈ r, centreForm pivot A v y q) =
      ∏ q ∈ r.map (outsideEmbedding c), pairEntry y q pivot.val := by
  let g : Bits h → F2 := fun v => cubeMono r (centreSeedAffine pivot A y v)
  have hdeg : cubeDeg g < (Fintype.card (Fin h) : WithBot ℕ) := by
    refine ((cubeDeg_affine (cubeMono r) (centreSeedAffine pivot A y)).trans
      (cubeDeg_cubeMono_le r)).trans_lt ?_
    rw [Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr hr
  have hz := sum_eq_zero_of_cubeDeg_lt hdeg
  rw [← sum_erase_add _ _ (mem_univ (0 : Bits h))] at hz
  have heq := congrArg (· + g 0) hz
  simp only [add_assoc, ZModModule.add_self, add_zero, zero_add] at heq
  rw [prod_map]
  change (∑ v ∈ (univ : Finset (Bits h)).erase 0, g v) = _
  rw [heq]
  refine prod_congr rfl fun q _ => ?_
  exact congrFun (centreAction_zero_seed pivot A (fun p => pairEntry y q.val p.val)) q

private theorem sum_shortSubsets_outside (c : Finset (Fin w)) (G : Finset (Fin w) → F2) :
    (∑ r ∈ shortSubsets (univ : Finset (Outside c)) h, G (r.map (outsideEmbedding c))) =
      ∑ r ∈ shortSubsets (univ \ c) h, G r := by
  classical
  let e := (mapEmbedding (outsideEmbedding c)).toEmbedding
  have he (r : Finset (Outside c)) : e r = r.map (outsideEmbedding c) := rfl
  change (∑ r ∈ shortSubsets (univ : Finset (Outside c)) h, G (e r)) = _
  rw [← sum_map (shortSubsets (univ : Finset (Outside c)) h) e G]
  congr 1
  ext r
  simp only [mem_map, shortSubsets, mem_filter, mem_powerset, true_and,
    subset_univ, he]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [card_map]
    refine ⟨fun p hp => ?_, hs⟩
    obtain ⟨q, _, rfl⟩ := mem_map.mp hp
    exact q.property
  · intro ⟨hr, hcard⟩
    let s := r.subtype (· ∈ (univ \ c : Finset (Fin w)))
    have heq : s.map (outsideEmbedding c) = r := subtype_map_of_mem hr
    exact ⟨s, by simpa only [← heq, card_map] using hcard, heq⟩

private theorem centreFunction_pairs {c : Finset (Fin w)} (pivot : c)
    (A : Matrix (Outside c) (Fin h × c) F2) (y y' : QuadraticTable w)
    (hagree : ∀ u, u.val.card = 2 → y u = y' u) :
    centreFunction pivot A y = centreFunction pivot A y' := by
  unfold centreFunction
  refine sum_congr rfl fun v _ => prod_congr rfl fun q _ => ?_
  unfold centreForm
  congr 2
  funext p
  by_cases hp : q.val = p.val
  · simp [pairEntry, hp]
  · simp only [pairEntry, dite_eq_left hp]
    exact hagree _ (card_pair hp)

private theorem cubeDeg_sum_le {I : Type} {s : Finset I}
    {g : I → Bits w → F2} {d : ℕ} (hg : ∀ i ∈ s, cubeDeg (g i) ≤ (d : WithBot ℕ)) :
    cubeDeg (fun x => ∑ i ∈ s, g i x) ≤ (d : WithBot ℕ) := by
  simpa only [one_mul] using cubeDeg_sum_mul_le (fun _ => 1) hg

set_option maxHeartbeats 700000 in
private theorem centreFunction_shift {c : Finset (Fin w)} {pivot : c}
    {A : Matrix (Outside c) (Fin h × c) F2}
    (hA : ∀ v : Bits h, v ≠ 0 → ∀ z : c → F2, z ≠ 0 →
      h ≤ hammingWeight (centreAction pivot A v z))
    (y : QuadraticTable w) :
    cubeDeg (fun x : Bits w => centreFunction pivot A (y + fun u => shift x u.val) +
      ∑ r ∈ shortSubsets (univ \ c) h, centreTerm pivot.val y x r) ≤ ((w - h : ℕ) : WithBot ℕ) := by
  classical
  let U := (univ : Finset (Bits h)).erase 0
  let S := shortSubsets (univ : Finset (Outside c)) h
  let L := (univ : Finset (Finset (Outside c))).filter fun r => ¬ r.card < h
  let coeff (v : Bits h) (r : Finset (Outside c)) := ∏ q ∈ r, centreForm pivot A v y q
  let ρ (x : Bits w) := ∑ v ∈ U, ∑ r ∈ L, coeff v r * centrePower pivot A v r x
  have hρ : cubeDeg ρ ≤ ((w - h : ℕ) : WithBot ℕ) := by
    apply cubeDeg_sum_le
    intro v _
    apply cubeDeg_sum_mul_le
    intro r hr
    exact centrePower_degree pivot A v r (le_of_not_gt (mem_filter.mp hr).2)
  have hexp (x : Bits w) :
      centreFunction pivot A (y + fun u => shift x u.val) =
        (∑ v ∈ U, ∑ r ∈ S, coeff v r * cubeMono (univ \ r.map (outsideEmbedding c)) x) + ρ x := by
    unfold centreFunction ρ
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    simp_rw [centreForm_shift]
    rw [Finset.prod_add, powerset_univ,
      ← sum_filter_add_sum_filter_not univ (fun r : Finset (Outside c) => r.card < h)]
    have hS : (univ.filter fun r : Finset (Outside c) => r.card < h) = S := by
      simp only [S, shortSubsets, powerset_univ]
    rw [hS]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hv' : v ≠ 0 := ne_of_mem_erase hv
    have hr' : r.card < h := (mem_filter.mp hr).2
    exact congrArg (coeff v r * ·) (centrePower_small (hA v hv') r hr' x)
  have hsmall (x : Bits w) :
      (∑ v ∈ U, ∑ r ∈ S, coeff v r * cubeMono (univ \ r.map (outsideEmbedding c)) x) =
        ∑ r ∈ shortSubsets (univ \ c) h, centreTerm pivot.val y x r := by
    rw [sum_comm]
    calc
      _ = ∑ r ∈ S, centreTerm pivot.val y x (r.map (outsideEmbedding c)) := by
        refine sum_congr rfl fun r hr => ?_
        rw [← sum_mul, centreTerm]
        exact congrArg (· * cubeMono (univ \ r.map (outsideEmbedding c)) x)
          (sum_seed_prod pivot A y r (mem_filter.mp hr).2)
      _ = _ := sum_shortSubsets_outside c (centreTerm pivot.val y x)
  have heq : (fun x : Bits w => centreFunction pivot A (y + fun u => shift x u.val) +
      ∑ r ∈ shortSubsets (univ \ c) h, centreTerm pivot.val y x r) = ρ := by
    funext x
    rw [hexp, hsmall, add_right_comm, ZModModule.add_self, zero_add]
  rw [heq]
  exact hρ

/-- `lem:centre-shift`. Each small centre set gives the omitted-coordinate terms of the
paper up to a cube polynomial of degree at most `w - h`. -/
theorem exists_centre_shift (pivot : Fin w) (c : Finset (Fin w)) (hp : pivot ∈ c)
    (hc : c.card ≤ h) (hh : 1 ≤ h) (hw : 8 * h ≤ w) :
    ∃ f : QuadraticTable w → F2,
      (∀ y y' : QuadraticTable w, (∀ u, u.val.card = 2 → y u = y' u) → f y = f y') ∧
      ∀ y : QuadraticTable w,
        cubeDeg (fun x : Bits w => f (y + fun u => shift x u.val) +
          ∑ r ∈ shortSubsets (univ \ c) h, centreTerm pivot y x r) ≤ ((w - h : ℕ) : WithBot ℕ) := by
  classical
  have hq : 7 * h ≤ Fintype.card (Outside c) := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_fin]
    omega
  have hc' : Fintype.card c ≤ h := by simpa only [Fintype.card_coe] using hc
  let p : c := ⟨pivot, hp⟩
  obtain ⟨A, hA⟩ := exists_even_centre_code h hh p hc' hq
  exact ⟨centreFunction p A, fun y y' => centreFunction_pairs p A y y',
    fun y => centreFunction_shift hA y⟩

end DesignPIR.Lib.LoglogServers
