import DesignPIR.Defs.Tower
import DesignPIR.Lib.Barrier.Bound
import DesignPIR.Lib.BooleanCube.Designs

/-! The two support bounds for a gap-one lowering, and the transfer of isolated positions. -/

namespace DesignPIR.Lib.TowerRows

open Finset Lib.Barrier Lib.BooleanCube Lib.Lowering

noncomputable section

variable {X K : Type} [DecidableEq X] [Field K] [Algebra F2 K]

/-- A query in a gap-one row adjoins at most one answer position. -/
theorem mem_loweringRow_one_iff {a u v : Finset X} :
    v ∈ loweringRow u a 1 ↔ v = u ∨ ∃ p ∈ a, v = insert p u := by
  constructor
  · intro hv
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
    obtain ⟨hsub, hcard⟩ := mem_filter.mp hs
    by_cases h : s.Nonempty
    · obtain ⟨p, hp⟩ := h
      have hs : s = {p} :=
        eq_singleton_iff_unique_mem.mpr ⟨hp, fun _ hq => card_le_one_iff.mp hcard hq hp⟩
      exact Or.inr ⟨p, mem_powerset.mp hsub hp, by rw [hs, union_comm, singleton_union]⟩
    · exact Or.inl (by rw [not_nonempty_iff_eq_empty.mp h, union_empty])
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact mem_loweringRow_self _ _ _
    · exact insert_mem_loweringRow_one _ _ hp

/-- Away from the answer set, a row member agrees with the original query set. -/
theorem mem_iff_mem_of_mem_loweringRow_one {a u v : Finset X} {p : X}
    (hv : v ∈ loweringRow u a 1) (hp : p ∉ a) : p ∈ v ↔ p ∈ u := by
  rcases mem_loweringRow_one_iff.mp hv with rfl | ⟨q, hq, rfl⟩
  · rfl
  · have hne : p ≠ q := fun h => hp (h ▸ hq)
    simp [hne]

/-- An isolated position distinguishes the row of its query set from every other row. -/
theorem disjoint_loweringRow_one {a u v : Finset X} {S : Finset (Finset X)}
    (hS : HasIsolatedPositions a S) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    Disjoint (loweringRow u a 1) (loweringRow v a 1) := by
  apply disjoint_left.mpr
  intro r hru hrv
  obtain ⟨p, _, hu, hp, hother⟩ := hS u hu
  exact hother v hv hne.symm <|
    (mem_iff_mem_of_mem_loweringRow_one hrv hp).mp
      ((mem_iff_mem_of_mem_loweringRow_one hru hp).mpr hu)

private def ChoosesRows (a : Finset X) (S T : Finset (Finset X)) : Prop :=
  ∃ v : Finset X → Finset X, S.image v = T ∧ ∀ u ∈ S, v u ∈ loweringRow u a 1

private theorem invariantRow_mem_choosesRows {a u : Finset X} (e : a → K) :
    invariantRow e u ∈ monomialSpan K (fun m => ChoosesRows a {u} m.2) := by
  unfold invariantRow
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · apply fieldMonomial_mem_span
    exact ⟨insert p.1, by simp, by simpa using insert_mem_loweringRow_one u a p.2⟩
  · apply fieldMonomial_mem_span
    exact ⟨id, by simp, by simpa using mem_loweringRow_self u a 1⟩

private theorem prod_invariantRow_mem_choosesRows {a : Finset X} (e : a → K)
    (S : Finset (Finset X)) :
    (∏ u ∈ S, invariantRow e u) ∈ monomialSpan K (fun m => ChoosesRows a S m.2) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact one_mem_monomialSpan ⟨id, by simp⟩
  | insert u S hu ih =>
    rw [prod_insert hu]
    refine mul_mem_monomialSpan (invariantRow_mem_choosesRows e) ih ?_
    intro m n hm hn
    obtain ⟨v, hv, hvr⟩ := hm
    obtain ⟨w, hw, hwr⟩ := hn
    have heq (b : Finset X) (hb : b ∈ S) : Function.update w u (v u) b = w b := by
      apply Function.update_of_ne
      exact fun h => hu (h ▸ hb)
    refine ⟨Function.update w u (v u), ?_, ?_⟩
    · change (insert u S).image _ = m.2 ∪ n.2
      rw [image_insert, image_congr heq, Function.update_self, hw, ← hv, image_singleton,
        singleton_union]
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simpa only [Function.update_self] using hvr b (mem_singleton_self b)
      · rw [heq b hb]
        exact hwr _ hb

private theorem gapOneFieldPolynomial_mem_choosesRows {w : ℕ} (a : Finset (Fin w))
    (ha : 0 < a.card) (S : Finset (Finset (Fin w))) :
    gapOneFieldPolynomial a ha S ∈
      monomialSpan (GaloisField 2 a.card) (fun m => ChoosesRows a S m.2) := by
  unfold gapOneFieldPolynomial
  apply Submodule.add_mem
  · apply fieldMonomial_mem_span
    exact ⟨id, image_id, fun u _ => mem_loweringRow_self u a 1⟩
  · refine mul_mem_monomialSpan (packedAnswer_pow_mem_entryBound _ _ Set.univ)
      (prod_invariantRow_mem_choosesRows _ _) ?_
    intro m n hm hn
    have hempty := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm.2)
    simpa only [hempty, empty_union] using hn

private theorem projected_term_mem [Fintype X] {p : CubeMonomial X → Prop} {f : CubeFn X K}
    (hf : f ∈ monomialSpan K p) (π : K →ₗ[F2] F2) {m : CubeMonomial X}
    (hm : m ∈ MLPoly.terms (fun l y => π (f l y))) : p m := by
  by_contra hp
  have hker : monomialSpan K p ≤ LinearMap.ker (fieldCoeff (K := K) m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩
    have hne : m ≠ n := by rintro rfl; exact hp hn
    apply LinearMap.mem_ker.mpr
    change (∑ a ∈ m.1.powerset, ∑ S ∈ m.2.powerset,
      algebraMap F2 K (monomial n.1 n.2 (ind a) (ind S))) = 0
    simp_rw [← map_sum]
    change algebraMap F2 K ((monomial n.1 n.2).coeff m.1 m.2) = 0
    rw [coeff_monomial, ite_eq_right hne, map_zero]
  have hz : fieldCoeff (K := K) m f = 0 := hker hf
  have hmap : MLPoly.coeff (fun l y => π (f l y)) m.1 m.2 = π (fieldCoeff m f) := by
    change (∑ a ∈ m.1.powerset, ∑ S ∈ m.2.powerset, π (f (ind a) (ind S))) = π
      (∑ a ∈ m.1.powerset, ∑ S ∈ m.2.powerset, f (ind a) (ind S))
    simp only [map_sum]
  rw [hz, map_zero] at hmap
  exact (Finset.mem_filter.mp hm).2 hmap

/-- Every monomial of the projected polynomial takes one query set from each original row. -/
theorem exists_image_of_mem_gapOneLowering_terms {w : ℕ} {a : Finset (Fin w)}
    {ha : 0 < a.card} {S : Finset (Finset (Fin w))} {m : CubeMonomial (Fin w)}
    (hm : m ∈ (gapOneLowering a ha S).terms) :
    ∃ v : Finset (Fin w) → Finset (Fin w), S.image v = m.2 ∧
      ∀ u ∈ S, v u ∈ loweringRow u a 1 :=
  projected_term_mem (gapOneFieldPolynomial_mem_choosesRows a ha S) (loweringProjection a ha) hm

private theorem entryFunction_mem_answerBound_zero [Fintype X] (a : Finset X)
    (g : (Finset X → F2) → K) :
    (fun (_ : X → F2) y => g y) ∈ monomialSpan K (AnswerBound a 0) := by
  have h : (fun (_ : X → F2) y => g y) =
      ∑ S : Finset (Finset X), cubeCoeff g S • fieldMonomial K (∅, S) := by
    funext l y
    simp only [Finset.sum_apply, Pi.smul_apply, fieldMonomial, monomial, Finset.prod_empty, one_mul]
    simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply, cubeMono, smul_eq_mul, mul_comm]
      using eq_sum_cubeMono_smul_cubeCoeff g y
  rw [h]
  apply Submodule.sum_mem
  intro S _
  exact Submodule.smul_mem _ _ (fieldMonomial_mem_span (by simp [AnswerBound]))

/-- Expansion around the binary query entries, with the full answer monomial canceled. -/
private theorem gapOneFieldPolynomial_eq_sum {w : ℕ} (a : Finset (Fin w))
    (ha : 0 < a.card) (S : Finset (Finset (Fin w))) (hS : S.card ≤ 2 ^ a.card - 1) :
    gapOneFieldPolynomial a ha S =
      (fun _ y => ∏ u ∈ S, algebraMap F2 (GaloisField 2 a.card) (y u)) +
      ∑ T ∈ S.powerset.erase ∅,
        packedAnswer (loweringBasis a ha) ^ (2 ^ a.card - 1 - T.card) *
          (fun _ y => (∏ u ∈ T, rowSum (loweringBasis a ha) u 0 y) *
            ∏ u ∈ S \ T, algebraMap F2 (GaloisField 2 a.card) (y u)) := by
  let K := GaloisField 2 a.card
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ a.card := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 a.card ha.ne']
  funext l y
  let e := loweringBasis a ha
  let Q : ℕ := 2 ^ a.card - 1
  let t := packedAnswer e l y
  let b := fun u => algebraMap F2 (GaloisField 2 a.card) (y u)
  let z := fun u => rowSum e u 0 y
  have hterm : fieldMonomial K (a, S) l y = (1 + t ^ Q) * ∏ u ∈ S, b u := by
    change (algebraMap F2 K) (shift l a * ∏ u ∈ S, y u) = _
    rw [map_mul, packedAnswer_indicator ha hcard e, map_prod]
  have hrow (u) : invariantRow e u l y = z u + b u * t := by
    rw [invariantRow_eq_rowSum_add]
    simp only [z, b, t, rowSum_apply]
  have hprod :
      t ^ (Q - S.card) * ∏ u ∈ S, invariantRow e u l y =
        ∑ T ∈ S.powerset, t ^ (Q - T.card) * ((∏ u ∈ T, z u) * ∏ u ∈ S \ T, b u) := by
    simp_rw [hrow]
    rw [prod_add, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have hsd := card_sdiff_of_subset (mem_powerset.mp hT)
    have hexp : Q - S.card + (S \ T).card = Q - T.card := by
      have hle := card_le_card (mem_powerset.mp hT)
      omega
    rw [prod_mul_distrib, prod_const, ← hexp, pow_add]
    ac_rfl
  simp only [gapOneFieldPolynomial, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply,
    Finset.sum_apply]
  change fieldMonomial K (a, S) l y + (t ^ (Q - S.card) * ∏ u ∈ S, invariantRow e u l y) =
    (∏ u ∈ S, b u) + ∑ T ∈ S.powerset.erase ∅, t ^ (Q - T.card) *
      ((∏ u ∈ T, z u) * ∏ u ∈ S \ T, b u)
  rw [hterm, hprod, ← sum_erase_add _ _ (empty_mem_powerset S)]
  simp only [card_empty, Nat.sub_zero, prod_empty, sdiff_empty, one_mul]
  let c := ∏ u ∈ S, b u
  let r := ∑ T ∈ S.powerset.erase ∅, t ^ (Q - T.card) * ((∏ u ∈ T, z u) * ∏ u ∈ S \ T, b u)
  change (1 + t ^ Q) * c + (r + t ^ Q * c) = c + r
  calc
    _ = c + r + (t ^ Q * c + t ^ Q * c) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem gapOneFieldPolynomial_mem_answerBound {w : ℕ} (a : Finset (Fin w))
    (ha : 0 < a.card) (S : Finset (Finset (Fin w))) (hS : S.card ≤ 2 ^ a.card - 1) :
    gapOneFieldPolynomial a ha S ∈
      monomialSpan (GaloisField 2 a.card) (AnswerBound a (a.card - 1)) := by
  rw [gapOneFieldPolynomial_eq_sum a ha S hS]
  apply Submodule.add_mem
  · exact monomialSpan_mono (fun _ hm => ⟨hm.1, hm.2.trans (Nat.zero_le _)⟩)
      (entryFunction_mem_answerBound_zero a _)
  · apply Submodule.sum_mem
    intro T hT
    obtain ⟨hne, hT⟩ := mem_erase.mp hT
    have hle := (card_le_card (mem_powerset.mp hT)).trans hS
    have hpos : 0 < 2 ^ a.card := by positivity
    have hlt : T.card < 2 ^ a.card := by omega
    have hwt := wt_complement_add a.card T.card hlt
    have hwtpos : 0 < wt T.card := wt_pos (by simpa using hne)
    have hcap : wt (2 ^ a.card - 1 - T.card) + 0 ≤ a.card - 1 := by omega
    refine monomialSpan_mono (fun _ hm => ⟨hm.1, hm.2.trans hcap⟩)
      (mul_mem_monomialSpan (packedAnswer_pow_mem_answerBound (loweringBasis a ha) _)
        (entryFunction_mem_answerBound_zero a _) (answerBound_union _ 0))

/-- Every monomial of a gap-one lowering uses a proper subset of the original answer set. -/
theorem ssubset_of_mem_gapOneLowering_terms {w : ℕ} {a : Finset (Fin w)}
    {ha : 0 < a.card} {S : Finset (Finset (Fin w))} {m : CubeMonomial (Fin w)}
    (hS : S.card ≤ 2 ^ a.card - 1) (hm : m ∈ (gapOneLowering a ha S).terms) : m.1 ⊂ a := by
  have h : AnswerBound a (a.card - 1) m :=
    projected_term_mem (gapOneFieldPolynomial_mem_answerBound a ha S hS)
      (loweringProjection a ha) hm
  refine Finset.ssubset_iff_subset_ne.mpr ⟨h.1, ?_⟩
  intro heq
  have hcard := h.2
  rw [heq] at hcard
  omega

private theorem loweringProjection_algebraMap {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (b : F2) : loweringProjection a ha (algebraMap F2 (GaloisField 2 a.card) b) = b := by
  have hone : loweringBasis a ha (a.orderIsoOfFin rfl ⟨0, ha⟩) = 1 := by
    simp only [loweringBasis, galoisBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
      finCongr_symm_apply_coe]
    let f := (a.orderIsoOfFin rfl).toEquiv
    change (galoisPowerBasis a.card).1.gen ^ (f.symm (f ⟨0, ha⟩)).val = 1
    rw [Equiv.symm_apply_apply, pow_zero]
  rcases Lowering.bit_eq_zero_or_one b with rfl | rfl
  · rw [map_zero, map_zero]
  · rw [map_one, ← hone, loweringProjection, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The invariant summand cancels in the Boolean shift difference. -/
theorem diff_gapOneLowering {w : ℕ} (a : Finset (Fin w)) (ha : 0 < a.card)
    (S : Finset (Finset (Fin w))) : diff (gapOneLowering a ha S) = diff (monomial a S) := by
  funext l y
  simp only [diff, gapOneLowering, gapOneFieldPolynomial, Pi.add_apply, Pi.mul_apply,
    Pi.pow_apply, Finset.prod_apply, packedAnswer_apply, invariantRow_shift, map_add,
    fieldMonomial, loweringProjection_algebraMap]
  generalize monomial a S l (y + shift l) = x
  generalize monomial a S l y = z
  generalize loweringProjection a ha _ = c
  calc
    (x + c) + (z + c) = x + z + (c + c) := by ac_rfl
    _ = x + z := by rw [CharTwo.add_self_eq_zero, add_zero]

end

end DesignPIR.Lib.TowerRows
