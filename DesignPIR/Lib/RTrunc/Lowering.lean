import DesignPIR.Lib.RTower.Lowering
import DesignPIR.Lib.RTower.Fields
import DesignPIR.Lib.TruncInterp.Cube
import DesignPIR.Lib.TruncInterp.LoweringData
import DesignPIR.Lib.Barrier.Bound
import DesignPIR.Lib.Summaries.NodeChoice
import DesignPIR.Statements.Tower
import DesignPIR.Statements.Truncation

/-! # Lowering interpolation in a chosen primitive power basis -/

namespace DesignPIR.Lib.RTrunc

open Finset TruncInterp
open scoped Polynomial

noncomputable section

/-- The complemented answer bits packed in the field of a lowering. -/
def loweringAlphaWith {w : ℕ} (a s : Finset (Fin w)) (ha : 0 < a.card) (B : PrimitivePowerBasis a.card) :
    GaloisField 2 a.card :=
  ∑ p : a, if (p : Fin w) ∈ s then 0 else loweringBasisWith a ha B p

open Classical in
/-- The prescribed weights and maps for a set of interpolation nodes. -/
def loweringDataWith {j : ℕ} (choices : LagrangeFieldChoices) (nodes : Finset (StageField j)) : LoweringInterpolationData j where
  nodes := nodes
  weight a s x :=
    if ha : 0 < a.card then
      let B := choices.lowering a.card
      interpolationWeight B.val.gen (loweringProjectionWith a ha B) nodes x *
        evaluatePowerBasis (B.orderedBasis ha) (x : StageField j)
          (loweringAlphaWith a s ha B ^ (2 ^ a.card - 1 - 2 ^ j))
    else 0
  entryMap a s x := loweringEntryMap a s (x : StageField j)

theorem loweringDataWith_followsFormula {j ℓ : ℕ} (choices : LagrangeFieldChoices)
    (nodes : Finset (StageField j)) :
    (loweringDataWith choices nodes).FollowsFormulaWith choices ℓ := by
  intro a _ ha b _ s _ x
  refine ⟨?_, fun y u => loweringEntryMap_apply a s (x : StageField j) y u⟩
  simp only [loweringDataWith, dite_eq_left ha, loweringAlphaWith]

private theorem interpolate_scalar {K E : Type} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] [DecidableEq E]
    (θ : K) (ψ : K →ₗ[F2] F2) (nodes : Finset E) (g : Polynomial F2)
    (hg : g.natDegree < nodes.card) :
    algebraMap F2 E (ψ (g.eval₂ (algebraMap F2 K) θ)) =
      ∑ x : nodes, interpolationWeight θ ψ nodes x * g.eval₂ (algebraMap F2 E) (x : E) := by
  simp_rw [Polynomial.eval₂_eq_sum_range' _ hg, map_sum,
    ← Algebra.smul_def (R := F2) (A := K), map_smul, smul_eq_mul, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← sum_interpolationWeight_mul_pow θ ψ nodes (mem_range.mp hi), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private def powerBasisPolynomial {K : Type} [Field K] [Algebra F2 K] {n : ℕ}
    (B : Module.Basis (Fin n) F2 K) (c : K) : Polynomial F2 :=
  ∑ i : Fin n, Polynomial.C (B.coord i c) * Polynomial.X ^ i.val

private theorem powerBasisPolynomial_natDegree_le {K : Type} [Field K] [Algebra F2 K] {n : ℕ}
    (B : Module.Basis (Fin n) F2 K) (c : K) :
    (powerBasisPolynomial B c).natDegree ≤ n - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem eval₂_powerBasisPolynomial {K E : Type} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] {n : ℕ} (B : Module.Basis (Fin n) F2 K) (x : E) (c : K) :
    (powerBasisPolynomial B c).eval₂ (algebraMap F2 E) x = evaluatePowerBasis B x c := by
  simp [powerBasisPolynomial, evaluatePowerBasis, Polynomial.eval₂_finsetSum]

private theorem eval₂_powerBasisPolynomial_atGenerator {w : ℕ}
    (a : Finset (Fin w)) (ha : 0 < a.card) (B : PrimitivePowerBasis a.card)
    (c : GaloisField 2 a.card) :
    (powerBasisPolynomial (B.orderedBasis ha) c).eval₂ (algebraMap F2 _) B.val.gen = c := by
  rw [eval₂_powerBasisPolynomial, evaluatePowerBasis]
  simpa only [RTower.orderedBasis_apply, Algebra.smul_def, Module.Basis.coord_apply] using
    (B.orderedBasis ha).sum_repr c

private theorem rowPolynomial_natDegree_le {w : ℕ} (a : Finset (Fin w))
    (s u : Finset (Fin w)) (z : EntryVector F2 (Fin w)) :
    (∑ i : Fin a.card, let p : Fin w := a.orderIsoOfFin rfl i
      Polynomial.C (z (insert p u) + if p ∈ s then z u else 0) * Polynomial.X ^ i.val :
        Polynomial F2).natDegree ≤ a.card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private def rowPolynomial {w : ℕ} (a s u : Finset (Fin w)) (z : EntryVector F2 (Fin w)) :
    Polynomial F2 :=
  ∑ i : Fin a.card, let p : Fin w := a.orderIsoOfFin rfl i
    Polynomial.C (z (insert p u) + if p ∈ s then z u else 0) * Polynomial.X ^ i.val

private theorem eval₂_rowPolynomial {w : ℕ} {E : Type} [Field E] [Algebra F2 E]
    (a s u : Finset (Fin w)) (z : EntryVector F2 (Fin w)) (x : E) :
    (rowPolynomial a s u z).eval₂ (algebraMap F2 E) x =
      loweringEntryMap a s x (EntryVector.ofBinary z) u := by
  rw [rowPolynomial, Polynomial.eval₂_finsetSum, loweringEntryMap_apply]
  apply sum_congr rfl
  intro i _
  dsimp only
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, map_add, EntryVector.ofBinary]
  split <;> simp_all [mul_comm]

private theorem eval₂_rowPolynomial_atGenerator {w : ℕ} (a s u : Finset (Fin w))
    (ha : 0 < a.card) (B : PrimitivePowerBasis a.card) (z : EntryVector F2 (Fin w)) :
    (rowPolynomial a s u z).eval₂ (algebraMap F2 _) B.val.gen =
      Lowering.invariantRow (loweringBasisWith a ha B) u (ind s) z := by
  rw [eval₂_rowPolynomial, loweringEntryMap_apply, Lowering.invariantRow_apply]
  refine Fintype.sum_equiv (a.orderIsoOfFin rfl).toEquiv _ _ fun i => ?_
  change _ = loweringBasisWith a ha B (a.orderIsoOfFin rfl i) * _
  dsimp only [EntryVector.ofBinary]
  rw [RTower.loweringBasis_apply]
  simp only [ind]
  split <;> simp_all

private theorem loweringAlphaWith_eq_packedAnswer {w : ℕ} (a s : Finset (Fin w))
    (ha : 0 < a.card) (B : PrimitivePowerBasis a.card) (z : EntryVector F2 (Fin w)) :
    loweringAlphaWith a s ha B = Lowering.packedAnswer (loweringBasisWith a ha B) (ind s) z := by
  rw [loweringAlphaWith, Lowering.packedAnswer_apply]
  apply sum_congr rfl
  intro p _
  simp only [ind]
  split
  · rw [map_one, CharTwo.add_self_eq_zero, mul_zero]
  · rw [map_zero, add_zero, mul_one]

theorem interpolate_lowering_on_binary {w : ℕ} {E : Type} [Field E]
    [Algebra F2 E] [DecidableEq E] (a s : Finset (Fin w)) (ha : 0 < a.card)
    (B : PrimitivePowerBasis a.card) (S : Finset (Finset (Fin w))) (nodes : Finset E) (z : EntryVector F2 (Fin w))
    (hnodes : (S.card + 1) * (a.card - 1) < nodes.card) :
    algebraMap F2 E (loweringProjectionWith a ha B
      (loweringAlphaWith a s ha B ^ (2 ^ a.card - 1 - S.card) *
        ∏ u ∈ S, Lowering.invariantRow (loweringBasisWith a ha B) u (ind s) z)) =
      ∑ x : nodes, interpolationWeight B.val.gen (loweringProjectionWith a ha B) nodes x *
        evaluatePowerBasis (B.orderedBasis ha) (x : E)
          (loweringAlphaWith a s ha B ^ (2 ^ a.card - 1 - S.card)) *
        ∏ u ∈ S, loweringEntryMap a s (x : E) (EntryVector.ofBinary z) u := by
  let P := powerBasisPolynomial (B.orderedBasis ha)
    (loweringAlphaWith a s ha B ^ (2 ^ a.card - 1 - S.card))
  let Q := ∏ u ∈ S, rowPolynomial a s u z
  have hP : P.natDegree ≤ a.card - 1 := powerBasisPolynomial_natDegree_le _ _
  have hQ : Q.natDegree ≤ S.card * (a.card - 1) := by
    dsimp only [Q]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    exact (sum_le_sum fun u _ => rowPolynomial_natDegree_le a s u z).trans
      (by simp)
  have hg : (P * Q).natDegree < nodes.card :=
    (Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add hP hQ).trans (by rw [Nat.add_mul, one_mul, add_comm]))).trans_lt hnodes
  have h := interpolate_scalar B.val.gen (loweringProjectionWith a ha B) nodes (P * Q) hg
  have eval_prod {L : Type} [Field L] (f : F2 →+* L) (x : L) :
      Q.eval₂ f x = ∏ u ∈ S, (rowPolynomial a s u z).eval₂ f x :=
    map_prod (Polynomial.eval₂RingHom f x) _ _
  simp only [Polynomial.eval₂_mul, eval_prod, P] at h
  rw [eval₂_powerBasisPolynomial_atGenerator] at h
  have hrows :
      (∏ u ∈ S, (rowPolynomial a s u z).eval₂ (algebraMap F2 _) B.val.gen) =
        ∏ u ∈ S, Lowering.invariantRow (loweringBasisWith a ha B) u (ind s) z :=
    prod_congr rfl (fun u _ => eval₂_rowPolynomial_atGenerator a s u ha B z)
  rw [hrows] at h
  simpa only [eval₂_powerBasisPolynomial, eval₂_rowPolynomial, mul_assoc] using h

private theorem cubeEvaluate_prod_loweringEntryMap {w : ℕ} {E : Type} [Field E]
    [Algebra F2 E] (a s : Finset (Fin w)) (S : Finset (Finset (Fin w))) (x : E)
    (y : EntryVector E (Fin w))
    (hrows : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (loweringRow u a 1) (loweringRow v a 1)) :
    cubeEvaluate y (fun z => ∏ u ∈ S, loweringEntryMap a s x (EntryVector.ofBinary z) u) =
      ∏ u ∈ S, loweringEntryMap a s x y u := by
  classical
  let c (_ : S) (i : Fin a.card × Bool) : E :=
    if i.2 then
      if (a.orderIsoOfFin rfl i.1 : Fin w) ∈ s then x ^ i.1.val else 0
    else x ^ i.1.val
  let v (u : S) (i : Fin a.card × Bool) : Finset (Fin w) :=
    if i.2 then u.1 else insert (a.orderIsoOfFin rfl i.1 : Fin w) u.1
  have hmem (u : S) (i : Fin a.card × Bool) : v u i ∈ loweringRow u.1 a 1 := by
    unfold v
    split
    · exact Barrier.mem_loweringRow_self _ _ _
    · exact Barrier.insert_mem_loweringRow_one _ _ (a.orderIsoOfFin rfl i.1).property
  have hv (d : S → Fin a.card × Bool) : Function.Injective (fun u => v u (d u)) := by
    intro u u' h
    by_contra hne
    have hne' : u.1 ≠ u'.1 := fun h => hne (Subtype.ext h)
    exact disjoint_left.mp (hrows u.1 u.2 u'.1 u'.2 hne') (hmem u (d u))
      (by change v u (d u) = v u' (d u') at h; rw [h]; exact hmem u' (d u'))
  have hprod (t : EntryVector E (Fin w)) :
      (∏ u ∈ S, loweringEntryMap a s x t u) =
        ∏ u : S, ∑ i : Fin a.card × Bool, c u i * t (v u i) := by
    rw [← Finset.prod_attach, attach_eq_univ]
    apply prod_congr rfl
    intro u _
    rw [loweringEntryMap_apply, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [c, v, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all [mul_add, add_comm]
  rw [show (fun z => ∏ u ∈ S, loweringEntryMap a s x (EntryVector.ofBinary z) u) =
    _ from funext (fun z => hprod (EntryVector.ofBinary z)), hprod y]
  exact cubeEvaluate_prod_linear y c v hv

private theorem evalAnswerCoefficient_gap_lowering {j : ℕ}
    (choices : LagrangeFieldChoices)
    (a b : Finset (Fin (lagrangeWidth j))) (ha : 0 < a.card) (hb : b ⊂ a)
    (S : Finset (Finset (Fin (lagrangeWidth j)))) (hS : S.card = 2 ^ j)
    (nodes : Finset (StageField j))
    (hnodes : (S.card + 1) * (a.card - 1) < nodes.card)
    (y : StageEntries j)
    (hrows : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (loweringRow u a 1) (loweringRow v a 1)) :
    let data := loweringDataWith choices nodes
    (gapOneLoweringWith a ha (choices.lowering a.card) S).evalAnswerCoefficient b y =
      ∑ s ∈ b.powerset, ∑ x : data.nodes,
        data.weight a s x * ∏ u ∈ S, data.entryMap a s x y u := by
  classical
  intro data
  have hbinary (z : EntryVector F2 (Fin (lagrangeWidth j))) :
      algebraMap F2 (StageField j) ((gapOneLoweringWith a ha (choices.lowering a.card) S).answerCoefficient b z) =
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * ∏ u ∈ S, data.entryMap a s x (EntryVector.ofBinary z) u := by
    simp only [MLPoly.answerCoefficient, cubeCoeff, map_sum]
    apply sum_congr rfl
    intro s hs
    have hnot : ¬ a ⊆ s := fun h => (ssubset_iff_subset_not_subset.mp hb).2
      (h.trans (mem_powerset.mp hs))
    have hzero :
        Lowering.fieldMonomial (GaloisField 2 a.card) (a, S) (ind s) z = 0 := by
      change algebraMap F2 _ (cubeMono a (ind s) * ∏ u ∈ S, z u) = 0
      rw [BooleanCube.cubeMono_ind, ite_eq_right hnot, zero_mul, map_zero]
    simp only [gapOneLoweringWith, gapOneFieldPolynomialWith, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      Finset.prod_apply]
    rw [hzero, zero_add, ← loweringAlphaWith_eq_packedAnswer]
    simpa only [data, loweringDataWith, dite_eq_left ha, hS] using!
      interpolate_lowering_on_binary a s ha (choices.lowering a.card) S nodes z hnodes
  rw [evalAnswerCoefficient_eq_cubeEvaluate]
  rw [show (fun z => algebraMap F2 (StageField j) ((gapOneLoweringWith a ha (choices.lowering a.card) S).answerCoefficient b z)) =
    _ from funext hbinary, cubeEvaluate_sum]
  apply sum_congr rfl
  intro s _
  rw [cubeEvaluate_sum]
  apply sum_congr rfl
  intro x _
  rw [cubeEvaluate_const_mul]
  exact congrArg (data.weight a s x * ·) (cubeEvaluate_prod_loweringEntryMap a s S
    (x : StageField j) y hrows)

private theorem evalAnswerCoefficient_gap_of_not_ssubset {w : ℕ} {E : Type} [Field E]
    (a b : Finset (Fin w)) (ha : 0 < a.card) (B : PrimitivePowerBasis a.card)
    (S : Finset (Finset (Fin w)))
    (y : EntryVector E (Fin w)) (hb : ¬ b ⊂ a)
    (hterms : ∀ m ∈ (gapOneLoweringWith a ha B S).terms, m.1 ⊂ a) :
    (gapOneLoweringWith a ha B S).evalAnswerCoefficient b y = 0 := by
  apply sum_eq_zero
  intro m hm
  obtain ⟨ht, hmb⟩ := mem_filter.mp hm
  exact (hb (hmb ▸ hterms m ht)).elim

private theorem evalAnswerCoefficient_loweringStep (hGap : Statements.lem_gap_one)
    (choices : LagrangeFieldChoices) (j ℓ : ℕ) (hlo : j + 1 ≤ ℓ) (nodes : Finset (StageField j))
    (hnodes : nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1))
    (F : MLPoly (Fin (lagrangeWidth j)))
    (hF : ∀ m ∈ F.terms, m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2)
    (b : Finset (Fin (lagrangeWidth j))) (hb : b.card < ℓ) (y : StageEntries j) :
    let data := loweringDataWith choices nodes
    (lagrangeLoweringStepWith choices ℓ F).evalAnswerCoefficient b y = F.evalAnswerCoefficient b y +
      ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * F.evalAnswerCoefficient a (data.entryMap a s x y) := by
  classical
  intro data
  let A := univ.filter (fun a : Finset (Fin (lagrangeWidth j)) => b ⊂ a ∧ a.card = ℓ)
  let contribution (a : Finset (Fin (lagrangeWidth j))) (S : Finset (Finset (Fin (lagrangeWidth j)))) :=
    ∑ s ∈ b.powerset, ∑ x : data.nodes, data.weight a s x * ∏ u ∈ S, data.entryMap a s x y u
  have hℓ : 0 < ℓ := by omega
  have hcontrib (m : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j))))
      (hm : m ∈ F.terms) :
      (if h : m.1.card = ℓ ∧ 0 < ℓ then gapOneLoweringWith m.1 (h.1 ▸ h.2) (choices.lowering m.1.card) m.2
        else monomial m.1 m.2).evalAnswerCoefficient b y =
        (if m.1 = b then ∏ u ∈ m.2, y u else 0) +
          ∑ a ∈ A, if m.1 = a then contribution a m.2 else 0 := by
    by_cases hmℓ : m.1.card = ℓ
    · have ha : 0 < m.1.card := hmℓ ▸ hℓ
      have hnotb : m.1 ≠ b := fun h => hb.ne (h ▸ hmℓ)
      have hcard := (hF m hm).1
      have hupper : m.2.card ≤ 2 ^ m.1.card - 1 := by
        rw [hcard, hmℓ]
        have hpow : 2 ^ j < (2 : ℕ) ^ ℓ := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      have hgap := hGap (lagrangeWidth j) m.1 m.2 ha (choices.lowering m.1.card)
        (hcard ▸ Nat.one_le_two_pow) hupper (hF m hm).2
      have ht : m.1.card = ℓ ∧ 0 < ℓ := ⟨hmℓ, hℓ⟩
      simp only [dite_eq_left ht, ite_eq_right hnotb, zero_add]
      by_cases hsub : b ⊂ m.1
      · have hmA : m.1 ∈ A := mem_filter.mpr ⟨mem_univ _, hsub, hmℓ⟩
        rw [sum_eq_single_of_mem m.1 hmA (fun a _ ha => ite_eq_right (Ne.symm ha)), ite_eq_left rfl]
        exact evalAnswerCoefficient_gap_lowering choices m.1 b ha hsub m.2 hcard nodes
          (by rw [hcard, hmℓ, hnodes]; omega) y hgap.2.1
      · have hz : (∑ a ∈ A, if m.1 = a then contribution a m.2 else 0) = 0 := by
          apply sum_eq_zero
          intro a ham
          have hsa := (mem_filter.mp ham).2.1
          exact ite_eq_right (fun h => hsub (by rw [h]; exact hsa))
        rw [hz]
        exact evalAnswerCoefficient_gap_of_not_ssubset m.1 b ha (choices.lowering m.1.card) m.2 y hsub
          (fun k hk => (hgap.2.2 k hk).1)
    · rw [dite_eq_right (fun h => hmℓ h.1), evalAnswerCoefficient_monomial]
      have hz : (∑ a ∈ A, if m.1 = a then contribution a m.2 else 0) = 0 := by
        apply sum_eq_zero
        intro a ham
        have hca := (mem_filter.mp ham).2.2
        exact ite_eq_right (fun h => hmℓ (by rw [h]; exact hca))
      rw [hz, add_zero]
  have hstep : lagrangeLoweringStepWith choices ℓ F = fun l z =>
      ∑ m ∈ F.terms, (if h : m.1.card = ℓ ∧ 0 < ℓ then gapOneLoweringWith m.1 (h.1 ▸ h.2) (choices.lowering m.1.card) m.2
        else monomial m.1 m.2) l z := by
    funext l z
    unfold lagrangeLoweringStepWith
    apply sum_congr rfl
    intro m _
    by_cases hm : m.1.card = ℓ ∧ 0 < ℓ
    · simp only [dite_eq_left hm]
    · simp only [dite_eq_right hm]
  rw [hstep]
  calc
    _ = ∑ m ∈ F.terms, ((if m.1 = b then ∏ u ∈ m.2, y u else 0) +
          (∑ a ∈ A, if m.1 = a then contribution a m.2 else 0)) := by
      rw [evalAnswerCoefficient_sum]
      exact sum_congr rfl hcontrib
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      · rw [MLPoly.evalAnswerCoefficient, sum_filter]
      · rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [← sum_filter]
        simp only [contribution, MLPoly.evalAnswerCoefficient, mul_sum]
        rw [sum_comm (s := F.terms.filter (fun m => m.1 = a))]
        apply sum_congr rfl
        intro s _
        rw [sum_comm]

theorem lowering_data_expansion (hGap : Statements.lem_gap_one) (hTower : Statements.lem_tower)
    (choices : LagrangeFieldChoices) (j ℓ : ℕ) (hlo : j + 1 ≤ ℓ) (hhi : ℓ ≤ 2 * j - 1)
    (nodes : Finset (StageField j)) (hnodes : nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1))
    (b : Finset (Fin (lagrangeWidth j))) (hb : b.card < ℓ) (y : StageEntries j) :
    let data := loweringDataWith choices nodes
    let steps := loweringPrefix j ℓ
    let before := lagrangeStagePolynomialWith choices j steps
    let after := lagrangeStagePolynomialWith choices j (steps + 1)
    after.evalAnswerCoefficient b y = before.evalAnswerCoefficient b y +
      ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * before.evalAnswerCoefficient a (data.entryMap a s x y) := by
  dsimp only
  rw [RTower.lagrangeStagePolynomial_loweringPrefix_succ choices hlo hhi]
  have hj : 0 < j := by omega
  have hsteps : loweringPrefix j ℓ ≤ j - 1 := by unfold loweringPrefix; omega
  exact evalAnswerCoefficient_loweringStep hGap choices j ℓ hlo nodes hnodes _
    ((hTower choices j).2.2.2.2.1 hj _ hsteps) b hb y

/-- The formulas fix the weights and entry maps at every index tested by validity. -/
private theorem lowering_valid_of_formulas (choices : LagrangeFieldChoices) (j ℓ : ℕ) (h1 : j + 1 ≤ ℓ)
    (part1 : ∀ nodes : Finset (StageField j), nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1) →
      ∃ data : LoweringInterpolationData j,
        data.nodes = nodes ∧ data.ValidWith choices ℓ ∧ data.FollowsFormulaWith choices ℓ)
    (data : LoweringInterpolationData j) (hcard : data.nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1))
    (hf : data.FollowsFormulaWith choices ℓ) : data.ValidWith choices ℓ := by
  obtain ⟨⟨n0, w0, M0⟩, hn, hv, hf0⟩ := part1 data.nodes hcard
  obtain ⟨nodes, w, M⟩ := data
  simp only at hn
  subst hn
  have hw : ∀ a (ha : a.card = ℓ) b, b ⊂ a → ∀ s ⊆ b, ∀ x, w a s x = w0 a s x := by
    intro a ha b hb s hs x
    have hpos : 0 < a.card := by omega
    exact (hf a ha hpos b hb s hs x).1.trans (hf0 a ha hpos b hb s hs x).1.symm
  have hM : ∀ a (ha : a.card = ℓ) b, b ⊂ a → ∀ s ⊆ b, ∀ x, M a s x = M0 a s x := by
    intro a ha b hb s hs x
    have hpos : 0 < a.card := by omega
    refine LinearMap.ext fun y => funext fun u => ?_
    exact ((hf a ha hpos b hb s hs x).2 y u).trans ((hf0 a ha hpos b hb s hs x).2 y u).symm
  refine ⟨hv.nodes_card, hv.nodes_card_le, hv.bound_le, ?_, ?_⟩
  · intro a ha b hb s hs x u
    have := hv.coordinate_support a ha b hb s hs x u
    simpa only [hM a ha b hb s hs x] using this
  · intro b hb y
    have key := hv.expansion b hb y
    intro steps before after
    refine key.trans (congrArg (HAdd.hAdd _) ?_)
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.sum_congr rfl fun s hs => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [hw a ha.2 b ha.1 s (Finset.mem_powerset.mp hs) x,
      hM a ha.2 b ha.1 s (Finset.mem_powerset.mp hs) x]

theorem lowering_interp (gap : Statements.lem_gap_one) (tower : Statements.lem_tower) :
    Statements.lem_lowering_interp := by
  intro choices j ℓ hj hlo hhi
  have hexists (nodes : Finset (StageField j))
      (hnodes : nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1)) :
      ∃ data : LoweringInterpolationData j,
        data.nodes = nodes ∧ data.ValidWith choices ℓ ∧ data.FollowsFormulaWith choices ℓ := by
    refine ⟨loweringDataWith choices nodes, rfl, ?_, loweringDataWith_followsFormula choices nodes⟩
    refine ⟨hnodes, hnodes.trans_le (lowering_nodes_card_le hj hhi), lowering_bound_le hj, ?_,
      lowering_data_expansion gap tower choices j ℓ hlo hhi nodes hnodes⟩
    intro a _ b _ s _ x u
    exact loweringEntryMap_dependsOn a s (x : StageField j) u
  obtain ⟨data, _, hv, hf⟩ :=
    hexists _ (Summaries.canonicalNodeChoice_valid.1 j ℓ hj hlo hhi)
  exact ⟨⟨data, hv, hf⟩, hexists, lowering_valid_of_formulas choices j ℓ hlo hexists⟩

end

end DesignPIR.Lib.RTrunc
