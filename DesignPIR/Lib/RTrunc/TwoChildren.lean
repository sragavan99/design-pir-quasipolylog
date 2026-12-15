import DesignPIR.Lib.RTrunc.Common
import DesignPIR.Lib.RTower.Fields

/-! # Interpolation of the two factors in the chosen stage bases -/

namespace DesignPIR.Lib.RTrunc

open Finset

private noncomputable def coordinatePolynomial (choices : LagrangeFieldChoices) {j : ℕ} (c : StageField (j + 1)) :
    Polynomial (MvPolynomial Unit F2) :=
  ∑ i : Fin (stageFieldDegree (j + 1)), Polynomial.monomial i.val
    (MvPolynomial.C ((choices.stageBasis (j + 1)).coord i c))

private theorem coordinatePolynomial_natDegree_le (choices : LagrangeFieldChoices) {j : ℕ} (c : StageField (j + 1)) :
    (coordinatePolynomial choices c).natDegree ≤ stageFieldDegree (j + 1) - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le ..).trans (by have := i.isLt; omega)

private theorem coordinatePolynomial_eval (choices : LagrangeFieldChoices) {j : ℕ} {E : Type} [Field E] [Algebra F2 E]
    (c : StageField (j + 1)) (x : E) :
    (coordinatePolynomial choices c).eval₂ (MvPolynomial.map (algebraMap F2 E)) (MvPolynomial.C x) =
      MvPolynomial.C (evaluatePowerBasis (choices.stageBasis (j + 1)) x c) := by
  change Polynomial.eval₂RingHom _ _ _ = _
  simp only [coordinatePolynomial, map_sum, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_monomial, MvPolynomial.map_C, ← map_pow, ← map_mul, evaluatePowerBasis]

private theorem evaluatePowerBasis_generator (choices : LagrangeFieldChoices) {j : ℕ} (c : StageField (j + 1)) :
    evaluatePowerBasis (choices.stageBasis (j + 1)) ((choices.stage (j + 1)).val.gen) c = c := by
  simpa only [evaluatePowerBasis, ← RTower.stageFieldBasis_apply, ← Algebra.smul_def,
    Module.Basis.coord_apply] using (choices.stageBasis (j + 1)).sum_repr c

private noncomputable def coefficientPolynomial (choices : LagrangeFieldChoices) {j : ℕ}
    (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) :
    Polynomial (MvPolynomial Unit F2) :=
  ∑ m ∈ (lagrangeTowerWith choices j).terms.filter (fun m => m.1 = a), ∏ u ∈ m.2, coordinatePolynomial choices (z u)

private theorem coefficientPolynomial_natDegree_le (htower : Statements.lem_tower)
    (choices : LagrangeFieldChoices) {j : ℕ} (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) :
    (coefficientPolynomial choices a z).natDegree ≤ 2 ^ j * (stageFieldDegree (j + 1) - 1) := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  calc
    _ ≤ ∑ u ∈ m.2, (coordinatePolynomial choices (z u)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _u ∈ m.2, (stageFieldDegree (j + 1) - 1) :=
      sum_le_sum fun u _ => coordinatePolynomial_natDegree_le choices (z u)
    _ = _ := by
      have hcard := ((htower choices j).2.2.2.1 m (mem_filter.mp hm).1).1
      rw [sum_const, nsmul_eq_mul, hcard]
      rfl

private theorem coefficientPolynomial_eval (choices : LagrangeFieldChoices) {j : ℕ} {E : Type} [Field E] [Algebra F2 E]
    (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) (x : E) :
    (coefficientPolynomial choices a z).eval₂ (MvPolynomial.map (algebraMap F2 E)) (MvPolynomial.C x) =
      MvPolynomial.C ((lagrangeTowerWith choices j).evalAnswerCoefficient a
        (fun u => evaluatePowerBasis (choices.stageBasis (j + 1)) x (z u))) := by
  change Polynomial.eval₂RingHom _ _ _ = _
  simp only [coefficientPolynomial, MLPoly.evalAnswerCoefficient, map_sum, map_prod,
    Polynomial.coe_eval₂RingHom, coordinatePolynomial_eval]

private theorem applyCoefficientFunctional_C {K : Type} [Field K] [Algebra F2 K]
    (χ : K →ₗ[F2] F2) (c : K) :
    applyCoefficientFunctional (σ := Unit) χ (MvPolynomial.C c) = MvPolynomial.C (χ c) := by
  rw [applyCoefficientFunctional, MvPolynomial.C_apply, ← MvPolynomial.single_eq_monomial]
  change (Finsupp.single (0 : Unit →₀ ℕ) c).sum (fun n d => MvPolynomial.monomial n (χ d)) = _
  rw [Finsupp.sum_single_index (by simp), ← MvPolynomial.C_apply]

open Classical in
/-- Apply the interpolation identity with constant coefficients in the auxiliary variables. -/
private theorem interpolate_coefficient
    (htower : Statements.lem_tower) (hinterp : Statements.lem_interp_functional)
    (choices : LagrangeFieldChoices) {j : ℕ} (nodes : Finset (StageField j))
    (hnodes : nodes.card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1))
    (χ : StageField (j + 1) →ₗ[F2] F2) (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) :
    χ ((lagrangeTowerWith choices j).evalAnswerCoefficient a z) =
      ∑ x : nodes, choices.stageProjection j
        (interpolationWeight ((choices.stage (j + 1)).val.gen) χ nodes x *
          (lagrangeTowerWith choices j).evalAnswerCoefficient a
            (fun u => evaluatePowerBasis (choices.stageBasis (j + 1)) (x : StageField j) (z u))) := by
  classical
  have hd : (coefficientPolynomial choices a z).degree < (nodes.card : WithBot ℕ) := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    change (coefficientPolynomial choices a z).natDegree < nodes.card
    rw [hnodes]
    simpa only [Nat.succ_eq_add_one, add_comm] using
      Nat.lt_succ_of_le (coefficientPolynomial_natDegree_le htower choices a z)
  have h := hinterp (StageField (j + 1)) (StageField j) ((choices.stage (j + 1)).val.gen) χ nodes
    Unit (coefficientPolynomial choices a z) hd
  simp only [coefficientPolynomial_eval, evaluatePowerBasis_generator, applyCoefficientFunctional_C,
    MvPolynomial.map_C, ← map_mul, ← map_sum] at h
  have he := MvPolynomial.C_injective Unit (StageField j) h
  simpa only [map_sum, RTower.stageProjection_algebraMap] using congrArg (choices.stageProjection j) he

private theorem split_functional (choices : LagrangeFieldChoices) {j : ℕ} (ψ : StageField (j + 1) →ₗ[F2] F2)
    (w a b : StageField (j + 1)) :
    ψ (w * a * b) = ∑ i : Fin (stageFieldDegree (j + 1)),
      (choices.stageBasis (j + 1)).coord i a *
        ψ (w * (choices.stage (j + 1)).val.gen ^ i.val * b) := by
  classical
  conv_lhs => rw [← (choices.stageBasis (j + 1)).sum_repr a]
  rw [mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, ← Module.Basis.coord_apply,
    RTower.stageFieldBasis_apply]

private theorem childLabel_count_le {choices : LagrangeFieldChoices} {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} {trace : TwoChildrenTrace labels} (hs : stage.ValidWith choices)
    (ht : trace.Valid) : labels.count ≤ 2 ^ (40 * (j + 1) ^ 2) := by
  classical
  have hcard := Fintype.card_congr trace.label
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at hcard
  have hm : stageFieldDegree (j + 1) ≤ 2 ^ (j + 4) := by
    calc
      stageFieldDegree (j + 1) = 4 * (j + 2) := by simp [stageFieldDegree]
      _ ≤ 4 * 2 ^ (j + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (j + 4) := by
        rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← pow_add]
        congr 1
        omega
  have hn : trace.nodes.card ≤ 2 ^ (2 * j + 4) :=
    ht.1.trans_le (Summaries.childNodeCount_le j)
  rw [hcard]
  calc
    _ ≤ 2 ^ ((j + 2) + 8 * (j + 1) * j) * (2 ^ (j + 4) * (2 ^ (2 * j + 4) * 2 ^ (2 * j + 4))) :=
      Nat.mul_le_mul hs.count_le (Nat.mul_le_mul hm (Nat.mul_le_mul hn hn))
    _ ≤ 2 ^ (40 * (j + 1) ^ 2) := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

private theorem child_expansion
    (htower : Statements.lem_tower) (hinterp : Statements.lem_interp_functional)
    (choices : LagrangeFieldChoices) {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    {trace : TwoChildrenTrace labels} (hs : stage.ValidWith choices) (ht : trace.Valid)
    (ψ : StageField (j + 1) →ₗ[F2] F2) (data : TwoChildrenData labels)
    (hd : trace.MatchesDataWith choices data ψ)
    (b : Finset (Fin (lagrangeWidth (j + 1)))) (y : StageEntries (j + 1)) :
    ψ ((lagrangeTowerWith choices (j + 1)).evalAnswerCoefficient b y) =
      ∑ ρ ∈ univ.filter (fun ρ => stage.answerSet (labels.parent ρ) = b),
        data.functional ρ false ((lagrangeTowerWith choices j).evalAnswerCoefficient
          (stage.childAnswerSet (labels.parent ρ) false) (data.entryMap ρ false y)) *
        data.functional ρ true ((lagrangeTowerWith choices j).evalAnswerCoefficient
          (stage.childAnswerSet (labels.parent ρ) true) (data.entryMap ρ true y)) := by
  classical
  let z (β : Fin stage.count) (side : Bool) :=
    (stage.entryMap β y).pullback (lagrangeChildMap j (stage.pivot β) side)
  let a (β : Fin stage.count) (side : Bool) := stage.childAnswerSet β side
  let χ (β : Fin stage.count) (i : Fin (stageFieldDegree (j + 1))) (side : Bool) :=
    if side then ψ.comp (LinearMap.mulLeft F2 (stage.weight β * (choices.stage (j + 1)).val.gen ^ i.val))
    else (choices.stageBasis (j + 1)).coord i
  let factor (β : Fin stage.count) (i : Fin (stageFieldDegree (j + 1))) (side : Bool)
      (x : trace.nodes) :=
    choices.stageProjection j (interpolationWeight ((choices.stage (j + 1)).val.gen) (χ β i side) trace.nodes x *
      (lagrangeTowerWith choices j).evalAnswerCoefficient (a β side)
        (fun u => evaluatePowerBasis (choices.stageBasis (j + 1)) (x : StageField j) (z β side u)))
  have hf (β : Fin stage.count) (i : Fin (stageFieldDegree (j + 1))) (side : Bool) :
      χ β i side ((lagrangeTowerWith choices j).evalAnswerCoefficient (a β side) (z β side)) =
        ∑ x : trace.nodes, factor β i side x :=
    interpolate_coefficient htower hinterp choices trace.nodes ht.1 (χ β i side) (a β side) (z β side)
  have hρ (ρ : Fin labels.count) (side : Bool) :
      data.functional ρ side ((lagrangeTowerWith choices j).evalAnswerCoefficient
        (a (labels.parent ρ) side) (data.entryMap ρ side y)) =
        factor (trace.label ρ).1 (trace.label ρ).2.1 side
          (if side then (trace.label ρ).2.2.2 else (trace.label ρ).2.2.1) := by
    rw [(hd ρ side).1, (hd ρ side).2 y]
    have hβ := ht.2 ρ
    cases hlabel : trace.label ρ with
    | mk β tail =>
      rcases tail with ⟨i, x₁, x₂⟩
      rw [hlabel] at hβ
      cases side <;>
        simp only [TwoChildrenTrace.childFunctionalWith, TwoChildrenTrace.childEntriesWith, hlabel, hβ,
          Bool.false_eq_true, ite_false, ite_true, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          factor, χ, z, a, EntryVector.pullback]
  rw [hs.expansion, map_sum]
  change (∑ β ∈ univ.filter (fun β => stage.answerSet β = b), ψ (stage.weight β *
      (lagrangeTowerWith choices j).evalAnswerCoefficient (a β false) (z β false) *
      (lagrangeTowerWith choices j).evalAnswerCoefficient (a β true) (z β true))) = _
  trans ∑ β ∈ univ.filter (fun β => stage.answerSet β = b),
    ∑ i : Fin (stageFieldDegree (j + 1)),
      χ β i false ((lagrangeTowerWith choices j).evalAnswerCoefficient (a β false) (z β false)) *
      χ β i true ((lagrangeTowerWith choices j).evalAnswerCoefficient (a β true) (z β true))
  · apply sum_congr rfl
    intro β _
    exact split_functional choices ψ _ _ _
  simp_rw [hf, sum_mul, mul_sum]
  simp only [sum_filter]
  rw [Fintype.sum_equiv trace.label _ (fun r => if stage.answerSet r.1 = b then
    factor r.1 r.2.1 false r.2.2.1 * factor r.1 r.2.1 true r.2.2.2 else 0) (by
    intro ρ
    rw [ht.2 ρ]
    by_cases hb : stage.answerSet (trace.label ρ).1 = b
    · rw [ite_eq_left hb, ite_eq_left hb]
      exact congrArg₂ (· * ·) (by simpa only [a, ht.2 ρ, Bool.false_eq_true, ite_false] using hρ ρ false)
        (by simpa only [a, ht.2 ρ, ite_true] using hρ ρ true)
    · simp only [hb, ite_false])]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro β _
  by_cases hb : stage.answerSet β = b
  · simp only [hb, ite_true]
  · simp only [hb, ite_false, sum_const_zero]

theorem two_children_valid_of_matches
    (htower : Statements.lem_tower) (hinterp : Statements.lem_interp_functional)
    (choices : LagrangeFieldChoices) {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    {trace : TwoChildrenTrace labels} (hs : stage.ValidWith choices) (ht : trace.Valid)
    (ψ : StageField (j + 1) →ₗ[F2] F2) (data : TwoChildrenData labels)
    (hd : trace.MatchesDataWith choices data ψ) : data.ValidWith choices ψ := by
  refine ⟨childLabel_count_le hs ht, ?_, child_expansion htower hinterp choices hs ht ψ data hd⟩
  intro ρ side u
  dsimp only
  intro y z hyz
  change data.entryMap ρ side y u = data.entryMap ρ side z u
  rw [(hd ρ side).2 y, (hd ρ side).2 z]
  have he := hs.coordinate_support (labels.parent ρ)
    (u.image (lagrangeChildMap j (stage.pivot (labels.parent ρ)) side)) y z hyz
  unfold TwoChildrenTrace.childEntriesWith
  rcases trace.label ρ with ⟨β, i, x₁, x₂⟩
  dsimp only
  exact congrArg (evaluatePowerBasis (choices.stageBasis (j + 1)) _) he

theorem two_children (tower : Statements.lem_tower) (interp : Statements.lem_interp_functional) :
    Statements.lem_two_children := by
  classical
  intro choices j hj
  have hexists (nodes : Finset (StageField j))
      (hn : nodes.card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1))
      (stage : StageExpansionData j) (hs : stage.ValidWith choices) :
      ∃ (labels : TwoChildrenLabels stage) (trace : TwoChildrenTrace labels),
        trace.nodes = nodes ∧ trace.Valid ∧
          ∀ ψ : StageField (j + 1) →ₗ[F2] F2,
            ∃ data : TwoChildrenData labels,
              data.ValidWith choices ψ ∧ trace.MatchesDataWith choices data ψ := by
    let key := (Fintype.equivFin (Fin stage.count × Fin (stageFieldDegree (j + 1)) × nodes × nodes)).symm
    let labels : TwoChildrenLabels stage := ⟨_, fun ρ => (key ρ).1⟩
    let trace : TwoChildrenTrace labels := ⟨nodes, key⟩
    have ht : trace.Valid := ⟨hn, fun _ => rfl⟩
    refine ⟨labels, trace, rfl, ht, fun ψ => ?_⟩
    let data := childrenDataWith choices trace ψ
    have hd := childrenDataWith_matches choices trace ψ
    exact ⟨data, two_children_valid_of_matches tower interp choices hs ht ψ data hd, hd⟩
  refine ⟨?_, hexists, fun _ hs _ _ ht ψ data hd =>
    two_children_valid_of_matches tower interp choices hs ht ψ data hd⟩
  intro stage hs
  obtain ⟨labels, trace, _, ht, hd⟩ :=
    hexists _ (Summaries.canonicalNodeChoice_valid.2 j hj) stage hs
  exact ⟨labels, trace, ht, hd⟩

end DesignPIR.Lib.RTrunc
