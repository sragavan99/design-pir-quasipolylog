import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower

/-! Interpolation of the two coefficient factors at a stage. -/

namespace DesignPIR.Lib.TruncStages

open Finset

theorem stageFieldBasis_apply (j : ℕ) (i : Fin (stageFieldDegree j)) :
    stageFieldBasis j i = stageFieldGenerator j ^ i.val := by
  simp [stageFieldBasis, galoisBasis, stageFieldGenerator]

theorem stageProjection_one (j : ℕ) : stageProjection j 1 = 1 := by
  let i : Fin (stageFieldDegree j) := ⟨0, by unfold stageFieldDegree; omega⟩
  have hi : stageFieldBasis j i = 1 := by rw [stageFieldBasis_apply]; exact pow_zero _
  change (stageFieldBasis j).coord i 1 = 1
  rw [← hi]
  simp

theorem stageProjection_algebraMap (j : ℕ) (b : F2) :
    stageProjection j (algebraMap F2 (StageField j) b) = b := by
  have hb : algebraMap F2 (StageField j) b = b • (1 : StageField j) := by simp [Algebra.smul_def]
  rw [hb, map_smul, stageProjection_one, smul_eq_mul, mul_one]

private noncomputable def evaluatePowerBasisLinear {j : ℕ} (x : StageField j) :
    StageField (j + 1) →ₗ[F2] StageField j :=
  ∑ i : Fin (stageFieldDegree (j + 1)),
    ((stageFieldBasis (j + 1)).coord i).smulRight (x ^ i.val)

private theorem evaluatePowerBasisLinear_apply {j : ℕ} (x : StageField j)
    (c : StageField (j + 1)) :
    evaluatePowerBasisLinear x c = evaluatePowerBasis (stageFieldBasis (j + 1)) x c := by
  simp [evaluatePowerBasisLinear, evaluatePowerBasis, Algebra.smul_def]

/-- The recorded change of entry vector is linear over the binary field. -/
noncomputable def childEntryMap {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels)
    (ρ : Fin labels.count) (side : Bool) : StageEntries (j + 1) →ₗ[F2] StageEntries j :=
  let x : StageField j := if side then (trace.label ρ).2.2.2.val else (trace.label ρ).2.2.1.val
  let M := (stage.entryMap (labels.parent ρ)).restrictScalars F2
  let φ := lagrangeChildMap j (stage.pivot (labels.parent ρ)) side
  LinearMap.pi fun u => (evaluatePowerBasisLinear x).comp ((LinearMap.proj (u.image φ)).comp M)

theorem childEntryMap_apply {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} (trace : TwoChildrenTrace labels)
    (ρ : Fin labels.count) (side : Bool) (y : StageEntries (j + 1)) :
    childEntryMap trace ρ side y = trace.childEntries ρ side y := by
  funext u
  simp only [childEntryMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.restrictScalars_apply, evaluatePowerBasisLinear_apply]
  unfold TwoChildrenTrace.childEntries
  cases trace.label ρ with
  | mk β right => cases right with
    | mk i right => cases right; rfl

private noncomputable def coordinatePolynomial {j : ℕ} (c : StageField (j + 1)) :
    Polynomial (MvPolynomial Unit F2) :=
  ∑ i : Fin (stageFieldDegree (j + 1)), Polynomial.monomial i.val
    (MvPolynomial.C ((stageFieldBasis (j + 1)).coord i c))

private theorem coordinatePolynomial_natDegree_le {j : ℕ} (c : StageField (j + 1)) :
    (coordinatePolynomial c).natDegree ≤ stageFieldDegree (j + 1) - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le ..).trans (by have := i.isLt; omega)

private theorem coordinatePolynomial_eval {j : ℕ} {E : Type} [Field E] [Algebra F2 E]
    (c : StageField (j + 1)) (x : E) :
    (coordinatePolynomial c).eval₂ (MvPolynomial.map (algebraMap F2 E)) (MvPolynomial.C x) =
      MvPolynomial.C (evaluatePowerBasis (stageFieldBasis (j + 1)) x c) := by
  change Polynomial.eval₂RingHom _ _ _ = _
  simp only [coordinatePolynomial, map_sum, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_monomial, MvPolynomial.map_C, ← map_pow, ← map_mul, evaluatePowerBasis]

private theorem evaluatePowerBasis_generator {j : ℕ} (c : StageField (j + 1)) :
    evaluatePowerBasis (stageFieldBasis (j + 1)) (stageFieldGenerator (j + 1)) c = c := by
  simpa only [evaluatePowerBasis, ← stageFieldBasis_apply, ← Algebra.smul_def,
    Module.Basis.coord_apply] using (stageFieldBasis (j + 1)).sum_repr c

private noncomputable def coefficientPolynomial {j : ℕ}
    (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) :
    Polynomial (MvPolynomial Unit F2) :=
  ∑ m ∈ (lagrangeTower j).terms.filter (fun m => m.1 = a), ∏ u ∈ m.2, coordinatePolynomial (z u)

private theorem coefficientPolynomial_natDegree_le (htower : Legacy.Statements.lem_tower)
    {j : ℕ} (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) :
    (coefficientPolynomial a z).natDegree ≤ 2 ^ j * (stageFieldDegree (j + 1) - 1) := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  calc
    _ ≤ ∑ u ∈ m.2, (coordinatePolynomial (z u)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _u ∈ m.2, (stageFieldDegree (j + 1) - 1) :=
      sum_le_sum fun u _ => coordinatePolynomial_natDegree_le (z u)
    _ = _ := by
      have hcard := ((htower j).2.2.2.1 m (mem_filter.mp hm).1).1
      rw [sum_const, nsmul_eq_mul, hcard]
      rfl

private theorem coefficientPolynomial_eval {j : ℕ} {E : Type} [Field E] [Algebra F2 E]
    (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) (x : E) :
    (coefficientPolynomial a z).eval₂ (MvPolynomial.map (algebraMap F2 E)) (MvPolynomial.C x) =
      MvPolynomial.C ((lagrangeTower j).evalAnswerCoefficient a
        (fun u => evaluatePowerBasis (stageFieldBasis (j + 1)) x (z u))) := by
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
    (htower : Legacy.Statements.lem_tower) (hinterp : Statements.lem_interp_functional)
    {j : ℕ} (nodes : Finset (StageField j))
    (hnodes : nodes.card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1))
    (χ : StageField (j + 1) →ₗ[F2] F2) (a : Finset (Fin (lagrangeWidth j)))
    (z : EntryVector (StageField (j + 1)) (Fin (lagrangeWidth j))) :
    χ ((lagrangeTower j).evalAnswerCoefficient a z) =
      ∑ x : nodes, stageProjection j
        (interpolationWeight (stageFieldGenerator (j + 1)) χ nodes x *
          (lagrangeTower j).evalAnswerCoefficient a
            (fun u => evaluatePowerBasis (stageFieldBasis (j + 1)) (x : StageField j) (z u))) := by
  classical
  have hd : (coefficientPolynomial a z).degree < (nodes.card : WithBot ℕ) := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    change (coefficientPolynomial a z).natDegree < nodes.card
    rw [hnodes]
    simpa only [Nat.succ_eq_add_one, add_comm] using
      Nat.lt_succ_of_le (coefficientPolynomial_natDegree_le htower a z)
  have h := hinterp (StageField (j + 1)) (StageField j) (stageFieldGenerator (j + 1)) χ nodes
    Unit (coefficientPolynomial a z) hd
  simp only [coefficientPolynomial_eval, evaluatePowerBasis_generator, applyCoefficientFunctional_C,
    MvPolynomial.map_C, ← map_mul, ← map_sum] at h
  have he := MvPolynomial.C_injective Unit (StageField j) h
  simpa only [map_sum, stageProjection_algebraMap] using congrArg (stageProjection j) he

private theorem split_functional {j : ℕ} (ψ : StageField (j + 1) →ₗ[F2] F2)
    (w a b : StageField (j + 1)) :
    ψ (w * a * b) = ∑ i : Fin (stageFieldDegree (j + 1)),
      (stageFieldBasis (j + 1)).coord i a *
        ψ (w * stageFieldGenerator (j + 1) ^ i.val * b) := by
  classical
  conv_lhs => rw [← (stageFieldBasis (j + 1)).sum_repr a]
  rw [mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, ← Module.Basis.coord_apply,
    stageFieldBasis_apply]

private theorem childLabel_count_le {j : ℕ} {stage : StageExpansionData j}
    {labels : TwoChildrenLabels stage} {trace : TwoChildrenTrace labels} (hs : stage.Valid)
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
  have hn : trace.nodes.card ≤ 2 ^ (2 * j + 4) := by
    have hp := Nat.one_le_two_pow (n := j)
    have hpos : 0 < stageFieldDegree (j + 1) := by simp [stageFieldDegree]
    calc
      trace.nodes.card = 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) := ht.1
      _ ≤ 2 ^ j * stageFieldDegree (j + 1) := by
        calc
          _ ≤ 2 ^ j * (stageFieldDegree (j + 1) - 1) + 2 ^ j := by
            rw [add_comm 1]
            exact Nat.add_le_add_left hp _
          _ = _ := by
            conv_lhs => arg 2; rw [← Nat.mul_one (2 ^ j)]
            rw [← Nat.mul_add, Nat.sub_add_cancel hpos]
      _ ≤ 2 ^ j * 2 ^ (j + 4) := Nat.mul_le_mul_left _ hm
      _ = 2 ^ (2 * j + 4) := by rw [← pow_add]; congr 1; omega
  rw [hcard]
  calc
    _ ≤ 2 ^ ((j + 2) + 8 * (j + 1) * j) * (2 ^ (j + 4) * (2 ^ (2 * j + 4) * 2 ^ (2 * j + 4))) :=
      Nat.mul_le_mul hs.count_le (Nat.mul_le_mul hm (Nat.mul_le_mul hn hn))
    _ ≤ 2 ^ (40 * (j + 1) ^ 2) := by
      simp only [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

private theorem child_expansion
    (htower : Legacy.Statements.lem_tower) (hinterp : Statements.lem_interp_functional)
    {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    {trace : TwoChildrenTrace labels} (hs : stage.Valid) (ht : trace.Valid)
    (ψ : StageField (j + 1) →ₗ[F2] F2) (data : TwoChildrenData labels)
    (hd : trace.MatchesData data ψ)
    (b : Finset (Fin (lagrangeWidth (j + 1)))) (y : StageEntries (j + 1)) :
    ψ ((lagrangeTower (j + 1)).evalAnswerCoefficient b y) =
      ∑ ρ ∈ univ.filter (fun ρ => stage.answerSet (labels.parent ρ) = b),
        data.functional ρ false ((lagrangeTower j).evalAnswerCoefficient
          (stage.childAnswerSet (labels.parent ρ) false) (data.entryMap ρ false y)) *
        data.functional ρ true ((lagrangeTower j).evalAnswerCoefficient
          (stage.childAnswerSet (labels.parent ρ) true) (data.entryMap ρ true y)) := by
  classical
  let z (β : Fin stage.count) (side : Bool) :=
    (stage.entryMap β y).pullback (lagrangeChildMap j (stage.pivot β) side)
  let a (β : Fin stage.count) (side : Bool) := stage.childAnswerSet β side
  let χ (β : Fin stage.count) (i : Fin (stageFieldDegree (j + 1))) (side : Bool) :=
    if side then ψ.comp (LinearMap.mulLeft F2 (stage.weight β * stageFieldGenerator (j + 1) ^ i.val))
    else (stageFieldBasis (j + 1)).coord i
  let factor (β : Fin stage.count) (i : Fin (stageFieldDegree (j + 1))) (side : Bool)
      (x : trace.nodes) :=
    stageProjection j (interpolationWeight (stageFieldGenerator (j + 1)) (χ β i side) trace.nodes x *
      (lagrangeTower j).evalAnswerCoefficient (a β side)
        (fun u => evaluatePowerBasis (stageFieldBasis (j + 1)) (x : StageField j) (z β side u)))
  have hf (β : Fin stage.count) (i : Fin (stageFieldDegree (j + 1))) (side : Bool) :
      χ β i side ((lagrangeTower j).evalAnswerCoefficient (a β side) (z β side)) =
        ∑ x : trace.nodes, factor β i side x :=
    interpolate_coefficient htower hinterp trace.nodes ht.1 (χ β i side) (a β side) (z β side)
  have hρ (ρ : Fin labels.count) (side : Bool) :
      data.functional ρ side ((lagrangeTower j).evalAnswerCoefficient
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
        simp only [TwoChildrenTrace.childFunctional, TwoChildrenTrace.childEntries, hlabel, hβ,
          Bool.false_eq_true, ite_false, ite_true, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          factor, χ, z, a, EntryVector.pullback]
  rw [hs.expansion, map_sum]
  change (∑ β ∈ univ.filter (fun β => stage.answerSet β = b), ψ (stage.weight β *
      (lagrangeTower j).evalAnswerCoefficient (a β false) (z β false) *
      (lagrangeTower j).evalAnswerCoefficient (a β true) (z β true))) = _
  trans ∑ β ∈ univ.filter (fun β => stage.answerSet β = b),
    ∑ i : Fin (stageFieldDegree (j + 1)),
      χ β i false ((lagrangeTower j).evalAnswerCoefficient (a β false) (z β false)) *
      χ β i true ((lagrangeTower j).evalAnswerCoefficient (a β true) (z β true))
  · apply sum_congr rfl
    intro β _
    exact split_functional ψ _ _ _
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
    (htower : Legacy.Statements.lem_tower) (hinterp : Statements.lem_interp_functional)
    {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    {trace : TwoChildrenTrace labels} (hs : stage.Valid) (ht : trace.Valid)
    (ψ : StageField (j + 1) →ₗ[F2] F2) (data : TwoChildrenData labels)
    (hd : trace.MatchesData data ψ) : data.Valid ψ := by
  refine ⟨childLabel_count_le hs ht, ?_, child_expansion htower hinterp hs ht ψ data hd⟩
  intro ρ side u
  dsimp only
  intro y z hyz
  change data.entryMap ρ side y u = data.entryMap ρ side z u
  rw [(hd ρ side).2 y, (hd ρ side).2 z]
  have he := hs.coordinate_support (labels.parent ρ)
    (u.image (lagrangeChildMap j (stage.pivot (labels.parent ρ)) side)) y z hyz
  unfold TwoChildrenTrace.childEntries
  rcases trace.label ρ with ⟨β, i, x₁, x₂⟩
  dsimp only
  exact congrArg (evaluatePowerBasis (stageFieldBasis (j + 1)) _) he

theorem two_children
    (htower : Legacy.Statements.lem_tower) (hinterp : Statements.lem_interp_functional) :
    Legacy.Statements.lem_two_children := by
  classical
  intro j _
  refine ⟨?_, fun _ hs _ _ ht ψ data hd => two_children_valid_of_matches htower hinterp hs ht ψ data hd⟩
  intro nodes hn stage hs
  let key := (Fintype.equivFin (Fin stage.count × Fin (stageFieldDegree (j + 1)) × nodes × nodes)).symm
  let labels : TwoChildrenLabels stage := ⟨_, fun ρ => (key ρ).1⟩
  let trace : TwoChildrenTrace labels := ⟨nodes, key⟩
  have ht : trace.Valid := ⟨hn, fun _ => rfl⟩
  refine ⟨labels, trace, rfl, ht, fun ψ => ?_⟩
  let data : TwoChildrenData labels :=
    ⟨fun ρ side => trace.childFunctional ρ side ψ, childEntryMap trace⟩
  have hd : trace.MatchesData data ψ := fun ρ side => ⟨rfl, childEntryMap_apply trace ρ side⟩
  exact ⟨data, two_children_valid_of_matches htower hinterp hs ht ψ data hd, hd⟩

end DesignPIR.Lib.TruncStages
