import DesignPIR.Defs.Truncation
import DesignPIR.Proofs.lem_boolean_cube
import DesignPIR.Proofs.lem_seed_design

/-! # Sanity checks for interpolation and truncation -/

namespace DesignPIR.Sanity

open Finset

/-- The binary inclusion distinguishes an empty-set entry of one from a singleton entry of zero. -/
example :
    let y : EntryVector F2 (Fin 1) := fun u => if u = ∅ then 1 else 0
    let v : EntryVector (Polynomial F2) (Fin 1) := y.ofBinary
    v ∅ = 1 ∧ v {0} = 0 := by
  simp [EntryVector.ofBinary]

/-- Pullback reads the image of a subset, using the map on positions. -/
example :
    let y : EntryVector F2 (Fin 2) := fun u => if u = {1} then 1 else 0
    y.pullback (fun _ : Fin 1 => 1) {0} = 1 ∧ y.pullback (fun _ : Fin 1 => 0) {0} = 0 := by
  decide

/-- Agreement on a singleton coordinate fixes the value read there. Agreement on the
empty-set coordinate leaves the singleton coordinate free. -/
example :
    let read : EntryVector F2 (Fin 1) → F2 := fun y => y {0}
    EntryVector.DependsOn read {{0}} ∧ ¬ EntryVector.DependsOn read {∅} := by
  constructor
  · intro y z h
    exact h {0} (mem_singleton_self _)
  · intro h
    have he := h (fun _ => 0) (fun u => if u = ∅ then 0 else 1) (by simp)
    exact zero_ne_one (show (0 : F2) = 1 from he)

/-- Extending a subset can use the empty addition or another subset of the allowed set. -/
example : {0} ∈ extendedEntryIndices ({0} : Finset (Fin 3)) {1} ∧
    {0, 1} ∈ extendedEntryIndices ({0} : Finset (Fin 3)) {1} ∧
    {0, 2} ∉ extendedEntryIndices ({0} : Finset (Fin 3)) {1} := by
  decide

/-- Two distinct entries both set to `X` multiply to `X^2`. Filtering for a different
answer set gives zero. -/
example :
    let F : MLPoly (Fin 1) := monomial ∅ {∅, {0}}
    let y : EntryVector (Polynomial F2) (Fin 1) := fun _ => Polynomial.X
    F.evalAnswerCoefficient ∅ y = Polynomial.X ^ 2 ∧ F.evalAnswerCoefficient {0} y = 0 := by
  dsimp only
  have h : (monomial (∅ : Finset (Fin 1)) {∅, {0}}).terms = {(∅, {∅, {0}})} := by decide
  simp [MLPoly.evalAnswerCoefficient, h, Finset.filter_singleton, pow_two]

/-- Evaluation at one gives weight zero to node zero and weight one to node one.
The linear coefficient contributes to both weights. -/
example :
    let nodes : Finset F2 := {0, 1}
    let ψ : F2 →ₗ[F2] F2 := LinearMap.id
    interpolationWeight 1 ψ nodes ⟨0, by decide⟩ = 0 ∧
      interpolationWeight 1 ψ nodes ⟨1, by decide⟩ = 1 := by
  simp [interpolationWeight, Lagrange.basisDivisor,
    Finset.sum_range_succ, show (0 : F2) ≠ 1 by decide,
    show -(1 : F2) = 1 by decide]
  change (1 : Polynomial F2).coeff 1 = 0
  simp [Polynomial.coeff_one]

/-- Applying the identity functional preserves a nonconstant monomial. The zero
functional kills its coefficient. -/
example :
    let g : MvPolynomial Unit F2 := MvPolynomial.monomial (Finsupp.single () 2) 1
    applyCoefficientFunctional LinearMap.id g = g ∧ applyCoefficientFunctional 0 g = 0 := by
  simp [applyCoefficientFunctional, ← MvPolynomial.single_eq_monomial, Finsupp.sum_single_index]

/-- At stage two the only lowering relates the lift to the first prefix. At stage three
the last lowering relates the first and second prefixes. -/
example : loweringPrefix 2 3 = 0 ∧ loweringPrefix 2 3 + 1 = 1 ∧
    loweringPrefix 3 4 = 1 ∧ loweringPrefix 3 4 + 1 = 2 := by decide

/-- Evaluating the polynomial of the linear basis element distinguishes zero and one. -/
example :
    let basis := stageFieldBasis 2
    let c := basis ⟨1, by decide⟩
    evaluatePowerBasis basis (0 : F2) c = 0 ∧ evaluatePowerBasis basis (1 : F2) c = 1 := by
  simp [evaluatePowerBasis, Module.Basis.coord_apply, Finsupp.single_apply]

private def seedPos : Fin (lagrangeWidth 0) := ⟨0, by decide⟩

private def firstPos (i : Fin 3) : Fin (lagrangeWidth 1) := ⟨i.val, i.isLt⟩

private def secondPos (i : Fin 7) : Fin (lagrangeWidth 2) := ⟨i.val, i.isLt⟩

private theorem read_not_supported {R S X : Type} [Zero R] [DecidableEq X]
    (read : R → S) (indices : Finset (Finset X)) (u : Finset X) (r : R)
    (hout : u ∉ indices) (hne : read 0 ≠ read r) :
    ¬ EntryVector.DependsOn (fun y => read (y u)) indices := by
  intro h
  let z : EntryVector R X := Pi.single u r
  have he := h 0 z (by
    intro v hv
    have hvu : v ≠ u := fun he => hout (he ▸ hv)
    simp [z, hvu])
  exact hne (by simpa [z] using he)

private noncomputable def oneStepNodes : Fin 1 → LoweringInterpolationData 2 :=
  fun _ => ⟨{0}, fun _ _ _ => 0, fun _ _ _ => 0⟩

private noncomputable def oneStepTrace : StageLoweringTrace 1 oneStepNodes where
  pivot := secondPos 0
  childAnswerSet _ := {firstPos 0}
  current i := if i.val = 0 then {secondPos 0, secondPos 1, secondPos 4} else {secondPos 0}
  choice _ := some (∅, ⟨0, mem_singleton_self _⟩)

/-- Lowering the initial three-position set to the pivot is valid. Keeping that set
at the scheduled step is invalid. -/
example : oneStepTrace.Valid ∧
    ¬ ({ oneStepTrace with choice := fun _ => none } : StageLoweringTrace 1 oneStepNodes).Valid := by
  constructor
  · refine ⟨fun _ => by simp [oneStepTrace], ?_, fun k => ?_⟩
    · decide
    · have hk : k = (0 : Fin 1) := Fin.ext (by omega)
      subst k
      let a : Finset (Fin (lagrangeWidth 2)) := {secondPos 0, secondPos 1, secondPos 4}
      change a.card = 3 ∧ {secondPos 0} ⊂ a ∧ ∅ ⊆ ({secondPos 0} : Finset _)
      decide
  · intro h
    have hkeep := h.2.2 (0 : Fin 1)
    exact (by decide : ¬ (3 < 3)) hkeep.1

/-- The two cycle blocks start at different positions, including when the pivot wraps. -/
example : (lagrangeChildMap 0 (firstPos 0) false seedPos).val = 1 ∧
    (lagrangeChildMap 0 (firstPos 0) true seedPos).val = 2 ∧
    (lagrangeChildMap 0 (firstPos 2) false seedPos).val = 0 ∧
    (lagrangeChildMap 0 (firstPos 2) true seedPos).val ≠ 0 := by
  decide

private def firstStageTerm (p : Fin (lagrangeWidth 1)) :
    Finset (Fin (lagrangeWidth 1)) × Finset (Finset (Fin (lagrangeWidth 1))) :=
  ({p}, {{lagrangeChildMap 0 p false seedPos}, {lagrangeChildMap 0 p true seedPos}})

private def firstStageTermEmbedding : Fin (lagrangeWidth 1) ↪
    Finset (Fin (lagrangeWidth 1)) × Finset (Finset (Fin (lagrangeWidth 1))) :=
  ⟨firstStageTerm, fun _ _ h => singleton_inj.mp (congrArg Prod.fst h)⟩

private theorem firstStage_terms :
    (lagrangeTower 1).terms = univ.map firstStageTermEmbedding := by
  apply (lem_boolean_cube.2.2 _ (lagrangeTower 1)).2
  funext l y
  rw [Finset.sum_map]
  change (∑ p : Fin (lagrangeWidth 1), l p * y {lagrangeChildMap 0 p false seedPos} *
    y {lagrangeChildMap 0 p true seedPos}) = _
  apply Finset.sum_congr rfl
  intro p _
  have h : ({lagrangeChildMap 0 p false seedPos} : Finset (Fin (lagrangeWidth 1))) ≠
      {lagrangeChildMap 0 p true seedPos} := by
    fin_cases p <;> decide
  change _ = monomial (firstStageTerm p).1 (firstStageTerm p).2 l y
  simp [firstStageTerm, monomial, h, mul_assoc]

private theorem firstStage_eval {R : Type} [CommSemiring R] (b : Finset (Fin (lagrangeWidth 1)))
    (y : EntryVector R (Fin (lagrangeWidth 1))) : (lagrangeTower 1).evalAnswerCoefficient b y =
      ∑ p ∈ univ.filter (fun p : Fin (lagrangeWidth 1) => {p} = b),
        y {lagrangeChildMap 0 p false seedPos} * y {lagrangeChildMap 0 p true seedPos} := by
  rw [MLPoly.evalAnswerCoefficient, firstStage_terms, Finset.filter_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  have h : ({lagrangeChildMap 0 p false seedPos} : Finset (Fin (lagrangeWidth 1))) ≠
      {lagrangeChildMap 0 p true seedPos} := by
    fin_cases p <;> decide
  change (∏ u ∈ (firstStageTerm p).2, y u) = _
  simp [firstStageTerm, h]

private theorem firstStage_pivot_filter :
    (univ.filter fun p : Fin (lagrangeWidth 1) =>
      ({p} : Finset (Fin (lagrangeWidth 1))) = {firstPos 0}) = {firstPos 0} := by
  decide

private theorem seed_eval {R : Type} [CommSemiring R] (y : EntryVector R (Fin (lagrangeWidth 0))) :
    (lagrangeTower 0).evalAnswerCoefficient ∅ y = y {seedPos} := by
  have h : (lagrangeTower 0).terms = {(∅, {univ})} :=
    (lem_seed_design (Fin (lagrangeWidth 0)) (by decide)).2.2.2.2
  have huniv : (univ : Finset (Fin (lagrangeWidth 0))) = {seedPos} := by decide
  simp [MLPoly.evalAnswerCoefficient, h, Finset.filter_singleton, huniv]

private noncomputable def seedExpansion : StageExpansionData 0 where
  count := lagrangeWidth 1
  pivot := id
  childAnswerSet _ _ := ∅
  answerSet p := {p}
  weight _ := 1
  entryMap _ := LinearMap.id

/-- At the first lift the three pivots give the three distinct nonzero coefficients. -/
private theorem seedExpansion_valid : seedExpansion.Valid := by
  constructor
  · decide
  · intro p c
    simp [seedExpansion]
  · intro p
    exact (Finset.card_singleton (p : Fin (lagrangeWidth 1))).le
  · intro p
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  · intro p u y z hagree
    apply hagree
    exact mem_image.mpr ⟨∅, by simp, by simp⟩
  · intro b y
    rw [firstStage_eval]
    simp [seedExpansion, seed_eval, EntryVector.pullback]
    rfl

private def seedLowerings : Fin 0 → LoweringInterpolationData 1 := fun k => k.elim0

private def seedLoweringTrace (p : Fin (lagrangeWidth 1)) : StageLoweringTrace 0 seedLowerings :=
  ⟨p, fun _ => ∅, fun _ => {p}, fun k => k.elim0⟩

private def seedExpansionTrace : StageExpansionTrace seedExpansion where
  lowerings := seedLowerings
  label :=
    { toFun := fun p => ⟨seedLoweringTrace p, ⟨fun _ => Nat.le_refl 0, rfl, fun k => k.elim0⟩⟩
      invFun := fun t => t.val.pivot
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨pivot, child, current, choice⟩, h⟩
        apply Subtype.ext
        change seedLoweringTrace pivot = ⟨pivot, child, current, choice⟩
        obtain ⟨hcap, hinitial, _⟩ := h
        have hchild : child = fun _ => ∅ :=
          funext fun c => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcap c))
        subst child
        have hcurrent : current = fun _ => {pivot} := by
          funext i
          have hi : i = 0 := Fin.ext (by omega)
          subst i
          simpa [lagrangeLiftedAnswerSet] using hinitial
        subst current
        have hchoice : choice = fun k => k.elim0 := funext fun k => k.elim0
        subst choice
        rfl }

/-- With no scheduled lowerings, every pivot gives one trace. Changing the stage
pivot while keeping this trace invalidates the certificate. -/
example :
    let wrong := { seedExpansion with pivot := fun _ => firstPos 1 }
    let wrongTrace : StageExpansionTrace wrong := ⟨seedLowerings, seedExpansionTrace.label⟩
    seedExpansionTrace.Valid ∧ ¬ wrongTrace.Valid := by
  refine ⟨⟨fun k => k.elim0, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  intro h
  have hp : firstPos 1 = firstPos 0 := (h.2 (firstPos 0)).1
  exact (by decide : firstPos 1 ≠ firstPos 0) hp

/-- A lifted answer set includes the pivot and the specified positions in both copies. -/
example :
    let data : StageExpansionData 1 := ⟨1, fun _ => secondPos 1,
      fun _ right => if right then {firstPos 1} else {firstPos 0},
      fun _ => ∅, fun _ => 1, fun _ => 0⟩
    data.liftedAnswerSet ⟨0, by decide⟩ = {secondPos 1, secondPos 2, secondPos 6} ∧
      secondPos 3 ∉ data.liftedAnswerSet ⟨0, by decide⟩ := by
  decide

/-- The first-stage identity fails when the weights are all zero. -/
example : ¬ ({ seedExpansion with weight := fun _ => 0 } : StageExpansionData 0).Valid := by
  intro h
  have he := h.expansion {firstPos 0} (fun _ => 1)
  rw [firstStage_eval, firstStage_pivot_filter] at he
  simp at he

private noncomputable def nonlocalStageExpansion : StageExpansionData 0 :=
  { seedExpansion with
    entryMap := fun _ => LinearMap.pi fun u : Finset (Fin (lagrangeWidth 1)) =>
      if u = ∅ then LinearMap.proj {firstPos 1} else LinearMap.proj u }

/-- The empty output coordinate cannot read a singleton outside the lifted answer set. -/
example : ¬ nonlocalStageExpansion.Valid := by
  intro h
  have hs := h.coordinate_support (firstPos 0) ∅
  let indices := extendedEntryIndices ∅ (seedExpansion.liftedAnswerSet (firstPos 0))
  change EntryVector.DependsOn (fun y : StageEntries 1 => y {firstPos 1}) indices at hs
  exact read_not_supported id indices {firstPos 1} (1 : StageField 1) (by decide) zero_ne_one hs

/-- An empty schedule supplies a check of the lowering identity with unchanged coefficients
and a nonempty node set. Using the same nodes for the wrong step size fails the cardinality check. -/
example : ∃ data : LoweringInterpolationData 1, data.Valid 2 ∧ ¬ data.Valid 1 := by
  classical
  let _ := Fintype.ofFinite (StageField 1)
  have hcard : (univ : Finset (StageField 1)).card = 2 ^ 8 := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (stageFieldDegree 1) (by decide)
  obtain ⟨nodes, _, hn⟩ := exists_subset_card_eq (s := (univ : Finset (StageField 1))) (n := 4)
    (by
      rw [hcard]
      decide)
  let data : LoweringInterpolationData 1 := ⟨nodes, fun _ _ _ => 0, fun _ _ _ => LinearMap.id⟩
  refine ⟨data, ⟨hn, ?_, by decide, ?_, ?_⟩, ?_⟩
  · change nodes.card ≤ 8
    rw [hn]
    decide
  · intro a ha b hb s hs x u y z hagree
    exact hagree u (mem_insert_self _ _)
  · intro b hb y
    change (lagrangeStagePolynomial 1 1).evalAnswerCoefficient b y =
      (lagrangeStagePolynomial 1 0).evalAnswerCoefficient b y + _
    rw [show lagrangeStagePolynomial 1 1 = lagrangeStagePolynomial 1 0 by rfl]
    simp [data]
  · intro h
    have hc := h.nodes_card
    change nodes.card = 1 at hc
    rw [hn] at hc
    omega

private def firstChildrenLabels : TwoChildrenLabels seedExpansion := ⟨1, fun _ => firstPos 0⟩

/-- Child trace labels preserve the parent in their indexing tuple. A constant parent
map fails at a tuple of the other pivot. -/
example (nodes : Finset (StageField 0)) (hnodes : nodes.card = 8) :
    let e := (Fintype.equivFin (Fin seedExpansion.count × Fin (stageFieldDegree 1) × nodes × nodes)).symm
    let labels : TwoChildrenLabels seedExpansion := ⟨_, fun ρ => (e ρ).1⟩
    let wrong : TwoChildrenLabels seedExpansion := ⟨labels.count, fun _ => firstPos 0⟩
    (⟨nodes, e⟩ : TwoChildrenTrace labels).Valid ∧ ¬ (⟨nodes, e⟩ : TwoChildrenTrace wrong).Valid := by
  dsimp only
  refine ⟨⟨hnodes, fun _ => rfl⟩, ?_⟩
  rintro ⟨_, hp⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hnodes]; decide)
  let key : Fin seedExpansion.count × Fin (stageFieldDegree 1) × nodes × nodes :=
    (firstPos 1, ⟨0, by decide⟩, ⟨x, hx⟩, ⟨x, hx⟩)
  have he := hp (Fintype.equivFin _ key)
  simp [key] at he
  exact (by decide : firstPos 0 ≠ firstPos 1) he

private noncomputable def zeroChildrenData {labels : TwoChildrenLabels seedExpansion} :
    TwoChildrenData labels := ⟨fun _ _ => 0, fun _ _ => 0⟩

/-- A nonempty label family with both child functionals zero gives the zero functional identity. -/
example : (zeroChildrenData (labels := firstChildrenLabels)).Valid 0 := by
  constructor
  · decide
  · intro ρ c u
    dsimp
    intro y z hagree
    rfl
  · intro b y
    simp [zeroChildrenData]

private noncomputable def firstStageInput : EntryVector (StageField 1) (Fin (lagrangeWidth 1)) :=
  fun u => if u = {firstPos 1} then stageFieldBasis 1 ⟨0, by decide⟩ else 1

private theorem firstStage_input_eval :
    stageProjection 1 ((lagrangeTower 1).evalAnswerCoefficient {firstPos 0} firstStageInput) = 1 := by
  rw [firstStage_eval, firstStage_pivot_filter]
  rw [Finset.sum_singleton,
    show {lagrangeChildMap 0 (firstPos 0) false seedPos} = {firstPos 1} by decide,
    show {lagrangeChildMap 0 (firstPos 0) true seedPos} = {firstPos 2} by decide]
  simp [firstStageInput, stageProjection, show ({firstPos 2} : Finset _) ≠ {firstPos 1} by decide]

/-- A family of zero child maps and functionals cannot represent the coefficient picked
out by the first stage's projection. -/
example : ¬ (zeroChildrenData (labels := firstChildrenLabels)).Valid (stageProjection 1) := by
  intro h
  have he := h.expansion {firstPos 0} firstStageInput
  simp [zeroChildrenData, firstStage_input_eval] at he

/-- The stage-one projection gives the original coefficient on a binary input whose
coefficient is nonzero. -/
example : stageProjection 1 ((lagrangeTower 1).evalAnswerCoefficient {firstPos 0}
      (EntryVector.ofBinary (fun _ => (1 : F2)))) =
    (lagrangeTower 1).answerCoefficient {firstPos 0} (fun _ => 1) := by
  have hbase : stageFieldBasis 1 ⟨0, by decide⟩ = 1 := by
    simp [stageFieldBasis, galoisBasis]
  have hproj : stageProjection 1 (1 : StageField 1) = 1 := by
    rw [← hbase]
    simp [stageProjection]
  have hbinary : (lagrangeTower 1).answerCoefficient {firstPos 0} (fun _ => 1) = 1 := by decide
  rw [firstStage_eval, firstStage_pivot_filter, hbinary]
  simp [EntryVector.ofBinary, hproj]

private noncomputable def fieldEntryRead (u : Finset (Fin (lagrangeWidth 2))) :
    StageEntries 2 →ₗ[F2] StageField 1 :=
  let read : StageEntries 2 →ₗ[F2] StageField 2 := LinearMap.proj u
  ((stageProjection 2).comp read).smulRight 1

private noncomputable def oneStageTwoLabel : StageExpansionData 1 :=
  ⟨1, fun _ => secondPos 0, fun _ _ => {firstPos 0}, fun _ => ∅, fun _ => 0, fun _ => 0⟩

private def oneStageTwoChild : TwoChildrenLabels oneStageTwoLabel :=
  ⟨1, fun _ => ⟨0, by decide⟩⟩

private noncomputable def nonlocalChildData : TwoChildrenData oneStageTwoChild :=
  ⟨fun _ _ => 0, fun _ _ => LinearMap.pi fun _ => fieldEntryRead {secondPos 2}⟩

/-- With both child functionals zero, the empty output coordinate still cannot read
a singleton outside the lifted answer set. -/
example : ¬ nonlocalChildData.Valid 0 := by
  intro h
  have hs := h.coordinate_support ⟨0, by decide⟩ false ∅
  let indices := extendedEntryIndices ∅ (oneStageTwoLabel.liftedAnswerSet ⟨0, by decide⟩)
  let read (c : StageField 2) : StageField 1 := stageProjection 2 c • 1
  change EntryVector.DependsOn (fun y : StageEntries 2 => read (y {secondPos 2})) indices at hs
  exact read_not_supported read indices {secondPos 2} (stageFieldBasis 2 ⟨0, by decide⟩)
    (by decide) (by simp [read, stageProjection]) hs

/-- At distance two there are four terminal blocks. At truncation stage one the constant is 440. -/
example : truncationBlocks 3 1 = 4 ∧ truncationBlocks 3 1 ≠ 2 ∧
    truncationConstant 1 = 440 ∧ truncationConstant 2 ≠ truncationConstant 1 := by decide

/-- The index immediately after the left list starts the right list at its first block. -/
example : splitTerminalIndex 1 ⟨1, by decide⟩ = (false, (1 : Fin 2)) ∧
    splitTerminalIndex 1 ⟨2, by decide⟩ = (true, (0 : Fin 2)) := by decide

/-- A terminal trace retains its answer set and identifies its positions in order. -/
example : TruncationTrace.terminalGeometry (jStar := 1) 0 (stages := ())
    ({firstPos 2} : Finset (Fin (lagrangeWidth 1))) ⟨0, by decide⟩ = ({firstPos 2}, id) := rfl

/-- A path through one split accepts the required terminal answer sets and rejects a
mismatched right answer set. -/
example (stage : TruncationStage 1) (ρ : Fin stage.childLabels.count)
    (other : Finset (Fin (lagrangeWidth 1)))
    (hne : other ≠ stage.expansion.childAnswerSet (stage.childLabels.parent ρ) true) :
    let left := stage.expansion.childAnswerSet (stage.childLabels.parent ρ) false
    let right := stage.expansion.childAnswerSet (stage.childLabels.parent ρ) true
    TruncationTrace.Valid (jStar := 1) 1 (stages := (stage, ())) (ρ, left, right) ∧
      ¬ TruncationTrace.Valid (jStar := 1) 1 (stages := (stage, ())) (ρ, left, other) := by
  simp [TruncationTrace.Valid, TruncationTrace.answerSet, hne]

private noncomputable def terminalOnlyIndex :=
  (Fintype.equivFin (Finset (Fin (lagrangeWidth 1)))).symm

private noncomputable def terminalOnlyLabels : TruncationLabels 1 1 where
  count := Fintype.card (Finset (Fin (lagrangeWidth 1)))
  path η := ⟨terminalOnlyIndex η, ∅, fun _ => Function.Embedding.refl _, fun _ => terminalOnlyIndex η⟩

private noncomputable def terminalOnlyConstruction : TruncationConstruction terminalOnlyLabels where
  stage_eq := rfl
  stages := ()
  label := terminalOnlyIndex.trans
    (Equiv.subtypeUnivEquiv (p := TruncationTrace.Valid (jStar := 1) 0 (stages := ()))
      (fun _ => True.intro)).symm

private noncomputable def terminalOnlyData : TruncationData terminalOnlyLabels :=
  ⟨fun _ _ => stageProjection 1, fun _ _ => LinearMap.id⟩

/-- A terminal-only certificate retains the input functional and entry map. A zero
entry map fails on the all-one entry vector. -/
example : terminalOnlyData.HasConstruction (stageProjection 1) ∧
    ¬ TruncationData.HasConstruction
      ({ terminalOnlyData with entryMap := fun _ _ => 0 } : TruncationData terminalOnlyLabels)
      (stageProjection 1) := by
  constructor
  · refine ⟨terminalOnlyConstruction, ?_, ?_⟩
    · refine ⟨True.intro, fun η => ?_⟩
      simp [terminalOnlyConstruction, terminalOnlyLabels, TruncationTrace.answerSet,
        TruncationTrace.sharedPositions, TruncationTrace.terminalGeometry]
      change terminalOnlyIndex η = (terminalOnlyIndex η).image id ∧
        terminalOnlyIndex η = terminalOnlyIndex η
      simp
    · intro η ν
      exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨construction, _, h⟩
    have he := (h (terminalOnlyIndex.symm ∅) ⟨0, by decide⟩).2 (fun _ => 1)
    change (0 : StageEntries 1) = (fun _ => 1) at he
    exact zero_ne_one (congrFun he ∅)

private def samplePath : TruncationPath 2 1 where
  answerSet := {secondPos 6}
  sharedPositions := {secondPos 0, secondPos 6}
  terminalEmbedding ν :=
    ⟨fun p => ⟨3 * ν.val + p.val, by
      have hν : ν.val < 2 := ν.isLt
      have hp : p.val < 3 := p.isLt
      change 3 * ν.val + p.val < 7
      omega⟩, fun p q h => by
        apply Fin.ext
        have he := congrArg Fin.val h
        change 3 * ν.val + p.val = 3 * ν.val + q.val at he
        omega⟩
  terminalAnswerSet _ := ∅

/-- The two terminal blocks have disjoint images. Position zero may also lie in the
shared set, which covers position six outside the blocks. -/
private theorem samplePath_valid : samplePath.Valid := by
  constructor
  · decide
  · decide
  · decide
  · intro ν ν' hne
    fin_cases ν <;> fin_cases ν' <;> first | exact (hne rfl).elim | decide
  · decide

private def sampleBlockIndex (i : Fin 2) : Fin (truncationBlocks 2 1) := ⟨i.val, i.isLt⟩

example : samplePath.terminalBlock (sampleBlockIndex 0) = {secondPos 0, secondPos 1, secondPos 2} ∧
    samplePath.terminalBlock (sampleBlockIndex 1) = {secondPos 3, secondPos 4, secondPos 5} ∧
    secondPos 6 ∉ samplePath.terminalBlock (sampleBlockIndex 1) := by decide

private def repeatedBlockPath : TruncationPath 2 1 :=
  { samplePath with
    sharedPositions := univ
    terminalEmbedding := fun _ => samplePath.terminalEmbedding (sampleBlockIndex 0) }

/-- Coverage alone does not permit repeating a terminal block. -/
example : ¬ repeatedBlockPath.Valid := by
  intro h
  have hd := h.disjoint (sampleBlockIndex 0) (sampleBlockIndex 1) (by decide)
  exact (by decide : ¬ Disjoint (samplePath.terminalBlock (sampleBlockIndex 0))
    (samplePath.terminalBlock (sampleBlockIndex 0))) hd

private def sampleLabels : TruncationLabels 2 1 := ⟨1, fun _ => samplePath⟩

private theorem sampleLabels_valid : sampleLabels.Valid :=
  ⟨Nat.succ_le_of_lt (pow_pos (by decide) _), fun _ => samplePath_valid⟩

private def uncoveredPath : TruncationPath 2 1 :=
  { samplePath with
    answerSet := {secondPos 0}
    sharedPositions := {secondPos 0} }

/-- Keeping the two disjoint blocks while omitting position six from the shared set
leaves the cover invalid. -/
example : ¬ (⟨1, fun _ => uncoveredPath⟩ : TruncationLabels 2 1).Valid := by
  intro h
  exact (by decide : ¬ (uncoveredPath.sharedPositions ∪ univ.biUnion uncoveredPath.terminalBlock =
    univ)) (h.path_valid (0 : Fin 1)).cover

private noncomputable def zeroTruncationData {j jStar : ℕ} {labels : TruncationLabels j jStar} :
    TruncationData labels := ⟨fun _ _ => 0, fun _ _ => 0⟩

/-- The sample geometry serves as the labels for a zero functional at levels `2` and `1`. -/
example : (zeroTruncationData (labels := sampleLabels)).Valid 0 := by
  constructor
  · exact sampleLabels_valid
  · intro η ν u
    dsimp
    intro y z hagree
    rfl
  · intro b y
    change 0 = ∑ η ∈ univ.filter (fun η : Fin sampleLabels.count =>
      (sampleLabels.path η).answerSet = b), ∏ _ : Fin 2, (0 : F2)
    simp
  · intro h
    have he := LinearMap.congr_fun h (stageFieldBasis 2 ⟨0, by decide⟩)
    simp [stageProjection] at he

private noncomputable def nonlocalTruncationData : TruncationData sampleLabels :=
  { zeroTruncationData with
    entryMap := fun _ _ => LinearMap.pi fun _ => fieldEntryRead {secondPos 1} }

/-- The zero functional still forbids a terminal map from reading outside its prescribed
coordinates. Here the empty output coordinate reads the singleton at position one. -/
example : ¬ nonlocalTruncationData.Valid 0 := by
  intro h
  have hs := h.coordinate_support ⟨0, by decide⟩ (sampleBlockIndex 0) ∅
  let indices := extendedEntryIndices ∅ samplePath.sharedPositions
  let read (c : StageField 2) : StageField 1 := stageProjection 2 c • 1
  change EntryVector.DependsOn (fun y : StageEntries 2 => read (y {secondPos 1})) indices at hs
  exact read_not_supported read indices {secondPos 1} (stageFieldBasis 2 ⟨0, by decide⟩)
    (by decide) (by simp [read, stageProjection]) hs

/-- Empty labels alone cannot explain a nonzero coefficient. -/
example :
    let labels : TruncationLabels 1 0 := ⟨0, Fin.elim0⟩
    ¬ (zeroTruncationData (labels := labels)).Valid (stageProjection 1) := by
  dsimp only
  intro h
  have he := h.expansion {firstPos 0} firstStageInput
  simp [firstStage_input_eval] at he

/-- A stage field has a subset of every size up to its order. -/
theorem stageField_card_ge (j N : ℕ) (h : N ≤ 2 ^ stageFieldDegree j) :
    ∃ t : Finset (StageField j), t.card = N := by
  classical
  let _ : Fintype (StageField j) := Fintype.ofFinite _
  have hc : (univ : Finset (StageField j)).card = 2 ^ stageFieldDegree j := by
    rw [card_univ, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 (stageFieldDegree j) (by simp [stageFieldDegree])]
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset (StageField j))) (hc ▸ h)
  exact ⟨t, ht⟩

/-- The lowering node sets of `lem:lowering-interp` fit in the stage field. -/
theorem lowering_nodes_le (j ℓ : ℕ) (h : ℓ ≤ 2 * j - 1) :
    1 + (2 ^ j + 1) * (ℓ - 1) ≤ 2 ^ stageFieldDegree j := by
  have h1 : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
  have h2 : 2 * j + 1 < 2 ^ (2 * j + 1) := Nat.lt_two_pow_self
  have h3 : 1 + (2 ^ j + 1) * (ℓ - 1) ≤ (2 ^ j + 1) * (2 * j + 1) := by
    have h4 := Nat.mul_le_mul_left (2 ^ j + 1) (show ℓ - 1 ≤ 2 * j by omega)
    rw [mul_add, mul_one]
    omega
  calc 1 + (2 ^ j + 1) * (ℓ - 1) ≤ (2 ^ j + 1) * (2 * j + 1) := h3
    _ ≤ 2 ^ (j + 1) * 2 ^ (2 * j + 1) := Nat.mul_le_mul h1 h2.le
    _ = 2 ^ (3 * j + 2) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ stageFieldDegree j := Nat.pow_le_pow_right (by norm_num) (by simp [stageFieldDegree]; omega)

/-- The child node sets of `lem:two-children` fit in the stage field. -/
theorem child_nodes_le (j : ℕ) :
    1 + 2 ^ j * (stageFieldDegree (j + 1) - 1) ≤ 2 ^ stageFieldDegree j := by
  have h2 : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
  have hd : stageFieldDegree (j + 1) - 1 = 4 * j + 7 := by simp [stageFieldDegree]; omega
  rw [hd]
  have hp := Nat.one_le_two_pow (n := j)
  calc 1 + 2 ^ j * (4 * j + 7) ≤ 2 ^ j * (4 * (j + 2)) := by nlinarith
    _ = 2 ^ (j + 2) * (j + 2) := by ring
    _ ≤ 2 ^ (j + 2) * 2 ^ (j + 2) := Nat.mul_le_mul_left _ h2.le
    _ = 2 ^ (2 * j + 4) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ stageFieldDegree j := Nat.pow_le_pow_right (by norm_num) (by simp [stageFieldDegree]; omega)

/-- A valid choice of interpolation nodes exists: every stage field has room for the node
sets of `lem:lowering-interp` and `lem:two-children`. So the hypothesis `ξ.Valid` of
`lem:stage-expansion` and `prop:truncation` is satisfiable. -/
theorem nodeChoice_valid_exists : ∃ ξ : NodeChoice, ξ.Valid := by
  classical
  refine ⟨⟨fun j ℓ => if h : ℓ ≤ 2 * j - 1 then
      (stageField_card_ge j _ (lowering_nodes_le j ℓ h)).choose else ∅,
    fun j => (stageField_card_ge j _ (child_nodes_le j)).choose⟩, ?_, ?_⟩
  · intro j ℓ _ _ hℓ
    simp only [hℓ, ↓reduceDIte]
    exact (stageField_card_ge j _ (lowering_nodes_le j ℓ hℓ)).choose_spec
  · intro j _
    exact (stageField_card_ge j _ (child_nodes_le j)).choose_spec

/-! ## Interpolation, two-children and truncation formulas

These pin the lowering formula at `j = 2`, `ℓ = 3`, the two-children functionals and entry maps on a
wrap-around block, the order of composition in a stage expansion, and the recursion of the
truncation trace at depth 1 and 2. -/

/-! ### Shared helpers -/

private def addSanPos1 (i : Fin 3) : Fin (lagrangeWidth 1) := ⟨i.val, i.isLt⟩

private def addSanPos2 (i : Fin 7) : Fin (lagrangeWidth 2) := ⟨i.val, i.isLt⟩

private def addSanPos3 (i : Fin 15) : Fin (lagrangeWidth 3) := ⟨i.val, i.isLt⟩

/-- At node zero only the constant coefficient of the power-basis polynomial survives. -/
private theorem addSan_evaluatePowerBasis_zero {K E : Type*} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] {m : ℕ} (hm : 0 < m) (basis : Module.Basis (Fin m) F2 K)
    (c : K) : evaluatePowerBasis basis (0 : E) c = algebraMap F2 E (basis.coord ⟨0, hm⟩ c) := by
  rw [evaluatePowerBasis, Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hi
    have hi' : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
    simp [zero_pow hi']
  · intro h
    exact absurd (mem_univ _) h

/-- With a single node, the Lagrange basis polynomial is one and the weight is `ψ(1)`. -/
private theorem addSan_weight_single {K E : Type*} [Field K] [Field E] [Algebra F2 K]
    [Algebra F2 E] [DecidableEq E] (θ : K) (χ : K →ₗ[F2] F2) (nodes : Finset E) (x : nodes)
    (hn : nodes = {(x : E)}) : interpolationWeight θ χ nodes x = algebraMap F2 E (χ 1) := by
  obtain ⟨e, he⟩ := x
  simp only at hn
  subst hn
  simp [interpolationWeight, Lagrange.basis_singleton]

private theorem addSan_basis_zero (j : ℕ) :
    stageFieldBasis j ⟨0, by unfold stageFieldDegree; omega⟩ = 1 := by
  simp [stageFieldBasis, galoisBasis]

private theorem addSan_projection_one (j : ℕ) : stageProjection j 1 = 1 := by
  rw [← addSan_basis_zero j]
  simp [stageProjection]

/-! ### Check 1: `LoweringInterpolationData.FollowsFormula` at stage two, step `ℓ = 3` -/

private def addSanA : Finset (Fin (lagrangeWidth 2)) := {addSanPos2 0, addSanPos2 1, addSanPos2 2}

private theorem addSanA_card : addSanA.card = 3 := by decide

private theorem addSanA_pos : 0 < addSanA.card := by decide

private theorem addSanA_sub : ({addSanPos2 0} : Finset (Fin (lagrangeWidth 2))) ⊂ addSanA := by
  decide

private theorem addSanA_first :
    (addSanA.orderIsoOfFin rfl ⟨0, addSanA_pos⟩ : Fin (lagrangeWidth 2)) = addSanPos2 0 := by
  rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_zero]
  decide

open Classical in
/-- At node zero the step-three entry map reads only the least position `p₀` of `a`. -/
private theorem addSan_entryMap_node_zero (data : LoweringInterpolationData 2)
    (h : data.FollowsFormula 3) (x0 : data.nodes) (hx0 : (x0 : StageField 2) = 0)
    (s : Finset (Fin (lagrangeWidth 2))) (hs : s ⊆ {addSanPos2 0}) (y : StageEntries 2)
    (u : Finset (Fin (lagrangeWidth 2))) :
    data.entryMap addSanA s x0 y u =
      y (insert (addSanPos2 0) u) + if addSanPos2 0 ∈ s then y u else 0 := by
  rw [(h addSanA addSanA_card addSanA_pos _ addSanA_sub s hs x0).2 y u]
  rw [Finset.sum_eq_single ⟨0, addSanA_pos⟩]
  · simp only [hx0, pow_zero, one_mul, addSanA_first]
  · intro i _ hi
    have hi' : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
    simp [hx0, zero_pow hi']
  · intro h
    exact absurd (mem_univ _) h

open Classical in
/-- At stage two, step three, the weight raises `α` to the power `2^3 - 1 - 2^2 = 3`. -/
example (data : LoweringInterpolationData 2) (h : data.FollowsFormula 3) (x0 : data.nodes)
    (hx0 : (x0 : StageField 2) = 0) :
    let α : GaloisField 2 addSanA.card := ∑ p : addSanA,
      if (p : Fin (lagrangeWidth 2)) ∈ ({addSanPos2 0} : Finset _) then 0
      else loweringBasis addSanA addSanA_pos p
    data.weight addSanA {addSanPos2 0} x0 =
      interpolationWeight (loweringGenerator addSanA) (loweringProjection addSanA addSanA_pos)
        data.nodes x0 *
      algebraMap F2 (StageField 2) ((galoisBasis addSanA.card addSanA_pos).coord ⟨0, addSanA_pos⟩
        (α ^ 3)) := by
  intro α
  have he : 2 ^ addSanA.card - 1 - 2 ^ 2 = 3 := by rw [addSanA_card]; rfl
  rw [(h addSanA addSanA_card addSanA_pos _ addSanA_sub _ subset_rfl x0).1, hx0, he,
    addSan_evaluatePowerBasis_zero addSanA_pos]

/-- Node zero reads `p₀`, not the descending order's `p₂`, and adds `y u` only when `p₀ ∈ s`. -/
example (data : LoweringInterpolationData 2) (h : data.FollowsFormula 3) (x0 : data.nodes)
    (hx0 : (x0 : StageField 2) = 0) :
    let y₁ : StageEntries 2 := fun u => if u = {addSanPos2 0} then 1 else 0
    let y₂ : StageEntries 2 := fun u => if u = ∅ then 1 else 0
    data.entryMap addSanA {addSanPos2 0} x0 y₁ ∅ = 1 ∧
      y₁ (insert (addSanPos2 2) ∅) + (if addSanPos2 2 ∈ ({addSanPos2 0} : Finset _) then y₁ ∅
        else 0) = 0 ∧
      data.entryMap addSanA {addSanPos2 0} x0 y₂ ∅ = 1 ∧
      data.entryMap addSanA ∅ x0 y₂ ∅ = 0 := by
  intro y₁ y₂
  have h0 : (∅ : Finset (Fin (lagrangeWidth 2))) ≠ {addSanPos2 0} := by decide
  have h2 : ({addSanPos2 2} : Finset (Fin (lagrangeWidth 2))) ≠ {addSanPos2 0} := by decide
  have h20 : addSanPos2 2 ∉ ({addSanPos2 0} : Finset (Fin (lagrangeWidth 2))) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [addSan_entryMap_node_zero data h x0 hx0 _ subset_rfl]
    simp [y₁, h0]
  · simp [y₁, h2, h20]
  · rw [addSan_entryMap_node_zero data h x0 hx0 _ subset_rfl]
    simp [y₂, (singleton_ne_empty (addSanPos2 0))]
  · rw [addSan_entryMap_node_zero data h x0 hx0 _ (empty_subset _)]
    simp [y₂, (singleton_ne_empty (addSanPos2 0))]

/-- Zero weights and maps on the single node zero do not follow the step-three formula. -/
example :
    ¬ (⟨{0}, fun _ _ _ => 0, fun _ _ _ => 0⟩ : LoweringInterpolationData 2).FollowsFormula 3 := by
  intro h
  have he := addSan_entryMap_node_zero _ h ⟨0, mem_singleton_self _⟩ rfl {addSanPos2 0} subset_rfl
    (fun u => if u = {addSanPos2 0} then 1 else 0) ∅
  have h0 : (∅ : Finset (Fin (lagrangeWidth 2))) ≠ {addSanPos2 0} := by decide
  simp [h0] at he

/-! ### Check 2: the two-children formulas on a one-label stage two -/

private noncomputable def addSanStage : StageExpansionData 1 :=
  ⟨1, fun _ => addSanPos2 5, fun _ _ => ∅, fun _ => ∅, fun _ => 1, fun _ => LinearMap.id⟩

private noncomputable abbrev addSanNodes : Finset (StageField 1) := {0}

private noncomputable def addSanNode : (addSanNodes : Finset (StageField 1)) :=
  ⟨0, mem_singleton_self 0⟩

private noncomputable def addSanKey :=
  (Fintype.equivFin (Fin addSanStage.count × Fin (stageFieldDegree 2) × addSanNodes ×
    addSanNodes)).symm

private noncomputable def addSanChildLabels : TwoChildrenLabels addSanStage :=
  ⟨_, fun ρ => (addSanKey ρ).1⟩

private noncomputable def addSanChildTrace : TwoChildrenTrace addSanChildLabels :=
  ⟨addSanNodes, addSanKey⟩

/-- The child label with parent zero, basis index `i` and node zero for both children. -/
private noncomputable def addSanLabel (i : Fin (stageFieldDegree 2)) :
    Fin addSanChildLabels.count :=
  addSanKey.symm (⟨0, Nat.one_pos⟩, i, addSanNode, addSanNode)

private theorem addSanChildTrace_label (i : Fin (stageFieldDegree 2)) :
    addSanChildTrace.label (addSanLabel i) = (⟨0, Nat.one_pos⟩, i, addSanNode, addSanNode) :=
  addSanKey.apply_symm_apply _

open Classical in
private theorem addSan_childFunctional (i : Fin (stageFieldDegree 2)) (right : Bool)
    (ψ : StageField 2 →ₗ[F2] F2) :
    addSanChildTrace.childFunctional (addSanLabel i) right ψ =
      (stageProjection 1).comp (LinearMap.mulLeft F2 (algebraMap F2 (StageField 1)
        (if right then ψ (stageFieldGenerator 2 ^ i.val)
          else (stageFieldBasis 2).coord i 1))) := by
  have hw : ∀ χ : StageField 2 →ₗ[F2] F2,
      interpolationWeight (stageFieldGenerator 2) χ addSanChildTrace.nodes addSanNode =
        algebraMap F2 (StageField 1) (χ 1) :=
    fun χ => addSan_weight_single _ χ _ addSanNode rfl
  simp only [TwoChildrenTrace.childFunctional, addSanChildTrace_label]
  cases right <;> simp [hw, addSanStage]

/-- Each child reads `y` at the image of `u` in its block and takes the coefficient of `1`. -/
private theorem addSan_childEntries (ρ : Fin addSanChildLabels.count) (right : Bool)
    (y : StageEntries 2) (u : Finset (Fin (lagrangeWidth 1))) :
    addSanChildTrace.childEntries ρ right y u = algebraMap F2 (StageField 1)
      (stageProjection 2 (y (u.image (lagrangeChildMap 1 (addSanPos2 5) right)))) := by
  unfold TwoChildrenTrace.childEntries
  rcases h : addSanChildTrace.label ρ with ⟨β, i, ⟨l, hl⟩, ⟨r, hr⟩⟩
  obtain rfl : l = 0 := mem_singleton.mp hl
  obtain rfl : r = 0 := mem_singleton.mp hr
  simp only [ite_self]
  rw [addSan_evaluatePowerBasis_zero (by decide)]
  rfl

private noncomputable def addSanChildEntryMap (right : Bool) :
    StageEntries 2 →ₗ[F2] StageEntries 1 :=
  LinearMap.pi fun u => (Algebra.linearMap F2 (StageField 1)).comp
    ((stageProjection 2).comp (LinearMap.proj (u.image (lagrangeChildMap 1 (addSanPos2 5) right))))

private noncomputable def addSanChildData (ψ : StageField 2 →ₗ[F2] F2) :
    TwoChildrenData addSanChildLabels :=
  ⟨fun ρ c => addSanChildTrace.childFunctional ρ c ψ, fun _ c => addSanChildEntryMap c⟩

/-- The left functional follows the basis index, the right one `ψ`; each child reads its block. -/
example (ψ : StageField 2 →ₗ[F2] F2) :
    let y : StageEntries 2 := fun u => if u = {addSanPos2 6} then 1 else 0
    addSanChildTrace.childFunctional (addSanLabel ⟨0, by decide⟩) false ψ = stageProjection 1 ∧
      addSanChildTrace.childFunctional (addSanLabel ⟨1, by decide⟩) false ψ = 0 ∧
      addSanChildTrace.childFunctional (addSanLabel ⟨0, by decide⟩) true 0 = 0 ∧
      addSanChildTrace.childFunctional (addSanLabel ⟨0, by decide⟩) true (stageProjection 2) =
        stageProjection 1 ∧
      addSanChildTrace.childEntries (addSanLabel ⟨0, by decide⟩) false y {addSanPos1 0} = 1 ∧
      addSanChildTrace.childEntries (addSanLabel ⟨0, by decide⟩) true y {addSanPos1 0} = 0 := by
  intro y
  have hcoord : (stageFieldBasis 2).coord ⟨1, by decide⟩ 1 = 0 := by
    rw [← addSan_basis_zero 2]
    simp [Module.Basis.coord_apply]
  have hcoord0 : (stageFieldBasis 2).coord ⟨0, by decide⟩ 1 = 1 := by
    rw [← addSan_basis_zero 2]
    simp [Module.Basis.coord_apply]
  have hleft : ({addSanPos1 0} : Finset (Fin (lagrangeWidth 1))).image
      (lagrangeChildMap 1 (addSanPos2 5) false) = {addSanPos2 6} := by decide
  have hright : ({addSanPos1 0} : Finset (Fin (lagrangeWidth 1))).image
      (lagrangeChildMap 1 (addSanPos2 5) true) = {addSanPos2 2} := by decide
  have h26 : ({addSanPos2 2} : Finset (Fin (lagrangeWidth 2))) ≠ {addSanPos2 6} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [addSan_childFunctional]
    simp [hcoord0]
  · rw [addSan_childFunctional]
    simp [hcoord]
  · rw [addSan_childFunctional]
    simp
  · rw [addSan_childFunctional]
    simp [addSan_projection_one]
  · rw [addSan_childEntries, hleft]
    simp [y, addSan_projection_one]
  · rw [addSan_childEntries, hright]
    simp [y, h26]

/-- Data built from the child formulas match the trace; swapping the two blocks breaks it. -/
example (ψ : StageField 2 →ₗ[F2] F2) :
    addSanChildTrace.MatchesData (addSanChildData ψ) ψ ∧
      ¬ addSanChildTrace.MatchesData
        ⟨(addSanChildData ψ).functional, fun _ c => addSanChildEntryMap (!c)⟩ ψ := by
  constructor
  · intro ρ c
    refine ⟨rfl, fun y => funext fun u => ?_⟩
    rw [addSan_childEntries]
    rfl
  · intro h
    let y : StageEntries 2 := fun u => if u = {addSanPos2 6} then 1 else 0
    have he := congrFun ((h (addSanLabel ⟨0, by decide⟩) false).2 y) {addSanPos1 0}
    rw [addSan_childEntries] at he
    have hleft : ({addSanPos1 0} : Finset (Fin (lagrangeWidth 1))).image
        (lagrangeChildMap 1 (addSanPos2 5) false) = {addSanPos2 6} := by decide
    have hright : ({addSanPos1 0} : Finset (Fin (lagrangeWidth 1))).image
        (lagrangeChildMap 1 (addSanPos2 5) true) = {addSanPos2 2} := by decide
    have h26 : ({addSanPos2 2} : Finset (Fin (lagrangeWidth 2))) ≠ {addSanPos2 6} := by decide
    change algebraMap F2 (StageField 1) (stageProjection 2 (y (({addSanPos1 0} : Finset _).image
      (lagrangeChildMap 1 (addSanPos2 5) true)))) = _ at he
    rw [hleft, hright] at he
    simp [y, h26, addSan_projection_one] at he

/-! ### Check 3: stage expansion with two scheduled lowerings (stage three) -/

/-- At stage three the weight is the product over steps `ℓ = 5, 4`; the `ℓ = 4` map acts first. -/
example (data : StageExpansionData 2) (construction : StageExpansionTrace data)
    (h : construction.Valid) (β : Fin data.count) (s₀ s₁ : Finset (Fin (lagrangeWidth 3)))
    (x₀ : (construction.lowerings 0).nodes) (x₁ : (construction.lowerings 1).nodes)
    (h₀ : (construction.label β).val.choice 0 = some (s₀, x₀))
    (h₁ : (construction.label β).val.choice 1 = some (s₁, x₁)) :
    let trace := (construction.label β).val
    (construction.lowerings 0).Valid 5 ∧ (construction.lowerings 1).Valid 4 ∧
      data.weight β = (construction.lowerings 0).weight (trace.current 0) s₀ x₀ *
        (construction.lowerings 1).weight (trace.current 1) s₁ x₁ ∧
      data.entryMap β = ((construction.lowerings 0).entryMap (trace.current 0) s₀ x₀).comp
        ((construction.lowerings 1).entryMap (trace.current 1) s₁ x₁) := by
  intro trace
  obtain ⟨hsteps, hlabels⟩ := h
  obtain ⟨-, -, -, hw, hm⟩ := hlabels β
  refine ⟨(hsteps 0).1, (hsteps 1).1, ?_, ?_⟩
  · rw [hw, Fin.prod_univ_two]
    simp only [h₀, h₁]
    rfl
  · rw [hm]
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
      Fin.succ_zero_eq_one, h₀, h₁, LinearMap.id_comp]
    rfl

private noncomputable def addSanLowerings3 : Fin 2 → LoweringInterpolationData 3 :=
  fun _ => ⟨{0}, fun _ _ _ => 0, fun _ _ _ => 0⟩

/-- Lower the lifted set `{0, 1, 2, 8, 9}` at `ℓ = 5`, then lower `{0, 1, 2, 8}` at `ℓ = 4`. -/
private noncomputable def addSanDoubleTrace : StageLoweringTrace 2 addSanLowerings3 where
  pivot := addSanPos3 0
  childAnswerSet _ := {addSanPos2 0, addSanPos2 1}
  current := ![{addSanPos3 0, addSanPos3 1, addSanPos3 2, addSanPos3 8, addSanPos3 9},
    {addSanPos3 0, addSanPos3 1, addSanPos3 2, addSanPos3 8}, {addSanPos3 0, addSanPos3 1}]
  choice k := some (if k.val = 0 then ∅ else {addSanPos3 0}, ⟨0, mem_singleton_self _⟩)

/-- Keep the four-element lifted set `{0, 1, 2, 8}` at `ℓ = 5`, then lower it at `ℓ = 4`. -/
private noncomputable def addSanKeepTrace : StageLoweringTrace 2 addSanLowerings3 where
  pivot := addSanPos3 0
  childAnswerSet c := if c then {addSanPos2 0} else {addSanPos2 0, addSanPos2 1}
  current := ![{addSanPos3 0, addSanPos3 1, addSanPos3 2, addSanPos3 8},
    {addSanPos3 0, addSanPos3 1, addSanPos3 2, addSanPos3 8}, {addSanPos3 0}]
  choice k := if k.val = 0 then none else some (∅, ⟨0, mem_singleton_self _⟩)

/-- Stage three accepts lower-lower and keep-lower traces, not lowering a 3-set at `ℓ = 4`. -/
example : addSanDoubleTrace.Valid ∧ addSanKeepTrace.Valid ∧
    ¬ ({ addSanDoubleTrace with
        current := ![{addSanPos3 0, addSanPos3 1, addSanPos3 2, addSanPos3 8, addSanPos3 9},
          {addSanPos3 0, addSanPos3 1, addSanPos3 2}, {addSanPos3 0, addSanPos3 1}] } :
      StageLoweringTrace 2 addSanLowerings3).Valid := by
  refine ⟨⟨fun c => by cases c <;> decide, by decide, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩,
    ⟨fun c => by cases c <;> decide, by decide, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · show (addSanDoubleTrace.current 0).card = 5 ∧
      addSanDoubleTrace.current 1 ⊂ addSanDoubleTrace.current 0 ∧
      ∅ ⊆ addSanDoubleTrace.current 1
    decide
  · show (addSanDoubleTrace.current 1).card = 4 ∧
      addSanDoubleTrace.current 2 ⊂ addSanDoubleTrace.current 1 ∧
      {addSanPos3 0} ⊆ addSanDoubleTrace.current 2
    decide
  · show (addSanKeepTrace.current 0).card < 5 ∧
      addSanKeepTrace.current 1 = addSanKeepTrace.current 0
    decide
  · show (addSanKeepTrace.current 1).card = 4 ∧
      addSanKeepTrace.current 2 ⊂ addSanKeepTrace.current 1 ∧ ∅ ⊆ addSanKeepTrace.current 2
    decide
  · intro h
    have h1 := (h.2.2 1).1
    exact (by decide : ¬ ({addSanPos3 0, addSanPos3 1, addSanPos3 2} :
      Finset (Fin (lagrangeWidth 3))).card = 4) h1

/-! ### Check 4: the truncation-trace recursion at depths one and two -/

/-- At depth one the first block takes the left child's changes and the second the right's. -/
example (stage : TruncationStage 1) (ρ : Fin stage.childLabels.count)
    (left right : Finset (Fin (lagrangeWidth 1))) :
    TruncationTrace.terminalFactors (jStar := 1) 1 (stages := (stage, ())) (ρ, left, right)
        ⟨0, by decide⟩ =
      (stage.childTrace.childFunctional ρ false, stage.childTrace.childEntries ρ false) ∧
    TruncationTrace.terminalFactors (jStar := 1) 1 (stages := (stage, ())) (ρ, left, right)
        ⟨1, by decide⟩ =
      (stage.childTrace.childFunctional ρ true, stage.childTrace.childEntries ρ true) ∧
    TruncationTrace.sharedPositions (jStar := 1) 1 (stages := (stage, ())) (ρ, left, right) =
      stage.expansion.liftedAnswerSet (stage.childLabels.parent ρ) := by
  have e₀ : TruncationTrace.terminalFactors (jStar := 1) 1 (stages := (stage, ())) (ρ, left, right)
      ⟨0, by decide⟩ =
        (id ∘ stage.childTrace.childFunctional ρ false,
          id ∘ stage.childTrace.childEntries ρ false) :=
    rfl
  have e₁ : TruncationTrace.terminalFactors (jStar := 1) 1 (stages := (stage, ())) (ρ, left, right)
      ⟨1, by decide⟩ =
        (id ∘ stage.childTrace.childFunctional ρ true,
          id ∘ stage.childTrace.childEntries ρ true) :=
    rfl
  rw [e₀, e₁]
  simp [TruncationTrace.sharedPositions]

/-- At depth two with pivots zero, terminal blocks `1` and `2` lie at `5, 6, 7` and `9, 10, 11`. -/
example (stage₂ : TruncationStage 2) (stage₁ : TruncationStage 1)
    (ρ : Fin stage₂.childLabels.count) (ρl ρr : Fin stage₁.childLabels.count)
    (al bl ar br : Finset (Fin (lagrangeWidth 1)))
    (hp : stage₂.expansion.pivot (stage₂.childLabels.parent ρ) = addSanPos3 0)
    (hpl : stage₁.expansion.pivot (stage₁.childLabels.parent ρl) = addSanPos2 0)
    (hpr : stage₁.expansion.pivot (stage₁.childLabels.parent ρr) = addSanPos2 0) :
    let g₁ := TruncationTrace.terminalGeometry (jStar := 1) 2 (stages := (stage₂, stage₁, ()))
      (ρ, (ρl, al, bl), (ρr, ar, br)) ⟨1, by decide⟩
    let g₂ := TruncationTrace.terminalGeometry (jStar := 1) 2 (stages := (stage₂, stage₁, ()))
      (ρ, (ρl, al, bl), (ρr, ar, br)) ⟨2, by decide⟩
    g₁.1 = bl ∧ (∀ r, (g₁.2 r).val = r.val + 5) ∧ g₂.1 = ar ∧ (∀ r, (g₂.2 r).val = r.val + 9) := by
  intro g₁ g₂
  have e₁ : g₁ = (bl, lagrangeChildMap 2 (stage₂.expansion.pivot (stage₂.childLabels.parent ρ))
      false ∘ (lagrangeChildMap 1 (stage₁.expansion.pivot (stage₁.childLabels.parent ρl)) true ∘
        id)) := rfl
  have e₂ : g₂ = (ar, lagrangeChildMap 2 (stage₂.expansion.pivot (stage₂.childLabels.parent ρ))
      true ∘ (lagrangeChildMap 1 (stage₁.expansion.pivot (stage₁.childLabels.parent ρr)) false ∘
        id)) := rfl
  rw [e₁, e₂, hp, hpl, hpr]
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> dsimp only <;> decide

/-- At depth two the left subtree's shared set lands in the first copy, giving `{0, 1, 10}`. -/
example (stage₂ : TruncationStage 2) (stage₁ : TruncationStage 1)
    (ρ : Fin stage₂.childLabels.count) (ρl ρr : Fin stage₁.childLabels.count)
    (al bl ar br : Finset (Fin (lagrangeWidth 1)))
    (hp : stage₂.expansion.pivot (stage₂.childLabels.parent ρ) = addSanPos3 0)
    (hpl : stage₁.expansion.pivot (stage₁.childLabels.parent ρl) = addSanPos2 0)
    (hpr : stage₁.expansion.pivot (stage₁.childLabels.parent ρr) = addSanPos2 2)
    (hc : stage₂.expansion.childAnswerSet (stage₂.childLabels.parent ρ) = fun _ => ∅)
    (hcl : stage₁.expansion.childAnswerSet (stage₁.childLabels.parent ρl) = fun _ => ∅)
    (hcr : stage₁.expansion.childAnswerSet (stage₁.childLabels.parent ρr) = fun _ => ∅) :
    TruncationTrace.sharedPositions (jStar := 1) 2 (stages := (stage₂, stage₁, ()))
      (ρ, (ρl, al, bl), (ρr, ar, br)) = {addSanPos3 0, addSanPos3 1, addSanPos3 10} := by
  simp only [TruncationTrace.sharedPositions, StageExpansionData.liftedAnswerSet, hp, hpl, hpr,
    hc, hcl, hcr]
  decide

/-- At depth two the top stage's child change is applied first and the stage-one change second. -/
example (stage₂ : TruncationStage 2) (stage₁ : TruncationStage 1)
    (ρ : Fin stage₂.childLabels.count) (ρl ρr : Fin stage₁.childLabels.count)
    (al bl ar br : Finset (Fin (lagrangeWidth 1))) :
    TruncationTrace.terminalFactors (jStar := 1) 2 (stages := (stage₂, stage₁, ()))
        (ρ, (ρl, al, bl), (ρr, ar, br)) ⟨2, by decide⟩ =
      (stage₁.childTrace.childFunctional ρr false ∘ stage₂.childTrace.childFunctional ρ true,
        stage₁.childTrace.childEntries ρr false ∘ stage₂.childTrace.childEntries ρ true) := by
  have e : TruncationTrace.terminalFactors (jStar := 1) 2 (stages := (stage₂, stage₁, ()))
      (ρ, (ρl, al, bl), (ρr, ar, br)) ⟨2, by decide⟩ =
        ((id ∘ stage₁.childTrace.childFunctional ρr false) ∘
            stage₂.childTrace.childFunctional ρ true,
          (id ∘ stage₁.childTrace.childEntries ρr false) ∘ stage₂.childTrace.childEntries ρ true) :=
    rfl
  rw [e, Function.id_comp, Function.id_comp]

/-! ## The node choice

`NodeChoice.Valid` against the paper's sizes at the first instances; the step index of
`StageExpansionTrace.UsesNodes`; every level of `TruncationStages.UsesNodes`; the two-children
formulas with a stage weight other than one and with two nodes. Each check fails for the wrong
variants its docstring names. -/

/-! ### `NodeChoice.Valid`: the sizes at the first instances, against the paper's numbers -/

/-- Every valid node choice has `|Ξ_3| = 11` at stage two, `|Ξ_5| = 37` and `|Ξ_4| = 28` at stage
three, and `|Ξ'| = 23` and `61` for the two-children steps into stages one and two. These are
`1 + (D + 1)(ℓ - 1)` with `D = 2^j` and `1 + 2^(J-1)(m_J - 1)` with `m_J = 4(J + 1)`. Fails if the
lowering size drops the `+ 1` in `D + 1` (9, 28, 21), uses `ℓ` for `ℓ - 1` (16, 46, 37), or if the
child size uses `m_j` in place of `m_{j+1}` (15, 47). -/
theorem r2a_nodeChoice_sizes (ξ : NodeChoice) (hξ : ξ.Valid) :
    (ξ.lowering 2 3).card = 11 ∧ (ξ.lowering 3 5).card = 37 ∧ (ξ.lowering 3 4).card = 28 ∧
      (ξ.child 1).card = 23 ∧ (ξ.child 2).card = 61 := by
  obtain ⟨hl, hc⟩ := hξ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl 2 3 (by norm_num) (by norm_num) (by norm_num)]; rfl
  · rw [hl 3 5 (by norm_num) (by norm_num) (by norm_num)]; rfl
  · rw [hl 3 4 (by norm_num) (by norm_num) (by norm_num)]; rfl
  · rw [hc 1 (by norm_num)]; rfl
  · rw [hc 2 (by norm_num)]; rfl

/-! ### `StageExpansionTrace.UsesNodes`: the step index `ℓ = 2(j+1) - 1 - k` -/

/-- For a valid node choice, the node set that `UsesNodes` assigns to step `k` of stage `j + 1` has
exactly the size that `LoweringInterpolationData.Valid` requires at the step size
`ℓ = 2(j+1) - 1 - k` used by `StageExpansionTrace.Valid`. So the two definitions read the same `ℓ`,
and that `ℓ` lies in the range where `NodeChoice.Valid` constrains the set. Fails if `UsesNodes`
reads `ξ.lowering (j + 1) ℓ'` for another `ℓ'`, such as the paper-stage `2j - 1 - k` or `ℓ - 1`. -/
theorem r2a_usesNodes_card {j : ℕ} {data : StageExpansionData j} (tr : StageExpansionTrace data)
    (ξ : NodeChoice) (hξ : ξ.Valid) (hu : tr.UsesNodes ξ) (k : Fin j) :
    (tr.lowerings k).nodes.card = 1 + (2 ^ (j + 1) + 1) * (2 * (j + 1) - 1 - k.val - 1) := by
  rw [hu k]
  have hk := k.isLt
  exact hξ.1 (j + 1) (2 * (j + 1) - 1 - k.val) (by omega) (by omega) (by omega)

/-- At stage three the two steps get node sets of 37 and 28 elements, the sizes for `ℓ = 5, 4`. -/
example (data : StageExpansionData 2) (tr : StageExpansionTrace data) (ξ : NodeChoice)
    (hξ : ξ.Valid) (hu : tr.UsesNodes ξ) :
    (tr.lowerings 0).nodes.card = 37 ∧ (tr.lowerings 1).nodes.card = 28 := by
  refine ⟨?_, ?_⟩
  · rw [r2a_usesNodes_card tr ξ hξ hu 0]; rfl
  · rw [r2a_usesNodes_card tr ξ hξ hu 1]; rfl

/-- A node choice with `Ξ_3 = {0}` at stage two and empty sets elsewhere. -/
private noncomputable def r2aChoice (z : StageField 2) : NodeChoice :=
  ⟨fun j ℓ => by
    classical
    exact if h : j = 2 ∧ ℓ = 3 then h.1 ▸ ({z} : Finset (StageField 2)) else ∅,
   fun _ => ∅⟩

/-- One lowering step at stage two, on the node set `{0}`. -/
private noncomputable def r2aLowerings : Fin 1 → LoweringInterpolationData 2 :=
  fun _ => ⟨{0}, fun _ _ _ => 0, fun _ _ _ => 0⟩

/-- A stage-two expansion trace with that single step; the label set is irrelevant here. -/
private noncomputable def r2aTrace (data : StageExpansionData 1)
    (e : Fin data.count ≃ {t : StageLoweringTrace 1 r2aLowerings // t.Valid}) :
    StageExpansionTrace data :=
  ⟨r2aLowerings, e⟩

/-- The single step of stage two uses `Ξ_3`: the trace uses the choice with `Ξ_3 = {0}` and not
the one with `Ξ_3 = {1}`. Fails if `UsesNodes` reads `Ξ_2` (index `2(j+1) - 2 - k`) or
`Ξ_1` (the paper-stage index `2j - 1 - k`), which are empty here. -/
example (data : StageExpansionData 1)
    (e : Fin data.count ≃ {t : StageLoweringTrace 1 r2aLowerings // t.Valid}) :
    (r2aTrace data e).UsesNodes (r2aChoice 0) ∧ ¬ (r2aTrace data e).UsesNodes (r2aChoice 1) := by
  classical
  refine ⟨fun k => ?_, fun h => ?_⟩
  · have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simp [r2aTrace, r2aLowerings, r2aChoice]
  · have h0 := h 0
    simp only [r2aTrace, r2aLowerings, r2aChoice] at h0
    simp at h0

/-! ### `TruncationStages.UsesNodes`: every level of the recursion -/

/-- At depth two the predicate covers both stages: the lowering steps and the child set of the top
stage `jStar + 1`, then those of stage `jStar`. Fails if the recursion drops the earlier stages,
or checks only the lowering steps or only the child sets. -/
example (ξ : NodeChoice) (jStar : ℕ) (top : TruncationStage (jStar + 1))
    (bottom : TruncationStage (jStar + 0)) :
    TruncationStages.UsesNodes (jStar := jStar) ξ 2 (top, bottom, ()) ↔
      (top.expansionTrace.UsesNodes ξ ∧ top.childTrace.nodes = ξ.child (jStar + 1)) ∧
        (bottom.expansionTrace.UsesNodes ξ ∧ bottom.childTrace.nodes = ξ.child (jStar + 0)) := by
  simp only [TruncationStages.UsesNodes, and_true, and_assoc]

/-! ### `TwoChildrenTrace.childFunctional` with a stage weight other than one -/

/-- `θ_2` is the basis vector of index one. -/
private theorem r2a_basis_one : stageFieldBasis 2 ⟨1, by decide⟩ = stageFieldGenerator 2 := by
  simp [stageFieldBasis, galoisBasis, stageFieldGenerator]

/-- `π_2(θ_2) = 0`. -/
private theorem r2a_projection_gen : stageProjection 2 (stageFieldGenerator 2) = 0 := by
  rw [← r2a_basis_one]
  simp [stageProjection, Module.Basis.coord_apply]

private theorem r2a_projection_one (j : ℕ) : stageProjection j 1 = 1 := by
  have h0 : stageFieldBasis j ⟨0, by unfold stageFieldDegree; omega⟩ = 1 := by
    simp [stageFieldBasis, galoisBasis]
  rw [← h0]
  simp [stageProjection]

/-- One stage-two label with weight `θ_2` and the identity map. -/
private noncomputable def r2aStage : StageExpansionData 1 :=
  ⟨1, fun _ => ⟨5, by decide⟩, fun _ _ => ∅, fun _ => ∅, fun _ => stageFieldGenerator 2,
    fun _ => LinearMap.id⟩

private noncomputable abbrev r2aNodes : Finset (StageField 1) := {0}

private noncomputable def r2aKey :=
  (Fintype.equivFin (Fin r2aStage.count × Fin (stageFieldDegree 2) × r2aNodes × r2aNodes)).symm

private noncomputable def r2aChildLabels : TwoChildrenLabels r2aStage :=
  ⟨_, fun ρ => (r2aKey ρ).1⟩

private noncomputable def r2aChildTrace : TwoChildrenTrace r2aChildLabels :=
  ⟨r2aNodes, r2aKey⟩

private noncomputable def r2aZero : (r2aNodes : Finset (StageField 1)) := ⟨0, mem_singleton_self 0⟩

/-- The child label with basis index zero and node zero on both sides. -/
private noncomputable def r2aLabel0 : Fin r2aChildLabels.count :=
  r2aKey.symm (⟨0, Nat.one_pos⟩, ⟨0, by decide⟩, r2aZero, r2aZero)

/-- With one node, the weight of a functional `χ` is `χ(1)`. -/
private theorem r2a_weight_single {K E : Type*} [Field K] [Field E] [Algebra F2 K]
    [Algebra F2 E] [DecidableEq E] (θ : K) (χ : K →ₗ[F2] F2) (nodes : Finset E) (x : nodes)
    (hn : nodes = {(x : E)}) : interpolationWeight θ χ nodes x = algebraMap F2 E (χ 1) := by
  obtain ⟨e, he⟩ := x
  simp only at hn
  subst hn
  simp [interpolationWeight, Lagrange.basis_singleton]

open Classical in
private theorem r2a_childFunctional (right : Bool) (ψ : StageField 2 →ₗ[F2] F2) :
    r2aChildTrace.childFunctional r2aLabel0 right ψ =
      (stageProjection 1).comp (LinearMap.mulLeft F2 (algebraMap F2 (StageField 1)
        (if right then ψ (stageFieldGenerator 2)
          else (stageFieldBasis 2).coord ⟨0, by decide⟩ 1))) := by
  have hlab : r2aChildTrace.label r2aLabel0 = (⟨0, Nat.one_pos⟩, ⟨0, by decide⟩, r2aZero, r2aZero) :=
    r2aKey.apply_symm_apply _
  have hw : ∀ χ : StageField 2 →ₗ[F2] F2,
      interpolationWeight (stageFieldGenerator 2) χ r2aChildTrace.nodes r2aZero =
        algebraMap F2 (StageField 1) (χ 1) :=
    fun χ => r2a_weight_single _ χ _ r2aZero rfl
  simp only [TwoChildrenTrace.childFunctional, hlab]
  cases right <;> simp [hw, r2aStage]

/-- With stage weight `θ_2`, the right child's functional at basis index zero is
`π_1 ∘ (π_2(θ_2) ·) = 0`, while the left child's is `π_1`. Fails if the right child's functional
omits the weight `ω_β` (it would be `π_1`), or puts it on the left child (the left would be `0`). -/
example :
    r2aChildTrace.childFunctional r2aLabel0 true (stageProjection 2) = 0 ∧
      r2aChildTrace.childFunctional r2aLabel0 false (stageProjection 2) = stageProjection 1 := by
  have hcoord0 : (stageFieldBasis 2).coord ⟨0, by decide⟩ 1 = 1 := r2a_projection_one 2
  refine ⟨?_, ?_⟩
  · rw [r2a_childFunctional]
    simp [r2a_projection_gen]
  · rw [r2a_childFunctional]
    simp [hcoord0]

/-! ### `TwoChildrenTrace.childEntries` with two nodes -/

/-- The polynomial of `θ_2` is `X`, so evaluating it at a node gives the node. -/
private theorem r2a_eval_gen (x : StageField 1) :
    evaluatePowerBasis (stageFieldBasis 2) x (stageFieldGenerator 2) = x := by
  rw [← r2a_basis_one]
  simp [evaluatePowerBasis, Module.Basis.coord_apply, Finsupp.single_apply]

open Classical in
private noncomputable abbrev r2aNodes2 : Finset (StageField 1) := {0, 1}

private noncomputable def r2aKey2 :=
  (Fintype.equivFin (Fin r2aStage.count × Fin (stageFieldDegree 2) × r2aNodes2 × r2aNodes2)).symm

private noncomputable def r2aChildLabels2 : TwoChildrenLabels r2aStage :=
  ⟨_, fun ρ => (r2aKey2 ρ).1⟩

private noncomputable def r2aChildTrace2 : TwoChildrenTrace r2aChildLabels2 :=
  ⟨r2aNodes2, r2aKey2⟩

private noncomputable def r2aN0 : (r2aNodes2 : Finset (StageField 1)) := ⟨0, by simp⟩

private noncomputable def r2aN1 : (r2aNodes2 : Finset (StageField 1)) := ⟨1, by simp⟩

/-- The child label with basis index zero, left node `0` and right node `1`. -/
private noncomputable def r2aLabel01 : Fin r2aChildLabels2.count :=
  r2aKey2.symm (⟨0, Nat.one_pos⟩, ⟨0, by decide⟩, r2aN0, r2aN1)

/-- With every entry equal to `θ_2` (whose polynomial is `X`), the left child's entries are the
left node `0` and the right child's are the right node `1`. Fails if both children use the same
node, or if the nodes are swapped; the one-node checks of `Sanity/Truncation.lean` cannot see
either. -/
example (u : Finset (Fin (lagrangeWidth 1))) :
    let y : StageEntries 2 := fun _ => stageFieldGenerator 2
    r2aChildTrace2.childEntries r2aLabel01 false y u = 0 ∧
      r2aChildTrace2.childEntries r2aLabel01 true y u = 1 := by
  intro y
  have hlab : r2aChildTrace2.label r2aLabel01 = (⟨0, Nat.one_pos⟩, ⟨0, by decide⟩, r2aN0, r2aN1) :=
    r2aKey2.apply_symm_apply _
  refine ⟨?_, ?_⟩
  · simp only [TwoChildrenTrace.childEntries, hlab]
    simp [r2aStage, y, r2a_eval_gen, r2aN0]
  · simp only [TwoChildrenTrace.childEntries, hlab]
    simp [r2aStage, y, r2a_eval_gen, r2aN1]

/-! ### `TwoChildrenTrace.childFunctional` with two nodes -/

/-- The basis of `E_2` is `1, θ_2, θ_2², …`. -/
private theorem r2a_basis_pow (k : ℕ) (hk : k < stageFieldDegree 2) :
    stageFieldBasis 2 ⟨k, hk⟩ = stageFieldGenerator 2 ^ k := by
  simp [stageFieldBasis, galoisBasis, stageFieldGenerator]

private theorem r2a_coord_pow (i k : ℕ) (hi : i < stageFieldDegree 2) (hk : k < stageFieldDegree 2) :
    (stageFieldBasis 2).coord ⟨i, hi⟩ (stageFieldGenerator 2 ^ k) = if k = i then 1 else 0 := by
  rw [← r2a_basis_pow k hk, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff]

open Classical in
/-- Over the nodes `{0, 1}`, `L_0 = X + 1` and `L_1 = X`, so `a^χ_0 = χ(1) + χ(θ)`. -/
private theorem r2a_weight_node0 (χ : StageField 2 →ₗ[F2] F2) :
    interpolationWeight (stageFieldGenerator 2) χ r2aChildTrace2.nodes r2aN0 =
      algebraMap F2 (StageField 1) (χ 1 + χ (stageFieldGenerator 2)) := by
  have h01 : (0 : StageField 1) ≠ 1 := zero_ne_one
  have hneg : -(1 : StageField 1) = 1 := CharTwo.neg_eq 1
  change interpolationWeight (stageFieldGenerator 2) χ ({0, 1} : Finset (StageField 1)) r2aN0 = _
  simp [interpolationWeight, Finset.sum_range_succ, Lagrange.basis, Lagrange.basisDivisor,
    Finset.erase_insert_eq_erase, h01, Polynomial.coeff_X, Polynomial.coeff_one, map_add, hneg,
    r2aN0]

open Classical in
/-- Over the nodes `{0, 1}`, `a^χ_1 = χ(θ)`. -/
private theorem r2a_weight_node1 (χ : StageField 2 →ₗ[F2] F2) :
    interpolationWeight (stageFieldGenerator 2) χ r2aChildTrace2.nodes r2aN1 =
      algebraMap F2 (StageField 1) (χ (stageFieldGenerator 2)) := by
  have h01 : (0 : StageField 1) ≠ 1 := zero_ne_one
  have he : ({0, 1} : Finset (StageField 1)).erase 1 = {0} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨h1, h | h⟩
      · exact h
      · exact absurd h h1
    · rintro rfl; exact ⟨h01, Or.inl rfl⟩
  change interpolationWeight (stageFieldGenerator 2) χ ({0, 1} : Finset (StageField 1)) r2aN1 = _
  have hcard : ({0, 1} : Finset (StageField 1)).card = 2 := by
    rw [card_insert_of_notMem (by simp)]; rfl
  simp [interpolationWeight, hcard, Lagrange.basis, Lagrange.basisDivisor, he,
    Polynomial.coeff_X, r2aN1]

/-- With left node `0`, right node `1` and stage weight `θ_2`: the left functional at basis index
zero is `π_1` (`a_0 = χ_0(1) + χ_0(θ) = 1`), and for `ψ` the coordinate of `θ_2` the right one is
`0` (`a_1 = ψ(θ_2 · θ_2) = 0`). Fails if a child interpolates at the other child's node (left: `0`,
right: `π_1`), or if the right functional omits `ω_β` (right: `π_1`). -/
example :
    r2aChildTrace2.childFunctional r2aLabel01 false (stageProjection 2) = stageProjection 1 ∧
      r2aChildTrace2.childFunctional r2aLabel01 true ((stageFieldBasis 2).coord ⟨1, by decide⟩) =
        0 := by
  have hlab : r2aChildTrace2.label r2aLabel01 = (⟨0, Nat.one_pos⟩, ⟨0, by decide⟩, r2aN0, r2aN1) :=
    r2aKey2.apply_symm_apply _
  have c00 := r2a_coord_pow 0 0 (by decide) (by decide)
  have c01 := r2a_coord_pow 0 1 (by decide) (by decide)
  have c12 := r2a_coord_pow 1 2 (by decide) (by decide)
  simp only [pow_zero, pow_one] at c00 c01
  refine ⟨?_, ?_⟩
  · simp only [TwoChildrenTrace.childFunctional, hlab]
    simp [r2a_weight_node0, c00, c01]
  · simp only [TwoChildrenTrace.childFunctional, hlab]
    simp [r2a_weight_node1, r2aStage, r2aChildLabels2, ← pow_two, c12]

end DesignPIR.Sanity
