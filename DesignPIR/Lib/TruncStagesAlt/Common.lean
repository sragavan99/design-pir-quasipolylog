import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower
import DesignPIR.Lib.CycleLift.Blocks

/-! # Stage-field and cycle-block facts for truncation -/

namespace DesignPIR.Lib.TruncStagesAlt

open Finset
open CycleLift

noncomputable section

theorem stageFieldBasis_apply (j : ℕ) (i : Fin (stageFieldDegree j)) :
    stageFieldBasis j i = stageFieldGenerator j ^ i.val := by
  simp only [stageFieldBasis, galoisBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    finCongr_symm, finCongr_apply, Fin.val_cast, stageFieldGenerator]

theorem stageProjection_one (j : ℕ) : stageProjection j 1 = 1 := by
  have h : stageFieldBasis j ⟨0, by unfold stageFieldDegree; omega⟩ = 1 := by
    rw [stageFieldBasis_apply, Fin.val_mk, pow_zero]
  rw [← h]
  simp [stageProjection]

theorem stageProjection_algebraMap (j : ℕ) (x : F2) :
    stageProjection j (algebraMap F2 (StageField j) x) = x := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, stageProjection_one, smul_eq_mul,
    mul_one]

theorem evalAnswerCoefficient_ofBinary (ht : Legacy.Statements.lem_tower) {j : ℕ}
    (a : Finset (Fin (lagrangeWidth j))) (y : EntryVector F2 (Fin (lagrangeWidth j))) :
    (lagrangeTower j).evalAnswerCoefficient a (y.ofBinary (R := StageField j)) =
      algebraMap F2 (StageField j) ((lagrangeTower j).answerCoefficient a y) := by
  rw [(ht j).2.2.2.2.2 a y]
  simp only [MLPoly.evalAnswerCoefficient, map_sum, map_prod, EntryVector.ofBinary]

theorem lagrangeChildMap_injective (j : ℕ) (p : Fin (lagrangeWidth (j + 1))) (c : Bool) :
    Function.Injective (lagrangeChildMap j p c) :=
  (lagrangeLiftPosition j).injective.comp (blockMap_injective _)

private theorem lagrangeChildMap_mem_block {j : ℕ} (p : Fin (lagrangeWidth (j + 1)))
    (c : Bool) (x : Fin (lagrangeWidth (j + 1))) :
    x ∈ univ.image (lagrangeChildMap j p c) ↔
      (lagrangeLiftPosition j).symm x ∈
        block (if c then cycAdd ((lagrangeLiftPosition j).symm p) (lagrangeWidth j)
          else (lagrangeLiftPosition j).symm p) := by
  simp only [lagrangeChildMap, block, mem_image, mem_univ, true_and, ← Equiv.eq_symm_apply]

theorem lagrangeChildMaps_disjoint (j : ℕ) (p : Fin (lagrangeWidth (j + 1))) :
    Disjoint (univ.image (lagrangeChildMap j p false)) (univ.image (lagrangeChildMap j p true)) := by
  rw [disjoint_left]
  intro x hx hy
  exact (disjoint_left.mp (disjoint_blocks ((lagrangeLiftPosition j).symm p)))
    ((lagrangeChildMap_mem_block p false x).mp hx)
    ((lagrangeChildMap_mem_block p true x).mp hy)

theorem lagrangeChildMaps_cover (j : ℕ) (p x : Fin (lagrangeWidth (j + 1))) :
    x = p ∨ x ∈ univ.image (lagrangeChildMap j p false) ∨
      x ∈ univ.image (lagrangeChildMap j p true) := by
  rw [lagrangeChildMap_mem_block, lagrangeChildMap_mem_block]
  let e := lagrangeLiftPosition j
  have h : e.symm x ∈ insert (e.symm p)
      (block (e.symm p) ∪ block (cycAdd (e.symm p) (lagrangeWidth j))) := by
    rw [insert_union_blocks]
    exact mem_univ _
  simpa only [mem_insert, mem_union, EmbeddingLike.apply_eq_iff_eq, Bool.false_eq_true,
    ite_false, ite_true, e] using h

theorem liftedAnswerSet_card_le {j : ℕ} {stage : StageExpansionData j}
    (hs : stage.Valid) (β : Fin stage.count) :
    (stage.liftedAnswerSet β).card ≤ 2 * j + 1 := by
  apply (card_insert_le _ _).trans
  have hl : ((stage.childAnswerSet β false).image
      (lagrangeChildMap j (stage.pivot β) false)).card ≤ j :=
    card_image_le.trans (hs.child_answer_card_le β false)
  have hr : ((stage.childAnswerSet β true).image
      (lagrangeChildMap j (stage.pivot β) true)).card ≤ j :=
    card_image_le.trans (hs.child_answer_card_le β true)
  have h := card_union_le ((stage.childAnswerSet β false).image
      (lagrangeChildMap j (stage.pivot β) false)) ((stage.childAnswerSet β true).image
      (lagrangeChildMap j (stage.pivot β) true))
  omega

theorem pivot_mem_liftedAnswerSet {j : ℕ} (stage : StageExpansionData j) (β : Fin stage.count) :
    stage.pivot β ∈ stage.liftedAnswerSet β := mem_insert_self _ _

theorem mem_extendedEntryIndices {X : Type} [DecidableEq X] {i u a : Finset X} :
    i ∈ extendedEntryIndices u a ↔ ∃ v ⊆ a, u ∪ v = i := by
  simp only [extendedEntryIndices, mem_image, mem_powerset]

theorem dependsOn_child_comp {R S T X Z : Type} [DecidableEq X] [DecidableEq Z]
    (child : EntryVector R X → EntryVector S Z) (terminal : EntryVector S Z → T)
    (φ : Z → X) (u v : Finset Z) (a : Finset X)
    (hchild : ∀ i, EntryVector.DependsOn (fun y => child y i) (extendedEntryIndices (i.image φ) a))
    (hterminal : EntryVector.DependsOn terminal (extendedEntryIndices u v)) :
    EntryVector.DependsOn (terminal ∘ child)
      (extendedEntryIndices (u.image φ) (a ∪ v.image φ)) := by
  intro y z h
  apply hterminal
  intro i hi
  obtain ⟨w, hw, rfl⟩ := mem_extendedEntryIndices.mp hi
  apply hchild
  intro l hl
  obtain ⟨s, hs, rfl⟩ := mem_extendedEntryIndices.mp hl
  apply h
  apply mem_extendedEntryIndices.mpr
  refine ⟨w.image φ ∪ s, union_subset (fun p hp => mem_union_right _ ?_) ?_, ?_⟩
  · exact image_subset_image hw hp
  · exact hs.trans subset_union_left
  · rw [image_union, union_assoc]

/-- Evaluate a coordinate polynomial over another field as an `F₂`-linear map. -/
def evaluatePowerBasisLinear {K E : Type} [Field K] [Field E] [Algebra F2 K] [Algebra F2 E]
    {m : ℕ} (basis : Module.Basis (Fin m) F2 K) (x : E) : K →ₗ[F2] E :=
  ∑ i : Fin m, x ^ i.val • (Algebra.linearMap F2 E).comp (basis.coord i)

theorem evaluatePowerBasisLinear_apply {K E : Type} [Field K] [Field E]
    [Algebra F2 K] [Algebra F2 E] {m : ℕ} (basis : Module.Basis (Fin m) F2 K)
    (x : E) (c : K) : evaluatePowerBasisLinear basis x c = evaluatePowerBasis basis x c := by
  simp only [evaluatePowerBasisLinear, evaluatePowerBasis, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul, mul_comm]

/-- Each coordinate is pulled back to the child block and evaluated at its interpolation node. -/
def childEntryMap {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (trace : TwoChildrenTrace labels) (ρ : Fin labels.count) (c : Bool) :
    StageEntries (j + 1) →ₗ[F2] StageEntries j :=
  let β := labels.parent ρ
  let x : StageField j := if c then (trace.label ρ).2.2.2.val else (trace.label ρ).2.2.1.val
  LinearMap.pi fun u =>
    (evaluatePowerBasisLinear (stageFieldBasis (j + 1)) x).comp
      (((LinearMap.proj (u.image (lagrangeChildMap j (stage.pivot β) c))).comp
        (stage.entryMap β)).restrictScalars F2)

theorem childEntryMap_apply {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (trace : TwoChildrenTrace labels) (ρ : Fin labels.count) (c : Bool) (y : StageEntries (j + 1)) :
    childEntryMap trace ρ c y = trace.childEntries ρ c y := by
  funext u
  simp only [childEntryMap, TwoChildrenTrace.childEntries, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.proj_apply,
    evaluatePowerBasisLinear_apply]

def childrenData {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (trace : TwoChildrenTrace labels) (ψ : StageField (j + 1) →ₗ[F2] F2) : TwoChildrenData labels where
  functional ρ c := trace.childFunctional ρ c ψ
  entryMap := childEntryMap trace

theorem childrenData_matches {j : ℕ} {stage : StageExpansionData j} {labels : TwoChildrenLabels stage}
    (trace : TwoChildrenTrace labels) (ψ : StageField (j + 1) →ₗ[F2] F2) :
    trace.MatchesData (childrenData trace ψ) ψ :=
  fun ρ c => ⟨rfl, childEntryMap_apply trace ρ c⟩

end

end DesignPIR.Lib.TruncStagesAlt
