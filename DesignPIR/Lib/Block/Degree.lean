import DesignPIR.Lib.EveryChoice.BlockSummary
import DesignPIR.Lib.BooleanCube.Coefficients

/-! Table-degree bounds under substitution of field-valued linear entries. -/

namespace DesignPIR.Lib.Block

open Finset DesignPIR.Lib.BooleanCube

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem cubeDeg_le_iff {V : Type} [AddCommMonoid V]
    {g : (S → F2) → V} {d : WithBot ℕ} :
    cubeDeg g ≤ d ↔ ∀ T, cubeCoeff g T ≠ 0 → (T.card : WithBot ℕ) ≤ d := by
  classical
  simp [cubeDeg, Finset.sup_le_iff]

omit [Fintype S] in
private theorem cubeCoeff_sum {I V : Type} [AddCommMonoid V]
    (M : Finset I) (f : I → (S → F2) → V) (T : Finset S) :
    cubeCoeff (fun x => ∑ i ∈ M, f i x) T = ∑ i ∈ M, cubeCoeff (f i) T := by
  unfold cubeCoeff
  exact sum_comm

omit [Fintype S] in
private theorem cubeCoeff_smul_const {V : Type} [AddCommMonoid V] [Module F2 V]
    (f : (S → F2) → F2) (v : V) (T : Finset S) :
    cubeCoeff (fun x => f x • v) T = cubeCoeff f T • v := by
  unfold cubeCoeff
  exact sum_smul.symm

private theorem cubeDeg_sum_le {I V : Type} [AddCommMonoid V]
    {M : Finset I} {f : I → (S → F2) → V} {d : WithBot ℕ}
    (h : ∀ i ∈ M, cubeDeg (f i) ≤ d) : cubeDeg (fun x => ∑ i ∈ M, f i x) ≤ d := by
  refine cubeDeg_le_iff.mpr fun T hT => ?_
  by_contra hTd
  apply hT
  rw [cubeCoeff_sum]
  refine sum_eq_zero fun i hi => ?_
  by_contra hne
  exact hTd ((cubeDeg_le_iff.mp (h i hi)) T hne)

private theorem cubeDeg_monomial_le {V : Type} [AddCommMonoid V] [Module F2 V]
    (R : Finset S) (v : V) {d : ℕ} (h : v ≠ 0 → R.card ≤ d) :
    cubeDeg (fun x => cubeMono R x • v) ≤ (d : WithBot ℕ) := by
  refine cubeDeg_le_iff.mpr fun T hT => ?_
  rw [cubeCoeff_smul_const, cubeCoeff_cubeMono] at hT
  by_cases hTR : T = R
  · subst T
    exact WithBot.coe_le_coe.mpr (h (by simpa using hT))
  · simp [hTR] at hT

private theorem cubeMono_union_eq_mul (R T : Finset S) (x : S → F2) :
    cubeMono (R ∪ T) x = cubeMono R x * cubeMono T x := by
  obtain ⟨U, rfl⟩ := (indEquiv (S := S)).surjective x
  change cubeMono (R ∪ T) (ind U) = cubeMono R (ind U) * cubeMono T (ind U)
  by_cases hR : R ⊆ U <;> by_cases hT : T ⊆ U <;> simp [cubeMono_ind, union_subset_iff, hR, hT]

private theorem cubeDeg_mul_le {K : Type} [CommRing K] [Algebra F2 K]
    {f g : (S → F2) → K} {a b : ℕ} (hf : cubeDeg f ≤ a) (hg : cubeDeg g ≤ b) :
    cubeDeg (fun x => f x * g x) ≤ ((a + b : ℕ) : WithBot ℕ) := by
  have expand : (fun x => f x * g x) = fun x =>
      ∑ R : Finset S, ∑ T : Finset S, cubeMono (R ∪ T) x • (cubeCoeff f R * cubeCoeff g T) := by
    funext x
    rw [eq_sum_cubeMono_smul_cubeCoeff f x, eq_sum_cubeMono_smul_cubeCoeff g x]
    simp only [Algebra.smul_def]
    rw [sum_mul]
    simp only [mul_sum, cubeMono_union_eq_mul, map_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  rw [expand]
  apply cubeDeg_sum_le
  intro R _
  apply cubeDeg_sum_le
  intro T _
  apply cubeDeg_monomial_le
  intro h
  have hR := WithBot.coe_le_coe.mp (cubeDeg_le_iff.mp hf R (left_ne_zero_of_mul h))
  have hT := WithBot.coe_le_coe.mp (cubeDeg_le_iff.mp hg T (right_ne_zero_of_mul h))
  exact (card_union_le R T).trans (Nat.add_le_add hR hT)

private theorem cubeDeg_linear_le {V : Type} [AddCommMonoid V] [Module F2 V]
    (L : (S → F2) →ₗ[F2] V) : cubeDeg L ≤ 1 := by
  have expand : (fun x => L x) = fun x => ∑ i : S, cubeMono {i} x • L (Pi.single i 1) := by
    funext x
    have hx : (∑ i : S, x i • Pi.single i (1 : F2)) = x := by
      simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
    calc
      L x = L (∑ i : S, x i • Pi.single i 1) := congrArg L hx.symm
      _ = _ := by simp [cubeMono, map_sum]
  change cubeDeg (fun x => L x) ≤ 1
  rw [expand]
  exact cubeDeg_sum_le fun i _ => cubeDeg_monomial_le {i} _ (d := 1) (by simp)

private theorem cubeDeg_prod_linear_le {I K : Type} [DecidableEq I]
    [CommRing K] [Algebra F2 K] (M : Finset I) (L : I → (S → F2) →ₗ[F2] K) :
    cubeDeg (fun x => ∏ i ∈ M, L i x) ≤ (M.card : WithBot ℕ) := by
  induction M using Finset.induction_on with
  | empty =>
    simpa [cubeMono] using (cubeDeg_monomial_le (∅ : Finset S) (1 : K) (d := 0) (by simp))
  | @insert i M hi ih =>
    simpa only [prod_insert hi, card_insert_of_notMem hi, Nat.add_comm M.card] using
      cubeDeg_mul_le (a := 1) (cubeDeg_linear_le (L i)) ih

private theorem cubeDeg_comp_linear_le {V W : Type} [AddCommMonoid V] [Module F2 V]
    [AddCommMonoid W] [Module F2 W] (ψ : V →ₗ[F2] W) (f : (S → F2) → V) :
    cubeDeg (fun x => ψ (f x)) ≤ cubeDeg f := by
  refine cubeDeg_le_iff.mpr fun T hT => ?_
  apply (cubeDeg_le_iff (g := f)).mp le_rfl T
  intro h
  apply hT
  simp only [cubeCoeff] at h ⊢
  rw [← map_sum, h, map_zero]

/-- Evaluating a coefficient on linear entry forms and applying a linear functional preserves
its bound on the number of factors in an entry monomial. -/
theorem cubeDeg_evalAnswerCoefficient_le {X K V : Type} [Fintype X] [DecidableEq X]
    [CommRing K] [Algebra F2 K] [AddCommMonoid V] [Module F2 V]
    (F : MLPoly X) {d : ℕ} (hF : F.HasTableDegree d) (a : Finset X)
    (L : Finset X → (S → F2) →ₗ[F2] K) (ψ : K →ₗ[F2] V) :
    cubeDeg (fun x => ψ (F.evalAnswerCoefficient a (fun u => L u x))) ≤ (d : WithBot ℕ) := by
  refine (cubeDeg_comp_linear_le ψ _).trans ?_
  unfold MLPoly.evalAnswerCoefficient
  refine cubeDeg_sum_le fun m hm => (cubeDeg_prod_linear_le m.2 L).trans ?_
  exact WithBot.coe_le_coe.mpr (hF m (mem_filter.mp hm).1)

private noncomputable def layoutEntryLinear {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) :
    Bits (summaryLength jStar (Fintype.card Alphabet)) →ₗ[F2] StageField jStar :=
  if hu : u ∈ lagrangeQueryDictionary jStar then
    (stageFieldBasis jStar).equivFun.symm.toLinearMap ∘ₗ
      LinearMap.pi (fun i => LinearMap.proj (layout (⟨⟨u, hu⟩, fun r => σ r⟩, i)))
  else 0

private theorem layoutEntryLinear_apply {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) (h : Bits (summaryLength jStar (Fintype.card Alphabet))) :
    layoutEntryLinear layout σ u h = layout.entries h σ u := by
  by_cases hu : u ∈ lagrangeQueryDictionary jStar
  · simp [layoutEntryLinear, BlockSummaryLayout.entries, BlockSummaryLayout.read, hu]
  · simp [layoutEntryLinear, BlockSummaryLayout.entries, hu]

/-- The entry-layout equations imply validity for every summary family with those equations. -/
theorem valid_of_hasEntryLayout {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (hcap : (lagrangeTower jStar).querySets ⊆ lagrangeQueryDictionary jStar)
    (hdeg : (lagrangeTower jStar).HasTableDegree (2 ^ jStar))
    (summaries : BlockSummaryFamily Alphabet labels) (hs : summaries.HasEntryLayout data) :
    summaries.Valid data := by
  classical
  intro p ν
  obtain ⟨h₁, h₂⟩ := EveryChoice.block_part2_clauses12 data hcap summaries hs p ν
  refine ⟨h₁, h₂, fun σ => ?_⟩
  obtain ⟨layout, hl⟩ := hs
  obtain ⟨_, _, _, hEval⟩ := hl p ν
  by_cases hc : wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ
  · let L (u : Finset (Fin (lagrangeWidth jStar))) :=
      (layoutEntryLinear layout σ u).comp (summaries p ν).summarize
    have he : (fun Y => (summaries p ν).evaluate ((summaries p ν).summarize Y) σ) =
        fun Y => data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (fun u => L u Y)) := by
      funext Y
      simp only [hEval, ite_eq_left hc, L, LinearMap.comp_apply, layoutEntryLinear_apply]
    rw [he]
    exact cubeDeg_evalAnswerCoefficient_le _ hdeg _ L _
  · have he : (fun Y => (summaries p ν).evaluate ((summaries p ν).summarize Y) σ) = fun _ => 0 :=
      funext fun Y => h₂ ((summaries p ν).summarize Y) σ hc
    rw [he]
    simp [cubeDeg, cubeCoeff]

end DesignPIR.Lib.Block
