import DesignPIR.Defs.Truncation

/-! Entry-map evaluation in `lem:maps-time` as an explicit tree of oracle calls. -/

namespace DesignPIR.Lib.Summaries

open Finset

set_option maxHeartbeats 2000000 in
/-- The arithmetic and oracle calls needed for a single coordinate. A lowering node
samples the unchanged input coordinate once and reuses its value across the sum. -/
inductive EntryPlan (top : ℕ) : ℕ → Type where
  | query (u : Finset (Fin (lagrangeWidth top))) : EntryPlan top top
  | lower {stage m : ℕ} (x : StageField stage) (selected : Fin m → Bool)
      (base : EntryPlan top stage) (terms : Fin m → EntryPlan top stage) : EntryPlan top stage
  | child {stage : ℕ} (x : StageField stage) (src : EntryPlan top (stage + 1)) : EntryPlan top stage

/-- Apply the plan to an oracle for the top entry vector. -/
noncomputable def EntryPlan.eval {top : ℕ} (y : StageEntries top) {stage : ℕ}
    (plan : EntryPlan top stage) : StageField stage :=
  EntryPlan.rec (motive := fun stage _ => StageField stage) y
    (fun {_ _} x selected _ _ a vals => ∑ i, x ^ i.val * (vals i + if selected i then a else 0))
    (fun {stage} x _ a => evaluatePowerBasis (stageFieldBasis (stage + 1)) x a) plan

/-- The number of oracle calls in the plan, independent of the entry values. -/
noncomputable def EntryPlan.calls {top stage : ℕ} (plan : EntryPlan top stage) : ℕ :=
  EntryPlan.rec (motive := fun _ _ => ℕ) (fun _ => 1)
    (fun {_ _} _ _ _ _ a vals => a + ∑ i, vals i) (fun {_} _ _ a => a) plan

/-- The number of arithmetic nodes in the plan, counting queries as one node each. -/
noncomputable def EntryPlan.nodes {top stage : ℕ} (plan : EntryPlan top stage) : ℕ :=
  EntryPlan.rec (motive := fun _ _ => ℕ) (fun _ => 1)
    (fun {_ _} _ _ _ _ a vals => 1 + a + ∑ i, vals i) (fun {_} _ _ a => 1 + a) plan

/-- All coordinates passed to the oracle satisfy a bound on set sizes. -/
def EntryPlan.queriesAtMost {top stage : ℕ} (bound : ℕ) (plan : EntryPlan top stage) : Prop :=
  EntryPlan.rec (motive := fun _ _ => Prop) (fun u => u.card ≤ bound)
    (fun {_ _} _ _ _ _ a vals => a ∧ ∀ i, vals i) (fun {_} _ _ a => a) plan

@[simp] theorem EntryPlan.eval_query {top : ℕ} (y : StageEntries top)
    (u : Finset (Fin (lagrangeWidth top))) : (EntryPlan.query u).eval y = y u := rfl

@[simp] theorem EntryPlan.eval_lower {top stage m : ℕ} (y : StageEntries top)
    (x : StageField stage) (selected : Fin m → Bool) (base : EntryPlan top stage)
    (terms : Fin m → EntryPlan top stage) : (EntryPlan.lower x selected base terms).eval y =
    ∑ i, x ^ i.val * ((terms i).eval y + if selected i then base.eval y else 0) := rfl

@[simp] theorem EntryPlan.eval_child {top stage : ℕ} (y : StageEntries top)
    (x : StageField stage) (src : EntryPlan top (stage + 1)) : (EntryPlan.child x src).eval y =
    evaluatePowerBasis (stageFieldBasis (stage + 1)) x (src.eval y) := rfl

noncomputable def applyLowering {top j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (u : Finset (Fin (lagrangeWidth (j + 1)))) : EntryPlan top (j + 1) :=
  match trace.choice k with
  | none => prior u
  | some (s, x) =>
    let a := trace.current k.castSucc
    let p (i : Fin a.card) : Fin (lagrangeWidth (j + 1)) := a.orderIsoOfFin rfl i
    .lower x (fun i => decide (p i ∈ s)) (prior u) (fun i => prior (insert (p i) u))

private noncomputable def stageStepMap {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) :
    StageEntries (j + 1) →ₗ[StageField (j + 1)] StageEntries (j + 1) :=
  match trace.choice k with
  | none => LinearMap.id
  | some (s, x) => (lowerings k).entryMap (trace.current k.castSucc) s x

private theorem eval_applyLowering {top j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (ht : trace.Valid)
    (hform : ∀ k : Fin j, (lowerings k).FollowsFormula (2 * (j + 1) - 1 - k.val))
    (k : Fin j) (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (y : StageEntries top) (u : Finset (Fin (lagrangeWidth (j + 1)))) :
    (applyLowering trace k prior u).eval y = stageStepMap trace k (fun v => (prior v).eval y) u := by
  have hv := ht.2.2 k
  cases hchoice : trace.choice k with
  | none => simp [applyLowering, stageStepMap, hchoice]
  | some sx =>
    obtain ⟨s, x⟩ := sx
    simp only [hchoice] at hv
    obtain ⟨ha, hb, hs⟩ := hv
    have hpos : 0 < (trace.current k.castSucc).card := by
      have := k.isLt
      omega
    obtain ⟨_, hmap⟩ := hform k _ ha hpos _ hb _ hs x
    simp only [applyLowering, stageStepMap, hchoice, EntryPlan.eval_lower]
    rw [hmap]
    simp only [decide_eq_true_eq]

private theorem foldl_comp_apply {α R : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    (maps : List (α →ₗ[R] α)) (first : α →ₗ[R] α) (y : α) :
    (maps.foldl (fun acc map => acc.comp map) first) y = first (maps.foldr (fun map a => map a) y) := by
  induction maps generalizing first with
  | nil => rfl
  | cons m maps ih => simp only [List.foldl_cons, List.foldr_cons, ih, LinearMap.comp_apply]

/-- The stage planner follows the recorded steps in the same composition order as the
stage map. The caller supplies plans for entries before this stage's lowerings. -/
noncomputable def stagePlan {top j : ℕ} (stage : TruncationStage j) (β : Fin stage.expansion.count)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1)) :
    Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1) :=
  let trace := (stage.expansionTrace.label β).val
  (List.finRange j).foldr (applyLowering trace) prior

private theorem eval_foldr_lowerings {top j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (ht : trace.Valid)
    (hform : ∀ k : Fin j, (lowerings k).FollowsFormula (2 * (j + 1) - 1 - k.val))
    (steps : List (Fin j)) (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (y : StageEntries top) :
    (fun u => (steps.foldr (applyLowering trace) prior u).eval y) =
      steps.foldr (fun k a => stageStepMap trace k a) (fun u => (prior u).eval y) := by
  induction steps with
  | nil => rfl
  | cons k ks ih =>
    funext u
    simp only [List.foldr_cons]
    rw [eval_applyLowering trace ht hform, ih]

/-- An evaluated stage plan gives exactly the recorded expansion map. -/
theorem eval_stagePlan {top j : ℕ} (stage : TruncationStage j)
    (hstage : stage.expansionTrace.Valid) (β : Fin stage.expansion.count)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (y : StageEntries top) (u : Finset (Fin (lagrangeWidth (j + 1)))) :
    (stagePlan stage β prior u).eval y = stage.expansion.entryMap β (fun v => (prior v).eval y) u := by
  let trace := stage.expansionTrace.label β
  have hm : stage.expansion.entryMap β =
      (List.ofFn (fun k => stageStepMap trace.val k)).foldl (fun acc map => acc.comp map) LinearMap.id := by
    convert (hstage.2 β).2.2.2.2 using 2
    congr 1
    funext k
    change stageStepMap (stage.expansionTrace.label β).val k = _
    cases h : (stage.expansionTrace.label β).val.choice k <;> simp [stageStepMap, h]
  rw [hm]
  rw [foldl_comp_apply, LinearMap.id_apply]
  have hlist : (List.finRange j).map (stageStepMap trace.val) =
      List.ofFn (fun k => stageStepMap trace.val k) := by rw [List.finRange, List.map_ofFn]; rfl
  rw [← hlist, List.foldr_map]
  exact congrFun (eval_foldr_lowerings trace.val trace.property (fun k => (hstage.1 k).2)
    (List.finRange j) prior y) u

/-- Restrict the stage plans to the selected cycle block and evaluate each coordinate's
polynomial at that child's interpolation node. -/
noncomputable def childPlan {top j : ℕ} (stage : TruncationStage j) (ρ : Fin stage.childLabels.count)
    (right : Bool) (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (u : Finset (Fin (lagrangeWidth j))) : EntryPlan top j :=
  let β := stage.childLabels.parent ρ
  let child := stage.childTrace.label ρ
  let x : StageField j := if right then child.2.2.2.val else child.2.2.1.val
  .child x (stagePlan stage β prior (u.image (lagrangeChildMap j (stage.expansion.pivot β) right)))

/-- The selected child plan gives the child entry transformation fixed by the trace. -/
theorem eval_childPlan {top j : ℕ} (stage : TruncationStage j) (hstage : stage.expansionTrace.Valid)
    (ρ : Fin stage.childLabels.count) (right : Bool)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (y : StageEntries top) (u : Finset (Fin (lagrangeWidth j))) :
    (childPlan stage ρ right prior u).eval y =
      stage.childTrace.childEntries ρ right (fun v => (prior v).eval y) u := by
  unfold childPlan TwoChildrenTrace.childEntries
  rcases h : stage.childTrace.label ρ with ⟨β, i, x, x'⟩
  simp only [EntryPlan.eval_child, eval_stagePlan _ hstage]

/-- Follow the path to a terminal block, composing all child plans on that branch. -/
noncomputable def terminalPlan {top jStar : ℕ} : (depth : ℕ) →
    {stages : TruncationStages jStar depth} → TruncationTrace jStar depth stages → Fin (2 ^ depth) →
    (Finset (Fin (lagrangeWidth (jStar + depth))) → EntryPlan top (jStar + depth)) →
    Finset (Fin (lagrangeWidth jStar)) → EntryPlan top jStar
  | 0, _, _, _, prior => prior
  | depth + 1, (stage, _), (ρ, left, right), ν, prior =>
    let (side, childIndex) := splitTerminalIndex depth ν
    terminalPlan depth (if side then right else left) childIndex (childPlan stage ρ side prior)

/-- Evaluation agrees with the terminal factor of the frozen trace. -/
theorem eval_terminalPlan {top jStar : ℕ} (depth : ℕ) {stages : TruncationStages jStar depth}
    (hstages : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth))
    (prior : Finset (Fin (lagrangeWidth (jStar + depth))) → EntryPlan top (jStar + depth))
    (y : StageEntries top) (u : Finset (Fin (lagrangeWidth jStar))) :
    (terminalPlan depth trace ν prior u).eval y =
      (TruncationTrace.terminalFactors depth trace ν).2 (fun v => (prior v).eval y) u := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    rcases hν : splitTerminalIndex depth ν with ⟨side, childIndex⟩
    simp only [terminalPlan, TruncationTrace.terminalFactors, hν, Function.comp_apply]
    rw [ih hstages.2.2.2]
    have hchild : (fun coordinate => (childPlan stage ρ side prior coordinate).eval y) =
        stage.childTrace.childEntries ρ side (fun coordinate => (prior coordinate).eval y) :=
      funext (eval_childPlan stage hstages.2.1 ρ side prior y)
    exact congrArg (fun e =>
      (TruncationTrace.terminalFactors depth (if side then right else left) childIndex).2 e u) hchild

private theorem calls_applyLowering_le {top j B : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (ht : trace.Valid) (k : Fin j)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hv : ∀ u, (prior u).calls ≤ B) (u : Finset (Fin (lagrangeWidth (j + 1)))) :
    (applyLowering trace k prior u).calls ≤ (2 * (j + 1)) * B := by
  have hvalid := ht.2.2 k
  cases hchoice : trace.choice k with
  | none =>
    simp only [applyLowering, hchoice]
    exact (hv u).trans (Nat.le_mul_of_pos_left _ (by omega))
  | some sx =>
    obtain ⟨s, x⟩ := sx
    simp only [applyLowering, hchoice]
    let a := trace.current k.castSucc
    change (prior u).calls + ∑ i : Fin a.card, (prior (insert (a.orderIsoOfFin rfl i).val u)).calls ≤ _
    have hsum : ∑ i : Fin a.card, (prior (insert (a.orderIsoOfFin rfl i).val u)).calls ≤
        ∑ _ : Fin a.card, B := sum_le_sum fun i _ => hv _
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hsum
    simp only [hchoice] at hvalid
    have ha : a.card + 1 ≤ 2 * (j + 1) := by
      dsimp [a]
      omega
    calc
      _ ≤ B + a.card * B := add_le_add (hv u) hsum
      _ = (a.card + 1) * B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha

private theorem calls_foldr_lowerings_le {top j B : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (ht : trace.Valid) (steps : List (Fin j))
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hv : ∀ u, (prior u).calls ≤ B) (u : Finset (Fin (lagrangeWidth (j + 1)))) :
    (steps.foldr (applyLowering trace) prior u).calls ≤ (2 * (j + 1)) ^ steps.length * B := by
  induction steps generalizing u with
  | nil => simpa using hv u
  | cons k ks ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ', mul_assoc]
    simpa only [mul_assoc] using calls_applyLowering_le trace ht k _ ih u

/-- A child calculation adds at most `j` lowering levels of branching factor `2(j+1)`. -/
theorem calls_childPlan_le {top j B : ℕ} (stage : TruncationStage j) (ρ : Fin stage.childLabels.count)
    (right : Bool) (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hv : ∀ u, (prior u).calls ≤ B) (u : Finset (Fin (lagrangeWidth j))) :
    (childPlan stage ρ right prior u).calls ≤ (2 * (j + 1)) ^ j * B := by
  let trace := stage.expansionTrace.label (stage.childLabels.parent ρ)
  unfold childPlan stagePlan
  change ((List.finRange j).foldr (applyLowering trace.val) prior _).calls ≤ _
  simpa only [List.length_finRange] using
    calls_foldr_lowerings_le trace.val trace.property (List.finRange j) prior hv _

/-- The maximum total number of lowering choices visited along one branch. -/
def loweringCount (jStar : ℕ) : ℕ → ℕ
  | 0 => 0
  | depth + 1 => loweringCount jStar depth + (jStar + depth)

/-- The number of opportunities to branch is at most half the square of the top stage. -/
theorem loweringCount_le (jStar depth : ℕ) : loweringCount jStar depth ≤ (jStar + depth) ^ 2 / 2 := by
  suffices h : 2 * loweringCount jStar depth ≤ (jStar + depth) ^ 2 by omega
  induction depth with
  | zero => simp [loweringCount]
  | succ depth ih =>
    have h : (jStar + (depth + 1)) ^ 2 = (jStar + depth) ^ 2 + 2 * (jStar + depth) + 1 := by ring
    rw [loweringCount, h]
    omega

/-- The plan may call the top oracle fewer times, but never exceeds the paper's bound. -/
theorem calls_terminalPlan_le {top jStar B : ℕ} (depth M : ℕ)
    {stages : TruncationStages jStar depth} (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) (hM : jStar + depth ≤ M)
    (prior : Finset (Fin (lagrangeWidth (jStar + depth))) → EntryPlan top (jStar + depth))
    (hprior : ∀ u, (prior u).calls ≤ B) (u : Finset (Fin (lagrangeWidth jStar))) :
    (terminalPlan depth trace ν prior u).calls ≤ (2 * M) ^ loweringCount jStar depth * B := by
  induction depth generalizing B with
  | zero => simpa [terminalPlan, loweringCount] using hprior u
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    rcases hν : splitTerminalIndex depth ν with ⟨side, childIndex⟩
    have hbounded (v : Finset (Fin (lagrangeWidth (jStar + depth)))) :
        (childPlan stage ρ side prior v).calls ≤ (2 * M) ^ (jStar + depth) * B :=
      (calls_childPlan_le stage ρ side prior hprior v).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    simp only [terminalPlan, hν, loweringCount]
    rw [pow_add, mul_assoc]
    exact ih _ childIndex (by omega) _ hbounded

/-- Starting at a unit-cost entry oracle gives `(2j)^(j²/2)` calls at most. -/
theorem calls_terminalPlan_query_le {jStar : ℕ} (depth : ℕ) {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) (ν : Fin (2 ^ depth))
    (u : Finset (Fin (lagrangeWidth jStar))) :
    (terminalPlan depth trace ν EntryPlan.query u).calls ≤
      (2 * (jStar + depth)) ^ ((jStar + depth) ^ 2 / 2) := by
  have h := calls_terminalPlan_le (B := 1) depth (jStar + depth) trace ν le_rfl
    EntryPlan.query (fun _ => by rfl) u
  rw [Nat.mul_one] at h
  by_cases hstage : 0 < jStar + depth
  · exact h.trans (Nat.pow_le_pow_right (by omega) (loweringCount_le _ _))
  · have hd : depth = 0 := by omega
    have hj : jStar = 0 := by omega
    subst depth
    subst jStar
    exact h

private theorem EntryPlan.queriesAtMost_mono {top stage a b : ℕ} (plan : EntryPlan top stage)
    (h : a ≤ b) : plan.queriesAtMost a → plan.queriesAtMost b := by
  induction plan with
  | query u => exact fun hu => hu.trans h
  | lower x selected base terms ihBase ihTerms =>
    exact fun hp => ⟨ihBase hp.1, fun i => ihTerms i (hp.2 i)⟩
  | child x src ih => exact ih

private theorem queriesAtMost_applyLowering {top j B : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hv : ∀ u, (prior u).queriesAtMost (u.card + B)) (u : Finset (Fin (lagrangeWidth (j + 1)))) :
    (applyLowering trace k prior u).queriesAtMost (u.card + (B + 1)) := by
  cases hchoice : trace.choice k with
  | none =>
    simp only [applyLowering, hchoice]
    exact (prior u).queriesAtMost_mono (by omega) (hv u)
  | some sx =>
    obtain ⟨s, x⟩ := sx
    simp only [applyLowering, hchoice]
    refine ⟨(prior u).queriesAtMost_mono (by omega) (hv u), fun i => ?_⟩
    have he := card_insert_le ((trace.current k.castSucc).orderIsoOfFin rfl i).val u
    exact (prior _).queriesAtMost_mono (by omega) (hv _)

private theorem queriesAtMost_foldr_lowerings {top j B : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (steps : List (Fin j))
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hv : ∀ u, (prior u).queriesAtMost (u.card + B)) (u : Finset (Fin (lagrangeWidth (j + 1)))) :
    (steps.foldr (applyLowering trace) prior u).queriesAtMost (u.card + (B + steps.length)) := by
  induction steps generalizing u with
  | nil => simpa using hv u
  | cons k ks ih =>
    simp only [List.foldr_cons, List.length_cons, ← Nat.add_assoc B]
    exact queriesAtMost_applyLowering trace k _ ih u

/-- A stage adds at most one position per lowering, and the cycle image does not increase cardinality. -/
theorem queriesAtMost_childPlan {top j B : ℕ} (stage : TruncationStage j) (ρ : Fin stage.childLabels.count)
    (right : Bool) (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hv : ∀ u, (prior u).queriesAtMost (u.card + B)) (u : Finset (Fin (lagrangeWidth j))) :
    (childPlan stage ρ right prior u).queriesAtMost (u.card + (B + j)) := by
  let trace := stage.expansionTrace.label (stage.childLabels.parent ρ)
  let v := u.image (lagrangeChildMap j (stage.expansion.pivot (stage.childLabels.parent ρ)) right)
  have hcard : v.card ≤ u.card := card_image_le
  unfold childPlan stagePlan
  change ((List.finRange j).foldr (applyLowering trace.val) prior v).queriesAtMost _
  refine EntryPlan.queriesAtMost_mono _ (Nat.add_le_add_right hcard _) ?_
  simpa only [List.length_finRange] using
    queriesAtMost_foldr_lowerings trace.val (List.finRange j) prior hv v

/-- Along the selected branch the position budget increases by the number of lowering choices. -/
theorem queriesAtMost_terminalPlan {top jStar B : ℕ} (depth : ℕ)
    {stages : TruncationStages jStar depth} (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth))
    (prior : Finset (Fin (lagrangeWidth (jStar + depth))) → EntryPlan top (jStar + depth))
    (hv : ∀ u, (prior u).queriesAtMost (u.card + B)) (u : Finset (Fin (lagrangeWidth jStar))) :
    (terminalPlan depth trace ν prior u).queriesAtMost (u.card + (B + loweringCount jStar depth)) := by
  induction depth generalizing B with
  | zero => simpa [terminalPlan, loweringCount] using hv u
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    rcases hν : splitTerminalIndex depth ν with ⟨side, childIndex⟩
    simp only [terminalPlan, hν, loweringCount]
    rw [show B + (loweringCount jStar depth + (jStar + depth)) =
      (B + (jStar + depth)) + loweringCount jStar depth by omega]
    exact ih _ childIndex _ (queriesAtMost_childPlan stage ρ side prior hv)

/-- All oracle sets contain at most `2j²` positions when the starting set is capped. -/
theorem queriesAtMost_terminalPlan_query {jStar : ℕ} (hjStar : 1 ≤ jStar) (depth : ℕ)
    {stages : TruncationStages jStar depth} (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth)) (u : Finset (Fin (lagrangeWidth jStar))) (hu : u.card ≤ lagrangeQueryCap jStar) :
    (terminalPlan depth trace ν EntryPlan.query u).queriesAtMost (2 * (jStar + depth) ^ 2) := by
  have hs : lagrangeQueryCap jStar ≤ jStar ^ 2 := by
    rw [lagrangeQueryCap, Nat.choose_two_right]
    have hm : jStar * (jStar - 1) ≤ jStar * jStar :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hp : 0 < jStar ^ 2 := by positivity
    rw [pow_two] at hp ⊢
    omega
  have hbudget : u.card + (0 + loweringCount jStar depth) ≤ 2 * (jStar + depth) ^ 2 := by
    have hcount := loweringCount_le jStar depth
    have hpow : jStar ^ 2 ≤ (jStar + depth) ^ 2 := Nat.pow_le_pow_left (by omega) _
    omega
  exact EntryPlan.queriesAtMost_mono _ hbudget
    (queriesAtMost_terminalPlan (B := 0) depth trace ν EntryPlan.query (fun v => Nat.le_add_right _ _) u)

end DesignPIR.Lib.Summaries
