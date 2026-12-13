import DesignPIR.Lib.Summaries.NodeChoice

/-! The label format distinguishes all valid traces and fits in the paper's label budget. -/

namespace DesignPIR.Lib.Summaries

open Finset

private theorem positionNumber_injective {w : ℕ} : Function.Injective
    (fun p : Option (Fin w) => (p.map fun r => r.val + 1).getD 0) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [Fin.val_inj]

private theorem positionNumber_le {w : ℕ} (p : Option (Fin w)) :
    (p.map fun r => r.val + 1).getD 0 ≤ w := by
  cases p with
  | none => simp
  | some r => exact r.isLt

private theorem childSetCode_inj {j : ℕ} {s t : Finset (Fin (lagrangeWidth j))}
    (hs : s.card ≤ j) (ht : t.card ≤ j) (h : childSetCode j s = childSetCode j t) : s = t := by
  have hw : lagrangeWidth j < 2 ^ (j + 1) := by
    unfold lagrangeWidth
    have := Nat.two_pow_pos (j + 1)
    omega
  have hfields := flattened_ofFn_inj (fun _ => length_binaryDigits _ _)
    (fun _ => length_binaryDigits _ _) h
  have hlist : s.sort (· ≤ ·) = t.sort (· ≤ ·) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < j
    · apply positionNumber_injective
      exact binaryDigits_inj ((positionNumber_le _).trans_lt hw) ((positionNumber_le _).trans_lt hw)
        (congrFun hfields ⟨i, hi⟩)
    · rw [List.getElem?_eq_none_iff.mpr, List.getElem?_eq_none_iff.mpr]
      all_goals simpa using (by omega : _ ≤ i)
  ext p
  rw [← mem_sort (· ≤ ·), ← mem_sort (· ≤ ·), hlist]

private theorem currentSetCode_inj {w width : ℕ} {a s t : Finset (Fin w)}
    (ha : a.card ≤ width) (hs : s ⊆ a) (ht : t ⊆ a)
    (h : currentSetCode width a s = currentSetCode width a t) : s = t := by
  have hfields : (fun i : Fin width => (a.sort (· ≤ ·))[i.val]?.any (fun p => decide (p ∈ s))) =
      fun i => (a.sort (· ≤ ·))[i.val]?.any (fun p => decide (p ∈ t)) := List.ofFn_injective h
  ext x
  by_cases hx : x ∈ a
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((mem_sort (· ≤ ·)).2 hx)
    have hi' : i < width := (show i < a.card by simpa using hi).trans_le ha
    have he' := congrFun hfields ⟨i, hi'⟩
    change (a.sort (· ≤ ·))[i]?.any _ = (a.sort (· ≤ ·))[i]?.any _ at he'
    rw [List.getElem?_eq_getElem hi, he] at he'
    simpa using he'
  · exact iff_of_false (fun h => hx (hs h)) (fun h => hx (ht h))

private theorem basisIndex_lt (j : ℕ) (i : Fin (stageFieldDegree (j + 1))) :
    i.val < 2 ^ (j + 4) := by
  have hp : 4 * (j + 2) ≤ 2 ^ (j + 4) := by
    clear i
    induction j with
    | zero => decide
    | succ j ih => rw [show j + 1 + 4 = j + 4 + 1 by omega, pow_succ]; omega
  exact i.isLt.trans_le hp

private theorem loweringStepCode_recovers {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {t u : StageLoweringTrace j lowerings} (ht : t.Valid) (hu : u.Valid) (k : Fin j)
    (htnodes : ∀ x : (lowerings k).nodes, nodeIndex (j + 1) x < 2 ^ (2 * j + 3))
    (hcurrent : t.current k.castSucc = u.current k.castSucc)
    (hcode : loweringStepCode t k = loweringStepCode u k) :
    t.current k.succ = u.current k.succ ∧ t.choice k = u.choice k := by
  have hta := ht.2.2 k
  have hua := hu.2.2 k
  cases htchoice : t.choice k with
  | none =>
    cases huchoice : u.choice k with
    | none =>
      simp only [htchoice] at hta
      simp only [huchoice] at hua
      exact ⟨hta.2.trans (hcurrent.trans hua.2.symm), rfl⟩
    | some uchoice => simp [loweringStepCode, htchoice, huchoice] at hcode
  | some tchoice =>
    cases huchoice : u.choice k with
    | none => simp [loweringStepCode, htchoice, huchoice] at hcode
    | some uchoice =>
      obtain ⟨s, x⟩ := tchoice
      obtain ⟨s', x'⟩ := uchoice
      simp only [htchoice] at hta
      simp only [huchoice] at hua
      simp only [loweringStepCode, htchoice, huchoice, List.cons.injEq, true_and] at hcode
      rw [← hcurrent] at hcode hua
      obtain ⟨hp, hx⟩ := List.append_inj hcode (by simp)
      obtain ⟨hb, hs⟩ := List.append_inj hp (by simp)
      have hcard : (t.current k.castSucc).card ≤ 2 * j + 1 := by omega
      have hcur := currentSetCode_inj hcard hta.2.1.le hua.2.1.le hb
      have hsub := currentSetCode_inj hcard (hta.2.2.trans hta.2.1.le) (hua.2.2.trans hua.2.1.le) hs
      have hx' : x = x' := Subtype.ext (RamKit.stage_word_injective (j + 1)
        (binaryDigits_inj (htnodes x) (htnodes x') hx))
      exact ⟨hcur, by rw [hsub, hx']⟩

private theorem loweringTrace_eq {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {t u : StageLoweringTrace j lowerings} (ht : t.Valid) (hu : u.Valid)
    (hnodes : ∀ (k : Fin j) (x : (lowerings k).nodes), nodeIndex (j + 1) x < 2 ^ (2 * j + 3))
    (hp : t.pivot = u.pivot) (hchild : t.childAnswerSet = u.childAnswerSet)
    (hfields : loweringStepCode t = loweringStepCode u) : t = u := by
  have hcurrent : ∀ i, t.current i = u.current i := by
    intro i
    induction i using Fin.induction with
    | zero => rw [ht.2.1, hu.2.1, hp, hchild]
    | succ k ih => exact (loweringStepCode_recovers ht hu k (hnodes k) ih (congrFun hfields k)).1
  have hchoice : ∀ k, t.choice k = u.choice k := fun k =>
    (loweringStepCode_recovers ht hu k (hnodes k) (hcurrent k.castSucc) (congrFun hfields k)).2
  cases t
  cases u
  cases hp
  cases hchild
  congr
  · exact funext hcurrent
  · exact funext hchoice

private theorem stageCode_injective {j : ℕ} (stage : TruncationStage j)
    (hlowering : stage.expansionTrace.UsesNodes canonicalNodeChoice)
    (hchild : stage.childTrace.nodes = canonicalNodeChoice.child j) :
    Function.Injective (stageCode stage) := by
  intro ρ ρ' hρ
  cases hρ₁ : stage.childTrace.label ρ with
  | mk β rest =>
    obtain ⟨i, x, y⟩ := rest
    cases hρ₂ : stage.childTrace.label ρ' with
    | mk β' rest' =>
      obtain ⟨i', x', y'⟩ := rest'
      simp only [stageCode, hρ₁, hρ₂] at hρ
      obtain ⟨hρ, hy⟩ := List.append_inj hρ (by simp only [List.length_append,
        length_binaryDigits, length_childSetCode, length_flatten_ofFn (length_loweringStepCode _)])
      obtain ⟨hρ, hx⟩ := List.append_inj hρ (by simp only [List.length_append,
        length_binaryDigits, length_childSetCode, length_flatten_ofFn (length_loweringStepCode _)])
      obtain ⟨hρ, hi⟩ := List.append_inj hρ (by simp only [List.length_append,
        length_binaryDigits, length_childSetCode, length_flatten_ofFn (length_loweringStepCode _)])
      obtain ⟨hρ, hsteps⟩ := List.append_inj hρ (by simp)
      obtain ⟨hρ, hright⟩ := List.append_inj hρ (by simp)
      obtain ⟨hp, hleft⟩ := List.append_inj hρ (by simp)
      let t := stage.expansionTrace.label β
      let u := stage.expansionTrace.label β'
      have hwide : ∀ p : Fin (lagrangeWidth (j + 1)), p.val < 2 ^ (j + 2) := fun p =>
        p.isLt.trans_le (Nat.sub_le _ _)
      have hePivot := Fin.ext (binaryDigits_inj (hwide _) (hwide _) hp)
      have heChildren : t.val.childAnswerSet = u.val.childAnswerSet := by
        funext side
        cases side with
        | false => exact childSetCode_inj (t.property.1 _) (u.property.1 _) hleft
        | true => exact childSetCode_inj (t.property.1 _) (u.property.1 _) hright
      have heSteps := flattened_ofFn_inj (length_loweringStepCode t.val)
        (length_loweringStepCode u.val) hsteps
      have hnodes (k : Fin j) (v : (stage.expansionTrace.lowerings k).nodes) :
          nodeIndex (j + 1) v < 2 ^ (2 * j + 3) := by
        let ℓ := 2 * (j + 1) - 1 - k.val
        have hv : v.val ∈ initialNodes (j + 1) (loweringNodeCount (j + 1) ℓ) :=
          (congrArg (fun ns => v.val ∈ ns) (hlowering k)).mp v.property
        exact (mem_initialNodes.mp hv).trans_le (loweringNodeCount_le _ _ (Nat.sub_le _ _))
      have hchildnodes (v : stage.childTrace.nodes) : nodeIndex j v < 2 ^ (2 * j + 4) := by
        have hv : v.val ∈ initialNodes j (childNodeCount j) :=
          (congrArg (fun ns => v.val ∈ ns) hchild).mp v.property
        exact (mem_initialNodes.mp hv).trans_le (childNodeCount_le _)
      have heβ : β = β' := stage.expansionTrace.label.injective (Subtype.ext
        (loweringTrace_eq t.property u.property hnodes hePivot heChildren heSteps))
      have hei : i = i' := Fin.ext (binaryDigits_inj (basisIndex_lt _ _) (basisIndex_lt _ _) hi)
      have hex : x = x' := Subtype.ext (RamKit.stage_word_injective j
        (binaryDigits_inj (hchildnodes _) (hchildnodes _) hx))
      have hey : y = y' := Subtype.ext (RamKit.stage_word_injective j
        (binaryDigits_inj (hchildnodes _) (hchildnodes _) hy))
      apply stage.childTrace.label.injective
      rw [hρ₁, hρ₂, heβ, hei, hex, hey]

private theorem traceCode_injective_of_answerSet {jStar : ℕ} (depth : ℕ)
    {stages : TruncationStages jStar depth}
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    {t u : TruncationTrace jStar depth stages} (ht : TruncationTrace.Valid depth t)
    (hu : TruncationTrace.Valid depth u)
    (hanswer : TruncationTrace.answerSet depth t = TruncationTrace.answerSet depth u)
    (hcode : traceCode depth t = traceCode depth u) : t = u := by
  induction depth with
  | zero => exact hanswer
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases t with ⟨ρ, l, r⟩
    rcases u with ⟨ρ', l', r'⟩
    simp only [TruncationStages.UsesNodes] at hnodes
    simp only [TruncationTrace.Valid] at ht hu
    simp only [traceCode] at hcode
    obtain ⟨hprefix, hr⟩ := List.append_inj hcode (by simp)
    obtain ⟨hstage, hl⟩ := List.append_inj hprefix (by simp)
    have hρ := stageCode_injective stage hnodes.1 hnodes.2.1 hstage
    subst ρ'
    have heL := ih hnodes.2.2 ht.2.2.1 hu.2.2.1 (ht.1.trans hu.1.symm) hl
    have heR := ih hnodes.2.2 ht.2.2.2 hu.2.2.2 (ht.2.1.trans hu.2.1.symm) hr
    rw [heL, heR]

private theorem answerSet_eq_of_traceCode {jStar depth : ℕ}
    {stages : TruncationStages jStar depth} (hdepth : depth ≠ 0)
    (hnodes : TruncationStages.UsesNodes canonicalNodeChoice depth stages)
    {t u : TruncationTrace jStar depth stages} (hcode : traceCode depth t = traceCode depth u) :
    TruncationTrace.answerSet depth t = TruncationTrace.answerSet depth u := by
  cases depth with
  | zero => exact (hdepth rfl).elim
  | succ depth =>
    rcases stages with ⟨stage, earlier⟩
    rcases t with ⟨ρ, l, r⟩
    rcases u with ⟨ρ', l', r'⟩
    simp only [TruncationStages.UsesNodes] at hnodes
    simp only [traceCode] at hcode
    have hp := List.append_inj_left hcode (by simp)
    have hs := List.append_inj_left hp (by simp)
    have e := stageCode_injective stage hnodes.1 hnodes.2.1 hs
    simp only [TruncationTrace.answerSet, e]

/-- The positive-depth preorder code identifies the full valid trace. -/
theorem pathCode_injective {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hj : jStar < j)
    (hnodes : construction.UsesNodes canonicalNodeChoice) : Function.Injective (pathCode construction) := by
  intro η η' hcode
  apply construction.label.injective
  apply Subtype.ext
  let t := construction.label η
  let u := construction.label η'
  change traceCode (j - jStar) t.val = traceCode (j - jStar) u.val at hcode
  have hdepth : j - jStar ≠ 0 := by omega
  exact traceCode_injective_of_answerSet _ hnodes t.property u.property
    (answerSet_eq_of_traceCode hdepth hnodes hcode) hcode

private def lengthBudget (j : ℕ) : ℕ := 8 * (j ^ 2 + 4 * j + 6) + 6

private theorem traceCodeLength_add_budget (jStar depth : ℕ) :
    traceCodeLength jStar depth + lengthBudget (jStar + depth) ≤ lengthBudget jStar * 2 ^ depth := by
  induction depth with
  | zero => simp [traceCodeLength]
  | succ depth ih =>
    have stageBound : stageCodeLength (jStar + depth + 1) ≤ 8 * (jStar + depth + 1) ^ 2 + 6 := by
      unfold stageCodeLength
      have h : 2 * (jStar + depth + 1) ≤ 8 * (jStar + depth + 1) ^ 2 := by nlinarith
      have hs := Nat.sub_add_cancel h
      omega
    have hbudget : 8 * (jStar + depth + 1) ^ 2 + 6 + lengthBudget (jStar + (depth + 1)) =
        2 * lengthBudget (jStar + depth) := by unfold lengthBudget; ring
    rw [traceCodeLength, pow_succ, ← Nat.mul_assoc]
    omega

/-- The upper bound in `lem:labels-time`, in terms of the frozen truncation constant. -/
theorem pathCodeLength_le (j jStar : ℕ) :
    pathCodeLength j jStar ≤ (truncationConstant jStar / 5 + 6) * truncationBlocks j jStar := by
  have hbudget : lengthBudget jStar = truncationConstant jStar / 5 + 6 := by
    unfold lengthBudget truncationConstant
    omega
  have h := traceCodeLength_add_budget jStar (j - jStar)
  rw [pathCodeLength, truncationBlocks, ← hbudget]
  omega

end DesignPIR.Lib.Summaries
