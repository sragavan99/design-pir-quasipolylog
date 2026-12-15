import DesignPIR.Lib.TruncStagesAlt.Common

/-! # Finite path labels and the terminal index split -/

namespace DesignPIR.Lib.TruncStagesAlt

open Finset

noncomputable section

/-- The inverse of this equivalence joins the two consecutive lists of terminal blocks. -/
def terminalSumEquiv (d : ℕ) :
    Fin (2 ^ (d + 1)) ≃ Fin (2 ^ d) ⊕ Fin (2 ^ d) :=
  (finCongr (by rw [pow_succ]; omega)).trans finSumFinEquiv.symm

theorem splitTerminalIndex_left (d : ℕ) (i : Fin (2 ^ d)) :
    splitTerminalIndex d ((terminalSumEquiv d).symm (Sum.inl i)) = (false, i) := by
  simp [splitTerminalIndex, terminalSumEquiv]

theorem splitTerminalIndex_right (d : ℕ) (i : Fin (2 ^ d)) :
    splitTerminalIndex d ((terminalSumEquiv d).symm (Sum.inr i)) = (true, i) := by
  simp [splitTerminalIndex, terminalSumEquiv, -Fin.natAdd_eq_addNat]

theorem prod_terminalSplit {M : Type} [CommMonoid M] (d : ℕ)
    (left right : Fin (2 ^ d) → M) :
    (∏ ν : Fin (2 ^ (d + 1)), if (splitTerminalIndex d ν).1 then
        right (splitTerminalIndex d ν).2 else left (splitTerminalIndex d ν).2) =
      (∏ ν, left ν) * (∏ ν, right ν) := by
  rw [← (terminalSumEquiv d).symm.prod_comp, Fintype.prod_sum_type]
  simp only [splitTerminalIndex_left, splitTerminalIndex_right, Bool.false_eq_true, ite_false,
    ite_true]

instance traceFintype {jStar : ℕ} : (d : ℕ) → (stages : TruncationStages jStar d) →
    Fintype (TruncationTrace jStar d stages)
  | 0, _ => inferInstanceAs (Fintype (Finset (Fin (lagrangeWidth jStar))))
  | d + 1, (stage, earlier) =>
    letI := traceFintype d earlier
    inferInstanceAs (Fintype (Fin stage.childLabels.count ×
      TruncationTrace jStar d earlier × TruncationTrace jStar d earlier))

/-- Traces with a prescribed outermost answer set. -/
def EndingTrace {jStar d : ℕ} (stages : TruncationStages jStar d)
    (b : Finset (Fin (lagrangeWidth (jStar + d)))) :=
  {t : TruncationTrace jStar d stages //
    TruncationTrace.Valid d t ∧ TruncationTrace.answerSet d t = b}

instance endingTraceFintype {jStar d : ℕ} (stages : TruncationStages jStar d)
    (b : Finset (Fin (lagrangeWidth (jStar + d)))) : Fintype (EndingTrace stages b) :=
  by
    unfold EndingTrace
    exact Fintype.ofFinite _

def endingTraceZeroEquiv (jStar : ℕ) (stages : TruncationStages jStar 0)
    (b : Finset (Fin (lagrangeWidth jStar))) : EndingTrace stages b ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨b, trivial, rfl⟩
  left_inv t := Subtype.ext t.property.2.symm
  right_inv _ := rfl

def endingTraceSuccEquiv {jStar d : ℕ} (stage : TruncationStage (jStar + d))
    (earlier : TruncationStages jStar d) (b : Finset (Fin (lagrangeWidth (jStar + (d + 1))))) :
    EndingTrace (d := d + 1) (stage, earlier) b ≃
      Σ ρ : {ρ : Fin stage.childLabels.count //
        stage.expansion.answerSet (stage.childLabels.parent ρ) = b},
        EndingTrace earlier (stage.expansion.childAnswerSet (stage.childLabels.parent ρ) false) ×
        EndingTrace earlier (stage.expansion.childAnswerSet (stage.childLabels.parent ρ) true) where
  toFun t := ⟨⟨t.val.1, t.property.2⟩,
    ⟨t.val.2.1, t.property.1.2.2.1, t.property.1.1⟩,
    ⟨t.val.2.2, t.property.1.2.2.2, t.property.1.2.1⟩⟩
  invFun t := ⟨(t.1.val, t.2.1.val, t.2.2.val),
    ⟨t.2.1.property.2, t.2.2.property.2, t.2.1.property.1, t.2.2.property.1⟩,
    t.1.property⟩
  left_inv t := by cases t; rfl
  right_inv t := by cases t; rfl

/-- The underlying tree of labels, with no stored terminal answer sets. -/
def LabelTree {jStar : ℕ} : (d : ℕ) → TruncationStages jStar d → Type
  | 0, _ => Unit
  | d + 1, (stage, earlier) =>
    Fin stage.childLabels.count × LabelTree d earlier × LabelTree d earlier

instance labelTreeFintype {jStar : ℕ} : (d : ℕ) → (stages : TruncationStages jStar d) →
    Fintype (LabelTree d stages)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | d + 1, (stage, earlier) =>
    letI := labelTreeFintype d earlier
    inferInstanceAs (Fintype (Fin stage.childLabels.count × LabelTree d earlier × LabelTree d earlier))

/-- Strip the terminal answer sets from a path trace. Nonterminal labels determine them. -/
def toLabelTree {jStar : ℕ} : (d : ℕ) → {stages : TruncationStages jStar d} →
    TruncationTrace jStar d stages → LabelTree d stages
  | 0, _, _ => ()
  | d + 1, (_stage, earlier), (ρ, left, right) =>
    (ρ, toLabelTree d (stages := earlier) left, toLabelTree d (stages := earlier) right)

theorem trace_eq_of_toLabelTree_eq {jStar : ℕ} :
    ∀ (d : ℕ) {stages : TruncationStages jStar d} (t u : TruncationTrace jStar d stages),
      TruncationTrace.Valid d t → TruncationTrace.Valid d u →
      TruncationTrace.answerSet d t = TruncationTrace.answerSet d u →
      toLabelTree d t = toLabelTree d u → t = u := by
  intro d
  induction d with
  | zero =>
    intro stages t u _ _ h _
    exact h
  | succ d ih =>
    rintro ⟨_stage, earlier⟩ ⟨ρ, left, right⟩ ⟨ρ', left', right'⟩ ht hu _ h
    change (ρ, toLabelTree d left, toLabelTree d right) =
      (ρ', toLabelTree d left', toLabelTree d right') at h
    have hρ : ρ = ρ' := congrArg Prod.fst h
    subst ρ'
    have hl := ih left left' ht.2.2.1 hu.2.2.1 (ht.1.trans hu.1.symm)
      (congrArg (fun t => t.2.1) h)
    have hr := ih right right' ht.2.2.2 hu.2.2.2 (ht.2.1.trans hu.2.1.symm)
      (congrArg (fun t => t.2.2) h)
    rw [hl, hr]

theorem toLabelTree_injective {jStar d : ℕ} (stages : TruncationStages jStar (d + 1)) :
    Function.Injective (fun t : {t : TruncationTrace jStar (d + 1) stages //
      TruncationTrace.Valid (d + 1) t} => toLabelTree (d + 1) t.val) := by
  rcases stages with ⟨stage, earlier⟩
  intro t u h
  apply Subtype.ext
  apply trace_eq_of_toLabelTree_eq (d + 1) t.val u.val t.property u.property _ h
  change stage.expansion.answerSet (stage.childLabels.parent t.val.1) =
    stage.expansion.answerSet (stage.childLabels.parent u.val.1)
  change ((t.val.1, toLabelTree d t.val.2.1, toLabelTree d t.val.2.2) :
    Fin stage.childLabels.count × LabelTree d earlier × LabelTree d earlier) =
    (u.val.1, toLabelTree d u.val.2.1, toLabelTree d u.val.2.2) at h
  rw [congrArg Prod.fst h]

private theorem count_step (k base depth n m : ℕ)
    (hn : n ≤ 2 ^ (40 * (k + 1) ^ 2))
    (hm : m * 2 ^ truncationConstant k ≤ 2 ^ (base * 2 ^ depth)) :
    n * (m * m) * 2 ^ truncationConstant (k + 1) ≤ 2 ^ (base * 2 ^ (depth + 1)) := by
  have hC : 40 * (k + 1) ^ 2 + truncationConstant (k + 1) =
      truncationConstant k + truncationConstant k := by
    unfold truncationConstant
    ring
  calc
    _ ≤ 2 ^ (40 * (k + 1) ^ 2) * (m * m) * 2 ^ truncationConstant (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    _ = (m * 2 ^ truncationConstant k) * (m * 2 ^ truncationConstant k) := by
      calc
        _ = (m * m) * (2 ^ (40 * (k + 1) ^ 2) * 2 ^ truncationConstant (k + 1)) := by
          generalize (2 : ℕ) ^ (40 * (k + 1) ^ 2) = a
          generalize (2 : ℕ) ^ truncationConstant (k + 1) = b
          ac_rfl
        _ = (m * m) * (2 ^ truncationConstant k * 2 ^ truncationConstant k) := by
          rw [← pow_add, ← pow_add, hC]
        _ = _ := by
          generalize (2 : ℕ) ^ truncationConstant k = a
          ac_rfl
    _ ≤ 2 ^ (base * 2 ^ depth) * 2 ^ (base * 2 ^ depth) := Nat.mul_le_mul hm hm
    _ = _ := by
      rw [← pow_add, pow_succ]
      congr 1
      ring

theorem labelTree_card_le (children : Legacy.Statements.lem_two_children) {jStar : ℕ} (hs : 1 ≤ jStar) :
    ∀ (d : ℕ) (stages : TruncationStages jStar d), TruncationStages.Valid d stages →
      Fintype.card (LabelTree d stages) * 2 ^ truncationConstant (jStar + d) ≤
        2 ^ (truncationConstant jStar * 2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro stages _
    change Fintype.card Unit * 2 ^ truncationConstant (jStar + 0) ≤ _
    simp
  | succ d ih =>
    rintro ⟨stage, earlier⟩ hstages
    let k := jStar + d
    have hk : 1 ≤ k := hs.trans (Nat.le_add_right _ _)
    have hc : stage.childLabels.count ≤ 2 ^ (40 * (k + 1) ^ 2) :=
      ((children k hk).2 stage.expansion hstages.1 stage.childLabels stage.childTrace hstages.2.2.1 0
        (childrenData stage.childTrace 0) (childrenData_matches stage.childTrace 0)).count_le
    have hcard : @Fintype.card (LabelTree (jStar := jStar) (d + 1) (stage, earlier))
        (labelTreeFintype (d + 1) (stage, earlier)) =
        stage.childLabels.count * (Fintype.card (LabelTree d earlier) *
          Fintype.card (LabelTree d earlier)) := by
      change Fintype.card (Fin stage.childLabels.count × LabelTree d earlier ×
        LabelTree d earlier) = _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    exact count_step k (truncationConstant jStar) d _ _ hc (ih earlier hstages.2.2.2)

end

end DesignPIR.Lib.TruncStagesAlt
