import DesignPIR.Lib.SummariesAlt.TraceDecodeAgreement

/-! The decoded preorder trace determines exactly the frozen terminal and shared positions. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM RamKit Finset

private theorem ofFn_splitTerminalIndex {α : Type} (depth : ℕ) (f : Bool → Fin (2 ^ depth) → α) :
    (List.ofFn fun ν : Fin (2 ^ (depth + 1)) =>
      f (splitTerminalIndex depth ν).1 (splitTerminalIndex depth ν).2) =
      List.ofFn (f false) ++ List.ofFn (f true) := by
  have hsize : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [pow_succ]; omega
  rw [List.ofFn_congr hsize, List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have h : splitTerminalIndex depth (Fin.cast hsize.symm (i.castLE (Nat.le_add_right ..))) = (false, i) := by
      unfold splitTerminalIndex
      rw [Fin.cast_cast]
      exact Fin.addCases_left i
    rw [h]
  · apply congrArg List.ofFn
    funext i
    have h : splitTerminalIndex depth (Fin.cast hsize.symm (i.natAdd (2 ^ depth))) = (true, i) := by
      unfold splitTerminalIndex
      rw [Fin.cast_cast]
      exact Fin.addCases_right i
    rw [h]

private theorem decodedNodeOfTrace_pivot {j : ℕ} (stage : TruncationStage j)
    (hexp : stage.expansionTrace.Valid) (hc : stage.childTrace.Valid) (ρ : Fin stage.childLabels.count) :
    (decodedNodeOfTrace stage ρ).pivot = (stage.expansion.pivot (stage.childLabels.parent ρ)).val := by
  rw [hc.2 ρ, (hexp.2 _).1]
  unfold decodedNodeOfTrace
  rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
  rfl

private theorem decodedNodeOfTrace_liftedAnswer {j : ℕ} (stage : TruncationStage j)
    (hexp : stage.expansionTrace.Valid) (hc : stage.childTrace.Valid) (ρ : Fin stage.childLabels.count) :
    (decodedNodeOfTrace stage ρ).liftedAnswer = finsetPositionMask (stage.expansion.liftedAnswerSet
      (stage.childLabels.parent ρ)) := by
  rw [hc.2 ρ, StageExpansionData.liftedAnswerSet, (hexp.2 _).1, (hexp.2 _).2.1]
  generalize hρ : stage.childTrace.label ρ = fields
  rcases fields with ⟨β, i, l, r⟩
  rw [decodedNodeOfTrace, hρ]
  exact congrArg finsetPositionMask (stage.expansionTrace.label β).property.2.1

/-- The decoded terminal masks appear in the frozen left-before-right order. -/
theorem decodedPathOfTrace_terminalAnswers {jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) :
    (decodedPathOfTrace depth trace).terminalAnswers = List.ofFn (fun ν : Fin (2 ^ depth) =>
      finsetPositionMask (TruncationTrace.terminalGeometry depth trace ν).1) := by
  induction depth with
  | zero => simp [decodedPathOfTrace, DecodedPath.terminalAnswers, TruncationTrace.terminalGeometry]
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    let f (side : Bool) (i : Fin (2 ^ depth)) :=
      finsetPositionMask (TruncationTrace.terminalGeometry depth (if side then right else left) i).1
    simp only [decodedPathOfTrace, DecodedPath.terminalAnswers, ih]
    calc
      _ = (List.ofFn (f false)) ++ (List.ofFn (f true)) := rfl
      _ = (List.ofFn fun ν : Fin (2 ^ (depth + 1)) =>
          f (splitTerminalIndex depth ν).1 (splitTerminalIndex depth ν).2) := (ofFn_splitTerminalIndex depth f).symm
      _ = _ := by
        apply congrArg List.ofFn
        funext ν
        simp only [TruncationTrace.terminalGeometry]
        cases splitTerminalIndex depth ν
        rfl

/-- Each decoded position row equals the terminal embedding into the root design. -/
theorem decodedPathOfTrace_terminalPositions {jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages) :
    (decodedPathOfTrace depth trace).terminalPositions jStar = List.ofFn (fun ν : Fin (2 ^ depth) =>
      List.ofFn fun u : Fin (lagrangeWidth jStar) => (TruncationTrace.terminalGeometry depth trace ν).2 u |>.val) := by
  induction depth with
  | zero =>
    simp only [decodedPathOfTrace, DecodedPath.terminalPositions, pow_zero, List.ofFn_succ, List.ofFn_zero,
      TruncationTrace.terminalGeometry, id_eq]
    congr 1
    apply List.ext_getElem (by simp)
    intro k _ _
    simp
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    let j := jStar + depth
    let pivot := stage.expansion.pivot (stage.childLabels.parent ρ)
    let f (side : Bool) (ν : Fin (2 ^ depth)) :=
      (List.ofFn fun u : Fin (lagrangeWidth jStar) =>
        ((TruncationTrace.terminalGeometry depth (if side then right else left) ν).2 u).val).map
        (cyclePosition (lagrangeWidth j) pivot.val side.toNat)
    simp only [decodedPathOfTrace, DecodedPath.terminalPositions, ih hvalid.2.2.2,
      decodedNodeOfTrace_stage, decodedNodeOfTrace_pivot stage hvalid.2.1 hvalid.2.2.1 ρ, List.map_ofFn]
    calc
      _ = List.ofFn (f false) ++ List.ofFn (f true) := rfl
      _ = (List.ofFn fun ν : Fin (2 ^ (depth + 1)) =>
          f (splitTerminalIndex depth ν).1 (splitTerminalIndex depth ν).2) := (ofFn_splitTerminalIndex depth f).symm
      _ = _ := by
        apply congrArg List.ofFn
        funext ν
        simp only [TruncationTrace.terminalGeometry]
        cases splitTerminalIndex depth ν with
        | mk side index =>
          simp only [f, List.map_ofFn, Function.comp_apply]
          apply congrArg List.ofFn
          funext u
          exact (lagrangeChildMap_val j pivot side _).symm

private theorem positionFinset_mask_membership {n : ℕ} (s : Finset (Fin n)) (p : ℕ) :
    (finsetPositionMask s).testBit p = true ↔ ∃ i ∈ s, (i : ℕ) = p := by
  rw [finsetPositionMask, positionMask_testBit, decide_eq_true_eq]
  simp only [List.mem_map, Finset.mem_sort]

private theorem childCycle_mem {j : ℕ} {positions : List ℕ} {s : Finset (Fin (lagrangeWidth j))}
    (h : ∀ u, u ∈ positions ↔ ∃ i ∈ s, (i : ℕ) = u)
    (pivot : Fin (lagrangeWidth (j + 1))) (side : Bool) (p : ℕ) :
    p ∈ positions.map (cyclePosition (lagrangeWidth j) pivot.val side.toNat) ↔
      ∃ i ∈ s.image (lagrangeChildMap j pivot side), (i : ℕ) = p := by
  simp only [List.mem_map, h, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, heq⟩
    exact ⟨lagrangeChildMap j pivot side i, ⟨i, hi, rfl⟩,
      (lagrangeChildMap_val j pivot side i).trans heq⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, heq⟩
    exact ⟨i.val, ⟨i, hi, rfl⟩, (lagrangeChildMap_val j pivot side i).symm.trans heq⟩

/-- The membership list used by the numeric geometry builder contains the frozen shared set. -/
theorem decodedPathOfTrace_sharedPositions {jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages) (p : ℕ) :
    p ∈ (decodedPathOfTrace depth trace).sharedPositions ↔
      ∃ i ∈ TruncationTrace.sharedPositions depth trace, (i : ℕ) = p := by
  induction depth generalizing p with
  | zero => simp [decodedPathOfTrace, DecodedPath.sharedPositions, TruncationTrace.sharedPositions]
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    let j := jStar + depth
    let β := stage.childLabels.parent ρ
    let pivot := stage.expansion.pivot β
    let lift := stage.expansion.liftedAnswerSet β
    have hroot : p ∈ (List.range (lagrangeWidth (j + 1))).filter (fun p => (finsetPositionMask lift).testBit p) ↔
        ∃ i ∈ lift, (i : ℕ) = p := by
      rw [List.mem_filter, List.mem_range, positionFinset_mask_membership]
      exact and_iff_right_of_imp (by rintro ⟨i, _, rfl⟩; exact i.isLt)
    have hl := childCycle_mem (ih hvalid.2.2.2 left) pivot false p
    have hr := childCycle_mem (ih hvalid.2.2.2 right) pivot true p
    simp only [decodedPathOfTrace, DecodedPath.sharedPositions, decodedNodeOfTrace_stage,
      decodedNodeOfTrace_pivot stage hvalid.2.1 hvalid.2.2.1 ρ,
      decodedNodeOfTrace_liftedAnswer stage hvalid.2.1 hvalid.2.2.1 ρ, List.mem_append]
    simp only [Bool.toNat_false, Bool.toNat_true, pivot, β] at hl hr
    rw [hroot]
    simp only [hl, hr, TruncationTrace.sharedPositions, Finset.mem_union, or_assoc]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact ⟨i, Or.inl hi, he⟩
      · exact ⟨i, Or.inr (Or.inl hi), he⟩
      · exact ⟨i, Or.inr (Or.inr hi), he⟩
    · rintro ⟨i, hi | hi | hi, he⟩
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr (Or.inl ⟨i, hi, he⟩)
      · exact Or.inr (Or.inr ⟨i, hi, he⟩)

/-- The computed root shared-position mask is exactly the frozen one. -/
theorem decodedPathOfTrace_sharedMask {jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages) :
    (decodedPathOfTrace depth trace).sharedMask = finsetPositionMask (TruncationTrace.sharedPositions depth trace) := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [DecodedPath.sharedMask, positionMask_testBit, decide_eq_true_eq,
    decodedPathOfTrace_sharedPositions hvalid trace, positionFinset_mask_membership]

/-- The geometry scratch consists of the frozen terminal masks and position rows in order. -/
theorem decodedPathOfTrace_geometryWords {jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages) :
    (decodedPathOfTrace depth trace).geometryWords jStar =
      (List.ofFn fun ν : Fin (2 ^ depth) => finsetPositionMask (TruncationTrace.terminalGeometry depth trace ν).1) ++
      (List.ofFn fun ν : Fin (2 ^ depth) => List.ofFn fun u : Fin (lagrangeWidth jStar) =>
        ((TruncationTrace.terminalGeometry depth trace ν).2 u).val).flatten := by
  rw [DecodedPath.geometryWords, decodedPathOfTrace_terminalAnswers,
    decodedPathOfTrace_terminalPositions hvalid]

private theorem finsetPositionMask_image_cast {a b : ℕ} (h : a = b) (s : Finset (Fin a)) :
    finsetPositionMask (s.image (Fin.cast h)) = finsetPositionMask s := by
  subst b
  simp

/-- The decoder's masks and terminal-major geometry agree with the path indexed by the label. -/
theorem decodedPathOfLabel_geometry {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hvalid : construction.Valid) (η : Fin labels.count) :
    let path := labels.path η
    let decoded := decodedPathOfTrace (j - jStar) (construction.label η).val
    decoded.answerMask = finsetPositionMask path.answerSet ∧
    decoded.sharedMask = finsetPositionMask path.sharedPositions ∧
    decoded.geometryWords jStar =
      (List.ofFn fun ν => finsetPositionMask (path.terminalAnswerSet ν)) ++
      (List.ofFn fun ν => List.ofFn fun u => (path.terminalEmbedding ν u).val).flatten := by
  dsimp only
  obtain ⟨hanswer, hshared, hterminal⟩ := hvalid.2 η
  refine ⟨?_, ?_, ?_⟩
  · rw [decodedPathOfTrace_answer hvalid.1, hanswer, finsetPositionMask_image_cast]
  · rw [decodedPathOfTrace_sharedMask hvalid.1, hshared, finsetPositionMask_image_cast]
  · rw [decodedPathOfTrace_geometryWords hvalid.1]
    congr 1
    · apply congrArg List.ofFn
      funext ν
      exact congrArg finsetPositionMask (hterminal ν).1.symm
    · apply congrArg List.flatten
      apply congrArg List.ofFn
      funext ν
      apply congrArg List.ofFn
      funext u
      exact (congrArg Fin.val ((hterminal ν).2 u)).symm

end DesignPIR.Lib.Summaries
