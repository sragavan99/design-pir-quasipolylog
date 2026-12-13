import DesignPIR.Lib.Summaries.TraceCode

/-! The canonical node choice from the power-basis coordinates in the Conventions. -/

namespace DesignPIR.Lib.Summaries

open Finset

/-- The field element given by the low stage-degree bits of an integer. -/
noncomputable abbrev nodeOfIndex := RamKit.stageElement

/-- Reading the coordinates of a representable index returns that index. -/
theorem nodeIndex_nodeOfIndex {j code : ℕ} (hcode : code < 2 ^ stageFieldDegree j) :
    nodeIndex j (nodeOfIndex j code) = code := RamKit.stage_word_stage_element j code hcode

/-- First `count` field elements, in increasing power-basis coordinate order. -/
noncomputable def initialNodes (j count : ℕ) : Finset (StageField j) := by
  classical
  exact (range (min count (2 ^ stageFieldDegree j))).image (nodeOfIndex j)

/-- Membership in the prefix is tested by a single comparison with the coordinate number. -/
theorem mem_initialNodes {j count : ℕ} {x : StageField j} :
    x ∈ initialNodes j count ↔ nodeIndex j x < count := by
  classical
  simp only [initialNodes, mem_image, mem_range, lt_min_iff]
  constructor
  · rintro ⟨k, ⟨hk, hf⟩, rfl⟩
    exact (nodeIndex_nodeOfIndex hf).trans_lt hk
  · intro h
    refine ⟨nodeIndex j x, ⟨h, RamKit.stage_word_lt j x⟩, ?_⟩
    exact RamKit.stage_word_injective j (nodeIndex_nodeOfIndex (RamKit.stage_word_lt j x))

@[simp] theorem card_initialNodes (j count : ℕ) :
    (initialNodes j count).card = min count (2 ^ stageFieldDegree j) := by
  classical
  rw [initialNodes, card_image_of_injOn, card_range]
  intro a ha b hb hab
  change a ∈ range _ at ha
  change b ∈ range _ at hb
  rw [mem_range, lt_min_iff] at ha hb
  simpa only [nodeIndex_nodeOfIndex ha.2, nodeIndex_nodeOfIndex hb.2] using congrArg (nodeIndex j) hab

/-- The paper's size of the node set for lowering step `ℓ` at stage `j`. -/
def loweringNodeCount (j ℓ : ℕ) : ℕ := 1 + (2 ^ j + 1) * (ℓ - 1)

/-- The paper's size of the node set for the two-child interpolation to stage `j`. -/
def childNodeCount (j : ℕ) : ℕ := 1 + 2 ^ j * (stageFieldDegree (j + 1) - 1)

/-- The Conventions' node sets use the first indices in the corresponding stage field. -/
noncomputable def canonicalNodeChoice : NodeChoice where
  lowering j ℓ := initialNodes j (loweringNodeCount j ℓ)
  child j := initialNodes j (childNodeCount j)

private theorem two_mul_succ_le_two_pow_succ (j : ℕ) : 2 * (j + 1) ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; omega

/-- The lowering node count fits in the `2j + 1` bits allotted to its index. -/
theorem loweringNodeCount_le (j ℓ : ℕ) (hℓ : ℓ ≤ 2 * j - 1) :
    loweringNodeCount j ℓ ≤ 2 ^ (2 * j + 1) := by
  have hj : ℓ - 1 ≤ 2 ^ j - 2 := by
    cases j with
    | zero => simp_all
    | succ j => have h := two_mul_succ_le_two_pow_succ j; omega
  have hp : 2 ≤ 2 ^ j ∨ j = 0 := by
    cases j with
    | zero => simp
    | succ j => exact Or.inl (two_mul_succ_le_two_pow_succ j |>.trans' (by omega))
  rcases hp with hp | rfl
  · unfold loweringNodeCount
    rw [pow_succ, two_mul, pow_add]
    have hm := Nat.mul_le_mul_left (2 ^ j + 1) hj
    have hsub := Nat.sub_add_cancel hp
    nlinarith
  · norm_num at hℓ ⊢
    simp [hℓ, loweringNodeCount]

/-- The child node count fits in `2j + 4` bits, for a child at stage `j`. -/
theorem childNodeCount_le (j : ℕ) : childNodeCount j ≤ 2 ^ (2 * j + 4) := by
  have h := two_mul_succ_le_two_pow_succ (j + 1)
  rw [show j + 1 + 1 = j + 2 by omega, pow_add] at h
  have hcoef : stageFieldDegree (j + 1) ≤ 2 ^ j * 16 := by
    unfold stageFieldDegree
    omega
  have hm := Nat.mul_le_mul_left (2 ^ j) hcoef
  have hp : 0 < 2 ^ j := Nat.two_pow_pos _
  have hpos : 0 < stageFieldDegree (j + 1) := by unfold stageFieldDegree; omega
  have hsub := Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
  unfold childNodeCount
  rw [pow_add, two_mul, pow_add]
  norm_num
  nlinarith

/-- The canonical sets have the exact cardinalities required by the frozen node predicate. -/
theorem canonicalNodeChoice_valid : canonicalNodeChoice.Valid := by
  constructor
  · intro j ℓ _ _ hℓ
    change (initialNodes j (loweringNodeCount j ℓ)).card = loweringNodeCount j ℓ
    rw [card_initialNodes, min_eq_left]
    refine (loweringNodeCount_le _ _ hℓ).trans (Nat.pow_le_pow_right (by decide) ?_)
    unfold stageFieldDegree
    omega
  · intro j _
    change (initialNodes j (childNodeCount j)).card = childNodeCount j
    rw [card_initialNodes, min_eq_left]
    refine (childNodeCount_le _).trans (Nat.pow_le_pow_right (by decide) ?_)
    unfold stageFieldDegree
    omega

end DesignPIR.Lib.Summaries
