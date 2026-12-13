import DesignPIR.Lib.Summaries.ReadNodePrefix
import DesignPIR.Lib.Summaries.ReadNodeSuffix
import DesignPIR.Lib.Summaries.LoweringRowsModel

/-! Field regions of a node label, with their exact widths. -/

namespace DesignPIR.Lib.Summaries

/-- Bits of the pivot and two child-position lists. -/
def nodePrefixBits (j : ℕ) : ℕ := (j + 2) + 2 * (j * (j + 1))

/-- Bits of the scheduled lowering rows. -/
def nodeLoweringBits (j : ℕ) : ℕ := j * (6 * (j + 1))

/-- Bits of the basis index and child interpolation nodes. -/
def nodeSuffixBits (j : ℕ) : ℕ := 5 * j + 12

/-- The three consecutive regions account for the exact frozen label length. -/
theorem nodeCodeLength_eq_fields (j : ℕ) :
    stageCodeLength (j + 1) = nodePrefixBits j + nodeLoweringBits j + nodeSuffixBits j := by
  unfold stageCodeLength nodePrefixBits nodeLoweringBits nodeSuffixBits
  have h : 2 * (j + 1) ≤ 8 * (j + 1) ^ 2 := by nlinarith
  have hsub := Nat.sub_add_cancel h
  nlinarith

/-- Decoding the prefix, lowering rows and suffix gives the original stage parser. -/
theorem decodeNode_eq_parts (read : TraceFieldReader) (j start : ℕ) :
    decodeNode read j start = do
      let front ← decodeNodePrefix read j start
      let (lowerings, answer) ← decodeLoweringRows read j (start + nodePrefixBits j) 0 j front.liftedAnswer
      let suffix ← decodeNodeSuffix read j (start + nodePrefixBits j + nodeLoweringBits j)
      return ⟨j, front.pivot, front.leftAnswer, front.rightAnswer, answer, front.liftedAnswer,
        suffix.basisIndex, suffix.leftPoint, suffix.rightPoint, lowerings⟩ := by
  simp only [decodeNode, decodeNodePrefix, nodePrefixBits, nodeLoweringBits, decodeNodeSuffix]
  simp only [two_mul, Nat.add_assoc]
  split
  · simp_all
  · simp_all [Option.bind_assoc]
    congr 1
    funext left
    congr 1
    funext right
    congr 1
    funext row
    split <;> simp_all

/-- Decoding the suffix depends only on its own packed input words. -/
theorem decodeNodeSuffix_congr_mem {W base start j : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i < nodeSuffixBits j, a (base + (start + i) / W) = b (base + (start + i) / W)) :
    decodeNodeSuffix (fun p c => readField W base p c a) j start =
      decodeNodeSuffix (fun p c => readField W base p c b) j start := by
  have hf (offset width : ℕ) (hwidth : offset + width ≤ nodeSuffixBits j) :
      readField W base (start + offset) width a = readField W base (start + offset) width b := by
    apply readField_congr_mem
    intro q hq
    rw [Nat.add_assoc]
    exact h _ (by omega)
  simp only [decodeNodeSuffix, Nat.add_assoc]
  have h₁ := hf 0 (j + 4) (by simp [nodeSuffixBits]; omega)
  have h₂ := hf (j + 4) (2 * j + 4) (by simp [nodeSuffixBits]; omega)
  have h₃ := hf (j + 4 + (2 * j + 4)) (2 * j + 4) (by simp [nodeSuffixBits]; omega)
  simp only [Nat.add_zero, Nat.add_assoc] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- On success the lifted mask occupies only positions of the current stage. -/
theorem decodeNodePrefix_lifted_lt {W base start j : ℕ} {mem : ℕ → ℕ} {front : DecodedNodePrefix}
    (h : decodeNodePrefix (fun p c => readField W base p c mem) j start = some front) :
    front.liftedAnswer < 2 ^ lagrangeWidth (j + 1) := by
  rw [decodeNodePrefix_readChildState] at h
  split at h
  · rename_i hvalid
    cases h
    rw [lagrangeWidth_successor] at hvalid ⊢
    obtain ⟨hp, _, _⟩ := hvalid
    unfold liftedPositionMask
    have hwidth : 0 < 2 * lagrangeWidth j + 1 := by omega
    have hpow := Nat.pow_le_pow_right two_pos (show lagrangeWidth j ≤ 2 * lagrangeWidth j + 1 by omega)
    have hl := (readChildState_mask_lt W base (start + (j + 2)) (j + 1) (lagrangeWidth j) mem j).trans_le hpow
    have hr := (readChildState_mask_lt W base (start + (j + 2) + j * (j + 1)) (j + 1)
      (lagrangeWidth j) mem j).trans_le hpow
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ (rotateMask_lt hl (Nat.mod_lt _ hwidth).le))
      (rotateMask_lt hr (Nat.mod_lt _ hwidth).le)
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hp
  · contradiction

end DesignPIR.Lib.Summaries
