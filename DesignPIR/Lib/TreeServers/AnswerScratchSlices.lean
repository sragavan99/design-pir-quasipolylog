import DesignPIR.Lib.TreeServers.AnswerBounds
import DesignPIR.Lib.TreeServers.AnswerInputBlocks
import DesignPIR.Lib.Tables.TabulateLoops
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Disjoint scratch slices after the packed answer of a tree leaf. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RamKit TwoServers Tables Filter

/-- The base of a fixed-width slice after the packed answer. -/
def answerScratchSliceBase (base n M i : ℕ) : ℕ := base + i * (n / M)

/-- Sixteen global slices followed by twenty slices for each provider. -/
def answerScratchSliceCount (maxDepth : ℕ) : ℕ := 16 + 20 * (maxDepth + 1)

/-- The provider slots contain the generator descriptors, frames, stream, stack,
term factor rows and metadata, field identity, scratch, descriptors and
rank workspace, completion pairs, term masks, binary pairs, rows, metadata,
identity, scratch, descriptors and rank workspace, and the spare scalar row. -/
def answerProviderSlice (depth : ℕ) (slot : Fin 20) : ℕ := 16 + 20 * depth + slot.val

/-- A term call may reuse all earlier provider slices and the four current
entry generator slices while the global region remains available. -/
def answerProviderTermScratchWords (n M depth : ℕ) : ℕ := (20 * depth + 4) * (n / M)

private theorem answer_scratch_slice_base_mono (base n M : ℕ) :
    Monotone (answerScratchSliceBase base n M) :=
  fun _ _ hij => Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

theorem answer_scratch_slice_extent (base n M i : ℕ) :
    answerScratchSliceBase base n M i + n / M = answerScratchSliceBase base n M (i + 1) := by
  simp [answerScratchSliceBase, Nat.add_mul, Nat.add_assoc]

theorem answer_scratch_slices_words_le (n M : ℕ) : M * (n / M) ≤ n := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self n M

/-- A fitted slice is inside the common scratch window. -/
theorem answer_scratch_slice_bounds {base n M i words : ℕ} (hi : i < M)
    (hWords : words ≤ n / M) :
    base ≤ answerScratchSliceBase base n M i ∧
      answerScratchSliceBase base n M i + words ≤ base + M * (n / M) := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  exact (Nat.add_le_add_left hWords _).trans
    ((answer_scratch_slice_extent base n M i).le.trans
      (answer_scratch_slice_base_mono base n M (Nat.succ_le_of_lt hi)))

/-- Distinct ordered slices remain separated even when one fills its capacity. -/
theorem answer_scratch_slices_disjoint {base n M i j words other : ℕ} (hij : i < j)
    (hWords : words ≤ n / M) :
    DisjointWords (answerScratchSliceBase base n M i) words (answerScratchSliceBase base n M j) other :=
  Or.inl ((Nat.add_le_add_left hWords _).trans
    ((answer_scratch_slice_extent base n M i).le.trans
      (answer_scratch_slice_base_mono base n M (Nat.succ_le_of_lt hij))))

theorem answer_provider_slice_lt {maxDepth depth : ℕ} (hDepth : depth ≤ maxDepth) (slot : Fin 20) :
    answerProviderSlice depth slot < answerScratchSliceCount maxDepth := by
  have hSlot := slot.isLt
  unfold answerProviderSlice answerScratchSliceCount
  omega

theorem answer_provider_term_scratch_end (base n M depth : ℕ) :
    answerScratchSliceBase base n M 16 + answerProviderTermScratchWords n M depth =
      answerScratchSliceBase base n M (answerProviderSlice depth 4) := by
  simp [answerScratchSliceBase, answerProviderTermScratchWords, answerProviderSlice, Nat.add_mul, Nat.add_assoc]

/-- Any provider slice before the current term factor rows lies inside
term scratch. This includes the four current generator slices. -/
theorem answer_provider_slice_in_term_scratch {base n M provider depth words : ℕ}
    (slot : Fin 20) (hBefore : answerProviderSlice provider slot < answerProviderSlice depth 4)
    (hWords : words ≤ n / M) :
    answerScratchSliceBase base n M 16 ≤ answerScratchSliceBase base n M (answerProviderSlice provider slot) ∧
      answerScratchSliceBase base n M (answerProviderSlice provider slot) + words ≤
        answerScratchSliceBase base n M 16 + answerProviderTermScratchWords n M depth := by
  refine ⟨answer_scratch_slice_base_mono base n M (by unfold answerProviderSlice; omega), ?_⟩
  rw [answer_provider_term_scratch_end]
  exact (Nat.add_le_add_left hWords _).trans
    ((answer_scratch_slice_extent base n M _).le.trans
      (answer_scratch_slice_base_mono base n M (Nat.succ_le_of_lt hBefore)))

/-- The term scratch includes every earlier provider's entire slice. -/
theorem answer_provider_earlier_slice_in_term_scratch {base n M earlier depth words : ℕ}
    (hEarlier : earlier < depth) (slot : Fin 20) (hWords : words ≤ n / M) :
    answerScratchSliceBase base n M 16 ≤ answerScratchSliceBase base n M (answerProviderSlice earlier slot) ∧
      answerScratchSliceBase base n M (answerProviderSlice earlier slot) + words ≤
        answerScratchSliceBase base n M 16 + answerProviderTermScratchWords n M depth := by
  apply answer_provider_slice_in_term_scratch slot _ hWords
  have hSlot := slot.isLt
  unfold answerProviderSlice
  omega

/-- Current completion pairs, term masks and later slots start at or after the
end of the term scratch. -/
theorem answer_provider_term_scratch_disjoint {base n M depth words : ℕ} (slot : Fin 20)
    (hSlot : 4 ≤ slot.val) :
    DisjointWords (answerScratchSliceBase base n M 16) (answerProviderTermScratchWords n M depth)
      (answerScratchSliceBase base n M (answerProviderSlice depth slot)) words := by
  apply Or.inl
  rw [answer_provider_term_scratch_end]
  exact answer_scratch_slice_base_mono base n M (by unfold answerProviderSlice; omega)

/-- Registers 0–2 contain the database length, answer header and packed word
count. Registers 3 and 4 return the first scratch address and slice width. -/
def answerScratchSlicesCode (M : ℕ) : Code Basis.standard 5 :=
  .seq (.op (.const 3 1)) <|
  .seq (.op (.bin .add 3 1 3)) <|
  .seq (.op (.bin .add 3 3 2)) <|
  .seq (.op (.const 4 M)) (.op (.bin .div 4 0 4))

/-- Compute the native layout registers with the original inputs and memory framed. -/
theorem answer_scratch_slices_execBounded {W L n M header packed : ℕ} {x : Data 5}
    (hM : 0 < M) (hCount : M ≤ n) (hN : x.regs 0 = n) (hHeader : x.regs 1 = header)
    (hPacked : x.regs 2 = packed) (hFit : Fits W (header + 1 + packed + n)) :
    ∃ y, ExecBounded W L (answerScratchSlicesCode M) x y 5 ∧
      y.regs 3 = header + 1 + packed ∧ y.regs 4 = n / M ∧ y.mem = x.mem ∧
      ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → y.regs k = x.regs k := by
  have hOne : Fits W 1 := hFit.of_le (by omega)
  have hNext : Fits W (header + 1) := hFit.of_le (by omega)
  have hBase : Fits W (header + 1 + packed) := hFit.of_le (by omega)
  have hMF : Fits W M := hFit.of_le (by omega)
  have hStride : Fits W (n / M) := hFit.of_le ((Nat.div_le_self ..).trans (by omega))
  obtain ⟨y, hy, hPost⟩ : ∃ y, ExecWithin W (answerScratchSlicesCode M) x y 5 ∧
      y.regs 3 = header + 1 + packed ∧ y.regs 4 = n / M ∧ y.mem = x.mem ∧
      ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → y.regs k = x.regs k := by
    unfold answerScratchSlicesCode
    wram_exec [hN, hHeader, hPacked, hM, hOne, hNext, hBase, hMF, hStride]
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro k h3 h4
    wram_simp [h3, h4]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by simp [answerScratchSlicesCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy,
    hPost⟩

/-- At a fixed slice count, every square-root word allowance eventually fits
inside one slice. -/
theorem eventually_answer_scratch_slice_room {M : ℕ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M ≤ n ∧ ∀ words : ℕ,
      (words : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) → words ≤ n / M := by
  filter_upwards [eventually_ge_atTop (max M (M ^ 2))] with n hn
  refine ⟨(le_max_left ..).trans hn, ?_⟩
  intro words hWords
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  have hSq : (M : ℝ) ^ 2 ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right M (M ^ 2)).trans hn
  have hMRoot : (M : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by positivity) hn₀).2 hSq
  rw [← Real.sqrt_eq_rpow] at hWords
  have hProduct : (words : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul hWords hMRoot (by positivity) (Real.sqrt_nonneg _)
      _ = n := Real.mul_self_sqrt hn₀
  exact (Nat.le_div_iff_mul_le hM).2 (by exact_mod_cast hProduct)

/-- One canonical provider slice eventually accommodates each bounded stage
region at every depth of the fixed server tree. -/
theorem eventually_answer_provider_slice_room (maxDepth : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, answerScratchSliceCount maxDepth ≤ n ∧
      ∀ depth ≤ maxDepth, ∀ words : ℕ,
        (words : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * depth + 3)) →
        words ≤ n / answerScratchSliceCount maxDepth := by
  have hCount : 0 < answerScratchSliceCount maxDepth := by unfold answerScratchSliceCount; omega
  filter_upwards [eventually_answer_scratch_slice_room hCount,
    eventually_level_factor_le (maxDepth + 1) C (δ := 1 / 2) (by norm_num)] with n hRoom hFactor
  exact ⟨hRoom.1, fun depth hDepth words hWords =>
    hRoom.2 words (hWords.trans (hFactor ⟨depth, by omega⟩))⟩

/-- The canonical slice window fits at the common width used for the packed leaf
answer. Both online and direct calls use the same amount of scratch. -/
theorem answer_scratch_slices_fits {n t jStar W : ℕ} (mode : ServerSetupMode)
    (cfg : Configuration jStar) (ht : 2 ≤ t) (hn : 4 ≤ n) (hcut : 2 ^ jStar + 2 ≤ n)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (hW : logWidth (allLeafAnswerWidth t jStar) n ≤ W) (b : Fin (t + 1)) :
    Fits W (answerLeafScratchBase mode W n jStar (serverLeafLevel t b) + n) :=
  answer_leaf_scratch_end_fits mode cfg ht hn hcut hJ hComm hW b le_rfl

/-- The direct input, packed answer and whole slice window lie below the direct
frontier with room for `n` scratch words. -/
theorem answer_scratch_slices_direct_end_le {n t jStar W : ℕ}
    (cfg : Configuration jStar) (ht : 2 ≤ t) (hn : 2 ≤ n)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t hn ht hJ).toPIRScheme.comm ≤ n)
    (hW : 0 < W) (b : Fin (t + 1)) :
    answerLeafScratchBase .direct W n jStar (serverLeafLevel t b) + n ≤ 6 * n := by
  let level := serverLeafLevel t b
  have hLevel : level < (tree t).height := by
    have hDepth := server_leaf_depth cfg hn ht hJ b
    have hHeight := leaf_depth_le_height (tree t) (leaves t b)
    omega
  obtain ⟨hQuery, hAnswer⟩ := level_lengths_le_comm cfg hn ht hJ hLevel
  have hPackedQuery : targetLength (firstTreeStage n) jStar (level + 1) ≤ n := hQuery.trans hComm
  have hPackedAnswer := (packed_word_count_le hW (answerLeafLength n jStar level)).trans (hAnswer.trans hComm)
  have hInput := server_payload_end_le .direct hW n
    (targetLength (firstTreeStage n) jStar (level + 1)) (2 ^ storageBits (firstTreeStage n) jStar level)
  change answerLeafHeader .direct W n jStar level ≤
    3 + targetLength (firstTreeStage n) jStar (level + 1) + n at hInput
  change answerLeafHeader .direct W n jStar level + 1 +
    packedWordCount W (answerLeafLength n jStar level) + n ≤ _
  omega

end DesignPIR.Lib.TreeServers
