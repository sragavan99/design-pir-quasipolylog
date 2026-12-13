import DesignPIR.Lib.TreeServers.AnswerScratchSlices
import DesignPIR.Lib.TreeServers.RecursiveSelectorBanks
import DesignPIR.Lib.TreeServers.RecursiveSelectorRows
import DesignPIR.Lib.TreeServers.RootSelectorProductBounds
import DesignPIR.Lib.TreeMain.CanonicalLeaf

/-! Adapt the runtime ancestor and scratch header to the native root row provider. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit SummariesAlt Tables TreeBuild TreeClient TreeMain

/-- Header positions forwarded unchanged through every ancestor provider. -/
structure CanonicalRootSelectorHeader (header : ℕ) where
  initialStage : Fin header
  modulus : Fin header
  degree : Fin header
  scratchBase : Fin header
  sliceWidth : Fin header

/-- The root uses the same twenty-slice frame as the subsequent stages. -/
def canonicalRootSlice (base n maxDepth : ℕ) (slot : Fin 20) : ℕ :=
  answerScratchSliceBase base n (answerScratchSliceCount maxDepth) (answerProviderSlice 0 slot)

def canonicalRootSpan (n maxDepth : ℕ) : ℕ := 20 * (n / answerScratchSliceCount maxDepth)

private def rootLoadHeaderCode {header : ℕ} (slots : CanonicalRootSelectorHeader header) :
    Code Basis.standard (67 + header) :=
  let bank := recursiveSelectorRootBank header
  let src := (recursiveSelectorRootSlots header).global
  .seq (.op (.copy (bank 0) (src slots.initialStage))) <|
  .seq (.op (.copy (bank 54) (src slots.modulus))) <|
  .seq (.op (.copy (bank 55) (src slots.degree))) <|
  .seq (.op (.copy (bank 5) (src slots.scratchBase)))
       (.op (.copy (bank 6) (src slots.sliceWidth)))

private def rootDimensionsCode : Code Basis.standard 67 :=
  .seq (.op (.const 1 1)) <|
  .seq (.op (.bin .add 2 0 1)) <|
  .seq (.op (.bin .shiftLeft 58 1 2)) <|
  .seq (.op (.bin .sub 58 58 1)) <|
  .seq (.op (.bin .sub 2 0 1)) <|
  .seq (.op (.bin .mul 2 0 2)) <|
  .seq (.op (.const 3 2)) <|
  .seq (.op (.bin .div 2 2 3))
       (.op (.bin .add 59 2 1))

private def rootSlicesCode : Code Basis.standard 67 :=
  .seq (.op (.const 4 (answerProviderSlice 0 12))) <|
  .seq (.op (.bin .mul 4 4 6)) <|
  .seq (.op (.bin .add 60 5 4)) <|
  .seq (.op (.bin .add 61 60 6)) <|
  .seq (.op (.bin .add 62 61 6)) <|
  .seq (.op (.bin .add 63 62 6)) <|
  .seq (.op (.bin .add 64 63 6)) <|
  .seq (.op (.bin .add 65 64 6))
       (.op (.bin .add 66 65 6))

/-- Preserve the packed root record and mask, and prepare native registers
54–55 and 58–66 from the recursive call header. -/
def canonicalRootSelectorSetupCode {header : ℕ} (slots : CanonicalRootSelectorHeader header) :
    Code Basis.standard (67 + header) :=
  .seq (rootLoadHeaderCode slots) (recursiveSelectorRootCode header (.seq rootDimensionsCode rootSlicesCode))

/-- The root program depends only on header placement. -/
def canonicalRootSelectorCode {header : ℕ} (slots : CanonicalRootSelectorHeader header) :
    Code Basis.standard (67 + header) :=
  .seq (canonicalRootSelectorSetupCode slots) (recursiveSelectorRootCode header rootSelectorProductCode)

def canonicalRootSelectorTime (n j : ℕ) : ℕ :=
  23 + rootSelectorProductTime (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n))
    (stageFieldDegree j)

/-- The fixed setup charge increases the existing leaf-local coefficient by one. -/
theorem canonical_root_selector_time_le_at_depth (hcounts : Statements.lem_depir_counts)
    {n j jStar r depth : ℕ} (hj : 1 ≤ jStar) (hStage : r * jStar < firstTreeStage n)
    (hDepth : depth < r) (hField : j ≤ firstTreeStage n) :
    let J := firstTreeStage n
    (canonicalRootSelectorTime n j : ℝ) ≤
      (2 : ℝ) ^ ((23 + 4 * (2 : ℝ) ^ ((jStar + 1) * r + 1)) * (J : ℝ) ^ (2 * depth + 3)) := by
  let J := firstTreeStage n
  let A := (2 : ℝ) ^ ((jStar + 1) * r + 1)
  let P := (J : ℝ) ^ (2 * depth + 3)
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ firstTreeStage n by omega)
  have hP : 1 ≤ P := one_le_pow₀ hJ
  have hCost : canonicalRootSelectorTime n j ≤ 2 * rootSelectorProductTime (lagrangeWidth J)
      (lagrangeQueryCap J) (stageFieldDegree j) := by
    dsimp only [canonicalRootSelectorTime, rootSelectorProductTime, J]
    omega
  calc
    _ ≤ 2 * (rootSelectorProductTime (lagrangeWidth J) (lagrangeQueryCap J) (stageFieldDegree j) : ℝ) := by
      exact_mod_cast hCost
    _ ≤ 2 * (2 : ℝ) ^ ((22 + 4 * A) * P) := mul_le_mul_of_nonneg_left
      (root_selector_product_time_le_at_depth hcounts hj hStage hDepth hField) (by norm_num)
    _ = (2 : ℝ) ^ (1 + (22 + 4 * A) * P) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
      change 1 + (22 + 4 * A) * P ≤ (23 + 4 * A) * P
      linarith only [hP])

/-- The header describes the actual input length, arithmetic field and scratch window. -/
structure CanonicalRootSelectorInput {header : ℕ} (slots : CanonicalRootSelectorHeader header)
    (n j base maxDepth : ℕ) (x : Data (67 + header)) : Prop where
  initialStage : x.regs ((recursiveSelectorRootSlots header).global slots.initialStage) = firstTreeStage n
  modulus : x.regs ((recursiveSelectorRootSlots header).global slots.modulus) = stageModulus j
  degree : x.regs ((recursiveSelectorRootSlots header).global slots.degree) = stageFieldDegree j
  scratchBase : x.regs ((recursiveSelectorRootSlots header).global slots.scratchBase) = base
  sliceWidth : x.regs ((recursiveSelectorRootSlots header).global slots.sliceWidth) =
    n / answerScratchSliceCount maxDepth

private theorem root_load_header_exec {W L header n j base maxDepth : ℕ}
    {slots : CanonicalRootSelectorHeader header} {x : Data (67 + header)}
    (hx : CanonicalRootSelectorInput slots n j base maxDepth x) :
    let bank := recursiveSelectorRootBank header
    ∃ y, ExecBounded W L (rootLoadHeaderCode slots) x y 5 ∧
      (y.comap bank).regs 0 = firstTreeStage n ∧ (y.comap bank).regs 54 = stageModulus j ∧
      (y.comap bank).regs 55 = stageFieldDegree j ∧ (y.comap bank).regs 5 = base ∧
      (y.comap bank).regs 6 = n / answerScratchSliceCount maxDepth ∧ y.mem = x.mem ∧
      (y.comap bank).regs 56 = (x.comap bank).regs 56 ∧ (y.comap bank).regs 57 = (x.comap bank).regs 57 ∧
      ∀ i : Fin header, y.regs ((recursiveSelectorRootSlots header).global i) =
        x.regs ((recursiveSelectorRootSlots header).global i) := by
  have hSep (i : Fin header) (k : Fin 67) :=
    recursive_selector_root_global_disjoint header i k
  have hNe {i k : Fin 67} (h : i ≠ k) :
      recursiveSelectorRootBank header i ≠ recursiveSelectorRootBank header k :=
    fun e => h (recursive_selector_root_bank_injective header e)
  have hSep' (i : Fin header) (k : Fin 67) :=
    (hSep i k).symm
  obtain ⟨y, hy, hp⟩ : ∃ y, Exec W (rootLoadHeaderCode slots) x y 5 ∧
      (y.comap (recursiveSelectorRootBank header)).regs 0 = firstTreeStage n ∧
      (y.comap (recursiveSelectorRootBank header)).regs 54 = stageModulus j ∧
      (y.comap (recursiveSelectorRootBank header)).regs 55 = stageFieldDegree j ∧
      (y.comap (recursiveSelectorRootBank header)).regs 5 = base ∧
      (y.comap (recursiveSelectorRootBank header)).regs 6 = n / answerScratchSliceCount maxDepth ∧
      y.mem = x.mem ∧
      (y.comap (recursiveSelectorRootBank header)).regs 56 = (x.comap (recursiveSelectorRootBank header)).regs 56 ∧
      (y.comap (recursiveSelectorRootBank header)).regs 57 = (x.comap (recursiveSelectorRootBank header)).regs 57 ∧
      ∀ i : Fin header, y.regs ((recursiveSelectorRootSlots header).global i) =
        x.regs ((recursiveSelectorRootSlots header).global i) := by
    unfold rootLoadHeaderCode
    wram_exec [hSep, hSep', hx.initialStage, hx.modulus, hx.degree, hx.scratchBase, hx.sliceWidth]
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    all_goals try intro i
    all_goals wram_simp [Data.comap_regs, hSep, hSep', hNe, hx.initialStage, hx.modulus, hx.degree,
      hx.scratchBase, hx.sliceWidth]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by repeat' constructor) hy.within, hp⟩

private theorem root_dimensions_exec {W L J : ℕ} {x : Data 67}
    (hJ : x.regs 0 = J) (hWidth : Fits W (2 ^ (J + 1))) (hCaps : Fits W ((J + 1) ^ 2)) :
    ∃ y, ExecBounded W L rootDimensionsCode x y 9 ∧ y.regs 58 = lagrangeWidth J ∧
      y.regs 59 = lagrangeQueryCap J ∧ y.mem = x.mem ∧
      (∀ k : Fin 67, k = 5 ∨ k = 6 ∨ 54 ≤ k.val ∧ k.val ≤ 57 → y.regs k = x.regs k) := by
  have hOne := hWidth.of_le (Nat.one_le_two_pow (n := J + 1))
  have hTwo : Fits W 2 := hWidth.of_le (by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ J + 1 by omega))
  have hNext := hWidth.of_le (show J + 1 ≤ 2 ^ (J + 1) from Nat.lt_two_pow_self.le)
  have hPred := hNext.of_le (show J - 1 ≤ J + 1 by omega)
  have hShift : Fits W (1 <<< (J + 1)) := by rwa [Nat.shiftLeft_eq, one_mul]
  have hWidth' := hWidth.of_le (Nat.sub_le (2 ^ (J + 1)) 1)
  have hProd := hCaps.of_le (show J * (J - 1) ≤ (J + 1) ^ 2 by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.sub_le ..).trans (Nat.le_succ _)))
  have hDiv := hProd.of_le (Nat.div_le_self (J * (J - 1)) 2)
  have hCap : Fits W (J * (J - 1) / 2 + 1) := hCaps.of_le (by
    have hp := Nat.mul_le_mul_left J (Nat.sub_le J 1)
    have hd := Nat.div_le_self (J * (J - 1)) 2
    nlinarith only [hp, hd])
  obtain ⟨y, hy, hW', hC', hm⟩ : ∃ y, Exec W rootDimensionsCode x y 9 ∧
      y.regs 58 = lagrangeWidth J ∧ y.regs 59 = lagrangeQueryCap J ∧ y.mem = x.mem := by
    unfold rootDimensionsCode
    wram_exec (disch := assumption) [hJ, hOne, hTwo, hNext, hShift, hWidth', hPred, hProd, hDiv, hCap,
      Nat.shiftLeft_eq, one_mul]
    wram_simp [hJ, lagrangeWidth, lagrangeQueryCap, Nat.choose_two_right, Nat.shiftLeft_eq, one_mul, Nat.add_comm]
  have hKeep : ∀ k : Fin 67, k = 5 ∨ k = 6 ∨ 54 ≤ k.val ∧ k.val ≤ 57 → rootDimensionsCode.Preserves k := by decide
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hW', hC', hm,
    fun k hk => hy.regs_eq (hKeep k hk)⟩

private theorem root_slices_exec {W L base n maxDepth : ℕ} {x : Data 67}
    (hBase : x.regs 5 = base) (hWidth : x.regs 6 = n / answerScratchSliceCount maxDepth)
    (hPositive : 0 < n / answerScratchSliceCount maxDepth)
    (hFit : Fits W (canonicalRootSlice base n maxDepth 0 + canonicalRootSpan n maxDepth)) :
    ∃ y, ExecBounded W L rootSlicesCode x y 9 ∧
      (∀ i : Fin 7, y.regs ⟨60 + i.val, by omega⟩ =
        canonicalRootSlice base n maxDepth ⟨12 + i.val, by omega⟩) ∧ y.mem = x.mem ∧
      (∀ k : Fin 67, 54 ≤ k.val → k.val < 60 → y.regs k = x.regs k) := by
  let width := n / answerScratchSliceCount maxDepth
  have hSpan : canonicalRootSlice base n maxDepth 0 + canonicalRootSpan n maxDepth = base + 36 * width := by
    simp [canonicalRootSlice, canonicalRootSpan, answerScratchSliceBase, answerProviderSlice, width]
    omega
  have hAddr (i : ℕ) (hi : i ≤ 36) : Fits W (base + i * width) := hFit.of_le (by
    rw [hSpan]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  have hMul := (hAddr 28 (by decide)).of_le (Nat.le_add_left (28 * width) base)
  have hConst := hMul.of_le (Nat.le_mul_of_pos_right 28 hPositive)
  have hA28 := hAddr 28 (by decide)
  have hA29 := hAddr 29 (by decide)
  have hA30 := hAddr 30 (by decide)
  have hA31 := hAddr 31 (by decide)
  have hA32 := hAddr 32 (by decide)
  have hA33 := hAddr 33 (by decide)
  have hA34 := hAddr 34 (by decide)
  obtain ⟨y, hy, hPos, hm⟩ : ∃ y, Exec W rootSlicesCode x y 9 ∧
      (∀ i : Fin 7, y.regs ⟨60 + i.val, by omega⟩ =
        canonicalRootSlice base n maxDepth ⟨12 + i.val, by omega⟩) ∧ y.mem = x.mem := by
    unfold rootSlicesCode
    change x.regs 6 = width at hWidth
    wram_exec (disch := assumption) [hBase, hWidth, hConst, hMul, hA28, hA29, hA30, hA31, hA32, hA33, hA34,
      answerProviderSlice, Nat.add_assoc, ← Nat.succ_mul]
    refine ⟨?_, rfl⟩
    intro i
    fin_cases i <;> wram_simp [canonicalRootSlice, answerScratchSliceBase, answerProviderSlice, width,
      Nat.add_assoc, ← Nat.succ_mul]
    all_goals rfl
  have hKeep : ∀ k : Fin 67, 54 ≤ k.val → k.val < 60 → rootSlicesCode.Preserves k := by decide
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hPos, hm,
    fun k hLo hHi => hy.regs_eq (hKeep k hLo hHi)⟩

private theorem root_slice_next (base n maxDepth slot : ℕ) (hSlot : slot < 19) :
    canonicalRootSlice base n maxDepth ⟨slot, by omega⟩ + n / answerScratchSliceCount maxDepth =
      canonicalRootSlice base n maxDepth ⟨slot + 1, by omega⟩ := by
  simpa only [canonicalRootSlice, answerProviderSlice, Nat.mul_zero, Nat.add_zero, Nat.add_assoc] using
    (answer_scratch_slice_extent base n (answerScratchSliceCount maxDepth) (16 + slot))

/-- The root frame is contained in the native scratch window. -/
theorem canonical_root_frame_end_le (base n maxDepth : ℕ) :
    canonicalRootSlice base n maxDepth 0 + canonicalRootSpan n maxDepth ≤ base + n := by
  let M := answerScratchSliceCount maxDepth
  let Q := n / M
  have hM : 36 ≤ M := by unfold M answerScratchSliceCount; omega
  have h := (Nat.mul_le_mul_right Q hM).trans (answer_scratch_slices_words_le n M)
  change base + 16 * Q + 20 * Q ≤ base + n
  omega

/-- Each root buffer gets its own canonical slice. The whole root allocation
bounds each individual footprint and is eventually smaller than one slice. -/
theorem canonical_root_selector_workspace (N cap base n maxDepth : ℕ)
    (hRoom : rootSelectorProductWords N cap ≤ n / answerScratchSliceCount maxDepth) :
    let A := canonicalRootSlice base n maxDepth
    RootSelectorProductWorkspace N cap (A 12) (A 13) (A 14) (A 15) (A 16)
      (n / answerScratchSliceCount maxDepth) (A 17) (A 18) ∧
      A 0 ≤ A 12 ∧ rootSelectorProductEnd N cap (A 18) ≤ A 0 + canonicalRootSpan n maxDepth := by
  let A := canonicalRootSlice base n maxDepth
  let Q := n / answerScratchSliceCount maxDepth
  change rootSelectorProductWords N cap ≤ Q at hRoom
  unfold rootSelectorProductWords at hRoom
  have hPair : A 12 + Q = A 13 := root_slice_next base n maxDepth 12 (by decide)
  have hRow : A 13 + Q = A 14 := root_slice_next base n maxDepth 13 (by decide)
  have hMeta : A 14 + Q = A 15 := root_slice_next base n maxDepth 14 (by decide)
  have hOne : A 15 + Q = A 16 := root_slice_next base n maxDepth 15 (by decide)
  have hScratch : A 16 + Q = A 17 := root_slice_next base n maxDepth 16 (by decide)
  have hDesc : A 17 + Q = A 18 := root_slice_next base n maxDepth 17 (by decide)
  have hRank : A 18 + Q = A 19 := root_slice_next base n maxDepth 18 (by decide)
  have hStart : A 0 ≤ A 12 := by
    change base + 16 * Q ≤ base + 28 * Q
    omega
  have hEnd : A 19 ≤ A 0 + canonicalRootSpan n maxDepth := by
    change base + 35 * Q ≤ base + 16 * Q + 20 * Q
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hScratch.le, ?_⟩, hStart, ?_⟩
  · change A 12 + 2 * N ≤ A 13
    omega
  · change A 13 + cap * (N + 1) ≤ A 14
    omega
  · change A 14 + 2 * (cap + 1) ≤ A 15
    omega
  · change A 15 + 1 ≤ A 16
    omega
  · change selectorProductScratchBound N cap ≤ Q
    omega
  · change A 17 + 7 * (cap + 1) ≤ A 18
    omega
  · change A 18 + selectorProductRankBound N cap (cap + 1) ≤ A 0 + canonicalRootSpan n maxDepth
    omega

/-- At sufficiently large database lengths all root work fits in the canonical
slices, uniformly over the runtime ancestor's selected coordinate. -/
theorem eventually_canonical_root_selector_room (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (cfg : Configuration jStar) (ht : 2 ≤ t) (maxDepth : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : 2 ≤ n) (_ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      rootSelectorProductWords (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) ≤
        n / answerScratchSliceCount maxDepth := by
  have hCount : 0 < answerScratchSliceCount maxDepth := by unfold answerScratchSliceCount; omega
  filter_upwards [eventually_root_selector_product_budget_le hcounts cfg ht (δ := 1 / 2) (by norm_num),
    eventually_answer_scratch_slice_room hCount] with n hWords hRoom hn hStage
  exact hRoom.2 _ (hWords hn hStage).1

/-- Install the exact 67-register inputs while preserving the forwarded header
and memory. The record and mask survive in the native ancestor slots. -/
theorem canonical_root_selector_setup_execBounded {W L header n j base maxDepth record mask : ℕ}
    {slots : CanonicalRootSelectorHeader header} {x : Data (67 + header)}
    (hx : CanonicalRootSelectorInput slots n j base maxDepth x)
    (hRecord : x.regs (recursiveSelectorRootSlots header).record = record)
    (hMask : x.regs (recursiveSelectorRootSlots header).mask = mask)
    (hRoom : rootSelectorProductWords (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) ≤
      n / answerScratchSliceCount maxDepth)
    (hCaps : Fits W ((firstTreeStage n + 1) ^ 2)) (hFit : Fits W (base + n)) :
    let A := canonicalRootSlice base n maxDepth
    ∃ y, ExecBounded W L (canonicalRootSelectorSetupCode slots) x y 23 ∧ y.mem = x.mem ∧
      (∀ i : Fin header, y.regs ((recursiveSelectorRootSlots header).global i) =
        x.regs ((recursiveSelectorRootSlots header).global i)) ∧
      RootSelectorProductInputs record mask (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n))
        (A 12) (A 13) (A 14) (A 15) (A 16) (A 17) (A 18) j (y.comap (recursiveSelectorRootBank header)) := by
  let A := canonicalRootSlice base n maxDepth
  let J := firstTreeStage n
  let N := lagrangeWidth J
  let cap := lagrangeQueryCap J
  let Q := n / answerScratchSliceCount maxDepth
  let bank := recursiveSelectorRootBank header
  have hRootFit := hFit.of_le (canonical_root_frame_end_le base n maxDepth)
  have hR : 2 * N ≤ Q := by
    change rootSelectorProductWords N cap ≤ Q at hRoom
    unfold rootSelectorProductWords at hRoom
    omega
  have hNpos : 0 < N := by
    have := Nat.one_le_two_pow (n := J)
    unfold N lagrangeWidth
    rw [pow_succ]
    omega
  have hQ : 0 < Q := by omega
  have hWidth : Fits W (2 ^ (J + 1)) := hRootFit.of_le (by
    have hEq : N + 1 = 2 ^ (J + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
    rw [← hEq]
    change N + 1 ≤ base + 16 * Q + 20 * Q
    omega)
  obtain ⟨u, hu, huJ, hu54, hu55, hu5, hu6, huMem, huRecord, huMask, huHeader⟩ :=
    root_load_header_exec (W := W) (L := L) hx
  have hNative : ∃ v, ExecBounded W L (.seq rootDimensionsCode rootSlicesCode) (u.comap bank) v 18 ∧
      v.mem = u.mem ∧ RootSelectorProductInputs record mask N cap
        (A 12) (A 13) (A 14) (A 15) (A 16) (A 17) (A 18) j v := by
    obtain ⟨z, hz, hz58, hz59, hzMem, hzFrame⟩ :=
      root_dimensions_exec (L := L) huJ hWidth hCaps
    obtain ⟨v, hv, hvSlots, hvMem, hvFrame⟩ :=
      root_slices_exec (W := W) (L := L) ((hzFrame 5 (by decide)).trans hu5)
        ((hzFrame 6 (by decide)).trans hu6) hQ hRootFit
    have hKeep (k : Fin 67) (hlo : 54 ≤ k.val) (hhi : k.val ≤ 57) :
        v.regs k = (u.comap bank).regs k :=
      (hvFrame k hlo (by omega)).trans (hzFrame k (Or.inr (Or.inr ⟨hlo, hhi⟩)))
    refine ⟨v, hz.seq hv, hvMem.trans hzMem, ?_⟩
    exact ⟨(hKeep 56 (by decide) (by decide)).trans (huRecord.trans hRecord),
      (hKeep 57 (by decide) (by decide)).trans (huMask.trans hMask),
      (hvFrame 58 (by decide) (by decide)).trans hz58,
      (hvFrame 59 (by decide) (by decide)).trans hz59,
      hvSlots 0, hvSlots 1, hvSlots 2, hvSlots 3, hvSlots 4, hvSlots 5, hvSlots 6,
      (hKeep 54 (by decide) (by decide)).trans hu54, (hKeep 55 (by decide) (by decide)).trans hu55⟩
  obtain ⟨y, hy, ⟨hyMem, hyInput⟩, hyFrame⟩ :=
    execBounded_rename_post (recursive_selector_root_bank_injective header) hNative
  refine ⟨y, hu.seq hy, hyMem.trans huMem, ?_, hyInput⟩
  intro i
  exact (hyFrame _ (fun k => (recursive_selector_root_global_disjoint header i k).symm)).trans (huHeader i)

/-- The root provider's public slots agree with the recursive placement. -/
def canonicalRootSelectorRegs (header : ℕ) : SelectorTableProviderRegs (67 + header) where
  record := (recursiveSelectorRootSlots header).record
  mask := (recursiveSelectorRootSlots header).mask
  row := (recursiveSelectorRootSlots header).row

/-- From the common ancestor header and the selected root record and mask, run
the exact root coefficient-row provider with the canonical stage frame. -/
theorem canonical_root_selector_table_provider {W L header n j base maxDepth : ℕ}
    (slots : CanonicalRootSelectorHeader header) (ready : Data (67 + header) → Prop)
    (hHeader : ∀ x, ready x → CanonicalRootSelectorInput slots n j base maxDepth x)
    (hReady : ∀ x y, ready x → FrameWords x y (canonicalRootSlice base n maxDepth 0)
      (canonicalRootSpan n maxDepth) →
      (∀ i : Fin header, y.regs ((recursiveSelectorRootSlots header).global i) =
        x.regs ((recursiveSelectorRootSlots header).global i)) → ready y)
    (hn : 2 ≤ n) (hj : j ≤ firstTreeStage n) (hW : logWidth 5 n ≤ W)
    (hRoom : rootSelectorProductWords (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) ≤
      n / answerScratchSliceCount maxDepth)
    (hFit : Fits W (base + n)) (hBound : base + n ≤ L) :
    ExactSelectorTableProvider (W := W) (L := L) (cost := canonicalRootSelectorTime n j)
      (base := canonicalRootSlice base n maxDepth 0) (span := canonicalRootSpan n maxDepth)
      (rootTask n) le_rfl 0 () (selectorOrdinal (Equiv.refl _) (lagrangeQueryCap (firstTreeStage n)))
      rootLetterCoord (canonicalRootSelectorRegs header) (canonicalRootSelectorCode slots) ready := by
  obtain ⟨hLayout, hWithin⟩ := canonical_root_selector_workspace _ _ base n maxDepth hRoom
  have hField := root_selector_product_field_fits hn hj hW
  have hWRecord : logWidth 2 n ≤ W := (logWidth_mono (by decide : 2 ≤ 5) le_rfl).trans hW
  have hStage : firstTreeStage n ≤ n := by
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact (Nat.log_le_self ..).trans (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le)
  have hCaps : Fits W ((firstTreeStage n + 1) ^ 2) := fits_of_lt_succ_pow hW <|
    (Nat.pow_le_pow_left (Nat.succ_le_succ hStage) 2).trans_lt
      (Nat.pow_lt_pow_right (by omega) (by decide : 2 < 5))
  have hEnd := canonical_root_frame_end_le base n maxDepth
  refine root_selector_table_provider (canonicalRootSelectorRegs header) (recursiveSelectorRootBank header)
    (recursive_selector_root_bank_injective header) rfl (canonicalRootSelectorSetupCode slots) ready
    hField hLayout hWithin (hFit.of_le hEnd) (hEnd.trans hBound) ?_ ?_
  · intro x u z hx hMask hRecord
    have hEncoding : entryMask u = recordPositionMask u :=
      (entry_mask_eq_finset_position_mask u).trans (finset_position_mask_eq_record_position_mask u)
    have hMask' := hMask.trans hEncoding
    obtain ⟨y, hy, hyMem, hyFrame, hyInput⟩ :=
      canonical_root_selector_setup_execBounded (L := L) (hHeader x hx) hRecord hMask' hRoom hCaps hFit
    obtain ⟨hRecordFit, hMaskFit⟩ := root_selector_product_words_fit hn hWRecord z u
    exact ⟨y, hy, hReady x y hx (fun addr _ => congrFun hyMem addr) hyFrame, hyMem, hRecordFit, hMaskFit, hyInput⟩
  · intro x y hx hyMem hyFrame
    exact hReady x y hx hyMem (fun i => hyFrame _ (fun k => (recursive_selector_root_global_disjoint header i k).symm))

end DesignPIR.Lib.TreeServers
