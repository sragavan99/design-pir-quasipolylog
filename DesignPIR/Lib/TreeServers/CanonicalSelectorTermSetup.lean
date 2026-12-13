import DesignPIR.Lib.TreeServers.AnswerScratchSlices
import DesignPIR.Lib.TreeServers.Binomial
import DesignPIR.Lib.TreeServers.NonrootEntryArgs
import DesignPIR.Lib.TreeServers.RecursiveSelectorBanks

/-! Install one nonroot provider's persistent term and entry evaluator inputs. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TreeClient

private theorem term_mask_length_one (N : ℕ) : maskLength N 1 = N + 1 := by
  cases N with
  | zero => simp [maskLength]
  | succ k => simp [maskLength, Finset.sum_range_succ, Nat.add_comm]

private theorem term_mask_length_mono (N : ℕ) {a cap : ℕ} (h : a ≤ cap) :
    maskLength N a ≤ maskLength N cap :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

private theorem term_prep_base_add {N j target : ℕ} (factors : List (SelectorFactor N j))
    {aCap aBase rankBase : ℕ} (hc : SelectorPrepCaps target aCap factors)
    (hNonempty : factors ≠ []) (hLinear : ∀ f ∈ factors, f.cap = 1) :
    (selectorPrepPlan target aCap aBase rankBase factors hc).base + maskLength N aCap =
      rankBase + (N + 2) * ∑ k ∈ range factors.length, maskLength N (aCap + k) := by
  induction factors generalizing aCap aBase rankBase with
  | nil => exact (hNonempty rfl).elim
  | cons f tail ih =>
    have hf := hLinear f (List.mem_cons_self ..)
    cases tail with
    | nil =>
      change rankBase + maskLength N aCap * maskLength N f.cap + maskLength N aCap = _
      simp only [hf, term_mask_length_one, List.length_cons, List.length_nil,
        Nat.zero_add, sum_range_one, Nat.add_zero]
      ring
    | cons g tail =>
      let rest := g :: tail
      let cCap := selectorPrepNextCap target aCap f.cap rest
      let outBase := rankBase + maskLength N aCap * maskLength N f.cap
      have hCap : cCap = aCap + 1 := by simp [cCap, rest, selectorPrepNextCap, hf]
      have hRest : ∀ q ∈ rest, q.cap = 1 := fun q hq => hLinear q (List.mem_cons_of_mem _ hq)
      change (selectorPrepPlan target cCap outBase (outBase + maskLength N cCap) rest hc.2).base +
        maskLength N aCap = _
      have hTail := ih (aCap := cCap) hc.2 (by simp) hRest (aBase := outBase)
        (rankBase := outBase + maskLength N cCap)
      change _ = rankBase + (N + 2) *
        (∑ k ∈ range (rest.length + 1), maskLength N (aCap + k))
      apply Nat.add_right_cancel (m := maskLength N cCap)
      rw [Nat.add_right_comm _ (maskLength N aCap), hTail, sum_range_succ']
      have hShift (k : ℕ) : aCap + (k + 1) = cCap + k := by omega
      simp only [hShift, Nat.add_zero, outBase, hf, term_mask_length_one]
      ring

/-- The returned row address is determined by capped dictionary lengths alone. -/
theorem selector_linear_term_call_base_eq {Y : Type} [DecidableEq Y] {N : ℕ}
    (j rowBase : ℕ) (workspace : SelectorLinearTermWorkspace) (coord : Y ≃ Fin N) :
    selectorLinearTermCallBase j rowBase workspace coord =
      workspace.rankBase + (N + 2) * (∑ k ∈ range (2 ^ j), maskLength N k) - 1 := by
  unfold selectorLinearTermCallBase
  dsimp only
  let factors := selectorLinearFactors rowBase coord
    (fun _ : Fin (2 ^ j) => (0 : (Y → F2) →ₗ[F2] StageField j))
  have hLength : factors.length = 2 ^ j := by simp [factors, selectorLinearFactors]
  have hNonempty : factors ≠ [] := by
    intro he
    rw [he, List.length_nil] at hLength
    exact (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0)) hLength.symm
  have hLinear : ∀ f ∈ factors, f.cap = 1 := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    rfl
  have h := term_prep_base_add factors
    (selectorLinearFactors_caps rowBase (2 ^ j) coord (fun _ => 0) le_rfl) hNonempty hLinear
    (aBase := workspace.one) (rankBase := workspace.rankBase)
  have hZero : maskLength N 0 = 1 := by simp [maskLength]
  simp only [hLength, Nat.zero_add, hZero] at h
  change (selectorPrepPlan (2 ^ j) 0 workspace.one workspace.rankBase factors _).base = _
  exact Nat.eq_sub_of_add_eq h

private abbrev termAddressChoose : Fin 8 → Fin 11 := Fin.castLE (by decide)

private def termAddressStep (cap : ℕ) : Code Basis.standard 11 :=
  .seq (.op (.const 1 cap)) <|
  .seq (chooseSumCode.rename termAddressChoose) (.op (.bin .add 8 8 2))

private def termAddressPrefix : ℕ → Code Basis.standard 11
  | 0 => .op (.const 8 0)
  | cap + 1 => .seq (termAddressPrefix cap) (termAddressStep cap)

private def termAddressFinish : Code Basis.standard 11 :=
  .seq (.op (.const 1 2)) <|
  .seq (.op (.bin .add 10 0 1)) <|
  .seq (.op (.bin .mul 10 10 8)) <|
  .seq (.op (.bin .add 10 9 10)) <|
  .seq (.op (.const 1 1)) (.op (.bin .sub 10 10 1))

/-- Read the ambient dimension and rank base at registers 0 and 9. Register 10
returns the address shared by every matching term. -/
def canonicalSelectorTermAddressCode (F : ℕ) : Code Basis.standard 11 :=
  .seq (termAddressPrefix F) termAddressFinish

/-- Cost of unrolling one capped binomial sum per factor. -/
def canonicalSelectorTermAddressTime (F : ℕ) : ℕ := 7 + F * (7 * F + 11)

private theorem term_address_step_exec {W L N cap p : ℕ} {x : Data 11}
    (hN : x.regs 0 = N) (hSum : x.regs 8 = p) (hCap : Fits W cap)
    (hNumerator : Fits W (maskLength N cap * (N + 1)))
    (hNext : Fits W (p + maskLength N cap)) :
    ∃ y, ExecBounded W L (termAddressStep cap) x y (7 * min N cap + 11) ∧
      y.regs 0 = N ∧ y.regs 8 = p + maskLength N cap ∧
      y.regs 9 = x.regs 9 ∧ y.mem = x.mem := by
  let a := x.set 1 cap
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 1 cap)) x a 1 :=
    ExecBounded.const hCap
  have haN : (a.comap termAddressChoose).regs 0 = N := by
    change a.regs 0 = N
    rw [Data.set_regs_of_ne (by decide), hN]
  have haCap : (a.comap termAddressChoose).regs 1 = cap := by
    change a.regs 1 = cap
    exact Data.set_regs_self ..
  obtain ⟨b, hb, ⟨hbValue, hbN, _, hbMem⟩, hbFrame⟩ := TreeMain.execBounded_rename_post
    (x := a) (L := L) (f := termAddressChoose) (Fin.castLE_injective _)
    (Q := fun y => y.regs 2 = maskLength N cap ∧ y.regs 0 = N ∧
      y.regs 1 = cap ∧ y.mem = a.mem) (by
        obtain ⟨u, hu, hValue, hN', hCap', hMem⟩ :=
          choose_sum_code_exec haN haCap hNumerator
        exact ⟨u, ExecBounded.of_execWithin_regOnly (by decide) hu, hValue, hN', hCap', hMem⟩)
  have hbSum : b.regs 8 = p :=
    (hbFrame 8 (by decide)).trans ((Data.set_regs_of_ne (by decide : (8 : Fin 11) ≠ 1) _).trans hSum)
  have hb2 : b.regs 2 = maskLength N cap := hbValue
  have hb9 : b.regs 9 = x.regs 9 :=
    (hbFrame 9 (by decide)).trans (Data.set_regs_of_ne (by decide) _)
  let y := b.set 8 (p + maskLength N cap)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.bin .add 8 8 2)) b y 1 := by
    have he : BinOp.add.eval (b.regs 8) (b.regs 2) = p + maskLength N cap := by
      simp only [BinOp.eval, hbSum, hb2]
    simpa only [he] using (ExecBounded.bin (L := L) (x := b) (f := .add)
      (d := 8) (i := 8) (j := 2) (he.symm ▸ hNext))
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), ?_, Data.set_regs_self .., ?_, hbMem⟩
  · exact (Data.set_regs_of_ne (by decide : (0 : Fin 11) ≠ 8) _).trans hbN
  · exact (Data.set_regs_of_ne (by decide : (9 : Fin 11) ≠ 8) _).trans hb9

private theorem term_address_prefix_exec {W L N F : ℕ} (k : ℕ) (hK : k ≤ F)
    {x : Data 11} (hN : x.regs 0 = N) (hF : Fits W F)
    (hNum : ∀ i < F, Fits W (maskLength N i * (N + 1)))
    (hSum : ∀ i ≤ F, Fits W (∑ a ∈ range i, maskLength N a)) :
    ∃ y, ExecBounded W L (termAddressPrefix k) x y (1 + k * (7 * F + 11)) ∧
      y.regs 0 = N ∧ y.regs 8 = (∑ i ∈ range k, maskLength N i) ∧
      y.regs 9 = x.regs 9 ∧ y.mem = x.mem := by
  induction k with
  | zero =>
    refine ⟨x.set 8 0, ?_, ?_, ?_, ?_, rfl⟩
    · simpa [termAddressPrefix] using
        (ExecBounded.const (B := Basis.standard) (L := L) (x := x) (d := 8) (fits_zero W))
    · exact (Data.set_regs_of_ne (by decide : (0 : Fin 11) ≠ 8) _).trans hN
    · simp
    · exact Data.set_regs_of_ne (by decide) _
  | succ k ih =>
    have hk : k < F := Nat.lt_of_succ_le hK
    obtain ⟨a, ha, haN, haSum, haRank, haMem⟩ := ih hk.le
    have hNext := hSum (k + 1) hK
    rw [sum_range_succ] at hNext
    obtain ⟨y, hy, hyN, hySum, hyRank, hyMem⟩ :=
      term_address_step_exec haN haSum (hF.of_le hk.le) (hNum k hk) hNext
    refine ⟨y, (ha.seq hy).mono ?_, hyN, ?_, hyRank.trans haRank, hyMem.trans haMem⟩
    · rw [Nat.add_mul, one_mul]
      have hl := Nat.mul_le_mul_left 7 (min_le_right N k |>.trans hk.le)
      omega
    · simpa only [sum_range_succ] using hySum

private theorem term_address_finish_exec {W L N p rank : ℕ} {x : Data 11}
    (hN : x.regs 0 = N) (hSum : x.regs 8 = p) (hRank : x.regs 9 = rank)
    (hP : 0 < p) (hFit : Fits W (rank + (N + 2) * p)) :
    ∃ y, ExecBounded W L termAddressFinish x y 6 ∧
      y.regs 10 = rank + (N + 2) * p - 1 ∧ y.mem = x.mem := by
  have hMul : Fits W ((N + 2) * p) := hFit.of_le (Nat.le_add_left ..)
  have hAdd : Fits W (N + 2) := hMul.of_le (Nat.le_mul_of_pos_right _ hP)
  have hTwo : Fits W 2 := hAdd.of_le (by omega)
  have hOne : Fits W 1 := hTwo.of_le (by decide)
  have hSub : Fits W (rank + (N + 2) * p - 1) := hFit.of_le (Nat.sub_le ..)
  obtain ⟨y, hy, hValue, hMem⟩ : ∃ y, ExecWithin W termAddressFinish x y 6 ∧
      y.regs 10 = rank + (N + 2) * p - 1 ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold termAddressFinish
    wram_exec [hN, hSum, hRank, hTwo, hOne, hAdd, hMul, hFit, hSub]
    wram_simp [hN, hSum, hRank]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hValue, hMem⟩

private theorem term_address_sum_bound (N F k : ℕ) (hk : k ≤ F) :
    (∑ a ∈ range k, maskLength N a) ≤ F * maskLength N F := by
  calc
    _ ≤ ∑ _ ∈ range k, maskLength N F :=
      sum_le_sum (fun a ha => term_mask_length_mono N ((mem_range.1 ha).le.trans hk))
    _ = k * maskLength N F := by simp
    _ ≤ F * maskLength N F := Nat.mul_le_mul_right _ hk

/-- The allocation's rank endpoint bounds every numerator, sum, and address in
the matching-term address calculation. -/
theorem canonical_selector_term_address_execBounded {W L N F rank : ℕ} {x : Data 11}
    (hF : 0 < F) (hN : x.regs 0 = N) (hRank : x.regs 9 = rank)
    (hFit : Fits W (rank + selectorProductRankBound N F F)) :
    ∃ y, ExecBounded W L (canonicalSelectorTermAddressCode F) x y
        (canonicalSelectorTermAddressTime F) ∧
      y.regs 10 = rank + (N + 2) * (∑ k ∈ range F, maskLength N k) - 1 ∧ y.mem = x.mem := by
  let M := maskLength N F
  have hM : N + 1 ≤ M := by
    rw [← term_mask_length_one]
    exact term_mask_length_mono N hF
  have hMpos : 0 < M := by omega
  have hM2 : M ≤ M ^ 2 + M := Nat.le_add_left ..
  have hRankBound : Fits W (selectorProductRankBound N F F) := hFit.of_le (Nat.le_add_left ..)
  have hFitF : Fits W F := hRankBound.of_le (Nat.le_mul_of_pos_right _ (by
    change 0 < M ^ 2 + M
    omega))
  have hNum (i : ℕ) (hi : i < F) : Fits W (maskLength N i * (N + 1)) := by
    apply hRankBound.of_le
    change _ ≤ F * (M ^ 2 + M)
    exact (Nat.mul_le_mul (term_mask_length_mono N hi.le) hM).trans
      ((by rw [pow_two]; omega : M * M ≤ M ^ 2 + M).trans (Nat.le_mul_of_pos_left _ hF))
  have hSum (i : ℕ) (hi : i ≤ F) : Fits W (∑ a ∈ range i, maskLength N a) :=
    hRankBound.of_le ((term_address_sum_bound N F i hi).trans (Nat.mul_le_mul_left F hM2))
  obtain ⟨a, ha, haN, haSum, haRank, haMem⟩ := term_address_prefix_exec F le_rfl hN hFitF hNum hSum
  have hp : 0 < ∑ k ∈ range F, maskLength N k := by
    have hp' := single_le_sum (f := maskLength N) (s := range F) (fun _ _ => Nat.zero_le _)
      (a := 0) (mem_range.mpr hF)
    exact (show 1 ≤ _ from by simpa [maskLength] using hp')
  have hFinish : Fits W (rank + (N + 2) * ∑ k ∈ range F, maskLength N k) := by
    apply hFit.of_le
    apply Nat.add_le_add_left
    change _ ≤ F * (M ^ 2 + M)
    calc
      _ ≤ (M + 1) * (F * M) := Nat.mul_le_mul (Nat.succ_le_succ hM) (term_address_sum_bound N F F le_rfl)
      _ = _ := by ring
  obtain ⟨y, hy, hyResult, hyMem⟩ := term_address_finish_exec haN haSum (haRank.trans hRank) hp hFinish
  exact ⟨y, (ha.seq hy).mono (by unfold canonicalSelectorTermAddressTime; omega), hyResult, hyMem.trans haMem⟩


/-- Address of a provider-local slice using the runtime scratch stride. -/
def canonicalSelectorSlice (base stride level : ℕ) (slot : Fin 20) : ℕ :=
  base + answerProviderSlice level slot * stride

/-- The bounded stack allocation for the actual parent path. -/
def canonicalSelectorStackWords (j depth : ℕ) : ℕ := depth * (2 * j + depth + 1) + 1

theorem canonical_selector_stack_words_eq (j depth : ℕ) :
    canonicalSelectorStackWords j depth = 2 * (depth + loweringCount j depth) + 1 := by
  induction depth with
  | zero => simp [canonicalSelectorStackWords, loweringCount]
  | succ d ih =>
    rw [loweringCount]
    unfold canonicalSelectorStackWords at ih ⊢
    nlinarith

/-- Entry workspace with the descriptor and frame lengths for the runtime path. -/
def canonicalSelectorEntryWorkspace (base stride level j depth : ℕ) : SelectorUnitEntryWorkspace :=
  SelectorUnitEntryWorkspace.forPath (j + depth) j (canonicalSelectorSlice base stride level 0)
    (canonicalSelectorSlice base stride level 1) (canonicalSelectorSlice base stride level 2) stride

/-- The term writer's factor regions. Its input masks start at provider slice 11. -/
def canonicalSelectorFactorRegions (base stride level : ℕ) : SelectorFactorRegions :=
  ⟨canonicalSelectorSlice base stride level 11, canonicalSelectorSlice base stride level 4,
    canonicalSelectorSlice base stride level 5, base + 16 * stride, (20 * level + 4) * stride⟩

/-- The product preparation's persistent workspace occupies provider slices 6–9. -/
def canonicalSelectorTermWorkspace (base stride level : ℕ) : SelectorLinearTermWorkspace :=
  ⟨canonicalSelectorSlice base stride level 7, stride, canonicalSelectorSlice base stride level 8,
    canonicalSelectorSlice base stride level 6, canonicalSelectorSlice base stride level 9⟩

private def termSliceCode (level : ℕ) (slot : Fin 20) (dst : Fin 30) : Code Basis.standard 30 :=
  .seq (.op (.const 19 (answerProviderSlice level slot))) <|
  .seq (.op (.bin .mul 19 19 15)) (.op (.bin .add dst 14 19))

private noncomputable def termSliceSetupCode (level j : ℕ) : Code Basis.standard 30 :=
  .seq (termSliceCode level 0 10) <|
  .seq (termSliceCode level 1 11) <|
  .seq (termSliceCode level 2 12) <|
  .seq (termSliceCode level 3 13) <|
  .seq (termSliceCode level 4 1) <|
  .seq (termSliceCode level 5 2) <|
  .seq (termSliceCode level 6 6) <|
  .seq (termSliceCode level 7 4) <|
  .seq (termSliceCode level 8 5) <|
  .seq (termSliceCode level 9 7) <|
  .seq (.op (.const 0 (2 ^ j))) <|
  .seq (.op (.copy 3 16)) <|
  .seq (.op (.const 8 (stageModulus j))) <|
  .seq (.op (.const 9 (stageFieldDegree j))) <|
  .seq (.op (.const 19 (2 * j + 1))) <|
  .seq (.op (.bin .add 18 17 19)) <|
  .seq (.op (.bin .mul 18 17 18)) <|
  .seq (.op (.const 19 1)) (.op (.bin .add 18 18 19))

/-- Persistent native term inputs in ABI order. -/
noncomputable def canonicalSelectorTermInputValues (base stride level j N : ℕ) : Fin 10 → ℕ :=
  let ws := canonicalSelectorTermWorkspace base stride level
  let regions := canonicalSelectorFactorRegions base stride level
  ![2 ^ j, regions.rows, regions.descriptors, N, ws.scratch, ws.descriptors, ws.one, ws.rankBase,
    stageModulus j, stageFieldDegree j]

private def termLocalInput (i : Fin 10) : Fin 30 := i.castLE (by decide)

private theorem term_slice_setup_exec {W L base stride level j N depth : ℕ} {x : Data 30}
    (hBase : x.regs 14 = base) (hStride : x.regs 15 = stride)
    (hN : x.regs 16 = N) (hDepth : x.regs 17 = depth)
    (hIndex : Fits W (answerProviderSlice level 9))
    (hEnd : Fits W (canonicalSelectorSlice base stride level 9))
    (hCount : Fits W (2 ^ j)) (hMod : Fits W (stageModulus j))
    (hDegree : Fits W (stageFieldDegree j)) (hW : 0 < W)
    (hDepthAdd : Fits W (depth + (2 * j + 1)))
    (hStack : Fits W (canonicalSelectorStackWords j depth)) :
    ∃ y, ExecBounded W L (termSliceSetupCode level j) x y 39 ∧
      (∀ i, y.regs (termLocalInput i) = canonicalSelectorTermInputValues base stride level j N i) ∧
      y.regs 10 = canonicalSelectorSlice base stride level 0 ∧
      y.regs 11 = canonicalSelectorSlice base stride level 1 ∧
      y.regs 12 = canonicalSelectorSlice base stride level 2 ∧
      y.regs 13 = canonicalSelectorSlice base stride level 3 ∧
      y.regs 18 = canonicalSelectorStackWords j depth ∧ y.regs 19 = 1 ∧ y.mem = x.mem := by
  have hIdx (i : Fin 20) (hi : i.val ≤ 9) : Fits W (answerProviderSlice level i) :=
    hIndex.of_le (by unfold answerProviderSlice; omega)
  have hValue (i : Fin 20) (hi : i.val ≤ 9) : Fits W (canonicalSelectorSlice base stride level i) :=
    hEnd.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right stride (by unfold answerProviderSlice; omega)) _)
  have hMul (i : Fin 20) (hi : i.val ≤ 9) : Fits W (answerProviderSlice level i * stride) :=
    (hValue i hi).of_le (Nat.le_add_left ..)
  have hAdd : Fits W (2 * j + 1) := hDepthAdd.of_le (Nat.le_add_left ..)
  have hProduct : Fits W (depth * (depth + (2 * j + 1))) := hStack.of_le (by
    unfold canonicalSelectorStackWords
    rw [show depth + (2 * j + 1) = 2 * j + depth + 1 by omega]
    omega)
  have hStack' : Fits W (depth * (depth + (2 * j + 1)) + 1) := by
    unfold canonicalSelectorStackWords at hStack
    rwa [show depth + (2 * j + 1) = 2 * j + depth + 1 by omega]
  have hOne : Fits W 1 := fits_one hW.ne'
  have hAddr (i : Fin 20) (hi : i.val ≤ 9) : Fits W (base + answerProviderSlice level i * stride) :=
    hValue i hi
  obtain ⟨y, hy, hyPost⟩ : ∃ y, ExecWithin W (termSliceSetupCode level j) x y 39 ∧
      (∀ i, y.regs (termLocalInput i) = canonicalSelectorTermInputValues base stride level j N i) ∧
      y.regs 10 = canonicalSelectorSlice base stride level 0 ∧
      y.regs 11 = canonicalSelectorSlice base stride level 1 ∧
      y.regs 12 = canonicalSelectorSlice base stride level 2 ∧
      y.regs 13 = canonicalSelectorSlice base stride level 3 ∧
      y.regs 18 = canonicalSelectorStackWords j depth ∧ y.regs 19 = 1 ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold termSliceSetupCode termSliceCode
    wram_exec [hBase, hStride, hN, hDepth, hCount, hMod, hDegree, hAdd, hDepthAdd, hProduct, hOne, hStack',
      hIdx 0 (by decide), hIdx 1 (by decide), hIdx 2 (by decide), hIdx 3 (by decide), hIdx 4 (by decide), hIdx 5 (by decide), hIdx 6 (by decide), hIdx 7 (by decide), hIdx 8 (by decide), hIdx 9 (by decide),
      hMul 0 (by decide), hMul 1 (by decide), hMul 2 (by decide), hMul 3 (by decide), hMul 4 (by decide), hMul 5 (by decide), hMul 6 (by decide), hMul 7 (by decide), hMul 8 (by decide), hMul 9 (by decide),
      hAddr 0 (by decide), hAddr 1 (by decide), hAddr 2 (by decide), hAddr 3 (by decide), hAddr 4 (by decide), hAddr 5 (by decide), hAddr 6 (by decide), hAddr 7 (by decide), hAddr 8 (by decide), hAddr 9 (by decide)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i
      fin_cases i <;> wram_simp [hN, termLocalInput, canonicalSelectorTermInputValues, canonicalSelectorTermWorkspace,
        canonicalSelectorFactorRegions, canonicalSelectorSlice, hBase, hStride] <;> rfl
    all_goals
      wram_simp [canonicalSelectorSlice, canonicalSelectorStackWords, hBase, hStride, hDepth]
    ring
  have hLocal : IsRegOnlyCode (termSliceSetupCode level j) := by
    unfold termSliceSetupCode termSliceCode
    repeat constructor
  exact ⟨y, ExecBounded.of_execWithin_regOnly hLocal hy, hyPost⟩


private def termAddressBank (i : Fin 11) : Fin 30 := ⟨19 + i.val, by omega⟩
private def termClearBank : Fin 6 → Fin 30 := ![13, 18, 20, 21, 22, 23]

private def termLoadAddressCode : Code Basis.standard 30 :=
  .seq (.op (.copy (termAddressBank 0) 3)) (.op (.copy (termAddressBank 9) 7))

private noncomputable def termKernelCode (level j : ℕ) : Code Basis.standard 30 :=
  .seq (termSliceSetupCode level j) <|
  .seq (.op (.store 6 19)) <|
  .seq (nonrootEntryStackClearCode.rename termClearBank) <|
  .seq termLoadAddressCode <|
  .seq ((canonicalSelectorTermAddressCode (2 ^ j)).rename termAddressBank)
    (.op (.const 19 0))

private theorem term_stack_before_identity (base stride level j depth : ℕ)
    (hStackRoom : canonicalSelectorStackWords j depth ≤ stride) :
    canonicalSelectorSlice base stride level 3 + canonicalSelectorStackWords j depth ≤
      (canonicalSelectorTermWorkspace base stride level).one := by
  calc
    _ ≤ canonicalSelectorSlice base stride level 3 + stride := Nat.add_le_add_left hStackRoom _
    _ = canonicalSelectorSlice base stride level 4 := by
      simp [canonicalSelectorSlice, answerProviderSlice]
      ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right stride (by simp [answerProviderSlice])) _

private theorem term_kernel_exec {W L base stride level j N depth : ℕ} {x : Data 30}
    (hBase : x.regs 14 = base) (hStride : x.regs 15 = stride)
    (hN : x.regs 16 = N) (hDepth : x.regs 17 = depth)
    (hIndex : Fits W (answerProviderSlice level 9))
    (hMod : Fits W (stageModulus j)) (hDegree : Fits W (stageFieldDegree j)) (hW : 0 < W)
    (hDepthAdd : Fits W (depth + (2 * j + 1)))
    (hStackRoom : canonicalSelectorStackWords j depth ≤ stride)
    (hRankFit : Fits W ((canonicalSelectorTermWorkspace base stride level).rankBase +
      selectorProductRankBound N (2 ^ j) (2 ^ j)))
    (hOneBound : (canonicalSelectorTermWorkspace base stride level).one < L) :
    let ws := canonicalSelectorTermWorkspace base stride level
    let stack := canonicalSelectorSlice base stride level 3
    let words := canonicalSelectorStackWords j depth
    ∃ y, ExecBounded W L (termKernelCode level j) x y
        (49 + 4 * words + canonicalSelectorTermAddressTime (2 ^ j)) ∧
      (∀ i, y.regs (termLocalInput i) = canonicalSelectorTermInputValues base stride level j N i) ∧
      y.regs 10 = canonicalSelectorSlice base stride level 0 ∧
      y.regs 11 = canonicalSelectorSlice base stride level 1 ∧
      y.regs 12 = canonicalSelectorSlice base stride level 2 ∧
      y.regs 13 = stack ∧ y.regs 19 = 0 ∧
      y.regs (termAddressBank 10) = ws.rankBase + (N + 2) * (∑ k ∈ range (2 ^ j), maskLength N k) - 1 ∧
      y.mem ws.one = stageWord j 1 ∧
      (∀ k < words, y.mem (stack + k) = 0) ∧
      (∀ k < words, Fits W (y.mem (stack + k))) ∧
      (∀ a, a ≠ ws.one → OutsideWords stack words a → y.mem a = x.mem a) := by
  dsimp only
  let ws := canonicalSelectorTermWorkspace base stride level
  let stack := canonicalSelectorSlice base stride level 3
  let words := canonicalSelectorStackWords j depth
  let F := 2 ^ j
  have hF : 0 < F := by positivity
  have hFFit : Fits W F := hRankFit.of_le (by
    have hM : 0 < maskLength N F := by
      have hMono := term_mask_length_mono N hF
      rw [term_mask_length_one] at hMono
      omega
    unfold selectorProductRankBound
    exact (Nat.le_mul_of_pos_right F (by omega : 0 < maskLength N F ^ 2 + maskLength N F)).trans
      (Nat.le_add_left ..))
  have hStackOne : stack + words ≤ ws.one := term_stack_before_identity base stride level j depth hStackRoom
  have hOneRank : ws.one ≤ ws.rankBase := Nat.add_le_add_left
    (Nat.mul_le_mul_right stride (by simp [answerProviderSlice])) _
  have hStackFit : Fits W (stack + words) :=
    hRankFit.of_le (hStackOne.trans (hOneRank.trans (Nat.le_add_right ..)))
  obtain ⟨a, ha, haInput, ha10, ha11, ha12, ha13, haWords, haOne, haMem⟩ :=
    term_slice_setup_exec hBase hStride hN hDepth hIndex
      (hRankFit.of_le (Nat.le_add_right ..)) hFFit hMod hDegree hW hDepthAdd
      (hStackFit.of_le (Nat.le_add_left ..))
  have hOnePtr : a.regs 6 = ws.one := haInput 6
  let b := a.write ws.one 1
  have hb : ExecBounded (B := Basis.standard) W L (.op (.store 6 19)) a b 1 := by
    simpa only [hOnePtr, haOne] using (ExecBounded.store (B := Basis.standard) (w := W) (x := a)
      (a := 6) (s := 19) (hOnePtr.symm ▸ hOneBound))
  obtain ⟨c, hc, hcZero, hcFit, hcMem, hcStack, _, hcFrame⟩ :=
    nonroot_entry_stack_clear_execBounded (x := b) termClearBank (by decide) hW
      (show b.regs (termClearBank 0) = stack from ha13)
      (show b.regs (termClearBank 1) = words from haWords)
      hStackFit (hStackOne.trans hOneBound.le)
  have hcInput (i : Fin 10) : c.regs (termLocalInput i) = canonicalSelectorTermInputValues base stride level j N i := by
    exact (hcFrame _ (by
      intro k
      fin_cases k <;> intro he <;>
        have hv := congrArg Fin.val he <;> simp [termClearBank, termLocalInput] at hv <;> omega)).trans (haInput i)
  have hc10 := (hcFrame 10 (by decide)).trans ha10
  have hc11 := (hcFrame 11 (by decide)).trans ha11
  have hc12 := (hcFrame 12 (by decide)).trans ha12
  have hc13 : c.regs 13 = stack := hcStack.trans ha13
  let d := c.set (termAddressBank 0) (c.regs 3)
  let e := d.set (termAddressBank 9) (d.regs 7)
  have hd : ExecBounded (B := Basis.standard) W L
      (.op (.copy (termAddressBank 0) 3)) c d 1 := ExecBounded.copy
  have he : ExecBounded (B := Basis.standard) W L
      (.op (.copy (termAddressBank 9) 7)) d e 1 := ExecBounded.copy
  have heN : e.regs (termAddressBank 0) = N := by
    exact (Data.set_regs_of_ne (by decide) _).trans
      ((Data.set_regs_self ..).trans (hcInput 3))
  have heRank : e.regs (termAddressBank 9) = ws.rankBase := by
    exact (Data.set_regs_self ..).trans
      ((Data.set_regs_of_ne (by decide : (7 : Fin 30) ≠ termAddressBank 0) _).trans (hcInput 7))
  have hAddressBank : termAddressBank.Injective := by
    intro i k eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  obtain ⟨f, hf, ⟨hfAddr, hfMem⟩, hfFrame⟩ :=
    TreeMain.execBounded_rename_post (x := e) hAddressBank
      (canonical_selector_term_address_execBounded hF heN heRank hRankFit)
  have hfKeep (i : Fin 30) (hi : i.val < 19) : f.regs i = c.regs i := by
    have hSep : ∀ k, termAddressBank k ≠ i := by
      intro k eq
      have hv : 19 + k.val = i.val := congrArg Fin.val eq
      omega
    exact (hfFrame i hSep).trans ((Data.set_regs_of_ne (hSep 9).symm _).trans
      (Data.set_regs_of_ne (hSep 0).symm _))
  let y := f.set 19 0
  have hy : ExecBounded (B := Basis.standard) W L (.op (.const 19 0)) f y 1 :=
    ExecBounded.const (fits_zero W)
  have hyKeep (i : Fin 30) (hi : i.val < 19) : y.regs i = c.regs i :=
    (Data.set_regs_of_ne (fun eq => by have := congrArg Fin.val eq; omega) _).trans (hfKeep i hi)
  have hyMem : y.mem = c.mem := hfMem
  refine ⟨y, (ha.seq (hb.seq (hc.seq ((hd.seq he).seq (hf.seq hy))))).mono (by change _ ≤ 49 + 4 * words + canonicalSelectorTermAddressTime F; omega),
    fun i => (hyKeep _ (i.isLt.trans (by decide))).trans (hcInput i),
    (hyKeep 10 (by decide)).trans hc10, (hyKeep 11 (by decide)).trans hc11,
    (hyKeep 12 (by decide)).trans hc12, (hyKeep 13 (by decide)).trans hc13,
    Data.set_regs_self .., (Data.set_regs_of_ne (by decide) _).trans hfAddr, ?_, ?_, ?_, ?_⟩
  · rw [hyMem, hcMem _ (Or.inr hStackOne), stage_word_one]
    simp [b, Data.write]
  · simpa only [hyMem] using hcZero
  · simpa only [hyMem] using hcFit
  · intro addr hAddr hStack
    rw [hyMem, hcMem _ hStack]
    change (Function.update a.mem ws.one 1) addr = x.mem addr
    rw [Function.update_of_ne hAddr]
    exact congrFun haMem addr


private def termSetupLocalIndex (r : ℕ) (i : Fin 30) : Fin (r + 82) :=
  if hi : i.val < 10 then selectorTermSetupInputBank r ⟨i.val, hi⟩
  else selectorTermSetupCoreBank r (selectorTermProductBank r ⟨i.val - 10, by omega⟩)

private theorem term_setup_local_index_val (r : ℕ) (i : Fin 30) :
    (termSetupLocalIndex r i).val = if i.val < 10 then i.val + (r + 72) else i.val - 10 + (r + 16) := by
  unfold termSetupLocalIndex
  split <;> rfl

/-- The installer writes the ten term inputs and borrows twenty registers from
the product bank. The mounted factor may belong to a larger row provider. -/
def canonicalSelectorTermSetupBank {parent s : ℕ} (banks : RecursiveSelectorFactorBanks parent)
    (mount : Fin banks.size → Fin s) (i : Fin 30) : Fin s :=
  mount (banks.term (termSetupLocalIndex (banks.oracle.size + 82) i))

private theorem term_setup_bank_inj {parent s : ℕ} {banks : RecursiveSelectorFactorBanks parent}
    {mount : Fin banks.size → Fin s} (hMount : mount.Injective) (hTerm : banks.term.Injective) :
    (canonicalSelectorTermSetupBank banks mount).Injective := by
  intro i k he
  have hv := congrArg Fin.val (hTerm (hMount he))
  rw [term_setup_local_index_val, term_setup_local_index_val] at hv
  split at hv <;> split at hv <;> exact Fin.ext (by omega)

private theorem term_setup_input_eq {parent s : ℕ} (banks : RecursiveSelectorFactorBanks parent)
    (mount : Fin banks.size → Fin s) (i : Fin 10) :
    canonicalSelectorTermSetupBank banks mount (termLocalInput i) =
      mount (banks.term (selectorTermSetupInputBank (banks.oracle.size + 82) i)) := by
  simp [canonicalSelectorTermSetupBank, termSetupLocalIndex, termLocalInput]

private theorem term_setup_bank_outside_unit {parent s : ℕ} {banks : RecursiveSelectorFactorBanks parent}
    {mount : Fin banks.size → Fin s} (hMount : mount.Injective) (hTerm : banks.term.Injective)
    (i : Fin 30) (k : Fin (banks.oracle.size + 82)) :
    canonicalSelectorTermSetupBank banks mount i ≠ mount (recursiveSelectorUnitBank banks k) := by
  intro he
  have hv := congrArg Fin.val (hTerm (hMount he))
  change (termSetupLocalIndex (banks.oracle.size + 82) i).val = k.val + 5 + 11 at hv
  rw [term_setup_local_index_val] at hv
  split at hv <;> omega

private def termSetupLoad (i : Fin 4) : Fin 30 := ⟨14 + i.val, by omega⟩

private def termSetupEntrySource {s : ℕ} (bank : Fin 30 → Fin s) (src : Fin 6 → Fin s) : Fin 7 → Fin s :=
  ![bank 19, src 4, src 5, bank 10, bank 11, bank 12, bank 13]

/-- Registers touched by the setup in addition to its local term bank and writer
destination. The genuine factor copies the selected ordinal after this setup. -/
def CanonicalSelectorEntryOutside {r s : ℕ} (unit : Fin (r + 82) → Fin s) (i : Fin s) : Prop :=
  i ≠ unit (selectorUnitGeneratorBank r EntryGeneratorRegs.bottom) ∧
  i ≠ unit (selectorUnitGeneratorBank r EntryGeneratorRegs.top) ∧
  ∀ k, i ≠ unit (nonrootEntryCopyDest r k)

/-- Read the scratch base, slice stride, ambient dimension, parent path depth,
preorder pointer and modulus table pointer in that order. -/
noncomputable def canonicalSelectorTermSetupCode {parent s : ℕ} (level j : ℕ)
    (banks : RecursiveSelectorFactorBanks parent) (mount : Fin banks.size → Fin s)
    (src : Fin 6 → Fin s) : Code Basis.standard s :=
  let bank := canonicalSelectorTermSetupBank banks mount
  .seq (copyBank (fun i : Fin 4 => src (i.castLE (by decide))) (bank ∘ termSetupLoad) (bank 19)) <|
  .seq ((termKernelCode level j).rename bank) <|
  .seq (nonrootEntryArgsCode (mount ∘ recursiveSelectorUnitBank banks) (src 3)
    (termSetupEntrySource bank src) j)
    (.op (.copy (mount (banks.writer 3)) (bank (termAddressBank 10))))

def canonicalSelectorTermSetupTime (j depth : ℕ) : ℕ :=
  65 + 4 * canonicalSelectorStackWords j depth + canonicalSelectorTermAddressTime (2 ^ j)

/-- The persistent register and heap state prepared for all genuine factors
of this provider call. The seven nested oracle header words are framed. -/
structure CanonicalSelectorTermSetupAt {parent s : ℕ}
    (banks : RecursiveSelectorFactorBanks parent) (mount : Fin banks.size → Fin s)
    (W level j N base stride depth preorder modulus : ℕ) (x y : Data s) : Prop where
  inputs : ∀ i, y.regs (mount (banks.term (selectorTermSetupInputBank (banks.oracle.size + 82) i))) =
    canonicalSelectorTermInputValues base stride level j N i
  entry : NonrootEntryArgsAt (mount ∘ recursiveSelectorUnitBank banks) j depth 0 preorder modulus
    (canonicalSelectorEntryWorkspace base stride level j depth) (canonicalSelectorSlice base stride level 3) y
  writer : ∀ {Y : Type} [DecidableEq Y] (coord : Y ≃ Fin N),
    y.regs (mount (banks.writer 3)) =
      selectorLinearTermCallBase j (canonicalSelectorFactorRegions base stride level).rows
        (canonicalSelectorTermWorkspace base stride level) coord
  identity : y.mem (canonicalSelectorTermWorkspace base stride level).one = stageWord j 1
  stack_zero : ∀ k < canonicalSelectorStackWords j depth,
    y.mem (canonicalSelectorSlice base stride level 3 + k) = 0
  stack_fit : ∀ k < canonicalSelectorStackWords j depth,
    Fits W (y.mem (canonicalSelectorSlice base stride level 3 + k))
  heap_frame : ∀ a, a ≠ (canonicalSelectorTermWorkspace base stride level).one →
    OutsideWords (canonicalSelectorSlice base stride level 3) (canonicalSelectorStackWords j depth) a →
      y.mem a = x.mem a
  oracle : ∀ i, y.regs (mount (banks.oracleRegister i)) = x.regs (mount (banks.oracleRegister i))
  reg_frame : ∀ i, (∀ k, canonicalSelectorTermSetupBank banks mount k ≠ i) →
    CanonicalSelectorEntryOutside (mount ∘ recursiveSelectorUnitBank banks) i →
    i ≠ mount (banks.writer 3) → y.regs i = x.regs i

/-- The runtime slice and path inputs install the exact term product address.
The identity and the fitted interpreter stack are the only heap writes. -/
theorem canonical_selector_term_setup_execBounded {parent s W L level j N base stride depth preorder modulus : ℕ}
    {banks : RecursiveSelectorFactorBanks parent} {mount : Fin banks.size → Fin s} {x : Data s}
    (hMount : mount.Injective) (placement : RecursiveSelectorFactorPlacement banks)
    (src : Fin 6 → Fin s)
    (hSource : ∀ i, x.regs (src i) = (![base, stride, N, depth, preorder, modulus] : Fin 6 → ℕ) i)
    (hSourceBank : ∀ i k, src i ≠ canonicalSelectorTermSetupBank banks mount k)
    (hSourceEntry : ∀ i, CanonicalSelectorEntryOutside (mount ∘ recursiveSelectorUnitBank banks) (src i))
    (hIndex : Fits W (answerProviderSlice level 9))
    (hMod : Fits W (stageModulus j)) (hDegree : Fits W (stageFieldDegree j)) (hW : 0 < W)
    (hDepthAdd : Fits W (depth + (2 * j + 1)))
    (hStackRoom : canonicalSelectorStackWords j depth ≤ stride)
    (hRankFit : Fits W ((canonicalSelectorTermWorkspace base stride level).rankBase +
      selectorProductRankBound N (2 ^ j) (2 ^ j)))
    (hOneBound : (canonicalSelectorTermWorkspace base stride level).one < L) :
    ∃ y, ExecBounded W L (canonicalSelectorTermSetupCode level j banks mount src) x y
        (canonicalSelectorTermSetupTime j depth) ∧
      CanonicalSelectorTermSetupAt banks mount W level j N base stride depth preorder modulus x y := by
  let bank := canonicalSelectorTermSetupBank banks mount
  let unit := mount ∘ recursiveSelectorUnitBank banks
  let dest := mount (banks.writer 3)
  let ws := canonicalSelectorEntryWorkspace base stride level j depth
  let stack := canonicalSelectorSlice base stride level 3
  have hBank := term_setup_bank_inj hMount placement.term
  have hBankUnit := term_setup_bank_outside_unit hMount placement.term
  have hBankWriter (k : Fin 30) : bank k ≠ dest := fun he =>
    placement.writer_term 3 _ (hMount he.symm)
  have hUnitWriter (k : Fin (banks.oracle.size + 82)) : unit k ≠ dest :=
    fun he => placement.writer_term 3 _ (hMount he.symm)
  have hUnitInj : unit.Injective := by
    intro i k he
    have hv := congrArg Fin.val (placement.term (hMount he))
    change i.val + 5 + 11 = k.val + 5 + 11 at hv
    exact Fin.ext (by omega)
  have hBaseLoad : termSetupLoad.Injective := by
    intro i k he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (fun i : Fin 4 => src (i.castLE (by decide))) (bank ∘ termSetupLoad) (bank 19)
    (hBank.comp hBaseLoad) (fun i k => hSourceBank _ _) W L x
  have haBase : a.regs (bank 14) = base := (haCopy 0).trans (hSource 0)
  have haStride : a.regs (bank 15) = stride := (haCopy 1).trans (hSource 1)
  have haN : a.regs (bank 16) = N := (haCopy 2).trans (hSource 2)
  have haDepth : a.regs (bank 17) = depth := (haCopy 3).trans (hSource 3)
  obtain ⟨b, hb, ⟨hbInputs, hb10, hb11, hb12, hb13, hbOrd, hbAddr, hbOne, hbZero, hbFit, hbMem⟩, hbFrame⟩ :=
    TreeMain.execBounded_rename_post (x := a) hBank
      (term_kernel_exec haBase haStride haN haDepth hIndex hMod hDegree hW hDepthAdd hStackRoom hRankFit hOneBound)
  have hbOutside (i : Fin s) (hi : ∀ k, bank k ≠ i) : b.regs i = x.regs i :=
    (hbFrame i hi).trans (haFrame i (fun k => hi (termSetupLoad k)))
  have hbSource (i : Fin 6) : b.regs (src i) = (![base, stride, N, depth, preorder, modulus] : Fin 6 → ℕ) i :=
    (hbOutside _ (fun k => (hSourceBank i k).symm)).trans (hSource i)
  have hbEntry (i : Fin 7) : b.regs (termSetupEntrySource bank src i) =
      (![0, preorder, modulus, ws.descriptors, ws.frames, ws.stream, stack] : Fin 7 → ℕ) i := by
    fin_cases i
    · exact hbOrd
    · exact hbSource 4
    · exact hbSource 5
    · exact hb10
    · exact hb11
    · exact hb12
    · exact hb13
  have hEntrySep (i : Fin 7) : CanonicalSelectorEntryOutside unit (termSetupEntrySource bank src i) := by
    have hLocal (k : Fin 30) : CanonicalSelectorEntryOutside unit (bank k) :=
      ⟨hBankUnit k _, hBankUnit k _, fun l => hBankUnit k _⟩
    fin_cases i
    · exact hLocal 19
    · exact hSourceEntry 4
    · exact hSourceEntry 5
    · exact hLocal 10
    · exact hLocal 11
    · exact hLocal 12
    · exact hLocal 13
  have hTop : Fits W (j + depth) := hDepthAdd.of_le (by omega)
  obtain ⟨c, hc, hcEntry, hcMem, _, hcOracle, hcFrame⟩ :=
    nonroot_entry_args_execBounded unit hUnitInj (src 3) (termSetupEntrySource bank src)
      (hSourceEntry 3).1 hEntrySep (hbSource 3) hbEntry hTop
  have hcLocal (k : Fin 30) : c.regs (bank k) = b.regs (bank k) :=
    hcFrame _ (hBankUnit k _) (hBankUnit k _) (fun l => hBankUnit k _)
  let y := c.set dest (c.regs (bank (termAddressBank 10)))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy dest (bank (termAddressBank 10)))) c y 1 :=
    ExecBounded.copy
  have hyUnit (k : Fin (banks.oracle.size + 82)) : y.regs (unit k) = c.regs (unit k) :=
    Data.set_regs_of_ne (hUnitWriter k) _
  have hyEntry : NonrootEntryArgsAt unit j depth 0 preorder modulus ws stack y := by
    have h k := hyUnit k
    exact ⟨(h _).trans hcEntry.bottom, (h _).trans hcEntry.top, (h _).trans hcEntry.ordinal_eq,
      (h _).trans hcEntry.preorder_eq, (h _).trans hcEntry.modulus_eq, (h _).trans hcEntry.descriptors,
      (h _).trans hcEntry.frames, (h _).trans hcEntry.stream, (h _).trans hcEntry.stack_eq⟩
  have hyMem : y.mem = b.mem := hcMem
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, ?_⟩
  · unfold canonicalSelectorTermSetupTime
    omega
  refine ⟨?_, hyEntry, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← term_setup_input_eq banks mount]
    exact (Data.set_regs_of_ne (hBankWriter _) _).trans ((hcLocal _).trans (hbInputs i))
  · intro Y _ coord
    rw [selector_linear_term_call_base_eq]
    exact (Data.set_regs_self ..).trans ((hcLocal _).trans hbAddr)
  · rw [hyMem]
    exact hbOne
  · intro k hk
    rw [hyMem]
    exact hbZero k hk
  · intro k hk
    rw [hyMem]
    exact hbFit k hk
  · intro addr hOne hStack
    exact (congrFun hyMem addr).trans ((hbMem addr hOne hStack).trans (congrFun haMem addr))
  · intro i
    let k := selectorUnitOracleBank banks.oracle.size i
    have hOracle := congrFun (congrArg Data.regs hcOracle) i
    exact (hyUnit k).trans (hOracle.trans (hbOutside _ (fun p => hBankUnit p k)))
  · intro i hi he hd
    exact (Data.set_regs_of_ne hd _).trans ((hcFrame i he.1 he.2.1 he.2.2).trans (hbOutside i hi))


/-- Once the matching-term caller has set the current mask row, the installed
persistent values give the term reset's full input predicate. -/
theorem CanonicalSelectorTermSetupAt.termInputs {parent s W level j N base stride depth preorder modulus src : ℕ}
    {banks : RecursiveSelectorFactorBanks parent} {mount : Fin banks.size → Fin s}
    {x y : Data s}
    (ready : CanonicalSelectorTermSetupAt banks mount W level j N base stride depth preorder modulus x y)
    (hMask : (y.comap (mount ∘ banks.term)).regs (selectorTermSetupCoreBank (banks.oracle.size + 82)
      (selectorTermFactorBank (banks.oracle.size + 82) 0)) = src) :
    SelectorLinearTermSetupInputs (2 ^ j) N j
      { canonicalSelectorFactorRegions base stride level with source := src }
      (canonicalSelectorTermWorkspace base stride level) (y.comap (mount ∘ banks.term)) :=
  ⟨hMask, ready.inputs 0, ready.inputs 1, ready.inputs 2, ready.inputs 3, ready.inputs 4, ready.inputs 5,
    ready.inputs 6, ready.inputs 7, ready.inputs 8, ready.inputs 9⟩

end DesignPIR.Lib.TreeServers
