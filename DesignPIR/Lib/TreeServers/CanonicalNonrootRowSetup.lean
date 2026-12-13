import DesignPIR.Lib.TreeServers.AnswerScratchSlices
import DesignPIR.Lib.TreeServers.CanonicalRowDimensions
import DesignPIR.Lib.TreeServers.PrepRegionSource
import DesignPIR.Lib.TreeServers.RecursiveSelectorBanks
import DesignPIR.Lib.TreeServers.RecursiveSelectorRows

/-! Canonical scratch and register setup for a nonroot TREE table provider. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild TreeClient TreeMain RamKit

/-- The header's scratch width is already divided by the total slice count. -/
def nonrootSliceBase (base cells level : ℕ) (slot : Fin 20) : ℕ :=
  base + answerProviderSlice level slot * cells

def canonicalNonrootRegions (base cells level : ℕ) : SelectedTableProductRegions where
  factors := ⟨nonrootSliceBase base cells level 12, nonrootSliceBase base cells level 13,
    nonrootSliceBase base cells level 14, base + 16 * cells, (20 * level + 12) * cells⟩
  identity := nonrootSliceBase base cells level 15
  scratch := nonrootSliceBase base cells level 16
  scratchWords := cells
  descriptors := nonrootSliceBase base cells level 17
  rank := nonrootSliceBase base cells level 18

structure CanonicalNonrootSliceRoom (cells width N e cap limit : ℕ) : Prop where
  pairs : 2 * width ≤ cells
  rows : limit * maskLength N e ≤ cells
  metadata : 2 * (limit + 1) ≤ cells
  identity : 1 ≤ cells
  product : selectorProductScratchBound N cap ≤ cells
  descriptors : 7 * (limit + 1) ≤ cells
  rank : selectorProductRankBound N cap (limit + 1) ≤ cells

private theorem nonroot_slice_end_le {base cells level : ℕ} {i k : Fin 20} {words : ℕ}
    (h : i.val < k.val) (hWords : words ≤ cells) :
    nonrootSliceBase base cells level i + words ≤ nonrootSliceBase base cells level k := by
  have hi : answerProviderSlice level i + 1 ≤ answerProviderSlice level k := by
    unfold answerProviderSlice
    omega
  have he := Nat.mul_le_mul_right cells hi
  rw [Nat.add_mul, one_mul] at he
  unfold nonrootSliceBase
  omega

theorem canonical_nonroot_regions_within {base n maxDepth level width N e cap limit : ℕ}
    (hLevel : level ≤ maxDepth)
    (h : CanonicalNonrootSliceRoom (n / answerScratchSliceCount maxDepth) width N e cap limit) :
    SelectorTableProductWithin (canonicalNonrootRegions base (n / answerScratchSliceCount maxDepth) level)
      width N e cap limit base n := by
  let M := answerScratchSliceCount maxDepth
  let c := n / M
  have hEnd := Nat.add_le_add_left (answer_scratch_slices_words_le n M) base
  have hSlice (i : Fin 20) {words : ℕ} (hw : words ≤ c) :
      base ≤ nonrootSliceBase base c level i ∧ nonrootSliceBase base c level i + words ≤ base + n := by
    obtain ⟨ha, hb⟩ := answer_scratch_slice_bounds (base := base) (n := n) (M := M)
      (answer_provider_slice_lt hLevel i) hw
    exact ⟨ha, hb.trans hEnd⟩
  have hf : base + 16 * c + (20 * level + 12) * c = nonrootSliceBase base c level 12 := by
    simp [nonrootSliceBase, answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  refine ⟨hSlice 12 h.pairs, hSlice 13 h.rows, hSlice 14 h.metadata, ?_, hSlice 15 h.identity,
    hSlice 16 le_rfl, hSlice 17 h.descriptors, hSlice 18 h.rank⟩
  change base ≤ base + 16 * c ∧ base + 16 * c + (20 * level + 12) * c ≤ _
  exact ⟨Nat.le_add_right .., hf.le.trans (hSlice 12 (Nat.zero_le c)).2⟩

theorem canonical_nonroot_regions_layout {base cells level width N e cap count limit : ℕ}
    (h : CanonicalNonrootSliceRoom cells width N e cap limit) (hc : count ≤ limit) :
    SelectedTableProductLayout (canonicalNonrootRegions base cells level) N e cap count limit := by
  have hm := (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hc)).trans h.metadata
  have hr := (Nat.mul_le_mul_right (maskLength N e) hc).trans h.rows
  have hr14 := nonroot_slice_end_le (base := base) (level := level)
    (i := 13) (k := 14) (by decide) hr
  refine ⟨⟨nonroot_slice_end_le (i := 14) (k := 16) (by decide) hm,
    nonroot_slice_end_le (i := 15) (k := 16) (by decide) h.identity,
    Or.inr (nonroot_slice_end_le (i := 14) (k := 15) (by decide) hm),
    h.product, nonroot_slice_end_le (i := 16) (k := 17) (by decide) le_rfl,
    nonroot_slice_end_le (i := 17) (k := 18) (by decide) h.descriptors⟩,
    nonroot_slice_end_le (i := 13) (k := 16) (by decide) hr, ?_,
    Or.inr (nonroot_slice_end_le (i := 13) (k := 15) (by decide) hr)⟩
  exact Or.inr (hr14.trans (Nat.le_add_right ..))

/-- A provider uses only the earlier and current provider slices through its
rank workspace. Its caller can retain data in the subsequent provider slices. -/
theorem canonical_nonroot_regions_within_provider {base cells level width N e cap limit : ℕ}
    (h : CanonicalNonrootSliceRoom cells width N e cap limit) :
    SelectorTableProductWithin (canonicalNonrootRegions base cells level) width N e cap limit
      (base + 16 * cells) ((20 * level + 19) * cells) := by
  have hend : base + 16 * cells + (20 * level + 19) * cells = nonrootSliceBase base cells level 19 := by
    simp [nonrootSliceBase, answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  have hleft (i : Fin 20) : base + 16 * cells ≤ nonrootSliceBase base cells level i := by
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul_right cells (by unfold answerProviderSlice; omega)
  have hslot (i : Fin 20) {words : ℕ} (hi : i.val < 19) (hw : words ≤ cells) :
      base + 16 * cells ≤ nonrootSliceBase base cells level i ∧
        nonrootSliceBase base cells level i + words ≤ base + 16 * cells + (20 * level + 19) * cells :=
    ⟨hleft i, (nonroot_slice_end_le (k := 19) hi hw).trans hend.ge⟩
  refine ⟨hslot 12 (by decide) h.pairs, hslot 13 (by decide) h.rows, hslot 14 (by decide) h.metadata,
    ⟨le_rfl, ?_⟩, hslot 15 (by decide) h.identity, hslot 16 (by decide) le_rfl,
    hslot 17 (by decide) h.descriptors, hslot 18 (by decide) h.rank⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right cells (by omega)) _

abbrev CanonicalNonrootRegisters (d : ℕ) := recursiveSelectorRegisters 7 (d + 1)

private abbrev nonrootBanks (d : ℕ) := recursiveSelectorLevelBanks 7 d
private abbrev nonrootHeader (d : ℕ) (i : Fin 7) : Fin (CanonicalNonrootRegisters d) :=
  recursiveSelectorChildGlobal 7 (recursiveSelectorRegisters 7 d) i
private abbrev nonrootFactorRegister (d : ℕ) (i : Fin (nonrootBanks d).factor.size) :
    Fin (CanonicalNonrootRegisters d) :=
  (nonrootBanks d).rows ((nonrootBanks d).call i)

private abbrev nonrootRowRegister (d : ℕ) (i : Fin 12) : Fin (CanonicalNonrootRegisters d) :=
  (nonrootBanks d).rows (recursiveSelectorRowRegister 7 (recursiveSelectorRegisters 7 d) i)

private def componentBank (d : ℕ) (i : Fin 144) : Fin (CanonicalNonrootRegisters d) :=
  nonrootFactorRegister d ((nonrootBanks d).factor.term (Fin.castLE (by
    change 144 ≤ (recursiveSelectorRegisters 7 d + 7 + 25 + 82) + 82
    omega) i))

private theorem componentBank_val (d : ℕ) (i : Fin 144) : (componentBank d i).val = 229 + i.val := by
  change 83 + (12 + (134 + i.val)) = _
  omega

private theorem componentBank_injective (d : ℕ) : (componentBank d).Injective := by
  intro i k h
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [componentBank_val] at he
  omega

/-- These registers hold the decoded parent inputs for the term installer. -/
def canonicalNonrootPreorder (d : ℕ) : Fin (CanonicalNonrootRegisters d) := componentBank d 11

def canonicalNonrootParentDepth (d : ℕ) : Fin (CanonicalNonrootRegisters d) := componentBank d 12

def canonicalNonrootModulusBase (d : ℕ) : Fin (CanonicalNonrootRegisters d) := componentBank d 13

theorem nonroot_alphabet_log (J jStar d : ℕ) :
    (depirLevelBounds J jStar d).alphabetLog = lagrangeWidth jStar ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (depirLevelBounds J jStar d).alphabetLog * lagrangeWidth jStar = _
    rw [ih, pow_succ]

private def layoutArgs (d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (.op (.copy (componentBank d 128) (nonrootHeader d 5))) <|
  .seq (.op (.copy (componentBank d 129) (nonrootHeader d 0))) <|
  .seq (.op (.const (componentBank d 130) 0)) (.op (.const (componentBank d 131) 1))

private def rowArgs (d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (.op (.copy (componentBank d 0) (nonrootHeader d 3))) <|
  .seq (.op (.copy (componentBank d 1) (nonrootHeader d 4)))
    (.op (.copy (canonicalNonrootModulusBase d) (nonrootHeader d 6)))

private abbrev scratchBase : Fin 144 := 0
private abbrev sliceWords : Fin 144 := 1
private abbrev levelOffset : Fin 144 := 2
private abbrev childStage : Fin 144 := 3
private abbrev childWidth : Fin 144 := 4
private abbrev parentStage : Fin 144 := 5
private abbrev parentWidth : Fin 144 := 6
private abbrev parentCap : Fin 144 := 7
private abbrev parentArity : Fin 144 := 8
private abbrev temporary : Fin 144 := 9
private abbrev two : Fin 144 := 10
private abbrev preorder : Fin 144 := 11
private abbrev depth : Fin 144 := 12
private abbrev sharedMask : Fin 144 := 14
private abbrev sharedWord : Fin 144 := 15
private abbrev pairs : Fin 144 := 16
private abbrev rows : Fin 144 := 17
private abbrev metadata : Fin 144 := 18
private abbrev identity : Fin 144 := 19
private abbrev product : Fin 144 := 20
private abbrev descriptors : Fin 144 := 21
private abbrev rank : Fin 144 := 22
private abbrev completionPairs : Fin 144 := 23
private abbrev termMasks : Fin 144 := 24
private abbrev cutoffWidth : Fin 144 := 25
private abbrev childBits : Fin 144 := 26
private abbrev parentBits : Fin 144 := 27
private abbrev cutoffArity : Fin 144 := 29
private abbrev zero : Fin 144 := 30
private abbrev candidate : Fin 144 := 105
private abbrev layoutGeometry : Fin 144 := 107
private abbrev rootStage : Fin 144 := 129
private abbrev one : Fin 144 := 131
private abbrev descriptorBase : Fin 144 := 139

private def sliceCode (level : ℕ) : Code Basis.standard 144 :=
  ram[
    levelOffset ← #(answerProviderSlice level 10); levelOffset ← levelOffset * sliceWords;
    completionPairs ← scratchBase + levelOffset; termMasks ← completionPairs + sliceWords;
    pairs ← termMasks + sliceWords;
    rows ← pairs + sliceWords; metadata ← rows + sliceWords; identity ← metadata + sliceWords;
    product ← identity + sliceWords; descriptors ← product + sliceWords; rank ← descriptors + sliceWords
  ]

private def ancestorNumbersCode (jStar d : ℕ) : Code Basis.standard 144 :=
  ram[
    preorder ← candidate + one; levelOffset ← #(d * jStar); parentStage ← rootStage - levelOffset;
    temporary ← #jStar; childStage ← parentStage - temporary; depth ← childStage;
    parentArity ← one <<< depth;
    temporary ← parentStage + one; parentWidth ← one <<< temporary; parentWidth ← parentWidth - one;
    temporary ← childStage + one; childWidth ← one <<< temporary; childWidth ← childWidth - one;
    temporary ← parentStage - one; parentCap ← parentStage * temporary; two ← #2;
    parentCap ← parentCap / two; parentCap ← parentCap + one;
    cutoffWidth ← #(lagrangeWidth jStar); cutoffArity ← #(2 ^ jStar);
    childBits ← #(lagrangeWidth jStar ^ (d + 1)); parentBits ← #(lagrangeWidth jStar ^ d);
    zero ← #0
  ]

private def sharedWordsCode (d : ℕ) : Code Basis.standard 144 :=
  .seq (.op (.const temporary (6 * d))) <|
  .seq (.op (.bin .add temporary temporary descriptorBase)) <|
  .seq (.op (.load sharedMask temporary)) <|
  .seq (.op (.bin .add temporary temporary one)) (.op (.load sharedWord temporary))

private def SliceRegisters (base cells level : ℕ) (x : Data 144) : Prop :=
  let R := canonicalNonrootRegions base cells level
  x.regs pairs = R.factors.source ∧ x.regs rows = R.factors.rows ∧ x.regs metadata = R.factors.descriptors ∧
  x.regs identity = R.identity ∧ x.regs product = R.scratch ∧ x.regs descriptors = R.descriptors ∧
  x.regs rank = R.rank ∧ x.regs completionPairs = nonrootSliceBase base cells level 10 ∧
  x.regs termMasks = nonrootSliceBase base cells level 11

private theorem canonical_slice_code_exec {W L base cells level : ℕ} {x : Data 144}
    (hb : x.regs scratchBase = base) (hc : x.regs sliceWords = cells)
    (hCells : 1 ≤ cells) (hFit : Fits W (nonrootSliceBase base cells level 18)) :
    ∃ y, ExecBounded W L (sliceCode level) x y 11 ∧ SliceRegisters base cells level y ∧
      y.mem = x.mem ∧ ∀ i, i ≠ levelOffset → i ≠ temporary → i.val < 16 ∨ 25 ≤ i.val →
        y.regs i = x.regs i := by
  let k := answerProviderSlice level 10
  have hArg : answerProviderSlice level 10 = k := rfl
  have hK : k + 8 = answerProviderSlice level 18 := by simp [k, answerProviderSlice]
  have hEnd : nonrootSliceBase base cells level 18 = base + k * cells + 8 * cells := by
    rw [nonrootSliceBase, ← hK, Nat.add_mul, Nat.add_assoc]
  have hk : k ≤ k * cells := Nat.le_mul_of_pos_right _ hCells
  have hF (i : ℕ) (hi : i ≤ base + k * cells + 8 * cells) : Fits W i := hFit.of_le (hEnd ▸ hi)
  have he (i : Fin 20) (hi : 10 ≤ i.val) : answerProviderSlice level i = k + (i.val - 10) := by
    unfold k answerProviderSlice
    omega
  obtain ⟨y, hy, hregs, hmem, hkeep⟩ : ∃ y, Exec W (sliceCode level) x y 11 ∧
      SliceRegisters base cells level y ∧ y.mem = x.mem ∧
      ∀ i, i ≠ levelOffset → i ≠ temporary → i.val < 16 ∨ 25 ≤ i.val → y.regs i = x.regs i := by
    unfold sliceCode
    wram_exec (disch := first | assumption | apply hF; omega) [hb, hc, hArg]
    refine ⟨?_, rfl, ?_⟩
    · unfold SliceRegisters canonicalNonrootRegions nonrootSliceBase
      wram_simp []
      simp only [he 10 (by decide), he 11 (by decide), he 12 (by decide), he 13 (by decide),
        he 14 (by decide), he 15 (by decide), he 16 (by decide), he 17 (by decide), he 18 (by decide)]
      change _ = base + (k + 2) * cells ∧ _ = base + (k + 3) * cells ∧ _ = base + (k + 4) * cells ∧
        _ = base + (k + 5) * cells ∧ _ = base + (k + 6) * cells ∧ _ = base + (k + 7) * cells ∧
        _ = base + (k + 8) * cells ∧ _ = base + (k + 0) * cells ∧ _ = base + (k + 1) * cells
      simp only [Nat.add_mul, Nat.zero_mul, Nat.one_mul]
      repeat' constructor <;> omega
    · intro i h2 _ hi
      have hn (j : Fin 144) (hj : 16 ≤ j.val ∧ j.val < 25) : i ≠ j := by
        intro hh
        have hh' := congrArg Fin.val hh
        omega
      simp only [Data.set_regs_of_ne h2, Data.set_regs_of_ne (hn 16 (by decide)),
        Data.set_regs_of_ne (hn 17 (by decide)), Data.set_regs_of_ne (hn 18 (by decide)),
        Data.set_regs_of_ne (hn 19 (by decide)), Data.set_regs_of_ne (hn 20 (by decide)),
        Data.set_regs_of_ne (hn 21 (by decide)), Data.set_regs_of_ne (hn 22 (by decide)),
        Data.set_regs_of_ne (hn 23 (by decide)), Data.set_regs_of_ne (hn 24 (by decide))]
  refine ⟨y, ExecBounded.of_execWithin_regOnly ?_ hy.within, hregs, hmem, hkeep⟩
  unfold sliceCode
  repeat' constructor

private structure AncestorNumberRegisters (J jStar d H count : ℕ) (x : Data 144) : Prop where
  preorder_eq : x.regs preorder = prepComponentCandidateBase H J jStar count d + 1
  depth_eq : x.regs depth = J - d * jStar - jStar
  parentArity_eq : x.regs parentArity = truncationBlocks (J - d * jStar) jStar
  parentWidth_eq : x.regs parentWidth = lagrangeWidth (J - d * jStar)
  parentCap_eq : x.regs parentCap = lagrangeQueryCap (J - d * jStar)
  childWidth_eq : x.regs childWidth = lagrangeWidth (J - (d + 1) * jStar)
  cutoffWidth_eq : x.regs cutoffWidth = lagrangeWidth jStar
  cutoffArity_eq : x.regs cutoffArity = 2 ^ jStar
  parentBits_eq : x.regs parentBits = (depirLevelBounds J jStar d).alphabetLog
  childBits_eq : x.regs childBits = (depirLevelBounds J jStar (d + 1)).alphabetLog
  zero_eq : x.regs zero = 0

private theorem canonical_ancestor_numbers_exec {W L J jStar d H count : ℕ} {x : Data 144}
    (hStage : (d + 1) * jStar ≤ J) (hJ : x.regs rootStage = J) (hOne : x.regs one = 1)
    (hCandidate : x.regs candidate = prepComponentCandidateBase H J jStar count d)
    (hPreorder : Fits W (prepComponentCandidateBase H J jStar count d + 1))
    (hPower : Fits W (2 ^ (J + 1))) (hSquare : Fits W ((J + 1) ^ 2))
    (hBits : Fits W (lagrangeWidth jStar ^ (d + 1))) :
    ∃ y, ExecBounded W L (ancestorNumbersCode jStar d) x y 23 ∧ AncestorNumberRegisters J jStar d H count y ∧
      y.mem = x.mem ∧ ∀ i, i.val = 0 ∨ i.val = 1 ∨ i.val = 13 ∨ 104 ≤ i.val → y.regs i = x.regs i := by
  have hDj : d * jStar ≤ J := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hStage
  have hj : jStar ≤ J := by rw [Nat.succ_mul] at hStage; omega
  have hChild : J - d * jStar - jStar = J - (d + 1) * jStar := by rw [Nat.succ_mul, Nat.sub_sub]
  have hParentBits := hBits.of_le (Nat.pow_le_pow_right (i := d) (j := d + 1)
    (show 1 ≤ lagrangeWidth jStar by
      have := Nat.one_le_two_pow (n := jStar)
      unfold lagrangeWidth
      rw [pow_succ]
      omega) (Nat.le_succ d))
  have hF (i : ℕ) (hi : i ≤ 2 ^ (J + 1)) : Fits W i := hPower.of_le hi
  have hB (i : ℕ) (hi : i ≤ (J + 1) ^ 2) : Fits W i := hSquare.of_le hi
  have hSmall : J + 1 ≤ 2 ^ (J + 1) := Nat.lt_two_pow_self.le
  have hTwo : 2 ≤ 2 ^ (J + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := J)
    omega
  have hP (i : ℕ) (hi : i ≤ J + 1) : 2 ^ i ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by decide) hi
  have hParentW : Fits W (2 ^ (J - d * jStar + 1) - 1) :=
    hF _ ((Nat.sub_le ..).trans (hP _ (by omega)))
  have hChildW : Fits W (2 ^ (J - d * jStar - jStar + 1) - 1) :=
    hF _ ((Nat.sub_le ..).trans (hP _ (by omega)))
  have hCutoffW : Fits W (lagrangeWidth jStar) :=
    hF _ ((Nat.sub_le ..).trans (hP (jStar + 1) (by omega)))
  have hQ : (J - d * jStar) * (J - d * jStar - 1) ≤ J * J :=
    Nat.mul_le_mul (by omega) (by omega)
  have hQ' : J * J + 1 ≤ (J + 1) ^ 2 := by rw [pow_two, Nat.add_mul, Nat.mul_add]; omega
  have hQFit := hB _ (hQ.trans (show J * J ≤ (J + 1) ^ 2 by omega))
  have hDiv := Nat.div_le_self ((J - d * jStar) * (J - d * jStar - 1)) 2
  have hDivFit := hQFit.of_le hDiv
  have hCapFit := hB _ (show (J - d * jStar) * (J - d * jStar - 1) / 2 + 1 ≤ (J + 1) ^ 2 by omega)
  obtain ⟨y, hy, hregs, hmem, hkeep⟩ : ∃ y, Exec W (ancestorNumbersCode jStar d) x y 23 ∧
      AncestorNumberRegisters J jStar d H count y ∧ y.mem = x.mem ∧
      ∀ i, i.val = 0 ∨ i.val = 1 ∨ i.val = 13 ∨ 104 ≤ i.val → y.regs i = x.regs i := by
    unfold ancestorNumbersCode
    wram_exec (disch := first | assumption | apply hF; first | omega | apply hP; omega |
      apply hB; have := Nat.div_le_self ((J - d * jStar) * (J - d * jStar - 1)) 2; omega)
      [hJ, hOne, hCandidate, Nat.shiftLeft_eq, Nat.one_mul, Nat.choose_two_right]
    refine ⟨?_, rfl, ?_⟩
    · constructor <;> wram_simp [hJ, hOne, hCandidate, Nat.shiftLeft_eq, Nat.one_mul, hChild,
        lagrangeWidth, truncationBlocks, lagrangeQueryCap, Nat.choose_two_right, Nat.add_comm,
        nonroot_alphabet_log]
    · intro i hi
      have hn (j : Fin 144) (hj : (2 ≤ j.val ∧ j.val ≤ 12) ∨ (25 ≤ j.val ∧ j.val ≤ 30)) :
          i ≠ j := by
        intro hh
        have hh' := congrArg Fin.val hh
        omega
      simp only [Data.set_regs_of_ne (hn 2 (by decide)), Data.set_regs_of_ne (hn 3 (by decide)),
        Data.set_regs_of_ne (hn 4 (by decide)), Data.set_regs_of_ne (hn 5 (by decide)), Data.set_regs_of_ne (hn 6 (by decide)),
        Data.set_regs_of_ne (hn 7 (by decide)), Data.set_regs_of_ne (hn 8 (by decide)), Data.set_regs_of_ne (hn 9 (by decide)),
        Data.set_regs_of_ne (hn 10 (by decide)), Data.set_regs_of_ne (hn 11 (by decide)), Data.set_regs_of_ne (hn 12 (by decide)),
        Data.set_regs_of_ne (hn 25 (by decide)), Data.set_regs_of_ne (hn 26 (by decide)), Data.set_regs_of_ne (hn 27 (by decide)),
        Data.set_regs_of_ne (hn 29 (by decide)), Data.set_regs_of_ne (hn 30 (by decide))]
  refine ⟨y, ExecBounded.of_execWithin_regOnly ?_ hy.within, hregs, hmem, hkeep⟩
  unfold ancestorNumbersCode
  repeat' constructor

private theorem canonical_shared_words_exec {W L d desc mask word : ℕ} {x : Data 144}
    (hd : x.regs descriptorBase = desc) (h1 : x.regs one = 1)
    (hm : x.mem (desc + 6 * d) = mask) (hw : x.mem (desc + 6 * d + 1) = word)
    (hFit : Fits W (desc + 6 * d + 1)) (hBound : desc + 6 * d + 1 < L) :
    ∃ y, ExecBounded W L (sharedWordsCode d) x y 5 ∧ y.regs sharedMask = mask ∧ y.regs sharedWord = word ∧
      y.mem = x.mem ∧ ∀ i, i ≠ temporary → i ≠ sharedMask → i ≠ sharedWord → y.regs i = x.regs i := by
  let a := x.set temporary (6 * d)
  let b := a.set temporary (desc + 6 * d)
  let c := b.set sharedMask mask
  let u := c.set temporary (desc + 6 * d + 1)
  let y := u.set sharedWord word
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const temporary (6 * d))) x a 1 :=
    ExecBounded.const (hFit.of_le (by omega))
  have hb : ExecBounded W L (.op (.bin .add temporary temporary descriptorBase)) a b 1 := by
    have h : BinOp.add.eval (a.regs temporary) (a.regs descriptorBase) = desc + 6 * d := by
      rw [BinOp.eval, show a.regs temporary = 6 * d from Data.set_regs_self ..,
        show a.regs descriptorBase = x.regs descriptorBase from Data.set_regs_of_ne (by decide) _,
        hd, Nat.add_comm]
    simpa only [h] using (ExecBounded.bin (L := L) (x := a)
      (f := .add) (d := temporary) (i := temporary) (j := descriptorBase) (h ▸ hFit.of_le (by omega)))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load sharedMask temporary)) b c 1 := by
    have ht : b.regs temporary = desc + 6 * d := Data.set_regs_self ..
    have hbMem : b.mem = x.mem := rfl
    simpa only [ht, hbMem, hm] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (d := sharedMask) (a := temporary)
        (by rw [ht]; omega : b.regs temporary < L))
  have hu : ExecBounded W L (.op (.bin .add temporary temporary one)) c u 1 := by
    have h : BinOp.add.eval (c.regs temporary) (c.regs one) = desc + 6 * d + 1 := by
      rw [BinOp.eval, show c.regs temporary = b.regs temporary from Data.set_regs_of_ne (by decide) _,
        show b.regs temporary = desc + 6 * d from Data.set_regs_self ..,
        show c.regs one = b.regs one from Data.set_regs_of_ne (by decide) _,
        show b.regs one = a.regs one from Data.set_regs_of_ne (by decide) _,
        show a.regs one = x.regs one from Data.set_regs_of_ne (by decide) _, h1]
    simpa only [h] using (ExecBounded.bin (L := L) (x := c)
      (f := .add) (d := temporary) (i := temporary) (j := one) (h ▸ hFit))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.load sharedWord temporary)) u y 1 := by
    have ht : u.regs temporary = desc + 6 * d + 1 := Data.set_regs_self ..
    have huMem : u.mem = x.mem := rfl
    simpa only [ht, huMem, hw] using (ExecBounded.load (B := Basis.standard) (w := W) (x := u)
      (d := sharedWord) (a := temporary) (by simpa only [ht] using hBound : u.regs temporary < L))
  refine ⟨y, ha.seq (hb.seq (hc.seq (hu.seq hy))), ?_, Data.set_regs_self .., rfl, ?_⟩
  · exact (Data.set_regs_of_ne (by decide : sharedMask ≠ sharedWord) _).trans
      ((Data.set_regs_of_ne (by decide : sharedMask ≠ temporary) _).trans (Data.set_regs_self ..))
  · intro i h9 h14 h15
    simp only [y, u, c, b, a, Data.set_regs_of_ne h9, Data.set_regs_of_ne h14, Data.set_regs_of_ne h15]

private def dimensionBank (d : ℕ) (i : Fin 16) : Fin (CanonicalNonrootRegisters d) :=
  (nonrootBanks d).product (Fin.castLE (by decide) i)

private theorem dimensionBank_val (d : ℕ) (i : Fin 16) : (dimensionBank d i).val = i.val := by
  change 0 + i.val = i.val
  exact Nat.zero_add _

private def dimensionArgs (d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  .op (.copy (dimensionBank d 0) (nonrootHeader d 0))

private def installSources (d : ℕ) : Fin 42 → Fin (CanonicalNonrootRegisters d) :=
  ![componentBank d childWidth, componentBank d childBits, componentBank d pairs,
    componentBank d pairs, componentBank d rows, componentBank d metadata, dimensionBank d 3,
    dimensionBank d 2,
    nonrootHeader d 1, nonrootHeader d 2, dimensionBank d 1, componentBank d product,
    componentBank d descriptors, componentBank d metadata, componentBank d identity, componentBank d rank,
    dimensionBank d 10,
    componentBank d layoutGeometry, componentBank d parentArity, componentBank d cutoffWidth,
    componentBank d completionPairs, componentBank d cutoffWidth, componentBank d parentWidth,
    componentBank d parentBits, componentBank d sharedMask, componentBank d sharedWord,
    componentBank d termMasks, nonrootHeader d 1, nonrootHeader d 2, componentBank d cutoffArity,
    componentBank d parentArity, dimensionBank d 3, componentBank d zero,
    componentBank d parentWidth, componentBank d parentCap,
    nonrootHeader d 0, nonrootHeader d 1, nonrootHeader d 2, nonrootHeader d 3,
    nonrootHeader d 4, nonrootHeader d 5, nonrootHeader d 6]

/-- The row setup writes selection, rows, product, geometry, completion,
writer, and parent oracle arguments in the native recursive selector banks. -/
def canonicalNonrootSetupDestinations (d : ℕ) : Fin 42 → Fin (CanonicalNonrootRegisters d) :=
  let b := nonrootBanks d
  let f := nonrootFactorRegister d
  let g i := b.oracleRegister (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) i)
  ![b.selection 2, b.selection 3, b.selection 4,
    nonrootRowRegister d 0, nonrootRowRegister d 2, nonrootRowRegister d 3, nonrootRowRegister d 4,
    nonrootRowRegister d 5, b.product 54, b.product 55, b.product 56, b.product 57, b.product 58,
    b.product 59, b.product 61, b.product 62, b.product 63,
    f (b.factor.geometry 0), f (b.factor.geometry 2), f (b.factor.geometry 3),
    f (b.factor.completion 0), f (b.factor.completion 2), f (b.factor.completion 3),
    f (b.factor.completion 4), f (b.factor.completion 6), f (b.factor.completion 7),
    f (b.factor.emitter 1), f (b.factor.writer 18), f (b.factor.writer 19), f b.factor.stride,
    f b.factor.arity, f b.factor.len, f b.factor.diamond,
    b.oracleRegister b.factor.oracle.width, b.oracleRegister b.factor.oracle.cap,
    g 0, g 1, g 2, g 3, g 4, g 5, g 6]

private def destinationNumbers : Fin 42 → ℕ :=
  ![66, 67, 68, 83, 85, 86, 87, 88, 54, 55, 56, 57, 58, 59, 61, 62, 63,
    108, 110, 111, 121, 123, 124, 125, 127, 128, 115, 191, 192, 98, 99, 100, 101,
    331, 332, 352, 353, 354, 355, 356, 357, 358]

set_option maxRecDepth 2048 in
private theorem destination_value (d : ℕ) (i : Fin 42) :
    (canonicalNonrootSetupDestinations d i).val = destinationNumbers i := by
  fin_cases i <;> rfl

private theorem destination_injective (d : ℕ) : (canonicalNonrootSetupDestinations d).Injective := by
  have h : ∀ i k, destinationNumbers i = destinationNumbers k → i = k := by decide
  intro i k he
  apply h i k
  rw [← destination_value d, ← destination_value d, he]

private theorem destination_avoids_headers (i : Fin 42) :
    destinationNumbers i < 76 ∨ 83 ≤ destinationNumbers i := by
  fin_cases i <;> decide

private def sourceNumbers : Fin 42 → ℕ :=
  ![233, 255, 245, 245, 246, 247, 3, 2, 77, 78, 1, 249, 250, 247, 248, 251, 10,
    336, 237, 254, 252, 254, 235, 256, 243, 244, 253, 77, 78, 258, 237, 3, 259,
    235, 236, 76, 77, 78, 79, 80, 81, 82]

set_option maxRecDepth 2048 in
private theorem source_value (d : ℕ) (i : Fin 42) : (installSources d i).val = sourceNumbers i := by
  fin_cases i <;> rfl

private theorem install_separate (d : ℕ) (i k : Fin 42) :
    installSources d i ≠ canonicalNonrootSetupDestinations d k := by
  have h : ∀ i k, sourceNumbers i ≠ destinationNumbers k := by decide
  intro he
  have hv := congrArg Fin.val he
  rw [source_value, destination_value] at hv
  exact h i k hv

private def installCode (d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  copyBank (installSources d) (canonicalNonrootSetupDestinations d) (componentBank d 31)

/-- Inputs to one nonroot stage. The component count is fixed by the leaf. -/
def canonicalNonrootRowSetupCode (jStar count d : ℕ) : Code Basis.standard (CanonicalNonrootRegisters d) :=
  .seq (layoutArgs d) <|
  .seq ((prepComponentLayoutCode jStar count).rename (componentBank d)) <|
  .seq ((prepComponentSelectRowCode d).rename (componentBank d)) <|
  .seq (rowArgs d) <|
  .seq ((ancestorNumbersCode jStar d).rename (componentBank d)) <|
  .seq ((sliceCode (d + 1)).rename (componentBank d)) <|
  .seq ((sharedWordsCode d).rename (componentBank d)) <|
  .seq (dimensionArgs d) <|
  .seq ((canonicalRowDimensionsCode jStar (d + 1)).rename (dimensionBank d)) (installCode d)

def canonicalNonrootRowSetupTime (J jStar d : ℕ) : ℕ :=
  canonicalRowDimensionsTime J jStar (d + 1) + 133

/-- The numerical values copied to the native destinations. -/
noncomputable def canonicalNonrootSetupValues (J jStar d H base cells mods mask word count : ℕ) : Fin 42 → ℕ :=
  let level := d + 1
  let p := J - d * jStar
  let R := canonicalNonrootRegions base cells level
  let N := targetLength J jStar level
  let e := selectorDegree jStar level
  ![lagrangeWidth (J - level * jStar), (depirLevelBounds J jStar level).alphabetLog,
    R.factors.source, R.factors.source, R.factors.rows, R.factors.descriptors, maskLength N e, e,
    stageModulus jStar, stageFieldDegree jStar, N, R.scratch, R.descriptors, R.factors.descriptors,
    R.identity, R.rank, queryCap J jStar level,
    prepComponentGeometryBase H J jStar count d, truncationBlocks p jStar, lagrangeWidth jStar,
    nonrootSliceBase base cells level 10, lagrangeWidth jStar, lagrangeWidth p,
    (depirLevelBounds J jStar d).alphabetLog, mask, word,
    nonrootSliceBase base cells level 11, stageModulus jStar, stageFieldDegree jStar,
    2 ^ jStar, truncationBlocks p jStar, maskLength N e, 0, lagrangeWidth p, lagrangeQueryCap p,
    J, stageModulus jStar, stageFieldDegree jStar, base, cells, H, mods]

structure CanonicalNonrootRowSetupResult (J jStar d H base cells mods mask word count : ℕ)
    (x y : Data (CanonicalNonrootRegisters d)) : Prop where
  installed : ∀ i, y.regs (canonicalNonrootSetupDestinations d i) =
    canonicalNonrootSetupValues J jStar d H base cells mods mask word count i
  preorder_eq : y.regs (canonicalNonrootPreorder d) = prepComponentCandidateBase H J jStar count d + 1
  depth_eq : y.regs (canonicalNonrootParentDepth d) = J - d * jStar - jStar
  modulus_eq : y.regs (canonicalNonrootModulusBase d) = mods
  memory : y.mem = x.mem
  header : ∀ i, y.regs (nonrootHeader d i) = x.regs (nonrootHeader d i)
  record : y.regs ((nonrootBanks d).selection 0) = x.regs ((nonrootBanks d).selection 0)
  mask : y.regs ((nonrootBanks d).selection 1) = x.regs ((nonrootBanks d).selection 1)

private theorem outside_component_bank (d : ℕ) {i : Fin (CanonicalNonrootRegisters d)}
    (hi : i.val < 229) : ∀ k, componentBank d k ≠ i := by
  intro k h
  have hv := congrArg Fin.val h
  rw [componentBank_val] at hv
  omega

private theorem layout_args_exec {W L H J d : ℕ} {x : Data (CanonicalNonrootRegisters d)}
    (hH : x.regs (nonrootHeader d 5) = H) (hJ : x.regs (nonrootHeader d 0) = J)
    (hOne : Fits W 1) :
    ∃ y, ExecBounded W L (layoutArgs d) x y 4 ∧
      (y.comap (componentBank d)).regs 128 = H ∧ (y.comap (componentBank d)).regs 129 = J ∧
      (y.comap (componentBank d)).regs 130 = 0 ∧ (y.comap (componentBank d)).regs 131 = 1 ∧
      y.mem = x.mem ∧ ∀ i, i.val < 229 → y.regs i = x.regs i := by
  have hZero := hOne.of_le (Nat.zero_le 1)
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (layoutArgs d) x y 4 ∧
      (y.comap (componentBank d)).regs 128 = H ∧ (y.comap (componentBank d)).regs 129 = J ∧
      (y.comap (componentBank d)).regs 130 = 0 ∧ (y.comap (componentBank d)).regs 131 = 1 ∧
      y.mem = x.mem ∧ ∀ i, i.val < 229 → y.regs i = x.regs i := by
    unfold layoutArgs
    wram_exec (disch := assumption) [hH, hJ]
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp only [Data.comap_regs, Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (128 : Fin 144) ≠ 131)),
        Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (128 : Fin 144) ≠ 130)),
        Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (128 : Fin 144) ≠ 129)), Data.set_regs_self]
    · simp only [Data.comap_regs, Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (129 : Fin 144) ≠ 131)),
        Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (129 : Fin 144) ≠ 130)), Data.set_regs_self]
      exact (Data.set_regs_of_ne (outside_component_bank d (i := nonrootHeader d 0)
        (by change 76 < 229; decide) 128).symm _).trans hJ
    · simp only [Data.comap_regs, Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (130 : Fin 144) ≠ 131)),
        Data.set_regs_self]
    · simp only [Data.comap_regs, Data.set_regs_self]
    · intro i hi
      have h (k : Fin 144) := (outside_component_bank d hi k).symm
      simp only [Data.set_regs_of_ne (h 128), Data.set_regs_of_ne (h 129),
        Data.set_regs_of_ne (h 130), Data.set_regs_of_ne (h 131)]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold layoutArgs; repeat' constructor) hy.within, hPost⟩

private theorem row_args_exec {W L base cells mods d : ℕ} {x : Data (CanonicalNonrootRegisters d)}
    (hBase : x.regs (nonrootHeader d 3) = base) (hCells : x.regs (nonrootHeader d 4) = cells)
    (hMods : x.regs (nonrootHeader d 6) = mods) :
    ∃ y, ExecBounded W L (rowArgs d) x y 3 ∧
      (y.comap (componentBank d)).regs scratchBase = base ∧
      (y.comap (componentBank d)).regs sliceWords = cells ∧
      y.regs (canonicalNonrootModulusBase d) = mods ∧ y.mem = x.mem ∧
      ∀ i, i ≠ componentBank d 0 → i ≠ componentBank d 1 → i ≠ canonicalNonrootModulusBase d →
        y.regs i = x.regs i := by
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (rowArgs d) x y 3 ∧
      (y.comap (componentBank d)).regs scratchBase = base ∧
      (y.comap (componentBank d)).regs sliceWords = cells ∧
      y.regs (canonicalNonrootModulusBase d) = mods ∧ y.mem = x.mem ∧
      ∀ i, i ≠ componentBank d 0 → i ≠ componentBank d 1 → i ≠ canonicalNonrootModulusBase d →
        y.regs i = x.regs i := by
    let a := x.set (componentBank d 0) base
    let b := a.set (componentBank d 1) cells
    let y := b.set (canonicalNonrootModulusBase d) mods
    have hNe (i : Fin 7) (k : Fin 144) : nonrootHeader d i ≠ componentBank d k := by
      apply (outside_component_bank d (i := nonrootHeader d i) ?_ k).symm
      change 76 + i.val < 229
      have := i.isLt
      omega
    have ha : Exec (B := Basis.standard) W (.op (.copy (componentBank d 0) (nonrootHeader d 3))) x a 1 := by
      simpa only [hBase] using (Exec.copy (B := Basis.standard) (w := W) (x := x)
        (d := componentBank d 0) (s := nonrootHeader d 3))
    have hb : Exec (B := Basis.standard) W (.op (.copy (componentBank d 1) (nonrootHeader d 4))) a b 1 := by
      have h : a.regs (nonrootHeader d 4) = cells := (Data.set_regs_of_ne (hNe 4 0) _).trans hCells
      simpa only [h] using (Exec.copy (B := Basis.standard) (w := W) (x := a)
        (d := componentBank d 1) (s := nonrootHeader d 4))
    have hy : Exec (B := Basis.standard) W (.op (.copy (canonicalNonrootModulusBase d) (nonrootHeader d 6))) b y 1 := by
      have h : b.regs (nonrootHeader d 6) = mods :=
        (Data.set_regs_of_ne (hNe 6 1) _).trans ((Data.set_regs_of_ne (hNe 6 0) _).trans hMods)
      simpa only [h] using (Exec.copy (B := Basis.standard) (w := W) (x := b)
        (d := canonicalNonrootModulusBase d) (s := nonrootHeader d 6))
    refine ⟨y, ha.seq (hb.seq hy), ?_, ?_, Data.set_regs_self .., rfl, ?_⟩
    · change y.regs (componentBank d 0) = base
      simp only [y, b, a, canonicalNonrootModulusBase,
        Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (0 : Fin 144) ≠ 13)),
        Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (0 : Fin 144) ≠ 1)), Data.set_regs_self]
    · change y.regs (componentBank d 1) = cells
      simp only [y, b, canonicalNonrootModulusBase,
        Data.set_regs_of_ne ((componentBank_injective d).ne (by decide : (1 : Fin 144) ≠ 13)), Data.set_regs_self]
    · intro i h0 h1 h13
      simp only [y, b, a, Data.set_regs_of_ne h0, Data.set_regs_of_ne h1, Data.set_regs_of_ne h13]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold rowArgs; repeat' constructor) hy.within, hPost⟩

structure CanonicalNonrootSetupBounds (W L J jStar d count H base cells : ℕ) : Prop where
  stage : (d + 1) * jStar ≤ J
  ancestor : d < count
  workspace_fit : Fits W (prepComponentWorkspaceEnd H J jStar count)
  workspace_bound : prepComponentWorkspaceEnd H J jStar count ≤ L
  cells_pos : 1 ≤ cells
  scratch_fit : Fits W (nonrootSliceBase base cells (d + 1) 18)
  bits_fit : Fits W (lagrangeWidth jStar ^ (d + 1))
  caps_fit : ∀ i ≤ d + 1, Fits W ((selectorDegree jStar i + 2) * (J + 1) ^ 2)
  query_fit : ∀ i ≤ d + 1, Fits W (targetLength J jStar (i + 1) * (targetLength J jStar i + 1))

private theorem layout_regOnly (jStar count : ℕ) : IsRegOnlyCode (prepComponentLayoutCode jStar count) := by
  unfold prepComponentLayoutCode
  repeat' constructor

private theorem select_row_regOnly (d : ℕ) : IsRegOnlyCode (prepComponentSelectRowCode d) := by
  unfold prepComponentSelectRowCode
  repeat' constructor

private theorem canonical_nonroot_layout_bound {H J jStar count d : ℕ} (hd : d < count) :
    prepComponentModuliBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count ∧
    prepComponentCandidateBase H J jStar count d + 1 ≤ prepComponentModuliBase H J jStar count ∧
    prepComponentDescriptorBase H count + 6 * d + 1 < prepComponentModuliBase H J jStar count := by
  have hStride : 1 ≤ prepComponentPathStride J jStar := by unfold prepComponentPathStride; omega
  have hDst : (d + 1) * prepComponentPathStride J jStar ≤
      count * prepComponentPathStride J jStar := Nat.mul_le_mul_right _ hd
  have hInc := Nat.le_mul_of_pos_right d hStride
  rw [Nat.succ_mul] at hDst
  refine ⟨?_, ?_, ?_⟩
  · unfold prepComponentWorkspaceEnd prepComponentScalarBase
    omega
  · unfold prepComponentModuliBase prepComponentCandidateBase
    omega
  · unfold prepComponentModuliBase prepComponentCandidateBase prepComponentDescriptorBase prepComponentPathBase
    omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2048 in
/-- Run the nonroot stage setup from the common header and the decoded ancestor
descriptor. The packed record, mask and all memory words are preserved. -/
theorem canonical_nonroot_row_setup_execBounded
    {W L J jStar d count H base cells mods mask word : ℕ} {x : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalNonrootSetupBounds W L J jStar d count H base cells)
    (hHeader : ∀ i, x.regs (nonrootHeader d i) =
      (![J, stageModulus jStar, stageFieldDegree jStar, base, cells, H, mods] : Fin 7 → ℕ) i)
    (hMask : x.mem (prepComponentDescriptorBase H count + 6 * d) = mask)
    (hWord : x.mem (prepComponentDescriptorBase H count + 6 * d + 1) = word) :
    ∃ y, ExecBounded W L (canonicalNonrootRowSetupCode jStar count d) x y
      (canonicalNonrootRowSetupTime J jStar d) ∧
      CanonicalNonrootRowSetupResult J jStar d H base cells mods mask word count x y := by
  have hModuli := canonical_nonroot_layout_bound (H := H) (J := J) (jStar := jStar) h.ancestor
  have hBefore (i : Fin 7) : (nonrootHeader d i).val < 229 := by
    change 76 + i.val < 229
    have := i.isLt
    omega
  have hPower : Fits W (2 ^ (J + 1)) := by
    have he : targetLength J jStar 0 + 1 = 2 ^ (J + 1) :=
      Nat.sub_add_cancel Nat.one_le_two_pow
    have hp : 0 < targetLength J jStar 0 := by
      have := Nat.one_le_two_pow (n := J)
      simp only [targetLength, lagrangeWidth, pow_succ]
      omega
    apply (h.query_fit 0 (Nat.zero_le _)).of_le
    rw [← he]
    exact Nat.le_mul_of_pos_left _ (hp.trans_le (target_length_mono J jStar (Nat.zero_le 1)))
  have hSquare : Fits W ((J + 1) ^ 2) := (h.caps_fit 0 (Nat.zero_le _)).of_le
    (Nat.le_mul_of_pos_left _ (by omega))
  have hOne := hPower.of_le (Nat.one_le_two_pow (n := J + 1))
  have hj : jStar ≤ J := by have := h.stage; rw [Nat.succ_mul] at this; omega
  obtain ⟨a, ha, haH, haJ, haSlot, haOne, haMem, haKeep⟩ :=
    layout_args_exec (L := L) (hHeader 5) (hHeader 0) hOne
  have hLayout : ∃ a', ExecBounded W L (prepComponentLayoutCode jStar count) (a.comap (componentBank d)) a' 32 ∧
      PrepComponentLayoutRegisters H J jStar count 0 a' ∧ a'.mem = a.mem := by
    obtain ⟨a', ha', haRegs, _, haMem'⟩ :=
      prep_component_layout_code_execWithin hj (by have := h.ancestor; omega) haH haJ haSlot haOne h.workspace_fit
    exact ⟨a', ExecBounded.of_execWithin_regOnly (layout_regOnly ..) ha', haRegs, haMem'⟩
  obtain ⟨b, hb, ⟨hbLayout, hbMem⟩, hbKeep⟩ := execBounded_rename_post (componentBank_injective d) hLayout
  have hSelect : ∃ b', ExecBounded W L (prepComponentSelectRowCode d) (b.comap (componentBank d)) b' 11 ∧
      PrepComponentRowRegisters H J jStar count d b' ∧ b'.regs rootStage = J ∧ b'.regs one = 1 ∧
      b'.regs descriptorBase = prepComponentDescriptorBase H count ∧ b'.mem = b.mem := by
    have hs := h.workspace_fit.of_le hModuli.1
    obtain ⟨b', hb', hbRegs, hbMem'⟩ := prep_component_select_row_code_execWithin hbLayout h.ancestor hs
    have hKeep : ∀ i : Fin 144, 110 ≤ i.val → b'.regs i = (b.comap (componentBank d)).regs i := by
      intro i hi
      apply hb'.regs_eq
      unfold prepComponentSelectRowCode
      simp only [Code.Preserves, Op.dest, Op.bin]
      repeat' constructor
      all_goals
        intro he
        have hv := congrArg Fin.val (Option.some.inj he)
        first | change 104 = i.val at hv | change 105 = i.val at hv | change 106 = i.val at hv |
          change 107 = i.val at hv | change 108 = i.val at hv | change 109 = i.val at hv
        omega
    exact ⟨b', ExecBounded.of_execWithin_regOnly (select_row_regOnly d) hb', hbRegs,
      (hKeep _ (by decide)).trans hbLayout.stage, (hKeep _ (by decide)).trans hbLayout.one,
      (hKeep _ (by decide)).trans hbLayout.descriptorBase, hbMem'⟩
  obtain ⟨c, hc, ⟨hcSelect, hcJ, hcOne, hcDesc, hcMem⟩, hcKeep⟩ :=
    execBounded_rename_post (componentBank_injective d) hSelect
  have hcOuter (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 229) : c.regs i = x.regs i :=
    (hcKeep i (outside_component_bank d hi)).trans ((hbKeep i (outside_component_bank d hi)).trans (haKeep i hi))
  have hcHeader (i : Fin 7) := (hcOuter _ (hBefore i)).trans (hHeader i)
  obtain ⟨u, hu, huBase, huCells, huMods, huMem, huKeep⟩ :=
    row_args_exec (W := W) (L := L) (hcHeader 3) (hcHeader 4) (hcHeader 6)
  have huKeepHigh (i : Fin 144) (hi : 104 ≤ i.val) :
      (u.comap (componentBank d)).regs i = (c.comap (componentBank d)).regs i := by
    apply huKeep <;> intro he
    all_goals
      have hh := congrArg Fin.val (componentBank_injective d he)
      omega
  have huCand := (huKeepHigh _ (by decide)).trans hcSelect.candidate
  have huGeom := (huKeepHigh _ (by decide)).trans hcSelect.geometry
  have huJ := (huKeepHigh _ (by decide)).trans hcJ
  have huOne := (huKeepHigh _ (by decide)).trans hcOne
  have huDesc := (huKeepHigh _ (by decide)).trans hcDesc
  obtain ⟨v, hv, ⟨hvNums, hvMem, hvKeep⟩, hvOuter⟩ := execBounded_rename_post (componentBank_injective d)
    (canonical_ancestor_numbers_exec (L := L) h.stage huJ huOne huCand
      (h.workspace_fit.of_le (hModuli.2.1.trans hModuli.1)) hPower hSquare h.bits_fit)
  obtain ⟨s, hs, ⟨hsSlice, hsMem, hsKeep⟩, hsOuter⟩ := execBounded_rename_post (componentBank_injective d)
    (canonical_slice_code_exec (L := L) ((hvKeep scratchBase (by decide)).trans huBase)
      ((hvKeep sliceWords (by decide)).trans huCells) h.cells_pos h.scratch_fit)
  have hsInput (i : Fin 144) (hi : 104 ≤ i.val) :
      (s.comap (componentBank d)).regs i = (u.comap (componentBank d)).regs i :=
    (hsKeep i (by intro e; have hv := congrArg Fin.val e; change i.val = 2 at hv; omega)
      (by intro e; have hv := congrArg Fin.val e; change i.val = 9 at hv; omega) (Or.inr (by omega))).trans
        (hvKeep i (Or.inr (Or.inr (Or.inr hi))))
  have hsMemX : s.mem = x.mem := hsMem.trans (hvMem.trans (huMem.trans (hcMem.trans (hbMem.trans haMem))))
  obtain ⟨t, ht, ⟨htMask, htWord, htMem, htKeep⟩, htOuter⟩ := execBounded_rename_post (componentBank_injective d)
    (canonical_shared_words_exec (d := d) ((hsInput _ (by decide)).trans huDesc)
      ((hsInput _ (by decide)).trans huOne) ((congrFun hsMemX _).trans hMask) ((congrFun hsMemX _).trans hWord)
      (h.workspace_fit.of_le (hModuli.2.2.le.trans hModuli.1))
      (hModuli.2.2.trans_le (hModuli.1.trans h.workspace_bound)))
  have htFrame (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 229) : t.regs i = x.regs i := by
    have hk := outside_component_bank d hi
    exact (htOuter i hk).trans ((hsOuter i hk).trans ((hvOuter i hk).trans
      ((huKeep i (hk 0).symm (hk 1).symm (hk 13).symm).trans (hcOuter i hi))))
  let q := t.set (dimensionBank d 0) (t.regs (nonrootHeader d 0))
  have hq : ExecBounded W L (dimensionArgs d) t q 1 := ExecBounded.copy
  have hqJ : (q.comap (dimensionBank d)).regs 0 = J := by
    change q.regs (dimensionBank d 0) = J
    exact (Data.set_regs_self t (dimensionBank d 0) _).trans ((htFrame _ (hBefore 0)).trans (hHeader 0))
  have hDim : (dimensionBank d).Injective := by
    exact (recursive_selector_row_placement (recursiveSelectorProviderSlots 7 d)).product.comp
      (fun _ _ he => Fin.ext (congrArg (fun i : Fin 64 => i.val) he))
  obtain ⟨z, hz, ⟨_, hzN, hzE, hzStride, _, hzCap, hzMem⟩, hzKeep⟩ := execBounded_rename_post hDim
    (canonical_row_dimensions_execBounded (L := L) h.stage hqJ h.caps_fit h.query_fit)
  obtain ⟨y, hy, hyMem, hyValues, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (installSources d) (canonicalNonrootSetupDestinations d) (componentBank d 31)
    (destination_injective d) (install_separate d) W L z
  have hzOuter (i : Fin (CanonicalNonrootRegisters d)) (hi : 16 ≤ i.val) : z.regs i = t.regs i := by
    have hd (k : Fin 16) : dimensionBank d k ≠ i := by
      intro he
      have hval := congrArg Fin.val he
      rw [dimensionBank_val] at hval
      have := k.isLt
      omega
    exact (hzKeep i hd).trans (Data.set_regs_of_ne (hd 0).symm _)
  have hyOuter (i : Fin (CanonicalNonrootRegisters d))
      (hi : i.val < 54 ∨ (64 ≤ i.val ∧ i.val < 66) ∨ (76 ≤ i.val ∧ i.val < 83) ∨
        (240 ≤ i.val ∧ i.val ≤ 242)) : y.regs i = z.regs i := by
    apply hyKeep
    intro k hk
    have hv := congrArg Fin.val hk
    rw [destination_value] at hv
    have hmin : 54 ≤ destinationNumbers k := by fin_cases k <;> decide
    have hpacked : destinationNumbers k < 64 ∨ 66 ≤ destinationNumbers k := by fin_cases k <;> decide
    have hheader := destination_avoids_headers k
    have hterm : destinationNumbers k < 240 ∨ 242 < destinationNumbers k := by fin_cases k <;> decide
    omega
  have hScalarFromT (i : Fin 144) (h9 : i ≠ temporary) (h14 : i ≠ sharedMask) (h15 : i ≠ sharedWord) :
      z.regs (componentBank d i) = (s.comap (componentBank d)).regs i :=
    (hzOuter _ (by rw [componentBank_val]; omega)).trans (htKeep i h9 h14 h15)
  have hNumberFromV (i : Fin 144) (h9 : i ≠ temporary) (h14 : i ≠ sharedMask) (h15 : i ≠ sharedWord)
      (h2 : i ≠ levelOffset) (hsRange : i.val < 16 ∨ 25 ≤ i.val) :
      z.regs (componentBank d i) = (v.comap (componentBank d)).regs i :=
    (hScalarFromT i h9 h14 h15).trans (hsKeep i h2 h9 hsRange)
  have hCutoffHeader (i : Fin 7) : z.regs (nonrootHeader d i) = x.regs (nonrootHeader d i) :=
    (hzOuter _ (by change 16 ≤ 76 + i.val; omega)).trans (htFrame _ (hBefore i))
  obtain ⟨hsPairs, hsRows, hsMeta, hsIdentity, hsProduct, hsDescriptors, hsRank, hsCompletion, hsTerms⟩ := hsSlice
  refine ⟨y, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (ha.seq (hb.seq (hc.seq (hu.seq (hv.seq (hs.seq (ht.seq (hq.seq (hz.seq hy))))))))).mono (by
      unfold canonicalNonrootRowSetupTime; omega)
  · intro i
    rw [hyValues]
    fin_cases i
    all_goals
      first
      | exact hzN
      | exact hzE
      | exact hzStride
      | exact hzCap
      | exact (hzOuter (componentBank d sharedMask) (by change 16 ≤ 243; decide)).trans htMask
      | exact (hzOuter (componentBank d sharedWord) (by change 16 ≤ 244; decide)).trans htWord
      | exact (hCutoffHeader _).trans (hHeader _)
      | exact (hScalarFromT _ (by decide) (by decide) (by decide)).trans
          (by first | exact hsPairs | exact hsRows | exact hsMeta | exact hsIdentity |
            exact hsProduct | exact hsDescriptors | exact hsRank | exact hsCompletion | exact hsTerms)
      | exact (hNumberFromV _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by first | exact hvNums.childWidth_eq | exact hvNums.childBits_eq | exact hvNums.parentArity_eq |
            exact hvNums.cutoffWidth_eq | exact hvNums.parentWidth_eq | exact hvNums.parentBits_eq |
            exact hvNums.cutoffArity_eq | exact hvNums.zero_eq | exact hvNums.parentCap_eq)
      | exact (hScalarFromT layoutGeometry (by decide) (by decide) (by decide)).trans
          ((hsInput _ (by decide)).trans huGeom)
  · exact (hyOuter _ (by exact Or.inr (Or.inr (Or.inr (by decide : 240 ≤ 240 ∧ 240 ≤ 242))))).trans
      ((hNumberFromV preorder (by decide) (by decide) (by decide) (by decide) (by decide)).trans hvNums.preorder_eq)
  · exact (hyOuter _ (by exact Or.inr (Or.inr (Or.inr (by decide : 240 ≤ 241 ∧ 241 ≤ 242))))).trans
      ((hNumberFromV depth (by decide) (by decide) (by decide) (by decide) (by decide)).trans hvNums.depth_eq)
  · exact (hyOuter _ (by exact Or.inr (Or.inr (Or.inr (by decide : 240 ≤ 242 ∧ 242 ≤ 242))))).trans
      ((hNumberFromV 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hvKeep 13 (by decide)).trans huMods))
  · exact hyMem.trans (hzMem.trans (htMem.trans hsMemX))
  · intro i
    exact (hyOuter _ (by
      change _ ∨ _ ∨ (76 ≤ 76 + i.val ∧ 76 + i.val < 83) ∨ _
      exact Or.inr (Or.inr (Or.inl ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt 76⟩)))).trans
      (hCutoffHeader i)
  · exact (hyOuter _ (Or.inr (Or.inl (by decide : 64 ≤ 64 ∧ 64 < 66)))).trans
      ((hzOuter _ (by change 16 ≤ 64; decide)).trans (htFrame _ (by change 64 < 229; decide)))
  · exact (hyOuter _ (Or.inr (Or.inl (by decide : 64 ≤ 65 ∧ 65 < 66)))).trans
      ((hzOuter _ (by change 16 ≤ 65; decide)).trans (htFrame _ (by change 65 < 229; decide)))

/-- The term installer consumes the scratch base, slice width, child target
length, parent path depth, preorder base, and modulus table base. -/
def canonicalNonrootTermSetupSources (d : ℕ) : Fin 6 → Fin (CanonicalNonrootRegisters d) :=
  ![nonrootHeader d 3, nonrootHeader d 4, (nonrootBanks d).product 56, canonicalNonrootParentDepth d,
    canonicalNonrootPreorder d, canonicalNonrootModulusBase d]

/-- The normalized ancestor row supplies the two shared words read by setup. -/
theorem canonical_nonroot_row_setup_from_descriptor
    {W L J jStar d count H base cells mods : ℕ} {x : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalNonrootSetupBounds W L J jStar d count H base cells)
    (hHeader : ∀ i, x.regs (nonrootHeader d i) =
      (![J, stageModulus jStar, stageFieldDegree jStar, base, cells, H, mods] : Fin 7 → ℕ) i)
    (row : InverseDescriptor)
    (hRow : Block.HoldsList (prepComponentDescriptorBase H count + 6 * d) row.words x.mem) :
    ∃ y, ExecBounded W L (canonicalNonrootRowSetupCode jStar count d) x y
      (canonicalNonrootRowSetupTime J jStar d) ∧
      CanonicalNonrootRowSetupResult J jStar d H base cells mods row.sharedMask row.sharedWord count x y := by
  apply canonical_nonroot_row_setup_execBounded h hHeader
  · simpa [InverseDescriptor.words] using hRow.get 0 (by simp [InverseDescriptor.words])
  · exact hRow.get 1 (by simp [InverseDescriptor.words])

theorem CanonicalNonrootRowSetupResult.productInputs
    {J jStar d H base cells mods mask word count active : ℕ} {x y : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalNonrootRowSetupResult J jStar d H base cells mods mask word count x y) :
    let R := canonicalNonrootRegions base cells (d + 1)
    PreparedSelectorProductInputs (targetLength J jStar (d + 1)) R.scratch R.descriptors
      R.factors.descriptors active R.identity R.rank (queryCap J jStar (d + 1)) jStar
      (nonrootProductCountInput (y.comap (nonrootBanks d).product) active) := by
  have hg (i : Fin 64) (hi : i ≠ 60) :
      (nonrootProductCountInput (y.comap (nonrootBanks d).product) active).regs i =
        y.regs ((nonrootBanks d).product i) := Data.set_regs_of_ne hi _
  exact ⟨(hg 56 (by decide)).trans (h.installed 10), (hg 57 (by decide)).trans (h.installed 11),
    (hg 58 (by decide)).trans (h.installed 12), (hg 59 (by decide)).trans (h.installed 13),
    Data.set_regs_self .., (hg 61 (by decide)).trans (h.installed 14),
    (hg 62 (by decide)).trans (h.installed 15), (hg 63 (by decide)).trans (h.installed 16),
    (hg 54 (by decide)).trans (h.installed 8), (hg 55 (by decide)).trans (h.installed 9)⟩

theorem CanonicalNonrootRowSetupResult.selectionInputs
    {W L J jStar d H base cells mods mask word count record answer : ℕ} {x y : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalNonrootRowSetupResult J jStar d H base cells mods mask word count x y)
    (hr : x.regs ((nonrootBanks d).selection 0) = record)
    (ha : x.regs ((nonrootBanks d).selection 1) = answer)
    (hRecord : Fits W record) (hAnswer : Fits W answer)
    (hDigit : Fits W (2 ^ (depirLevelBounds J jStar (d + 1)).alphabetLog))
    (hShift : Fits W ((depirLevelBounds J jStar (d + 1)).alphabetLog * lagrangeWidth (J - (d + 1) * jStar)))
    (hEnd : Fits W (nonrootSliceBase base cells (d + 1) 12 + 2 * lagrangeWidth (J - (d + 1) * jStar)))
    (hBound : nonrootSliceBase base cells (d + 1) 12 + 2 * lagrangeWidth (J - (d + 1) * jStar) ≤ L) :
    NonrootTableProductSelection W L record answer (lagrangeWidth (J - (d + 1) * jStar))
      (depirLevelBounds J jStar (d + 1)).alphabetLog (nonrootSliceBase base cells (d + 1) 12)
      (y.comap (nonrootBanks d).selection) :=
  ⟨h.record.trans hr, h.mask.trans ha, h.installed 0, h.installed 1, h.installed 2,
    hRecord, hAnswer, hDigit, hShift, hEnd, hBound⟩

theorem CanonicalNonrootRowSetupResult.factorRowsInputs
    {W L J jStar d H base cells mods mask word count width active limit : ℕ}
    {x y : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalNonrootRowSetupResult J jStar d H base cells mods mask word count x y) :
    let level := d + 1
    let N := targetLength J jStar level
    let e := selectorDegree jStar level
    let cap := queryCap J jStar level
    let R := canonicalNonrootRegions base cells level
    CanonicalNonrootSliceRoom cells width N e cap limit →
    active ≤ width → active ≤ limit →
    Fits W (nonrootSliceBase base cells level 16) → nonrootSliceBase base cells level 16 ≤ L →
    SelectedFactorRowsInput W L active (maskLength N e) e R.factors
      (nonrootFactorCountInput (y.comap (nonrootBanks d).rows) active) := by
  intro level N e cap R hRoom hw hl hf hb
  have hPairs := (Nat.mul_le_mul_left 2 hw).trans hRoom.pairs
  have hRows := (Nat.mul_le_mul_right (maskLength N e) hl).trans hRoom.rows
  have hMetadata : 2 * active ≤ cells := (Nat.mul_le_mul_left 2 (show active ≤ limit + 1 by omega)).trans hRoom.metadata
  have hpe := nonroot_slice_end_le (base := base) (level := level) (i := 12) (k := 16) (by decide) hPairs
  have hre := nonroot_slice_end_le (base := base) (level := level) (i := 13) (k := 16) (by decide) hRows
  have hme := nonroot_slice_end_le (base := base) (level := level) (i := 14) (k := 16) (by decide) hMetadata
  have hScratch : R.factors.scratch + R.factors.scratchWords = R.factors.source := by
    simp [R, canonicalNonrootRegions, nonrootSliceBase, answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  have hSourceRows : R.factors.source + 2 * active ≤ R.factors.rows :=
    nonroot_slice_end_le (i := 12) (k := 13) (by decide) hPairs
  have hSourceMeta : R.factors.source + 2 * active ≤ R.factors.descriptors :=
    nonroot_slice_end_le (i := 12) (k := 14) (by decide) hPairs
  have hRowsMeta : R.factors.rows + active * maskLength N e ≤ R.factors.descriptors :=
    nonroot_slice_end_le (i := 13) (k := 14) (by decide) hRows
  have hreg (i : Fin 12) (hi : i ≠ 1) :
      (nonrootFactorCountInput (y.comap (nonrootBanks d).rows) active).regs
        (recursiveSelectorRowRegister 7 (recursiveSelectorRegisters 7 d) i) =
      y.regs (nonrootRowRegister d i) := by
    apply Data.set_regs_of_ne
    intro he
    apply hi
    have hv := congrArg Fin.val he
    change 0 + i.val = 1 at hv
    apply Fin.ext
    change i.val = 1
    exact (Nat.zero_add i.val).symm.trans hv
  exact ⟨(hreg 0 (by decide)).trans (h.installed 3), Data.set_regs_self ..,
    (hreg 2 (by decide)).trans (h.installed 4), (hreg 3 (by decide)).trans (h.installed 5),
    (hreg 4 (by decide)).trans (h.installed 6), (hreg 5 (by decide)).trans (h.installed 7),
    hf.of_le hpe, hf.of_le hre, hf.of_le hme, hpe.trans hb, hre.trans hb, hme.trans hb,
    Or.inr hSourceRows, Or.inr hSourceMeta, Or.inr hRowsMeta,
    Or.inl hScratch.le, Or.inl (hScratch.le.trans ((Nat.le_add_right ..).trans hSourceRows)),
    Or.inl (hScratch.le.trans ((Nat.le_add_right ..).trans hSourceMeta))⟩

end DesignPIR.Lib.TreeServers
