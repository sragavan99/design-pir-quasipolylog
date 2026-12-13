import DesignPIR.Lib.TreeServers.CanonicalSelectorProgram
import DesignPIR.Lib.TreeServers.CanonicalFactorState

/-! The concrete child preparation supplies both the binary product and term evaluator. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain

private abbrev banks (d : ℕ) := recursiveSelectorLevelBanks 7 d

private abbrev mount (d : ℕ) := canonicalSelectorFactorMount d

private abbrev unit (d : ℕ) := mount d ∘ recursiveSelectorUnitBank (banks d).factor

private theorem mounted_term_val (d : ℕ) (i : Fin (((banks d).factor.oracle.size + 82) + 82)) :
    (mount d ((banks d).factor.term i)).val = 229 + i.val := by
  change 83 + (12 + (134 + i.val)) = _
  omega

private theorem mounted_unit_val (d : ℕ) (i : Fin ((banks d).factor.oracle.size + 82)) :
    (unit d i).val = 245 + i.val := by
  change 83 + (12 + (134 + (i.val + 5 + 11))) = _
  omega

private theorem mounted_term_setup_ge (d : ℕ) (i : Fin 30) :
    245 ≤ (canonicalSelectorTermSetupBank (banks d).factor (mount d) i).val := by
  let r := (banks d).factor.oracle.size + 82
  change 245 ≤ (mount d ((banks d).factor.term
    (if hi : i.val < 10 then selectorTermSetupInputBank r ⟨i.val, hi⟩
     else selectorTermSetupCoreBank r (selectorTermProductBank r ⟨i.val - 10, by omega⟩)))).val
  split
  · rw [mounted_term_val]
    change 245 ≤ 229 + (i.val + (r + 72))
    omega
  · rw [mounted_term_val]
    change 245 ≤ 229 + (i.val - 10 + (r + 16))
    omega

private theorem term_source_lt (d : ℕ) (i : Fin 6) :
    (canonicalNonrootTermSetupSources d i).val < 245 := by
  fin_cases i
  · change 79 < 245; decide
  · change 80 < 245; decide
  · change 56 < 245; decide
  · change 241 < 245; decide
  · change 240 < 245; decide
  · change 242 < 245; decide

private theorem entry_outside_of_lt (d : ℕ) {i : Fin (CanonicalNonrootRegisters d)}
    (hi : i.val < 245) : CanonicalSelectorEntryOutside (unit d) i := by
  have hn (k : Fin ((banks d).factor.oracle.size + 82)) : i ≠ unit d k := by
    intro he
    have hv := congrArg Fin.val he
    rw [mounted_unit_val] at hv
    omega
  exact ⟨hn _, hn _, fun k => hn (nonrootEntryCopyDest (banks d).factor.oracle.size k)⟩

private theorem frame_term_setup
    {d W j N base stride depth preorder modulus : ℕ} {v y : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalSelectorTermSetupAt (banks d).factor (mount d) W (d + 1) j N
      base stride depth preorder modulus v y)
    (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 245) (hw : i.val ≠ 176) :
    y.regs i = v.regs i := by
  apply h.reg_frame
  · intro k he
    have hv := congrArg Fin.val he
    have hf := mounted_term_setup_ge d k
    omega
  · exact entry_outside_of_lt d hi
  · intro he
    apply hw
    exact congrArg Fin.val he

/-- The numerical bounds used by the child setup's term installer. -/
structure CanonicalSelectorChildSetupBounds (W L J jStar d count H base stride : ℕ) : Prop
    extends CanonicalNonrootSetupBounds W L J jStar d count H base stride where
  index_fit : Fits W (answerProviderSlice (d + 1) 9)
  modulus_fit : Fits W (stageModulus jStar)
  degree_fit : Fits W (stageFieldDegree jStar)
  width_pos : 0 < W
  depth_fit : Fits W (J - d * jStar - jStar + (2 * jStar + 1))
  stack_room : canonicalSelectorStackWords jStar (J - d * jStar - jStar) ≤ stride
  rank_fit : Fits W ((canonicalSelectorTermWorkspace base stride (d + 1)).rankBase +
    selectorProductRankBound (targetLength J jStar (d + 1)) (2 ^ jStar) (2 ^ jStar))
  identity_bound : (canonicalSelectorTermWorkspace base stride (d + 1)).one < L

def canonicalSelectorChildPrepareTime (J jStar d : ℕ) : ℕ :=
  canonicalNonrootRowSetupTime J jStar d + canonicalSelectorTermSetupTime jStar (J - d * jStar - jStar)

/-- The row setup is retained as a view before the term installer. The latter's
frame preserves the outer table arguments and the nested oracle. -/
structure CanonicalSelectorChildSetupAt (W J jStar d H base stride moduli count : ℕ)
    (row : InverseDescriptor) (x v y : Data (CanonicalNonrootRegisters d)) : Prop where
  row_setup : CanonicalNonrootRowSetupResult J jStar d H base stride moduli row.sharedMask row.sharedWord count x v
  term : CanonicalSelectorTermSetupAt (banks d).factor (mount d) W (d + 1) jStar
    (targetLength J jStar (d + 1)) base stride (J - d * jStar - jStar)
    (prepComponentCandidateBase H J jStar count d + 1) moduli v y
  frame : FrameWords x y (canonicalSelectorProviderBase base stride)
    (canonicalSelectorProviderSpan stride (d + 1))
  outer : ∀ i : Fin (CanonicalNonrootRegisters d), i.val < 173 → y.regs i = v.regs i
  installed : ∀ i, y.regs (canonicalNonrootSetupDestinations d i) =
    canonicalNonrootSetupValues J jStar d H base stride moduli row.sharedMask row.sharedWord count i
  header : ∀ i, (y.regs ((recursiveSelectorProviderSlots 7 (d + 1)).global i)) =
    x.regs ((recursiveSelectorProviderSlots 7 (d + 1)).global i)
  record : y.regs ((banks d).selection 0) = x.regs ((banks d).selection 0)
  mask : y.regs ((banks d).selection 1) = x.regs ((banks d).selection 1)

private theorem selector_child_heap_frame {W J jStar d H base stride moduli count : ℕ}
    {x v y : Data (CanonicalNonrootRegisters d)} {row : InverseDescriptor}
    (hv : CanonicalNonrootRowSetupResult J jStar d H base stride moduli row.sharedMask row.sharedWord count x v)
    (hy : CanonicalSelectorTermSetupAt (banks d).factor (mount d) W (d + 1) jStar
      (targetLength J jStar (d + 1)) base stride (J - d * jStar - jStar)
      (prepComponentCandidateBase H J jStar count d + 1) moduli v y)
    (hs : canonicalSelectorStackWords jStar (J - d * jStar - jStar) ≤ stride) :
    FrameWords x y (canonicalSelectorProviderBase base stride) (canonicalSelectorProviderSpan stride (d + 1)) := by
  let b := canonicalSelectorProviderBase base stride
  let span := canonicalSelectorProviderSpan stride (d + 1)
  let start := canonicalSelectorSlice base stride (d + 1) 3
  let one := (canonicalSelectorTermWorkspace base stride (d + 1)).one
  have ho : one = b + (20 * (d + 1) + 6) * stride := by
    simp [one, b, canonicalSelectorTermWorkspace, canonicalSelectorSlice, canonicalSelectorProviderBase,
      answerProviderSlice, Nat.add_mul, Nat.add_assoc]
  have hb : start = b + (20 * (d + 1) + 3) * stride := by
    simp [start, b, canonicalSelectorSlice, canonicalSelectorProviderBase, answerProviderSlice,
      Nat.add_mul, Nat.add_assoc]
  have hspan : span = (20 * (d + 1) + 20) * stride := by
    simp [span, canonicalSelectorProviderSpan, Nat.mul_succ]
  have hOne : b ≤ one ∧ one < b + span := by
    have hp := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hs
    refine ⟨by rw [ho]; omega, ?_⟩
    rw [ho, hspan]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hp) _
  have hStack : b ≤ start ∧ start + canonicalSelectorStackWords jStar (J - d * jStar - jStar) ≤ b + span := by
    refine ⟨by rw [hb]; omega, ?_⟩
    rw [hb, hspan]
    have hm := Nat.mul_le_mul_right stride (show 20 * (d + 1) + 4 ≤ 20 * (d + 1) + 20 by omega)
    rw [show 20 * (d + 1) + 4 = (20 * (d + 1) + 3) + 1 by omega, Nat.add_mul, one_mul] at hm
    omega
  intro a ha
  exact (hy.heap_frame a (by intro e; subst a; rcases ha with ha | ha <;> omega)
    (ha.imp (fun h => h.trans_le hStack.1) (fun h => hStack.2.trans h))).trans (congrFun hv.memory a)

set_option maxRecDepth 2048 in
/-- The compiled child setup keeps the table inputs while it initializes the
term identity and the interpreter stack. -/
theorem canonical_selector_child_prepare_execBounded {W L J jStar d H base stride moduli count : ℕ}
    {x : Data (CanonicalNonrootRegisters d)}
    (h : CanonicalSelectorChildSetupBounds W L J jStar d count H base stride)
    (hHeader : ∀ i, x.regs ((recursiveSelectorProviderSlots 7 (d + 1)).global i) =
      canonicalSelectorHeaderWords J jStar base stride H moduli i)
    (row : InverseDescriptor)
    (hRow : Block.HoldsList (prepComponentDescriptorBase H count + 6 * d) row.words x.mem) :
    ∃ v y, ExecBounded W L (canonicalSelectorChildPrepare jStar count d) x y
      (canonicalSelectorChildPrepareTime J jStar d) ∧
      CanonicalSelectorChildSetupAt W J jStar d H base stride moduli count row x v y := by
  obtain ⟨v, hv, hvAt⟩ := canonical_nonroot_row_setup_from_descriptor h.toCanonicalNonrootSetupBounds hHeader row hRow
  have hp := recursive_selector_row_placement (recursiveSelectorProviderSlots 7 d)
  have hm : (mount d).Injective := hp.rows.comp hp.call
  have hf := recursive_selector_factor_placement (recursiveSelectorProviderSlots 7 d)
  have hSep (i : Fin 6) (k : Fin 30) :
      canonicalNonrootTermSetupSources d i ≠ canonicalSelectorTermSetupBank (banks d).factor (mount d) k := by
    intro he
    have hs := term_source_lt d i
    have hb := mounted_term_setup_ge d k
    have hv := congrArg Fin.val he
    omega
  obtain ⟨y, hy, hyAt⟩ := canonical_selector_term_setup_execBounded hm hf (canonicalNonrootTermSetupSources d)
    (canonical_selector_child_term_source hvAt hHeader) hSep
    (fun i => entry_outside_of_lt d (term_source_lt d i)) h.index_fit h.modulus_fit h.degree_fit h.width_pos
    h.depth_fit h.stack_room h.rank_fit h.identity_bound
  have hOuter (i : Fin (CanonicalNonrootRegisters d)) (hi : i.val < 173) : y.regs i = v.regs i :=
    frame_term_setup hyAt i (by omega) (by omega)
  refine ⟨v, y, hv.seq hy, ⟨hvAt, hyAt, selector_child_heap_frame hvAt hyAt h.stack_room, hOuter, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact (frame_term_setup hyAt _ (by change 66 < 245; decide)
        (by change 66 ≠ 176; decide)).trans (hvAt.installed 0)
    · exact (frame_term_setup hyAt _ (by change 67 < 245; decide)
        (by change 67 ≠ 176; decide)).trans (hvAt.installed 1)
    · exact (frame_term_setup hyAt _ (by change 68 < 245; decide)
        (by change 68 ≠ 176; decide)).trans (hvAt.installed 2)
    · exact (frame_term_setup hyAt _ (by change 83 < 245; decide)
        (by change 83 ≠ 176; decide)).trans (hvAt.installed 3)
    · exact (frame_term_setup hyAt _ (by change 85 < 245; decide)
        (by change 85 ≠ 176; decide)).trans (hvAt.installed 4)
    · exact (frame_term_setup hyAt _ (by change 86 < 245; decide)
        (by change 86 ≠ 176; decide)).trans (hvAt.installed 5)
    · exact (frame_term_setup hyAt _ (by change 87 < 245; decide)
        (by change 87 ≠ 176; decide)).trans (hvAt.installed 6)
    · exact (frame_term_setup hyAt _ (by change 88 < 245; decide)
        (by change 88 ≠ 176; decide)).trans (hvAt.installed 7)
    · exact (frame_term_setup hyAt _ (by change 54 < 245; decide)
        (by change 54 ≠ 176; decide)).trans (hvAt.installed 8)
    · exact (frame_term_setup hyAt _ (by change 55 < 245; decide)
        (by change 55 ≠ 176; decide)).trans (hvAt.installed 9)
    · exact (frame_term_setup hyAt _ (by change 56 < 245; decide)
        (by change 56 ≠ 176; decide)).trans (hvAt.installed 10)
    · exact (frame_term_setup hyAt _ (by change 57 < 245; decide)
        (by change 57 ≠ 176; decide)).trans (hvAt.installed 11)
    · exact (frame_term_setup hyAt _ (by change 58 < 245; decide)
        (by change 58 ≠ 176; decide)).trans (hvAt.installed 12)
    · exact (frame_term_setup hyAt _ (by change 59 < 245; decide)
        (by change 59 ≠ 176; decide)).trans (hvAt.installed 13)
    · exact (frame_term_setup hyAt _ (by change 61 < 245; decide)
        (by change 61 ≠ 176; decide)).trans (hvAt.installed 14)
    · exact (frame_term_setup hyAt _ (by change 62 < 245; decide)
        (by change 62 ≠ 176; decide)).trans (hvAt.installed 15)
    · exact (frame_term_setup hyAt _ (by change 63 < 245; decide)
        (by change 63 ≠ 176; decide)).trans (hvAt.installed 16)
    · exact (frame_term_setup hyAt _ (by change 108 < 245; decide)
        (by change 108 ≠ 176; decide)).trans (hvAt.installed 17)
    · exact (frame_term_setup hyAt _ (by change 110 < 245; decide)
        (by change 110 ≠ 176; decide)).trans (hvAt.installed 18)
    · exact (frame_term_setup hyAt _ (by change 111 < 245; decide)
        (by change 111 ≠ 176; decide)).trans (hvAt.installed 19)
    · exact (frame_term_setup hyAt _ (by change 121 < 245; decide)
        (by change 121 ≠ 176; decide)).trans (hvAt.installed 20)
    · exact (frame_term_setup hyAt _ (by change 123 < 245; decide)
        (by change 123 ≠ 176; decide)).trans (hvAt.installed 21)
    · exact (frame_term_setup hyAt _ (by change 124 < 245; decide)
        (by change 124 ≠ 176; decide)).trans (hvAt.installed 22)
    · exact (frame_term_setup hyAt _ (by change 125 < 245; decide)
        (by change 125 ≠ 176; decide)).trans (hvAt.installed 23)
    · exact (frame_term_setup hyAt _ (by change 127 < 245; decide)
        (by change 127 ≠ 176; decide)).trans (hvAt.installed 24)
    · exact (frame_term_setup hyAt _ (by change 128 < 245; decide)
        (by change 128 ≠ 176; decide)).trans (hvAt.installed 25)
    · exact (frame_term_setup hyAt _ (by change 115 < 245; decide)
        (by change 115 ≠ 176; decide)).trans (hvAt.installed 26)
    · exact (frame_term_setup hyAt _ (by change 191 < 245; decide)
        (by change 191 ≠ 176; decide)).trans (hvAt.installed 27)
    · exact (frame_term_setup hyAt _ (by change 192 < 245; decide)
        (by change 192 ≠ 176; decide)).trans (hvAt.installed 28)
    · exact (frame_term_setup hyAt _ (by change 98 < 245; decide)
        (by change 98 ≠ 176; decide)).trans (hvAt.installed 29)
    · exact (frame_term_setup hyAt _ (by change 99 < 245; decide)
        (by change 99 ≠ 176; decide)).trans (hvAt.installed 30)
    · exact (frame_term_setup hyAt _ (by change 100 < 245; decide)
        (by change 100 ≠ 176; decide)).trans (hvAt.installed 31)
    · exact (frame_term_setup hyAt _ (by change 101 < 245; decide)
        (by change 101 ≠ 176; decide)).trans (hvAt.installed 32)
    · exact (hyAt.oracle (banks d).factor.oracle.width).trans (hvAt.installed 33)
    · exact (hyAt.oracle (banks d).factor.oracle.cap).trans (hvAt.installed 34)
    · exact (hyAt.oracle (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) 0)).trans
        (hvAt.installed 35)
    · exact (hyAt.oracle (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) 1)).trans
        (hvAt.installed 36)
    · exact (hyAt.oracle (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) 2)).trans
        (hvAt.installed 37)
    · exact (hyAt.oracle (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) 3)).trans
        (hvAt.installed 38)
    · exact (hyAt.oracle (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) 4)).trans
        (hvAt.installed 39)
    · exact (hyAt.oracle (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) 5)).trans
        (hvAt.installed 40)
    · exact (hyAt.oracle (recursiveSelectorOracleGlobal 7 (recursiveSelectorRegisters 7 d) 6)).trans
        (hvAt.installed 41)
  · intro i
    exact (hOuter _ (by change 76 + i.val < 173; have := i.isLt; omega)).trans (hvAt.header i)
  · exact (hOuter _ (by change 64 < 173; decide)).trans hvAt.record
  · exact (hOuter _ (by change 65 < 173; decide)).trans hvAt.mask

open Classical in
theorem CanonicalSelectorChildSetupAt.productInputs {W J jStar d H base stride moduli count active : ℕ}
    {x v y : Data (CanonicalNonrootRegisters d)} {row : InverseDescriptor}
    (h : CanonicalSelectorChildSetupAt W J jStar d H base stride moduli count row x v y) :
    let R := canonicalNonrootRegions base stride (d + 1)
    PreparedSelectorProductInputs (targetLength J jStar (d + 1)) R.scratch R.descriptors
      R.factors.descriptors active R.identity R.rank (queryCap J jStar (d + 1)) jStar
      (nonrootProductCountInput (y.comap (banks d).product) active) := by
  have hg (i : Fin 64) (hi : i ≠ 60) :
      (nonrootProductCountInput (y.comap (banks d).product) active).regs i =
        y.regs ((banks d).product i) := Data.set_regs_of_ne hi _
  exact ⟨(hg 56 (by decide)).trans (h.installed 10), (hg 57 (by decide)).trans (h.installed 11),
    (hg 58 (by decide)).trans (h.installed 12), (hg 59 (by decide)).trans (h.installed 13),
    Data.set_regs_self .., (hg 61 (by decide)).trans (h.installed 14),
    (hg 62 (by decide)).trans (h.installed 15), (hg 63 (by decide)).trans (h.installed 16),
    (hg 54 (by decide)).trans (h.installed 8), (hg 55 (by decide)).trans (h.installed 9)⟩

theorem CanonicalSelectorChildSetupAt.selectionInputs {W L J jStar d H base stride moduli count record answer : ℕ}
    {x v y : Data (CanonicalNonrootRegisters d)} {row : InverseDescriptor}
    (h : CanonicalSelectorChildSetupAt W J jStar d H base stride moduli count row x v y)
    (hr : x.regs ((banks d).selection 0) = record) (ha : x.regs ((banks d).selection 1) = answer)
    (hRecord : Fits W record) (hAnswer : Fits W answer)
    (hDigit : Fits W (2 ^ (depirLevelBounds J jStar (d + 1)).alphabetLog))
    (hShift : Fits W ((depirLevelBounds J jStar (d + 1)).alphabetLog * lagrangeWidth (J - (d + 1) * jStar)))
    (hEnd : Fits W (nonrootSliceBase base stride (d + 1) 12 + 2 * lagrangeWidth (J - (d + 1) * jStar)))
    (hBound : nonrootSliceBase base stride (d + 1) 12 + 2 * lagrangeWidth (J - (d + 1) * jStar) ≤ L) :
    NonrootTableProductSelection W L record answer (lagrangeWidth (J - (d + 1) * jStar))
      (depirLevelBounds J jStar (d + 1)).alphabetLog (nonrootSliceBase base stride (d + 1) 12)
      (y.comap (banks d).selection) :=
  ⟨h.record.trans hr, h.mask.trans ha, h.installed 0, h.installed 1, h.installed 2,
    hRecord, hAnswer, hDigit, hShift, hEnd, hBound⟩

theorem CanonicalSelectorChildSetupAt.factorRowsInputs
    {W L J jStar d H base stride moduli count width active limit : ℕ}
    {x v y : Data (CanonicalNonrootRegisters d)} {row : InverseDescriptor}
    (h : CanonicalSelectorChildSetupAt W J jStar d H base stride moduli count row x v y) :
    let level := d + 1
    let N := targetLength J jStar level
    let e := selectorDegree jStar level
    let cap := queryCap J jStar level
    let R := canonicalNonrootRegions base stride level
    CanonicalNonrootSliceRoom stride width N e cap limit →
    active ≤ width → active ≤ limit →
    Fits W (nonrootSliceBase base stride level 16) → nonrootSliceBase base stride level 16 ≤ L →
    SelectedFactorRowsInput W L active (TreeClient.maskLength N e) e R.factors
      (nonrootFactorCountInput (y.comap (banks d).rows) active) := by
  intro level N e cap R hRoom hw hl hf hb
  have hs := h.row_setup.factorRowsInputs hRoom hw hl hf hb
  have keep (i : Fin ((banks d).rowSize + 12)) (hi : i.val < 6) :
      (nonrootFactorCountInput (y.comap (banks d).rows) active).regs i =
        (nonrootFactorCountInput (v.comap (banks d).rows) active).regs i := by
    let cnt : Fin ((banks d).rowSize + 12) := ⟨1, by omega⟩
    change ((y.comap (banks d).rows).set cnt active).regs i = ((v.comap (banks d).rows).set cnt active).regs i
    by_cases he : i = cnt
    · rw [he, Data.set_regs_self, Data.set_regs_self]
    · rw [Data.set_regs_of_ne he, Data.set_regs_of_ne he]
      apply h.outer
      change 83 + i.val < 173
      omega
  exact ⟨(keep _ (by change 0 < 6; decide)).trans hs.source,
    (keep _ (by change 1 < 6; decide)).trans hs.count_eq,
    (keep _ (by change 2 < 6; decide)).trans hs.row, (keep _ (by change 3 < 6; decide)).trans hs.descriptor,
    (keep _ (by change 4 < 6; decide)).trans hs.stride_eq, (keep _ (by change 5 < 6; decide)).trans hs.cap_eq,
    hs.source_fit, hs.rows_fit, hs.descriptors_fit, hs.source_bound, hs.rows_bound, hs.descriptors_bound,
    hs.rows_source, hs.descriptors_source, hs.descriptors_rows, hs.scratch_source,
    hs.scratch_rows, hs.scratch_descriptors⟩

set_option maxRecDepth 2048 in
/-- The installed evaluator and the retained prefix initialize the genuine
factor's persistent state. The prepared factor bank is its initial model. -/
theorem CanonicalSelectorChildSetupAt.factor_state
    {W J jStar d H base stride moduli count : ℕ} {memory : ℕ → ℕ}
    {x v y : Data (CanonicalNonrootRegisters d)} {row : InverseDescriptor}
    (h : CanonicalSelectorChildSetupAt W J jStar d H base stride moduli count row x v y)
    (hHeader : SelectorHeaderReady (recursiveSelectorProviderSlots 7 (d + 1)).global
      (canonicalSelectorHeaderWords J jStar base stride H moduli)
      (canonicalSelectorProviderBase base stride) memory x) :
    let native := recursiveSelectorProviderSlots 7 d
    let j := J - d * jStar
    let depth := j - jStar
    let level := d + 1
    let data := y.comap (canonicalSelectorFactorMount d)
    CanonicalFactorState native (canonicalSelectorHeaderWords J jStar base stride H moduli) memory
      (canonicalSelectorProviderBase base stride) j jStar
      (prepComponentCandidateBase H J jStar count d + 1) moduli (canonicalSelectorSlice base stride level 3)
      (canonicalSelectorStackWords jStar depth) W base stride level (targetLength J jStar level)
      (canonicalSelectorEntryWorkspace base stride level jStar depth) data data := by
  intro native j depth level data
  have he := h.term.entry
  have hEntry : NonrootEntryArgsAt id jStar depth 0 (prepComponentCandidateBase H J jStar count d + 1)
      moduli (canonicalSelectorEntryWorkspace base stride level jStar depth)
      (canonicalSelectorSlice base stride level 3)
      (data.comap (recursiveSelectorUnitBank (recursiveSelectorFactorBanks native))) :=
    ⟨he.bottom, he.top, he.ordinal_eq, he.preorder_eq, he.modulus_eq, he.descriptors, he.frames, he.stream, he.stack_eq⟩
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, h.term.inputs, h.term.identity,
    ⟨⟨0, hEntry⟩, ⟨⟨?_, ?_⟩, h.installed 33, h.installed 34⟩, h.term.stack_fit⟩⟩
  · intro i
    fin_cases i
    · exact h.installed 35
    · exact h.installed 36
    · exact h.installed 37
    · exact h.installed 38
    · exact h.installed 39
    · exact h.installed 40
    · exact h.installed 41
  · intro a ha
    exact (h.frame a (Or.inl ha)).trans (hHeader.memory_eq a ha)

end DesignPIR.Lib.TreeServers
