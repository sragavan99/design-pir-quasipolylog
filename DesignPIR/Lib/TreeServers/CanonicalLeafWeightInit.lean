import DesignPIR.Lib.TreeServers.CanonicalLeafCallbackBanks

/-! Initialize the colex-digit decoder and the bounded decoding-weight sweep. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeClient TreeMain TwoServers

/-- The decoder's staged radices and digits both occupy scratch slice 4. -/
def canonicalLeafWeightRadixBase (H span : ℕ) : ℕ := H + 4 * span

def canonicalLeafWeightDigitBase (H span level : ℕ) : ℕ :=
  canonicalLeafWeightRadixBase H span + 7 * (level + 1)

abbrev canonicalLeafWeightDigitReg (depth : ℕ) :=
  canonicalLeafWeightDigitBank depth 19

private def leafWeightInitSources (depth : ℕ) : Fin 4 → Fin (canonicalLeafCallbackRegisters depth) :=
  let fold := canonicalLeafFoldBank depth
  let header := leafPreparationHeaderBank (canonicalLeafPreparationBanks depth)
  ![fold 10, fold 3, header 3, header 4]

private def leafWeightInitDestinations : Fin 4 → Fin 23 := ![0, 18, 14, 15]

private def leafWeightLoadCode (depth : ℕ) : Code Basis.standard (canonicalLeafCallbackRegisters depth) :=
  let digit := canonicalLeafWeightDigitBank depth
  copyBank (leafWeightInitSources depth) (digit ∘ leafWeightInitDestinations) (digit 0)

private def leafWeightAddressesCode (count : ℕ) : Code Basis.standard 23 :=
  .seq (.op (.bin .add 17 15 15)) <|
  .seq (.op (.bin .add 17 17 17)) <|
  .seq (.op (.bin .add 16 14 17)) <|
  .seq (.op (.const 19 (7 * count))) <|
  .seq (.op (.bin .add 19 16 19)) <|
  .seq (.op (.bin .add 12 16 15)) (.op (.bin .add 13 12 15))

private def leafWeightSweepLocalBank (depth : ℕ) : Fin 6 → Fin (canonicalLeafCallbackRegisters depth) :=
  let sweep := canonicalLeafWeightSweepBank depth
  let digit := canonicalLeafWeightDigitBank depth
  ![sweep 0, sweep 1, sweep 2, sweep 3, digit 12, digit 13]

private def leafWeightSweepLocalCode (count : ℕ) : Code Basis.standard 6 :=
  .seq (.op (.const 0 count)) <|
  .seq (.op (.const 1 1)) <|
  .seq (.op (.copy 2 4)) (.op (.copy 3 5))

/-- Use fold slots 10 and 3 for the stage and answer coordinate. The sweep's
row list and frontier begin at slices 5 and 6. -/
def canonicalLeafWeightInitCode (depth jStar level : ℕ) :
    Code Basis.standard (canonicalLeafCallbackRegisters depth) :=
  let digit := canonicalLeafWeightDigitBank depth
  let count := level + 1
  .seq (leafWeightLoadCode depth) <|
  .seq ((leafWeightAddressesCode count).rename digit) <|
  .seq ((leafWeightSweepLocalCode count).rename (leafWeightSweepLocalBank depth))
    ((leafWeightDigitsCode jStar count).rename digit)

def canonicalLeafWeightInitTime (J jStar level : ℕ) : ℕ :=
  20 + (leafWeightRadicesTime J jStar 0 (level + 1) + (8 * (level + 1) + 1))

private theorem leafWeight_digit_bank_injective (depth : ℕ) :
    (canonicalLeafWeightDigitBank depth).Injective := by
  intro i k h
  have hv : 460 + i.val = 460 + k.val := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel hv)

private theorem leafWeight_sweepLocal_val (depth : ℕ) (i : Fin 6) :
    (leafWeightSweepLocalBank depth i).val = (![483, 484, 485, 486, 472, 473] : Fin 6 → ℕ) i := by
  fin_cases i <;> rfl

private theorem leafWeight_sweepLocal_injective (depth : ℕ) : (leafWeightSweepLocalBank depth).Injective := by
  intro i k he
  have hv := congrArg Fin.val he
  rw [leafWeight_sweepLocal_val, leafWeight_sweepLocal_val] at hv
  exact (by decide : Function.Injective (![483, 484, 485, 486, 472, 473] : Fin 6 → ℕ)) hv

private theorem leaf_weight_addresses_execBounded {W L J answer H span level : ℕ} {x : Data 23}
    (hJ : x.regs 0 = J) (hAnswer : x.regs 18 = answer)
    (hH : x.regs 14 = H) (hSpan : x.regs 15 = span)
    (hRoom : 8 * (level + 1) ≤ span) (hFit : Fits W (H + 6 * span)) :
    ∃ y, ExecBounded W L (leafWeightAddressesCode (level + 1)) x y 7 ∧
      y.regs 0 = J ∧ y.regs 18 = answer ∧
      y.regs 16 = canonicalLeafWeightRadixBase H span ∧
      y.regs 19 = canonicalLeafWeightDigitBase H span level ∧
      y.regs 12 = H + 5 * span ∧ y.regs 13 = H + 6 * span ∧ y.mem = x.mem := by
  have h2 : Fits W (span + span) := hFit.of_le (by omega)
  have h4 : Fits W (span + span + (span + span)) := hFit.of_le (by omega)
  have hTable : Fits W (H + (span + span + (span + span))) := hFit.of_le (by omega)
  have hSize : Fits W (7 * (level + 1)) := hFit.of_le (by omega)
  have hDigits : Fits W (H + (span + span + (span + span)) + 7 * (level + 1)) := hFit.of_le (by omega)
  have hLeft : Fits W (H + (span + span + (span + span)) + span) := hFit.of_le (by omega)
  have hRight : Fits W (H + (span + span + (span + span)) + span + span) := hFit.of_le (by omega)
  obtain ⟨y, hy, hPost⟩ : ∃ y, ExecWithin W (leafWeightAddressesCode (level + 1)) x y 7 ∧
      y.regs 0 = J ∧ y.regs 18 = answer ∧
      y.regs 16 = canonicalLeafWeightRadixBase H span ∧
      y.regs 19 = canonicalLeafWeightDigitBase H span level ∧
      y.regs 12 = H + 5 * span ∧ y.regs 13 = H + 6 * span ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold leafWeightAddressesCode
    wram_exec [hH, hSpan, h2, h4, hTable, hSize, hDigits, hLeft, hRight]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · wram_simp [hJ]
    · wram_simp [hAnswer]
    all_goals
      wram_simp [hH, hSpan, canonicalLeafWeightRadixBase, canonicalLeafWeightDigitBase]
      omega
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold leafWeightAddressesCode; repeat constructor) hy, hPost⟩

private theorem leaf_weight_sweep_local_execBounded {W L count left frontier : ℕ} {x : Data 6}
    (hCount : Fits W count) (hOne : Fits W 1) (hLeft : x.regs 4 = left) (hFrontier : x.regs 5 = frontier) :
    ∃ y, ExecBounded W L (leafWeightSweepLocalCode count) x y 4 ∧
      y.regs 0 = count ∧ y.regs 1 = 1 ∧ y.regs 2 = left ∧ y.regs 3 = frontier ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hPost⟩ : ∃ y, ExecWithin W (leafWeightSweepLocalCode count) x y 4 ∧
      y.regs 0 = count ∧ y.regs 1 = 1 ∧ y.regs 2 = left ∧ y.regs 3 = frontier ∧ y.mem = x.mem := by
    apply WP.exists_execWithin
    unfold leafWeightSweepLocalCode
    wram_exec [hCount, hOne]
    wram_simp [hLeft, hFrontier]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold leafWeightSweepLocalCode; repeat constructor) hy, hPost⟩

/-- Postcondition of the outer weight initializer. The four sweep inputs and
the colex digits are ready, and the frame excludes every other region. -/
structure CanonicalLeafWeightInitAt (depth J jStar level H span answer : ℕ)
    (x y : Data (canonicalLeafCallbackRegisters depth)) : Prop where
  count : y.regs (canonicalLeafWeightSweepBank depth 0) = level + 1
  one : y.regs (canonicalLeafWeightSweepBank depth 1) = 1
  base : y.regs (canonicalLeafWeightSweepBank depth 2) = H + 5 * span
  frontier : y.regs (canonicalLeafWeightSweepBank depth 3) = H + 6 * span
  digitBase : y.regs (canonicalLeafWeightDigitReg depth) = canonicalLeafWeightDigitBase H span level
  digits : Block.HoldsList (canonicalLeafWeightDigitBase H span level)
    (List.ofFn (answerMonomialDigit J jStar (level + 1) answer)) y.mem
  digits_below_base : canonicalLeafWeightDigitBase H span level + (level + 1) ≤ H + 5 * span
  rows_below_frontier : H + 5 * span + (level + 1) ≤ H + 6 * span
  mem_frame : FrameWords x y (canonicalLeafWeightRadixBase H span) span
  reg_frame : ∀ i, (∀ k, canonicalLeafWeightDigitBank depth k ≠ i) →
    (∀ k, canonicalLeafWeightSweepBank depth k ≠ i) → y.regs i = x.regs i

private theorem leaf_weight_init_source_separate (depth : ℕ) (i : Fin 4) (k : Fin 23) :
    leafWeightInitSources depth i ≠ canonicalLeafWeightDigitBank depth k := by
  intro he
  have hv := congrArg Fin.val he
  fin_cases i
  · change 10 = 460 + k.val at hv
    omega
  · change 3 = 460 + k.val at hv
    omega
  · change 212 = 460 + k.val at hv
    omega
  · change 213 = 460 + k.val at hv
    omega

private theorem leaf_weight_init_digit_ne_sweep (depth : ℕ) (i : Fin 23) (k : Fin 11) :
    canonicalLeafWeightDigitBank depth i ≠ canonicalLeafWeightSweepBank depth k := by
  intro he
  have hv : 460 + i.val = 483 + k.val := congrArg Fin.val he
  omega

private theorem leaf_weight_init_sweep_local_ne_digit_input (depth : ℕ) (i : Fin 6) {k : Fin 23}
    (h12 : k ≠ 12) (h13 : k ≠ 13) :
    leafWeightSweepLocalBank depth i ≠ canonicalLeafWeightDigitBank depth k := by
  intro he
  fin_cases i
  · exact leaf_weight_init_digit_ne_sweep depth k 0 he.symm
  · exact leaf_weight_init_digit_ne_sweep depth k 1 he.symm
  · exact leaf_weight_init_digit_ne_sweep depth k 2 he.symm
  · exact leaf_weight_init_digit_ne_sweep depth k 3 he.symm
  · exact h12 ((leafWeight_digit_bank_injective depth he).symm)
  · exact h13 ((leafWeight_digit_bank_injective depth he).symm)

/-- Run the initializer from the fold and prefix header. All address arithmetic
and both writable blocks fit below the sweep's initial frontier. -/
theorem canonical_leaf_weight_init_execBounded
    {depth W L J jStar level H span answer : ℕ}
    {x : Data (canonicalLeafCallbackRegisters depth)}
    (hJ : x.regs (canonicalLeafFoldBank depth 10) = J)
    (hAnswer : x.regs (canonicalLeafFoldBank depth 3) = answer)
    (hH : x.regs (leafPreparationHeaderBank (canonicalLeafPreparationBanks depth) 3) = H)
    (hSpan : x.regs (leafPreparationHeaderBank (canonicalLeafPreparationBanks depth) 4) = span)
    (hStage : (level + 1) * jStar ≤ J)
    (hSizes : ∀ i < level + 1, MessageDimensionsFit W J jStar i)
    (hRoot : Fits W (2 ^ (J + 1))) (hAnswerBound : answer < outputCount J jStar (level + 1))
    (hRoom : 8 * (level + 1) ≤ span)
    (hFit : Fits W (H + 6 * span)) (hBelow : H + 6 * span ≤ L) :
    ∃ y, ExecBounded W L (canonicalLeafWeightInitCode depth jStar level) x y
        (canonicalLeafWeightInitTime J jStar level) ∧
      CanonicalLeafWeightInitAt depth J jStar level H span answer x y := by
  let digit := canonicalLeafWeightDigitBank depth
  let sweep := canonicalLeafWeightSweepBank depth
  let table := canonicalLeafWeightRadixBase H span
  let dest := canonicalLeafWeightDigitBase H span level
  let count := level + 1
  have hEnd : dest + count ≤ table + span := by
    unfold dest count canonicalLeafWeightDigitBase
    omega
  have hDigitBank := leafWeight_digit_bank_injective depth
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (leafWeightInitSources depth) (digit ∘ leafWeightInitDestinations) (digit 0)
    (hDigitBank.comp (by decide)) (fun i _ => leaf_weight_init_source_separate depth i _) W L x
  obtain ⟨b, hb, ⟨hbJ, hbAnswer, hbTable, hbDest, hbLeft, hbFrontier, hbMem⟩, hbFrame⟩ :=
    execBounded_rename_post (x := a) hDigitBank
      (leaf_weight_addresses_execBounded ((haCopy 0).trans hJ) ((haCopy 1).trans hAnswer)
        ((haCopy 2).trans hH) ((haCopy 3).trans hSpan) hRoom hFit)
  have hCount : Fits W count := hFit.of_le (by dsimp only [count]; omega)
  have hOne : Fits W 1 := hCount.of_le (Nat.le_add_left ..)
  obtain ⟨c, hc, ⟨hcCount, hcOne, hcLeft, hcFrontier, hcMem⟩, hcFrame⟩ :=
    execBounded_rename_post (x := b) (leafWeight_sweepLocal_injective depth)
      (leaf_weight_sweep_local_execBounded hCount hOne
        (show (b.comap (leafWeightSweepLocalBank depth)).regs 4 = H + 5 * span from hbLeft)
        (show (b.comap (leafWeightSweepLocalBank depth)).regs 5 = H + 6 * span from hbFrontier))
  have hcDigit (k : Fin 23) (h12 : k ≠ 12) (h13 : k ≠ 13) : c.regs (digit k) = b.regs (digit k) :=
    hcFrame _ (fun i => leaf_weight_init_sweep_local_ne_digit_input depth i h12 h13)
  have hTableEnd : table + 7 * count = dest := rfl
  have hLimit : table + span ≤ H + 6 * span := by
    unfold table canonicalLeafWeightRadixBase
    omega
  have hdigs := leaf_weight_digits_execBounded (x := c.comap digit) hStage
    ((hcDigit 0 (by decide) (by decide)).trans hbJ)
    ((hcDigit 16 (by decide) (by decide)).trans hbTable)
    ((hcDigit 18 (by decide) (by decide)).trans hbAnswer)
    ((hcDigit 19 (by decide) (by decide)).trans hbDest)
    hSizes hRoot ((hSizes level (by omega)).answer.of_le hAnswerBound.le) hAnswerBound
    (hFit.of_le (by omega)) (by omega) (hFit.of_le (hEnd.trans hLimit))
    (hEnd.trans (hLimit.trans hBelow)) (Or.inl hTableEnd.le)
  obtain ⟨y, hy, ⟨hyBase, hyDigits, hyMem⟩, hyFrame⟩ :=
    execBounded_rename_post (x := c) hDigitBank hdigs
  have hySweep (k : Fin 11) : y.regs (sweep k) = c.regs (sweep k) :=
    hyFrame _ (fun i => leaf_weight_init_digit_ne_sweep depth i k)
  have hBefore : c.mem = x.mem := hcMem.trans (hbMem.trans haMem)
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono ?_, ?_⟩
  · unfold canonicalLeafWeightInitTime
    omega
  refine ⟨(hySweep 0).trans hcCount, (hySweep 1).trans hcOne, (hySweep 2).trans hcLeft,
    (hySweep 3).trans hcFrontier, hyBase, hyDigits, ?_, by omega, ?_, ?_⟩
  · simpa only [dest, table, count, canonicalLeafWeightRadixBase, Nat.add_assoc,
      show 4 * span + span = 5 * span by omega] using hEnd
  · intro addr hout
    have hTable : OutsideWords table (7 * count) addr := hout.imp id (fun h => by omega)
    have hDest : OutsideWords dest count addr := hout.imp (fun h => by omega) (hEnd.trans)
    exact (hyMem addr hTable hDest).trans (congrFun hBefore addr)
  · intro k hDigit hSweep
    have hLocal (i : Fin 6) : leafWeightSweepLocalBank depth i ≠ k := by
      fin_cases i
      · exact hSweep 0
      · exact hSweep 1
      · exact hSweep 2
      · exact hSweep 3
      · exact hDigit 12
      · exact hDigit 13
    exact (hyFrame k hDigit).trans ((hcFrame k hLocal).trans ((hbFrame k hDigit).trans
      (haFrame k (fun i => hDigit (leafWeightInitDestinations i)))))


theorem CanonicalLeafWeightInitAt.mem_before {depth J jStar level H span answer : ℕ}
    {x y : Data (canonicalLeafCallbackRegisters depth)}
    (h : CanonicalLeafWeightInitAt depth J jStar level H span answer x y)
    {a : ℕ} (ha : a < H + 4 * span) : y.mem a = x.mem a :=
  h.mem_frame _ (Or.inl ha)

theorem CanonicalLeafWeightInitAt.mem_after {depth J jStar level H span answer : ℕ}
    {x y : Data (canonicalLeafCallbackRegisters depth)}
    (h : CanonicalLeafWeightInitAt depth J jStar level H span answer x y)
    {a : ℕ} (ha : H + 5 * span ≤ a) : y.mem a = x.mem a :=
  h.mem_frame _ (Or.inr (by unfold canonicalLeafWeightRadixBase; omega))

private theorem CanonicalLeafWeightInitAt.reg_before {depth J jStar level H span answer : ℕ}
    {x y : Data (canonicalLeafCallbackRegisters depth)}
    (h : CanonicalLeafWeightInitAt depth J jStar level H span answer x y)
    {i : Fin (canonicalLeafCallbackRegisters depth)} (hi : i.val < 460) : y.regs i = x.regs i := by
  apply h.reg_frame
  · intro k he
    have hv : 460 + k.val = i.val := congrArg Fin.val he
    omega
  · intro k he
    have hv : 483 + k.val = i.val := congrArg Fin.val he
    omega

private theorem CanonicalLeafWeightInitAt.reg_after {depth J jStar level H span answer : ℕ}
    {x y : Data (canonicalLeafCallbackRegisters depth)}
    (h : CanonicalLeafWeightInitAt depth J jStar level H span answer x y)
    {i : Fin (canonicalLeafCallbackRegisters depth)} (hi : 494 ≤ i.val) : y.regs i = x.regs i := by
  apply h.reg_frame
  · intro k he
    have hv : 460 + k.val = i.val := congrArg Fin.val he
    omega
  · intro k he
    have hv : 483 + k.val = i.val := congrArg Fin.val he
    omega

/-- Initialization also keeps every ancestor scalar in slice 2. -/
theorem CanonicalLeafWeightInitAt.ancestorRows {depth n J jStar level H span answer slot : ℕ}
    {x y : Data (canonicalLeafCallbackRegisters depth)}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    (h : CanonicalLeafWeightInitAt depth J jStar level H span answer x y)
    (rows : CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span slot x.mem)
    (hRoom : level * truncationBlocks J jStar ≤ span) :
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span slot y.mem :=
  rows.frame_slice hRoom (fun _ _ hi => h.mem_before (by omega))

/-- The common leaf prefix, its accepted ancestors and the packed summaries all
survive the decoder initialization, so the bounded weight sweep can follow it. -/
theorem canonical_leaf_weight_init_preserving_execBounded
    {depth W L n jStar j level H span summaryBase : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n (firstTreeStage n) jStar level j}
    (hj : jStar < j) (hLevel : level ≤ depth)
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)}
    {origin x : Data (canonicalLeafCallbackRegisters depth)}
    (hx : LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
      (canonicalLeafPreparationBanks depth) trunc hStar i origin x)
    (hSummary : LeafTerminalSummariesAt u cfg hj query κ p
      (canonicalLeafSummaryBank depth level hLevel 0) (canonicalLeafSummaryBank depth level hLevel 1)
      summaryBase x)
    (hW : 0 < W) (hStage : (level + 1) * jStar ≤ firstTreeStage n)
    (hSizes : ∀ k < level + 1, MessageDimensionsFit W (firstTreeStage n) jStar k)
    (hRoot : Fits W (2 ^ (firstTreeStage n + 1)))
    (hRoom : 8 * (level + 1) ≤ span) (hFit : Fits W (H + 6 * span)) (hBelow : H + 6 * span ≤ L)
    (hScratch : answerLeafScratchBase mode W n jStar level ≤ H + 4 * span)
    (hWork : prepComponentWorkspaceEnd H (firstTreeStage n) jStar (level + 1) ≤ H + span)
    (hTable : firstTreeStage n + 1 ≤ span) (hSummaryAfter : H + 5 * span ≤ summaryBase) :
    ∃ y, ExecBounded W L (canonicalLeafWeightInitCode depth jStar level) x y
        (canonicalLeafWeightInitTime (firstTreeStage n) jStar level) ∧
      LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
        (canonicalLeafPreparationBanks depth) trunc hStar i origin y ∧
      LeafTerminalSummariesAt u cfg hj query κ p
        (canonicalLeafSummaryBank depth level hLevel 0) (canonicalLeafSummaryBank depth level hLevel 1)
        summaryBase y ∧
      CanonicalLeafWeightInitAt depth (firstTreeStage n) jStar level H span i.modNat.val x y := by
  obtain ⟨y, hy, hInit⟩ := canonical_leaf_weight_init_execBounded
    hx.fold.input_frame.registers.stage hx.fold.coordinate hx.prepared.header.scratchBase hx.prepared.header.sliceWidth
    hStage hSizes hRoot i.modNat.isLt hRoom hFit hBelow
  have hFold (k : Fin 64) : y.regs (canonicalLeafFoldBank depth k) = x.regs (canonicalLeafFoldBank depth k) :=
    hInit.reg_before (show 0 + k.val < 460 by omega)
  have hWorkReg (k : Fin 166) : y.regs (canonicalLeafPrefixBank depth k) = x.regs (canonicalLeafPrefixBank depth k) :=
    hInit.reg_before (show 65 + k.val < 460 by omega)
  have hComp : y.regs (canonicalLeafComponentReg depth) = x.regs (canonicalLeafComponentReg depth) :=
    hInit.reg_before (show (64 : ℕ) < 460 by decide)
  have hSummaryReg (k : Fin (leafPackedOracleRegisters level + 180)) :
      y.regs (canonicalLeafSummaryBank depth level hLevel k) = x.regs (canonicalLeafSummaryBank depth level hLevel k) :=
    hInit.reg_after (show 494 ≤ 552 + k.val by omega)
  have hyFold := hx.fold.frame_scratch hW (fun k _ => hFold k)
    (fun a ha => hInit.mem_before (ha.trans_le hScratch))
  have hyPrepared := hx.prepared.frame_slices hWork hTable (fun _ => hWorkReg _) (fun _ => hWorkReg _)
    (fun a ha => hInit.mem_before (by omega))
  have hyValid : y.regs (leafPreparationValidityReg (canonicalLeafPreparationBanks depth)) = 1 :=
    (hWorkReg _).trans hx.valid
  exact ⟨y, hy, ⟨hyFold, hComp.trans hx.component, hyValid, hyPrepared⟩,
    hSummary.frame (hSummaryReg 0) (hSummaryReg 1)
      (fun _ ha _ => hInit.mem_after (hSummaryAfter.trans ha)), hInit⟩

end DesignPIR.Lib.TreeServers
