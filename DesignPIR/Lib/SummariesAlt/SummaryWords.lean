import DesignPIR.Lib.Summaries.PathEvaluation
import DesignPIR.Lib.TwoBuild.Summary
import DesignPIR.Lib.TreeBuild.Leaf
import DesignPIR.Lib.RamKit.FieldBasis
import DesignPIR.Lib.Tables.TabulateLoops
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Construct one packed query summary word for each terminal, in terminal order. -/

namespace DesignPIR.Lib.SummariesAlt

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Summaries DesignPIR.Lib.Tables Finset RamKit

/-- A terminal summary puts the first table coordinate at the least significant end. -/
noncomputable def packedSummaryWord {jStar N : ℕ} (entry : Fin N → StageField jStar) : ℕ :=
  ∑ i : Fin N, stageWord jStar (entry i) * 2 ^ (stageFieldDegree jStar * i.val)

/-- The terminal array is independent of how an enclosing lookup numbers summary tuples. -/
def SummaryWordsAt {d N jStar : ℕ} (base : ℕ) (entries : Fin d → Fin N → StageField jStar)
    (mem : ℕ → ℕ) : Prop :=
  ∀ ν : Fin d, mem (base + ν.val) = packedSummaryWord (entries ν)

theorem word_of_bits_eq_two_bit_code {μ : ℕ} (h : Bits μ) :
    wordOfBits h = (TwoBuild.bitCode h).val := by rw [TwoBuild.bitCode_val]; rfl

theorem word_of_bits_eq_tree_summary_code {μ : ℕ} (h : Bits μ) :
    wordOfBits h = (TreeBuild.leafSummaryCode h).val := rfl

section Frozen

variable {Alphabet : Type} [Fintype Alphabet] {j jStar N : ℕ}

/-- The packed field words equal the canonical summary bits when the table coordinates
are contiguous subwords and every unused slot vanishes. -/
theorem packed_summary_word_eq_wordOfBits
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N)
    (layout : BlockSummaryLayout Alphabet jStar)
    (hlayout : ∀ c i, (layout (c, i)).val = i.val + stageFieldDegree jStar * (coord c).val)
    (entry : Fin N → StageField jStar) (h : Bits (summaryLength jStar (Fintype.card Alphabet)))
    (hslots : ∀ c i, h (layout (c, i)) = (stageFieldBasis jStar).coord i (entry (coord c)))
    (hzero : ∀ i, i ∉ Set.range layout → h i = 0) :
    packedSummaryWord entry = wordOfBits h := by
  classical
  let f (i : Fin (summaryLength jStar (Fintype.card Alphabet))) := (h i).val * 2 ^ i.val
  have hsum : (∑ i ∈ univ.map layout, f i) = ∑ i, f i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hout : i ∉ Set.range layout := by simpa only [mem_map, mem_univ, true_and, Set.mem_range] using hi
    simp [f, hzero i hout]
  change _ = ∑ i, f i
  rw [← hsum, sum_map]
  change _ = ∑ p, f (layout p)
  rw [Fintype.sum_prod_type (fun p => f (layout p))]
  have hf (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) :
      (∑ i, f (layout (c, i))) =
        stageWord jStar (entry (coord c)) * 2 ^ (stageFieldDegree jStar * (coord c).val) := by
    unfold stageWord wordOfBits
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    change (h (layout (c, i))).val * 2 ^ (layout (c, i)).val =
      ((stageFieldBasis jStar).repr (entry (coord c)) i).val * 2 ^ i.val *
        2 ^ (stageFieldDegree jStar * (coord c).val)
    rw [hslots, hlayout, pow_add, Nat.mul_assoc]
    rfl
  simp_rw [hf]
  exact (coord.sum_comp (fun i => stageWord jStar (entry i) * 2 ^ (stageFieldDegree jStar * i.val))).symm

/-- The number of occupied bits fits the specified summary length. -/
theorem summary_words_width_le
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N)
    (layout : BlockSummaryLayout Alphabet jStar) :
    stageFieldDegree jStar * N ≤ summaryLength jStar (Fintype.card Alphabet) := by
  have h := Fintype.card_le_of_injective _ layout.injective
  rw [Fintype.card_prod, Fintype.card_congr coord, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Nat.mul_comm] at h
  exact h

/-- The canonical ordinal row of field entries for the frozen summary family. -/
noncomputable def summaryEntryRows {labels : TruncationLabels j jStar}
    (diamond : Alphabet) (data : TruncationData labels) (p : TabulationPair Alphabet labels)
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N) :
    Fin (truncationBlocks j jStar) → Fin N → StageField jStar :=
  fun ν t => summaryEntry diamond data p ν (coord.symm t) Y

/-- At the frozen layout, the exact field-entry row encodes the binary summary in one word. -/
theorem packed_summary_entry_rows_eq {labels : TruncationLabels j jStar}
    (diamond : Alphabet) {data : TruncationData labels} {S : BlockSummaryFamily Alphabet labels}
    {layout : BlockSummaryLayout Alphabet jStar} (hs : IsSummaryLayout data S layout)
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N)
    (hlayout : ∀ c i, (layout (c, i)).val = i.val + stageFieldDegree jStar * (coord c).val)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    packedSummaryWord (summaryEntryRows diamond data p Y coord ν) =
      wordOfBits ((S p ν).summarize Y) := by
  apply packed_summary_word_eq_wordOfBits coord layout hlayout
  · intro c i
    simpa only [summaryEntryRows, Equiv.symm_apply_apply] using summary_summarize_slot diamond hs p ν c i Y
  · exact (hs p ν).2.2 Y

omit [Fintype Alphabet] in
open Classical in
/-- The field-valued callback for a capped coordinate evaluates the path plan at the
completion of its active letters. Inconsistent active letters give the zero field word. -/
theorem summary_entry_rows_eq_path_plan {labels : TruncationLabels j jStar}
    (diamond : Alphabet) {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N) (i : Fin N) :
    let c := coord.symm i
    let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
      ((labels.path p.1).terminalEmbedding ν)
    summaryEntryRows diamond data p Y coord ν i = if wordConsistent φ p.2 c.2 then
      let z := completeWord diamond p.2 φ c.2
      (pathEntryPlan construction p.1 ν c.1).eval
        (cast (congrArg StageEntries construction.stage_eq.symm) (EntryVector.ofBinary (tableRead Y z)))
    else 0 := by
  simp only [summaryEntryRows, summaryEntry, eval_pathEntryPlan hc hd]

end Frozen

section Runtime

/-- The terminal and table-coordinate ordinals go to separate callback registers. -/
structure SummaryWordsSlots (r : ℕ) where
  terminal : Fin r
  coordinate : Fin r
  result : Fin r
  arguments_distinct : terminal ≠ coordinate

/-- The packer reserves its first ten registers and embeds the supplied entry routine after them. -/
def summaryWordsBank (r : ℕ) (q : Fin r) : Fin (r + 10) :=
  ⟨q.val + 10, Nat.add_lt_add_right q.isLt 10⟩

theorem summary_words_bank_injective (r : ℕ) : Function.Injective (summaryWordsBank r) := by
  intro a b h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

private def summaryReg (r : ℕ) (q : Fin 10) : Fin (r + 10) :=
  ⟨q.val, by have := q.isLt; omega⟩

private theorem summary_reg_bank_ne {r : ℕ} (q : Fin 10) (k : Fin r) :
    summaryWordsBank r k ≠ summaryReg r q := by
  intro h
  have e : k.val + 10 = q.val := congrArg (fun i : Fin (r + 10) => i.val) h
  have := q.isLt
  omega

private theorem summary_reg_set {r : ℕ} (x : Data (r + 10)) (i j : Fin 10) (v : ℕ) :
    (x.set (summaryReg r i) v).regs (summaryReg r j) =
      if j = i then v else x.regs (summaryReg r j) := by
  split
  · rename_i h
    subst j
    exact Data.set_regs_self ..
  · rename_i h
    exact Data.set_regs_of_ne (i := summaryReg r i) (j := summaryReg r j)
      (fun e => h (Fin.ext (congrArg (fun t : Fin (r + 10) => t.val) e))) v

private theorem summary_reg_comap_set {r : ℕ} (x : Data (r + 10)) (i : Fin 10) (v : ℕ) :
    (x.set (summaryReg r i) v).comap (summaryWordsBank r) = x.comap (summaryWordsBank r) :=
  Data.comap_set_of_forall_ne _ _ _ (summary_reg_bank_ne i)

private abbrev wordsBase {r : ℕ} : Fin (r + 10) := summaryReg r 0
private abbrev wordsCount {r : ℕ} : Fin (r + 10) := summaryReg r 1
private abbrev coordCount {r : ℕ} : Fin (r + 10) := summaryReg r 2
private abbrev fieldWidth {r : ℕ} : Fin (r + 10) := summaryReg r 3
private abbrev terminalIndex {r : ℕ} : Fin (r + 10) := summaryReg r 4
private abbrev coordinateIndex {r : ℕ} : Fin (r + 10) := summaryReg r 5
private abbrev wordAcc {r : ℕ} : Fin (r + 10) := summaryReg r 6
private abbrev wordShift {r : ℕ} : Fin (r + 10) := summaryReg r 7
private abbrev wordOne {r : ℕ} : Fin (r + 10) := summaryReg r 8
private abbrev wordTemp {r : ℕ} : Fin (r + 10) := summaryReg r 9

private def summaryWordsInit {r : ℕ} : Code Basis.standard (r + 10) :=
  ram[wordOne ← #1; terminalIndex ← #0]

private def summaryWordInit {r : ℕ} : Code Basis.standard (r + 10) :=
  ram[coordinateIndex ← #0; wordAcc ← #0; wordShift ← #0]

private def summaryWordEntry {r : ℕ} (call : Code Basis.standard r)
    (slots : SummaryWordsSlots r) : Code Basis.standard (r + 10) :=
  let terminal := summaryWordsBank r slots.terminal
  let coordinate := summaryWordsBank r slots.coordinate
  let result := summaryWordsBank r slots.result
  ram[
    terminal ← terminalIndex; coordinate ← coordinateIndex; ⟪call.rename (summaryWordsBank r)⟫;
    wordTemp ← result <<< wordShift; wordAcc ← wordAcc + wordTemp;
    wordShift ← wordShift + fieldWidth; coordinateIndex ← coordinateIndex + wordOne
  ]

private def summaryWordsStore {r : ℕ} : Code Basis.standard (r + 10) :=
  ram[wordTemp ← wordsBase + terminalIndex; *wordTemp ← wordAcc; terminalIndex ← terminalIndex + wordOne]

private def summaryWordTerminal {r : ℕ} (call : Code Basis.standard r)
    (slots : SummaryWordsSlots r) : Code Basis.standard (r + 10) :=
  .seq summaryWordInit
    (.seq (.loop (.lt coordinateIndex coordCount) (summaryWordEntry call slots)) summaryWordsStore)

/-- Inputs 0–3 are the output base, terminal count, table-coordinate count, and field
width. Each terminal's packed summary is written once at its array position. -/
def summaryWordsCode {r : ℕ} (call : Code Basis.standard r)
    (slots : SummaryWordsSlots r) : Code Basis.standard (r + 10) :=
  .seq summaryWordsInit (.loop (.lt terminalIndex wordsCount) (summaryWordTerminal call slots))

/-- Each callback returns the exact field word for the supplied ordinals. Its own
workspace is framed separately and its ready state survives writes to the output array. -/
structure SummaryWordsCallback {r d N jStar : ℕ} (W L cost base scratch scratchWords : ℕ)
    (call : Code Basis.standard r) (slots : SummaryWordsSlots r)
    (entries : Fin d → Fin N → StageField jStar) (ready : Data r → Prop) : Prop where
  exec : ∀ (x : Data r) (ν : Fin d) (i : Fin N), ready x →
    ∃ y, ExecBounded W L call ((x.set slots.terminal ν.val).set slots.coordinate i.val) y cost ∧
      y.regs slots.result = stageWord jStar (entries ν i) ∧ ready y ∧ FrameWords x y scratch scratchWords
  store : ∀ (x : Data r) {a v : ℕ}, ready x → base ≤ a → a < base + d → Fits W v → ready (x.write a v)

/-- The callback scratch and terminal output are the only writable intervals. -/
def SummaryWordsFrame {r : ℕ} (x y : Data r) (base d scratch scratchWords : ℕ) : Prop :=
  ∀ a, OutsideWords base d a → OutsideWords scratch scratchWords a → y.mem a = x.mem a

/-- One call per terminal and table coordinate, plus the shifts, stores and loop control. -/
def summaryWordsTime (d N cost : ℕ) : ℕ :=
  d * (N * (cost + 8) + 10) + 4

private noncomputable def summaryWordPrefix {jStar N : ℕ} (entry : Fin N → StageField jStar)
    (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if hi : i < N then stageWord jStar (entry ⟨i, hi⟩) * 2 ^ (stageFieldDegree jStar * i) else 0

private theorem summary_word_prefix_succ {jStar N : ℕ} (entry : Fin N → StageField jStar) (i : Fin N) :
    summaryWordPrefix entry (i.val + 1) = summaryWordPrefix entry i.val +
      (stageWord jStar (entry i) <<< (stageFieldDegree jStar * i.val)) := by
  simp only [summaryWordPrefix, sum_range_succ, dite_eq_left i.isLt, Nat.shiftLeft_eq]

private theorem summary_word_prefix_lt {jStar N : ℕ} (entry : Fin N → StageField jStar) (k : ℕ)
    (hk : k ≤ N) : summaryWordPrefix entry k < 2 ^ (stageFieldDegree jStar * k) := by
  induction k with
  | zero => simp [summaryWordPrefix]
  | succ k ih =>
    let i : Fin N := ⟨k, by omega⟩
    rw [summary_word_prefix_succ entry i, Nat.mul_succ, pow_add, Nat.shiftLeft_eq]
    have hentry := stage_word_lt jStar (entry i)
    have hmul := Nat.mul_le_mul_right (2 ^ (stageFieldDegree jStar * k)) (Nat.succ_le_of_lt hentry)
    rw [Nat.succ_mul, Nat.mul_comm (2 ^ (stageFieldDegree jStar))] at hmul
    have hprev := ih (by omega)
    change summaryWordPrefix entry k + stageWord jStar (entry i) * 2 ^ (stageFieldDegree jStar * k) <
      2 ^ (stageFieldDegree jStar * k) * 2 ^ stageFieldDegree jStar
    omega

private theorem summary_word_prefix_full {jStar N : ℕ} (entry : Fin N → StageField jStar) :
    summaryWordPrefix entry N = packedSummaryWord entry := by
  unfold summaryWordPrefix packedSummaryWord
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => dite_eq_left i.isLt

private theorem summary_width_fits {W jStar N : ℕ} (hW : stageFieldDegree jStar * N ≤ W)
    {i : ℕ} (hi : i ≤ N) : Fits W (stageFieldDegree jStar * i) :=
  ((Nat.mul_le_mul_left _ hi).trans hW).trans_lt Nat.lt_two_pow_self

private theorem summary_prefix_fits {W jStar N : ℕ} {entry : Fin N → StageField jStar}
    (hW : stageFieldDegree jStar * N ≤ W) {i : ℕ} (hi : i ≤ N) :
    Fits W (summaryWordPrefix entry i) :=
  (summary_word_prefix_lt entry _ hi).trans_le (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ hi).trans hW))

private theorem summary_bin {r W L : ℕ} {x : Data r} {op : BinOp} {d a b : Fin r} {n : ℕ}
    (he : op.eval (x.regs a) (x.regs b) = n) (hf : Fits W n) :
    ExecBounded W L (.op (.bin op d a b)) x (x.set d n) 1 := by
  have h := ExecBounded.bin (L := L) (d := d) (f := op) (i := a) (j := b) (he.symm ▸ hf)
  rw [he] at h
  exact h

private structure SummaryWordsFixed {r : ℕ} (base d N width : ℕ) (x : Data (r + 10)) : Prop where
  base_eq : x.regs wordsBase = base
  terminals_eq : x.regs wordsCount = d
  coordinates_eq : x.regs coordCount = N
  width_eq : x.regs fieldWidth = width
  one_eq : x.regs wordOne = 1

private theorem summary_word_entry_exec {r W L base d N jStar cost scratch scratchWords : ℕ}
    {x : Data (r + 10)} {call : Code Basis.standard r} {slots : SummaryWordsSlots r}
    {entries : Fin d → Fin N → StageField jStar} {ready : Data r → Prop}
    (h : SummaryWordsCallback W L cost base scratch scratchWords call slots entries ready)
    (hW : stageFieldDegree jStar * N ≤ W)
    (ν : Fin d) (i : Fin N)
    (hf : SummaryWordsFixed base d N (stageFieldDegree jStar) x)
    (hx : ready (x.comap (summaryWordsBank r)))
    (ht : x.regs terminalIndex = ν.val) (hi : x.regs coordinateIndex = i.val)
    (ha : x.regs wordAcc = summaryWordPrefix (entries ν) i.val)
    (hs : x.regs wordShift = stageFieldDegree jStar * i.val) :
    ∃ y, ExecBounded W L (summaryWordEntry call slots) x y (cost + 6) ∧
      SummaryWordsFixed base d N (stageFieldDegree jStar) y ∧
      y.regs terminalIndex = ν.val ∧ y.regs coordinateIndex = i.val + 1 ∧
      y.regs wordAcc = summaryWordPrefix (entries ν) (i.val + 1) ∧
      y.regs wordShift = stageFieldDegree jStar * (i.val + 1) ∧
      ready (y.comap (summaryWordsBank r)) ∧ FrameWords x y scratch scratchWords := by
  let bank := summaryWordsBank r
  let a := x.set (bank slots.terminal) ν.val
  let b := a.set (bank slots.coordinate) i.val
  have hcopy1 : ExecBounded (B := Basis.standard) W L (.op (.copy (bank slots.terminal) terminalIndex)) x a 1 := by
    simpa only [a, ht] using
      (ExecBounded.copy (w := W) (L := L) (x := x) (d := bank slots.terminal) (s := terminalIndex))
  have hbi : a.regs coordinateIndex = i.val :=
    (Data.set_regs_of_ne (Ne.symm (summary_reg_bank_ne 5 _)) _).trans hi
  have hcopy2 : ExecBounded (B := Basis.standard) W L (.op (.copy (bank slots.coordinate) coordinateIndex)) a b 1 := by
    simpa only [b, hbi] using
      (ExecBounded.copy (w := W) (L := L) (x := a) (d := bank slots.coordinate) (s := coordinateIndex))
  have hbBank : b.comap bank = ((x.comap bank).set slots.terminal ν.val).set slots.coordinate i.val := by
    simp only [b, a, bank, Data.comap_set (summary_words_bank_injective r)]
  have hcall : ∃ z, ExecBounded W L call (b.comap bank) z cost ∧
      z.regs slots.result = stageWord jStar (entries ν i) ∧ ready z ∧
      FrameWords (x.comap bank) z scratch scratchWords := by
    rw [hbBank]
    exact h.exec _ ν i hx
  obtain ⟨c, hc, ⟨hcVal, hcReady, hcFrame⟩, hcRegs⟩ :=
    TreeMain.execBounded_rename_post (summary_words_bank_injective r) hcall
  have hkeep (q : Fin 10) : c.regs (summaryReg r q) = x.regs (summaryReg r q) := by
    rw [hcRegs _ (summary_reg_bank_ne q)]
    exact (Data.set_regs_of_ne (Ne.symm (summary_reg_bank_ne q _)) _).trans
      (Data.set_regs_of_ne (Ne.symm (summary_reg_bank_ne q _)) _)
  let digit := stageWord jStar (entries ν i) <<< (stageFieldDegree jStar * i.val)
  let next := summaryWordPrefix (entries ν) (i.val + 1)
  let width := stageFieldDegree jStar
  let a₁ := c.set wordTemp digit
  let b₁ := a₁.set wordAcc next
  let c₁ := b₁.set wordShift (width * (i.val + 1))
  let y := c₁.set coordinateIndex (i.val + 1)
  have hcPacked : c.regs (bank slots.result) = stageWord jStar (entries ν i) := hcVal
  have hnext : next = summaryWordPrefix (entries ν) i.val + digit := summary_word_prefix_succ (entries ν) i
  have hnextFit : Fits W next := summary_prefix_fits hW i.isLt
  have hdigitFit : Fits W digit := hnextFit.of_le (hnext ▸ Nat.le_add_left _ _)
  have hshiftFit : Fits W (width * (i.val + 1)) := summary_width_fits hW i.isLt
  have hindexFit : Fits W (i.val + 1) := hshiftFit.of_le (by
    have hw : 1 ≤ width := by unfold width stageFieldDegree; omega
    simpa only [one_mul] using Nat.mul_le_mul_right (i.val + 1) hw)
  have h₁ : ExecBounded W L (.op (.bin .shiftLeft wordTemp (bank slots.result) wordShift)) c a₁ 1 :=
    summary_bin (by change c.regs (bank slots.result) <<< c.regs wordShift = digit; rw [hcPacked, hkeep 7, hs])
      hdigitFit
  have h₂ : ExecBounded W L (.op (.bin .add wordAcc wordAcc wordTemp)) a₁ b₁ 1 :=
    summary_bin (by
      change a₁.regs wordAcc + a₁.regs wordTemp = next
      simp only [a₁, wordAcc, wordTemp, summary_reg_set, Fin.reduceEq, ite_false, ite_true, hkeep 6, ha, hnext])
      hnextFit
  have h₃ : ExecBounded W L (.op (.bin .add wordShift wordShift fieldWidth)) b₁ c₁ 1 :=
    summary_bin (by
      change b₁.regs wordShift + b₁.regs fieldWidth = width * (i.val + 1)
      have hw := hf.width_eq
      simp only [b₁, a₁, wordShift, fieldWidth, wordAcc, wordTemp, summary_reg_set,
        Fin.reduceEq, ite_false, hkeep 7, hkeep 3, hs, hw, width, Nat.mul_add, Nat.mul_one])
      hshiftFit
  have h₄ : ExecBounded W L (.op (.bin .add coordinateIndex coordinateIndex wordOne)) c₁ y 1 :=
    summary_bin (by
      change c₁.regs coordinateIndex + c₁.regs wordOne = i.val + 1
      have hOne := hf.one_eq
      simp only [c₁, b₁, a₁, coordinateIndex, wordOne, wordShift, wordAcc, wordTemp,
        summary_reg_set, Fin.reduceEq, ite_false, hkeep 5, hkeep 8, hi, hOne])
      hindexFit
  have hyKeep (q : Fin 10) (hq : q ≠ 5 ∧ q ≠ 6 ∧ q ≠ 7 ∧ q ≠ 9) :
      y.regs (summaryReg r q) = x.regs (summaryReg r q) := by
    simp only [y, c₁, b₁, a₁, coordinateIndex, wordShift, wordAcc, wordTemp, summary_reg_set,
      ite_eq_right hq.1, ite_eq_right hq.2.1, ite_eq_right hq.2.2.1, ite_eq_right hq.2.2.2, hkeep]
  have hyBank : y.comap bank = c.comap bank := by
    simp only [y, c₁, b₁, a₁, bank, summary_reg_comap_set]
  refine ⟨y, (hcopy1.seq (hcopy2.seq (hc.seq (h₁.seq (h₂.seq (h₃.seq h₄)))))).mono (by omega),
    ⟨(hyKeep 0 (by decide)).trans hf.base_eq, (hyKeep 1 (by decide)).trans hf.terminals_eq,
      (hyKeep 2 (by decide)).trans hf.coordinates_eq, (hyKeep 3 (by decide)).trans hf.width_eq,
      (hyKeep 8 (by decide)).trans hf.one_eq⟩,
    (hyKeep 4 (by decide)).trans ht, Data.set_regs_self .., ?_, ?_, hyBank.symm ▸ hcReady, hcFrame⟩
  · simp only [y, c₁, b₁, coordinateIndex, wordShift, wordAcc, summary_reg_set,
      Fin.reduceEq, ite_false, ite_true, next]
  · simp only [y, c₁, coordinateIndex, wordShift, summary_reg_set, Fin.reduceEq, ite_false, ite_true, width]


private theorem summary_word_terminal_exec {r W L base d N jStar cost scratch scratchWords : ℕ}
    {x : Data (r + 10)} {call : Code Basis.standard r} {slots : SummaryWordsSlots r}
    {entries : Fin d → Fin N → StageField jStar} {ready : Data r → Prop}
    (h : SummaryWordsCallback W L cost base scratch scratchWords call slots entries ready)
    (hW : stageFieldDegree jStar * N ≤ W) (hfit : Fits W (base + d)) (hbelow : base + d ≤ L)
    (ν : Fin d)
    (hf : SummaryWordsFixed base d N (stageFieldDegree jStar) x)
    (hx : ready (x.comap (summaryWordsBank r))) (ht : x.regs terminalIndex = ν.val) :
    ∃ t y, ExecBounded W L (summaryWordTerminal call slots) x y (N * (cost + 8) + 8) ∧
      SummaryWordsFixed base d N (stageFieldDegree jStar) y ∧ y.regs terminalIndex = ν.val + 1 ∧
      ready (y.comap (summaryWordsBank r)) ∧ FrameWords x t scratch scratchWords ∧
      y.mem = (t.write (base + ν.val) (packedSummaryWord (entries ν))).mem := by
  let a := x.set coordinateIndex 0
  let b := a.set wordAcc 0
  let start := b.set wordShift 0
  have hs₁ : ExecBounded (B := Basis.standard) W L (.op (.const coordinateIndex 0)) x a 1 :=
    ExecBounded.const (fits_zero W)
  have hs₂ : ExecBounded (B := Basis.standard) W L (.op (.const wordAcc 0)) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hs₃ : ExecBounded (B := Basis.standard) W L (.op (.const wordShift 0)) b start 1 :=
    ExecBounded.const (fits_zero W)
  have hsKeep (q : Fin 10) (hq : q ≠ 5 ∧ q ≠ 6 ∧ q ≠ 7) :
      start.regs (summaryReg r q) = x.regs (summaryReg r q) := by
    simp only [start, b, a, coordinateIndex, wordAcc, wordShift, summary_reg_set,
      ite_eq_right hq.1, ite_eq_right hq.2.1, ite_eq_right hq.2.2]
  let P (k : ℕ) (z : Data (r + 10)) :=
    SummaryWordsFixed base d N (stageFieldDegree jStar) z ∧ z.regs terminalIndex = ν.val ∧
      z.regs wordAcc = summaryWordPrefix (entries ν) k ∧ z.regs wordShift = stageFieldDegree jStar * k ∧
      ready (z.comap (summaryWordsBank r)) ∧ FrameWords x z scratch scratchWords
  have hsCoord : start.regs coordinateIndex = 0 := by
    simp only [start, b, a, coordinateIndex, wordAcc, wordShift, summary_reg_set, Fin.reduceEq, ite_false, ite_true]
  have hstart : P (start.regs coordinateIndex) start := by
    rw [hsCoord]
    refine ⟨⟨(hsKeep 0 (by decide)).trans hf.base_eq, (hsKeep 1 (by decide)).trans hf.terminals_eq,
      (hsKeep 2 (by decide)).trans hf.coordinates_eq, (hsKeep 3 (by decide)).trans hf.width_eq,
      (hsKeep 8 (by decide)).trans hf.one_eq⟩,
      (hsKeep 4 (by decide)).trans ht, ?_, ?_, ?_, fun _ _ => rfl⟩
    · simp [start, b, wordShift, wordAcc, summary_reg_set, summaryWordPrefix]
    · simp [start, wordShift, summary_reg_set]
    · simpa only [start, b, a, summary_reg_comap_set] using hx
  have hstep (z : Data (r + 10)) (hz : P (z.regs coordinateIndex) z) (hi : z.regs coordinateIndex < N) :
      ∃ y, ExecBounded W L (summaryWordEntry call slots) z y (cost + 6) ∧
        P (z.regs coordinateIndex + 1) y ∧ y.regs coordinateIndex = z.regs coordinateIndex + 1 := by
    let i : Fin N := ⟨z.regs coordinateIndex, hi⟩
    obtain ⟨hfz, htz, haz, hsz, hrz, hframe⟩ := hz
    obtain ⟨y, hy, hyf, hyt, hyi, hya, hys, hyr, hyframe⟩ :=
      summary_word_entry_exec h hW ν i hfz hrz htz rfl haz hsz
    exact ⟨y, hy, ⟨hyf, hyt, hya, hys, hyr, frame_words_trans hframe hyframe⟩, hyi⟩
  obtain ⟨t, htExec, ⟨htf, htt, hta, _, htr, htFrame⟩, _⟩ :=
    TreeMain.execBounded_loop_count P (fun _ hP => hP.1.coordinates_eq) hstep
      (x := start) (by rw [hsCoord]; exact Nat.zero_le _) hstart
  let value := packedSummaryWord (entries ν)
  have haVal : t.regs wordAcc = value := hta.trans (summary_word_prefix_full _)
  have hValueFit : Fits W value := by
    change Fits W (packedSummaryWord (entries ν))
    rw [← summary_word_prefix_full]
    exact summary_prefix_fits hW le_rfl
  let c := t.set wordTemp (base + ν.val)
  let z := c.write (base + ν.val) value
  let y := z.set terminalIndex (ν.val + 1)
  have νlt := ν.isLt
  have hc : ExecBounded W L (.op (.bin .add wordTemp wordsBase terminalIndex)) t c 1 :=
    summary_bin (by change t.regs wordsBase + t.regs terminalIndex = _; rw [htf.base_eq, htt])
      (hfit.of_le (by omega))
  have hcAddr : c.regs wordTemp = base + ν.val := Data.set_regs_self ..
  have hcBelow : c.regs wordTemp < L := by rw [hcAddr]; omega
  have hcValue : c.regs wordAcc = value := by
    simp only [c, wordTemp, wordAcc, summary_reg_set, Fin.reduceEq, ite_false, haVal]
  have hz : ExecBounded (B := Basis.standard) W L (.op (.store wordTemp wordAcc)) c z 1 := by
    simpa only [z, hcAddr, hcValue] using (ExecBounded.store (w := W) hcBelow (s := wordAcc))
  have hy : ExecBounded W L (.op (.bin .add terminalIndex terminalIndex wordOne)) z y 1 :=
    summary_bin (by
      have htOne := htf.one_eq
      change z.regs terminalIndex + z.regs wordOne = ν.val + 1
      simp only [z, c, Data.write_regs, terminalIndex, wordOne, wordTemp, summary_reg_set,
        Fin.reduceEq, ite_false, htt, htOne])
      (hfit.of_le (by omega))
  have hyKeep (q : Fin 10) (hq : q ≠ 4 ∧ q ≠ 9) :
      y.regs (summaryReg r q) = t.regs (summaryReg r q) := by
    simp only [y, z, c, Data.write_regs, terminalIndex, wordTemp, summary_reg_set,
      ite_eq_right hq.1, ite_eq_right hq.2]
  have hyReady : ready (y.comap (summaryWordsBank r)) := by
    rw [show y = z.set terminalIndex (ν.val + 1) from rfl, summary_reg_comap_set,
      show z.comap (summaryWordsBank r) = (c.comap (summaryWordsBank r)).write (base + ν.val) value from rfl,
      show c = t.set wordTemp (base + ν.val) from rfl, summary_reg_comap_set]
    exact h.store _ htr (by omega) (by omega) hValueFit
  refine ⟨t, y, ((hs₁.seq (hs₂.seq hs₃)).seq (htExec.seq (hc.seq (hz.seq hy)))).mono ?_,
    ⟨(hyKeep 0 (by decide)).trans htf.base_eq, (hyKeep 1 (by decide)).trans htf.terminals_eq,
      (hyKeep 2 (by decide)).trans htf.coordinates_eq, (hyKeep 3 (by decide)).trans htf.width_eq,
      (hyKeep 8 (by decide)).trans htf.one_eq⟩,
    Data.set_regs_self .., hyReady, htFrame, rfl⟩
  rw [hsCoord, Nat.sub_zero, show cost + 6 + 2 = cost + 8 by omega]
  omega

/-- Execute the uniform producer below a fixed address frontier. The packed summary
string for terminal `ν` is stored in a single word at `base + ν`. -/
theorem summary_words_code_execBounded {r W L base d N jStar cost scratch scratchWords : ℕ}
    {x : Data (r + 10)} {call : Code Basis.standard r} {slots : SummaryWordsSlots r}
    {entries : Fin d → Fin N → StageField jStar} {ready : Data r → Prop}
    (h : SummaryWordsCallback W L cost base scratch scratchWords call slots entries ready)
    (hW : 0 < W) (hwidth : stageFieldDegree jStar * N ≤ W)
    (hfit : Fits W (base + d)) (hbelow : base + d ≤ L)
    (hsep : DisjointWords scratch scratchWords base d)
    (hbase : x.regs 0 = base) (hd : x.regs 1 = d) (hcoord : x.regs 2 = N)
    (hdeg : x.regs 3 = stageFieldDegree jStar)
    (hx : ready (x.comap (summaryWordsBank r))) :
    ∃ y, ExecBounded W L (summaryWordsCode call slots) x y (summaryWordsTime d N cost) ∧
      SummaryWordsAt base entries y.mem ∧ SummaryWordsFrame x y base d scratch scratchWords ∧
      ready (y.comap (summaryWordsBank r)) ∧
      y.regs 0 = base ∧ y.regs 1 = d ∧ y.regs 2 = N ∧ y.regs 3 = stageFieldDegree jStar := by
  let a := x.set wordOne 1
  let start := a.set terminalIndex 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const wordOne 1)) x a 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const terminalIndex 0)) a start 1 :=
    ExecBounded.const (fits_zero W)
  have hsKeep (q : Fin 10) (hq : q ≠ 4 ∧ q ≠ 8) :
      start.regs (summaryReg r q) = x.regs (summaryReg r q) := by
    simp only [start, a, terminalIndex, wordOne, summary_reg_set, ite_eq_right hq.1, ite_eq_right hq.2]
  have hsIndex : start.regs terminalIndex = 0 := Data.set_regs_self ..
  let P (k : ℕ) (z : Data (r + 10)) :=
    SummaryWordsFixed base d N (stageFieldDegree jStar) z ∧ ready (z.comap (summaryWordsBank r)) ∧
      (∀ ν : Fin d, ν.val < k → z.mem (base + ν.val) = packedSummaryWord (entries ν)) ∧
      SummaryWordsFrame x z base d scratch scratchWords
  have hsOne : start.regs wordOne = 1 := by
    simp only [start, a, terminalIndex, wordOne, summary_reg_set, Fin.reduceEq, ite_false, ite_true]
  have hs : P (start.regs terminalIndex) start := by
    rw [hsIndex]
    refine ⟨⟨(hsKeep 0 (by decide)).trans hbase, (hsKeep 1 (by decide)).trans hd,
      (hsKeep 2 (by decide)).trans hcoord, (hsKeep 3 (by decide)).trans hdeg, hsOne⟩,
      ?_, fun _ ht => (Nat.not_lt_zero _ ht).elim, fun _ _ _ => rfl⟩
    simpa only [start, a, summary_reg_comap_set] using hx
  have hstep (z : Data (r + 10)) (hz : P (z.regs terminalIndex) z) (hk : z.regs terminalIndex < d) :
      ∃ y, ExecBounded W L (summaryWordTerminal call slots) z y (N * (cost + 8) + 8) ∧
        P (z.regs terminalIndex + 1) y ∧ y.regs terminalIndex = z.regs terminalIndex + 1 := by
    let ν : Fin d := ⟨z.regs terminalIndex, hk⟩
    obtain ⟨hfz, hrz, hRow, hFrame⟩ := hz
    obtain ⟨t, y, hy, hyf, hyi, hyr, htFrame, hyMem⟩ :=
      summary_word_terminal_exec h hwidth hfit hbelow ν hfz hrz rfl
    refine ⟨y, hy, ⟨hyf, hyr, ?_, ?_⟩, hyi⟩
    · intro u hu
      by_cases he : u = ν
      · subst u
        rw [hyMem, Data.write_mem_self]
      · have hne : u.val ≠ ν.val := fun h' => he (Fin.ext h')
        have hlt : u.val < z.regs terminalIndex := by
          change u.val < ν.val
          change u.val < ν.val + 1 at hu
          omega
        rw [hyMem, Data.write_mem_of_ne (by omega : base + u.val ≠ base + ν.val),
          htFrame _ (outside_words_of_disjoint hsep u.isLt), hRow u hlt]
    · intro addr ho hscratch
      have ha' : addr ≠ base + ν.val := by
        have := ν.isLt
        unfold OutsideWords at ho
        omega
      rw [hyMem, Data.write_mem_of_ne ha', htFrame addr hscratch, hFrame addr ho hscratch]
  obtain ⟨y, hy, ⟨hyf, hyr, hyWords, hyFrame⟩, _⟩ :=
    TreeMain.execBounded_loop_count P (fun _ hz => hz.1.terminals_eq) hstep
      (x := start) (by rw [hsIndex]; exact Nat.zero_le _) hs
  refine ⟨y, ((ha.seq hb).seq hy).mono ?_, fun ν => hyWords ν ν.isLt, hyFrame, hyr,
    hyf.base_eq, hyf.terminals_eq, hyf.coordinates_eq, hyf.width_eq⟩
  rw [hsIndex, Nat.sub_zero, summaryWordsTime,
    show N * (cost + 8) + 8 + 2 = N * (cost + 8) + 10 by omega]
  omega

/-- With the frozen layout and exact field callback, each stored word is the
original block summary in its little-endian bit order. -/
theorem summary_words_for_layout_execBounded
    {Alphabet : Type} [Fintype Alphabet] {j jStar N r W L base cost scratch scratchWords : ℕ}
    {labels : TruncationLabels j jStar} {x : Data (r + 10)}
    {call : Code Basis.standard r} {slots : SummaryWordsSlots r} {ready : Data r → Prop}
    (diamond : Alphabet) {data : TruncationData labels} {S : BlockSummaryFamily Alphabet labels}
    {layout : BlockSummaryLayout Alphabet jStar} (hs : IsSummaryLayout data S layout)
    (coord : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) ≃ Fin N)
    (hlayout : ∀ c i, (layout (c, i)).val = i.val + stageFieldDegree jStar * (coord c).val)
    (p : TabulationPair Alphabet labels) (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (h : SummaryWordsCallback W L cost base scratch scratchWords call slots
      (summaryEntryRows diamond data p Y coord) ready)
    (hW : 0 < W) (hwidth : summaryLength jStar (Fintype.card Alphabet) ≤ W)
    (hfit : Fits W (base + truncationBlocks j jStar)) (hbelow : base + truncationBlocks j jStar ≤ L)
    (hsep : DisjointWords scratch scratchWords base (truncationBlocks j jStar))
    (hbase : x.regs 0 = base) (hd : x.regs 1 = truncationBlocks j jStar)
    (hcoord : x.regs 2 = N) (hdeg : x.regs 3 = stageFieldDegree jStar)
    (hx : ready (x.comap (summaryWordsBank r))) :
    ∃ y, ExecBounded W L (summaryWordsCode call slots) x y
        (summaryWordsTime (truncationBlocks j jStar) N cost) ∧
      (∀ ν : Fin (truncationBlocks j jStar), y.mem (base + ν.val) = wordOfBits ((S p ν).summarize Y)) ∧
      SummaryWordsFrame x y base (truncationBlocks j jStar) scratch scratchWords ∧
      ready (y.comap (summaryWordsBank r)) ∧
      y.regs 0 = base ∧ y.regs 1 = truncationBlocks j jStar ∧ y.regs 2 = N ∧ y.regs 3 = stageFieldDegree jStar := by
  obtain ⟨y, hy, hwords, hframe, hyr, hregs⟩ := summary_words_code_execBounded h hW
    ((summary_words_width_le coord layout).trans hwidth) hfit hbelow hsep hbase hd hcoord hdeg hx
  exact ⟨y, hy, fun ν => (hwords ν).trans (packed_summary_entry_rows_eq diamond hs coord hlayout p ν Y),
    hframe, hyr, hregs⟩

end Runtime

end DesignPIR.Lib.SummariesAlt
