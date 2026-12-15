import DesignPIR.Lib.TreeServers.BlockProduct
import DesignPIR.Lib.TreeServers.DirectRecords

/-! Evaluate one record at the final leaf component. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild RamKit

private abbrev probeForwardBank : Fin 24 → Fin 51 := Fin.castAdd 27
private abbrev probeProductBank : Fin 27 → Fin 51 := Fin.natAdd 24

/-- Test the leaf component's shared word, gather its terminal records, and return the
product of all block factors in register 44. Registers 0–23 hold the forward-call inputs.
Registers 38–41 hold the product's terminal count, answer-mask base, scalar base, and
packed summary tuple. All memory, including the decoded geometry, is read-only. -/
noncomputable def probeRecordCode {Alphabet : Type} [Fintype Alphabet] {m jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (letter : Alphabet ≃ Fin (2 ^ m)) :
    Code Basis.standard 51 :=
  .seq (recordForwardCode.rename probeForwardBank) <|
  .seq (.op (.const 50 1)) <|
  .branch (.eq 5 50)
    (.seq (.op (.copy 42 0))
      ((terminalBlockProductCode layout (childLetterCoord letter)).rename probeProductBank))
    (.op (.const 44 0))

/-- The record probe respects canonical numeral encodings of the alphabet. -/
theorem probeRecordCode_relabel {A B : Type} [Fintype A] [Fintype B] {j m : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m)) :
    probeRecordCode ((configuration tower trunc hj).summaryLayout a) a =
    probeRecordCode ((configuration tower trunc hj).summaryLayout b) b := by
  unfold probeRecordCode
  rw [terminalBlockProductCode_relabel tower trunc hj a b]

/-- Maximum time for the conditional terminal evaluation. -/
def probeRecordTime (j jStar q m : ℕ) : ℕ :=
  17 * lagrangeWidth j + 11 * (truncationBlocks j jStar * lagrangeWidth jStar) + 24 +
    terminalBlockProductTime jStar q (m * lagrangeWidth jStar) (truncationBlocks j jStar)

open Classical in
/-- The terminal record evaluation implements the corresponding test and factor product
of the frozen direct probe, with an explicit upper bound on all accessed addresses. -/
theorem probe_record_code_execBounded {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar m W L geom : ℕ} {labels : TruncationLabels j jStar} {x : Data 51}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (letter : Alphabet ≃ Fin (2 ^ m)) (p : TabulationPair Alphabet labels)
    (z : Fin (lagrangeWidth j) → Alphabet)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar) (positions : ℕ → ℕ)
    (hpositions : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = ((labels.path p.1).terminalEmbedding ν i).val)
    (hforward : RecordForwardCall W L (recordCode letter z).val
      (recordPositionMask (labels.path p.1).sharedPositions)
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val
      (lagrangeWidth j) m geom (truncationBlocks j jStar * lagrangeWidth jStar) positions
      (x.comap probeForwardBank))
    (hproduct : BlockProductCall W L (childLetterCoord letter) p h
      (fun ν => z ∘ (labels.path p.1).terminalEmbedding ν) ζ
      ((x.comap probeProductBank).set 18
        (recordCode (childLetterCoord letter) (fun ν => z ∘ (labels.path p.1).terminalEmbedding ν)).val))
    (hfun : ∀ ν c, data.functional p.1 ν c = stageProjection jStar (ζ ν * c)) :
    ∃ y, ExecBounded W L (probeRecordCode layout letter) x y
        (probeRecordTime j jStar (Fintype.card Alphabet) m) ∧
      y.regs 44 = (if (fun i : (labels.path p.1).sharedPositions => z i) = p.2 then
        ∏ ν, (Block.summaryFamily data layout p ν).evaluate (h ν)
          (z ∘ (labels.path p.1).terminalEmbedding ν)
      else (0 : F2)).val ∧ y.mem = x.mem := by
  let matching := (fun i : (labels.path p.1).sharedPositions => z i) = p.2
  let words := fun ν => z ∘ (labels.path p.1).terminalEmbedding ν
  let packed := (recordCode (childLetterCoord letter) words).val
  obtain ⟨a, ha, ⟨haBit, haMatch, haRecord, haMem⟩, haFrame⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 24 27)
      (record_forward_code_execBounded hforward)
  change a.regs 5 = 1 ↔ _ at haMatch
  rw [record_shared_matches_code_iff letter _ _ z] at haMatch
  change a.regs 5 = 1 ↔ matching at haMatch
  change a.regs 5 = 1 → a.regs 0 = _ at haRecord
  have hap (i : Fin 27) : a.regs (probeProductBank i) = x.regs (probeProductBank i) := by
    apply haFrame
    intro k he
    have hk := k.isLt
    have hv : k.val = 24 + i.val := congrArg Fin.val he
    omega
  let b := a.set 50 1
  have hb : ExecBounded W L (.op (.const 50 1) : Code Basis.standard 51) a b 1 :=
    ExecBounded.const (hforward.sharedInput.digit_fits.of_le Nat.one_le_two_pow)
  have hbFlag : b.regs 5 = a.regs 5 := by simp [b, Data.set]
  have hbOne : b.regs 50 = 1 := by simp [b, Data.set]
  have hbMatch : (Cond.eq (5 : Fin 51) 50).Holds b ↔ matching := by
    rw [Cond.holds_eq, hbFlag, hbOne, haMatch]
  by_cases hm : matching
  · have heq : a.regs 0 = packed :=
      (haRecord (haMatch.mpr hm)).trans (project_record_eq_terminal_words letter z _ positions hpositions)
    let c := b.set 42 (b.regs 0)
    have hc : ExecBounded W L (.op (.copy 42 0) : Code Basis.standard 51) b c 1 :=
      ExecBounded.copy
    have hcmem : c.mem = x.mem := haMem
    have hcr (i : Fin 27) (hi : i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17) :
        c.regs (probeProductBank i) = ((x.comap probeProductBank).set 18 packed).regs i := by
      have h₁ : probeProductBank i ≠ 42 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      have h₂ : probeProductBank i ≠ 50 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      have h₃ : i ≠ 18 := by rcases hi with rfl | rfl | rfl | rfl <;> decide
      simpa [c, b, Data.set, Data.comap, h₁, h₂, h₃] using hap i
    have hcWord : (c.comap probeProductBank).regs 18 = packed := by
      change c.regs 42 = packed
      simpa [c, b, Data.set] using heq
    have hcProd : BlockProductCall W L (childLetterCoord letter) p h words ζ (c.comap probeProductBank) := {
      count_reg := (hcr 14 (by decide)).trans hproduct.count_reg
      summary_reg := (hcr 17 (by decide)).trans hproduct.summary_reg
      word_reg := hcWord
      answer_mem := by
        intro ν
        change c.mem (c.regs (probeProductBank 15) + _) = _
        rw [hcmem, hcr 15 (by decide)]
        exact hproduct.answer_mem ν
      scalar_mem := by
        intro ν
        change c.mem (c.regs (probeProductBank 16) + _) = _
        rw [hcmem, hcr 16 (by decide)]
        exact hproduct.scalar_mem ν
      answer_end := by
        change c.regs (probeProductBank 15) + _ ≤ _
        rw [hcr 15 (by decide)]
        exact hproduct.answer_end
      scalar_end := by
        change c.regs (probeProductBank 16) + _ ≤ _
        rw [hcr 16 (by decide)]
        exact hproduct.scalar_end
      answer_fit := by
        change Fits W (c.regs (probeProductBank 15) + _)
        rw [hcr 15 (by decide)]
        exact hproduct.answer_fit
      scalar_fit := by
        change Fits W (c.regs (probeProductBank 16) + _)
        rw [hcr 16 (by decide)]
        exact hproduct.scalar_fit
      summary_width := hproduct.summary_width
      terminal_width := hproduct.terminal_width
      stage_width := hproduct.stage_width
      coefficient_fit := hproduct.coefficient_fit }
    have hwords (ν : Fin (truncationBlocks j jStar)) :
        wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 (words ν) := by
      intro i hi
      exact congrFun hm ⟨_, hi⟩
    obtain ⟨y, hy, ⟨hyValue, hyMem⟩, _⟩ :=
      TreeMain.execBounded_rename_post (Fin.natAdd_injective 27 24)
        (terminal_block_product_code_execBounded data layout _ p h words ζ hcProd hfun hwords)
    refine ⟨y, (ha.seq (hb.seq ((hc.seq hy).branch_pos (hbMatch.mpr hm)))).mono ?_, ?_, hyMem.trans hcmem⟩
    · unfold probeRecordTime
      omega
    · change y.regs 44 =  _
      have hm' : (fun i : (labels.path p.1).sharedPositions => z i) = p.2 := hm
      rw [ite_eq_left hm']
      exact hyValue
  · let y := b.set 44 0
    have hy : ExecBounded W L (.op (.const 44 0) : Code Basis.standard 51) b y 1 :=
      ExecBounded.const (fits_zero W)
    refine ⟨y, (ha.seq (hb.seq (hy.branch_neg (hm ∘ hbMatch.mp)))).mono ?_, ?_, haMem⟩
    · unfold probeRecordTime
      omega
    · have hm' : ¬ ((fun i : (labels.path p.1).sharedPositions => z i) = p.2) := hm
      rw [ite_eq_right hm']
      simp [y, Data.set]

end DesignPIR.Lib.TreeServers
