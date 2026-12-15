import DesignPIR.Lib.TreeServers.DirectPath

/-! Run the terminal evaluation on a record that survives all ancestor restrictions. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild

private abbrev probeBank : Fin 51 → Fin 53 := Fin.castAdd 2

/-- Slots 38–41 hold the terminal count, answer-mask base, scalar base and packed
summaries. Slot 51 points at the normalized leaf descriptor, slot 52 holds one,
and the optional parent record is in slots 0 and 5. Slot 44 returns the probe bit. -/
noncomputable def preparedProbeCode {Alphabet : Type} [Fintype Alphabet] {jStar m : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar) (letter : Alphabet ≃ Fin (2 ^ m)) :
    Code Basis.standard 53 :=
  .branch (.eq 5 52)
    (.seq readRecordDescriptorCode ((probeRecordCode layout letter).rename probeBank))
    (.op (.const 44 0))

/-- The probe uses the same compiled code for equivalent alphabets of fixed width. -/
theorem preparedProbeCode_relabel {A B : Type} [Fintype A] [Fintype B] {j m : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ m)) :
    preparedProbeCode ((configuration tower trunc hj).summaryLayout a) a =
    preparedProbeCode ((configuration tower trunc hj).summaryLayout b) b := by
  unfold preparedProbeCode
  rw [probeRecordCode_relabel tower trunc hj a b]

/-- Cost through the terminal descriptor load and probe evaluation or the rejection branch. -/
def preparedProbeTime (j jStar q m : ℕ) : ℕ := probeRecordTime j jStar q m + 14

/-- The canonical normalized descriptor of one tabulation pair. -/
noncomputable def normalizedRecordDescriptor {Alphabet : Type} {j jStar m : ℕ}
    {labels : TruncationLabels j jStar} (letter : Alphabet ≃ Fin (2 ^ m))
    (p : TabulationPair Alphabet labels) (geometry : ℕ) : RecordDescriptor :=
  ⟨recordPositionMask (labels.path p.1).sharedPositions,
    (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val,
    lagrangeWidth j, m, geometry, truncationBlocks j jStar * lagrangeWidth jStar⟩

open Classical in
/-- Evaluate the exact frozen factor product if the record survives its path to the leaf.
Every memory access is below the common frontier. -/
theorem prepared_probe_code_execBounded {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W L j jStar m base geometry : ℕ} {labels : TruncationLabels j jStar} {x : Data 53}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (letter : Alphabet ≃ Fin (2 ^ m)) (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar) (positions : ℕ → ℕ)
    (record : Option (Fin (lagrangeWidth j) → Alphabet))
    (hstate : ForwardRecordState W base (record.map fun z => (recordCode letter z).val) x)
    (hfit : Fits W (base + 6)) (hL : base + 6 ≤ L)
    (hdesc : Block.HoldsList base (normalizedRecordDescriptor letter p geometry).words x.mem)
    (hgeometry : FittedRecordDescriptor W L (normalizedRecordDescriptor letter p geometry)
      positions x.mem)
    (hpositions : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = ((labels.path p.1).terminalEmbedding ν i).val)
    (hproduct : ∀ z, record = some z → BlockProductCall W L (childLetterCoord letter) p h
      (fun ν => z ∘ (labels.path p.1).terminalEmbedding ν) ζ
      (((x.comap probeBank).comap (Fin.natAdd 24 : Fin 27 → Fin 51)).set 18
        (recordCode (childLetterCoord letter) (fun ν => z ∘ (labels.path p.1).terminalEmbedding ν)).val))
    (hfun : ∀ ν c, data.functional p.1 ν c = stageProjection jStar (ζ ν * c)) :
    ∃ y, ExecBounded W L (preparedProbeCode layout letter) x y
        (preparedProbeTime j jStar (Fintype.card Alphabet) m) ∧
      y.regs 44 = (record.elim 0 fun z =>
        if (fun i : (labels.path p.1).sharedPositions => z i) = p.2 then
          ∏ ν, (Block.summaryFamily data layout p ν).evaluate (h ν)
            (z ∘ (labels.path p.1).terminalEmbedding ν)
        else (0 : F2)).val ∧
      y.mem = x.mem ∧ y.regs 52 = 1 := by
  cases record with
  | none =>
    have hstop : ¬ (Cond.eq (5 : Fin 53) 52).Holds x := by
      rw [Cond.holds_eq, hstate.one, hstate.status]
      change (0 : ℕ) ≠ 1
      decide
    let y := x.set 44 0
    have he : ExecBounded W L (.op (.const 44 0) : Code Basis.standard 53) x y 1 :=
      ExecBounded.const (fits_zero W)
    refine ⟨y, (he.branch_neg hstop).mono ?_, ?_, rfl, ?_⟩
    · simp [preparedProbeTime]
    · simp [y, Data.set]
    · simpa [y, Data.set] using hstate.one
  | some z =>
    let d := normalizedRecordDescriptor letter p geometry
    have hgo : (Cond.eq (5 : Fin 53) 52).Holds x := by
      rw [Cond.holds_eq, hstate.one, hstate.status]
      rfl
    obtain ⟨hx, hz⟩ := hstate.record_reg (recordCode letter z).val rfl
    obtain ⟨a, ha, ha₁, ha₂, ha₃, ha₄, ha₁₄, ha₁₅, _, haMem, haFrame⟩ :=
      read_record_descriptor_execBounded d (hstate.cursor rfl) hstate.one hfit hL hdesc
    have ha₀ : a.regs 0 = (recordCode letter z).val := (haFrame 0 (by decide)).trans hx
    have hgeom : FittedRecordDescriptor W L d positions a.mem := haMem.symm ▸ hgeometry
    have hforward := record_forward_call_of_descriptor
      (x := (a.comap probeBank).comap (Fin.castAdd 27)) hgeom hz ha₀ ha₁ ha₂ ha₃ ha₄ ha₁₄ ha₁₅
    have hproj :
        (a.comap probeBank).comap (Fin.natAdd 24 : Fin 27 → Fin 51) = (x.comap probeBank).comap (Fin.natAdd 24 : Fin 27 → Fin 51) := by
      apply Data.ext
      · funext i
        apply haFrame
        let k : Fin 53 := probeBank (Fin.natAdd 24 i)
        change k ∉ ([1, 2, 3, 4, 14, 15, 51] : List (Fin 53))
        have hlo : 24 ≤ k.val := Nat.le_add_right _ _
        have hhi : k.val < 51 := (Fin.natAdd 24 i).isLt
        have hne (r : Fin 53) (hr : r.val < 24 ∨ 51 ≤ r.val) : k ≠ r := by
          rintro rfl
          omega
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
          hne 14 (by decide), hne 15 (by decide), hne 51 (by decide)⟩
      · exact haMem
    obtain ⟨y, hy, ⟨hyBit, hyMem⟩, hyFrame⟩ :=
      TreeMain.execBounded_rename_post (Fin.castAdd_injective 51 2)
        (probe_record_code_execBounded data layout letter p z h ζ positions hpositions hforward
          (hproj.symm ▸ hproduct z rfl) hfun)
    refine ⟨y, ((ha.seq hy).branch_pos hgo).mono ?_, hyBit, hyMem.trans haMem, ?_⟩
    · unfold preparedProbeTime
      omega
    · exact (hyFrame 52 (by decide)).trans ((haFrame 52 (by decide)).trans hstate.one)

end DesignPIR.Lib.TreeServers
