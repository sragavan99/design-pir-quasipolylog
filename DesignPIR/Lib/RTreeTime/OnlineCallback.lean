import DesignPIR.Lib.RTreeTime.OnlineFold
import DesignPIR.Lib.TreeServers.CallbackGlue

/-! Prepare a contribution in the virtual leaf state and read the common input on occupied slots. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeServers TwoServers
open private leaf_scalar_input_frame from DesignPIR.Lib.TreeServers.CallbackGlue

/-- Split the coordinate and run the preparation in the relocated scratch. The stored read
uses physical addresses and contributes zero for padded slots. -/
def commonStoredCallbackCode {r : ℕ} (bank : Fin 64 → Fin r) (component valid : Fin r)
    (prepare : Code Basis.standard r) (probe : Code Basis.standard (r + 3)) : Code Basis.standard (r + 3) :=
  .seq (codeWithMemoryGap (.seq (leafContributionSplitCode bank component) prepare))
    (guardedLeafProbeCode (valid.castAdd 3) ((bank 5).castAdd 3) ((bank 4).castAdd 3) probe)

/-- A leaf preparation with a verified physical read supplies a scalar callback for the common fold. -/
theorem common_stored_callback_of_preparation {r W L gap n jStar level Tprep Tprobe : ℕ}
    (bank : Fin 64 → Fin r) (hBank : bank.Injective) (component valid : Fin r)
    (hComponent : ∀ j, bank j ≠ component) (saved : Fin r) (offset : ℕ)
    (hSavedComponent : saved ≠ component) (hSavedBank : ∀ j, saved ≠ bank j)
    (input fullInput : List ℕ)
    (f : Fin (answerLeafComponents n jStar level) → Bits (answerLeafLength n jStar level))
    (hA : 0 < answerLeafLength n jStar level) (prepare : Code Basis.standard r)
    (probe : Code Basis.standard (r + 3))
    (ready : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level) → Data r → Prop)
    (hCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hFit : Fits W (L + gap)) :
    let H := answerLeafHeader .online W n jStar level
    let value := flattenedLeafContribution hA f
    (∀ i x, LeafScalarFrame (W := W) bank .online input value i x → x.regs component = i.divNat.val →
      x.regs saved = offset →
      ∃ u, ExecBounded W L prepare x u Tprep ∧ LeafScalarFrame (W := W) bank .online input value i u ∧
        (u.regs valid = 1 → ready i u) ∧ (u.regs valid ≠ 1 → f i.divNat i.modNat = 0) ∧
        u.regs saved = offset) →
    (∀ i x y, LeafScalarFrame (W := W) bank .online input value i x → ready i x →
      MemoryGapMatches H gap L x y → HoldsOnlineGap H gap fullInput y → x.regs saved = offset →
      ∃ u v, ExecBounded W (L + gap) probe y v Tprobe ∧ MemoryGapMatches H gap L u v ∧
        LeafScalarFrame (W := W) bank .online input value i u ∧
        u.regs (bank 4) = (f i.divNat i.modNat).val ∧ v.mem = y.mem ∧ u.regs saved = offset) →
    CommonStoredCallback W L H gap (answerLeafLength n jStar level) (H + 1)
      (answerLeafComponents n jStar level * answerLeafLength n jStar level)
      (4 * (2 + Tprep) + Tprobe + 3) bank value
      (fun x => AnswerLeafInvariant .online W n jStar level input (x.comap bank) ∧ x.regs saved = offset) fullInput
      (commonStoredCallbackCode bank component valid prepare probe) := by
  dsimp only
  intro hPrepare hProbe k x y hk hFold ⟨hInput, hSaved⟩ hAnswer hMatch hGap
  let i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level) := ⟨k, hk⟩
  obtain ⟨a, ha, haComponent, haCoord, haMem, haFrame⟩ :=
    leaf_contribution_split_execBounded (L := L) bank component hComponent i hFold.index_eq
      hInput.registers.answerLength (hCount.of_le hk.le)
  have haReg (j : Fin 64) (hj : j ≠ 3) : a.regs (bank j) = x.regs (bank j) :=
    haFrame _ (hComponent j) (fun he => hj (hBank he))
  have haScalar : LeafScalarFrame (W := W) bank .online input (flattenedLeafContribution hA f) i a :=
    ⟨⟨(haReg 0 (by decide)).trans hFold.index_eq, (haReg 1 (by decide)).trans hFold.limit_eq,
      (haReg 2 (by decide)).trans hFold.base_eq, (haReg 5 (by decide)).trans hFold.increment_eq⟩,
      leaf_scalar_input_frame hInput (fun j hj => haReg j (by rintro rfl; contradiction)) haMem,
      haMem.symm ▸ hAnswer, haCoord⟩
  obtain ⟨b, hbVirtual, hbScalar, hbUsed, hbPadding, hbSaved⟩ :=
    hPrepare i a haScalar haComponent ((haFrame saved hSavedComponent (hSavedBank 3)).trans hSaved)
  obtain ⟨c, hc, hcMatch, hcFrame⟩ := execBounded_memory_gap (ha.seq hbVirtual) hFit.le hMatch
  have hcGap : HoldsOnlineGap (answerLeafHeader .online W n jStar level) gap fullInput c :=
    fun j hlo hhi => (hcFrame j (Or.inl ⟨hlo, hhi⟩)).trans (hGap j hlo hhi)
  have hcOne : c.regs ((bank 5).castAdd 3) = 1 := (hcMatch.regs (bank 5)).trans hbScalar.fold_regs.increment_eq
  have hcValid : c.regs (valid.castAdd 3) = b.regs valid := hcMatch.regs valid
  have hValue := flattenedLeafContribution_at hA f i
  by_cases hUsed : b.regs valid = 1
  · obtain ⟨u, v, hv, hvMatch, huScalar, huBit, hvMem, huSaved⟩ :=
      hProbe i b c hbScalar (hbUsed hUsed) hcMatch hcGap hbSaved
    have hGuard := guarded_leaf_probe_used_execBounded (valid.castAdd 3) ((bank 5).castAdd 3)
      ((bank 4).castAdd 3) (hcValid.trans (hUsed.trans hcOne.symm)) hv
    refine ⟨u, v, (hc.seq hGuard).mono (by omega), hvMatch, (fun j hj₁ hj₂ => (congrFun hvMem j).trans (hcGap j hj₁ hj₂)), huScalar.fold_regs,
      ⟨huScalar.input_frame, huSaved⟩, huScalar.answer_frame, ?_, ?_⟩
    · rw [hValue]; exact huScalar.coordinate
    · rw [hValue]; exact huBit
  · let u := b.set (bank 4) 0
    let v := c.set ((bank 4).castAdd 3) 0
    have hGuard : ExecBounded W (L + gap)
        (guardedLeafProbeCode (valid.castAdd 3) ((bank 5).castAdd 3) ((bank 4).castAdd 3) probe) c v 3 :=
      guarded_leaf_probe_padding_execBounded _ _ _ probe (by rwa [hcValid, hcOne])
    have huScalar := hbScalar.set_result hBank 0
    refine ⟨u, v, (hc.seq hGuard).mono (by omega), hcMatch.set _ _, hcGap, huScalar.fold_regs,
      ⟨huScalar.input_frame, (Data.set_regs_of_ne (hSavedBank 4) _).trans hbSaved⟩,
      huScalar.answer_frame, ?_, ?_⟩
    · rw [hValue]; exact huScalar.coordinate
    · rw [hValue, hbPadding hUsed]
      exact Data.set_regs_self ..

end DesignPIR.Lib.RTreeTime
