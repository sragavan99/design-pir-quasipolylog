import DesignPIR.Lib.TreeServers.LeafContributions

/-! Split one flattened leaf index and dispatch its occupied-component contribution. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TwoServers

/-- A contribution consists of the quotient component slot and remainder answer coordinate. -/
def leafContributionSplitCode {r : ℕ} (bank : Fin 64 → Fin r) (component : Fin r) : Code Basis.standard r :=
  .seq (.op (.bin .div component (bank 0) (bank 12)))
    (.op (.bin .mod (bank 3) (bank 0) (bank 12)))

/-- The exact split and its register and memory frames. -/
theorem leaf_contribution_split_execBounded {W L C A r : ℕ} {x : Data r}
    (bank : Fin 64 → Fin r) (component : Fin r)
    (sep : ∀ j, bank j ≠ component) (i : Fin (C * A))
    (hCursor : x.regs (bank 0) = i.val) (hAnswer : x.regs (bank 12) = A)
    (hFit : Fits W i.val) :
    ∃ y, ExecBounded W L (leafContributionSplitCode bank component) x y 2 ∧
      y.regs component = (i.divNat).val ∧ y.regs (bank 3) = (i.modNat).val ∧ y.mem = x.mem ∧
      ∀ j, j ≠ component → j ≠ bank 3 → y.regs j = x.regs j := by
  let a := x.set component (i.divNat).val
  let y := a.set (bank 3) (i.modNat).val
  have hdiv : BinOp.div.eval (x.regs (bank 0)) (x.regs (bank 12)) = (i.divNat).val := by
    rw [hCursor, hAnswer]
    rfl
  have hmod : BinOp.mod.eval (a.regs (bank 0)) (a.regs (bank 12)) = (i.modNat).val := by
    rw [show a.regs (bank 0) = x.regs (bank 0) from Data.set_regs_of_ne (sep 0) _,
      show a.regs (bank 12) = x.regs (bank 12) from Data.set_regs_of_ne (sep 12) _, hCursor, hAnswer]
    rfl
  have ha : ExecBounded W L (.op (.bin .div component (bank 0) (bank 12))) x a 1 := by
    dsimp only [a]
    rw [← hdiv]
    exact ExecBounded.bin (hdiv.symm ▸ hFit.of_le (Nat.div_le_self i.val A))
  have hy : ExecBounded W L (.op (.bin .mod (bank 3) (bank 0) (bank 12))) a y 1 := by
    dsimp only [y]
    rw [← hmod]
    exact ExecBounded.bin (hmod.symm ▸ hFit.of_le (Nat.mod_le i.val A))
  exact ⟨y, ha.seq hy, by simp [a, y, Data.set, (sep 3).symm], by simp [y, Data.set], rfl,
    fun j hj hk => by simp [a, y, Data.set, hj, hk]⟩

/-- Once the component has been decoded, skip the probe on unused padding. -/
def guardedLeafProbeCode {r : ℕ} (valid one result : Fin r) (probe : Code Basis.standard r) : Code Basis.standard r :=
  .branch (.eq valid one) probe (.op (.const result 0))

/-- The padding branch writes zero and preserves the remaining callback state. -/
theorem guarded_leaf_probe_padding_execBounded {W L r : ℕ} {x : Data r} (valid one result : Fin r)
    (probe : Code Basis.standard r) (h : x.regs valid ≠ x.regs one) :
    ExecBounded W L (guardedLeafProbeCode valid one result probe) x (x.set result 0) 3 := by
  exact (ExecBounded.const (fits_zero W)).branch_neg (fun hEq => h (Cond.holds_eq.mp hEq))

/-- The occupied branch executes the established probe under the same frontier. -/
theorem guarded_leaf_probe_used_execBounded {W L r T : ℕ} {x y : Data r} (valid one result : Fin r)
    {probe : Code Basis.standard r} (h : x.regs valid = x.regs one)
    (hexec : ExecBounded W L probe x y T) :
    ExecBounded W L (guardedLeafProbeCode valid one result probe) x y (T + 1) :=
  hexec.branch_pos (Cond.holds_eq.mpr h)

/-- Run the quotient/remainder split, prepare the selected component, and evaluate the
contribution whenever the preparation reports an occupied component. -/
def leafScalarCode {r : ℕ} (bank : Fin 64 → Fin r) (component valid : Fin r)
    (prepare probe : Code Basis.standard r) : Code Basis.standard r :=
  .seq (leafContributionSplitCode bank component) <|
  .seq prepare (guardedLeafProbeCode valid (bank 5) (bank 4) probe)

/-- The callback protects the fixed fold registers, packed input, answer under
construction and the output coordinate already split from the flattened index. -/
structure LeafScalarFrame {r W n jStar level : ℕ}
    (bank : Fin 64 → Fin r) (mode : ServerSetupMode) (input : List ℕ)
    (value : ℕ → Contribution (answerLeafLength n jStar level))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)) (x : Data r) : Prop where
  fold_regs : ContributionRegs i.val (answerLeafComponents n jStar level * answerLeafLength n jStar level)
    (answerLeafHeader mode W n jStar level + 1) (x.comap bank)
  input_frame : AnswerLeafInvariant mode W n jStar level input (x.comap bank)
  answer_frame : Block.HoldsList (answerLeafHeader mode W n jStar level + 1)
    (pack W (contributionPrefix value i.val)) x.mem
  coordinate : x.regs (bank 3) = i.modNat.val

private theorem leaf_scalar_input_frame {r W n jStar level : ℕ} {bank : Fin 64 → Fin r}
    {mode : ServerSetupMode} {input : List ℕ} {x y : Data r}
    (hx : AnswerLeafInvariant mode W n jStar level input (x.comap bank))
    (hRegs : ∀ i : Fin 64, 10 ≤ i.val → y.regs (bank i) = x.regs (bank i))
    (hMem : y.mem = x.mem) : AnswerLeafInvariant mode W n jStar level input (y.comap bank) := by
  constructor
  · exact ⟨(hRegs 10 (by decide)).trans hx.registers.stage,
      (hRegs 11 (by decide)).trans hx.registers.queryLength,
      (hRegs 12 (by decide)).trans hx.registers.answerLength,
      (hRegs 13 (by decide)).trans hx.registers.componentWidth,
      (hRegs 14 (by decide)).trans hx.registers.components,
      (hRegs 16 (by decide)).trans hx.registers.storedLength,
      (hRegs 26 (by decide)).trans hx.registers.databaseLength,
      (hRegs 27 (by decide)).trans hx.registers.firstPayload,
      (hRegs 28 (by decide)).trans hx.registers.payloadBase,
      (hRegs 29 (by decide)).trans hx.registers.payloadLength,
      (hRegs 30 (by decide)).trans hx.registers.header,
      (hRegs 31 (by decide)).trans hx.registers.answerWords⟩
  · intro addr haddr
    change y.mem addr = _
    rw [hMem]
    exact hx.inputMemory addr haddr

/-- Merely setting the contribution bit leaves each callback invariant intact. -/
theorem LeafScalarFrame.set_result {r W n jStar level : ℕ}
    {bank : Fin 64 → Fin r} {mode : ServerSetupMode} {input : List ℕ}
    {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hx : LeafScalarFrame (W := W) bank mode input value i x) (hBank : bank.Injective) (v : ℕ) :
    LeafScalarFrame (W := W) bank mode input value i (x.set (bank 4) v) := by
  have hf (j : Fin 64) (hj : j ≠ 4) : (x.set (bank 4) v).regs (bank j) = x.regs (bank j) :=
    Data.set_regs_of_ne (fun he => hj (hBank he)) _
  refine ⟨⟨(hf 0 (by decide)).trans hx.fold_regs.index_eq, (hf 1 (by decide)).trans hx.fold_regs.limit_eq,
    (hf 2 (by decide)).trans hx.fold_regs.base_eq, (hf 5 (by decide)).trans hx.fold_regs.increment_eq⟩,
    leaf_scalar_input_frame hx.input_frame (fun j hj => hf j (by rintro rfl; contradiction)) rfl,
    hx.answer_frame, (hf 3 (by decide)).trans hx.coordinate⟩

/-- Separate the real-component preparation and evaluation from the checks for an
out-of-range padded slot. Both cases feed the same flattened fold. -/
theorem leaf_scalar_callback_of_prepared {r W L n jStar level Tprep Tprobe : ℕ}
    (bank : Fin 64 → Fin r) (hBank : bank.Injective) (component valid : Fin r)
    (hComponent : ∀ j, bank j ≠ component)
    (mode : ServerSetupMode) (input : List ℕ)
    (hA : 0 < answerLeafLength n jStar level)
    (f : Fin (answerLeafComponents n jStar level) → Bits (answerLeafLength n jStar level))
    (prepare probe : Code Basis.standard r)
    (ready : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level) → Data r → Prop)
    (hCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hPrepare : ∀ i s, LeafScalarFrame (W := W) bank mode input (flattenedLeafContribution hA f) i s →
      s.regs component = i.divNat.val →
      ∃ y, ExecBounded W L prepare s y Tprep ∧
        LeafScalarFrame (W := W) bank mode input (flattenedLeafContribution hA f) i y ∧
        (y.regs valid = 1 → ready i y) ∧ (y.regs valid ≠ 1 → f i.divNat i.modNat = 0))
    (hProbe : ∀ i s, LeafScalarFrame (W := W) bank mode input (flattenedLeafContribution hA f) i s →
      ready i s → ∃ y, ExecBounded W L probe s y Tprobe ∧
        LeafScalarFrame (W := W) bank mode input (flattenedLeafContribution hA f) i y ∧
        y.regs (bank 4) = (f i.divNat i.modNat).val) :
    AnswerLeafCallbackInBank bank mode W L n jStar level (Tprep + Tprobe + 5) input
      (flattenedLeafContribution hA f) (leafScalarCode bank component valid prepare probe) := by
  intro k x hk hfold hinput hanswer
  let i := (⟨k, hk⟩ : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
  obtain ⟨a, ha, haComponent, haCoord, haMem, haFrame⟩ :=
    leaf_contribution_split_execBounded (L := L) bank component hComponent i hfold.index_eq
      hinput.registers.answerLength (hCount.of_le hk.le)
  have hreg (j : Fin 64) (hj : j ≠ 3) : a.regs (bank j) = x.regs (bank j) :=
    haFrame _ (hComponent j) (fun he => hj (hBank he))
  have haf : LeafScalarFrame (W := W) bank mode input (flattenedLeafContribution hA f) i a :=
    ⟨⟨(hreg 0 (by decide)).trans hfold.index_eq, (hreg 1 (by decide)).trans hfold.limit_eq,
      (hreg 2 (by decide)).trans hfold.base_eq, (hreg 5 (by decide)).trans hfold.increment_eq⟩,
      leaf_scalar_input_frame hinput (fun j hj => hreg j (by rintro rfl; contradiction)) haMem,
      haMem.symm ▸ hanswer, haCoord⟩
  obtain ⟨b, hb, hbf, hbUsed, hbPadding⟩ := hPrepare i a haf haComponent
  have hbOne : b.regs (bank 5) = 1 := hbf.fold_regs.increment_eq
  have hreal : flattenedLeafContribution hA f k = (i.modNat, f i.divNat i.modNat) :=
    flattenedLeafContribution_at hA f i
  by_cases hUsed : b.regs valid = 1
  · obtain ⟨y, hy, hyf, hyBit⟩ := hProbe i b hbf (hbUsed hUsed)
    have hg := guarded_leaf_probe_used_execBounded valid (bank 5) (bank 4) (hUsed.trans hbOne.symm) hy
    refine ⟨y, (ha.seq (hb.seq hg)).mono (by omega), hyf.fold_regs, hyf.input_frame, hyf.answer_frame, ?_, ?_⟩
    · rw [hreal]; exact hyf.coordinate
    · rw [hreal]; exact hyBit
  · let y := b.set (bank 4) 0
    have hy : ExecBounded W L (guardedLeafProbeCode valid (bank 5) (bank 4) probe) b y 3 :=
      guarded_leaf_probe_padding_execBounded valid (bank 5) (bank 4) probe (by rwa [hbOne])
    have hyf := hbf.set_result hBank 0
    refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hyf.fold_regs, hyf.input_frame, hyf.answer_frame, ?_, ?_⟩
    · rw [hreal]; exact hyf.coordinate
    · rw [hreal]; simp [y, Data.set, hbPadding hUsed]

end DesignPIR.Lib.TreeServers
