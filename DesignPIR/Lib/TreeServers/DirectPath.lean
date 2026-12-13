import DesignPIR.Lib.TreeServers.RecordDescriptor

/-! Stream one packed original record through its predecoded ancestor components. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild Finset

/-- The machine fits of one read-only geometry row, independent of the record. -/
structure FittedRecordDescriptor (W L : ℕ) (d : RecordDescriptor)
    (positions mem : ℕ → ℕ) : Prop where
  mask_fit : Fits W d.sharedMask
  shared_fit : Fits W d.sharedWord
  width_fit : Fits W d.recordWidth
  digit_fit : Fits W (2 ^ d.letterBits)
  input_width : d.letterBits * d.recordWidth ≤ W
  count_fit : Fits W d.positionCount
  geometry_fit : Fits W (d.geometry + d.positionCount)
  geometry_bound : d.geometry + d.positionCount ≤ L
  geometry_mem : ∀ i < d.positionCount, mem (d.geometry + i) = positions i
  shift_fit : ∀ i < d.positionCount, Fits W (d.letterBits * positions i)
  output_width : d.letterBits * d.positionCount ≤ W

/-- An already-decoded ancestor is a numeric descriptor together with its position row. -/
structure ForwardRecordStep where
  descriptor : RecordDescriptor
  positions : ℕ → ℕ

open Classical in
/-- Apply one checked ancestor transition to an optional record. -/
noncomputable def ForwardRecordStep.apply (step : ForwardRecordStep) (record : Option ℕ) : Option ℕ :=
  record.bind fun z =>
    let d := step.descriptor
    if recordSharedMatches z d.sharedMask d.sharedWord d.letterBits d.recordWidth then
      some (projectRecord z d.letterBits step.positions d.positionCount)
    else none

/-- All ancestor transitions in the selected component. -/
noncomputable def forwardRecordPath (steps : List ForwardRecordStep) (record : Option ℕ) : Option ℕ :=
  steps.foldl (fun z s => s.apply z) record

private abbrev forwardBank : Fin 24 → Fin 53 := Fin.castAdd 29

private def forwardDescriptorCode : Code Basis.standard 53 :=
  .seq readRecordDescriptorCode (recordForwardCode.rename forwardBank)

/-- Register inputs and fitted read-only rows give the forward projection call. -/
theorem record_forward_call_of_descriptor {W L record : ℕ}
    {d : RecordDescriptor} {positions : ℕ → ℕ} {x : Data 24}
    (hgeometry : FittedRecordDescriptor W L d positions x.mem) (hfit : Fits W record)
    (hrecord : x.regs 0 = record) (hmask : x.regs 1 = d.sharedMask) (hshared : x.regs 2 = d.sharedWord)
    (hwidth : x.regs 3 = d.recordWidth) (hletterBits : x.regs 4 = d.letterBits)
    (hgeom : x.regs 14 = d.geometry) (hcount : x.regs 15 = d.positionCount) :
    RecordForwardCall W L record d.sharedMask d.sharedWord d.recordWidth d.letterBits
      d.geometry d.positionCount positions x := by
  exact ⟨⟨hrecord, hmask, hshared, hwidth, hletterBits, hfit, hgeometry.mask_fit, hgeometry.shared_fit,
    hgeometry.width_fit, hgeometry.digit_fit, hgeometry.input_width⟩,
    ⟨hrecord, hgeom, hcount, hletterBits, hgeometry.geometry_mem, hfit, hgeometry.count_fit,
      hgeometry.geometry_fit, hgeometry.geometry_bound, hgeometry.digit_fit,
      hgeometry.shift_fit, hgeometry.output_width⟩⟩

/-- Follow the predecoded rows from the pointer in register 51, with one in register 52.
Register 0 holds the current record, and register 5 says whether it is still compatible. -/
def forwardRecordPathCode : ℕ → Code Basis.standard 53
  | 0 => .op (.copy 5 5)
  | count + 1 => .branch (.eq 5 52)
      (.seq forwardDescriptorCode (forwardRecordPathCode count)) (.op (.copy 5 5))

/-- Upper bound for the ancestor path, including the branch guards and descriptor loads. -/
def forwardRecordPathTime : List ForwardRecordStep → ℕ
  | [] => 1
  | step :: steps => 17 * step.descriptor.recordWidth + 11 * step.descriptor.positionCount + 34 +
    forwardRecordPathTime steps

/-- A whole descriptor stream is laid out in consecutive six-word rows. -/
def ForwardRecordStream (W L base : ℕ) (mem : ℕ → ℕ) (steps : List ForwardRecordStep) : Prop :=
  ∀ i : Fin steps.length,
    let step := steps[i.val]
    Block.HoldsList (base + 6 * i.val) step.descriptor.words mem ∧
      Fits W (base + 6 * (i.val + 1)) ∧ base + 6 * (i.val + 1) ≤ L ∧
      FittedRecordDescriptor W L step.descriptor step.positions mem

/-- The status bit, record and carried descriptor pointer agree with the logical path. -/
structure ForwardRecordState (W base : ℕ) (record : Option ℕ) (x : Data 53) : Prop where
  status : x.regs 5 = record.isSome.toNat
  record_reg : ∀ z, record = some z → x.regs 0 = z ∧ Fits W z
  cursor : record.isSome = true → x.regs 51 = base
  one : x.regs 52 = 1

private theorem descriptor_forward_exec {W L base z : ℕ} {x : Data 53}
    (step : ForwardRecordStep) (state : ForwardRecordState W base (some z) x)
    (hdesc : Block.HoldsList base step.descriptor.words x.mem)
    (hfit : Fits W (base + 6)) (hbelow : base + 6 ≤ L)
    (hgeometry : FittedRecordDescriptor W L step.descriptor step.positions x.mem) :
    ∃ y, ExecBounded W L forwardDescriptorCode x y
        (17 * step.descriptor.recordWidth + 11 * step.descriptor.positionCount + 33) ∧
      ForwardRecordState W (base + 6) (step.apply (some z)) y ∧ y.mem = x.mem ∧
      ∀ i : Fin 53, 24 ≤ i.val → i ≠ 51 → y.regs i = x.regs i := by
  let d := step.descriptor
  obtain ⟨a, ha, ha₁, ha₂, ha₃, ha₄, ha₁₄, ha₁₅, haCursor, haMem, haFrame⟩ :=
    read_record_descriptor_execBounded d (state.cursor rfl) state.one hfit hbelow hdesc
  obtain ⟨hx, hz⟩ := state.record_reg z rfl
  have ha₀ : a.regs 0 = z := (haFrame 0 (by decide)).trans hx
  have hgeometry' : FittedRecordDescriptor W L d step.positions a.mem := haMem.symm ▸ hgeometry
  have hcall := record_forward_call_of_descriptor (x := a.comap forwardBank) hgeometry' hz
    ha₀ ha₁ ha₂ ha₃ ha₄ ha₁₄ ha₁₅
  obtain ⟨y, hy, ⟨hyBit, hyMatch, hyRecord, hyMem⟩, hyFrame⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 24 29) (record_forward_code_execBounded hcall)
  have hreg (i : Fin 53) (hi : 24 ≤ i.val) : y.regs i = a.regs i := by
    apply hyFrame
    intro k heq
    have hk := k.isLt
    have hh : k.val = i.val := congrArg Fin.val heq
    omega
  have hyone : y.regs 52 = 1 := (hreg 52 (by decide)).trans ((haFrame 52 (by decide)).trans state.one)
  have frame (i : Fin 53) (hi : 24 ≤ i.val) (hne : i ≠ 51) : y.regs i = x.regs i := by
    apply (hreg i hi).trans (haFrame i ?_)
    have small (j : Fin 53) (hj : j.val < 24) : i ≠ j := by
      rintro rfl
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨small 1 (by decide), small 2 (by decide), small 3 (by decide), small 4 (by decide),
      small 14 (by decide), small 15 (by decide), hne⟩
  refine ⟨y, (ha.seq hy).mono (by dsimp only [d]; omega), ?_, hyMem.trans haMem, frame⟩
  change y.regs 5 < 2 at hyBit
  change y.regs 5 = 1 ↔ _ at hyMatch
  change y.regs 5 = 1 → y.regs 0 = _ at hyRecord
  classical
  unfold ForwardRecordStep.apply
  change ForwardRecordState W (base + 6)
    (if recordSharedMatches z d.sharedMask d.sharedWord d.letterBits d.recordWidth then
      some (projectRecord z d.letterBits step.positions d.positionCount) else none) y
  split
  · rename_i h
    refine ⟨hyMatch.mpr h, ?_, fun _ => (hreg 51 (by decide)).trans haCursor, hyone⟩
    intro v hv
    cases hv
    exact ⟨hyRecord (hyMatch.mpr h), (project_record_lt ..).trans_le
      (Nat.pow_le_pow_right (by decide) hgeometry.output_width)⟩
  · rename_i h
    have hz : y.regs 5 = 0 := by
      have hne : y.regs 5 ≠ 1 := fun h' => h (hyMatch.mp h')
      omega
    exact ⟨hz, by simp, by simp, hyone⟩

private theorem forward_record_path_none (steps : List ForwardRecordStep) :
    forwardRecordPath steps none = none := by
  induction steps with
  | nil => rfl
  | cons step steps ih => exact ih

/-- Run the exact ancestor traversal while preserving the decoded summaries, database,
and any caller registers numbered 24 through 50. A rejected record returns the zero flag. -/
theorem forward_record_path_execBounded {W L base : ℕ} {x : Data 53}
    (steps : List ForwardRecordStep) (record : Option ℕ)
    (hstate : ForwardRecordState W base record x) (hrows : ForwardRecordStream W L base x.mem steps) :
    ∃ y, ExecBounded W L (forwardRecordPathCode steps.length) x y (forwardRecordPathTime steps) ∧
      ForwardRecordState W (base + 6 * steps.length) (forwardRecordPath steps record) y ∧
      y.mem = x.mem ∧ ∀ i : Fin 53, 24 ≤ i.val → i ≠ 51 → y.regs i = x.regs i := by
  induction steps generalizing base record x with
  | nil =>
    have he : ExecBounded W L (forwardRecordPathCode 0) x x 1 := by
      simpa [forwardRecordPathCode, Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W)
        (L := L) (x := x) (d := 5) (s := 5))
    exact ⟨x, he, by simpa [forwardRecordPath] using hstate, rfl, by simp⟩
  | cons step steps ih =>
    have idle : ExecBounded W L (.op (.copy 5 5) : Code Basis.standard 53) x x 1 := by
      simpa [Data.set] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 5) (s := 5))
    cases record with
    | none =>
      have hstop : ¬ (Cond.eq (5 : Fin 53) 52).Holds x := by
        rw [Cond.holds_eq, hstate.one, hstate.status]
        decide
      have he : ExecBounded W L (forwardRecordPathCode (step :: steps).length) x x 3 :=
        idle.branch_neg hstop
      refine ⟨x, he.mono (by simp [forwardRecordPathTime]; omega), ?_, rfl, by simp⟩
      rw [forward_record_path_none]
      exact ⟨hstate.status, hstate.record_reg, by simp, hstate.one⟩
    | some z =>
      have hgo : (Cond.eq (5 : Fin 53) 52).Holds x := by
        rw [Cond.holds_eq, hstate.one, hstate.status]
        rfl
      obtain ⟨hd, hf, hb, hg⟩ := hrows ⟨0, by simp⟩
      rw [Nat.mul_zero, Nat.add_zero] at hd
      obtain ⟨a, ha, haI, haMem, haFrame⟩ := descriptor_forward_exec step hstate hd hf hb hg
      have htail : ForwardRecordStream W L (base + 6) a.mem steps := by
        intro i
        obtain ⟨hm, hf, hb, hq⟩ := hrows i.succ
        have haddr : base + 6 + 6 * i.val = base + 6 * (i.val + 1) := by omega
        have hend : base + 6 + 6 * (i.val + 1) = base + 6 * ((i.val + 1) + 1) := by omega
        simpa only [Fin.val_succ, List.getElem_cons_succ, haddr, hend, haMem] using
          And.intro hm (And.intro hf (And.intro hb hq))
      obtain ⟨y, hy, hyI, hyMem, hyFrame⟩ := ih (step.apply (some z)) haI htail
      refine ⟨y, ((ha.seq hy).branch_pos hgo).mono (by simp [forwardRecordPathTime]), ?_,
        hyMem.trans haMem, fun i hi hne => (hyFrame i hi hne).trans (haFrame i hi hne)⟩
      have hend : base + 6 + 6 * steps.length = base + 6 * (step :: steps).length := by
        simp only [List.length_cons]
        omega
      simpa only [hend, forwardRecordPath, List.foldl_cons] using hyI


open Classical in
/-- With rows normalized from one valid component, the numeric step returns precisely the
canonical encoded child record when that component's shared letters agree. -/
theorem forward_record_step_eq_component {Alphabet : Type} {j jStar m geom : ℕ}
    {labels : TruncationLabels j jStar}
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (hzero : (letter diamond).val = 0)
    (p : TabulationPair Alphabet labels) (z : Fin (lagrangeWidth j) → Alphabet) (positions : ℕ → ℕ)
    (hpositions : ∀ (ν : Fin (truncationBlocks j jStar)) (i : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + i.val) = ((labels.path p.1).terminalEmbedding ν i).val) :
    let d : RecordDescriptor := ⟨recordPositionMask (labels.path p.1).sharedPositions,
      (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val, lagrangeWidth j, m, geom,
      truncationBlocks j jStar * lagrangeWidth jStar⟩
    (ForwardRecordStep.mk d positions).apply (some (recordCode letter z).val) =
      if (fun i : (labels.path p.1).sharedPositions => z i) = p.2 then
        some (recordCode (childLetterCoord letter) (TreeMain.componentChildWord diamond labels p.1 z)).val
      else none := by
  dsimp only [ForwardRecordStep.apply, Option.bind_some]
  have hmatch := record_shared_matches_code_iff letter (labels.path p.1).sharedPositions p.2 z
  by_cases h : (fun i : (labels.path p.1).sharedPositions => z i) = p.2
  · rw [ite_eq_left (hmatch.mpr h), ite_eq_left h]
    have hzero' : (childLetterCoord letter (fun _ => diamond) :
        Fin (2 ^ (m * lagrangeWidth jStar))).val = 0 := by
      simp only [childLetterCoord_val, hzero, zero_mul, sum_const_zero]
    have hd : truncationBlocks j jStar ≤ lagrangeWidth (j - jStar) := by
      have hp := Nat.two_pow_pos (j - jStar)
      simp only [truncationBlocks, lagrangeWidth, pow_succ]
      omega
    rw [project_record_eq_terminal_words letter z _ positions hpositions]
    exact congrArg some (record_code_pad (childLetterCoord letter) _
      hzero' (fun ν i => z ((labels.path p.1).terminalEmbedding ν i)) hd).symm
  · rw [ite_eq_right (fun hm => h (hmatch.mp hm)), ite_eq_right h]

end DesignPIR.Lib.TreeServers
