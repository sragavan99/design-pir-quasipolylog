import DesignPIR.Lib.RTreeTime.DirectRecordLoaders

/-! Convert staged descriptor cells into the contracts of the wide record kernels. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RAddr TreeServers

/-- Both buffers have the same reserve. Protected addresses are outside their combined range. -/
structure DirectRecordBuffers (W L : ℕ) (keep : ℕ → Prop) (capacity : ℕ) (x : Data 64) : Prop where
  separated : x.regs 55 + capacity ≤ x.regs 56
  end_fit : Fits W (x.regs 56 + capacity)
  end_bound : x.regs 56 + capacity ≤ L
  keep_outside : ∀ p, keep p → p < x.regs 55 ∨ x.regs 56 + capacity ≤ p

/-- Common geometric data for the root and descendant rows. The position row is
before the buffers and each output group fits in one physical word. -/
structure DirectRecordProjectionRow (W capacity : ℕ) (step : ForwardRecordStep)
    (words : Fin 9 → ℕ) (x : Data 64) : Prop where
  width_pos : 0 < W
  width : words 0 = step.descriptor.recordWidth
  geometry : words 3 = step.descriptor.geometry
  count : words 4 * words 5 = step.descriptor.positionCount
  letter_bits : words 6 = step.descriptor.letterBits
  active_le : words 4 ≤ words 7
  input_le : words 0 ≤ capacity
  output_le : words 7 ≤ capacity
  digit_width : words 6 * words 5 ≤ W
  group_fit : Fits W (words 5)
  geometry_before : words 3 + words 4 * words 5 ≤ x.regs 55
  positions : ∀ i < words 4 * words 5, x.mem (words 3 + i) = step.positions i
  positions_lt : ∀ i < words 4 * words 5, step.positions i < words 0

/-- The binary root row stores the low position mask and both expanded shared words. -/
structure DirectRecordRootRow (W : ℕ) (step : ForwardRecordStep) (words : Fin 9 → ℕ) : Prop where
  binary : step.descriptor.letterBits = 1
  mask_width : step.descriptor.sharedMask < 2 ^ step.descriptor.recordWidth
  mask_low : words 1 = step.descriptor.sharedMask % 2 ^ W
  shared_low : words 2 = TwoServers.expandedSharedWord step.descriptor.sharedMask
    step.descriptor.sharedWord step.descriptor.recordWidth % 2 ^ W
  shared_high : words 8 = TwoServers.expandedSharedWord step.descriptor.sharedMask
    step.descriptor.sharedWord step.descriptor.recordWidth / 2 ^ W

/-- Descendant rows store the fitting mask and a pointer to the compact shared-letter array. -/
structure DirectRecordDescendantShared (W : ℕ) (step : ForwardRecordStep)
    (words : Fin 9 → ℕ) (x : Data 64) : Prop where
  mask : words 1 = step.descriptor.sharedMask
  mask_fit : Fits W (words 1)
  shared_before : words 2 + words 0 ≤ x.regs 55
  shared : ∀ p < words 0, (words 1).testBit p = true →
    x.mem (words 2 + sharedRank (words 1) p) =
      recordDigit step.descriptor.sharedWord (words 6) (sharedRank (words 1) p)

/-- Root kernel time from the staged descriptor fields. -/
def directRecordRootRowTime (words : Fin 9 → ℕ) : ℕ :=
  7 * words 0 + 7 + (words 7 * (11 * words 5 + 12) + 4) + 10

/-- Descendant kernel time from the staged descriptor fields. -/
def directRecordDescendantRowTime (words : Fin 9 → ℕ) : ℕ :=
  14 * words 0 + words 7 * (11 * words 5 + 12) + 13 + 3

private theorem DirectRecordBuffers.bounds {W L capacity : ℕ} {keep : ℕ → Prop} {x : Data 64}
    (h : DirectRecordBuffers W L keep capacity x) (inB : Bool) {width : ℕ} (hw : width ≤ capacity) :
    x.regs 55 ≤ x.regs (directRecordBufferReg inB) ∧
      x.regs (directRecordBufferReg inB) + width ≤ x.regs 56 + capacity := by
  have hSep := h.separated
  cases inB <;> simp only [directRecordBufferReg, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem DirectRecordBuffers.outside {W L capacity : ℕ} {keep : ℕ → Prop} {x : Data 64}
    (h : DirectRecordBuffers W L keep capacity x) (inB : Bool) {width : ℕ} (hw : width ≤ capacity)
    (p : ℕ) (hp : keep p) :
    p < x.regs (directRecordBufferReg inB) ∨ x.regs (directRecordBufferReg inB) + width ≤ p := by
  obtain ⟨hLow, hHigh⟩ := h.bounds inB hw
  rcases h.keep_outside p hp with hlt | hge
  · exact Or.inl (hlt.trans_le hLow)
  · exact Or.inr (hHigh.trans hge)

private theorem directRecordProjection_call {W L capacity record : ℕ} {step : ForwardRecordStep}
    {words : Fin 9 → ℕ} {x b z : Data 64} {inB : Bool} {keep : ℕ → Prop}
    (buffer : DirectRecordBuffers W L keep capacity x)
    (row : DirectRecordProjectionRow W capacity step words x)
    (state : DirectRecordLoaderState words inB x b)
    (hRegs : ∀ r : Fin 64, r.val < 10 → z.regs r = b.regs r)
    (hInput : ∀ i < words 0, z.mem (x.regs (directRecordBufferReg inB) + i) =
      recordDigit record (words 6) i)
    (hMemory : ∀ p < x.regs 55, z.mem p = x.mem p) :
    LetterArrayProjectCall W L (z.comap directTransitionBank) step.positions record := by
  have h0 : z.regs 0 = x.regs (directRecordBufferReg inB) := (hRegs 0 (by decide)).trans state.inputBase
  have h1 : z.regs 1 = words 0 := (hRegs 1 (by decide)).trans (state.fields 0)
  have h4 : z.regs 4 = words 3 := (hRegs 4 (by decide)).trans (state.fields 3)
  have h5 : z.regs 5 = words 4 := (hRegs 5 (by decide)).trans (state.fields 4)
  have h6 : z.regs 6 = words 5 := (hRegs 6 (by decide)).trans (state.fields 5)
  have h7 : z.regs 7 = words 6 := (hRegs 7 (by decide)).trans (state.fields 6)
  have h8 : z.regs 8 = words 7 := (hRegs 8 (by decide)).trans (state.fields 7)
  have h9 : z.regs 9 = x.regs (directRecordBufferReg (!inB)) :=
    (hRegs 9 (by decide)).trans state.outputBase
  obtain ⟨_, hEndIn⟩ := buffer.bounds inB row.input_le
  obtain ⟨hLowOut, hEndOut⟩ := buffer.bounds (!inB) row.output_le
  have hEndGeom : words 3 + words 4 * words 5 ≤ x.regs 56 + capacity :=
    row.geometry_before.trans (hLowOut.trans ((Nat.le_add_right ..).trans hEndOut))
  have hDisjoint : x.regs (directRecordBufferReg inB) + words 0 ≤
      x.regs (directRecordBufferReg (!inB)) ∨
        x.regs (directRecordBufferReg (!inB)) + words 7 ≤ x.regs (directRecordBufferReg inB) := by
    have hSep := buffer.separated
    have hIn := row.input_le
    have hOut := row.output_le
    cases inB <;> simp only [directRecordBufferReg, Bool.false_eq_true, ite_false, ite_true,
      Bool.not_false, Bool.not_true] <;> omega
  refine ⟨row.width_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change z.regs 5 ≤ z.regs 8
    rw [h5, h8]
    exact row.active_le
  · change z.regs 7 * z.regs 6 ≤ W
    rw [h7, h6]
    exact row.digit_width
  · change Fits W (z.regs 6)
    rw [h6]
    exact row.group_fit
  · change Fits W (z.regs 0 + z.regs 1)
    rw [h0, h1]
    exact buffer.end_fit.of_le hEndIn
  · change z.regs 0 + z.regs 1 ≤ L
    rw [h0, h1]
    exact hEndIn.trans buffer.end_bound
  · change Fits W (z.regs 4 + z.regs 5 * z.regs 6)
    rw [h4, h5, h6]
    exact buffer.end_fit.of_le hEndGeom
  · change z.regs 4 + z.regs 5 * z.regs 6 ≤ L
    rw [h4, h5, h6]
    exact hEndGeom.trans buffer.end_bound
  · change Fits W (z.regs 9 + z.regs 8)
    rw [h9, h8]
    exact buffer.end_fit.of_le hEndOut
  · change z.regs 9 + z.regs 8 ≤ L
    rw [h9, h8]
    exact hEndOut.trans buffer.end_bound
  · change z.regs 0 + z.regs 1 ≤ z.regs 9 ∨ z.regs 9 + z.regs 8 ≤ z.regs 0
    rw [h0, h1, h9, h8]
    exact hDisjoint
  · left
    change z.regs 4 + z.regs 5 * z.regs 6 ≤ z.regs 9
    rw [h4, h5, h6, h9]
    exact row.geometry_before.trans hLowOut
  · intro i hi
    change i < z.regs 1 at hi
    change z.mem (z.regs 0 + i) = recordDigit record (z.regs 7) i
    rw [h0, h7]
    exact hInput i (h1 ▸ hi)
  · intro i hi
    change i < z.regs 5 * z.regs 6 at hi
    rw [h5, h6] at hi
    change z.mem (z.regs 4 + i) = step.positions i
    rw [h4, hMemory _ ((Nat.add_lt_add_left hi _).trans_le row.geometry_before), row.positions i hi]
  · intro i hi
    change i < z.regs 5 * z.regs 6 at hi
    change step.positions i < z.regs 1
    rw [h5, h6] at hi
    exact h1.symm ▸ row.positions_lt i hi

/-- The root loader needs no representation of the input record before unpacking the
one-word database index. Its position cells stay intact while the input is unpacked. -/
theorem direct_record_root_row_ready {W L capacity kernelTime : ℕ} {step : ForwardRecordStep}
    {words : Fin 9 → ℕ} {x b : Data 64} {keep : ℕ → Prop}
    (buffer : DirectRecordBuffers W L keep capacity x)
    (row : DirectRecordProjectionRow W capacity step words x)
    (root : DirectRecordRootRow W step words)
    (hIndex : Fits W (x.regs 53)) (hRadix : Fits W 2)
    (hTime : directRecordRootRowTime words ≤ kernelTime)
    (state : DirectRecordLoaderState words false x b) :
    DirectRecordRootLoaded W L keep step b ∧ b.regs 8 = words 7 ∧ b.regs 6 = words 5 ∧
      7 * b.regs 1 + 7 + letterArrayProjectTime (b.comap directTransitionBank) + 10 ≤ kernelTime := by
  have h0 : b.regs 0 = x.regs 55 := state.inputBase
  have h1 : b.regs 1 = words 0 := state.fields 0
  have h2 : b.regs 2 = words 1 := state.fields 1
  have h3 : b.regs 3 = words 2 := state.fields 2
  have h5 : b.regs 5 = words 4 := state.fields 4
  have h6 : b.regs 6 = words 5 := state.fields 5
  have h7 : b.regs 7 = words 6 := state.fields 6
  have h8 : b.regs 8 = words 7 := state.fields 7
  have h9 : b.regs 9 = x.regs 56 := state.outputBase
  have h10 : b.regs 10 = words 8 := state.fields 8
  have h53 : b.regs 53 = x.regs 53 := state.registers 53 le_rfl
  have hBits : words 6 = 1 := row.letter_bits.trans root.binary
  obtain ⟨_, hEnd⟩ := buffer.bounds false row.input_le
  refine ⟨⟨root.binary, root.mask_width, h2.trans root.mask_low, ?_, ?_, h53.symm ▸ hIndex, hRadix,
    h7.trans hBits, ?_, ?_, ?_, ?_, ?_, ?_⟩, h8, h6, ?_⟩
  · rw [h3, h10, root.shared_low, root.shared_high, twoWordValue_split]
  · rw [h3, root.shared_low]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [h5, h6, row.count]
  · rw [h0, h1]
    exact buffer.end_fit.of_le hEnd
  · rw [h0, h1]
    exact hEnd.trans buffer.end_bound
  · intro p hp
    rw [h0, h1]
    exact buffer.outside false row.input_le p hp
  · intro p hp
    rw [h9, h8]
    exact buffer.outside true row.output_le p hp
  · intro z hRegs hInput hMem
    apply directRecordProjection_call buffer row state hRegs
    · simpa only [h0, h1, hBits, directRecordBufferReg, Bool.false_eq_true, ite_false] using hInput
    · intro p hp
      exact (hMem p (Or.inl (h0.symm ▸ hp))).trans (congrFun state.memory p)
  · change 7 * b.regs 1 + 7 + (b.regs 8 * (11 * b.regs 6 + 12) + 4) + 10 ≤ kernelTime
    rwa [h1, h8, h6]

/-- The descendant loader has its compact shared-letter array and the input digits
written by the previous projection. -/
theorem direct_record_descendant_row_ready {W L capacity kernelTime record : ℕ}
    {step : ForwardRecordStep} {words : Fin 9 → ℕ} {x b : Data 64} {inB : Bool} {keep : ℕ → Prop}
    (buffer : DirectRecordBuffers W L keep capacity x)
    (row : DirectRecordProjectionRow W capacity step words x)
    (shared : DirectRecordDescendantShared W step words x)
    (hInput : ∀ i < words 0, x.mem (x.regs (directRecordBufferReg inB) + i) =
      recordDigit record (words 6) i)
    (hTime : directRecordDescendantRowTime words ≤ kernelTime)
    (state : DirectRecordLoaderState words inB x b) :
    WideDirectTransitionCall W L (b.comap directTransitionBank) step record ∧
      b.regs 8 = words 7 ∧ b.regs 7 * b.regs 6 = words 6 * words 5 ∧
      (∀ p, keep p → p < b.regs 9 ∨ b.regs 9 + b.regs 8 ≤ p) ∧
      wideDirectTransitionTime (b.comap directTransitionBank) + 3 ≤ kernelTime := by
  have h1 : b.regs 1 = words 0 := state.fields 0
  have h2 : b.regs 2 = words 1 := state.fields 1
  have h3 : b.regs 3 = words 2 := state.fields 2
  have h4 : b.regs 4 = words 3 := state.fields 3
  have h5 : b.regs 5 = words 4 := state.fields 4
  have h6 : b.regs 6 = words 5 := state.fields 5
  have h7 : b.regs 7 = words 6 := state.fields 6
  have h8 : b.regs 8 = words 7 := state.fields 7
  have h9 := state.outputBase
  obtain ⟨hLow, hEnd⟩ := buffer.bounds (!inB) row.output_le
  have hSharedEnd : words 2 + words 0 ≤ x.regs 56 + capacity :=
    shared.shared_before.trans ((hLow.trans (Nat.le_add_right ..)).trans hEnd)
  refine ⟨⟨h1.trans row.width, h2.trans shared.mask, h4.trans row.geometry, ?_,
    h7.trans row.letter_bits, h2.symm ▸ shared.mask_fit, ?_, ?_, ?_, ?_⟩, h8, ?_, ?_, ?_⟩
  · change b.regs 5 * b.regs 6 = _
    rw [h5, h6, row.count]
  · change Fits W (b.regs 3 + b.regs 1)
    rw [h3, h1]
    exact buffer.end_fit.of_le hSharedEnd
  · change b.regs 3 + b.regs 1 ≤ L
    rw [h3, h1]
    exact hSharedEnd.trans buffer.end_bound
  · intro p hp hmask
    change p < b.regs 1 at hp
    change (b.regs 2).testBit p = true at hmask
    change b.mem (b.regs 3 + sharedRank (b.regs 2) p) =
      recordDigit step.descriptor.sharedWord (b.regs 7) (sharedRank (b.regs 2) p)
    rw [h3, h2, h7, state.memory]
    exact shared.shared p (h1 ▸ hp) (h2 ▸ hmask)
  · exact directRecordProjection_call buffer row state (fun _ _ => rfl)
      (state.memory.symm ▸ hInput) (fun p _ => congrFun state.memory p)
  · rw [h7, h6]
  · intro p hp
    rw [h9, h8]
    exact buffer.outside (!inB) row.output_le p hp
  · change 14 * b.regs 1 + b.regs 8 * (11 * b.regs 6 + 12) + 13 + 3 ≤ kernelTime
    rwa [h1, h8, h6]

/-- Load a staged binary root and project a matching database index into buffer B. -/
theorem direct_record_root_row_execBounded {W L capacity : ℕ} {step : ForwardRecordStep}
    {words : Fin 9 → ℕ} {x : Data 64} {keep : ℕ → Prop}
    (buffer : DirectRecordBuffers W L keep capacity x)
    (row : DirectRecordProjectionRow W capacity step words x)
    (root : DirectRecordRootRow W step words)
    (hIndex : Fits W (x.regs 53)) (hRadix : Fits W 2) (hOne : x.regs 28 = 1)
    (hTableFit : Fits W (x.regs 54 + 9)) (hTableBound : x.regs 54 + 9 ≤ L)
    (hTable : Block.HoldsList (x.regs 54) (List.ofFn words) x.mem) :
    ∃ y, ExecBounded W L (directRecordRootCode directRecordLoadRoot) x y
        (21 + directRecordRootRowTime words) ∧
      DirectRecordStatus (step.apply (some (x.regs 53))) y ∧
      (∀ child, step.apply (some (x.regs 53)) = some child → ∀ g < words 7,
        y.mem (x.regs 56 + g) = recordDigit child (words 5) g) ∧
      DirectRecordFrame keep x y := by
  apply direct_record_root_code_execBounded _ row.width_pos
  exact direct_record_load_root_hload words hOne hTableFit hTableBound hTable
    (fun _ => direct_record_root_row_ready buffer row root hIndex hRadix le_rfl)

/-- Load a descendant descriptor and project a matching record into the alternate buffer. -/
theorem direct_record_descendant_row_execBounded {W L capacity tableRow record : ℕ}
    {step : ForwardRecordStep} {words : Fin 9 → ℕ} {x : Data 64} {keep : ℕ → Prop} (inB : Bool)
    (buffer : DirectRecordBuffers W L keep capacity x)
    (row : DirectRecordProjectionRow W capacity step words x)
    (shared : DirectRecordDescendantShared W step words x)
    (hInput : ∀ i < words 0, x.mem (x.regs (directRecordBufferReg inB) + i) =
      recordDigit record (words 6) i)
    (hOne : x.regs 28 = 1)
    (hTableFit : Fits W (x.regs 54 + 9 * tableRow + 9))
    (hTableBound : x.regs 54 + 9 * tableRow + 9 ≤ L)
    (hTable : Block.HoldsList (x.regs 54 + 9 * tableRow) (List.ofFn words) x.mem) :
    ∃ y, ExecBounded W L (directRecordTransitionCode (directRecordLoadRow tableRow) inB) x y
        (21 + directRecordDescendantRowTime words) ∧
      DirectRecordStatus (step.apply (some record)) y ∧
      (∀ child, step.apply (some record) = some child → ∀ g < words 7,
        y.mem (x.regs (directRecordBufferReg (!inB)) + g) =
          recordDigit child (words 6 * words 5) g) ∧ DirectRecordFrame keep x y := by
  apply direct_record_transition_code_execBounded _ inB
  exact direct_record_load_row_hload words inB hOne hTableFit hTableBound hTable
    (fun _ => direct_record_descendant_row_ready buffer row shared hInput le_rfl)

end DesignPIR.Lib.RTreeTime
