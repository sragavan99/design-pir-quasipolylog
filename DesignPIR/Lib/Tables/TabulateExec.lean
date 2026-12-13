import DesignPIR.Lib.Tables.TabulateStages

/-! # Callable tabulation with packed inputs and packed output -/

namespace DesignPIR.Lib.Tables

set_option autoImplicit false

open Cslib.WordRAM TabulateReg

/-- Preconditions for calling the tabulation routine. The output may reuse the input addresses
after contraction. Only the scratch buffers need to be disjoint from the other regions. -/
structure TabulateCall (W d q μ a phi out scratch : ℕ)
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) (x : Data 32) : Prop where
  width_ge : 2 ≤ W
  alphabet_pos : 1 ≤ q
  alphabet_le : q ≤ 2 ^ μ
  degree_pos : 1 ≤ d
  degree_fits : Fits W d
  factor_bits_fit : Fits W (2 ^ μ * q)
  input_end_fits : Fits W (a + q ^ d)
  factor_end_fits : Fits W (phi + d * tableWords W (2 ^ μ * q))
  output_end_fits : Fits W (out + 2 ^ (μ * d))
  scratch_end_fits : Fits W (scratch + 2 * 2 ^ (μ * d))
  scratch_input : DisjointWords scratch (2 * 2 ^ (μ * d)) a (WordRAM.pack W tables.1).length
  scratch_factors : DisjointWords scratch (2 * 2 ^ (μ * d)) phi (d * tableWords W (2 ^ μ * q))
  scratch_output : DisjointWords scratch (2 * 2 ^ (μ * d)) out
    (WordRAM.pack W (tabulateResult tables)).length
  input_array : PackedTableAt W x a tables.1
  input_factors : ∀ i : Fin d, PackedTableAt W x (phi + i.val * tableWords W (2 ^ μ * q)) (tables.2 i)
  degree_reg : x.regs degree = d
  alphabet_reg : x.regs alphabet = q
  summary_reg : x.regs summaryWidth = μ
  array_reg : x.regs arrayBase = a
  factor_reg : x.regs factorBase = phi
  output_reg : x.regs outputBase = out
  scratch_reg : x.regs scratchBase = scratch

private theorem tabulate_code_execWithin {W d q μ a phi out scratch : ℕ}
    {tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))} {x : Data 32}
    (h : TabulateCall W d q μ a phi out scratch tables x) :
    ∃ y, ExecWithin W tabulateCode x y (110 * (d * q * 2 ^ (μ * d))) ∧
      PackedTableAt W y out (tabulateResult tables) ∧
      ∀ j, OutsideWords out (WordRAM.pack W (tabulateResult tables)).length j →
        OutsideWords scratch (2 * 2 ^ (μ * d)) j → y.mem j = x.mem j := by
  let S := 2 ^ μ
  let B := 2 ^ (μ * d)
  let L := tableWords W (S * q)
  have hs : 0 < S := by simp [S]
  have hb : 0 < B := by simp [B]
  have hq : 0 < q := h.alphabet_pos
  have hd : 0 < d := h.degree_pos
  have hqp : 0 < q ^ d := pow_pos hq _
  have hqB : q ^ d ≤ B := by
    rw [show B = S ^ d by simp [B, S, pow_mul]]
    exact Nat.pow_le_pow_left h.alphabet_le _
  have hW : 0 < W := by have := h.width_ge; omega
  have hqf : Fits W q :=
    h.factor_bits_fit.of_le (Nat.le_mul_of_pos_left _ hs)
  have hpow : Fits W (q ^ d) := h.input_end_fits.of_le (Nat.le_add_left _ _)
  have hs0 : Fits W (1 <<< μ) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    exact h.factor_bits_fit.of_le (Nat.le_mul_of_pos_right _ hq)
  have hb0 : Fits W (μ * d) :=
    h.scratch_end_fits.of_le (by have := Nat.lt_two_pow_self (n := μ * d); unfold B at hb; omega)
  have hb1 : Fits W (1 <<< (μ * d)) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    exact h.scratch_end_fits.of_le (by omega)
  have hm1 : Fits W ((1 <<< μ) * q - 1) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact h.factor_bits_fit.of_le (Nat.sub_le _ _)
  have hm2 := hm1.of_le (Nat.div_le_self ((1 <<< μ) * q - 1) W)
  have hm3 : Fits W (((1 <<< μ) * q - 1) / W + 1) := by
    have hdiv := Nat.div_le_self (S * q - 1) W
    have hpos : 0 < S * q := Nat.mul_pos hs hq
    rw [Nat.shiftLeft_eq, one_mul]
    exact h.factor_bits_fit.of_le (by change L ≤ S * q; unfold L tableWords; omega)
  have hleA : q ^ d ≤ 2 * B := by omega
  have hScratchA : Fits W (scratch + q ^ d) :=
    h.scratch_end_fits.of_le (by change _ ≤ scratch + 2 * B; omega)
  have hScratchDest : Fits W (scratch + (1 <<< (μ * d))) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    exact h.scratch_end_fits.of_le (by omega)
  have hsepA : DisjointWords scratch (q ^ d) a (WordRAM.pack W tables.1).length := by
    have hh := h.scratch_input
    unfold DisjointWords at *
    change scratch + 2 * B ≤ a ∨ _ at hh
    omega
  have hvS : 1 <<< μ = S := by simp [S, Nat.shiftLeft_eq]
  have hvB : 1 <<< (μ * d) = B := by simp [B, Nat.shiftLeft_eq]
  have hvL : (((1 <<< μ) * q - 1) / W + 1) = L := by rw [hvS]; rfl
  have hprod : Fits W ((1 <<< μ) * q) := by rw [hvS]; exact h.factor_bits_fit
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have h2 : Fits W 2 :=
    (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) h.width_ge)
  unfold tabulateCode
  wram_exec [h.degree_reg, h.alphabet_reg, h.summary_reg,
    h1, h2, hs0, hb0, hb1, hprod, hm1, hm2, hm3]
  apply WP.name
  intro setup hsetup
  have setup_mem : setup.mem = x.mem := by rw [hsetup]; rfl
  have setup_degree : setup.regs degree = d := by rw [hsetup]; exact h.degree_reg
  have setup_q : setup.regs alphabet = q := by rw [hsetup]; exact h.alphabet_reg
  have setup_width : setup.regs wordSize = W := by rw [hsetup]; rfl
  have setup_one : setup.regs one = 1 := by rw [hsetup]; rfl
  have setup_two : setup.regs two = 2 := by rw [hsetup]; rfl
  have setup_zero : setup.regs zero = 0 := by rw [hsetup]; rfl
  have setup_stage : setup.regs stage = 0 := by rw [hsetup]; rfl
  have setup_count : setup.regs count = 1 := by rw [hsetup]; rfl
  have setup_a : setup.regs arrayBase = a := by rw [hsetup]; exact h.array_reg
  have setup_phi : setup.regs factorBase = phi := by rw [hsetup]; exact h.factor_reg
  have setup_scratch : setup.regs scratchBase = scratch := by rw [hsetup]; exact h.scratch_reg
  have setup_out : setup.regs outputBase = out := by rw [hsetup]; exact h.output_reg
  have setup_B : setup.regs resultCount = B := by rw [hsetup]; exact hvB
  have setup_S : setup.regs summaryCount = S := by rw [hsetup]; exact hvS
  have setup_L : setup.regs factorWords = L := by rw [hsetup]; exact hvL
  obtain ⟨powered, hePower, hPowered, -, hPoweredMem⟩ :=
    tabulate_power_exec hq h.degree_fits hpow setup_degree setup_q setup_one setup_stage setup_count
  have powerKeep {i : Fin 32} (hkeep : tabulatePowerStep.Preserves i) : powered.regs i = setup.regs i :=
    hePower.regs_eq hkeep
  apply WP.of_execWithin hePower
  wram_exec
  apply WP.name
  intro unpack hunpack
  have unpackKeep {i : Fin 32} (hne : i ≠ entry) (hkeep : tabulatePowerStep.Preserves i) :
      unpack.regs i = setup.regs i := by
    rw [hunpack, Data.set_regs_of_ne hne]
    exact powerKeep hkeep
  have unpack_mem : unpack.mem = x.mem := by rw [hunpack]; exact hPoweredMem.trans setup_mem
  have unpack_regs : TabulateUnpackRegs W a scratch (q ^ d) 0 unpack := by
    refine ⟨(unpackKeep (by decide) (by decide)).trans setup_width,
      (unpackKeep (by decide) (by decide)).trans setup_a,
      (unpackKeep (by decide) (by decide)).trans setup_scratch,
      ?_, (unpackKeep (by decide) (by decide)).trans setup_one,
      (unpackKeep (by decide) (by decide)).trans setup_two, by rw [hunpack]; rfl⟩
    rw [hunpack, Data.set_regs_of_ne (by decide : count ≠ entry)]
    exact hPowered
  have unpack_reads : PackedTableAt W unpack a tables.1 := by
    unfold PackedTableAt
    rw [unpack_mem]
    exact h.input_array
  obtain ⟨unpacked, heUnpack, hArray, hUnpackFrame⟩ :=
    tabulate_unpack_exec h.width_ge h.input_end_fits hScratchA hsepA unpack_reads unpack_regs
  have unpackedKeep {i : Fin 32} (hne : i ≠ entry) (hp : tabulatePowerStep.Preserves i)
      (hu : tabulateUnpackStep.Preserves i) : unpacked.regs i = setup.regs i :=
    (heUnpack.regs_eq hu).trans (unpackKeep hne hp)
  have unpackedScratch := unpackedKeep (i := scratchBase) (by decide) (by decide) (by decide) |>.trans setup_scratch
  have unpackedResult := unpackedKeep (i := resultCount) (by decide) (by decide) (by decide) |>.trans setup_B
  have unpackedFactor := unpackedKeep (i := factorBase) (by decide) (by decide) (by decide) |>.trans setup_phi
  have unpackedCount : unpacked.regs count = q ^ d := by
    rw [heUnpack.regs_eq (i := count) (by decide), hunpack, Data.set_regs_of_ne (by decide)]
    exact hPowered
  have hDest : Fits W (scratch + B) := hvB ▸ hScratchDest
  apply WP.of_execWithin heUnpack
  wram_exec [unpackedScratch, unpackedResult, unpackedFactor, hDest]
  apply WP.name
  intro stages hstages
  have stages_mem : stages.mem = unpacked.mem := by rw [hstages]; rfl
  have stages_regs : TabulateStageRegs W d q μ scratch phi 0 stages := by
    rw [hstages]
    constructor
    · exact (unpackedKeep (by decide) (by decide) (by decide)).trans setup_width
    · exact (unpackedKeep (by decide) (by decide) (by decide)).trans setup_degree
    · exact (unpackedKeep (by decide) (by decide) (by decide)).trans setup_q
    · exact (unpackedKeep (by decide) (by decide) (by decide)).trans setup_S
    · rfl
    · wram_simp [tabulateStageCount, unpackedCount, pow_zero, one_mul, Nat.sub_zero]
    · simp
    · exact (unpackedKeep (by decide) (by decide) (by decide)).trans setup_L
    · rfl
    · exact (unpackedKeep (by decide) (by decide) (by decide)).trans setup_one
    · exact (unpackedKeep (by decide) (by decide) (by decide)).trans setup_two
    · exact Or.inl ⟨rfl, rfl⟩
  have hUnpackedFrame : FrameWords x unpacked scratch (2 * B) := by
    apply frame_words_of_subrange _ (Nat.le_refl _) (Nat.add_le_add_left hleA _)
    intro j hj
    rw [hUnpackFrame j hj, unpack_mem]
  have hStagesFrame : FrameWords x stages scratch (2 * B) := by
    unfold FrameWords
    rw [stages_mem]
    exact hUnpackedFrame
  have hPhasePhi (i : Fin d) : PackedTableAt W stages (phi + i.val * L) (tables.2 i) := by
    change PackedTableAt W stages (phi + i.val * tableWords W (2 ^ μ * q)) (tables.2 i)
    apply packed_table_at_frame hStagesFrame _ (h.input_factors i)
    have hL : (WordRAM.pack W (tables.2 i)).length = L :=
      length_pack_eq_table_words hW (Nat.mul_pos hs hq) _
    have hiL : i.val * L + L ≤ d * L := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    have hh := h.scratch_factors
    unfold DisjointWords at *
    change scratch + 2 * B ≤ phi ∨ phi + d * L ≤ scratch at hh
    rw [hL]
    change scratch + 2 * B ≤ phi + i.val * L ∨ phi + i.val * L + L ≤ scratch
    omega
  have hPhaseA : ∀ e < tabulateStageCount q S d 0,
      stages.mem (stages.regs source + e) = (tabulateStage tables 0 e).val := by
    intro e he
    have heath : e < q ^ d := by simpa [tabulateStageCount] using he
    have hstart : stages.regs source = scratch := by rw [hstages]; rfl
    rw [stages_mem, hstart, tabulate_stage_zero tables heath]
    simpa only [bitAt, dite_eq_left heath] using hArray ⟨e, heath⟩
  obtain ⟨staged, heStages, hStagedRegs, hResult, hStagedFrame⟩ :=
    tabulate_stages_exec tables h.width_ge hq h.alphabet_le h.degree_fits hqf h.factor_bits_fit
      h.scratch_end_fits h.factor_end_fits h.scratch_factors hPhasePhi hPhaseA stages_regs
  have stagedKeep {i : Fin 32} (hp : tabulateStageStep.Preserves i)
      (h0 : stages.regs i = setup.regs i) : staged.regs i = setup.regs i :=
    (heStages.regs_eq hp).trans h0
  have hResCount : staged.regs resultCount = B := stagedKeep (by decide)
    (by rw [hstages]; exact unpackedKeep (by decide) (by decide) (by decide)) |>.trans setup_B
  have hOut : staged.regs outputBase = out := stagedKeep (by decide)
    (by rw [hstages]; exact unpackedKeep (by decide) (by decide) (by decide)) |>.trans setup_out
  have hZero : staged.regs zero = 0 := stagedKeep (by decide)
    (by rw [hstages]; exact unpackedKeep (by decide) (by decide) (by decide)) |>.trans setup_zero
  obtain ⟨hSLo, hSEnd, -, -⟩ := scratch_pair_bounds hStagedRegs.buffers
  have hFrom : Fits W (staged.regs source + B) := h.scratch_end_fits.of_le hSEnd
  have hsepOut : DisjointWords out (WordRAM.pack W (tabulateResult tables)).length (staged.regs source) B := by
    have hh := h.scratch_output
    unfold DisjointWords at *
    change scratch + 2 * B ≤ out ∨ _ at hh
    omega
  apply WP.of_execWithin heStages
  wram_exec
  apply WP.name
  intro packed hp
  have packed_mem : packed.mem = staged.mem := by rw [hp]; rfl
  have packed_regs : TabulatePackRegs W (staged.regs source) out B 0 packed := by
    rw [hp]
    exact ⟨hStagedRegs.width_eq, rfl, hOut, hResCount, hStagedRegs.one_eq, hZero, rfl⟩
  obtain ⟨y, hePack, hyOut, hyFrame⟩ :=
    tabulate_pack_exec hW hFrom h.output_end_fits hsepOut
      (fun i => by rw [packed_mem]; exact hResult i) packed_regs
  apply WP.of_execWithin hePack
  refine ⟨?_, hyOut, fun j hj hj' => ?_⟩
  · have hA : 11 * q ^ d ≤ 11 * B := Nat.mul_le_mul_left _ hqB
    have hdB : d ≤ d * q * B := by
      calc
        d ≤ d * q := Nat.le_mul_of_pos_right _ hq
        _ ≤ _ := Nat.le_mul_of_pos_right _ hb
    have hBB : B ≤ d * q * B :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hq)
    have hD1 : 1 ≤ d * q * B := hb.trans_le hBB
    dsimp only [B] at hA hdB hBB hD1 ⊢
    nlinarith only [hA, hdB, hBB, hD1]
  · rw [hyFrame j hj, packed_mem, hStagedFrame j hj', hStagesFrame j hj']

/-- The callable tabulation code returns the packed contraction and leaves words outside the
output and two scratch buffers unchanged. -/
theorem tabulate_code_exec {W d q μ a phi out scratch : ℕ}
    {tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))} {x : Data 32}
    (h : TabulateCall W d q μ a phi out scratch tables x) :
    ∃ y steps, Exec W tabulateCode x y steps ∧ steps ≤ 110 * (d * q * 2 ^ (μ * d)) ∧
      PackedTableAt W y out (tabulateResult tables) ∧
      ∀ j, OutsideWords out (WordRAM.pack W (tabulateResult tables)).length j →
        OutsideWords scratch (2 * 2 ^ (μ * d)) j → y.mem j = x.mem j := by
  obtain ⟨y, ⟨steps, hs, he⟩, hy, hf⟩ := tabulate_code_execWithin h
  exact ⟨y, steps, he, hs, hy, hf⟩

end DesignPIR.Lib.Tables
