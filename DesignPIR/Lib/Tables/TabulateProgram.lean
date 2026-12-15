import DesignPIR.Lib.Tables.TabulateExec
import DesignPIR.Lib.Tables.TabulateInput
import DesignPIR.Statements.TimeTables
import DesignPIR.Lib.Legacy.Statements.TimeTables

/-! # Tabulation using the frozen list input and output conventions -/

namespace DesignPIR.Lib.Tables

set_option autoImplicit false

open Cslib.WordRAM TabulateReg

/-- Load the tabulation dimensions and allocate a scratch range beyond the input and output.
Return the packed words through the length-prefixed list at address zero. -/
def tabulateListCode : Code Basis.standard 32 :=
  ram[
    zero ← #0; one ← #1;
    temp ← #1; degree ← *temp;
    temp ← #2; alphabet ← *temp;
    temp ← #3; summaryWidth ← *temp;
    arrayBase ← #4; outputBase ← #1; wordSize ← width%;
    resultCount ← summaryWidth * degree; resultCount ← one <<< resultCount;
    temp ← *zero; scratchBase ← temp + resultCount; scratchBase ← scratchBase + one;
    count ← #1; stage ← #0;
    while stage < degree do [⟪tabulatePowerStep⟫];
    factorBase ← count - one; factorBase ← factorBase / wordSize;
    factorBase ← factorBase + one; factorBase ← factorBase + arrayBase;
    ⟪tabulateCode⟫;
    one ← #1; zero ← #0; wordSize ← width%;
    resultCount ← summaryWidth * degree; resultCount ← one <<< resultCount;
    temp ← resultCount - one; temp ← temp / wordSize; temp ← temp + one;
    *zero ← temp
  ]

/-- A width-sufficient run accepts the complete frozen encoding and returns the packed result. -/
theorem tabulate_list_exec {W d q μ : ℕ}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) (hW : 3 ≤ W)
    (hq : 0 < q) (hqs : q ≤ 2 ^ μ) (hd : 0 < d)
    (hf : Fits W (4 * (q ^ d + d * (2 ^ μ * q) + 2 ^ (μ * d)) + 8)) :
    ∃ y, ExecWithin W tabulateListCode (Data.init (tabulateInput W tables)) y
      (150 * (d * q * 2 ^ (μ * d))) ∧
      y.regs zero = 0 ∧ outputList y.mem 0 = WordRAM.pack W (tabulateResult tables) := by
  let n := q ^ d + d * (2 ^ μ * q) + 2 ^ (μ * d)
  let S := 2 ^ μ
  let B := 2 ^ (μ * d)
  let A := tableWords W (q ^ d)
  let L := tableWords W (S * q)
  let input := tabulateInput W tables
  let x : Data 32 := Data.init input
  let scratch := input.length + B + 1
  let phi := 4 + A
  have hW' : 0 < W := by omega
  have hS : 0 < S := by simp [S]
  have hB : 0 < B := by simp [B]
  have hA := length_pack_eq_table_words hW' (pow_pos hq d) tables.1
  have hL (i : Fin d) : (WordRAM.pack W (tables.2 i)).length = L :=
    length_pack_eq_table_words hW' (Nat.mul_pos hS hq) (tables.2 i)
  have hpackA : A ≤ q ^ d := by
    rw [show A = (WordRAM.pack W tables.1).length from hA.symm]
    exact length_pack_le_self (by omega) tables.1
  have hpackL : L ≤ S * q := hL ⟨0, hd⟩ ▸ length_pack_le_self (by omega) (tables.2 ⟨0, hd⟩)
  have hD : d ≤ d * (S * q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hS hq)
  have hLen : input.length = 3 + A + d * L := by
    simp only [input, tabulateInput, List.length_append, List.length_cons, List.length_nil, hA, pack_all_length_eq]
    have hL' := hL ⟨0, hd⟩
    simp only [WordRAM.pack, List.length_ofFn] at hL'
    rw [hL']
  have hLmul := Nat.mul_le_mul_left d hpackL
  have hM : Fits W (4 * n + 8) := hf
  have hcountFits : Fits W (q ^ d) := by
    apply hM.of_le
    unfold n
    omega
  have hdegreeFits : Fits W d := by
    apply hM.of_le
    change d ≤ 4 * (q ^ d + d * (S * q) + B) + 8
    omega
  have hFactorFits : Fits W (S * q) := by
    have hp := Nat.le_mul_of_pos_left (S * q) hd
    apply hM.of_le
    change _ ≤ 4 * (q ^ d + d * (S * q) + B) + 8
    omega
  have h1 : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have h2 : Fits W 2 :=
    (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) hW)
  have h3 : Fits W 3 :=
    (by decide : 3 < 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) hW)
  have h4 : Fits W 4 :=
    (by decide : 4 < 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) hW)
  have h0 : Fits W 0 := by simp [Fits]
  have hmul : Fits W (μ * d) := by
    have hlt : μ * d < B := Nat.lt_two_pow_self
    apply hM.of_le
    change _ ≤ 4 * (q ^ d + d * (S * q) + B) + 8
    omega
  have hBShift : 1 <<< (μ * d) = B := by simp [B, Nat.shiftLeft_eq]
  have hShift : Fits W (1 <<< (μ * d)) := by
    rw [hBShift]
    apply hM.of_le
    change _ ≤ 4 * (q ^ d + d * (S * q) + B) + 8
    omega
  have hScratch : Fits W (input.length + B + 1) := by
    apply hM.of_le
    change _ ≤ 4 * (q ^ d + d * (S * q) + B) + 8
    rw [hLen]
    omega
  have hScratch0 := hScratch.of_le (Nat.le_succ (input.length + B))
  have hA₁ := hcountFits.of_le (Nat.sub_le (q ^ d) 1)
  have hA₂ := hA₁.of_le (Nat.div_le_self (q ^ d - 1) W)
  have hA₃ : Fits W ((q ^ d - 1) / W + 1) := hcountFits.of_le hpackA
  have hA₄ : Fits W ((q ^ d - 1) / W + 1 + 4) := by
    apply hM.of_le
    change A + 4 ≤ 4 * n + 8
    change _ ≤ 4 * (q ^ d + d * (S * q) + B) + 8
    omega
  have hOutLen : (WordRAM.pack W (tabulateResult tables)).length = tableWords W B :=
    length_pack_eq_table_words hW' hB _
  have hBSub : Fits W ((1 <<< (μ * d)) - 1) := hShift.of_le (Nat.sub_le _ _)
  have hBDiv := hBSub.of_le (Nat.div_le_self ((1 <<< (μ * d)) - 1) W)
  have hBLen : Fits W (((1 <<< (μ * d)) - 1) / W + 1) := by
    rw [hBShift, ← show tableWords W B = (B - 1) / W + 1 from rfl, ← hOutLen]
    exact (hBShift ▸ hShift).of_le (length_pack_le_self (by omega) _)
  rw [hBShift] at hBSub hBDiv hBLen
  have h0Mem : x.mem 0 = input.length := Data.init_mem_zero _
  have h1Mem : x.mem 1 = d := rfl
  have h2Mem : x.mem 2 = q := rfl
  have h3Mem : x.mem 3 = μ := rfl
  change ∃ y, ExecWithin W tabulateListCode x y _ ∧ _
  unfold tabulateListCode
  wram_exec [h1, h2, h3, h4, h0, h0Mem, h1Mem, h2Mem, h3Mem,
    hmul, hShift, hBShift, hScratch, hScratch0]
  apply WP.name
  intro setup hsetup
  have setupDegree : setup.regs degree = d := by rw [hsetup]; rfl
  have setupQ : setup.regs alphabet = q := by rw [hsetup]; rfl
  have setupOne : setup.regs one = 1 := by rw [hsetup]; rfl
  have setupStage : setup.regs stage = 0 := by rw [hsetup]; rfl
  have setupCount : setup.regs count = 1 := by rw [hsetup]; rfl
  have setupWidth : setup.regs wordSize = W := by rw [hsetup]; rfl
  obtain ⟨powered, hp, hpCount, -, hpMem⟩ :=
    tabulate_power_exec hq hdegreeFits hcountFits setupDegree setupQ setupOne setupStage setupCount
  have poweredOne : powered.regs one = 1 := (hp.regs_eq (by decide)).trans setupOne
  have poweredWidth : powered.regs wordSize = W := (hp.regs_eq (by decide)).trans setupWidth
  have poweredArray : powered.regs arrayBase = 4 := (hp.regs_eq (by decide)).trans (by rw [hsetup]; rfl)
  apply WP.of_execWithin hp
  wram_exec [hpCount, poweredOne, poweredWidth, poweredArray, hA₁, hA₂, hA₃, hA₄]
  apply WP.name
  intro call hcall
  have callMem : call.mem = x.mem := by
    rw [hcall]
    exact hpMem.trans (by rw [hsetup]; rfl)
  have callKeep {i : Fin 32} (hc : i ≠ factorBase) (hp' : tabulatePowerStep.Preserves i) :
      call.regs i = setup.regs i := by
    rw [hcall]
    simp only [Data.set_regs_of_ne hc]
    exact hp.regs_eq hp'
  have hCall : TabulateCall W d q μ 4 phi 1 scratch tables call := by
    refine ⟨by omega, hq, hqs, hd, hdegreeFits, hFactorFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply hM.of_le
      unfold n
      omega
    · apply hM.of_le
      change 4 + A + d * L ≤ 4 * (q ^ d + d * (S * q) + B) + 8
      omega
    · apply hM.of_le
      unfold n
      omega
    · apply hM.of_le
      change input.length + B + 1 + 2 * B ≤ 4 * (q ^ d + d * (S * q) + B) + 8
      rw [hLen]
      omega
    · unfold DisjointWords
      right
      rw [hA]
      change 4 + A ≤ input.length + B + 1
      rw [hLen]
      omega
    · unfold DisjointWords
      right
      change 4 + A + d * L ≤ input.length + B + 1
      rw [hLen]
      omega
    · unfold DisjointWords
      right
      have hh := length_pack_le_self (by omega : 1 ≤ W) (tabulateResult tables)
      change _ ≤ B at hh
      change 1 + _ ≤ input.length + B + 1
      omega
    · unfold PackedTableAt
      rw [callMem]
      exact tabulate_input_array tables
    · intro i
      unfold PackedTableAt
      rw [callMem]
      exact tabulate_input_factors tables hW' hq i
    · exact (callKeep (by decide) (by decide)).trans setupDegree
    · exact (callKeep (by decide) (by decide)).trans setupQ
    · exact (callKeep (by decide) (by decide)).trans (by rw [hsetup]; rfl)
    · exact (callKeep (by decide) (by decide)).trans (by rw [hsetup]; rfl)
    · rw [hcall, Data.set_regs_self]
      exact Nat.add_comm _ _
    · exact (callKeep (by decide) (by decide)).trans (by rw [hsetup]; rfl)
    · exact (callKeep (by decide) (by decide)).trans (by rw [hsetup]; rfl)
  obtain ⟨packed, t, htab, hcost, hresult, -⟩ := tabulate_code_exec hCall
  have hpackedDegree := (htab.regs_eq (i := degree) (by decide)).trans hCall.degree_reg
  have hpackedSummary := (htab.regs_eq (i := summaryWidth) (by decide)).trans hCall.summary_reg
  apply WP.of_execWithin (show ExecWithin W tabulateCode call packed (110 * (d * q * B)) from
    ⟨t, hcost, htab⟩)
  wram_exec [h1, h0, hpackedDegree, hpackedSummary, hmul, hShift, hBShift, hBSub, hBDiv, hBLen]
  constructor
  · have hD' : d ≤ d * q * B :=
      (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ hB)
    have h1D : 1 ≤ d * q * B := Nat.le_trans hd hD'
    dsimp only [B] at hD' h1D ⊢
    nlinarith only [hD', h1D]
  constructor
  · rfl
  rw [outputList_eq_iff]
  refine ⟨?_, fun i => ?_⟩
  · simp only [Data.write_mem_self, hOutLen]
    rfl
  · simp only [Block.read, Nat.zero_add]
    rw [Data.write_mem_of_ne (by omega : 1 + i.val ≠ 0)]
    change packed.mem (1 + i.val) = _
    rw [hresult _ i.isLt, List.getD_eq_getElem _ _ i.isLt]
    rfl

private theorem runsWithin_iff {α : Type} {r : ℕ} {p : Program Basis.standard r} {k n : ℕ}
    {enc : ℕ → α → List ℕ} {f : ℕ → α → List ℕ} {T : ℕ} :
    WordRAM.RunsWithin p k n enc f T ↔ ∀ (a : α) (W : ℕ), logWidth k n ≤ W →
      InputFits W (enc W a) ∧ ∃ m, ExecutesList W p (.init (enc W a)) (f W a) m ∧ m ≤ T := by
  constructor
  · intro h a W hW
    obtain ⟨hfit, hex⟩ := h W hW
    exact ⟨hfit a, hex a W rfl (hfit a)⟩
  · intro h W hW
    refine ⟨fun a => (h a W hW).1, ?_⟩
    rintro a w rfl -
    exact (h a w hW).2

/-- A uniform program meeting the frozen step and word-width bounds. -/
theorem tabulate : Legacy.Statements.lem_tabulate := by
  refine ⟨151, 5, 32, tabulateListCode.program zero, ?_⟩
  intro μ q d hq hqs hd n
  refine runsWithin_iff.2 fun tables W hW => ?_
  have hw3 : 3 ≤ W := by unfold logWidth at hW; omega
  have hf := tabulate_workspace_fits hW
  refine ⟨tabulate_input_fits tables (by omega) hq hd hf, ?_⟩
  obtain ⟨y, ⟨t, ht, he⟩, hy, ho⟩ := tabulate_list_exec tables hw3 hq hqs hd hf
  have hOutFits : Fits W (WordRAM.pack W (tabulateResult tables)).length := by
    apply hf.of_le
    have hlen := length_pack_le_self (by omega : 1 ≤ W) (tabulateResult tables)
    unfold n
    omega
  have hex := he.executesList zero (by simpa [hy, ho] using hOutFits)
  refine ⟨t + 1, ?_, ?_⟩
  · rwa [hy, ho] at hex
  have hDpos : 1 ≤ d * q * 2 ^ (μ * d) := Nat.mul_pos (Nat.mul_pos hd hq) (by simp)
  apply Nat.le_floor
  have hbound : t + 1 ≤ 151 * (d * q * 2 ^ (μ * d)) := by omega
  exact_mod_cast hbound

end DesignPIR.Lib.Tables
