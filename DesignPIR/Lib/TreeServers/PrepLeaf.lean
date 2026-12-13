import DesignPIR.Lib.TreeServers.ServerSetup
import DesignPIR.Lib.TreeServers.RegionCopy

/-! Fill the frozen packed leaf table one logical region at a time. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit

/-- Bits in one tabulation region of a leaf at the selected depth. -/
def prepLeafRegionLength (J jStar level : ℕ) : ℕ :=
  2 ^ (summaryLength jStar (2 ^ alphabetBits jStar level) *
    truncationBlocks (J - level * jStar) jStar)

theorem prep_leaf_regions_mul (J jStar level : ℕ) :
    2 ^ componentBits J jStar (level + 1) * prepLeafRegionLength J jStar level =
      2 ^ storageBits J jStar level := by
  rw [prepLeafRegionLength, ← pow_add, storageBits]

/-- An individual region is contiguous in the frozen leaf layout. -/
def prepLeafRegion {C R : ℕ} (table : Bits (C * R)) (k : Fin C) : Bits R :=
  fun j => table (finProdFinEquiv (k, j))

/-- The output after the first `done` regions have been installed. -/
def prepLeafPrefix {C R : ℕ} (table : Bits (C * R)) (done : ℕ) : Bits (C * R) :=
  fun j => if j.val < done * R then table j else 0

@[simp] theorem prep_leaf_prefix_zero {C R : ℕ} (table : Bits (C * R)) :
    prepLeafPrefix table 0 = fun _ => 0 := by
  funext j
  simp [prepLeafPrefix]

@[simp] theorem prep_leaf_prefix_all {C R : ℕ} (table : Bits (C * R)) :
    prepLeafPrefix table C = table := by
  funext j
  exact ite_eq_left j.isLt

/-- Installing a region updates the packed prefix even for regions sharing a word. -/
theorem overwrite_prep_leaf_prefix {C R : ℕ} (table : Bits (C * R)) (k : Fin C) :
    overwritePackedRegion (prepLeafPrefix table k.val) (k.val * R) (prepLeafRegion table k) =
      prepLeafPrefix table (k.val + 1) := by
  funext i
  unfold overwritePackedRegion
  simp only [prepLeafPrefix, Nat.add_mul, one_mul]
  split
  · rename_i hi
    rw [ite_eq_left hi.2]
    unfold prepLeafRegion
    congr 1
    apply Fin.ext
    change i.val - k.val * R + R * k.val = i.val
    rw [Nat.mul_comm R]
    omega
  · rename_i hi
    by_cases hlo : i.val < k.val * R
    · rw [ite_eq_left hlo, ite_eq_left (by omega)]
    · rw [ite_eq_right hlo, ite_eq_right (by omega)]

/-- The values preserved across one region callback. Slot `29` carries the bit offset
on entry to the callback, and may be overwritten by the callback. -/
structure PrepLeafRegisters {r : ℕ} (bank : Fin 32 → Fin r)
    (W n J header C R k : ℕ) (x : Data r) : Prop where
  stage : x.regs (bank 0) = J
  components : x.regs (bank 4) = C
  storedLength : x.regs (bank 6) = C * R
  databaseLength : x.regs (bank 16) = n
  databaseBase : x.regs (bank 18) = 3
  outputHeader : x.regs (bank 20) = header
  scratchBase : x.regs (bank 24) = header + 1 + packedWordCount W (C * R)
  outputBase : x.regs (bank 25) = header + 1
  outputWords : x.regs (bank 26) = packedWordCount W (C * R)
  index : x.regs (bank 27) = k
  regionLength : x.regs (bank 28) = R
  one : x.regs (bank 30) = 1

/-- The loop state records an exact packed prefix and preserves the entire input. -/
structure PrepLeafInvariant {r : ℕ} (bank : Fin 32 → Fin r)
    (W n J header C R : ℕ) (table : Bits (C * R)) (origin : Data r) (k : ℕ) (x : Data r) : Prop where
  regs : PrepLeafRegisters bank W n J header C R k x
  packed : Block.HoldsList (header + 1) (pack W (prepLeafPrefix table k)) x.mem
  inputFrame : ∀ a < header, x.mem a = origin.mem a

/-- Entry to the callback includes the offset into the packed leaf table. -/
structure PrepLeafRegionCall {r : ℕ} (bank : Fin 32 → Fin r)
    (W n J header C R : ℕ) (table : Bits (C * R)) (origin : Data r) (k : Fin C) (x : Data r) : Prop where
  state : PrepLeafInvariant bank W n J header C R table origin k.val x
  offset : x.regs (bank 29) = k.val * R

/-- A successful callback installs exactly one region and retains the input frame. -/
structure PrepLeafRegionResult {r : ℕ} (bank : Fin 32 → Fin r)
    (W n J header C R : ℕ) (table : Bits (C * R)) (origin : Data r) (k : Fin C) (y : Data r) : Prop where
  regs : PrepLeafRegisters bank W n J header C R k.val y
  packed : Block.HoldsList (header + 1)
    (pack W (overwritePackedRegion (prepLeafPrefix table k.val) (k.val * R) (prepLeafRegion table k))) y.mem
  inputFrame : ∀ a < header, y.mem a = origin.mem a

private def prepSetupBank {r : ℕ} (bank : Fin 32 → Fin r) : Fin 24 → Fin r :=
  bank ∘ Fin.castAdd 8

private def prepLeafInitGlue {r : ℕ} (bank : Fin 32 → Fin r) : Code Basis.standard r :=
  .seq (.op (.const (bank 30) 1)) <|
  .seq (.op (.bin .add (bank 25) (bank 20) (bank 30))) <|
  .seq (.op (.bin .add (bank 24) (bank 25) (bank 26))) <|
  .seq (.op (.bin .div (bank 28) (bank 6) (bank 4))) <|
       (.op (.const (bank 27) 0))

private def prepLeafInitCode {r : ℕ} (bank : Fin 32 → Fin r) : Code Basis.standard r :=
  .seq (packedWordCountCode (bank 26) (bank 6) (bank 21) (bank 22) (bank 23)) (prepLeafInitGlue bank)

private def prepLeafRegionBody {r : ℕ} (bank : Fin 32 → Fin r)
    (regionCode : Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.bin .mul (bank 29) (bank 27) (bank 28))) <|
  .seq regionCode (.op (.bin .add (bank 27) (bank 27) (bank 30)))

/-- Run every region in component-code order, then return the packed list at slot `20`. -/
def prepLeafCode {r : ℕ} (bank : Fin 32 → Fin r) (regionCode : Code Basis.standard r)
    (jStar level : ℕ) : Code Basis.standard r :=
  .seq ((serverSetupCode .prep jStar level).rename (prepSetupBank bank)) <|
  .seq (prepLeafInitCode bank) <|
  .seq (.loop (.lt (bank 27) (bank 4)) (prepLeafRegionBody bank regionCode))
    (.op (.store (bank 20) (bank 26)))

/-- Time of the leaf wrapper, excluding the halt of the compiled program. -/
def prepLeafTime (n jStar level C regionTime : ℕ) : ℕ :=
  serverSetupTime n jStar level + C * (regionTime + 4) + 16

private theorem PrepLeafRegisters.update_offset {r W n J header C R k : ℕ}
    {bank : Fin 32 → Fin r} {x : Data r} (hbank : bank.Injective)
    (h : PrepLeafRegisters bank W n J header C R k x) (offset : ℕ) :
    PrepLeafRegisters bank W n J header C R k (x.set (bank 29) offset) := by
  obtain ⟨h0, h4, h6, h16, h18, h20, h24, h25, h26, h27, h28, h30⟩ := h
  constructor <;> simp +decide [Data.set, hbank.eq_iff, *]

private theorem PrepLeafRegisters.update_index {r W n J header C R k : ℕ}
    {bank : Fin 32 → Fin r} {x : Data r} (hbank : bank.Injective)
    (h : PrepLeafRegisters bank W n J header C R k x) (index : ℕ) :
    PrepLeafRegisters bank W n J header C R index (x.set (bank 27) index) := by
  obtain ⟨h0, h4, h6, h16, h18, h20, h24, h25, h26, h27, h28, h30⟩ := h
  constructor <;> simp +decide [Data.set, hbank.eq_iff, *]

private theorem prep_leaf_region_body_execWithin {r W n J header C R T : ℕ}
    (bank : Fin 32 → Fin r) (hbank : bank.Injective) (regionCode : Code Basis.standard r)
    (table : Bits (C * R)) (origin : Data r) (hC : Fits W C) (hD : Fits W (C * R))
    (hregion : ∀ (k : Fin C) (u : Data r), PrepLeafRegionCall bank W n J header C R table origin k u →
      ∃ v, ExecWithin W regionCode u v T ∧ PrepLeafRegionResult bank W n J header C R table origin k v)
    {x : Data r} {k : ℕ} (hk : k < C) (h : PrepLeafInvariant bank W n J header C R table origin k x) :
    ∃ y, ExecWithin W (prepLeafRegionBody bank regionCode) x y (T + 2) ∧
      PrepLeafInvariant bank W n J header C R table origin (k + 1) y ∧ y.regs (bank 27) = k + 1 := by
  let a := x.set (bank 29) (k * R)
  have hcalc : ExecWithin W (.op (.bin .mul (bank 29) (bank 27) (bank 28)) : Code Basis.standard r) x a 1 := by
    have hfit := hD.of_le (Nat.mul_le_mul_right R hk.le)
    simpa only [a, BinOp.eval, h.regs.index, h.regs.regionLength] using
      (ExecWithin.bin (w := W) (x := x) (d := bank 29) (i := bank 27) (j := bank 28) (f := .mul)
        (by simpa only [BinOp.eval, h.regs.index, h.regs.regionLength] using hfit))
  have ha : PrepLeafRegionCall bank W n J header C R table origin ⟨k, hk⟩ a := by
    refine ⟨⟨h.regs.update_offset hbank _, h.packed, h.inputFrame⟩, ?_⟩
    simp [a, Data.set]
  obtain ⟨v, hv, hpost⟩ := hregion ⟨k, hk⟩ a ha
  let y := v.set (bank 27) (k + 1)
  have hinc : ExecWithin W (.op (.bin .add (bank 27) (bank 27) (bank 30)) : Code Basis.standard r) v y 1 := by
    have hvfit := hC.of_le hk
    simpa only [y, hpost.regs.index, hpost.regs.one, BinOp.eval] using
      (ExecWithin.bin (w := W) (x := v) (d := bank 27) (i := bank 27) (j := bank 30) (f := .add)
        (by simpa only [BinOp.eval, hpost.regs.index, hpost.regs.one] using hvfit))
  have hy := hpost.regs.update_index hbank (k + 1)
  refine ⟨y, (hcalc.seq (hv.seq hinc)).mono (by omega), ⟨hy, ?_, hpost.inputFrame⟩, hy.index⟩
  have hpacked := hpost.packed
  rw [overwrite_prep_leaf_prefix] at hpacked
  exact hpacked

set_option maxHeartbeats 900000 in
private theorem prep_leaf_init_execWithin {r W n J header C R : ℕ}
    (bank : Fin 32 → Fin r) (hbank : bank.Injective) {x : Data r}
    (hW : 0 < W) (hC : 0 < C) (hD : Fits W (C * R))
    (hend : Fits W (header + 1 + packedWordCount W (C * R)))
    (hj : x.regs (bank 0) = J) (hc : x.regs (bank 4) = C) (hd : x.regs (bank 6) = C * R)
    (hn : x.regs (bank 16) = n) (hdb : x.regs (bank 18) = 3) (hh : x.regs (bank 20) = header) :
    ∃ y, ExecWithin W (prepLeafInitCode bank) x y 13 ∧
      PrepLeafRegisters bank W n J header C R 0 y ∧ y.mem = x.mem := by
  have hp : Function.Injective ![bank 26, bank 6, bank 21, bank 22, bank 23] := by
    have he : ![bank 26, bank 6, bank 21, bank 22, bank 23] =
        bank ∘ (![26, 6, 21, 22, 23] : Fin 5 → Fin 32) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact hbank.comp (by decide)
  obtain ⟨z, hz, hzw, hzd, hzm, hzframe⟩ := packed_word_count_code_exec_within
    (x := x) (by exact hp) hW (hd.symm ▸ hD)
  have hf (i : Fin 32) (h26 : i ≠ 26) (h6 : i ≠ 6) (h21 : i ≠ 21) (h22 : i ≠ 22) (h23 : i ≠ 23) :
      z.regs (bank i) = x.regs (bank i) :=
    hzframe _ (hbank.ne h26) (hbank.ne h6) (hbank.ne h21) (hbank.ne h22) (hbank.ne h23)
  have hzJ := (hf 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hj
  have hzC := (hf 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc
  have hzN := (hf 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn
  have hzDb := (hf 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdb
  have hzHeader := (hf 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hh
  have hzD := hzd.trans hd
  have hzCount : z.regs (bank 26) = packedWordCount W (C * R) := by rwa [hd] at hzw
  have hdiv : C * R / C = R := Nat.mul_div_cancel_left _ hC
  have hR : Fits W R := hD.of_le (Nat.le_mul_of_pos_left _ hC)
  have hOutputBase : Fits W (header + 1) := hend.of_le (Nat.le_add_right ..)
  obtain ⟨y, hy, hregs, hm⟩ : ∃ y, Exec W (prepLeafInitGlue bank) z y 5 ∧
      PrepLeafRegisters bank W n J header C R 0 y ∧ y.mem = z.mem := by
    unfold prepLeafInitGlue
    wram_exec (disch := first | assumption | exact fits_zero W | exact fits_one hW.ne')
      [hbank, hzHeader, hzCount, hzC, hzD, hdiv]
    refine ⟨?_, rfl⟩
    constructor <;> wram_simp [hbank, hzJ, hzC, hzD, hzN, hzDb, hzHeader, hzCount, hdiv]
  exact ⟨y, hz.seq hy.within, hregs, hm.trans hzm⟩

private theorem initial_prep_leaf_prefix {r W n b C R : ℕ} {x : Data r} {db : Bits n}
    (hW : 0 < W) (hmem : x.mem = (Data.init (n :: b :: pack W db) : Data r).mem)
    (table : Bits (C * R)) :
    Block.HoldsList (3 + packedWordCount W n + 1) (pack W (prepLeafPrefix table 0)) x.mem := by
  rw [prep_leaf_prefix_zero]
  intro i
  change x.mem (3 + packedWordCount W n + 1 + i.val) =
    (pack W (fun _ : Fin (C * R) => 0))[i.val]
  rw [get_elem_pack _ _ i.isLt]
  have hz : wordOfBits (chunkBits W (fun _ : Fin (C * R) => 0) i.val) = 0 := by
    unfold wordOfBits
    apply Finset.sum_eq_zero
    intro j _
    simp [chunkBits]
  rw [hz, hmem]
  change (Data.init (n :: b :: pack W db) : Data r).mem (3 + packedWordCount W n + 1 + i.val) = 0
  rw [show 3 + packedWordCount W n + 1 + i.val = (3 + packedWordCount W n + i.val) + 1 by omega,
    Data.init_mem_succ]
  apply List.getD_eq_default
  simp only [List.length_cons, length_pack hW]
  omega

/-- The input memory frame makes the original packed database available to every callback. -/
theorem PrepLeafInvariant.holds_database {r W n J C R k b : ℕ} {bank : Fin 32 → Fin r}
    {table : Bits (C * R)} {origin x : Data r} {db : Bits n} (hW : 0 < W)
    (hmem : origin.mem = (Data.init (n :: b :: pack W db) : Data r).mem)
    (h : PrepLeafInvariant bank W n J (3 + packedWordCount W n) C R table origin k x) :
    Block.HoldsList 3 (pack W db) x.mem := by
  intro i
  have hi : i.val < packedWordCount W n := by simpa only [length_pack hW] using i.isLt
  change x.mem (3 + i.val) = (pack W db)[i.val]
  rw [h.inputFrame _ (Nat.add_lt_add_left hi 3), hmem]
  rw [show 3 + i.val = (i.val + 1 + 1) + 1 by omega, Data.init_mem_succ]
  simpa only [List.getD_cons_succ] using List.getD_eq_getElem (pack W db) 0 i.isLt

set_option maxHeartbeats 1000000 in
/-- Compose setup and all callback executions into the frozen packed preprocessing output.
Only the output list's length is stored outside the regions computed by the callback. -/
theorem prep_leaf_code_execWithin {r W n b jStar level C R T : ℕ}
    (bank : Fin 32 → Fin r) (hbank : bank.Injective) (regionCode : Code Basis.standard r)
    {x : Data r} (db : Bits n) (table : Bits (C * R))
    (hmem : x.mem = (Data.init (n :: b :: pack W db) : Data r).mem)
    (hW : 0 < W) (hn : 2 ≤ n) (hfit : Fits W (2 * n))
    (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i)
    (hC : C = 2 ^ componentBits (firstTreeStage n) jStar (level + 1))
    (hD : C * R = 2 ^ storageBits (firstTreeStage n) jStar level)
    (hend : Fits W (3 + packedWordCount W n + 1 + packedWordCount W (C * R)))
    (hregion : ∀ (k : Fin C) (u : Data r),
      PrepLeafRegionCall bank W n (firstTreeStage n) (3 + packedWordCount W n) C R table x k u →
      ∃ v, ExecWithin W regionCode u v T ∧
        PrepLeafRegionResult bank W n (firstTreeStage n) (3 + packedWordCount W n) C R table x k v) :
    ∃ y, ExecWithin W (prepLeafCode bank regionCode jStar level) x y (prepLeafTime n jStar level C T) ∧
      y.regs (bank 20) = 3 + packedWordCount W n ∧
      outputList y.mem (y.regs (bank 20)) = pack W table ∧
      (∀ a < 3 + packedWordCount W n, y.mem a = x.mem a) := by
  let J := firstTreeStage n
  let header := 3 + packedWordCount W n
  have hheader : (x.comap (prepSetupBank bank)).mem 1 = n := by
    change x.mem 1 = n
    rw [hmem]
    rfl
  have hfitHeader : Fits W header := hend.of_le (by dsimp [header]; omega)
  have hfitD : Fits W (C * R) := hD.symm ▸ (hfits level le_rfl).stored
  have hCpos : 0 < C := hC.symm ▸ Nat.two_pow_pos _
  have hfitC : Fits W C := by
    rw [hC]
    exact ((hfits level le_rfl).stored).of_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hsb : (prepSetupBank bank).Injective := hbank.comp (Fin.castAdd_injective 24 8)
  obtain ⟨a, ha, haPost, _⟩ := TreeMain.execBounded_rename_post hsb (L := 2) (x := x)
    (server_setup_code_execBounded .prep hheader (by decide) hn hfit hstage hfits hfitHeader)
  have ha0 : a.regs (bank 0) = J := haPost.stage
  have ha4 : a.regs (bank 4) = C := haPost.components.trans hC.symm
  have ha6 : a.regs (bank 6) = C * R := haPost.storedLength.trans hD.symm
  have ha16 : a.regs (bank 16) = n := haPost.databaseLength
  have ha18 : a.regs (bank 18) = 3 := haPost.payloadBase
  have ha20 : a.regs (bank 20) = header := haPost.payloadEnd
  have ham : a.mem = x.mem := haPost.mem
  obtain ⟨u, hu, huRegs, hum⟩ := prep_leaf_init_execWithin bank hbank hW hCpos hfitD hend
    ha0 ha4 ha6 ha16 ha18 ha20
  have huMem : u.mem = x.mem := hum.trans ham
  have hprefix := initial_prep_leaf_prefix hW (huMem.trans hmem) table
  let Inv := PrepLeafInvariant bank W n J header C R table x
  have huInv : Inv (u.regs (bank 27)) u := by
    rw [huRegs.index]
    exact ⟨huRegs, hprefix, fun a _ => congrFun huMem a⟩
  obtain ⟨v, hv, hvInv, _⟩ := ExecWithin.loop_count (body := prepLeafRegionBody bank regionCode)
    (index := bank 27) (limit := bank 4) (T := T + 2) Inv
    (fun _ h => h.regs.components)
    (fun _ h hi => prep_leaf_region_body_execWithin bank hbank regionCode table x hfitC hfitD hregion hi h)
    (x := u) (by rw [huRegs.index]; exact Nat.zero_le _) huInv
  let y := v.write header (packedWordCount W (C * R))
  have hy : ExecWithin W (.op (.store (bank 20) (bank 26)) : Code Basis.standard r) v y 1 := by
    simpa only [y, hvInv.regs.outputHeader, hvInv.regs.outputWords] using
      (ExecWithin.store (B := Basis.standard) (w := W) (x := v) (a := bank 20) (s := bank 26))
  have hyHeader : y.regs (bank 20) = header := hvInv.regs.outputHeader
  refine ⟨y, (ha.toExecWithin.seq (hu.seq (hv.seq hy))).mono ?_, hyHeader, ?_, ?_⟩
  · rw [huRegs.index, Nat.sub_zero]
    unfold prepLeafTime
    have eq : T + 2 + 2 = T + 4 := by omega
    rw [eq]
    omega
  · rw [hyHeader, outputList_eq_iff]
    refine ⟨?_, ?_⟩
    · simp [y, Data.write, length_pack hW]
    · have hp := hvInv.packed
      rw [prep_leaf_prefix_all] at hp
      intro i
      change y.mem (header + 1 + i.val) = (pack W table)[i.val]
      rw [show y.mem (header + 1 + i.val) = v.mem (header + 1 + i.val) by
        have hne : header + 1 + i.val ≠ header := by omega
        simp [y, Data.write, hne]]
      exact hp i
  · intro a ha'
    have hne : a ≠ header := by omega
    exact (show y.mem a = v.mem a by simp [y, Data.write, hne]).trans (hvInv.inputFrame a ha')

/-- The setup width also admits the first free word following the packed output. -/
theorem prep_leaf_output_end_fits {W n jStar level : ℕ} (hn : 2 ≤ n)
    (hW : logWidth (serverSetupWidth jStar level) n ≤ W) :
    Fits W (3 + packedWordCount W n + 1 +
      packedWordCount W (2 ^ storageBits (firstTreeStage n) jStar level)) := by
  let k := 4 + ∑ i ∈ Finset.range (level + 1), storageWidth jStar i
  let V := logWidth k n
  let D := 2 ^ storageBits (firstTreeStage n) jStar level
  have hk_eq : k + 1 = serverSetupWidth jStar level := by
    unfold k serverSetupWidth
    omega
  have hv : V + 1 ≤ W := by
    apply le_trans _ hW
    rw [← hk_eq]
    change k * (Nat.log 2 n + 1) + 1 ≤ (k + 1) * (Nat.log 2 n + 1)
    rw [Nat.add_mul k 1, one_mul]
    omega
  have hWpos : 0 < W := by omega
  have hstore : storageWidth jStar level ≤ k :=
    (Finset.single_le_sum (f := storageWidth jStar) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans (Nat.le_add_left _ _)
  have hD : Fits V D := stored_length_fits hn (logWidth_mono hstore le_rfl)
  have hV₄ : logWidth 4 n ≤ V := logWidth_mono (Nat.le_add_right ..) le_rfl
  have hl : Fits V (3 + packedWordCount W n + 1) := by
    apply fits_of_lt_succ_pow hV₄
    have hcount := packed_word_count_le hWpos n
    calc
      3 + packedWordCount W n + 1 ≤ n + 4 := by omega
      _ < (n + 1) ^ 2 := by nlinarith
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hr : Fits V (packedWordCount W D) := hD.of_le (packed_word_count_le hWpos D)
  have hsum : Fits (V + 1) (3 + packedWordCount W n + 1 + packedWordCount W D) := by
    unfold Fits at hl hr ⊢
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_lt_add hl hr
  exact hsum.mono hv

private theorem pow_two_stage_le_log_succ {n : ℕ} (hn : 2 ≤ n) :
    2 ^ firstTreeStage n ≤ Nat.log 2 n + 1 := by
  rw [TwoClient.first_tree_stage_eq_log_clog hn]
  have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  exact (Nat.pow_log_le_self 2 hc.ne').trans
    (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le)

private theorem square_le_twice_two_pow (J : ℕ) : J ^ 2 ≤ 2 * 2 ^ J := by
  induction J with
  | zero => decide
  | succ i ih =>
    by_cases hi : i ≤ 2
    · interval_cases i <;> decide
    · have h₃ : 3 ≤ i := by omega
      have hmul : 3 * i ≤ i * i := Nat.mul_le_mul_right i h₃
      have hsq : (i + 1) ^ 2 ≤ 2 * i ^ 2 := by nlinarith only [h₃, hmul]
      calc
        (i + 1) ^ 2 ≤ 2 * i ^ 2 := hsq
        _ ≤ 2 * (2 * 2 ^ i) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (i + 1) := by rw [pow_succ]; ac_rfl

private theorem server_setup_time_le_log_succ {n jStar level : ℕ} (hn : 4 ≤ n) :
    serverSetupTime n jStar level ≤ (53 + 140 * 2 ^ jStar * (level + 1)) * (Nat.log 2 n + 1) := by
  let J := firstTreeStage n
  let L := Nat.log 2 n + 1
  have hclog : Nat.clog 2 n ≤ L :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
  have hsmall : 2 ≤ Nat.clog 2 n := by
    by_contra! h
    have hp := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.clog 2 n ≤ 1 by omega))
    norm_num at hp
    omega
  have hJ : 1 ≤ J := by
    rw [show J = firstTreeStage n from rfl, TwoClient.first_tree_stage_eq_log_clog (by omega)]
    exact Nat.le_log_of_pow_le (by decide) hsmall
  have hJle : J ≤ L := by
    rw [show J = firstTreeStage n from rfl, TwoClient.first_tree_stage_eq_log_clog (by omega)]
    exact (Nat.log_le_self ..).trans hclog
  have hL : 1 ≤ L := Nat.succ_pos _
  have hs : TwoClient.stageSteps n ≤ 25 * L := by
    unfold TwoClient.stageSteps
    change 4 * (Nat.clog 2 n + J + 1) + 13 ≤ 25 * L
    omega
  have hsquare : J ^ 2 ≤ 2 * L := (square_le_twice_two_pow J).trans
    (Nat.mul_le_mul_left 2 (pow_two_stage_le_log_succ (by omega)))
  have hquad : 70 * (2 ^ jStar * J ^ 2) * (level + 1) ≤ 140 * 2 ^ jStar * (level + 1) * L := by
    calc
      _ = (70 * 2 ^ jStar * (level + 1)) * J ^ 2 := by ac_rfl
      _ ≤ (70 * 2 ^ jStar * (level + 1)) * (2 * L) := Nat.mul_le_mul_left _ hsquare
      _ = _ := by ring
  have hoffset : 28 ≤ 28 * L := Nat.le_mul_of_pos_right _ hL
  calc
    _ ≤ TwoClient.stageSteps n + 70 * (2 ^ jStar * J ^ 2) * (level + 1) + 28 :=
      server_setup_time_le hJ
    _ ≤ 25 * L + (140 * 2 ^ jStar * (level + 1) * L) + 28 * L :=
      Nat.add_le_add (Nat.add_le_add hs hquad) hoffset
    _ = _ := by ring

/-- Charge the wrapper, callbacks, final halt and a caller's fixed extra steps against
this leaf's own stored bit length and the binary logarithm of the database length. -/
theorem prep_leaf_time_le_allowance {n jStar level C R T K : ℕ} (hn : 4 ≤ n)
    (hC : 0 < C) (hR : 0 < R)
    (hT : T ≤ K * (truncationBlocks (firstTreeStage n - level * jStar) jStar * R))
    (extra : ℕ) :
    prepLeafTime n jStar level C T + 1 + extra ≤
      ⌊((2 * (K + 74 + 140 * 2 ^ jStar * (level + 1) + extra) : ℕ) : ℝ) *
        (C * R : ℕ) * Real.logb 2 n⌋₊ := by
  let L := Nat.log 2 n + 1
  let d := truncationBlocks (firstTreeStage n - level * jStar) jStar
  let B := 140 * 2 ^ jStar * (level + 1)
  let c := K + 74 + B + extra
  have hL : 1 ≤ L := Nat.succ_pos _
  have hD : 1 ≤ C * R := Nat.mul_pos hC hR
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hdL : d ≤ L :=
    (Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans (Nat.sub_le ..))).trans
      (pow_two_stage_le_log_succ (by omega))
  have hsetup : serverSetupTime n jStar level ≤ (53 + B) * (C * R * L) := by
    exact (server_setup_time_le_log_succ hn).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left L hD))
  have hT' : T + 4 ≤ (K + 4) * (d * R) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hT (Nat.le_mul_of_pos_right 4 (Nat.mul_pos hd hR))
  have hloop : C * (T + 4) ≤ (K + 4) * (C * R * L) := by
    calc
      _ ≤ C * ((K + 4) * (d * R)) := Nat.mul_le_mul_left C hT'
      _ = (K + 4) * (C * R * d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdL)
  have hglue : 17 + extra ≤ (17 + extra) * (C * R * L) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hL)
  have htotal : prepLeafTime n jStar level C T + 1 + extra ≤ c * (C * R * L) := by
    calc
      _ = serverSetupTime n jStar level + C * (T + 4) + (17 + extra) := by
        unfold prepLeafTime
        omega
      _ ≤ (53 + B) * (C * R * L) + (K + 4) * (C * R * L) + (17 + extra) * (C * R * L) :=
        Nat.add_le_add (Nat.add_le_add hsetup hloop) hglue
      _ = _ := by unfold c; ring
  have hlog₁ : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by exact_mod_cast (show 2 ≤ n by omega))
  have hlog : (L : ℝ) ≤ 2 * Real.logb 2 n := by
    dsimp [L]
    push_cast
    have hlog₀ : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := Real.natLog_le_logb n 2
    simpa only [two_mul] using add_le_add hlog₀ hlog₁
  apply Nat.le_floor
  calc
    _ ≤ ((c * (C * R * L) : ℕ) : ℝ) := by exact_mod_cast htotal
    _ = (c : ℝ) * ((C * R : ℕ) : ℝ) * L := by push_cast; ring
    _ ≤ (c : ℝ) * ((C * R : ℕ) : ℝ) * (2 * Real.logb 2 n) := by gcongr
    _ = _ := by push_cast; unfold c B; push_cast; ring

end DesignPIR.Lib.TreeServers
