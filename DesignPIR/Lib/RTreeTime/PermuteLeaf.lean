import DesignPIR.Lib.RTreeTime.LeafAddress
import DesignPIR.Lib.RTreeTime.PackedAppend
import DesignPIR.Lib.RTables.Segments

/-! # Reverse the summary digits in each packed leaf region -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeServers TreeBuild RTimingFacts
open Finset

private def reversePrefix (radix offset count : ℕ) : ℕ :=
  ∑ j : Fin count, (offset / radix ^ (Fin.rev j).val % radix) * radix ^ j.val

private theorem reversePrefix_zero (radix offset : ℕ) : reversePrefix radix offset 0 = 0 := by
  simp [reversePrefix]

private theorem reversePrefix_succ (radix offset k : ℕ) :
    reversePrefix radix offset (k + 1) =
      reversePrefix radix offset k * radix + (offset / radix ^ k % radix) := by
  rw [reversePrefix, Fin.sum_univ_succ, reversePrefix, Finset.sum_mul]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
  rw [Nat.add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have hj : (Fin.rev j.succ).val = (Fin.rev j).val := by
      simp only [Fin.val_rev, Fin.val_succ]
      omega
    rw [hj, pow_succ, Nat.mul_assoc]

private theorem reversePrefix_lt {radix : ℕ} (hr : 0 < radix) (offset k : ℕ) :
    reversePrefix radix offset k < radix ^ k := by
  induction k with
  | zero => simp [reversePrefix_zero]
  | succ k ih =>
    rw [reversePrefix_succ, pow_succ]
    calc
      _ < reversePrefix radix offset k * radix + radix :=
        Nat.add_lt_add_left (Nat.mod_lt _ hr) _
      _ = (reversePrefix radix offset k + 1) * radix := (Nat.add_one_mul _ _).symm
      _ ≤ radix ^ k * radix := Nat.mul_le_mul_right _ ih

private theorem leaf_summary_digit {d μ : ℕ} (i : Fin (2 ^ (d * μ))) (j : Fin d) :
    (leafSummaryCode (leafSummaryTupleCode.symm i j)).val =
      i.val / (2 ^ μ) ^ j.val % (2 ^ μ) := by
  let E := @leafSummaryTupleCode d μ
  let t := E.symm i
  have hi : (Fin.cast (by rw [← pow_mul, Nat.mul_comm]) (finFunctionFinEquiv (leafSummaryCode ∘ t))) = i := by
    rw [← leafSummaryTupleCode_apply]
    exact E.apply_symm_apply i
  have hval := congrArg Fin.val hi
  have he := finFunctionFinEquiv.symm_apply_apply (leafSummaryCode ∘ t)
  have hj := congrArg (fun f => (f j).val) he
  change ((finFunctionFinEquiv (leafSummaryCode ∘ t)).val / (2 ^ μ) ^ j.val % (2 ^ μ)) =
    (leafSummaryCode (t j)).val at hj
  change (finFunctionFinEquiv (leafSummaryCode ∘ t)).val = i.val at hval
  rw [hval] at hj
  exact hj.symm

private theorem reverse_summary_val {d μ : ℕ} (i : Fin (2 ^ (d * μ))) :
    (reverseSummaryOffset d μ i).val = reversePrefix (2 ^ μ) i.val d := by
  rw [← leafSummaryTupleCode.apply_symm_apply i, reverse_summary_offset_encode,
    leafSummaryTupleCode_val, reversePrefix]
  exact Finset.sum_congr rfl (fun j _ => by rw [Function.comp_apply, leaf_summary_digit,
    leafSummaryTupleCode.apply_symm_apply])

private theorem reverse_region_val {c d μ : ℕ} (i : Fin (c * 2 ^ (d * μ))) :
    (reverseRegionOffsets c d μ i).val = i.val / 2 ^ (d * μ) * 2 ^ (d * μ) +
      reversePrefix (2 ^ μ) (i.val % 2 ^ (d * μ)) d := by
  let j := finProdFinEquiv.symm i
  have hi : finProdFinEquiv j = i := finProdFinEquiv.apply_symm_apply i
  conv_lhs => rw [← hi, ← Prod.eta j, reverse_region_offsets_encode]
  change (reverseSummaryOffset d μ j.2).val + 2 ^ (d * μ) * j.1.val =
    i.val / 2 ^ (d * μ) * 2 ^ (d * μ) + reversePrefix (2 ^ μ) (i.val % 2 ^ (d * μ)) d
  rw [reverse_summary_val]
  change reversePrefix (2 ^ μ) (i.val % 2 ^ (d * μ)) d + 2 ^ (d * μ) * (i.val / 2 ^ (d * μ)) = _
  ac_rfl

namespace PermuteLeafReg

private abbrev inputBase : Fin 24 := 0
private abbrev outputBase : Fin 24 := 1
private abbrev outputOffset : Fin 24 := 2
private abbrev components : Fin 24 := 3
private abbrev blocks : Fin 24 := 4
private abbrev summaryWidth : Fin 24 := 5
private abbrev regionSize : Fin 24 := 6
private abbrev cursor : Fin 24 := 7
private abbrev limit : Fin 24 := 8
private abbrev one : Fin 24 := 9
private abbrev radix : Fin 24 := 10
private abbrev regionStart : Fin 24 := 11
private abbrev remaining : Fin 24 := 12
private abbrev reversed : Fin 24 := 13
private abbrev digitIndex : Fin 24 := 14
private abbrev digit : Fin 24 := 15
private abbrev inputIndex : Fin 24 := 16
private abbrev outputIndex : Fin 24 := 17
private abbrev bit : Fin 24 := 18
private abbrev width : Fin 24 := 19
private abbrev address : Fin 24 := 20
private abbrev bitShift : Fin 24 := 21
private abbrev mask : Fin 24 := 22
private abbrev word : Fin 24 := 23

end PermuteLeafReg

open PermuteLeafReg

private def reverseDigitStep : Code Basis.standard 24 :=
  ram[
    digit ← remaining % radix; reversed ← reversed * radix; reversed ← reversed + digit;
    remaining ← remaining / radix; digitIndex ← digitIndex + one
  ]

private def reverseDigitLoop : Code Basis.standard 24 :=
  .loop (.lt digitIndex blocks) reverseDigitStep

private def reverseDigitInit : Code Basis.standard 24 :=
  ram[
    regionStart ← cursor / regionSize; regionStart ← regionStart * regionSize;
    remaining ← cursor % regionSize; reversed ← #0; digitIndex ← #0
  ]

private def permuteLeafAddress : Code Basis.standard 24 :=
  ram[inputIndex ← regionStart + reversed; outputIndex ← outputOffset + cursor]

private def permuteLeafRead : Code Basis.standard 24 :=
  readBitCode bit inputBase inputIndex width address bitShift

private def permuteLeafWrite : Code Basis.standard 24 :=
  writeBitCode outputBase outputIndex bit width address bitShift mask word

private def permuteLeafIndices : Code Basis.standard 24 :=
  .seq reverseDigitInit (.seq reverseDigitLoop permuteLeafAddress)

private def permuteLeafStep : Code Basis.standard 24 :=
  .seq permuteLeafIndices <| .seq permuteLeafRead <| .seq permuteLeafWrite (.op (.bin .add cursor cursor one))

private def permuteLeafInit : Code Basis.standard 24 :=
  ram[
    one ← #1; cursor ← #0; radix ← one <<< summaryWidth;
    regionSize ← blocks * summaryWidth; regionSize ← one <<< regionSize;
    limit ← components * regionSize
  ]

private def permutePackedLeafCore : Code Basis.standard 24 :=
  .seq permuteLeafInit (.loop (.lt cursor limit) permuteLeafStep)

/-- Reverse the summary digits within each region of a packed leaf, copying into the given
destination interval. Bank slots 0 to 5 contain the source base, destination base, destination
bit offset, component count, number of summary blocks and width of one summary block. -/
def permutePackedLeafCode {r : ℕ} (bank : Fin 24 → Fin r) : Code Basis.standard r :=
  permutePackedLeafCore.rename bank

private structure ReverseRegs (d b offset k : ℕ) (x : Data 24) : Prop where
  blocks_eq : x.regs blocks = d
  radix_eq : x.regs radix = b
  one_eq : x.regs one = 1
  remaining_eq : x.regs remaining = offset / b ^ k
  reversed_eq : x.regs reversed = reversePrefix b offset k
  index_eq : x.regs digitIndex = k

private theorem reverse_digit_loop_execBounded {W B d b offset : ℕ} {x : Data 24}
    (hb : 0 < b) (hoff : offset < b ^ d) (hd : Fits W d) (hcount : Fits W (b ^ d))
    (hx : ReverseRegs d b offset 0 x) :
    ∃ y, ExecBounded W B reverseDigitLoop x y (7 * d + 2) ∧
      y.regs reversed = reversePrefix b offset d ∧ y.mem = x.mem := by
  let P (k : ℕ) (s : Data 24) := ReverseRegs d b offset k s ∧ s.mem = x.mem
  have hstart : P (x.regs digitIndex) x := by
    rw [hx.index_eq]
    exact ⟨hx, rfl⟩
  have hstep (s : Data 24) (hs : P (s.regs digitIndex) s) (hi : s.regs digitIndex < d) :
      ∃ t, ExecWithin W reverseDigitStep s t 5 ∧ P (s.regs digitIndex + 1) t ∧
        t.regs digitIndex = s.regs digitIndex + 1 := by
    let k := s.regs digitIndex
    have hval : Fits W (reversePrefix b offset (k + 1)) :=
      hcount.of_le ((reversePrefix_lt hb offset (k + 1)).le.trans
        (Nat.pow_le_pow_right hb (show k + 1 ≤ d from hi)))
    have hrev : reversePrefix b offset k * b + offset / b ^ k % b =
        reversePrefix b offset (k + 1) := (reversePrefix_succ ..).symm
    have hsum : Fits W (reversePrefix b offset k * b + offset / b ^ k % b) := hrev ▸ hval
    have hmul := hsum.of_le (Nat.le_add_right _ _)
    have hmod := hsum.of_le (Nat.le_add_left _ _)
    have hdiv : Fits W (offset / b ^ k / b) :=
      hcount.of_le ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hoff.le))
    have hdiv' : offset / b ^ k / b = offset / b ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hinc := hd.of_le (show k + 1 ≤ d from hi)
    change ∃ t, ExecWithin W reverseDigitStep s t 5 ∧ P (k + 1) t ∧
      t.regs digitIndex = k + 1
    rcases hs with ⟨⟨hblocks, hradix, hone, hremaining, hreversed, hindex⟩, hm⟩
    change s.regs remaining = offset / b ^ k at hremaining
    change s.regs reversed = reversePrefix b offset k at hreversed
    change s.regs digitIndex = k at hindex
    unfold reverseDigitStep
    wram_exec [hblocks, hradix, hone, hremaining, hreversed, hindex, hmul, hmod, hsum, hdiv, hinc]
    wram_simp [P, hrev, hdiv', hm]
    constructor <;> wram_simp [hblocks, hradix, hone, hrev, hdiv']
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (index := digitIndex) (limit := blocks)
    (N := d) P (fun _ h => h.1.blocks_eq) hstep (by rw [hx.index_eq]; exact Nat.zero_le _) hstart
  refine ⟨y, (ExecBounded.of_execWithin_regOnly (by decide) he).mono ?_, hy.1.reversed_eq, hy.2⟩
  rw [hx.index_eq, Nat.sub_zero]
  omega

private theorem permute_indices_execBounded {W B c d μ offset length : ℕ} {x : Data 24}
    (hc : 0 < c) (hdf : Fits W d)
    (hi : x.regs cursor < c * 2 ^ (d * μ))
    (hlen : offset + c * 2 ^ (d * μ) ≤ length) (hfit : Fits W length)
    (hblocks : x.regs blocks = d) (hradix : x.regs radix = 2 ^ μ)
    (hone : x.regs one = 1) (hregion : x.regs regionSize = 2 ^ (d * μ))
    (hoffset : x.regs outputOffset = offset) :
    ∃ y, ExecBounded W B permuteLeafIndices x y (7 * d + 9) ∧
      y.regs inputIndex = (reverseRegionOffsets c d μ ⟨x.regs cursor, hi⟩).val ∧
      y.regs outputIndex = offset + x.regs cursor ∧ y.mem = x.mem := by
  let R := 2 ^ (d * μ)
  let b := 2 ^ μ
  let i := x.regs cursor
  let base := i / R * R
  let old := i % R
  have hR : R = b ^ d := by simp [R, b, ← pow_mul, Nat.mul_comm]
  have hRp : 0 < R := by simp [R]
  have hbase_le : base ≤ i := Nat.div_mul_le_self i R
  have hiFit : Fits W i := hfit.of_le (by omega)
  have hRfit : Fits W R := hfit.of_le ((Nat.le_mul_of_pos_left _ hc).trans
    ((Nat.le_add_left _ _).trans hlen))
  have hRfit' : Fits W (b ^ d) := hR ▸ hRfit
  have hdiv := hiFit.of_le (Nat.div_le_self i R)
  have hbase := hiFit.of_le hbase_le
  have hold : Fits W old := hiFit.of_le (Nat.mod_le i R)
  have holdLt : old < b ^ d := hR ▸ Nat.mod_lt i hRp
  have h0 : Fits W 0 := fits_zero W
  have hinit : ∃ a, Exec W reverseDigitInit x a 5 ∧
      a.regs regionStart = base ∧ ReverseRegs d b old 0 a ∧ a.mem = x.mem := by
    unfold reverseDigitInit
    wram_exec [hregion, h0, hdiv, hbase, hold]
    constructor
    · rfl
    constructor
    · constructor <;> wram_simp [hblocks, hradix, hone, reversePrefix_zero, b, old, i, R, pow_zero, Nat.div_one]
    · rfl
  obtain ⟨a, ha, haBase, haRegs, haMem⟩ := hinit
  obtain ⟨u, hu, huRev, huMem⟩ := reverse_digit_loop_execBounded (B := B) (by simp [b]) holdLt hdf hRfit' haRegs
  have huBase : u.regs regionStart = base := (hu.regs_eq (by decide)).trans haBase
  have huOffset : u.regs outputOffset = offset :=
    (hu.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hoffset)
  have huCursor : u.regs cursor = i :=
    (hu.regs_eq (by decide)).trans (ha.regs_eq (by decide))
  have hrev : base + reversePrefix b old d = (reverseRegionOffsets c d μ ⟨i, hi⟩).val :=
    (reverse_region_val ⟨i, hi⟩).symm
  have hsrc : Fits W (base + reversePrefix b old d) := hfit.of_le
    (hrev ▸ ((reverseRegionOffsets c d μ ⟨i, hi⟩).isLt.le.trans
      ((Nat.le_add_left _ _).trans hlen)))
  have hdst : Fits W (offset + i) := hfit.of_le (by omega)
  have haddr : ∃ y, Exec W permuteLeafAddress u y 2 ∧
      y.regs inputIndex = (reverseRegionOffsets c d μ ⟨i, hi⟩).val ∧
      y.regs outputIndex = offset + i ∧ y.mem = u.mem := by
    unfold permuteLeafAddress
    wram_exec [huBase, huRev, huOffset, huCursor, hsrc, hdst]
    exact ⟨hrev, rfl, rfl⟩
  obtain ⟨y, hey, hyIn, hyOut, hyMem⟩ := haddr
  have he := (ExecBounded.of_execWithin_regOnly (by decide) ha.within).seq
    (hu.seq (ExecBounded.of_execWithin_regOnly (by decide) hey.within))
  exact ⟨y, he.mono (by omega), hyIn, hyOut, hyMem.trans (huMem.trans haMem)⟩

private theorem permute_leaf_write_execBounded {W B : ℕ} {x : Data 24} (hW : 0 < W)
    (hi : Fits W (x.regs outputIndex)) (hB : B ≤ 2 ^ W)
    (haddr : x.regs outputBase + x.regs outputIndex / W < B)
    (hword : Fits W (x.mem (x.regs outputBase + x.regs outputIndex / W))) (hbit : x.regs bit < 2) :
    ∃ y, ExecBounded W B permuteLeafWrite x y 12 ∧
      y.mem = writeBit W (x.regs outputBase) (x.regs outputIndex) x.mem (x.regs bit) := by
  obtain ⟨y, hy, hmem, _, _, _, _⟩ :=
    write_bit_code_exec (base := outputBase) (index := outputIndex) (src := bit) (width := width)
      (addr := address) (offset := bitShift) (mask := mask) (word := word) (by decide)
      hW hi (haddr.trans_le hB) hword hbit
  have hCode : permuteLeafWrite = ram[
      width ← width%; address ← outputIndex / width; bitShift ← outputIndex % width;
      address ← outputBase + address; word ← *address;
      width ← word >>> bitShift; mask ← #1; width ← width &&& mask; width ← width ^^^ bit;
      width ← width <<< bitShift; word ← word ^^^ width; *address ← word
    ] := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 1 3)) <|
      .seq (.op (.bin .mod 5 1 3)) <|
      .seq (.op (.bin .add 4 0 4)) <|
      .seq (.op (.load 7 4)) <|
      .seq (.op (.bin .shiftRight 3 7 5)) <|
      .seq (.op (.const 6 1)) <|
      .seq (.op (.bin .and 3 3 6)) <|
      .seq (.op (.bin .xor 3 3 2)) <|
      .seq (.op (.bin .shiftLeft 3 3 5)) <|
      .seq (.op (.bin .xor 7 7 3)) (.op (.store 4 7))).rename
        ![outputBase, outputIndex, bit, width, address, bitShift, mask, word] = _
    simp only [Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  have hs : RTables.segmentAddresses W B permuteLeafWrite x := by
    rw [hCode]
    simpa (disch := decide) [RTables.segmentAddresses, RTables.segmentData, RTables.stepData_width,
      RTables.stepData_bin, RTables.stepData_const, RTables.stepData_load, RTables.boundedAccess_width,
      RTables.boundedAccess_bin, RTables.boundedAccess_load, RTables.boundedAccess_const,
      RTables.boundedAccess_store, Data.set_regs_self, Data.set_regs_of_ne] using haddr
  exact ⟨y, (RTables.Checks.segment (Q := fun _ => True) hs trivial).at_execWithin hy.within, hmem⟩

private def permutedPrefix {length count : ℕ} (dst : Bits length) (offset : ℕ)
    (src : Bits count) (k : ℕ) : Bits length :=
  fun j => if h : offset ≤ j.val ∧ j.val < offset + min k count then
    src ⟨j.val - offset, by have := min_le_right k count; omega⟩ else dst j

private theorem permutedPrefix_zero {length count : ℕ} (dst : Bits length) (offset : ℕ)
    (src : Bits count) :
    permutedPrefix dst offset src 0 = dst := by
  funext j
  simp [permutedPrefix]

private theorem permutedPrefix_done {length count : ℕ} (dst : Bits length) (offset : ℕ)
    (src : Bits count) :
    permutedPrefix dst offset src count = overwritePackedRegion dst offset src := by
  funext j
  simp [permutedPrefix, overwritePackedRegion]

private theorem permutedPrefix_step {length count offset k : ℕ} {dst : Bits length}
    {src : Bits count} (hk : k < count) (hidx : offset + k < length) :
    Function.update (permutedPrefix dst offset src k) ⟨offset + k, hidx⟩ (src ⟨k, hk⟩) =
      permutedPrefix dst offset src (k + 1) := by
  funext j
  by_cases hj : j.val = offset + k
  · have he : j = ⟨offset + k, hidx⟩ := Fin.ext hj
    subst j
    simp [permutedPrefix, min_eq_left (show k + 1 ≤ count from hk)]
  · have he : j ≠ ⟨offset + k, hidx⟩ := fun h => hj (congrArg Fin.val h)
    rw [Function.update_of_ne he]
    have heq : (offset ≤ j.val ∧ j.val < offset + min k count) ↔
        (offset ≤ j.val ∧ j.val < offset + min (k + 1) count) := by
      rw [min_eq_left hk.le, min_eq_left (show k + 1 ≤ count from hk)]
      omega
    unfold permutedPrefix
    by_cases h : offset ≤ j.val ∧ j.val < offset + min k count
    · rw [dite_eq_left h, dite_eq_left (heq.mp h)]
    · rw [dite_eq_right h, dite_eq_right (fun h' => h (heq.mpr h'))]

private structure LeafInputRegs (srcBase dstBase dstOffset c d μ : ℕ) (x : Data 24) : Prop where
  src_eq : x.regs inputBase = srcBase
  dst_eq : x.regs outputBase = dstBase
  offset_eq : x.regs outputOffset = dstOffset
  components_eq : x.regs components = c
  blocks_eq : x.regs blocks = d
  summary_eq : x.regs summaryWidth = μ

private theorem LeafInputRegs.of_preserves {W B T srcBase dstBase dstOffset c d μ : ℕ}
    {code : Code Basis.standard 24} {x y : Data 24}
    (h : LeafInputRegs srcBase dstBase dstOffset c d μ x)
    (he : ExecBounded W B code x y T)
    (hp : ∀ i : Fin 6, code.Preserves (i.castLE (by decide))) :
    LeafInputRegs srcBase dstBase dstOffset c d μ y :=
  ⟨(he.regs_eq (hp 0)).trans h.src_eq, (he.regs_eq (hp 1)).trans h.dst_eq,
    (he.regs_eq (hp 2)).trans h.offset_eq, (he.regs_eq (hp 3)).trans h.components_eq,
    (he.regs_eq (hp 4)).trans h.blocks_eq, (he.regs_eq (hp 5)).trans h.summary_eq⟩

private def leafFootprint {length : ℕ} (W base : ℕ) (bits : Bits length) : Finset ℕ :=
  (Block.mk base (pack W bits).length).footprint

private theorem packed_word_in_leafFootprint {W length base : ℕ} {bits : Bits length}
    (hW : 0 < W) (i : Fin length) :
    base + i.val / W ∈ leafFootprint W base bits := by
  exact Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (div_lt_pack_length hW bits i) _⟩

private structure LeafMemoryBounds {count length : ℕ} (W B srcBase dstBase dstOffset : ℕ)
    (src : Bits count) (dst : Bits length) : Prop where
  region_le : dstOffset + count ≤ length
  length_fits : Fits W length
  disjoint : Disjoint (leafFootprint W srcBase src) (leafFootprint W dstBase dst)
  source_end : srcBase + (pack W src).length ≤ B
  dest_end : dstBase + (pack W dst).length ≤ B
  budget_le : B ≤ 2 ^ W

private structure LeafLoopState {length : ℕ} (W srcBase dstBase dstOffset c d μ : ℕ)
    (before : ℕ → ℕ) (src : Bits (c * 2 ^ (d * μ))) (dst : Bits length) (k : ℕ)
    (x : Data 24) : Prop where
  params : LeafInputRegs srcBase dstBase dstOffset c d μ x
  radix_eq : x.regs radix = 2 ^ μ
  region_eq : x.regs regionSize = 2 ^ (d * μ)
  limit_eq : x.regs limit = c * 2 ^ (d * μ)
  one_eq : x.regs one = 1
  dest_pack : Block.HoldsList dstBase
    (pack W (permutedPrefix dst dstOffset (src ∘ reverseRegionOffsets c d μ) k)) x.mem
  frame : ∀ a ∉ leafFootprint W dstBase dst, x.mem a = before a


private theorem permute_leaf_step_execBounded {W B srcBase dstBase dstOffset c d μ length : ℕ}
    {before : ℕ → ℕ} {src : Bits (c * 2 ^ (d * μ))} {dst : Bits length} {x : Data 24}
    (hW : 0 < W) (hc : 0 < c) (hdf : Fits W d)
    (hgeo : LeafMemoryBounds W B srcBase dstBase dstOffset src dst)
    (hsrc : Block.HoldsList srcBase (pack W src) before)
    (hx : LeafLoopState W srcBase dstBase dstOffset c d μ before src dst (x.regs cursor) x)
    (hi : x.regs cursor < c * 2 ^ (d * μ)) :
    ∃ y, ExecBounded W B permuteLeafStep x y (7 * d + 30) ∧
      LeafLoopState W srcBase dstBase dstOffset c d μ before src dst (x.regs cursor + 1) y ∧
      y.regs cursor = x.regs cursor + 1 := by
  let i := x.regs cursor
  let k := reverseRegionOffsets c d μ ⟨i, hi⟩
  let j : Fin length := ⟨dstOffset + i, by have := hgeo.region_le; omega⟩
  let vals := src ∘ reverseRegionOffsets c d μ
  let prefixBits := permutedPrefix dst dstOffset vals i
  have hIdxFit : Fits W j.val := hgeo.length_fits.of_le j.isLt.le
  have hReadFit : Fits W k.val := hgeo.length_fits.of_le (k.isLt.le.trans
    ((Nat.le_add_left _ _).trans hgeo.region_le))
  have hReadBelow : srcBase + k.val / W < B :=
    (Nat.add_lt_add_left (div_lt_pack_length hW src k) _).trans_le hgeo.source_end
  have hWriteBelow : dstBase + j.val / W < B :=
    (Nat.add_lt_add_left (div_lt_pack_length hW dst j) _).trans_le hgeo.dest_end
  obtain ⟨a, ha, haIn, haOut, haMem⟩ := permute_indices_execBounded (B := B) hc hdf hi hgeo.region_le
    hgeo.length_fits hx.params.blocks_eq hx.radix_eq hx.one_eq hx.region_eq hx.params.offset_eq
  have haSrc : a.regs inputBase = srcBase :=
    (ha.regs_eq (by decide)).trans hx.params.src_eq
  have haPacked : Block.HoldsList (a.regs inputBase) (pack W src) a.mem := by
    rw [haSrc, haMem]
    intro p
    change x.mem (srcBase + p.val) = (pack W src)[p.val]
    have hloc : srcBase + p.val ∈ leafFootprint W srcBase src :=
      Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left p.isLt _⟩
    rw [hx.frame _ (Finset.disjoint_left.mp hgeo.disjoint hloc)]
    exact hsrc p
  obtain ⟨b, hb, hbBit, _, _, hbMem, _⟩ := read_bit_code_execBounded_of_pack
    (L := B) (dst := bit) (base := inputBase) (index := inputIndex) (width := width)
    (addr := address) (offset := bitShift) (by decide) hW k haIn hReadFit haPacked
    (by rw [haSrc]; exact hReadBelow.trans_le hgeo.budget_le) (by rwa [haSrc])
  have hbDst : b.regs outputBase = dstBase :=
    (hb.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hx.params.dst_eq)
  have hbIndex : b.regs outputIndex = j.val := (hb.regs_eq (by decide)).trans haOut
  have hbMem' : b.mem = x.mem := hbMem.trans haMem
  have hbWord : Fits W (b.mem (b.regs outputBase + b.regs outputIndex / W)) := by
    rw [hbDst, hbIndex, hbMem', hx.dest_pack.get _ (div_lt_pack_length hW prefixBits j)]
    exact pack_fits prefixBits (List.getElem_mem (div_lt_pack_length hW prefixBits j))
  have hbF2 : b.regs bit < 2 := hbBit ▸ ZMod.val_lt (src k)
  obtain ⟨z, hz, hzMem⟩ := permute_leaf_write_execBounded hW (hbIndex.symm ▸ hIdxFit)
    hgeo.budget_le (by rwa [hbDst, hbIndex]) hbWord hbF2
  have hzCursor : z.regs cursor = i :=
    (hz.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans (ha.regs_eq (by decide)))
  have hzOne : z.regs one = 1 :=
    (hz.regs_eq (by decide)).trans ((hb.regs_eq (by decide)).trans
      ((ha.regs_eq (by decide)).trans hx.one_eq))
  let y := z.set cursor (z.regs cursor + z.regs one)
  have hinc : Fits W (i + 1) := hgeo.length_fits.of_le
    ((show i + 1 ≤ c * 2 ^ (d * μ) from hi).trans ((Nat.le_add_left _ _).trans hgeo.region_le))
  have he : ExecBounded W B (.op (.bin .add cursor cursor one)) z y 1 :=
    ExecBounded.bin (by change Fits W (z.regs cursor + z.regs one); rwa [hzCursor, hzOne])
  have hyExec : ExecBounded W B permuteLeafStep x y (7 * d + 30) :=
    (ha.seq (hb.seq (hz.seq he))).mono (by omega)
  have hyMem : y.mem = writeBit W dstBase j.val x.mem (src k).val := by
    change z.mem = _
    rw [hzMem, hbDst, hbIndex, hbMem', hbBit]
  have hyPacked : Block.HoldsList dstBase
      (pack W (permutedPrefix dst dstOffset vals (i + 1))) y.mem := by
    have hp := holds_pack_write_bit hW hx.dest_pack j (src k)
    change Block.HoldsList dstBase
      (pack W (Function.update (permutedPrefix dst dstOffset vals i) j (vals ⟨i, hi⟩)))
      (writeBit W dstBase j.val x.mem (src k).val) at hp
    rw [hyMem, ← permutedPrefix_step hi j.isLt]
    exact hp
  refine ⟨y, hyExec, ⟨hx.params.of_preserves hyExec (by decide), ?_, ?_, ?_, ?_, hyPacked, ?_⟩, ?_⟩
  · exact (hyExec.regs_eq (by decide)).trans hx.radix_eq
  · exact (hyExec.regs_eq (by decide)).trans hx.region_eq
  · exact (hyExec.regs_eq (by decide)).trans hx.limit_eq
  · exact (hyExec.regs_eq (by decide)).trans hx.one_eq
  · intro a ha
    have hneq : a ≠ dstBase + j.val / W := by
      rintro rfl
      exact ha (packed_word_in_leafFootprint hW j)
    rw [hyMem, write_bit_outside_word _ hneq]
    exact hx.frame a ha
  · wram_simp [y, hzCursor, hzOne, i]

private theorem permute_leaf_core_execBounded {W B srcBase dstBase dstOffset c d μ length : ℕ}
    {src : Bits (c * 2 ^ (d * μ))} {dst : Bits length} {x : Data 24}
    (hW : 0 < W) (hc : 0 < c) (hd : 0 < d) (hμ : 0 < μ)
    (hgeo : LeafMemoryBounds W B srcBase dstBase dstOffset src dst)
    (hsrc : Block.HoldsList srcBase (pack W src) x.mem)
    (hdst : Block.HoldsList dstBase (pack W dst) x.mem)
    (hx : LeafInputRegs srcBase dstBase dstOffset c d μ x) :
    ∃ y, ExecBounded W B permutePackedLeafCore x y (32 * (d + 1) * (c * 2 ^ (d * μ)) + 32) ∧
      Block.HoldsList dstBase
        (pack W (overwritePackedRegion dst dstOffset (src ∘ reverseRegionOffsets c d μ))) y.mem ∧
      (∀ a ∉ leafFootprint W dstBase dst, y.mem a = x.mem a) ∧
      ∀ i : Fin 6, y.regs (i.castLE (by decide)) = x.regs (i.castLE (by decide)) := by
  let N := c * 2 ^ (d * μ)
  have hNfit : Fits W N := hgeo.length_fits.of_le
    ((Nat.le_add_left _ _).trans hgeo.region_le)
  have hRfit : Fits W (2 ^ (d * μ)) := hNfit.of_le (Nat.le_mul_of_pos_left _ hc)
  have hMul : Fits W (d * μ) := hRfit.of_le (Nat.lt_two_pow_self).le
  have hDfit : Fits W d := hMul.of_le (Nat.le_mul_of_pos_right _ hμ)
  have hRadix : Fits W (2 ^ μ) := hRfit.of_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hd))
  have hsRadix : Fits W (1 <<< μ) := by simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hRadix
  have hsSize : Fits W (1 <<< (d * μ)) := by simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hRfit
  have hNfit' : Fits W (c * (1 <<< (d * μ))) := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using hNfit
  have h0 : Fits W 0 := fits_zero W
  have h1 : Fits W 1 := fits_one hW.ne'
  have hInit : ∃ a, Exec W permuteLeafInit x a 6 ∧ a.regs cursor = 0 ∧
      a.regs radix = 2 ^ μ ∧ a.regs regionSize = 2 ^ (d * μ) ∧ a.regs limit = N ∧
      a.regs one = 1 ∧ a.mem = x.mem := by
    unfold permuteLeafInit
    wram_exec [hx.components_eq, hx.blocks_eq, hx.summary_eq, h0, h1, hMul, hsRadix, hsSize, hNfit']
    wram_simp [Nat.shiftLeft_eq, Nat.one_mul, N]
  obtain ⟨a, ha, haCursor, haRadix, haRegion, haLimit, haOne, haMem⟩ := hInit
  have haBound : ExecBounded W B permuteLeafInit x a 6 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha.within
  have haState : LeafLoopState W srcBase dstBase dstOffset c d μ x.mem src dst (a.regs cursor) a := by
    refine ⟨hx.of_preserves haBound (by decide), haRadix, haRegion, haLimit, haOne, ?_, fun _ _ => ?_⟩
    · rw [haCursor, permutedPrefix_zero, haMem]
      exact hdst
    · rw [haMem]
  obtain ⟨y, hy, hyState, _⟩ := TreeMain.execBounded_loop_count (N := N) (index := cursor)
    (limit := limit) (LeafLoopState W srcBase dstBase dstOffset c d μ x.mem src dst)
    (fun _ hz => hz.limit_eq) (fun _ hz hi => permute_leaf_step_execBounded hW hc hDfit hgeo hsrc hz hi)
    (x := a) (by rw [haCursor]; exact Nat.zero_le _) haState
  have he : ExecBounded W B permutePackedLeafCore x y (32 * (d + 1) * N + 32) := by
    refine (haBound.seq hy).mono ?_
    rw [haCursor, Nat.sub_zero]
    have hm := Nat.mul_le_mul_left N (show 7 * d + 30 + 2 ≤ 32 * (d + 1) by omega)
    rw [Nat.mul_comm (32 * (d + 1)) N]
    omega
  refine ⟨y, he, ?_, hyState.frame, fun i => he.regs_eq ?_⟩
  · simpa only [N, permutedPrefix_done] using hyState.dest_pack
  · fin_cases i <;> decide

/-- Copy a packed leaf into the common stored string, reversing the summary digits separately
in each component region. The register bank contains all scratch registers. -/
theorem permutePackedLeafCode_execBounded {W B r srcBase dstBase dstOffset c d μ length : ℕ}
    {src : Bits (c * 2 ^ (d * μ))} {dst : Bits length} {x : Data r}
    (bank : Fin 24 → Fin r) (hbank : Function.Injective bank)
    (hW : 0 < W) (hc : 0 < c) (hd : 0 < d) (hμ : 0 < μ)
    (hsrcBase : x.regs (bank 0) = srcBase) (hdstBase : x.regs (bank 1) = dstBase)
    (hoffset : x.regs (bank 2) = dstOffset) (hcomponents : x.regs (bank 3) = c)
    (hblocks : x.regs (bank 4) = d) (hsummary : x.regs (bank 5) = μ)
    (hsrc : Block.HoldsList srcBase (pack W src) x.mem)
    (hdst : Block.HoldsList dstBase (pack W dst) x.mem)
    (hregion : dstOffset + c * 2 ^ (d * μ) ≤ length) (hfit : Fits W length)
    (hdisj : Disjoint (Block.mk srcBase (pack W src).length).footprint
      (Block.mk dstBase (pack W dst).length).footprint)
    (hsrcEnd : srcBase + (pack W src).length ≤ B) (hdstEnd : dstBase + (pack W dst).length ≤ B)
    (hB : B ≤ 2 ^ W) :
    ∃ y, ExecBounded W B (permutePackedLeafCode bank) x y (32 * (d + 1) * (c * 2 ^ (d * μ)) + 32) ∧
      Block.HoldsList dstBase
        (pack W (overwritePackedRegion dst dstOffset (src ∘ reverseRegionOffsets c d μ))) y.mem ∧
      (∀ a ∉ (Block.mk dstBase (pack W dst).length).footprint, y.mem a = x.mem a) ∧
      (∀ i : Fin 6, y.regs (bank (i.castLE (by decide))) = x.regs (bank (i.castLE (by decide)))) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  have h := permute_leaf_core_execBounded (x := x.comap bank) hW hc hd hμ
    ⟨hregion, hfit, hdisj, hsrcEnd, hdstEnd, hB⟩ hsrc hdst
    ⟨hsrcBase, hdstBase, hoffset, hcomponents, hblocks, hsummary⟩
  obtain ⟨y, he, ⟨hpack, hframe, hregs⟩, hout⟩ := TreeMain.execBounded_rename_post hbank h
  exact ⟨y, he, hpack, hframe, hregs, hout⟩

end DesignPIR.Lib.RTreeTime
