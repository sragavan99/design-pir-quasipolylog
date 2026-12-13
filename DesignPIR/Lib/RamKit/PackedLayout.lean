import DesignPIR.Lib.RamKit.Encoding
import DesignPIR.Lib.RamKit.Packed
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Bit-packed layouts for the frozen inputs and outputs -/

namespace DesignPIR.Lib.RamKit

open Cslib.WordRAM DesignPIR.WordRAM

/-- Number of words of a packed string, computed without adding the width to the length. -/
def packedWordCount (W length : ℕ) : ℕ :=
  length / W + if length % W = 0 then 0 else 1

theorem packed_word_count_eq {W : ℕ} (hW : 0 < W) (length : ℕ) :
    packedWordCount W length = (length + W - 1) / W := by
  have hqr := Nat.div_add_mod' length W
  have hrem := Nat.mod_lt length hW
  have hs : length + W - 1 = (length % W + W - 1) + (length / W) * W := by omega
  rw [hs, Nat.add_mul_div_right _ _ hW, packedWordCount, add_comm]
  congr 1
  by_cases h : length % W = 0
  · simp only [h, zero_add, ite_true]
    exact (Nat.div_eq_of_lt (show W - 1 < W by omega)).symm
  · simp only [ite_eq_right h]
    apply Nat.le_antisymm
    · rw [Nat.le_div_iff_mul_le hW]
      omega
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hW]
      omega

theorem packed_word_count_le {W : ℕ} (hW : 0 < W) (length : ℕ) :
    packedWordCount W length ≤ length := by
  have hqr := Nat.div_add_mod' length W
  have hq : length / W ≤ length / W * W := by
    simpa only [mul_one] using Nat.mul_le_mul_left (length / W) (show 1 ≤ W from hW)
  unfold packedWordCount
  split_ifs <;> omega

theorem length_pack {W length : ℕ} (hW : 0 < W) (x : Bits length) :
    (pack W x).length = packedWordCount W length := by
  rw [packed_word_count_eq hW]
  simp only [pack, List.length_ofFn]

theorem length_pack_le {W length : ℕ} (hW : 0 < W) (x : Bits length) :
    (pack W x).length ≤ length :=
  (length_pack hW x).trans_le (packed_word_count_le hW length)

/-- The logical chunk at word index `k`, padded by zeros. -/
def chunkBits (W : ℕ) {length : ℕ} (x : Bits length) (k : ℕ) : Bits W := fun j =>
  if hj : k * W + j.val < length then x ⟨k * W + j.val, hj⟩ else 0

theorem get_elem_pack {W length : ℕ} (x : Bits length) (k : ℕ) (hk : k < (pack W x).length) :
    (pack W x)[k] = wordOfBits (chunkBits W x k) := by
  simp only [pack, List.getElem_ofFn, wordOfBits]
  let f : ℕ → ℕ := fun j => (if h : k * W + j < length then (x ⟨k * W + j, h⟩).val else 0) * 2 ^ j
  rw [show (∑ i : Fin W, (chunkBits W x k i).val * 2 ^ i.val) = ∑ j ∈ Finset.range W, f j by
    rw [← Fin.sum_univ_eq_sum_range f]
    exact Finset.sum_congr rfl fun i _ => by simp [f, chunkBits, apply_dite ZMod.val]]
  exact Finset.sum_congr rfl fun i _ => by simp [f]

theorem pack_fits {W length : ℕ} (x : Bits length) {v : ℕ} (hv : v ∈ pack W x) :
    Fits W v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
  rw [get_elem_pack x k hk]
  exact word_of_bits_lt _

theorem pack_all_fits {W s : ℕ} {len : Fin s → ℕ} (x : (b : Fin s) → Bits (len b)) {v : ℕ}
    (hv : v ∈ packAll W x) : Fits W v := by
  obtain ⟨b, _, h⟩ := List.mem_flatMap.1 hv
  exact pack_fits (x b) h

theorem div_lt_pack_length {W length : ℕ} (hW : 0 < W) (x : Bits length) (i : Fin length) :
    i.val / W < (pack W x).length := by
  have hdm := Nat.div_add_mod' i.val W
  simp only [pack, List.length_ofFn]
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul]
  have := i.isLt
  omega

/-- Packed RAM memory decodes the exact frozen string, including its least-significant-bit
convention. -/
theorem read_bit_of_pack {W length base : ℕ} {mem : ℕ → ℕ} {x : Bits length}
    (hW : 0 < W) (h : Block.HoldsList base (pack W x) mem) (i : Fin length) :
    readBit W base i.val mem = (x i).val := by
  have hdiv := div_lt_pack_length hW x i
  have hmod := Nat.mod_lt i.val hW
  have he := Nat.div_add_mod' i.val W
  unfold readBit
  rw [h.get _ hdiv, get_elem_pack x _ hdiv]
  change wordBit (wordOfBits (chunkBits W x (i.val / W))) (i.val % W) = _
  rw [word_bit_word_of_bits, dite_eq_left hmod]
  simp only [chunkBits, he, dite_eq_left i.isLt]

/-- Size in machine words of all the strings before the chosen string in a packed list. -/
def packedPrefix (W : ℕ) {s : ℕ} (len : Fin s → ℕ) (b : Fin s) : ℕ :=
  ((List.finRange s).take b.val |>.map (fun a => packedWordCount W (len a))).sum

/-- A list of separately packed strings can be accessed at the sum of the preceding lengths
in words. -/
theorem holds_pack_of_holds_pack_all {W s base : ℕ} {len : Fin s → ℕ}
    {x : (b : Fin s) → Bits (len b)} {mem : ℕ → ℕ} (hW : 0 < W)
    (h : Block.HoldsList base (packAll W x) mem) (b : Fin s) :
    Block.HoldsList (base + packedPrefix W len b) (pack W (x b)) mem := by
  let L := List.finRange s
  have hb : b.val < L.length := by simp [L]
  have he : L[b.val] = b := List.getElem_finRange hb
  have hsplit : L = L.take b.val ++ b :: L.drop (b.val + 1) := by
    conv_lhs => rw [← List.take_append_drop b.val L]
    rw [List.drop_eq_getElem_cons hb, he]
  have h' := h
  change Block.HoldsList base (L.flatMap (fun a => pack W (x a))) mem at h'
  rw [hsplit, List.flatMap_append, List.flatMap_cons] at h'
  have hlen : ((L.take b.val).flatMap fun a => pack W (x a)).length =
      packedPrefix W len b := by
    rw [List.length_flatMap]
    simp only [packedPrefix, L, length_pack hW]
  simpa only [hlen] using (Block.holdsList_append_iff.1
    (Block.holdsList_append_iff.1 h').2).1


private def packedWordCountCore : Code Basis.standard 5 :=
  .seq (.op (.width 2)) <|
  .seq (.op (Op.bin .div 0 1 2)) <|
  .seq (.op (Op.bin .mod 3 1 2)) <|
  .seq (.op (.const 4 0)) <|
  .branch (.eq 3 4) (.op (.copy 0 0))
    (.seq (.op (.const 4 1)) (.op (Op.bin .add 0 0 4)))

private theorem packed_word_count_core_exec {W : ℕ} {x : Data 5}
    (hW : 0 < W) (hlen : Fits W (x.regs 1)) :
    ∃ y, ExecWithin W packedWordCountCore x y 8 ∧
      y.regs 0 = packedWordCount W (x.regs 1) ∧ y.regs 1 = x.regs 1 ∧ y.mem = x.mem := by
  have h0 : Fits W 0 := Nat.two_pow_pos W
  have h1 : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hq := hlen.of_le (Nat.div_le_self (x.regs 1) W)
  have hr := hlen.of_le (Nat.mod_le (x.regs 1) W)
  unfold packedWordCountCore
  by_cases h : x.regs 1 % W = 0
  · wram_exec [hq, hr, h0, h]
    wram_simp [packedWordCount, h]
  · have hsum : Fits W (x.regs 1 / W + 1) := by
      have ht := hlen.of_le (packed_word_count_le hW (x.regs 1))
      simpa only [packedWordCount, ite_eq_right h] using ht
    wram_exec [hq, hr, h0, h1, hsum, h]
    wram_simp [packedWordCount, h]

/-- Compute the width-dependent word count for a packed string, using three scratch
registers after the destination and logical length. -/
def packedWordCountCode {r : ℕ} (dst len width rem scratch : Fin r) : Code Basis.standard r :=
  packedWordCountCore.rename ![dst, len, width, rem, scratch]

theorem packed_word_count_code_exec_within {W r : ℕ} {x : Data r}
    {dst len width rem scratch : Fin r}
    (hregs : Function.Injective ![dst, len, width, rem, scratch])
    (hW : 0 < W) (hlen : Fits W (x.regs len)) :
    ∃ y, ExecWithin W (packedWordCountCode dst len width rem scratch) x y 8 ∧
      y.regs dst = packedWordCount W (x.regs len) ∧ y.regs len = x.regs len ∧ y.mem = x.mem ∧
      ∀ i, i ≠ dst → i ≠ len → i ≠ width → i ≠ rem → i ≠ scratch → y.regs i = x.regs i := by
  obtain ⟨y, he, hy, hf⟩ := ExecWithin.rename_post hregs
    (packed_word_count_core_exec (x := x.comap ![dst, len, width, rem, scratch]) hW hlen)
  refine ⟨y, he, hy.1, hy.2.1, hy.2.2, ?_⟩
  intro i hd hl hw hr hs
  apply hf
  intro j
  fin_cases j
  · exact Ne.symm hd
  · exact Ne.symm hl
  · exact Ne.symm hw
  · exact Ne.symm hr
  · exact Ne.symm hs

/-- Read the frozen packed input by its logical bit index. -/
theorem read_bit_code_exec_of_pack {W r length : ℕ} {x : Data r}
    {dst base index width addr offset : Fin r} {xs : Bits length}
    (hregs : Function.Injective ![dst, base, index, width, addr, offset]) (hW : 0 < W)
    (i : Fin length) (hi : x.regs index = i.val) (hifit : Fits W i.val)
    (hpack : Block.HoldsList (x.regs base) (pack W xs) x.mem)
    (ha : Fits W (x.regs base + i.val / W)) :
    ∃ y, Exec W (readBitCode dst base index width addr offset) x y 8 ∧
      y.regs dst = (xs i).val ∧ y.regs base = x.regs base ∧
      y.regs index = i.val ∧ y.mem = x.mem ∧
      ∀ a, a ≠ dst → a ≠ base → a ≠ index → a ≠ width → a ≠ addr → a ≠ offset →
        y.regs a = x.regs a := by
  have hm : Fits W (x.mem (x.regs base + x.regs index / W)) := by
    rw [hi, hpack.get _ (div_lt_pack_length hW xs i)]
    exact pack_fits xs (List.getElem_mem _)
  simpa only [hi, read_bit_of_pack hW hpack i] using
    (read_bit_code_exec hregs hW (hi ▸ hifit) (hi ▸ ha) hm)

private theorem packedRead_bin_state {W r n : ℕ} {x y : Data r} {f : BinOp} {d a b : Fin r}
    (h : Exec W (.op (.bin f d a b)) x y n) :
    y = x.set d (f.eval (x.regs a) (x.regs b)) := by
  cases h with
  | op he =>
    rw [Op.eval_bin] at he
    exact (Data.put_eq_some.mp he).2.symm

private theorem packedRead_bound_load {W L r n : ℕ} {x y : Data r} {dst addr : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.load dst addr)) x y n) (ha : x.regs addr < L) :
    ExecBoundedExact (B := Basis.standard) W L (.op (.load dst addr)) x y n := by
  cases h with
  | op he => exact .op ha he

private theorem packedRead_bound {W L r n : ℕ} {x y : Data r}
    {dst base index width addr offset : Fin r}
    (hregs : Function.Injective ![dst, base, index, width, addr, offset])
    (h : Exec W (readBitCode dst base index width addr offset) x y n)
    (hBelow : x.regs base + x.regs index / W < L) :
    ExecBoundedExact W L (readBitCode dst base index width addr offset) x y n := by
  have hCode : readBitCode dst base index width addr offset =
      (.seq (.op (.width width)) <|
      .seq (.op (.bin .div addr index width)) <|
      .seq (.op (.bin .mod offset index width)) <|
      .seq (.op (.bin .add addr base addr)) <|
      .seq (.op (.load dst addr)) <|
      .seq (.op (.bin .shiftRight dst dst offset)) <|
      .seq (.op (.const width 1)) (.op (.bin .and dst dst width))) := by
    change (Code.seq (.op (.width 3)) <|
      .seq (.op (.bin .div 4 2 3)) <|
      .seq (.op (.bin .mod 5 2 3)) <|
      .seq (.op (.bin .add 4 1 4)) <|
      .seq (.op (.load 0 4)) <|
      .seq (.op (.bin .shiftRight 0 0 5)) <|
      .seq (.op (.const 3 1)) (.op (.bin .and 0 0 3))).rename
        ![dst, base, index, width, addr, offset] = _
    simp only [Code.rename, Op.rename_width, Op.rename_bin]
    rfl
  have hBaseOffset : base ≠ offset := hregs.ne (by decide : (1 : Fin 6) ≠ 5)
  have hBaseAddr : base ≠ addr := hregs.ne (by decide : (1 : Fin 6) ≠ 4)
  have hBaseWidth : base ≠ width := hregs.ne (by decide : (1 : Fin 6) ≠ 3)
  have hAddrOffset : addr ≠ offset := hregs.ne (by decide : (4 : Fin 6) ≠ 5)
  have hIndexWidth : index ≠ width := hregs.ne (by decide : (2 : Fin 6) ≠ 3)
  rw [hCode] at h ⊢
  cases h with
  | seq hWidth h =>
    cases h with
    | seq hDiv h =>
      cases h with
      | seq hMod h =>
        cases h with
        | @seq _ _ _ beforeLoad _ _ _ hAdd h =>
          cases h with
          | seq hLoad hFinish =>
            have hAddress : beforeLoad.regs addr = x.regs base + x.regs index / W := by
              rw [packedRead_bin_state hAdd, packedRead_bin_state hMod, packedRead_bin_state hDiv,
                (hWidth.unique Exec.width).1]
              simp only [BinOp.eval, Data.set_regs_self, Data.set_regs_of_ne hBaseOffset,
                Data.set_regs_of_ne hBaseAddr, Data.set_regs_of_ne hBaseWidth,
                Data.set_regs_of_ne hAddrOffset, Data.set_regs_of_ne hIndexWidth]
            exact .seq (ExecBoundedExact.of_exec_regOnly trivial hWidth)
              (.seq (ExecBoundedExact.of_exec_regOnly trivial hDiv)
                (.seq (ExecBoundedExact.of_exec_regOnly trivial hMod)
                  (.seq (ExecBoundedExact.of_exec_regOnly trivial hAdd)
                    (.seq (packedRead_bound_load hLoad (hAddress ▸ hBelow))
                      (ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial⟩ hFinish)))))

/-- Read a frozen packed bit with its word address below the caller's frontier. -/
theorem read_bit_code_execBounded_of_pack {W L r length : ℕ} {x : Data r}
    {dst base index width addr offset : Fin r} {xs : Bits length}
    (hregs : Function.Injective ![dst, base, index, width, addr, offset]) (hW : 0 < W)
    (i : Fin length) (hi : x.regs index = i.val) (hifit : Fits W i.val)
    (hpack : Block.HoldsList (x.regs base) (pack W xs) x.mem)
    (ha : Fits W (x.regs base + i.val / W)) (hBelow : x.regs base + i.val / W < L) :
    ∃ y, ExecBounded W L (readBitCode dst base index width addr offset) x y 8 ∧
      y.regs dst = (xs i).val ∧ y.regs base = x.regs base ∧
      y.regs index = i.val ∧ y.mem = x.mem ∧
      ∀ a, a ≠ dst → a ≠ base → a ≠ index → a ≠ width → a ≠ addr → a ≠ offset →
        y.regs a = x.regs a := by
  obtain ⟨y, hy, hPost⟩ := read_bit_code_exec_of_pack hregs hW i hi hifit hpack ha
  exact ⟨y, (packedRead_bound hregs hy (hi ▸ hBelow)).within, hPost⟩

end DesignPIR.Lib.RamKit
