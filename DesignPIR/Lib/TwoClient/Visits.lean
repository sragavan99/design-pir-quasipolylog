import DesignPIR.Lib.TwoClient.Programs
import DesignPIR.Lib.TreeMain.ClientBits

/-! The query visitor flips one packed bit and the answer visitor reads two. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM DesignPIR.WordRAM

/-- Flipping the selected entry gives the same packed string as updating that bit of the
underlying query table. The only word that can change is the selected entry's word. -/
theorem query_visit_code_exec {W length : ℕ} (x : Data 48) (xs : Bits length)
    (i : Fin length) (hW : 0 < W) (hone : x.regs 30 = 1)
    (hIndex : x.regs 22 = i.val) (hfIndex : Fits W i.val)
    (hPack : Block.HoldsList (x.regs 26) (pack W xs) x.mem)
    (hfAddress : Fits W (x.regs 26 + i.val / W)) :
    ∃ y, Exec W queryVisitCode x y 21 ∧
      Block.HoldsList (x.regs 26) (pack W (Function.update xs i (xs i + 1))) y.mem ∧
      (∀ a, a ≠ x.regs 26 + i.val / W → y.mem a = x.mem a) := by
  obtain ⟨s, heS, hBit, hBase, hIndexS, hMemS, _⟩ :=
    RamKit.read_bit_code_exec_of_pack (dst := 24) (base := 26) (index := 22)
      (width := 32) (addr := 33) (offset := 34)
      (by decide) hW i hIndex hfIndex hPack hfAddress
  have hOne : s.regs 30 = 1 := (heS.regs_eq (by decide)).trans hone
  have hB : s.regs 24 ^^^ s.regs 30 < 2 := by
    rw [hOne, hBit]
    exact Nat.xor_lt_two_pow (n := 1) (xs i).val_lt (by decide)
  let z := s.set 24 (s.regs 24 ^^^ s.regs 30)
  have heZ : Exec W (.op (.bin .xor 24 24 30)) s z 1 :=
    Exec.bin (hB.trans_le (by simpa using Nat.pow_le_pow_right two_pos hW))
  have hzI : z.regs 22 = i.val := by simp [z, Data.set, hIndexS]
  have hzB : z.regs 26 = x.regs 26 := by simp [z, Data.set, hBase]
  have hzV : z.regs 24 = (xs i).val ^^^ 1 := by simp [z, Data.set, hOne, hBit]
  have hzBit : z.regs 24 < 2 := by
    change (Function.update s.regs 24 (s.regs 24 ^^^ s.regs 30)) 24 < 2
    rwa [Function.update_self]
  have hfMem : Fits W (z.mem (z.regs 26 + z.regs 22 / W)) := by
    rw [hzB, hzI, show z.mem = x.mem from hMemS,
      hPack.get _ (RamKit.div_lt_pack_length hW xs i)]
    exact RamKit.pack_fits xs (List.getElem_mem _)
  obtain ⟨y, heY, hMemY, _, _, _, _⟩ :=
    RamKit.write_bit_code_exec (base := 26) (index := 22) (src := 24)
      (width := 32) (addr := 33) (offset := 34) (mask := 35) (word := 36) (by decide)
      hW (hzI ▸ hfIndex) (by simpa only [hzB, hzI] using hfAddress) hfMem hzBit
  rw [hzB, hzI, hzV, show z.mem = x.mem from hMemS] at hMemY
  have hRead : RamKit.readBit W (x.regs 26) i.val x.mem = (xs i).val :=
    RamKit.read_bit_of_pack hW hPack i
  refine ⟨y, heS.seq (heZ.seq heY), ?_, ?_⟩
  · rw [hMemY, ← hRead]
    exact TreeMain.holds_pack_flip_bit hW hPack i
  · intro a ha
    rw [hMemY]
    exact RamKit.write_bit_outside_word _ ha

/-- Reading the two selected answer entries XORs their values into the accumulator. -/
theorem reconstruct_visit_code_exec {W length : ℕ} (x : Data 48) (left right : Bits length)
    (i : Fin length) (hW : 0 < W) (hAcc : x.regs 24 < 2)
    (hIndex : x.regs 22 = i.val) (hfIndex : Fits W i.val)
    (hLeft : Block.HoldsList (x.regs 25) (pack W left) x.mem)
    (hRight : Block.HoldsList (x.regs 26) (pack W right) x.mem)
    (hfLeft : Fits W (x.regs 25 + i.val / W)) (hfRight : Fits W (x.regs 26 + i.val / W)) :
    ∃ y, Exec W reconstructVisitCode x y 18 ∧ y.mem = x.mem ∧
      y.regs 24 = (x.regs 24 ^^^ (left i).val) ^^^ (right i).val := by
  obtain ⟨s, heS, hLeftValue, _, hIndexS, hMemS, _⟩ :=
    RamKit.read_bit_code_exec_of_pack (dst := 37) (base := 25) (index := 22)
      (width := 32) (addr := 33) (offset := 34)
      (by decide) hW i hIndex hfIndex hLeft hfLeft
  have hRightBase : s.regs 26 = x.regs 26 := heS.regs_eq (by decide)
  obtain ⟨v, heV, hRightValue, _, _, hMemV, _⟩ :=
    RamKit.read_bit_code_exec_of_pack (dst := 38) (base := 26) (index := 22)
      (width := 32) (addr := 33) (offset := 34)
      (by decide) hW i hIndexS hfIndex (by simpa only [hRightBase, hMemS] using hRight)
      (by simpa only [hRightBase] using hfRight)
  have hAccV : v.regs 24 = x.regs 24 := (heV.regs_eq (by decide)).trans (heS.regs_eq (by decide))
  have hLeftV : v.regs 37 = (left i).val := (heV.regs_eq (by decide)).trans hLeftValue
  have hMid : x.regs 24 ^^^ (left i).val < 2 :=
    Nat.xor_lt_two_pow (n := 1) hAcc (left i).val_lt
  have hEnd : (x.regs 24 ^^^ (left i).val) ^^^ (right i).val < 2 :=
    Nat.xor_lt_two_pow (n := 1) hMid (right i).val_lt
  have hCapacity : 2 ≤ 2 ^ W := by
    simpa only [pow_one] using Nat.pow_le_pow_right two_pos hW
  let z := v.set 24 (v.regs 24 ^^^ v.regs 37)
  let y := z.set 24 (z.regs 24 ^^^ z.regs 38)
  have heZ : Exec W (.op (.bin .xor 24 24 37)) v z 1 :=
    Exec.bin (by simpa only [Fits, BinOp.eval, hAccV, hLeftV] using hMid.trans_le hCapacity)
  have hz24 : z.regs 24 = x.regs 24 ^^^ (left i).val := by simp [z, Data.set, hLeftV, hAccV]
  have hz38 : z.regs 38 = (right i).val := by simp [z, Data.set, hRightValue]
  have heY : Exec W (.op (.bin .xor 24 24 38)) z y 1 :=
    Exec.bin (by simpa only [Fits, BinOp.eval, hz24, hz38] using hEnd.trans_le hCapacity)
  exact ⟨y, heS.seq (heV.seq (heZ.seq heY)), hMemV.trans hMemS, by simp [y, Data.set, hz24, hz38]⟩

end DesignPIR.Lib.TwoClient
