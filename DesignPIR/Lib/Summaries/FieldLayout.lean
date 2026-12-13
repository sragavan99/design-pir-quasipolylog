import DesignPIR.Lib.RamKit.PackedLayout
import DesignPIR.Lib.Summaries.ReadField
import DesignPIR.Lib.Summaries.TraceCode

/-! Connecting a decoded integer field to a substring of the paper's trace code. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.WordRAM RamKit

/-- View a little-endian Boolean list as a frozen bit string. -/
def bitsOfList (L : List Bool) : Bits L.length := fun i => (L[i.val].toNat : F2)

/-- Reading the packed code field between a prev and rest recovers its value. -/
theorem readField_of_binaryDigits {W base width value : ℕ} (hW : 0 < W)
    (prev rest : List Bool) (hv : value < 2 ^ width) {mem : ℕ → ℕ}
    (hpack : Block.HoldsList base (pack W (bitsOfList (prev ++ binaryDigits width value ++ rest))) mem) :
    readField W base prev.length width mem = value := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · rw [test_bit_eq_decide_word_bit, wordBit_readField, ite_eq_left hi]
    have hpos : prev.length + i < (prev ++ binaryDigits width value ++ rest).length := by
      simp only [List.length_append, length_binaryDigits]
      omega
    rw [read_bit_of_pack hW hpack ⟨_, hpos⟩]
    simp only [bitsOfList]
    have hi' : prev.length ≤ prev.length + i := by omega
    have hl : prev.length + i < (prev ++ binaryDigits width value).length := by
      simp only [List.length_append, length_binaryDigits]
      omega
    have hbit : (prev ++ binaryDigits width value ++ rest)[prev.length + i] = value.testBit i := by
      rw [List.getElem_append_left hl, List.getElem_append_right hi']
      change (List.ofFn fun k : Fin width => value.testBit k.val)[prev.length + i - prev.length]'
        (by simpa using hi) = _
      simp only [List.getElem_ofFn, Nat.add_sub_cancel_left]
    simp only [hbit]
    by_cases b : value.testBit i
    · have h1 : (1 : F2).val = 1 := rfl
      simp [b, h1]
    · simp [b]
  · have hp : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow ((readField_lt _ _ _ _ _).trans_le hp),
      Nat.testBit_lt_two_pow (hv.trans_le hp)]

end DesignPIR.Lib.Summaries
