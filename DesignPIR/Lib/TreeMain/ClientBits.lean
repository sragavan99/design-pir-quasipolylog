import DesignPIR.Lib.RamKit.PackedUpdate

/-! Relate the client's XOR of a packed bit to addition of the binary selector. -/

namespace DesignPIR.Lib.TreeMain

open Cslib.WordRAM WordRAM

/-- XOR with the unit word writes the coordinate of the field sum with one. -/
theorem holds_pack_flip_bit {W len base : ℕ} {mem : ℕ → ℕ} {x : Bits len}
    (hW : 0 < W) (hpack : Block.HoldsList base (pack W x) mem) (i : Fin len) :
    Block.HoldsList base (pack W (Function.update x i (x i + 1)))
      (RamKit.writeBit W base i.val mem ((RamKit.readBit W base i.val mem) ^^^ 1)) := by
  have hunit (a : F2) : a.val ^^^ 1 = (a + 1).val := by
    fin_cases a <;> decide
  rw [RamKit.read_bit_of_pack hW hpack i, hunit]
  exact RamKit.holds_pack_write_bit hW hpack i (x i + 1)

end DesignPIR.Lib.TreeMain
