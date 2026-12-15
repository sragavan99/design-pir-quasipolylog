import DesignPIR.Lib.TreeServers.DirectRecords
import DesignPIR.Lib.TreeServers.RecordScan

/-! Apply the decoding weight to a direct probe computed from the packed database. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeServers

/-- Scan the packed database and multiply the checksum by the decoding bit in the oracle bank.
The first two scan registers hold the database base and length, and scan register 2 is the result. -/
def directScannerCode {r : ℕ} (oracle : Code Basis.standard r)
    (indexReg resultReg weightReg : Fin r) : Code Basis.standard (9 + r) :=
  .seq (scanDatabaseCode oracle indexReg resultReg) <|
  .op (.bin .and (scanDatabaseReg r 2) (scanOracleBank r weightReg) (scanDatabaseReg r 2))

private theorem bit_and_eq_mul : ∀ a b : F2, a.val &&& b.val = (a * b).val := by decide

/-- Execute a weighted direct probe within the scanner and oracle's common address bound.
The oracle invariant and the caller's protected memory survive the scan and final bit operation. -/
theorem directScannerCode_execBounded {W L r n T J jStar j e D : ℕ} {Alphabet X I O : Type}
    [Fintype Alphabet] {task : PolynomialSelectorTask (Bits n) Alphabet X I O D}
    {diamond : Alphabet} {labels : TruncationLabels j jStar} {x : Data (9 + r)}
    (oracle : Code Basis.standard r) (indexReg resultReg weightReg : Fin r)
    (path : TreeArrayPath n J jStar j e task diamond) (summaries : BlockSummaryFamily Alphabet labels)
    (db : Bits n) (κ : I) (address : TabulationAddress Alphabet labels) (w : F2)
    (inv : Data r → Prop) (keep : ℕ → Prop)
    (hW : 0 < W) (hn : Fits W n) (hlen : x.regs (scanDatabaseReg r 1) = n)
    (haddr : ∀ i : Fin n, Fits W (x.regs (scanDatabaseReg r 0) + i.val / W))
    (hbelow : ∀ i : Fin n, x.regs (scanDatabaseReg r 0) + i.val / W < L)
    (hdb : Block.HoldsList (x.regs (scanDatabaseReg r 0)) (pack W db) x.mem)
    (hkeep : ∀ i < (pack W db).length, keep (x.regs (scanDatabaseReg r 0) + i))
    (hInv : inv (x.comap (scanOracleBank r)))
    (hweight : ∀ a, inv a → a.regs weightReg = w.val)
    (horacle : DatabaseScanOracleBounded (W := W) (L := L) (T := T)
      oracle indexReg resultReg db (directRecordContribution path summaries κ address) inv keep) :
    ∃ y, ExecBounded W L (directScannerCode oracle indexReg resultReg weightReg) x y (n * (T + 14) + 6) ∧
      y.regs (scanDatabaseReg r 2) = (w * directProbe task path summaries db κ address).val ∧
      y.regs (scanDatabaseReg r 0) = x.regs (scanDatabaseReg r 0) ∧
      y.regs (scanDatabaseReg r 1) = n ∧ inv (y.comap (scanOracleBank r)) ∧
      ∀ addr, keep addr → y.mem addr = x.mem addr := by
  obtain ⟨v, hv, hvVal, hvBase, hvLength, hvInv, hvMem⟩ :=
    scanDatabaseCode_execBounded oracle indexReg resultReg db
      (directRecordContribution path summaries κ address) inv keep
      hW hn hlen haddr hbelow hdb hkeep hInv horacle
  rw [← direct_probe_eq_sum_record_contributions path summaries db κ address] at hvVal
  have hvWeight : v.regs (scanOracleBank r weightReg) = w.val := hweight _ hvInv
  let result := w * directProbe task path summaries db κ address
  let y := v.set (scanDatabaseReg r 2) result.val
  have hAnd : BinOp.and.eval (v.regs (scanOracleBank r weightReg)) (v.regs (scanDatabaseReg r 2)) =
      result.val := by
    rw [BinOp.eval, hvWeight, hvVal, bit_and_eq_mul]
  have hFit : Fits W result.val :=
    (fits_one hW.ne').of_le (Nat.le_of_lt_succ (ZMod.val_lt result))
  have hy : ExecBounded (B := Basis.standard) W L
      (.op (.bin .and (scanDatabaseReg r 2) (scanOracleBank r weightReg) (scanDatabaseReg r 2))) v y 1 := by
    rw [show y = v.set (scanDatabaseReg r 2)
      (BinOp.and.eval (v.regs (scanOracleBank r weightReg)) (v.regs (scanDatabaseReg r 2))) from
        congrArg (v.set (scanDatabaseReg r 2)) hAnd.symm]
    exact ExecBounded.bin (hAnd.symm ▸ hFit)
  have hView : y.comap (scanOracleBank r) = v.comap (scanOracleBank r) :=
    Data.comap_set_of_forall_ne v _ _ (fun i => scanOracleBank_ne_scanDatabaseReg i 2)
  have hFrame (i : Fin 9) (hi : i ≠ 2) : y.regs (scanDatabaseReg r i) = v.regs (scanDatabaseReg r i) :=
    Data.set_regs_of_ne (fun h => hi (scanDatabaseReg_injective r h)) _
  exact ⟨y, hv.seq hy, Data.set_regs_self .., (hFrame 0 (by decide)).trans hvBase,
    (hFrame 1 (by decide)).trans hvLength, hView.symm ▸ hvInv, hvMem⟩

end DesignPIR.Lib.RTreeTime
