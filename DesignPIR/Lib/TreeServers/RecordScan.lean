import DesignPIR.Lib.RamKit.PackedLayout
import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! Scan a packed database and XOR the contributions of its nonzero rows. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Finset
open RamKit

/-- The oracle occupies the registers after the nine scan registers. -/
def scanOracleBank (r : ℕ) : Fin r → Fin (9 + r) := Fin.natAdd 9

/-- The low register bank of a database scan. Slots 0, 1 and 2 are the base,
logical length and accumulator. -/
def scanDatabaseReg (r : ℕ) : Fin 9 → Fin (9 + r) := fun i => i.castAdd r

theorem scanOracleBank_injective (r : ℕ) : Function.Injective (scanOracleBank r) :=
  Fin.natAdd_injective r 9

theorem scanDatabaseReg_injective (r : ℕ) : Function.Injective (scanDatabaseReg r) :=
  Fin.castAdd_injective 9 r

theorem scanOracleBank_ne_scanDatabaseReg {r : ℕ} (i : Fin r) (j : Fin 9) :
    scanOracleBank r i ≠ scanDatabaseReg r j := by
  intro h
  have hval := congrArg Fin.val h
  change 9 + i.val = j.val at hval
  have hj := j.isLt
  omega

private def scanDatabaseRead (r : ℕ) : Code Basis.standard (9 + r) :=
  (readBitCode 5 0 3 6 7 8 : Code Basis.standard 9).rename (scanDatabaseReg r)

private def scanDatabaseCall {r : ℕ} (oracle : Code Basis.standard r)
    (indexReg resultReg : Fin r) : Code Basis.standard (9 + r) :=
  .seq (.op (.copy (scanOracleBank r indexReg) (scanDatabaseReg r 3))) <|
  .seq (oracle.rename (scanOracleBank r)) <|
  .op (.bin .xor (scanDatabaseReg r 2) (scanDatabaseReg r 2) (scanOracleBank r resultReg))

private def scanDatabaseStep {r : ℕ} (oracle : Code Basis.standard r)
    (indexReg resultReg : Fin r) : Code Basis.standard (9 + r) :=
  .seq (scanDatabaseRead r) <|
  .seq (.branch (.eq (scanDatabaseReg r 5) (scanDatabaseReg r 4))
    (scanDatabaseCall oracle indexReg resultReg)
    (.op (.copy (scanDatabaseReg r 2) (scanDatabaseReg r 2)))) <|
  .op (.bin .add (scanDatabaseReg r 3) (scanDatabaseReg r 3) (scanDatabaseReg r 4))

/-- Read the packed database using slots 0 and 1 for the base and logical length.
Its XOR result is in slot 2, and slots 3–8 are scratch. The oracle receives the
current row index in its input slot on each nonzero row. -/
def scanDatabaseCode {r : ℕ} (oracle : Code Basis.standard r)
    (indexReg resultReg : Fin r) : Code Basis.standard (9 + r) :=
  .seq (.op (.const (scanDatabaseReg r 2) 0)) <|
  .seq (.op (.const (scanDatabaseReg r 3) 0)) <|
  .seq (.op (.const (scanDatabaseReg r 4) 1)) <|
  .loop (.lt (scanDatabaseReg r 3) (scanDatabaseReg r 1))
    (scanDatabaseStep oracle indexReg resultReg)

private def scanContribution {n : ℕ} (db : Bits n) (f : Fin n → F2) (i : ℕ) : F2 :=
  if hi : i < n then
    if db ⟨i, hi⟩ = 1 then f ⟨i, hi⟩ else 0
  else 0

private def scanChecksum {n : ℕ} (db : Bits n) (f : Fin n → F2) (k : ℕ) : F2 :=
  ∑ i ∈ range k, scanContribution db f i

private theorem scanChecksum_succ {n : ℕ} (db : Bits n) (f : Fin n → F2) (i : Fin n) :
    scanChecksum db f (i.val + 1) =
      scanChecksum db f i.val + (if db i = 1 then f i else 0) := by
  simp only [scanChecksum, sum_range_succ, scanContribution, dite_eq_left i.isLt]

private theorem scanChecksum_full {n : ℕ} (db : Bits n) (f : Fin n → F2) :
    scanChecksum db f n = ∑ i : Fin n, if db i = 1 then f i else 0 := by
  rw [scanChecksum, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp only [scanContribution, dite_eq_left i.isLt]

private theorem val_add_eq_xor : ∀ a b : F2, (a + b).val = a.val ^^^ b.val := by decide

private theorem scan_local_update_oracle_view {r : ℕ} (x : Data (9 + r)) (reg : Fin 9) (v : ℕ) :
    (x.set (scanDatabaseReg r reg) v).comap (scanOracleBank r) = x.comap (scanOracleBank r) :=
  Data.comap_set_of_forall_ne x _ _ (fun i => scanOracleBank_ne_scanDatabaseReg i reg)

private theorem scanDatabaseRead_exec {W r n : ℕ} {x : Data (9 + r)} {db : Bits n}
    (hW : 0 < W) (i : Fin n) (hidx : x.regs (scanDatabaseReg r 3) = i.val)
    (hfit : Fits W i.val)
    (haddr : Fits W (x.regs (scanDatabaseReg r 0) + i.val / W))
    (hdb : Block.HoldsList (x.regs (scanDatabaseReg r 0)) (pack W db) x.mem) :
    ∃ y, Exec W (scanDatabaseRead r) x y 8 ∧
      y.regs (scanDatabaseReg r 5) = (db i).val ∧
      (∀ j : Fin 9, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 →
        y.regs (scanDatabaseReg r j) = x.regs (scanDatabaseReg r j)) ∧
      y.comap (scanOracleBank r) = x.comap (scanOracleBank r) := by
  obtain ⟨y, he, ⟨hvalue, hbase, hindex, hmem, hframe⟩, houter⟩ :=
    Exec.rename_post (scanDatabaseReg_injective r)
      (read_bit_code_exec_of_pack (x := x.comap (scanDatabaseReg r)) (dst := 5)
        (base := 0) (index := 3) (width := 6) (addr := 7) (offset := 8)
        (by decide) hW i hidx hfit hdb haddr)
  refine ⟨y, he, hvalue, ?_, ?_⟩
  · rintro j (rfl | rfl | rfl | rfl | rfl)
    · exact hbase
    · exact hframe 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hframe 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hindex.trans hidx.symm
    · exact hframe 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine Data.ext (funext fun j => houter _ (fun k => (scanOracleBank_ne_scanDatabaseReg j k).symm)) hmem

private theorem scanDatabaseCall_exec {W r T : ℕ} {x : Data (9 + r)}
    (oracle : Code Basis.standard r) (indexReg resultReg : Fin r)
    (I : Data r → Prop) (keep : ℕ → Prop) (value acc : F2)
    (hW : 0 < W) (hacc : x.regs (scanDatabaseReg r 2) = acc.val)
    (horacle :
      ∃ y, ExecWithin W oracle
        ((x.comap (scanOracleBank r)).set indexReg (x.regs (scanDatabaseReg r 3))) y T ∧
        y.regs resultReg = value.val ∧ I y ∧
        ∀ a, keep a → y.mem a = x.mem a) :
    ∃ y, ExecWithin W (scanDatabaseCall oracle indexReg resultReg) x y (T + 2) ∧
      y.regs (scanDatabaseReg r 2) = (acc + value).val ∧
      (∀ j : Fin 9, j ≠ 2 → y.regs (scanDatabaseReg r j) = x.regs (scanDatabaseReg r j)) ∧
      I (y.comap (scanOracleBank r)) ∧
      ∀ a, keep a → y.mem a = x.mem a := by
  let a := x.set (scanOracleBank r indexReg) (x.regs (scanDatabaseReg r 3))
  have ha : Exec (B := Basis.standard) W
      (.op (.copy (scanOracleBank r indexReg) (scanDatabaseReg r 3))) x a 1 := Exec.copy
  have hview : a.comap (scanOracleBank r) =
      (x.comap (scanOracleBank r)).set indexReg (x.regs (scanDatabaseReg r 3)) :=
    Data.comap_set (scanOracleBank_injective r) _ _ _
  obtain ⟨b, hb, ⟨hbval, hbI, hbmem⟩, hbouter⟩ :=
    ExecWithin.rename_post (scanOracleBank_injective r) (hview.symm ▸ horacle)
  have hbreg (i : Fin 9) : b.regs (scanDatabaseReg r i) = x.regs (scanDatabaseReg r i) :=
    (hbouter _ (fun j => scanOracleBank_ne_scanDatabaseReg j i)).trans
      (Data.set_regs_of_ne (scanOracleBank_ne_scanDatabaseReg indexReg i).symm _)
  let y := b.set (scanDatabaseReg r 2)
    (b.regs (scanDatabaseReg r 2) ^^^ b.regs (scanOracleBank r resultReg))
  have hval : b.regs (scanDatabaseReg r 2) ^^^ b.regs (scanOracleBank r resultReg) =
      (acc + value).val := by
    rw [hbreg, hacc, show b.regs (scanOracleBank r resultReg) = value.val from hbval, val_add_eq_xor]
  have hxor : Exec W
      (.op (.bin .xor (scanDatabaseReg r 2) (scanDatabaseReg r 2) (scanOracleBank r resultReg))) b y 1 :=
    Exec.bin (by change Fits W (_ ^^^ _); rw [hval]; exact
      (fits_one hW.ne').of_le (Nat.le_of_lt_succ (ZMod.val_lt (acc + value))))
  refine ⟨y, (ha.within.seq (hb.seq hxor.within)).mono (by omega), ?_, ?_, ?_, ?_⟩
  · exact (Data.set_regs_self _ _ _).trans hval
  · intro j hj
    exact (Data.set_regs_of_ne ((scanDatabaseReg_injective r).ne hj) _).trans (hbreg j)
  · rw [show y.comap (scanOracleBank r) = b.comap (scanOracleBank r) from
      scan_local_update_oracle_view _ _ _]
    exact hbI
  · exact hbmem

private structure DatabaseScanInvariant {r n : ℕ} (dbBase : ℕ) (db : Bits n) (f : Fin n → F2)
    (I : Data r → Prop) (keep : ℕ → Prop) (before : ℕ → ℕ)
    (i : ℕ) (y : Data (9 + r)) : Prop where
  baseReg : y.regs (scanDatabaseReg r 0) = dbBase
  limitReg : y.regs (scanDatabaseReg r 1) = n
  oneReg : y.regs (scanDatabaseReg r 4) = 1
  checksum : y.regs (scanDatabaseReg r 2) = (scanChecksum db f i).val
  invariant : I (y.comap (scanOracleBank r))
  memory : ∀ addr, keep addr → y.mem addr = before addr

/-- The oracle runs from a state with the current row index installed. It returns one field
bit and preserves the supplied state invariant and selected memory words. -/
def DatabaseScanOracle {W T r n : ℕ} (oracle : Code Basis.standard r) (indexReg resultReg : Fin r)
    (db : Bits n) (f : Fin n → F2) (I : Data r → Prop) (keep : ℕ → Prop) : Prop :=
  ∀ i : Fin n, db i = 1 → ∀ a : Data r, I a →
    ∃ b, ExecWithin W oracle (a.set indexReg i.val) b T ∧
      b.regs resultReg = (f i).val ∧ I b ∧
      ∀ addr, keep addr → b.mem addr = a.mem addr

private theorem scanDatabaseStep_exec {W r n T base : ℕ} {before : ℕ → ℕ}
    {oracle : Code Basis.standard r} {indexReg resultReg : Fin r}
    {db : Bits n} {f : Fin n → F2} {I : Data r → Prop} {keep : ℕ → Prop}
    (hW : 0 < W) (hn : Fits W n)
    (haddr : ∀ i : Fin n, Fits W (base + i.val / W))
    (hdb : Block.HoldsList base (pack W db) before)
    (hkeep : ∀ j < (pack W db).length, keep (base + j))
    (horacle : DatabaseScanOracle (W := W) (T := T) oracle indexReg resultReg db f I keep)
    (x : Data (9 + r)) (hx : DatabaseScanInvariant base db f I keep before
      (x.regs (scanDatabaseReg r 3)) x) (hlt : x.regs (scanDatabaseReg r 3) < n) :
    ∃ y, ExecWithin W (scanDatabaseStep oracle indexReg resultReg) x y (T + 12) ∧
      DatabaseScanInvariant base db f I keep before (x.regs (scanDatabaseReg r 3) + 1) y ∧
      y.regs (scanDatabaseReg r 3) = x.regs (scanDatabaseReg r 3) + 1 := by
  let i : Fin n := ⟨x.regs (scanDatabaseReg r 3), hlt⟩
  let acc := scanChecksum db f i.val
  have hxDb : Block.HoldsList (x.regs (scanDatabaseReg r 0)) (pack W db) x.mem := by
    rw [hx.baseReg]
    intro k
    exact (hx.memory _ (hkeep k.val k.isLt)).trans (hdb.get k.val k.isLt)
  obtain ⟨a, ha, hbit, haregs, haoracle⟩ :=
    scanDatabaseRead_exec hW i rfl (hn.of_le hlt.le) (by rw [hx.baseReg]; exact haddr i) hxDb
  have haone : a.regs (scanDatabaseReg r 4) = 1 := (haregs 4 (by decide)).trans hx.oneReg
  have haidx : a.regs (scanDatabaseReg r 3) = i.val := haregs 3 (by decide)
  have haacc : a.regs (scanDatabaseReg r 2) = acc.val := (haregs 2 (by decide)).trans hx.checksum
  have haI : I (a.comap (scanOracleBank r)) := haoracle.symm ▸ hx.invariant
  have hamem : a.mem = x.mem := congrArg (fun z : Data r => z.mem) haoracle
  have hbranch :
      ∃ b, ExecWithin W (.branch (.eq (scanDatabaseReg r 5) (scanDatabaseReg r 4))
          (scanDatabaseCall oracle indexReg resultReg)
          (.op (.copy (scanDatabaseReg r 2) (scanDatabaseReg r 2)))) a b (T + 3) ∧
        b.regs (scanDatabaseReg r 2) = (scanChecksum db f (i.val + 1)).val ∧
        (∀ j : Fin 9, j ≠ 2 → b.regs (scanDatabaseReg r j) = a.regs (scanDatabaseReg r j)) ∧
        I (b.comap (scanOracleBank r)) ∧
        ∀ addr, keep addr → b.mem addr = a.mem addr := by
    by_cases h : db i = 1
    · have hcond : (Cond.eq (scanDatabaseReg r 5) (scanDatabaseReg r 4)).Holds a := by
        rw [Cond.holds_eq, hbit, h, haone, ZMod.val_one]
      have ho := horacle i h (a.comap (scanOracleBank r)) haI
      rw [← haidx] at ho
      obtain ⟨b, hb, hbsum, hbreg, hbI, hbmem⟩ :=
        scanDatabaseCall_exec oracle indexReg resultReg I keep (f i) acc hW haacc ho
      refine ⟨b, .branch_pos hcond hb, ?_, hbreg, hbI, hbmem⟩
      rw [scanChecksum_succ, ite_eq_left h]
      exact hbsum
    · have hcond : ¬ (Cond.eq (scanDatabaseReg r 5) (scanDatabaseReg r 4)).Holds a := by
        intro he
        rw [Cond.holds_eq, hbit, haone] at he
        exact h (by rw [← ZMod.natCast_zmod_val (db i), he]; rfl)
      let b := a.set (scanDatabaseReg r 2) (a.regs (scanDatabaseReg r 2))
      have hb : Exec (B := Basis.standard) W
          (.op (.copy (scanDatabaseReg r 2) (scanDatabaseReg r 2))) a b 1 := Exec.copy
      refine ⟨b, (ExecWithin.branch_neg hcond hb.within).mono (by omega), ?_, ?_, ?_, ?_⟩
      · rw [scanChecksum_succ, ite_eq_right h, add_zero]
        exact (Data.set_regs_self _ _ _).trans haacc
      · intro j hj
        exact Data.set_regs_of_ne ((scanDatabaseReg_injective r).ne hj) _
      · rw [show b.comap (scanOracleBank r) = a.comap (scanOracleBank r) from
          scan_local_update_oracle_view _ _ _]
        exact haI
      · exact fun _ _ => rfl
  obtain ⟨b, hb, hbsum, hbregs, hbI, hbmem⟩ := hbranch
  have hbidx : b.regs (scanDatabaseReg r 3) = i.val := (hbregs 3 (by decide)).trans haidx
  have hbone : b.regs (scanDatabaseReg r 4) = 1 := (hbregs 4 (by decide)).trans haone
  let y := b.set (scanDatabaseReg r 3) (b.regs (scanDatabaseReg r 3) + b.regs (scanDatabaseReg r 4))
  have hnext : Fits W (i.val + 1) := hn.of_le hlt
  have hinc : Exec W (.op (.bin .add (scanDatabaseReg r 3) (scanDatabaseReg r 3)
      (scanDatabaseReg r 4))) b y 1 := Exec.bin (by change Fits W (_ + _); rwa [hbidx, hbone])
  have hyreg (j : Fin 9) (hne : j ≠ 3) : y.regs (scanDatabaseReg r j) = b.regs (scanDatabaseReg r j) :=
    Data.set_regs_of_ne ((scanDatabaseReg_injective r).ne hne) _
  refine ⟨y, (ha.within.seq (hb.seq hinc.within)).mono (by omega), ?_, ?_⟩
  · refine ⟨?_, ?_, (hyreg 4 (by decide)).trans hbone, (hyreg 2 (by decide)).trans hbsum, ?_, ?_⟩
    · exact (hyreg 0 (by decide)).trans
        ((hbregs 0 (by decide)).trans ((haregs 0 (by decide)).trans hx.baseReg))
    · exact (hyreg 1 (by decide)).trans
        ((hbregs 1 (by decide)).trans ((haregs 1 (by decide)).trans hx.limitReg))
    · rw [show y.comap (scanOracleBank r) = b.comap (scanOracleBank r) from
        scan_local_update_oracle_view _ _ _]
      exact hbI
    · exact fun addr hk => (hbmem addr hk).trans
        ((congrFun hamem addr).trans (hx.memory addr hk))
  · rw [Data.set_regs_self, hbidx, hbone]

/-- The scanner calls the oracle on each nonzero row and returns the sum of precisely
those row contributions. The caller supplies the oracle's preserved state and memory frame. -/
theorem scanDatabaseCode_execWithin {W r n T : ℕ} {x : Data (9 + r)}
    (oracle : Code Basis.standard r) (indexReg resultReg : Fin r)
    (db : Bits n) (f : Fin n → F2) (I : Data r → Prop) (keep : ℕ → Prop)
    (hW : 0 < W) (hn : Fits W n) (hlen : x.regs (scanDatabaseReg r 1) = n)
    (haddr : ∀ i : Fin n, Fits W (x.regs (scanDatabaseReg r 0) + i.val / W))
    (hdb : Block.HoldsList (x.regs (scanDatabaseReg r 0)) (pack W db) x.mem)
    (hkeep : ∀ j < (pack W db).length, keep (x.regs (scanDatabaseReg r 0) + j))
    (hI : I (x.comap (scanOracleBank r)))
    (horacle : DatabaseScanOracle (W := W) (T := T) oracle indexReg resultReg db f I keep) :
    ∃ y, ExecWithin W (scanDatabaseCode oracle indexReg resultReg) x y (n * (T + 14) + 5) ∧
      y.regs (scanDatabaseReg r 2) = (∑ i : Fin n, if db i = 1 then f i else 0).val ∧
      y.regs (scanDatabaseReg r 0) = x.regs (scanDatabaseReg r 0) ∧
      y.regs (scanDatabaseReg r 1) = n ∧ I (y.comap (scanOracleBank r)) ∧
      ∀ addr, keep addr → y.mem addr = x.mem addr := by
  let a := ((x.set (scanDatabaseReg r 2) 0).set (scanDatabaseReg r 3) 0).set (scanDatabaseReg r 4) 1
  have hinj := scanDatabaseReg_injective r
  have haidx : a.regs (scanDatabaseReg r 3) = 0 := by wram_simp [a, hinj]
  have ha : DatabaseScanInvariant (x.regs (scanDatabaseReg r 0)) db f I keep x.mem
      (a.regs (scanDatabaseReg r 3)) a := by
    rw [haidx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [a, hinj]
    · wram_simp [a, hinj, hlen]
    · wram_simp [a]
    · wram_simp [a, hinj, scanChecksum, range_zero, sum_empty, ZMod.val_zero]
    · dsimp only [a]
      rw [scan_local_update_oracle_view, scan_local_update_oracle_view, scan_local_update_oracle_view]
      exact hI
    · exact fun _ _ => rfl
  obtain ⟨y, hy, hyI, _⟩ :=
    ExecWithin.loop_count (body := scanDatabaseStep oracle indexReg resultReg)
      (index := scanDatabaseReg r 3) (limit := scanDatabaseReg r 1) (T := T + 12)
      (DatabaseScanInvariant (x.regs (scanDatabaseReg r 0)) db f I keep x.mem)
      (fun _ h => h.limitReg) (scanDatabaseStep_exec hW hn haddr hdb hkeep horacle)
      (x := a) (by rw [haidx]; exact Nat.zero_le _) ha
  have h0 : Exec (B := Basis.standard) W (.op (.const (scanDatabaseReg r 2) 0)) x
      (x.set (scanDatabaseReg r 2) 0) 1 := Exec.const (fits_zero W)
  have h1 : Exec (B := Basis.standard) W (.op (.const (scanDatabaseReg r 3) 0))
      (x.set (scanDatabaseReg r 2) 0) ((x.set (scanDatabaseReg r 2) 0).set (scanDatabaseReg r 3) 0) 1 :=
    Exec.const (fits_zero W)
  have h2 : Exec (B := Basis.standard) W (.op (.const (scanDatabaseReg r 4) 1))
      ((x.set (scanDatabaseReg r 2) 0).set (scanDatabaseReg r 3) 0) a 1 := Exec.const (fits_one hW.ne')
  refine ⟨y, (h0.within.seq (h1.within.seq (h2.within.seq hy))).mono ?_, ?_,
    hyI.baseReg, hyI.limitReg, hyI.invariant, hyI.memory⟩
  · simp only [haidx, Nat.sub_zero, Nat.add_assoc, show 12 + 2 = (14 : ℕ) from rfl]
    omega
  · rw [hyI.checksum, scanChecksum_full]

private theorem rename_execBoundedExact {W L r s n : ℕ} {c : Code Basis.standard r}
    {x : Data s} {y : Data r} {f : Fin r → Fin s} (hf : Function.Injective f)
    (h : ExecBoundedExact W L c (x.comap f) y n) :
    ExecBoundedExact W L (c.rename f) x (y.extend f x) n := by
  generalize hx : x.comap f = x₀ at h
  induction h generalizing x with
  | @op o _ _ hBound hEval =>
    subst hx
    refine .op ?_ (by rw [Op.eval_rename hf, hEval]; rfl)
    cases o <;> exact hBound
  | seq _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hx
    have h₂ := ih₂ (Data.comap_extend hf _ x)
    rw [Data.extend_extend hf] at h₂
    exact .seq h₁ h₂
  | branch_pos hc _ ih =>
    subst hx
    exact .branch_pos ((Cond.holds_rename _ _).2 hc) (ih rfl)
  | branch_neg hc _ ih =>
    subst hx
    exact .branch_neg (fun h => hc ((Cond.holds_rename _ _).1 h)) (ih rfl)
  | loop_exit hc =>
    subst hx
    rw [Data.extend_comap hf]
    exact .loop_exit (fun h => hc ((Cond.holds_rename _ _).1 h))
  | loop_iter hc _ _ ih₁ ih₂ =>
    subst hx
    have h₁ := ih₁ rfl
    have h₂ := ih₂ (Data.comap_extend hf _ x)
    rw [Data.extend_extend hf] at h₂
    exact .loop_iter ((Cond.holds_rename _ _).2 hc) h₁ h₂

private theorem execBoundedExact_of_same_exec {W L r n T : ℕ} {c : Code Basis.standard r}
    {x y z : Data r} (h : Exec W c x y n) (hb : ExecBounded W L c x z T) :
    ExecBoundedExact W L c x y n := by
  obtain ⟨m, _, hm⟩ := hb
  obtain ⟨rfl, rfl⟩ := h.unique hm.toExec
  exact hm

/-- A packed-bit read with an explicit bound on the one memory access. -/
theorem readBit9_execBounded {W L : ℕ} (x : Data 9)
    (hW : 0 < W) (hi : Fits W (x.regs 3)) (ha : Fits W (x.regs 0 + x.regs 3 / W))
    (hm : Fits W (x.mem (x.regs 0 + x.regs 3 / W))) (haddr : x.regs 0 + x.regs 3 / W < L) :
    ∃ y, ExecBounded W L (readBitCode 5 0 3 6 7 8 : Code Basis.standard 9) x y 8 := by
  let word := x.mem (x.regs 0 + x.regs 3 / W)
  let off := x.regs 3 % W
  let a := x.set 6 W
  let b := a.set 7 (x.regs 3 / W)
  let c := b.set 8 off
  let d := c.set 7 (x.regs 0 + x.regs 3 / W)
  let e := d.set 5 word
  let f := e.set 5 (word >>> off)
  let g := f.set 6 1
  let y := g.set 5 ((word >>> off) &&& 1)
  have h1 : ExecBounded W L (.op (.width 6)) x a 1 := ExecBounded.width
  have h2 : ExecBounded W L (.op (.bin .div 7 3 6)) a b 1 := by
    have he : BinOp.div.eval (a.regs 3) (a.regs 6) = x.regs 3 / W := by wram_simp [a]
    have h : Fits W (BinOp.div.eval (a.regs 3) (a.regs 6)) := he.symm ▸
      hi.of_le (Nat.div_le_self (x.regs 3) W)
    simpa only [b, he] using (ExecBounded.bin (L := L) (d := 7) h)
  have h3 : ExecBounded W L (.op (.bin .mod 8 3 6)) b c 1 := by
    have he : BinOp.mod.eval (b.regs 3) (b.regs 6) = off := by wram_simp [a, b, off]
    have h : Fits W (BinOp.mod.eval (b.regs 3) (b.regs 6)) := he.symm ▸
      hi.of_le (Nat.mod_le (x.regs 3) W)
    simpa only [c, he] using (ExecBounded.bin (L := L) (d := 8) h)
  have h4 : ExecBounded W L (.op (.bin .add 7 0 7)) c d 1 := by
    have he : BinOp.add.eval (c.regs 0) (c.regs 7) = x.regs 0 + x.regs 3 / W := by
      wram_simp [a, b, c]
    have h : Fits W (BinOp.add.eval (c.regs 0) (c.regs 7)) := he.symm ▸ ha
    simpa only [d, he] using (ExecBounded.bin (L := L) (d := 7) h)
  have h5 : ExecBounded (B := Basis.standard) W L (.op (.load 5 7)) d e 1 := by
    have h : d.regs 7 < L := by simpa only [d, Data.set_regs_self] using haddr
    simpa only [a, b, c, d, e, word, Data.set_regs_self, Data.set_mem] using
      (ExecBounded.load (B := Basis.standard) (w := W) (d := 5) h)
  have h6 : ExecBounded W L (.op (.bin .shiftRight 5 5 8)) e f 1 := by
    have he : BinOp.shiftRight.eval (e.regs 5) (e.regs 8) = word >>> off := by
      wram_simp [a, b, c, d, e]
    have h : Fits W (BinOp.shiftRight.eval (e.regs 5) (e.regs 8)) :=
      he.symm ▸ hm.of_le (Nat.shiftRight_le word off)
    simpa only [f, he] using (ExecBounded.bin (L := L) (d := 5) h)
  have h7 : ExecBounded (B := Basis.standard) W L (.op (.const 6 1)) f g 1 :=
    ExecBounded.const (fits_one hW.ne')
  have h8 : ExecBounded W L (.op (.bin .and 5 5 6)) g y 1 := by
    have he : BinOp.and.eval (g.regs 5) (g.regs 6) = (word >>> off) &&& 1 := by
      wram_simp [f, g]
    have h : Fits W (BinOp.and.eval (g.regs 5) (g.regs 6)) := he.symm ▸
      (fits_one hW.ne').of_le (Nat.le_of_lt_succ (read_bit_lt W (x.regs 0) (x.regs 3) x.mem))
    simpa only [y, he] using (ExecBounded.bin (L := L) (d := 5) h)
  rw [show (readBitCode 5 0 3 6 7 8 : Code Basis.standard 9) =
    (.seq (.op (.width 6)) <|
    .seq (.op (.bin .div 7 3 6)) <|
    .seq (.op (.bin .mod 8 3 6)) <|
    .seq (.op (.bin .add 7 0 7)) <|
    .seq (.op (.load 5 7)) <|
    .seq (.op (.bin .shiftRight 5 5 8)) <|
    .seq (.op (.const 6 1)) (.op (.bin .and 5 5 6))) by
      change (Code.seq (.op (.width 3)) <|
        .seq (.op (.bin .div 4 2 3)) <|
        .seq (.op (.bin .mod 5 2 3)) <|
        .seq (.op (.bin .add 4 1 4)) <|
        .seq (.op (.load 0 4)) <|
        .seq (.op (.bin .shiftRight 0 0 5)) <|
        .seq (.op (.const 3 1)) (.op (.bin .and 0 0 3))).rename ![5, 0, 3, 6, 7, 8] = _
      simp only [Code.rename, Op.rename_width, Op.rename_bin]
      rfl]
  exact ⟨y, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))⟩

private theorem scanDatabaseRead_execBounded {W L r : ℕ} {x : Data (9 + r)}
    (hW : 0 < W) (hi : Fits W (x.regs (scanDatabaseReg r 3)))
    (ha : Fits W (x.regs (scanDatabaseReg r 0) + x.regs (scanDatabaseReg r 3) / W))
    (hm : Fits W (x.mem (x.regs (scanDatabaseReg r 0) + x.regs (scanDatabaseReg r 3) / W)))
    (haddr : x.regs (scanDatabaseReg r 0) + x.regs (scanDatabaseReg r 3) / W < L) :
    ∃ y, ExecBounded W L (scanDatabaseRead r) x y 8 := by
  obtain ⟨y, n, hn, he⟩ := readBit9_execBounded (x.comap (scanDatabaseReg r)) hW hi ha hm haddr
  exact ⟨_, n, hn, rename_execBoundedExact (scanDatabaseReg_injective r) he⟩

/-- An oracle contract that also bounds every memory access by `L`. -/
def DatabaseScanOracleBounded {W L T r n : ℕ} (oracle : Code Basis.standard r)
    (indexReg resultReg : Fin r) (db : Bits n) (f : Fin n → F2) (I : Data r → Prop)
    (keep : ℕ → Prop) : Prop :=
  ∀ i : Fin n, db i = 1 → ∀ a : Data r, I a →
    ∃ b, ExecBounded W L oracle (a.set indexReg i.val) b T ∧
      b.regs resultReg = (f i).val ∧ I b ∧
      ∀ addr, keep addr → b.mem addr = a.mem addr

private theorem scanDatabaseCall_address_bound {W L r n T : ℕ} {a b : Data (9 + r)}
    {oracle : Code Basis.standard r} {indexReg resultReg : Fin r}
    (he : Exec W (scanDatabaseCall oracle indexReg resultReg) a b n)
    (horacle : ∃ y, ExecBounded W L oracle ((a.comap (scanOracleBank r)).set indexReg
      (a.regs (scanDatabaseReg r 3))) y T) :
    ExecBoundedExact W L (scanDatabaseCall oracle indexReg resultReg) a b n := by
  cases he with
  | seq hCopy hRest =>
    let c := a.set (scanOracleBank r indexReg) (a.regs (scanDatabaseReg r 3))
    have ha : Exec (B := Basis.standard) W
        (.op (.copy (scanOracleBank r indexReg) (scanDatabaseReg r 3))) a c 1 := Exec.copy
    obtain ⟨rfl, rfl⟩ := hCopy.unique ha
    cases hRest with
    | seq hOracle hXor =>
      have hview : c.comap (scanOracleBank r) =
          (a.comap (scanOracleBank r)).set indexReg (a.regs (scanDatabaseReg r 3)) :=
        Data.comap_set (scanOracleBank_injective r) _ _ _
      rw [← hview] at horacle
      obtain ⟨o, t, ht, ho⟩ := horacle
      have hm : ExecBounded W L (oracle.rename (scanOracleBank r)) c (o.extend (scanOracleBank r) c) T :=
        ⟨t, ht, rename_execBoundedExact (scanOracleBank_injective r) ho⟩
      exact .seq (.of_exec_regOnly trivial hCopy)
        (.seq (execBoundedExact_of_same_exec hOracle hm) (.of_exec_regOnly trivial hXor))

private theorem scanDatabaseStep_address_bound {W L r n T base steps : ℕ}
    {x y : Data (9 + r)} {before : ℕ → ℕ}
    {oracle : Code Basis.standard r} {indexReg resultReg : Fin r}
    {db : Bits n} {f : Fin n → F2} {I : Data r → Prop} {keep : ℕ → Prop}
    (hW : 0 < W) (hn : Fits W n)
    (haddr : ∀ i : Fin n, Fits W (base + i.val / W))
    (hbelow : ∀ i : Fin n, base + i.val / W < L)
    (hdb : Block.HoldsList base (pack W db) before)
    (hkeep : ∀ j < (pack W db).length, keep (base + j))
    (horacle : DatabaseScanOracleBounded (W := W) (L := L) (T := T)
      oracle indexReg resultReg db f I keep)
    (hx : DatabaseScanInvariant base db f I keep before (x.regs (scanDatabaseReg r 3)) x)
    (hlt : x.regs (scanDatabaseReg r 3) < n)
    (he : Exec W (scanDatabaseStep oracle indexReg resultReg) x y steps) :
    ExecBoundedExact W L (scanDatabaseStep oracle indexReg resultReg) x y steps := by
  let i : Fin n := ⟨x.regs (scanDatabaseReg r 3), hlt⟩
  have hxDb : Block.HoldsList (x.regs (scanDatabaseReg r 0)) (pack W db) x.mem := by
    rw [hx.baseReg]
    intro k
    exact (hx.memory _ (hkeep k.val k.isLt)).trans (hdb.get k.val k.isLt)
  have hfit : Fits W (x.regs (scanDatabaseReg r 0) + i.val / W) :=
    hx.baseReg.symm ▸ haddr i
  have hword : Fits W (x.mem (x.regs (scanDatabaseReg r 0) + i.val / W)) := by
    rw [hxDb.get _ (div_lt_pack_length hW db i)]
    exact pack_fits db (List.getElem_mem _)
  obtain ⟨z, hz⟩ := scanDatabaseRead_execBounded hW (hn.of_le hlt.le) hfit hword
    (hx.baseReg.symm ▸ hbelow i)
  obtain ⟨a, ha, hab, haregs, haview⟩ :=
    scanDatabaseRead_exec hW i rfl (hn.of_le hlt.le) hfit hxDb
  have hcallOracle (hcond : (Cond.eq (scanDatabaseReg r 5) (scanDatabaseReg r 4)).Holds a) :
      ∃ b, ExecBounded W L oracle ((a.comap (scanOracleBank r)).set indexReg
        (a.regs (scanDatabaseReg r 3))) b T := by
    have hrow : db i = 1 := by
      rw [Cond.holds_eq, hab, haregs 4 (by decide), hx.oneReg] at hcond
      rw [← ZMod.natCast_zmod_val (db i), hcond]
      rfl
    have haI : I (a.comap (scanOracleBank r)) := haview.symm ▸ hx.invariant
    obtain ⟨b, hb, -, -, -⟩ := horacle i hrow (a.comap (scanOracleBank r)) haI
    have haidx : a.regs (scanDatabaseReg r 3) = i.val := haregs 3 (by decide)
    rw [← haidx] at hb
    exact ⟨b, hb⟩
  cases he with
  | seq hread htail =>
    have hreadBound := execBoundedExact_of_same_exec hread hz
    obtain ⟨rfl, _⟩ := hread.unique ha
    cases htail with
    | seq hbranch hinc =>
      refine .seq hreadBound (.seq ?_ (.of_exec_regOnly trivial hinc))
      cases hbranch with
      | branch_pos hcond hcall =>
        exact .branch_pos hcond (scanDatabaseCall_address_bound hcall (hcallOracle hcond))
      | branch_neg hcond hskip =>
        exact .branch_neg hcond (.of_exec_regOnly trivial hskip)

private theorem scanDatabaseLoop_address_bound {W L r n T base steps : ℕ}
    {x y : Data (9 + r)} {before : ℕ → ℕ}
    {oracle : Code Basis.standard r} {indexReg resultReg : Fin r}
    {db : Bits n} {f : Fin n → F2} {I : Data r → Prop} {keep : ℕ → Prop}
    (hW : 0 < W) (hn : Fits W n)
    (haddr : ∀ i : Fin n, Fits W (base + i.val / W))
    (hbelow : ∀ i : Fin n, base + i.val / W < L)
    (hdb : Block.HoldsList base (pack W db) before)
    (hkeep : ∀ j < (pack W db).length, keep (base + j))
    (horacle : DatabaseScanOracleBounded (W := W) (L := L) (T := T)
      oracle indexReg resultReg db f I keep)
    (hx : DatabaseScanInvariant base db f I keep before (x.regs (scanDatabaseReg r 3)) x)
    (he : Exec W (.loop (.lt (scanDatabaseReg r 3) (scanDatabaseReg r 1))
      (scanDatabaseStep oracle indexReg resultReg)) x y steps) :
    ExecBoundedExact W L (.loop (.lt (scanDatabaseReg r 3) (scanDatabaseReg r 1))
      (scanDatabaseStep oracle indexReg resultReg)) x y steps := by
  have horacle' : DatabaseScanOracle (W := W) (T := T) oracle indexReg resultReg db f I keep := by
    intro i hi a ha
    obtain ⟨b, hb, hbout, hbI, hbmem⟩ := horacle i hi a ha
    exact ⟨b, hb.toExecWithin, hbout, hbI, hbmem⟩
  generalize hrem : n - x.regs (scanDatabaseReg r 3) = remaining
  induction remaining generalizing x y steps with
  | zero =>
    cases he with
    | loop_exit hc => exact .loop_exit hc
    | loop_iter hc _ _ =>
      rw [Cond.holds_lt, hx.limitReg] at hc
      omega
  | succ remaining ih =>
    cases he with
    | loop_exit hc =>
      rw [Cond.holds_lt, hx.limitReg] at hc
      omega
    | loop_iter hc hstep hloop =>
      have hlt : x.regs (scanDatabaseReg r 3) < n := by
        simpa only [Cond.holds_lt, hx.limitReg] using hc
      obtain ⟨b, ⟨cost, _, hb⟩, hbI, hbidx⟩ :=
        scanDatabaseStep_exec hW hn haddr hdb hkeep horacle' x hx hlt
      obtain ⟨rfl, _⟩ := hstep.unique hb
      have hstep' := scanDatabaseStep_address_bound hW hn haddr hbelow hdb hkeep horacle hx hlt hstep
      rw [← hbidx] at hbI
      exact .loop_iter hc hstep' (ih hbI hloop (by rw [hbidx]; omega))

/-- The same scanner executes below `L` when the packed reads and oracle calls do. -/
theorem scanDatabaseCode_execBounded {W L r n T : ℕ} {x : Data (9 + r)}
    (oracle : Code Basis.standard r) (indexReg resultReg : Fin r)
    (db : Bits n) (f : Fin n → F2) (I : Data r → Prop) (keep : ℕ → Prop)
    (hW : 0 < W) (hn : Fits W n) (hlen : x.regs (scanDatabaseReg r 1) = n)
    (haddr : ∀ i : Fin n, Fits W (x.regs (scanDatabaseReg r 0) + i.val / W))
    (hbelow : ∀ i : Fin n, x.regs (scanDatabaseReg r 0) + i.val / W < L)
    (hdb : Block.HoldsList (x.regs (scanDatabaseReg r 0)) (pack W db) x.mem)
    (hkeep : ∀ j < (pack W db).length, keep (x.regs (scanDatabaseReg r 0) + j))
    (hI : I (x.comap (scanOracleBank r)))
    (horacle : DatabaseScanOracleBounded (W := W) (L := L) (T := T)
      oracle indexReg resultReg db f I keep) :
    ∃ y, ExecBounded W L (scanDatabaseCode oracle indexReg resultReg) x y (n * (T + 14) + 5) ∧
      y.regs (scanDatabaseReg r 2) = (∑ i : Fin n, if db i = 1 then f i else 0).val ∧
      y.regs (scanDatabaseReg r 0) = x.regs (scanDatabaseReg r 0) ∧
      y.regs (scanDatabaseReg r 1) = n ∧ I (y.comap (scanOracleBank r)) ∧
      ∀ addr, keep addr → y.mem addr = x.mem addr := by
  have horacle' : DatabaseScanOracle (W := W) (T := T) oracle indexReg resultReg db f I keep := by
    intro i hi a ha
    obtain ⟨b, hb, hbout, hbI, hbmem⟩ := horacle i hi a ha
    exact ⟨b, hb.toExecWithin, hbout, hbI, hbmem⟩
  obtain ⟨y, ⟨steps, hsteps, he⟩, hpost⟩ :=
    scanDatabaseCode_execWithin oracle indexReg resultReg db f I keep hW hn hlen
      haddr hdb hkeep hI horacle'
  refine ⟨y, ⟨steps, hsteps, ?_⟩, hpost⟩
  let a := ((x.set (scanDatabaseReg r 2) 0).set (scanDatabaseReg r 3) 0).set (scanDatabaseReg r 4) 1
  have hinj := scanDatabaseReg_injective r
  have haidx : a.regs (scanDatabaseReg r 3) = 0 := by wram_simp [a, hinj]
  have ha : DatabaseScanInvariant (x.regs (scanDatabaseReg r 0)) db f I keep x.mem
      (a.regs (scanDatabaseReg r 3)) a := by
    rw [haidx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [a, hinj]
    · wram_simp [a, hinj, hlen]
    · wram_simp [a]
    · wram_simp [a, hinj, scanChecksum, range_zero, sum_empty, ZMod.val_zero]
    · dsimp only [a]
      rw [scan_local_update_oracle_view, scan_local_update_oracle_view, scan_local_update_oracle_view]
      exact hI
    · exact fun _ _ => rfl
  have h0 : Exec (B := Basis.standard) W (.op (.const (scanDatabaseReg r 2) 0)) x
      (x.set (scanDatabaseReg r 2) 0) 1 := Exec.const (fits_zero W)
  have h1 : Exec (B := Basis.standard) W (.op (.const (scanDatabaseReg r 3) 0))
      (x.set (scanDatabaseReg r 2) 0) ((x.set (scanDatabaseReg r 2) 0).set (scanDatabaseReg r 3) 0) 1 :=
    Exec.const (fits_zero W)
  have h2 : Exec (B := Basis.standard) W (.op (.const (scanDatabaseReg r 4) 1))
      ((x.set (scanDatabaseReg r 2) 0).set (scanDatabaseReg r 3) 0) a 1 := Exec.const (fits_one hW.ne')
  cases he with
  | seq he0 heTail =>
    cases heTail with
    | seq he1 heTail =>
      cases heTail with
      | seq he2 heLoop =>
        obtain ⟨rfl, _⟩ := (he0.seq (he1.seq he2)).unique (h0.seq (h1.seq h2))
        exact .seq (.of_exec_regOnly trivial he0) (.seq (.of_exec_regOnly trivial he1)
          (.seq (.of_exec_regOnly trivial he2)
            (scanDatabaseLoop_address_bound hW hn haddr hbelow hdb hkeep horacle ha heLoop)))

end DesignPIR.Lib.TreeServers
