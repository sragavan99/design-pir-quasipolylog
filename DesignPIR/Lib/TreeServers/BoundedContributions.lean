import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TwoServers.FoldContributions

/-! Address bounds for the packed contribution fold. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TwoServers

private def xorBank : Fin 7 → Fin 64 := ![2, 3, 4, 6, 7, 8, 9]

/-- Add the callback bit to the packed answer and advance the contribution cursor. -/
def foldUpdateCode : Code Basis.standard 64 :=
  .seq (xorPackedBitCode.rename xorBank) (.op (Op.bin .add 0 0 5))

private def foldBody (emit : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq emit foldUpdateCode

private theorem foldContributionsCode_eq (emit : Code Basis.standard 64) :
    foldContributionsCode emit = .loop (.lt 0 1) (foldBody emit) := rfl

private theorem exec_width_result {W r steps : ℕ} {x y : Data r} {dst : Fin r}
    (he : Exec W (.op (.width dst)) x y steps) : y = x.set dst W := by
  cases he with
  | op h => exact Option.some.inj (h.symm.trans (Op.eval_width W dst x))

private theorem exec_bin_result {W r steps : ℕ} {x y : Data r} {op : BinOp} {dst i j : Fin r}
    (he : Exec W (.op (.bin op dst i j)) x y steps) :
    y = x.set dst (op.eval (x.regs i) (x.regs j)) := by
  cases he with
  | op h =>
    rw [Op.eval_bin] at h
    exact (Data.put_eq_some.mp h).2.symm

private theorem exec_op_bound {W L r steps : ℕ} {x y : Data r} {op : Op Basis.standard r}
    (he : Exec W (.op op) x y steps) (haddr : op.BoundedAccess L x) :
    ExecBoundedExact W L (.op op) x y steps := by
  cases he with
  | op h => exact .op haddr h

private theorem xorPackedBitCode_bound {W L steps : ℕ} {x y : Data 7}
    (he : Exec W xorPackedBitCode x y steps) (haddr : x.regs 0 + x.regs 1 / W < L) :
    ExecBoundedExact W L xorPackedBitCode x y steps := by
  unfold xorPackedBitCode at he ⊢
  cases he with
  | seq hwidth he =>
    cases he with
    | seq hdiv he =>
      cases he with
      | seq hmod he =>
        cases he with
        | seq hadd he =>
          cases he with
          | seq hload he =>
            cases he with
            | seq hshift he =>
              cases he with
              | seq hxor hstore =>
                refine .seq (.of_exec_regOnly trivial hwidth) <|
                  .seq (.of_exec_regOnly trivial hdiv) <|
                  .seq (.of_exec_regOnly trivial hmod) <|
                  .seq (.of_exec_regOnly trivial hadd) <|
                  .seq (exec_op_bound hload ?_) <|
                  .seq (.of_exec_regOnly trivial hshift) <|
                  .seq (.of_exec_regOnly trivial hxor) (exec_op_bound hstore ?_)
                · change Data.regs _ 4 < L
                  rw [exec_bin_result hadd, exec_bin_result hmod, exec_bin_result hdiv,
                    exec_width_result hwidth]
                  wram_simp [haddr]
                · change Data.regs _ 4 < L
                  rw [hxor.regs_eq (by decide), hshift.regs_eq (by decide),
                    hload.regs_eq (by decide), exec_bin_result hadd, exec_bin_result hmod,
                    exec_bin_result hdiv, exec_width_result hwidth]
                  wram_simp [haddr]

private theorem xorPackedBitCode_bank_execBounded {W L len base : ℕ} {x : Data 64}
    {xs : Bits len} (hW : 0 < W) (haddress : Fits W (base + RamKit.packedWordCount W len))
    (hbelow : base + RamKit.packedWordCount W len ≤ L)
    (hindex : Fits W len) (hpack : Block.HoldsList base (pack W xs) x.mem)
    (hbase : x.regs 2 = base) (i : Fin len) (bit : F2)
    (hi : x.regs 3 = i.val) (hb : x.regs 4 = bit.val) :
    ∃ y, ExecBounded W L (xorPackedBitCode.rename xorBank) x y 8 ∧
      y.mem = xorPackedBit W base i.val bit.val x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = base ∧ y.regs 5 = x.regs 5 ∧
      ∀ j : Fin 64, 10 ≤ j.val → y.regs j = x.regs j := by
  have hdivPack := RamKit.div_lt_pack_length hW xs i
  have hdiv : i.val / W < RamKit.packedWordCount W len := by
    simpa only [RamKit.length_pack hW] using hdivPack
  have haddrEq : (x.comap xorBank).regs 0 + (x.comap xorBank).regs 1 / W =
      base + i.val / W := by
    change x.regs 2 + x.regs 3 / W = _
    rw [hbase, hi]
  have hindexFit : Fits W ((x.comap xorBank).regs 1) := by
    change Fits W (x.regs 3)
    rw [hi]
    exact hindex.of_le i.isLt.le
  have haddrFit : Fits W ((x.comap xorBank).regs 0 + (x.comap xorBank).regs 1 / W) := by
    rw [haddrEq]
    exact haddress.of_le (by omega)
  have hmemFit : Fits W ((x.comap xorBank).mem
      ((x.comap xorBank).regs 0 + (x.comap xorBank).regs 1 / W)) := by
    rw [haddrEq]
    change Fits W (x.mem (base + i.val / W))
    rw [hpack.get _ hdivPack]
    exact RamKit.pack_fits xs (List.getElem_mem hdivPack)
  have hbit : (x.comap xorBank).regs 2 < 2 := by
    change x.regs 4 < 2
    rw [hb]
    exact ZMod.val_lt _
  obtain ⟨y, hy, hyPost⟩ := xorPackedBitCode_exec hW hindexFit haddrFit hmemFit hbit
  have hyBound : ExecBoundedExact W L xorPackedBitCode (x.comap xorBank) y 8 :=
    xorPackedBitCode_bound hy (by rw [haddrEq]; omega)
  let Q (z : Data 7) :=
    z.mem = xorPackedBit W (x.regs 2) (x.regs 3) (x.regs 4) x.mem ∧ z.regs 0 = x.regs 2
  obtain ⟨z, hz, ⟨hmem, hbase'⟩, hframe⟩ :=
    TreeMain.execBoundedExact_rename_post (x := x) (Q := Q)
      (show Function.Injective xorBank by decide) ⟨y, hyBound, hyPost.1, hyPost.2.1⟩
  change z.mem = xorPackedBit W (x.regs 2) (x.regs 3) (x.regs 4) x.mem at hmem
  change z.regs 2 = x.regs 2 at hbase'
  refine ⟨z, hz.within, by rwa [hbase, hi, hb] at hmem,
    hframe 0 (by decide), hframe 1 (by decide), hbase'.trans hbase, hframe 5 (by decide), ?_⟩
  intro j hj
  apply hframe
  intro k hk
  have hsmall : (xorBank k).val < 10 := by fin_cases k <;> decide
  rw [hk] at hsmall
  omega

private theorem contributionPrefix_succ {len : ℕ} (value : ℕ → Contribution len) (i : ℕ) :
    contributionPrefix value (i + 1) = Function.update (contributionPrefix value i) (value i).1
      (contributionPrefix value i (value i).1 + (value i).2) := by
  funext coord
  by_cases h : coord = (value i).1
  · subst coord
    simp [contributionPrefix, Finset.sum_range_succ]
  · simp only [Function.update_of_ne h, contributionPrefix, Finset.sum_range_succ, ite_eq_right h,
      add_zero]

/-- The accumulator update preserves packed padding and all words outside the answer. -/
theorem foldUpdate_execBounded {W L len base N i : ℕ} {x : Data 64}
    (value : ℕ → Contribution len)
    (hW : 0 < W) (hcount : Fits W N) (hlen : Fits W len)
    (haddress : Fits W (base + RamKit.packedWordCount W len))
    (hbelow : base + RamKit.packedWordCount W len ≤ L)
    (hi : i < N) (hx : ContributionRegs i N base x)
    (hpack : Block.HoldsList base (pack W (contributionPrefix value i)) x.mem)
    (hcoord : x.regs 3 = (value i).1.val) (hvalue : x.regs 4 = (value i).2.val) :
    ∃ y, ExecBounded W L foldUpdateCode x y 9 ∧ ContributionRegs (i + 1) N base y ∧
      Block.HoldsList base (pack W (contributionPrefix value (i + 1))) y.mem ∧
      y.mem = xorPackedBit W base (value i).1.val (value i).2.val x.mem ∧
      ∀ a : Fin 64, 10 ≤ a.val → y.regs a = x.regs a := by
  obtain ⟨u, hxor, hmem, hidx, hlimit, hbase, hinc, hframe⟩ :=
    xorPackedBitCode_bank_execBounded hW haddress hbelow hlen hpack hx.base_eq
      (value i).1 (value i).2 hcoord hvalue
  have hnext : BinOp.add.eval (u.regs 0) (u.regs 5) = i + 1 := by
    rw [hidx, hx.index_eq, hinc, hx.increment_eq]
    rfl
  have hfit : Fits W (BinOp.add.eval (u.regs 0) (u.regs 5)) :=
    hnext.symm ▸ hcount.of_le (Nat.succ_le_of_lt hi)
  have hstep := ExecBounded.bin (L := L) (d := 0) hfit
  let v := u.set 0 (i + 1)
  rw [hnext] at hstep
  have hv : ContributionRegs (i + 1) N base v :=
    ⟨by simp [v, Data.set], by simp [v, Data.set, hlimit, hx.limit_eq],
      by simp [v, Data.set, hbase], by simp [v, Data.set, hinc, hx.increment_eq]⟩
  refine ⟨v, hxor.seq hstep, hv, ?_, hmem, ?_⟩
  · change Block.HoldsList base (pack W (contributionPrefix value (i + 1))) u.mem
    rw [contributionPrefix_succ, hmem]
    exact holds_pack_xorPackedBit hW hpack (value i).1 (value i).2
  · intro a ha
    have hne : a ≠ 0 := by rintro rfl; contradiction
    exact (Data.set_regs_of_ne hne _).trans (hframe a ha)

/-- Run the contribution fold below `L`. Each part of the answer is read and written at the
word address given by its packed coordinate, and the emitter runs below the same frontier. -/
theorem foldContributionsCode_execBounded {W L len base N T : ℕ} {x : Data 64}
    (value : ℕ → Contribution len) (emit : Code Basis.standard 64) (I : Data 64 → Prop)
    (hW : 0 < W) (hcount : Fits W N) (hlen : Fits W len)
    (haddress : Fits W (base + RamKit.packedWordCount W len))
    (hbelow : base + RamKit.packedWordCount W len ≤ L)
    (hstable : ∀ s t, I s → (∀ a : Fin 64, 10 ≤ a.val → t.regs a = s.regs a) →
      ∀ (i : Fin len) (b : F2), t.mem = xorPackedBit W base i.val b.val s.mem → I t)
    (hemit : ∀ (i : ℕ) (s : Data 64), i < N → ContributionRegs i N base s → I s →
      Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
      ∃ t, ExecBounded W L emit s t T ∧ ContributionRegs i N base t ∧ I t ∧
        Block.HoldsList base (pack W (contributionPrefix value i)) t.mem ∧
        t.regs 3 = (value i).1.val ∧ t.regs 4 = (value i).2.val)
    (hx : ContributionRegs 0 N base x) (hI : I x)
    (hpack : Block.HoldsList base (pack W (contributionPrefix value 0)) x.mem) :
    ∃ y, ExecBounded W L (foldContributionsCode emit) x y (N * (T + 11) + 2) ∧
      ContributionRegs N N base y ∧ I y ∧
      Block.HoldsList base (pack W (contributionPrefix value N)) y.mem := by
  let P (i : ℕ) (s : Data 64) := ContributionRegs i N base s ∧ I s ∧
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem
  have hbody : ∀ y, P (y.regs 0) y → y.regs 0 < N →
      ∃ z, ExecBounded W L (foldBody emit) y z (T + 9) ∧ P (y.regs 0 + 1) z ∧
        z.regs 0 = y.regs 0 + 1 := by
    intro y ⟨hy, hyI, hyPack⟩ hi
    let i := y.regs 0
    obtain ⟨t, he, ht, htI, htPack, htCoord, htValue⟩ := hemit i y hi hy hyI hyPack
    obtain ⟨u, hu, huRegs, huPack, hmem, hframe⟩ :=
      foldUpdate_execBounded value hW hcount hlen haddress hbelow hi ht htPack htCoord htValue
    exact ⟨u, he.seq hu, ⟨huRegs, hstable t u htI hframe _ _ hmem, huPack⟩, huRegs.index_eq⟩
  obtain ⟨y, hrun, hend, _⟩ := TreeMain.execBounded_loop_count (N := N) (index := 0) (limit := 1) P
    (fun _ h => h.1.limit_eq) hbody (x := x) (by rw [hx.index_eq]; exact Nat.zero_le _)
    (by rw [hx.index_eq]; exact ⟨hx, hI, hpack⟩)
  rw [hx.index_eq, Nat.sub_zero] at hrun
  rw [foldContributionsCode_eq]
  exact ⟨y, hrun, hend⟩

/-- Run the same packed fold inside a caller-selected register bank. The scalar callback
may use registers outside the bank for its own workspace. -/
def foldContributionsCodeInBank {r : ℕ} (bank : Fin 64 → Fin r) (emit : Code Basis.standard r) :
    Code Basis.standard r :=
  .loop (.lt (bank 0) (bank 1)) (.seq emit (foldUpdateCode.rename bank))

/-- Bounded scalar callbacks compose with the packed fold and may maintain an invariant
over the complete caller state, including registers outside the fold's bank. -/
theorem fold_contributions_in_bank_execBounded {W L len base N T r : ℕ} {x : Data r}
    (bank : Fin 64 → Fin r) (hbank : bank.Injective)
    (value : ℕ → Contribution len) (emit : Code Basis.standard r) (I : Data r → Prop)
    (hW : 0 < W) (hcount : Fits W N) (hlen : Fits W len)
    (haddress : Fits W (base + RamKit.packedWordCount W len))
    (hbelow : base + RamKit.packedWordCount W len ≤ L)
    (hstable : ∀ s t, I s → (∀ a : Fin 64, 10 ≤ a.val → t.regs (bank a) = s.regs (bank a)) →
      (∀ a, (∀ j, bank j ≠ a) → t.regs a = s.regs a) →
      ∀ (i : Fin len) (b : F2), t.mem = xorPackedBit W base i.val b.val s.mem → I t)
    (hemit : ∀ (i : ℕ) (s : Data r), i < N → ContributionRegs i N base (s.comap bank) → I s →
      Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
      ∃ t, ExecBounded W L emit s t T ∧ ContributionRegs i N base (t.comap bank) ∧ I t ∧
        Block.HoldsList base (pack W (contributionPrefix value i)) t.mem ∧
        t.regs (bank 3) = (value i).1.val ∧ t.regs (bank 4) = (value i).2.val)
    (hx : ContributionRegs 0 N base (x.comap bank)) (hI : I x)
    (hpack : Block.HoldsList base (pack W (contributionPrefix value 0)) x.mem) :
    ∃ y, ExecBounded W L (foldContributionsCodeInBank bank emit) x y (N * (T + 11) + 2) ∧
      ContributionRegs N N base (y.comap bank) ∧ I y ∧
      Block.HoldsList base (pack W (contributionPrefix value N)) y.mem := by
  let P (i : ℕ) (s : Data r) := ContributionRegs i N base (s.comap bank) ∧ I s ∧
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem
  have hbody (y : Data r) (hy : P (y.regs (bank 0)) y) (hi : y.regs (bank 0) < N) :
      ∃ z, ExecBounded W L (.seq emit (foldUpdateCode.rename bank)) y z (T + 9) ∧
        P (y.regs (bank 0) + 1) z ∧ z.regs (bank 0) = y.regs (bank 0) + 1 := by
    let i := y.regs (bank 0)
    obtain ⟨hyRegs, hyI, hyPack⟩ := hy
    obtain ⟨t, he, ht, htI, htPack, htCoord, htValue⟩ := hemit i y hi hyRegs hyI hyPack
    obtain ⟨u, hu, ⟨huRegs, huPack, hmem, hframe⟩, houtside⟩ :=
      TreeMain.execBounded_rename_post hbank
        (foldUpdate_execBounded value hW hcount hlen haddress hbelow hi ht htPack htCoord htValue)
    exact ⟨u, he.seq hu, ⟨huRegs, hstable t u htI hframe houtside _ _ hmem, huPack⟩, huRegs.index_eq⟩
  obtain ⟨y, he, hy, _⟩ := TreeMain.execBounded_loop_count
    (N := N) (index := bank 0) (limit := bank 1) P (fun _ h => h.1.limit_eq) hbody
    (x := x) (by change (x.comap bank).regs 0 ≤ N; rw [hx.index_eq]; exact Nat.zero_le _)
    (by change P ((x.comap bank).regs 0) x; rw [hx.index_eq]; exact ⟨hx, hI, hpack⟩)
  have hz : x.regs (bank 0) = 0 := hx.index_eq
  rw [hz, Nat.sub_zero] at he
  exact ⟨y, he, hy⟩


end DesignPIR.Lib.TreeServers
