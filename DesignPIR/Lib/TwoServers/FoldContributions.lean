import DesignPIR.Lib.TwoServers.Accumulate
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! # Accumulate streamed binary contributions into a packed answer -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- The contribution from one scanned pair or one visited record. The coordinate is supplied
alongside the bit so the scan performs one update, independent of the answer length. -/
abbrev Contribution (alen : ℕ) := Fin alen × F2

/-- Answer after the first `k` contributions. -/
def contributionPrefix {alen : ℕ} (value : ℕ → Contribution alen) (k : ℕ) : Bits alen :=
  fun i => ∑ t ∈ Finset.range k, if i = (value t).1 then (value t).2 else 0

private theorem contributionPrefix_succ {alen : ℕ} (value : ℕ → Contribution alen) (i : ℕ) :
    contributionPrefix value (i + 1) = Function.update (contributionPrefix value i) (value i).1
      (contributionPrefix value i (value i).1 + (value i).2) := by
  funext c
  unfold contributionPrefix
  rw [Finset.sum_range_succ]
  by_cases h : c = (value i).1
  · subst c
    rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne h, ite_eq_right h, add_zero]

private def xorBank : Fin 7 → Fin 64 := ![2, 3, 4, 6, 7, 8, 9]

private def foldContributionsBody (emit : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq emit <|
    .seq (xorPackedBitCode.rename xorBank) (.op (Op.bin .add 0 0 5))

/-- A caller supplies one routine to produce the contribution for the current index. Register
0 is that index, 1 the end of the scan, 2 the answer's base address, and 5 holds the constant 1.
The supplied routine returns the answer coordinate in register 3 and the contribution in 4. -/
def foldContributionsCode (emit : Code Basis.standard 64) : Code Basis.standard 64 :=
  .loop (.lt 0 1) (foldContributionsBody emit)

/-- Register values that must be preserved across the callback in the contribution loop. -/
structure ContributionRegs (i N base : ℕ) (x : Data 64) : Prop where
  index_eq : x.regs 0 = i
  limit_eq : x.regs 1 = N
  base_eq : x.regs 2 = base
  increment_eq : x.regs 5 = 1

private theorem xorPackedBitCode_bank_exec {W len base : ℕ} {x : Data 64}
    {xs : Bits len} (hW : 0 < W) (haddress : Fits W (base + (pack W xs).length))
    (hindex : Fits W len) (hpack : Block.HoldsList base (pack W xs) x.mem)
    (hbase : x.regs 2 = base) (i : Fin len) (bit : F2)
    (hi : x.regs 3 = i.val) (hb : x.regs 4 = bit.val) :
    ∃ y, Exec W (xorPackedBitCode.rename xorBank) x y 8 ∧
      y.mem = xorPackedBit W base i.val bit.val x.mem ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = base ∧ y.regs 5 = x.regs 5 ∧
      ∀ i : Fin 64, 10 ≤ i.val → y.regs i = x.regs i := by
  have hf : Function.Injective xorBank := by decide
  have hdiv := RamKit.div_lt_pack_length hW xs i
  have haddr : Fits W (base + i.val / W) := haddress.of_le (by omega)
  have hm : Fits W (x.mem (base + i.val / W)) := by
    rw [hpack.get (i.val / W) hdiv]
    exact RamKit.pack_fits xs (List.getElem_mem hdiv)
  have he := xorPackedBitCode_exec (x := x.comap xorBank) hW
    (show Fits W ((x.comap xorBank).regs 1) by
      change Fits W (x.regs 3)
      rw [hi]
      exact hindex.of_le i.isLt.le)
    (show Fits W ((x.comap xorBank).regs 0 + (x.comap xorBank).regs 1 / W) by
      change Fits W (x.regs 2 + x.regs 3 / W)
      rwa [hbase, hi])
    (show Fits W ((x.comap xorBank).mem ((x.comap xorBank).regs 0 + (x.comap xorBank).regs 1 / W)) by
      change Fits W (x.mem (x.regs 2 + x.regs 3 / W))
      rwa [hbase, hi])
    (show (x.comap xorBank).regs 2 < 2 by
      change x.regs 4 < 2
      rw [hb]
      exact ZMod.val_lt _)
  obtain ⟨y, hrun, ⟨hmem, hreg, _⟩, hframe⟩ := Exec.rename_post hf he
  change y.mem = xorPackedBit W (x.regs 2) (x.regs 3) (x.regs 4) x.mem at hmem
  change y.regs 2 = x.regs 2 at hreg
  refine ⟨y, hrun, by rwa [hbase, hi, hb] at hmem,
    hframe _ (by decide), hframe _ (by decide), hreg.trans hbase, hframe _ (by decide), ?_⟩
  intro i hi
  apply hframe
  intro j hj
  have hj' : (xorBank j).val < 10 := by fin_cases j <;> decide
  rw [hj] at hj'
  omega

/-- A verified contribution oracle can be streamed into the packed answer. Its correctness
premise may mention immutable query, table or original database data through `I`. The only
writes made by the loop itself are the addressed answer-word XOR operations. -/
theorem foldContributionsCode_execWithin {W len base N T : ℕ} {x : Data 64}
    (value : ℕ → Contribution len) (emit : Code Basis.standard 64) (I : Data 64 → Prop)
    (hW : 0 < W) (hcount : Fits W N) (hlen : Fits W len)
    (haddress : Fits W (base + RamKit.packedWordCount W len))
    (hstable : ∀ s t, I s → (∀ a : Fin 64, 10 ≤ a.val → t.regs a = s.regs a) →
      ∀ (i : Fin len) (b : F2), t.mem = xorPackedBit W base i.val b.val s.mem → I t)
    (hemit : ∀ (i : ℕ) (s : Data 64), i < N → ContributionRegs i N base s → I s →
      Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
      ∃ t, ExecWithin W emit s t T ∧ ContributionRegs i N base t ∧ I t ∧
       Block.HoldsList base (pack W (contributionPrefix value i)) t.mem ∧
       t.regs 3 = (value i).1.val ∧ t.regs 4 = (value i).2.val)
    (hx : ContributionRegs 0 N base x) (hI : I x)
    (hpack : Block.HoldsList base (pack W (contributionPrefix value 0)) x.mem) :
    ∃ y, ExecWithin W (foldContributionsCode emit) x y (N * (T + 11) + 2) ∧
      ContributionRegs N N base y ∧ I y ∧
      Block.HoldsList base (pack W (contributionPrefix value N)) y.mem := by
  let P (i : ℕ) (s : Data 64) := ContributionRegs i N base s ∧ I s ∧
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem
  have hbody : ∀ y, P (y.regs 0) y → y.regs 0 < N →
      ∃ z, ExecWithin W (foldContributionsBody emit) y z (T + 9) ∧ P (y.regs 0 + 1) z ∧
        z.regs 0 = y.regs 0 + 1 := by
    intro y ⟨hy, hI, hpack⟩ hi
    let i := y.regs 0
    obtain ⟨t, he, ht, htI, htPack, htCoord, htValue⟩ := hemit i y hi hy hI hpack
    have haddr : Fits W (base + (pack W (contributionPrefix value i)).length) := by
      rw [RamKit.length_pack hW]
      exact haddress
    obtain ⟨u, hxor, hmem, hidx, hlimit, hbase, hinc, hframe⟩ :=
      xorPackedBitCode_bank_exec hW haddr hlen htPack ht.base_eq (value i).1 (value i).2 htCoord htValue
    have hnext : BinOp.add.eval (u.regs 0) (u.regs 5) = i + 1 := by
      rw [hidx, ht.index_eq, hinc, ht.increment_eq]
      rfl
    have hfit : Fits W (BinOp.add.eval (u.regs 0) (u.regs 5)) := by
      rw [hnext]
      exact hcount.of_le (Nat.succ_le_of_lt hi)
    have hstep := (Exec.bin (d := 0) hfit).within
    let v := u.set 0 (i + 1)
    rw [hnext] at hstep
    have hv : ContributionRegs (i + 1) N base v :=
      ⟨by simp [v, Data.set], by simp [v, Data.set, hlimit, ht.limit_eq],
        by simp [v, Data.set, hbase], by simp [v, Data.set, hinc, ht.increment_eq]⟩
    refine ⟨v, he.seq (hxor.within.seq hstep), ⟨hv, ?_, ?_⟩, hv.index_eq⟩
    · apply hstable t v htI _ _ _ hmem
      intro a ha
      have hn : a ≠ 0 := by
        rintro rfl
        contradiction
      exact (by simpa [v, Data.set, hn] using hframe a ha)
    · change Block.HoldsList base (pack W (contributionPrefix value (i + 1))) u.mem
      rw [contributionPrefix_succ, hmem]
      exact holds_pack_xorPackedBit hW htPack (value i).1 (value i).2
  obtain ⟨y, hrun, hend, _⟩ := ExecWithin.loop_count (N := N) (index := 0) (limit := 1) P
    (fun _ h => h.1.limit_eq) hbody (x := x) (by rw [hx.index_eq]; exact Nat.zero_le _)
    (by rw [hx.index_eq]; exact ⟨hx, hI, hpack⟩)
  rw [hx.index_eq, Nat.sub_zero] at hrun
  exact ⟨y, hrun, hend⟩

end DesignPIR.Lib.TwoServers
