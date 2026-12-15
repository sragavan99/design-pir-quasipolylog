import DesignPIR.Lib.RTreeTime.OnlineMemory
import DesignPIR.Lib.TreeServers.BoundedContributions

/-! Fold the answer over the common input while the leaf routines use their original addresses. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeServers TwoServers

/-- The part of the common input that occupies the gap in the leaf's address space. -/
def HoldsOnlineGap {r : ℕ} (start gap : ℕ) (input : List ℕ) (x : Data (r + 3)) : Prop :=
  ∀ a, start ≤ a → a < start + gap → x.mem a = (Data.init input : Data (r + 3)).mem a

/-- An online callback emits the next scalar, preserving both views of the input and the
logical packed answer. -/
def CommonStoredCallback {r : ℕ} (W L start gap len base count time : ℕ)
    (bank : Fin 64 → Fin r) (value : ℕ → Contribution len) (I : Data r → Prop)
    (input : List ℕ) (emit : Code Basis.standard (r + 3)) : Prop :=
  ∀ (i : ℕ) (x : Data r) (y : Data (r + 3)), i < count →
    ContributionRegs i count base (x.comap bank) → I x →
    Block.HoldsList base (pack W (contributionPrefix value i)) x.mem →
    MemoryGapMatches start gap L x y → HoldsOnlineGap start gap input y →
    ∃ u v, ExecBounded W (L + gap) emit y v time ∧ MemoryGapMatches start gap L u v ∧
      HoldsOnlineGap start gap input v ∧ ContributionRegs i count base (u.comap bank) ∧ I u ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) u.mem ∧
      u.regs (bank 3) = (value i).1.val ∧ u.regs (bank 4) = (value i).2.val

/-- The scalar callback accesses the shared packed input directly. The answer update uses the
translated address because the answer is beyond the last word of that input. -/
def commonStoredFoldCode {r : ℕ} (bank : Fin 64 → Fin r) (emit : Code Basis.standard (r + 3)) :
    Code Basis.standard (r + 3) :=
  .loop (.lt ((bank 0).castAdd 3) ((bank 1).castAdd 3))
    (.seq emit (codeWithMemoryGap (foldUpdateCode.rename bank)))

/-- The relocated loop carries the original packed accumulator invariant. -/
theorem common_stored_fold_execBounded {r W L start gap len base count time : ℕ}
    (bank : Fin 64 → Fin r) (hBank : bank.Injective)
    (value : ℕ → Contribution len) (I : Data r → Prop) (input : List ℕ)
    (emit : Code Basis.standard (r + 3))
    (hW : 0 < W) (hCount : Fits W count) (hLen : Fits W len)
    (hFit : Fits W (L + gap)) (hBelow : base + packedWordCount W len ≤ L)
    (hStable : ∀ x u, I x → (∀ a : Fin 64, 10 ≤ a.val → u.regs (bank a) = x.regs (bank a)) →
      (∀ a, (∀ j, bank j ≠ a) → u.regs a = x.regs a) →
      ∀ (j : Fin len) (b : F2), u.mem = xorPackedBit W base j.val b.val x.mem → I u)
    (hEmit : CommonStoredCallback W L start gap len base count time bank value I input emit)
    {x : Data r} {y : Data (r + 3)}
    (hx : ContributionRegs 0 count base (x.comap bank)) (hI : I x)
    (hPack : Block.HoldsList base (pack W (contributionPrefix value 0)) x.mem)
    (hMatch : MemoryGapMatches start gap L x y) (hGap : HoldsOnlineGap start gap input y) :
    ∃ u v, ExecBounded W (L + gap) (commonStoredFoldCode bank emit) y v (count * (time + 38) + 2) ∧
      MemoryGapMatches start gap L u v ∧ HoldsOnlineGap start gap input v ∧ I u ∧
      Block.HoldsList base (pack W (contributionPrefix value count)) u.mem := by
  let haddr : Fits W (base + packedWordCount W len) := hFit.of_le (hBelow.trans (Nat.le_add_right ..))
  let bank' := fun j => (bank j).castAdd 3
  let P (i : ℕ) (z : Data (r + 3)) := ∃ s, MemoryGapMatches start gap L s z ∧
    HoldsOnlineGap start gap input z ∧ ContributionRegs i count base (s.comap bank) ∧ I s ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) s.mem
  have hLimit (z : Data (r + 3)) : P (z.regs (bank' 0)) z → z.regs (bank' 1) = count := by
    rintro ⟨s, hs, _, hsRegs, _, _⟩
    exact (hs.regs (bank 1)).trans hsRegs.limit_eq
  have hBody (z : Data (r + 3)) (hz : P (z.regs (bank' 0)) z) (hi : z.regs (bank' 0) < count) :
      ∃ z', ExecBounded W (L + gap) (.seq emit (codeWithMemoryGap (foldUpdateCode.rename bank)))
        z z' (time + 36) ∧ P (z.regs (bank' 0) + 1) z' ∧ z'.regs (bank' 0) = z.regs (bank' 0) + 1 := by
    obtain ⟨s, hs, hsGap, hsRegs, hsI, hsPack⟩ := hz
    obtain ⟨a, b, hb, hbMatch, hbGap, haRegs, haI, haPack, haCoord, haBit⟩ :=
      hEmit _ s z hi hsRegs hsI hsPack hs hsGap
    obtain ⟨u, hu, ⟨huRegs, huPack, huMem, huFrame⟩, huKeep⟩ := TreeMain.execBounded_rename_post hBank
      (foldUpdate_execBounded value hW hCount hLen haddr hBelow hi haRegs haPack haCoord haBit)
    obtain ⟨v, hv, hvMatch, hvFrame⟩ := execBounded_memory_gap hu hFit.le hbMatch
    have hvGap : HoldsOnlineGap start gap input v := fun a hlo hhi =>
      (hvFrame a (Or.inl ⟨hlo, hhi⟩)).trans (hbGap a hlo hhi)
    exact ⟨v, hb.seq hv, ⟨u, hvMatch, hvGap, huRegs, hStable a u haI huFrame huKeep _ _ huMem, huPack⟩,
      (hvMatch.regs (bank 0)).trans huRegs.index_eq⟩
  have hZero : y.regs (bank' 0) = 0 := (hMatch.regs (bank 0)).trans hx.index_eq
  have hStart : P (y.regs (bank' 0)) y := by
    rw [hZero]
    exact ⟨x, hMatch, hGap, hx, hI, hPack⟩
  obtain ⟨v, hv, ⟨u, huMatch, huGap, _, huI, huPack⟩, _⟩ := TreeMain.execBounded_loop_count
    (N := count) (index := bank' 0) (limit := bank' 1) P hLimit hBody
    (x := y) (hZero.symm ▸ Nat.zero_le count) hStart
  rw [hZero, Nat.sub_zero] at hv
  exact ⟨u, v, hv, huMatch, huGap, huI, huPack⟩

end DesignPIR.Lib.RTreeTime
