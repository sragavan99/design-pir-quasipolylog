import DesignPIR.Lib.TwoServers.ServerFold
import DesignPIR.Lib.TwoServers.Addresses
import DesignPIR.Lib.TreeServers.BoundedContributions

/-! # Address certificates for the direct two-server scan -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- A direct callback returns the same coordinate and bit as an ordinary contribution
and certifies all of its memory accesses below the common frontier. -/
def ServerContributionSpecBounded (fromDatabase : Bool) (W L n jStar T len : ℕ) (input : List ℕ)
    (value : ℕ → Contribution len) (emit : Code Basis.standard 64) : Prop :=
  let base := serverOutputHeader fromDatabase W n jStar + 1
  let N := scannedPairs (firstTreeStage n) jStar
  ∀ i (s : Data 64), i < N → ContributionRegs i N base s →
    ServerInputInvariant fromDatabase W n jStar input s →
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
      ∃ x, ExecBounded W L emit s x T ∧ ContributionRegs i N base x ∧
        ServerInputInvariant fromDatabase W n jStar input x ∧
        Block.HoldsList base (pack W (contributionPrefix value i)) x.mem ∧
        x.regs 3 = (value i).1.val ∧ x.regs 4 = (value i).2.val

/-- The direct server inherits the callback's address bound, provided the fixed input
header and packed answer also lie below it. -/
theorem serverFoldProgram_executesList_bounded
    {fromDatabase : Bool} {W L n jStar T len : ℕ} {input : List ℕ}
    (emit : Code Basis.standard 64) (value : ℕ → Contribution len)
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hx : (Data.init input : Data 64).mem 1 = n)
    (hinput : input.length + 1 = serverOutputHeader fromDatabase W n jStar)
    (hlen : len = TwoClient.answerLength (firstTreeStage n))
    (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (haddress : Fits W (4 + TwoClient.queryLength (firstTreeStage n) +
      payloadLength fromDatabase n jStar + TwoClient.answerLength (firstTreeStage n)))
    (hbelow : serverOutputHeader fromDatabase W n jStar + 1 + RamKit.packedWordCount W len ≤ L)
    (hemit : ServerContributionSpecBounded fromDatabase W L n jStar T len input value emit) :
    ∃ steps, ExecutesList W (serverFoldProgram fromDatabase jStar emit) (.init input)
        (pack W (contributionPrefix value (scannedPairs (firstTreeStage n) jStar))) steps ∧
      steps ≤ serverFoldSteps n jStar T ∧
      AddressesBelow W (serverFoldProgram fromDatabase jStar emit) input L := by
  let header := serverOutputHeader fromDatabase W n jStar
  let base := header + 1
  let N := scannedPairs (firstTreeStage n) jStar
  let words := RamKit.packedWordCount W len
  let I := ServerInputInvariant fromDatabase W n jStar input
  have habase : Fits W (base + words) := by
    apply haddress.of_le
    have hq := RamKit.packed_word_count_le hW (TwoClient.queryLength (firstTreeStage n))
    have hp := RamKit.packed_word_count_le hW (payloadLength fromDatabase n jStar)
    have ha := RamKit.packed_word_count_le hW len
    dsimp [base, header, words, serverOutputHeader, serverPayloadBase]
    omega
  have hstable : ∀ s x, I s → (∀ a : Fin 64, 10 ≤ a.val → x.regs a = s.regs a) →
      ∀ (i : Fin len) (b : F2), x.mem = xorPackedBit W base i.val b.val s.mem → I x := by
    intro s x hs hf i b hm
    refine ⟨hs.saved.of_frame hf, ?_⟩
    intro a ha
    rw [hm, xorPackedBit_outside_word, hs.readOnly a ha]
    exact (ha.trans_le ((Nat.le_succ header).trans (Nat.le_add_right (header + 1) _))).ne
  obtain ⟨s, hs, hr, hsaved, hmem⟩ := serverSetupCode_exec hW hn hj hJ hx hsize hscan haddress
  have hL : 1 < L := by
    have hh : 3 ≤ header := Nat.le_trans (Nat.le_add_right 3 _) (Nat.le_add_right _ _)
    change header + 1 + words ≤ L at hbelow
    omega
  have hsB := serverSetupCode_execBounded_of_execWithin hL hW hs
  have hinit : Block.HoldsList base (pack W (contributionPrefix value 0)) s.mem := by
    rw [hmem, show contributionPrefix value 0 = fun _ => 0 by funext i; simp [contributionPrefix]]
    exact holds_zero_after_input hinput.le
  have hI : I s := ⟨hsaved, fun a _ => congrFun hmem a⟩
  obtain ⟨t, ht, _, htI, hp⟩ := TreeServers.foldContributionsCode_execBounded value emit I hW
    (hscan.of_le (le_max_right _ _)) (haddress.of_le (by omega)) habase hbelow hstable hemit hr hI hinit
  let result := pack W (contributionPrefix value N)
  have hw : t.regs 19 = result.length := by
    rw [htI.saved.answerWords_eq, RamKit.length_pack hW, hlen]
  obtain ⟨y, hstore, hdr, hout⟩ := finishPackedOutput_exec htI.saved.header_eq hw hp
  have hfit : Fits W (y.regs 22 + result.length) := by
    rw [hdr, RamKit.length_pack hW]
    exact habase.of_le (by dsimp [base, words]; omega)
  have hb : (Op.store (B := Basis.standard) 22 19).BoundedAccess L t := by
    change t.regs 22 < L
    rw [htI.saved.header_eq]
    change header + 1 + words ≤ L at hbelow
    omega
  have hstoreB : ExecBoundedExact W L (.op (.store 22 19) : Code Basis.standard 64) t y 1 := by
    cases hstore with | op h => exact .op hb h
  obtain ⟨steps, hsteps, hex⟩ := hsB.seq (ht.seq hstoreB.within)
  have houtput : outputList y.mem (y.regs 22) = result := hdr ▸ hout
  have hrun := hex.toExec.executesList 22 (by rwa [houtput])
  rw [houtput] at hrun
  exact ⟨steps + 1, hrun, by dsimp [serverFoldSteps, N] at *; omega,
    addressesBelow_of_execBoundedExact hex 22⟩

end DesignPIR.Lib.TwoServers
