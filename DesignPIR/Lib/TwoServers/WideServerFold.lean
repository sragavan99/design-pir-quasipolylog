import DesignPIR.Lib.TwoServers.BoundedServerFold

/-! # Run a two-server contribution callback with extra working registers -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- Extra callback registers leave the existing contribution and server metadata in
the caller's chosen 64-slot bank. -/
def WideServerContributionSpecBounded {r : ℕ} (bank : Fin 64 → Fin r)
    (fromDatabase : Bool) (W L n jStar time len : ℕ) (input : List ℕ)
    (value : ℕ → Contribution len) (emit : Code Basis.standard r) : Prop :=
  let base := serverOutputHeader fromDatabase W n jStar + 1
  let N := scannedPairs (firstTreeStage n) jStar
  ∀ i (s : Data r), i < N → ContributionRegs i N base (s.comap bank) →
    ServerInputInvariant fromDatabase W n jStar input (s.comap bank) →
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
    ∃ x, ExecBounded W L emit s x time ∧ ContributionRegs i N base (x.comap bank) ∧
      ServerInputInvariant fromDatabase W n jStar input (x.comap bank) ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) x.mem ∧
      x.regs (bank 3) = (value i).1.val ∧ x.regs (bank 4) = (value i).2.val

/-- Initialize and finalize with the established server layout. Only the callback
uses the extra registers. -/
def wideServerFoldCode {r : ℕ} (bank : Fin 64 → Fin r)
    (fromDatabase : Bool) (jStar : ℕ) (emit : Code Basis.standard r) : Code Basis.standard r :=
  .seq ((serverSetupCode fromDatabase jStar).rename bank) <|
    .seq (.loop (.lt (bank 0) (bank 1)) (.seq emit (TreeServers.foldUpdateCode.rename bank)))
      (.op (.store (bank 22) (bank 19)))

def wideServerFoldProgram {r : ℕ} (bank : Fin 64 → Fin r)
    (fromDatabase : Bool) (jStar : ℕ) (emit : Code Basis.standard r) : Program Basis.standard r :=
  (wideServerFoldCode bank fromDatabase jStar emit).program (bank 22)

set_option maxHeartbeats 900000 in
/-- The checked packed accumulation and final list output apply to any wider callback.
The whole program retains the same strict frontier and logical pair count. -/
theorem wideServerFoldProgram_executesList_bounded
    {r : ℕ} (bank : Fin 64 → Fin r) (hbank : Function.Injective bank)
    {fromDatabase : Bool} {W L n jStar time len : ℕ} {input : List ℕ}
    (emit : Code Basis.standard r) (value : ℕ → Contribution len)
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hx : (Data.init input : Data r).mem 1 = n)
    (hinput : input.length + 1 = serverOutputHeader fromDatabase W n jStar)
    (hlen : len = TwoClient.answerLength (firstTreeStage n))
    (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (haddress : Fits W (4 + TwoClient.queryLength (firstTreeStage n) +
      payloadLength fromDatabase n jStar + TwoClient.answerLength (firstTreeStage n)))
    (hbelow : serverOutputHeader fromDatabase W n jStar + 1 + RamKit.packedWordCount W len ≤ L)
    (hemit : WideServerContributionSpecBounded bank fromDatabase W L n jStar time len input value emit) :
    ∃ steps, ExecutesList W (wideServerFoldProgram bank fromDatabase jStar emit) (.init input)
        (pack W (contributionPrefix value (scannedPairs (firstTreeStage n) jStar))) steps ∧
      steps ≤ serverFoldSteps n jStar time ∧
      AddressesBelow W (wideServerFoldProgram bank fromDatabase jStar emit) input L := by
  let header := serverOutputHeader fromDatabase W n jStar
  let base := header + 1
  let N := scannedPairs (firstTreeStage n) jStar
  let words := RamKit.packedWordCount W len
  let init : Data r := Data.init input
  let I (s : Data r) := ServerInputInvariant fromDatabase W n jStar input (s.comap bank)
  let P (i : ℕ) (s : Data r) := ContributionRegs i N base (s.comap bank) ∧ I s ∧
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem
  have habase : Fits W (base + words) := by
    apply haddress.of_le
    have hq := RamKit.packed_word_count_le hW (TwoClient.queryLength (firstTreeStage n))
    have hp := RamKit.packed_word_count_le hW (payloadLength fromDatabase n jStar)
    have ha := RamKit.packed_word_count_le hW len
    dsimp [base, header, words, serverOutputHeader, serverPayloadBase]
    omega
  have hL : 1 < L := by
    have hh : 3 ≤ header := Nat.le_trans (Nat.le_add_right 3 _) (Nat.le_add_right _ _)
    change base + words ≤ L at hbelow
    dsimp only [base] at hbelow
    omega
  have hinit : ∃ s, ExecBounded W L ((serverSetupCode fromDatabase jStar).rename bank) init s
      (serverSetupSteps n jStar) ∧ P 0 s := by
    obtain ⟨a, ha, haRegs, haSaved, haMem⟩ := serverSetupCode_exec hW hn hj hJ
      (show (Data.init input : Data 64).mem 1 = n from hx) hsize hscan haddress
    obtain ⟨s, hs, ⟨hsRegs, hsSave, hsMem⟩, _⟩ := TreeMain.execBounded_rename_post
      (x := init) hbank (Q := fun z => ContributionRegs 0 N base z ∧
        ServerRegisters fromDatabase W n jStar z ∧ z.mem = init.mem)
      ⟨a, serverSetupCode_execBounded_of_execWithin hL hW ha, haRegs, haSaved, haMem⟩
    refine ⟨s, hs, hsRegs, ⟨hsSave, fun a _ => congrFun hsMem a⟩, ?_⟩
    have hmem : s.mem = init.mem := hsMem
    rw [hmem, show contributionPrefix value 0 = fun _ => 0 by funext i; simp [contributionPrefix]]
    exact holds_zero_after_input hinput.le
  obtain ⟨s, hs, hsP⟩ := hinit
  let body := Code.seq emit (TreeServers.foldUpdateCode.rename bank)
  have hCount := hscan.of_le (le_max_right _ _)
  have hLen : Fits W len := haddress.of_le (by omega)
  have hbody (a : Data r) (ha : P (a.regs (bank 0)) a) (hi : a.regs (bank 0) < N) :
      ∃ z, ExecBounded W L body a z (time + 9) ∧ P (a.regs (bank 0) + 1) z ∧
        z.regs (bank 0) = a.regs (bank 0) + 1 := by
    let i := a.regs (bank 0)
    obtain ⟨x, he, hx, hxI, hxp, hCoord, hValue⟩ := hemit i a hi ha.1 ha.2.1 ha.2.2
    obtain ⟨z, hz, ⟨hzRegs, hzp, hzm, hzMeta⟩, _⟩ := TreeMain.execBounded_rename_post (x := x) hbank
      (TreeServers.foldUpdate_execBounded value hW hCount hLen habase hbelow hi hx hxp hCoord hValue)
    refine ⟨z, he.seq hz, ⟨hzRegs, ?_, hzp⟩, hzRegs.index_eq⟩
    have hzSaved : ServerRegisters fromDatabase W n jStar (z.comap bank) := hxI.saved.of_frame hzMeta
    refine ⟨hzSaved, ?_⟩
    intro a ha
    change z.mem a = (Data.init input : Data 64).mem a
    have hm : z.mem = xorPackedBit W base (value i).1.val (value i).2.val x.mem := hzm
    rw [hm, xorPackedBit_outside_word]
    · exact hxI.readOnly a ha
    · exact (ha.trans_le ((Nat.le_succ header).trans (Nat.le_add_right base _))).ne
  have hsIdx : s.regs (bank 0) = 0 := hsP.1.index_eq
  obtain ⟨t, ht, htP, _⟩ := TreeMain.execBounded_loop_count (N := N) (index := bank 0) (limit := bank 1)
    (body := body) P (fun _ hp => hp.1.limit_eq) hbody (x := s) (hsIdx ▸ Nat.zero_le N)
    (hsIdx.symm ▸ hsP)
  rw [hsIdx, Nat.sub_zero] at ht
  let result := pack W (contributionPrefix value N)
  have hw : t.regs (bank 19) = result.length := by
    change (t.comap bank).regs 19 = (pack W (contributionPrefix value N)).length
    rw [htP.2.1.saved.answerWords_eq, RamKit.length_pack hW, hlen]
  have hstoreAddr : (Op.store (B := Basis.standard) (bank 22) (bank 19)).BoundedAccess L t := by
    change t.regs (bank 22) < L
    have heq : t.regs (bank 22) = header := htP.2.1.saved.header_eq
    rw [heq]
    change header + 1 + words ≤ L at hbelow
    omega
  let y := t.write (t.regs (bank 22)) (t.regs (bank 19))
  have hStore : ExecBounded W L (.op (.store (bank 22) (bank 19)) : Code Basis.standard r) t y 1 :=
    ExecBounded.store hstoreAddr
  have hdr : y.regs (bank 22) = header := htP.2.1.saved.header_eq
  have hout : outputList y.mem header = result := by
    apply outputList_eq_iff.mpr
    constructor
    · change Function.update t.mem (t.regs (bank 22)) (t.regs (bank 19)) header = _
      have hreg : t.regs (bank 22) = header := hdr
      rw [hreg, Function.update_self, hw]
    · intro i
      change Function.update t.mem (t.regs (bank 22)) (t.regs (bank 19)) (header + 1 + i.val) = _
      have hreg : t.regs (bank 22) = header := hdr
      rw [hreg, Function.update_of_ne (by omega : header + 1 + i.val ≠ header)]
      exact htP.2.2 i
  have hfit : Fits W (y.regs (bank 22) + result.length) := by
    rw [hdr, RamKit.length_pack hW]
    exact habase.of_le (by dsimp [base, words]; omega)
  obtain ⟨steps, hsteps, hex⟩ := hs.seq (ht.seq hStore)
  have hOut : outputList y.mem (y.regs (bank 22)) = result := hdr ▸ hout
  have hrun := hex.toExec.executesList (bank 22) (by rwa [hOut])
  rw [hOut] at hrun
  refine ⟨steps + 1, hrun, ?_, addressesBelow_of_execBoundedExact hex (bank 22)⟩
  dsimp only [serverFoldSteps]
  have htime : time + 9 + 2 = time + 11 := by omega
  rw [htime] at hsteps
  change steps + 1 ≤ serverSetupSteps n jStar + N * (time + 11) + 4
  omega

end DesignPIR.Lib.TwoServers
