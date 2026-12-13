import DesignPIR.Lib.TwoServers.ServerSetup

/-! # Run the canonical two-server scan around a contribution routine -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- The packed output buffer starts at zero beyond the input list. -/
theorem holds_zero_after_input {W r len header : ℕ} {input : List ℕ}
    (hinput : input.length + 1 ≤ header) :
    Block.HoldsList (header + 1) (pack W (fun _ : Fin len => (0 : F2))) (Data.init input : Data r).mem := by
  intro i
  have hi : input.length ≤ header + i.val := by omega
  change (Data.init input : Data r).mem (header + 1 + i.val) =
    (pack W (fun _ : Fin len => (0 : F2)))[i.val]
  rw [show header + 1 + i.val = (header + i.val) + 1 by omega, Data.init_mem_succ]
  simp [List.getD, List.getElem?_eq_none hi, pack]

/-- After one store of the packed word count the output is the usual length-prefixed list. -/
theorem finishPackedOutput_exec {W r len header : ℕ} {hreg wreg : Fin r} {x : Data r}
    {bits : Bits len} (hh : x.regs hreg = header) (hw : x.regs wreg = (pack W bits).length)
    (hp : Block.HoldsList (header + 1) (pack W bits) x.mem) :
    ∃ y, Exec W (.op (.store hreg wreg) : Code Basis.standard r) x y 1 ∧
      y.regs hreg = header ∧ outputList y.mem header = pack W bits := by
  let y := x.write (x.regs hreg) (x.regs wreg)
  refine ⟨y, Exec.store, hh, outputList_eq_iff.mpr ⟨?_, ?_⟩⟩
  · simp [y, Data.write, hh, hw]
  · intro i
    change Function.update x.mem (x.regs hreg) (x.regs wreg) (header + 1 + i.val) = _
    rw [hh, Function.update_of_ne (by omega : header + 1 + i.val ≠ header)]
    exact hp i

/-- Data preserved from initialization through every contribution. The read-only prefix
ends before the output header. Scratch starts after the packed answer. -/
structure ServerInputInvariant (fromDatabase : Bool) (W n jStar : ℕ) (input : List ℕ)
    (x : Data 64) : Prop where
  saved : ServerRegisters fromDatabase W n jStar x
  readOnly : ∀ a < serverOutputHeader fromDatabase W n jStar, x.mem a = (Data.init input : Data 64).mem a

/-- The callback emits one answer coordinate and bit, preserving the input and the current
packed answer. Its scratch memory is available between calls. -/
def ServerContributionSpec (fromDatabase : Bool) (W n jStar T len : ℕ) (input : List ℕ)
    (value : ℕ → Contribution len) (emit : Code Basis.standard 64) : Prop :=
  let base := serverOutputHeader fromDatabase W n jStar + 1
  let N := scannedPairs (firstTreeStage n) jStar
  ∀ i (s : Data 64), i < N → ContributionRegs i N base s →
    ServerInputInvariant fromDatabase W n jStar input s →
    Block.HoldsList base (pack W (contributionPrefix value i)) s.mem →
      ∃ x, ExecWithin W emit s x T ∧ ContributionRegs i N base x ∧
        ServerInputInvariant fromDatabase W n jStar input x ∧
        Block.HoldsList base (pack W (contributionPrefix value i)) x.mem ∧
        x.regs 3 = (value i).1.val ∧ x.regs 4 = (value i).2.val

/-- Initialize, stream the contributions, and store the output-list length. -/
def serverFoldCode (fromDatabase : Bool) (jStar : ℕ) (emit : Code Basis.standard 64) :
    Code Basis.standard 64 :=
  .seq (serverSetupCode fromDatabase jStar) <|
    .seq (foldContributionsCode emit) (.op (.store 22 19))

def serverFoldProgram (fromDatabase : Bool) (jStar : ℕ) (emit : Code Basis.standard 64) :
    Program Basis.standard 64 :=
  (serverFoldCode fromDatabase jStar emit).program 22

def serverFoldSteps (n jStar T : ℕ) : ℕ :=
  serverSetupSteps n jStar + scannedPairs (firstTreeStage n) jStar * (T + 11) + 4

/-- End-to-end execution, including the final halt, from a verified contribution routine. -/
theorem serverFoldProgram_executesList
    {fromDatabase : Bool} {W n jStar T len : ℕ} {input : List ℕ}
    (emit : Code Basis.standard 64) (value : ℕ → Contribution len)
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hx : (Data.init input : Data 64).mem 1 = n)
    (hinput : input.length + 1 = serverOutputHeader fromDatabase W n jStar)
    (hlen : len = TwoClient.answerLength (firstTreeStage n))
    (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (haddress : Fits W (4 + TwoClient.queryLength (firstTreeStage n) +
      payloadLength fromDatabase n jStar + TwoClient.answerLength (firstTreeStage n)))
    (hemit : ServerContributionSpec fromDatabase W n jStar T len input value emit) :
    ∃ steps, ExecutesList W (serverFoldProgram fromDatabase jStar emit) (.init input)
        (pack W (contributionPrefix value (scannedPairs (firstTreeStage n) jStar))) steps ∧
      steps ≤ serverFoldSteps n jStar T := by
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
    change a < header at ha
    exact (ha.trans_le ((Nat.le_succ header).trans (Nat.le_add_right (header + 1) _))).ne
  obtain ⟨s, hs, hr, hsaved, hmem⟩ := serverSetupCode_exec hW hn hj hJ hx hsize hscan haddress
  have hinit : Block.HoldsList base (pack W (contributionPrefix value 0)) s.mem := by
    rw [hmem, show contributionPrefix value 0 = fun _ => 0 by funext i; simp [contributionPrefix]]
    exact holds_zero_after_input hinput.le
  have hI : I s := ⟨hsaved, fun a _ => congrFun hmem a⟩
  obtain ⟨t, ht, _, htI, hp⟩ := foldContributionsCode_execWithin value emit I hW
    (hscan.of_le (le_max_right _ _)) (haddress.of_le (by omega)) habase hstable hemit hr hI hinit
  let result := pack W (contributionPrefix value N)
  have hw : t.regs 19 = result.length := by
    rw [htI.saved.answerWords_eq, RamKit.length_pack hW, hlen]
  obtain ⟨y, hstore, hdr, hout⟩ :=
    finishPackedOutput_exec htI.saved.header_eq hw hp
  have hfit : Fits W (y.regs 22 + result.length) := by
    rw [hdr, RamKit.length_pack hW]
    exact habase.of_le (by dsimp [base, words]; omega)
  obtain ⟨steps, hsteps, hex⟩ := hs.seq (ht.seq hstore.within)
  have houtput : outputList y.mem (y.regs 22) = result := hdr ▸ hout
  have hrun := hex.executesList 22 (by rwa [houtput])
  rw [houtput] at hrun
  exact ⟨steps + 1, hrun, by dsimp [serverFoldSteps, N] at *; omega⟩

end DesignPIR.Lib.TwoServers
