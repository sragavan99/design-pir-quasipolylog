import DesignPIR.Lib.TwoServers.ServerSetup
import DesignPIR.Lib.TwoMain.ServerWidths
import CslibFrontier.Computability.WordRAM.InputArray

/-! # Initialize the two-server preprocessing output and its region geometry -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

/-- The output list header immediately follows the two input fields and the packed database. -/
def prepOutputHeader (W n : ℕ) : ℕ :=
  3 + RamKit.packedWordCount W n

/-- The first packed output word follows the list header. -/
def prepOutputBase (W n : ℕ) : ℕ := prepOutputHeader W n + 1

/-- The preprocessing scratch space starts after the entire padded output. -/
def prepScratchBase (W n jStar : ℕ) : ℕ :=
  prepOutputBase W n + RamKit.packedWordCount W (payloadLength false n jStar)

/-- The bit length of each region, including regions whose code has no valid component. -/
def prepRegionBits (n jStar : ℕ) : ℕ :=
  2 ^ (truncationBlocks (firstTreeStage n) jStar * summaryLength jStar 2)

/-- Metadata retained while producing the packed output by regions. -/
structure PrepRegisters (W n jStar : ℕ) (x : Data 64) : Prop where
  count_eq : x.regs 10 = n
  stage_eq : x.regs 11 = firstTreeStage n
  query_eq : x.regs 12 = TwoClient.queryLength (firstTreeStage n)
  answer_eq : x.regs 13 = TwoClient.answerLength (firstTreeStage n)
  blocks_eq : x.regs 14 = truncationBlocks (firstTreeStage n) jStar
  path_eq : x.regs 15 = pathCodeLength (firstTreeStage n) jStar
  shared_eq : x.regs 16 = (2 * jStar + 3) * truncationBlocks (firstTreeStage n) jStar
  padded_eq : x.regs 17 = payloadLength false n jStar
  outputWords_eq : x.regs 19 = RamKit.packedWordCount W (payloadLength false n jStar)
  scratch_eq : x.regs 20 = prepScratchBase W n jStar
  regionBits_eq : x.regs 21 = prepRegionBits n jStar
  header_eq : x.regs 22 = prepOutputHeader W n

/-- A region routine may update its temporary registers while retaining the preprocessing metadata. -/
theorem PrepRegisters.of_frame {W n jStar : ℕ} {x y : Data 64} (h : PrepRegisters W n jStar x)
    (hf : ∀ i : Fin 64, 10 ≤ i.val → i.val ≤ 22 → y.regs i = x.regs i) :
    PrepRegisters W n jStar y :=
  ⟨(hf _ (by decide) (by decide)).trans h.count_eq, (hf _ (by decide) (by decide)).trans h.stage_eq,
    (hf _ (by decide) (by decide)).trans h.query_eq, (hf _ (by decide) (by decide)).trans h.answer_eq,
    (hf _ (by decide) (by decide)).trans h.blocks_eq, (hf _ (by decide) (by decide)).trans h.path_eq,
    (hf _ (by decide) (by decide)).trans h.shared_eq, (hf _ (by decide) (by decide)).trans h.padded_eq,
    (hf _ (by decide) (by decide)).trans h.outputWords_eq, (hf _ (by decide) (by decide)).trans h.scratch_eq,
    (hf _ (by decide) (by decide)).trans h.regionBits_eq, (hf _ (by decide) (by decide)).trans h.header_eq⟩

private def prepLayoutTailCode (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (.op (.const 35 3)) <|
  .seq (.op (Op.bin .add 22 35 22)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (Op.bin .add 2 22 5)) <|
  .seq (.op (Op.bin .add 20 2 19)) <|
  .seq (.op (.const 35 (summaryLength jStar 2))) <|
  .seq (.op (Op.bin .mul 21 14 35)) <|
  .seq (.op (Op.bin .shiftLeft 21 5 21)) (.op (.const 0 0))

/-- Compute the shared counts, the packed output buffer, and the initial region index. -/
def prepSetupCode (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (serverCountsCode false jStar) <|
  .seq (RamKit.packedWordCountCode 22 10 32 33 34) <|
  .seq (RamKit.packedWordCountCode 19 17 32 33 34) (prepLayoutTailCode jStar)

/-- The setup consists of the common counts, two word counts, and nine instructions. -/
def prepSetupSteps (n jStar : ℕ) : ℕ :=
  TwoClient.clientSizesSteps n + 13 * (firstTreeStage n - jStar) + 48

/-- The region bit length fits whenever the padded output bit length fits. -/
theorem prepRegionBits_le_payload (n jStar : ℕ) :
    prepRegionBits n jStar ≤ payloadLength false n jStar := by
  unfold prepRegionBits
  change _ ≤ 2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm (truncationBlocks (firstTreeStage n) jStar)]
  exact Nat.mul_le_mul_right _ (by unfold storageStride; omega)

/-- The output and scratch layout uses the actual width's packed word counts. The setup leaves
memory unchanged and makes the scan visit the candidate pairs beginning at index zero. -/
theorem prepSetupCode_exec {W n jStar : ℕ} {x : Data 64}
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hx : x.mem 1 = n) (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (hpad : Fits W (payloadLength false n jStar)) (haddr : Fits W (prepScratchBase W n jStar)) :
    ∃ y, ExecWithin W (prepSetupCode jStar) x y (prepSetupSteps n jStar) ∧
      ContributionRegs 0 (scannedPairs (firstTreeStage n) jStar) (prepOutputBase W n) y ∧
      PrepRegisters W n jStar y ∧ y.mem = x.mem := by
  let J := firstTreeStage n
  let d := truncationBlocks J jStar
  let μ := summaryLength jStar 2
  let header := prepOutputHeader W n
  let base := prepOutputBase W n
  let words := RamKit.packedWordCount W (payloadLength false n jStar)
  have hnfit : Fits W n := hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  obtain ⟨s, heS, hs1, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hsMem⟩ :=
    serverCountsCode_exec (fromDatabase := false) hn hj hJ hx hsize hscan hpad
  have hsN : Fits W (s.regs 10) := hs10 ▸ hnfit
  obtain ⟨a, heA, ha22, haMem, haFrame⟩ := serverPackedWordCount_exec
    (x := s) (dst := 22) (len := 10) (by decide) hW hsN
  have ha17 : a.regs 17 = payloadLength false n jStar := (haFrame 17 (by decide) (by decide)).trans hs17
  have haPad : Fits W (a.regs 17) := ha17 ▸ hpad
  obtain ⟨b, heB, hb19, hbMem, hbFrame⟩ := serverPackedWordCount_exec
    (x := a) (dst := 19) (len := 17) (by decide) hW haPad
  have hbReg (i : Fin 64) (hi : i.val ≤ 17) : b.regs i = s.regs i := by
    have hlt : i.val < 32 := by omega
    have hne (k : Fin 64) (hk : 17 < k.val) : i ≠ k := by rintro rfl; omega
    rw [hbFrame i hlt (hne _ (by decide)), haFrame i hlt (hne _ (by decide))]
  have hb22 : b.regs 22 = RamKit.packedWordCount W n := by
    rw [hbFrame 22 (by decide) (by decide), ha22, hs10]
  have hbWords : b.regs 19 = words := by rw [hb19, ha17]
  have hbBlocks : b.regs 14 = d := (hbReg 14 (by decide)).trans hs14
  have hbMem' : b.mem = x.mem := hbMem.trans (haMem.trans hsMem)
  have hRegion : Fits W (2 ^ (d * μ)) := hpad.of_le (prepRegionBits_le_payload n jStar)
  have hExp : Fits W (d * μ) := hRegion.of_le Nat.lt_two_pow_self.le
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hMu : Fits W μ := hExp.of_le (by
    simpa only [one_mul] using Nat.mul_le_mul_right μ hd)
  have hTail : ∃ y, Exec W (prepLayoutTailCode jStar) b y 9 ∧
      ContributionRegs 0 (scannedPairs J jStar) base y ∧ PrepRegisters W n jStar y ∧
      y.mem = x.mem := by
    have h3 : Fits W 3 := haddr.of_le (by dsimp [prepScratchBase, prepOutputBase, prepOutputHeader]; omega)
    have h1 : Fits W 1 := h3.of_le (by decide)
    have h0 : Fits W 0 := Nat.two_pow_pos W
    have hhead : Fits W header := haddr.of_le (by
      change header ≤ header + 1 + words
      omega)
    have hbase : Fits W base := haddr.of_le (Nat.le_add_right base words)
    have hlayout : Fits W (base + words) := haddr
    change Fits W (3 + RamKit.packedWordCount W n) at hhead
    change Fits W (3 + RamKit.packedWordCount W n + 1) at hbase
    change Fits W (3 + RamKit.packedWordCount W n + 1 +
      RamKit.packedWordCount W (payloadLength false n jStar)) at hlayout
    unfold prepLayoutTailCode
    wram_exec [hb22, hbWords, hbBlocks, h3, h1, h0, hhead, hbase, hlayout, hMu, hExp,
      hRegion, Nat.shiftLeft_eq, Nat.one_mul, header, base, prepOutputHeader, prepOutputBase]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | rfl
      | simp [Data.set, hbReg, hbWords, hbMem', hs1, hs10, hs11, hs12, hs13, hs14, hs15, hs16,
          hs17, J, d, words]
  obtain ⟨y, heY, hyControl, hyRegs, hyMem⟩ := hTail
  exact ⟨y, heS.seq (heA.seq (heB.seq heY.within)), hyControl, hyRegs, hyMem⟩

/-- The output header starts at the first address after the initialized input. -/
theorem prepInput_length_eq_header {W n s : ℕ} (P : PreprocessedPIRScheme n s)
    (b : Fin s) (db : Bits n) (hW : 0 < W) :
    (prepInput P b W db).length + 1 = prepOutputHeader W n := by
  rw [prepInput, List.length_append, RamKit.length_pack hW, prepOutputHeader]
  simp only [List.length_cons, List.length_nil]
  omega

/-- The packed database starts at address three in the initialized state. -/
theorem prepInput_holds_database {W n s r : ℕ} (P : PreprocessedPIRScheme n s)
    (b : Fin s) (db : Bits n) :
    Block.HoldsList 3 (pack W db) (Data.init (prepInput P b W db) : Data r).mem := by
  have h := Data.init_realizes_append (r := r) [n, b.val] (pack W db) []
  rw [List.append_nil] at h
  exact h

/-- Output addresses are initially zero, including regions with no valid path code. -/
theorem prepInput_mem_zero_after_header {W n s r a : ℕ} (P : PreprocessedPIRScheme n s)
    (b : Fin s) (db : Bits n) (hW : 0 < W) (ha : prepOutputHeader W n ≤ a) :
    (Data.init (prepInput P b W db) : Data r).mem a = 0 := by
  have hLen := prepInput_length_eq_header P b db hW
  have hIndex : (prepInput P b W db).length ≤ a - 1 := by omega
  conv_lhs => rw [show a = (a - 1) + 1 by omega]
  rw [Data.init_mem_succ]
  simp [List.getD, List.getElem?_eq_none hIndex]

/-- One fixed word-length multiplier fits the preprocessing setup for every sufficiently
large database, including the sum of the input and the padded output buffer. -/
theorem eventually_prep_setup_fits (jStar : ℕ) (hjStar : 1 ≤ jStar) :
    let k := max 3 (storageStride jStar + 1) + 6
    ∃ N, 2 ≤ N ∧ ∀ n ≥ N, ∀ {W : ℕ}, logWidth k n ≤ W →
      0 < W ∧ Fits W (TwoClient.clientSizesWordBound n) ∧
        Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)) ∧
        Fits W (payloadLength false n jStar) ∧ Fits W (prepScratchBase W n jStar) ∧
        jStar < firstTreeStage n := by
  intro k
  obtain ⟨N, hN, hFits⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  refine ⟨N, hN, ?_⟩
  intro n hn W hW
  let k₀ := max 3 (storageStride jStar + 1) + 3
  let W₀ := logWidth k₀ n
  have hwidth : W₀ + 3 ≤ W := by
    have hscale : logWidth k n = W₀ + 3 * (Nat.log 2 n + 1) := by
      change logWidth (k₀ + 3) n = _
      exact Nat.add_mul ..
    rw [hscale] at hW
    omega
  have hmono : W₀ ≤ W := (Nat.le_add_right _ _).trans hwidth
  obtain ⟨hpos, hSize, hScan, hStored, hJ⟩ := hFits n hn false (W := W₀) le_rfl
  obtain ⟨_, _, _, hDirect, _⟩ := hFits n hn true (W := W₀) le_rfl
  let dlen := payloadLength false n jStar
  have hnfit : Fits W₀ n := hDirect.of_le (by dsimp; omega)
  have hdFit : Fits W₀ dlen := hStored.of_le (by
    change dlen ≤ 4 + TwoClient.queryLength (firstTreeStage n) + dlen +
      TwoClient.answerLength (firstTreeStage n)
    omega)
  have hAddr : Fits (W₀ + 3) (4 + n + dlen) := by
    unfold Fits at hnfit hdFit ⊢
    rw [pow_add]
    norm_num
    have hpow := Nat.two_pow_pos W₀
    omega
  have hWpos : 0 < W := hpos.trans_le hmono
  have hInputWords := RamKit.packed_word_count_le hWpos n
  have hOutputWords := RamKit.packed_word_count_le hWpos dlen
  have hScratch : prepScratchBase W n jStar ≤ 4 + n + dlen := by
    change 3 + RamKit.packedWordCount W n + 1 + RamKit.packedWordCount W dlen ≤ _
    omega
  exact ⟨hWpos, hSize.mono hmono, hScan.mono hmono, hdFit.mono hmono,
    (hAddr.of_le hScratch).mono hwidth, hJ⟩

end DesignPIR.Lib.TwoServers
