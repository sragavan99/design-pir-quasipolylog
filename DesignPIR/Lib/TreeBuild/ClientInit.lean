import DesignPIR.Lib.TreeBuild.ClientSetup
import DesignPIR.Lib.TreeClient.Combine
import DesignPIR.Lib.TwoClient.Stage
import CslibFrontier.Computability.WordRAM.InputArray

/-! Shared initialization for the tree client's query and reconstruction programs. -/

namespace DesignPIR.Lib.TreeBuild

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.Lib.RamKit TreeClient TreeServers

private def stageBank : Fin 8 → Fin 36 := Fin.castLE (by decide)
private def setupBank : Fin 21 → Fin 36 := Fin.castLE (by decide)
private def unpackBank : Fin 10 → Fin 36 := Fin.castLE (by decide)

private def readInitHeader : Code Basis.standard 36 :=
  .seq (.op (.const 0 0)) <|
    .seq (.op (.load 26 0)) <|
    .seq (.op (.const 22 1)) <|
    .seq (.op (.bin .add 26 26 22)) <|
    .op (.load 0 22)

private def initSetupInputs : Code Basis.standard 36 :=
  .seq (.op (.copy 32 2)) <|
    .seq (.op (.copy 0 1)) <|
    .seq (.op (.copy 1 2)) <|
    .seq (.op (.const 2 1)) <|
    .seq (.op (.const 16 0)) <|
    .op (.copy 17 26)

private def initSeedInputs (height descriptorCount : ℕ) : Code Basis.standard 36 :=
  .seq (.op (.const 21 (7 * height))) <|
    .seq (.op (.bin .add 27 26 21)) <|
    .seq (.op (.const 21 descriptorCount)) <|
    .seq (.op (.bin .add 31 27 21)) <|
    .seq (.op (.bin .add 28 31 21)) <|
    .seq (.op (.bin .add 24 28 16)) <|
    .seq (.op (.bin .add 29 24 32)) <|
    .seq (.op (.store 27 24)) <|
    .seq (.op (.const 0 3)) <|
    .seq (.op (.bin .add 30 30 0)) <|
    .seq (.op (.copy 1 28)) <|
    .op (.copy 2 16)

private def initRecordInputs : Code Basis.standard 36 :=
  .seq (.op (.const 21 2)) <|
    .seq (.op (.load 0 21)) <|
    .seq (.op (.copy 1 24)) <|
    .op (.copy 2 32)

/-- Read the length, index and packed seed, then prepare the shared client scratch space.
Registers 26 through 31 hold the metadata base, target-pointer base, unpacked seed base,
scratch frontier, packed answer base and answer-pointer base, respectively. -/
def clientInitCode (T : ServerTree) (jStar descriptorCount : ℕ) : Code Basis.standard 36 :=
  .seq readInitHeader <|
    .seq (TwoClient.stageCode.rename stageBank) <|
    .seq initSetupInputs <|
    .seq ((clientSetupCode T jStar).rename setupBank) <|
    .seq (packedWordCountCode 30 16 21 22 23) <|
    .seq (initSeedInputs T.height descriptorCount) <|
    .seq (unpackCode.rename unpackBank) <|
    .seq initRecordInputs <|
    recordBitsCode.rename stageBank

/-- The instruction allowance for the shared initialization. -/
def clientInitTime (n : ℕ) (T : ServerTree) (jStar : ℕ) : ℕ :=
  TwoClient.stageSteps n + clientSetupTime (firstTreeStage n) jStar T +
    13 * seedLength (firstTreeStage n) jStar T 0 +
    7 * lagrangeWidth (firstTreeStage n) + 43

private theorem readInitHeader_execWithin {W : ℕ} (x : Data 36) {n count : ℕ}
    (hSize : x.mem 0 = count) (hN : x.mem 1 = n)
    (hFit : Fits W (count + 1)) :
    ∃ y, ExecWithin W readInitHeader x y 5 ∧
      y.regs 26 = count + 1 ∧ y.regs 0 = n ∧ y.mem = x.mem := by
  apply WP.exists_execWithin
  unfold readInitHeader
  wram_exec (disch := exact hFit.of_le (by omega)) [hSize, hN]
  wram_simp [hSize, hN]

private theorem initSetupInputs_execWithin {W : ℕ} (x : Data 36) (hW : 0 < W) :
    ∃ y, ExecWithin W initSetupInputs x y 6 ∧
      y.regs 0 = x.regs 1 ∧ y.regs 1 = x.regs 2 ∧ y.regs 2 = 1 ∧
      y.regs 16 = 0 ∧ y.regs 17 = x.regs 26 ∧ y.regs 32 = x.regs 2 ∧ y.mem = x.mem := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  apply WP.exists_execWithin
  unfold initSetupInputs
  wram_exec [hOne]
  wram_simp

private theorem initSeedInputs_execWithin {W height count : ℕ} (x : Data 36)
    (hPacked : x.regs 30 + 3 ≤ x.regs 26)
    (hFit : Fits W (x.regs 26 + 7 * height + count + count + x.regs 16 + x.regs 32)) :
    let ptr := x.regs 26 + 7 * height
    let ans := ptr + count
    let seed := ans + count
    let root := seed + x.regs 16
    ∃ y, ExecWithin W (initSeedInputs height count) x y 12 ∧
      y.regs 0 = 3 ∧ y.regs 1 = seed ∧ y.regs 2 = x.regs 16 ∧
      y.regs 24 = root ∧ y.regs 26 = x.regs 26 ∧ y.regs 27 = ptr ∧ y.regs 28 = seed ∧
      y.regs 29 = root + x.regs 32 ∧ y.regs 30 = x.regs 30 + 3 ∧
      y.regs 31 = ans ∧ y.regs 32 = x.regs 32 ∧
      y.mem = Function.update x.mem ptr root := by
  dsimp only
  apply WP.exists_execWithin
  unfold initSeedInputs
  wram_exec (disch := exact hFit.of_le (by omega)) []
  wram_simp

private theorem initRecordInputs_execWithin {W : ℕ} (x : Data 36) {index : ℕ}
    (hFit : Fits W 2) (hIndex : x.mem 2 = index) :
    ∃ y, ExecWithin W initRecordInputs x y 4 ∧ y.regs 0 = index ∧
      y.regs 1 = x.regs 24 ∧ y.regs 2 = x.regs 32 ∧ y.mem = x.mem := by
  apply WP.exists_execWithin
  unfold initRecordInputs
  wram_exec [hFit, hIndex]
  wram_simp [hIndex]

/-- Initialize the depth rows, root target pointer, seed and root record. The suffix is empty
for query generation and holds the packed answers for reconstruction. -/
theorem clientInitCode_execWithin {W n jStar descriptorCount : ℕ} (T : ServerTree)
    (i : Fin n) (seed : Bits (seedLength (firstTreeStage n) jStar T 0))
    (suffix : List ℕ) (hW : 0 < W) (hn : 2 ≤ n) (hDescriptors : 0 < descriptorCount)
    (hStage : T.height * jStar ≤ firstTreeStage n) (hNFit : Fits W (2 * n))
    (hDimensions : ∀ d < T.height, MessageDimensionsFit W (firstTreeStage n) jStar d)
    (hCounts : ∀ count ∈ depthWeights T, Fits W count) :
    let input := [n, i.val] ++ (pack W seed ++ suffix)
    let depthBase := input.length + 1
    let targetPtrBase := depthBase + 7 * T.height
    let answerPtrBase := targetPtrBase + descriptorCount
    let seedBase := answerPtrBase + descriptorCount
    let rootBase := seedBase + seedLength (firstTreeStage n) jStar T 0
    let frontier := rootBase + lagrangeWidth (firstTreeStage n)
    Fits W frontier →
    ∃ y, ExecWithin W (clientInitCode T jStar descriptorCount) (Data.init input) y
        (clientInitTime n T jStar) ∧
      y.regs 26 = depthBase ∧ y.regs 27 = targetPtrBase ∧ y.regs 28 = seedBase ∧
      y.regs 29 = frontier ∧ y.regs 30 = 3 + (pack W seed).length ∧
      y.regs 31 = answerPtrBase ∧ y.regs 32 = lagrangeWidth (firstTreeStage n) ∧
      y.mem targetPtrBase = rootBase ∧ BitsAt seedBase y.mem seed ∧
      BitsAt rootBase y.mem (record n i) ∧
      (∀ d < T.height, ∀ tag : Fin 7,
        y.mem (depthBase + 7 * d + tag.val) = clientLevelValues (firstTreeStage n) jStar d tag) ∧
      ∀ addr < depthBase, y.mem addr = (Data.init input : Data 36).mem addr := by
  intro input depthBase targetPtrBase answerPtrBase seedBase rootBase frontier hFit
  let x : Data 36 := Data.init input
  let J := firstTreeStage n
  have hAfterSeed : 3 + (pack W seed).length ≤ depthBase := by
    simp only [depthBase, input, List.length_append, List.length_cons, List.length_nil]
    omega
  have hTargetSeed : targetPtrBase < seedBase := by
    dsimp only [seedBase, answerPtrBase]
    omega
  have hDepthTarget : depthBase ≤ targetPtrBase := by
    dsimp only [targetPtrBase]
    omega
  have hSeedRoot : seedBase ≤ rootBase := Nat.le_add_right ..
  have hRootEnd : rootBase ≤ frontier := Nat.le_add_right ..
  have hTargetFit : Fits W targetPtrBase := hFit.of_le (by omega)
  have hDepthFit : Fits W depthBase := hFit.of_le (by omega)
  have hSeedFit : Fits W (seedLength J jStar T 0) :=
    hFit.of_le ((Nat.le_add_left _ seedBase).trans hRootEnd)
  have hDepthSeed : depthBase ≤ seedBase := hDepthTarget.trans hTargetSeed.le
  have h2Depth : 2 < depthBase :=
    (by decide : 2 < 3).trans_le ((Nat.le_add_right 3 _).trans hAfterSeed)
  have h2Fit : Fits W 2 := hDepthFit.of_le h2Depth.le
  have hSize : x.mem 0 = input.length := Data.init_mem_zero input
  have hInputN : x.mem 1 = n := Data.init_mem_succ input 0
  have hInputIndex : x.mem 2 = i.val := Data.init_mem_succ input 1
  obtain ⟨a, ha, ha26, ha0, haMem⟩ := readInitHeader_execWithin x hSize hInputN hDepthFit
  obtain ⟨b, hb, ⟨hbMem, _, hb1, hb2⟩, hbFrame⟩ :=
    ExecWithin.rename_post (show stageBank.Injective from Fin.castLE_injective _)
      (TwoClient.stage_code_exec (a.comap stageBank) hn ha0 hNFit)
  change b.mem = a.mem at hbMem
  change b.regs 1 = J at hb1
  change b.regs 2 = lagrangeWidth J at hb2
  have hb26 : b.regs 26 = depthBase := (hbFrame 26 (by decide)).trans ha26
  obtain ⟨c, hc, hc0, hc1, hc2, hc16, hc17, hc32, hcMem⟩ := initSetupInputs_execWithin b hW
  have hc26 : c.regs 26 = depthBase := (hc.regs_eq (by decide)).trans hb26
  obtain ⟨d, hd, ⟨hdTable, hdMem, hd16, _, _⟩, hdFrame⟩ :=
    ExecWithin.rename_post (show setupBank.Injective from Fin.castLE_injective _)
      (clientSetupCode_execWithin (base := depthBase) T hStage
        (hc0.trans hb1) (hc1.trans hb2) hc2 hc16 (hc17.trans hb26)
        hTargetFit hDimensions hCounts hSeedFit)
  change (∀ addr, addr < depthBase ∨ targetPtrBase ≤ addr → d.mem addr = c.mem addr) at hdMem
  change d.regs 16 = seedLength J jStar T 0 at hd16
  have hd26 : d.regs 26 = depthBase := (hdFrame 26 (by decide)).trans hc26
  have hd32 : d.regs 32 = lagrangeWidth J := (hdFrame 32 (by decide)).trans (hc32.trans hb2)
  obtain ⟨e, he, he30, he16, heMem, heFrame⟩ := packed_word_count_code_exec_within
    (dst := 30) (len := 16) (width := 21) (rem := 22) (scratch := 23)
    (by decide) hW (hd16 ▸ hSeedFit)
  have he30' : e.regs 30 = (pack W seed).length := by rw [he30, hd16, length_pack hW]
  have he16' : e.regs 16 = seedLength J jStar T 0 := he16.trans hd16
  have he26 : e.regs 26 = depthBase := (heFrame 26 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hd26
  have he32 : e.regs 32 = lagrangeWidth J := (heFrame 32 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hd32
  obtain ⟨f, hf, hf0, hf1, hf2, hf24, hf26, hf27, hf28, hf29, hf30, hf31, hf32, hfMem⟩ :=
    initSeedInputs_execWithin (height := T.height) (count := descriptorCount) e
      (by rw [he26, he30', Nat.add_comm]; exact hAfterSeed)
      (by rw [he26, he16', he32]; exact hFit)
  rw [he26] at hf1 hf26 hf27 hf28 hf31
  rw [he26, he16'] at hf24 hfMem
  rw [he26, he16', he32] at hf29
  rw [he16'] at hf2
  rw [he30', Nat.add_comm] at hf30
  rw [he32] at hf32
  change f.regs 1 = seedBase at hf1
  change f.regs 24 = rootBase at hf24
  change f.regs 27 = targetPtrBase at hf27
  change f.regs 28 = seedBase at hf28
  change f.regs 29 = frontier at hf29
  change f.regs 31 = answerPtrBase at hf31
  change f.mem = Function.update e.mem targetPtrBase rootBase at hfMem
  have hfPrefix (addr : ℕ) (hAddr : addr < depthBase) : f.mem addr = x.mem addr := by
    rw [hfMem, Function.update_of_ne (hAddr.trans_le hDepthTarget).ne, heMem, hdMem addr (.inl hAddr),
      hcMem, hbMem, haMem]
  have hPack : Block.HoldsList (f.regs 0) (pack W seed) f.mem := by
    rw [hf0]
    have hInputPack : Block.HoldsList 3 (pack W seed) x.mem :=
      Data.init_realizes_append [n, i.val] (pack W seed) suffix
    apply hInputPack.frame
    intro addr _ hAddr
    change addr < 3 + (pack W seed).length at hAddr
    exact hfPrefix addr (hAddr.trans_le hAfterSeed)
  obtain ⟨g, hg, ⟨_, _, _, hgBits, hgMem⟩, hgFrame⟩ :=
    ExecWithin.rename_post (show unpackBank.Injective from Fin.castLE_injective _)
      (unpackCode_execWithin seed (f.comap unpackBank) hW hf2
        (by change Fits W (f.regs 1 + seedLength J jStar T 0)
            rw [hf1]
            exact hFit.of_le hRootEnd)
        (by change f.regs 0 + (pack W seed).length ≤ f.regs 1
            rw [hf0, hf1]
            exact hAfterSeed.trans hDepthSeed) hPack)
  change BitsAt (f.regs 1) g.mem seed at hgBits
  rw [hf1] at hgBits
  change (∀ addr, Outside (f.regs 1) (seedLength J jStar T 0) addr →
    g.mem addr = f.mem addr) at hgMem
  rw [hf1] at hgMem
  have hg24 : g.regs 24 = rootBase := (hgFrame 24 (by decide)).trans hf24
  have hg32 : g.regs 32 = lagrangeWidth J := (hgFrame 32 (by decide)).trans hf32
  have hgIndex : g.mem 2 = i.val :=
    (hgMem 2 (.inl (h2Depth.trans_le hDepthSeed))).trans ((hfPrefix 2 h2Depth).trans hInputIndex)
  obtain ⟨h, hh, hh0, hh1, hh2, hhMem⟩ := initRecordInputs_execWithin g h2Fit hgIndex
  rw [hg24] at hh1
  rw [hg32] at hh2
  have hIndexFit : Fits W i.val := hNFit.of_le
    (i.isLt.le.trans (by simpa only [two_mul] using Nat.le_add_right n n))
  obtain ⟨y, hy, ⟨_, _, _, hyBits, hyMem⟩, hyFrame⟩ :=
    ExecWithin.rename_post (show stageBank.Injective from Fin.castLE_injective _)
      (recordBitsCode_execWithin (h.comap stageBank) hW
        (by change Fits W (h.regs 1 + h.regs 2); rw [hh1, hh2]; exact hFit)
        (by change Fits W (h.regs 0); rw [hh0]; exact hIndexFit))
  change BitsAt (h.regs 1) y.mem (bitsOfWord (h.regs 2) (h.regs 0)) at hyBits
  rw [hh1, hh2, hh0, bitsOfWord_eq_record i] at hyBits
  change (∀ addr, Outside (h.regs 1) (h.regs 2) addr → y.mem addr = h.mem addr) at hyMem
  rw [hh1, hh2] at hyMem
  have hBeforeSeed (addr : ℕ) (hAddr : addr < seedBase) : y.mem addr = f.mem addr :=
    (hyMem addr (.inl (hAddr.trans_le hSeedRoot))).trans
      ((congrFun hhMem addr).trans (hgMem addr (.inl hAddr)))
  have hReg (r : Fin 36) (hr : 24 ≤ r.val) (hp : initRecordInputs.Preserves r) :
      y.regs r = f.regs r := by
    have hOutsideStage (j : Fin 8) (heq : stageBank j = r) : False := by
      exact (j.isLt.trans_le ((by decide : 8 ≤ 24).trans hr)).ne (congrArg Fin.val heq)
    have hOutsideUnpack (j : Fin 10) (heq : unpackBank j = r) : False := by
      exact (j.isLt.trans_le ((by decide : 10 ≤ 24).trans hr)).ne (congrArg Fin.val heq)
    exact (hyFrame r hOutsideStage).trans ((hh.regs_eq hp).trans (hgFrame r hOutsideUnpack))
  refine ⟨y, ?_, (hReg 26 (by decide) (by decide)).trans hf26,
    (hReg 27 (by decide) (by decide)).trans hf27, (hReg 28 (by decide) (by decide)).trans hf28,
    (hReg 29 (by decide) (by decide)).trans hf29, (hReg 30 (by decide) (by decide)).trans hf30,
    (hReg 31 (by decide) (by decide)).trans hf31, (hReg 32 (by decide) (by decide)).trans hf32,
    ?_, ?_, hyBits, ?_,
    fun addr hAddr => (hBeforeSeed addr (hAddr.trans_le hDepthSeed)).trans (hfPrefix addr hAddr)⟩
  · change ExecWithin W (recordBitsCode.rename stageBank) h y (7 * h.regs 2 + 4) at hy
    rw [hh2] at hy
    unfold clientInitCode
    apply (ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq (hh.seq hy)))))))).mono
    apply Nat.le_of_eq
    calc
      _ = TwoClient.stageSteps n + clientSetupTime J jStar T +
          13 * seedLength J jStar T 0 + 7 * lagrangeWidth J + (5 + 6 + 8 + 12 + 4 + 4 + 4) := by
        ac_rfl
      _ = _ := rfl
  · rw [hBeforeSeed targetPtrBase hTargetSeed, hfMem, Function.update_self]
  · intro j
    have hJRoot : seedBase + j.val < rootBase := by
      exact Nat.add_lt_add_left j.isLt seedBase
    exact (hyMem (seedBase + j.val) (.inl hJRoot)).trans
      ((congrFun hhMem _).trans (hgBits j))
  · intro depth hDepth tag
    have hBelow : depthBase + 7 * depth + tag.val < targetPtrBase := calc
      _ < depthBase + 7 * depth + 7 := Nat.add_lt_add_left tag.isLt _
      _ = depthBase + 7 * (depth + 1) := by rw [Nat.mul_succ, Nat.add_assoc]
      _ ≤ targetPtrBase := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hDepth)) _
    rw [hBeforeSeed (depthBase + 7 * depth + tag.val) (hBelow.trans hTargetSeed), hfMem,
      Function.update_of_ne hBelow.ne, heMem]
    exact hdTable depth hDepth tag

end DesignPIR.Lib.TreeBuild
