import DesignPIR.Lib.TreeBuild.ClientInit
import DesignPIR.Lib.RTreeTime.ClientSetup
import DesignPIR.Lib.RTwoTime.ClientFits

/-! Bounded initialization shared by the tree client's query and reconstruction code. -/

open private stageBank setupBank unpackBank readInitHeader initSetupInputs initSeedInputs initRecordInputs
  readInitHeader_execWithin initSetupInputs_execWithin initSeedInputs_execWithin initRecordInputs_execWithin
  from DesignPIR.Lib.TreeBuild.ClientInit

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeClient TreeServers

set_option maxHeartbeats 1500000

private theorem const_register {W r steps value : ℕ} {d : Fin r} {x y : Data r}
    (he : Exec W (.op (.const (B := Basis.standard) d value)) x y steps) : y.regs d = value := by
  cases he with
  | op he =>
    obtain ⟨_, rfl⟩ := Data.put_eq_some.mp he
    exact Data.set_regs_self _ _ _

private theorem bounded_client_op {W L r steps : ℕ} {o : Op Basis.standard r} {x y : Data r}
    (he : Exec W (.op o) x y steps) (ha : o.BoundedAccess L x) :
    ExecBoundedExact W L (.op o) x y steps := by
  cases he with
  | op he => exact .op ha he

private theorem read_init_header_bound {W L steps : ℕ} {x y : Data 36}
    (he : Exec W readInitHeader x y steps) (hAddr : 1 < L) :
    ExecBoundedExact W L readInitHeader x y steps := by
  unfold readInitHeader at he ⊢
  cases he with
  | seq hConst0 h =>
    cases h with
    | seq hLoad0 h =>
      cases h with
      | seq hConst1 h =>
        cases h with
        | seq hAdd hLoad1 =>
          refine .seq (.of_exec_regOnly trivial hConst0) <|
            .seq (bounded_client_op hLoad0 ?_) <|
            .seq (.of_exec_regOnly trivial hConst1) <|
            .seq (.of_exec_regOnly trivial hAdd) (bounded_client_op hLoad1 ?_)
          · change _ < L
            rw [const_register hConst0]
            omega
          · change _ < L
            rw [hAdd.regs_eq (by decide), const_register hConst1]
            exact hAddr

private theorem init_record_inputs_bound {W L steps : ℕ} {x y : Data 36}
    (he : Exec W initRecordInputs x y steps) (hAddr : 2 < L) :
    ExecBoundedExact W L initRecordInputs x y steps := by
  unfold initRecordInputs at he ⊢
  cases he with
  | seq hConst h =>
    cases h with
    | seq hLoad hCopy =>
      refine .seq (.of_exec_regOnly trivial hConst) <|
        .seq (bounded_client_op hLoad ?_) (.of_exec_regOnly (by decide) hCopy)
      change _ < L
      rwa [const_register hConst]

private theorem init_seed_inputs_bound {W L height count steps : ℕ} {x y : Data 36}
    (he : Exec W (initSeedInputs height count) x y steps) (hAddr : y.regs 27 < L) :
    ExecBoundedExact W L (initSeedInputs height count) x y steps := by
  unfold initSeedInputs at he ⊢
  cases he with
  | seq h1 h =>
    cases h with
    | seq h2 h =>
      cases h with
      | seq h3 h =>
        cases h with
        | seq h4 h =>
          cases h with
          | seq h5 h =>
            cases h with
            | seq h6 h =>
              cases h with
              | seq h7 h =>
                cases h with
                | seq hStore hTail =>
                  refine .seq (.of_exec_regOnly trivial h1) <| .seq (.of_exec_regOnly trivial h2) <|
                    .seq (.of_exec_regOnly trivial h3) <| .seq (.of_exec_regOnly trivial h4) <|
                    .seq (.of_exec_regOnly trivial h5) <| .seq (.of_exec_regOnly trivial h6) <|
                    .seq (.of_exec_regOnly trivial h7) <|
                    .seq (bounded_client_op hStore ?_) (.of_exec_regOnly (by decide) hTail)
                  change _ < L
                  rwa [← hStore.regs_eq (by decide), ← hTail.regs_eq (by decide)]

/-- Initialize the depth rows, root target pointer, seed and root record. The suffix is empty
for query generation and holds the packed answers for reconstruction. -/
theorem client_init_execBounded {W L n jStar descriptorCount : ℕ} (T : ServerTree)
    (i : Fin n) (seed : Bits (seedLength (firstTreeStage n) jStar T 0))
    (suffix : List ℕ) (hW : 0 < W) (hn : 2 ≤ n) (hDescriptors : 0 < descriptorCount)
    (hStage : T.height * jStar ≤ firstTreeStage n) (hNFit : Fits W n)
    (hPow : Fits W (2 ^ (firstTreeStage n + 1)))
    (hDimensions : ∀ d < T.height, MessageDimensionsFit W (firstTreeStage n) jStar d)
    (hCounts : ∀ count ∈ depthWeights T, Fits W count) :
    let input := [n, i.val] ++ (pack W seed ++ suffix)
    let depthBase := input.length + 1
    let targetPtrBase := depthBase + 7 * T.height
    let answerPtrBase := targetPtrBase + descriptorCount
    let seedBase := answerPtrBase + descriptorCount
    let rootBase := seedBase + seedLength (firstTreeStage n) jStar T 0
    let frontier := rootBase + lagrangeWidth (firstTreeStage n)
    Fits W frontier → frontier ≤ L →
    ∃ y, ExecBounded W L (clientInitCode T jStar descriptorCount) (Data.init input) y
        (clientInitTime n T jStar) ∧
      y.regs 26 = depthBase ∧ y.regs 27 = targetPtrBase ∧ y.regs 28 = seedBase ∧
      y.regs 29 = frontier ∧ y.regs 30 = 3 + (pack W seed).length ∧
      y.regs 31 = answerPtrBase ∧ y.regs 32 = lagrangeWidth (firstTreeStage n) ∧
      y.mem targetPtrBase = rootBase ∧ BitsAt seedBase y.mem seed ∧
      BitsAt rootBase y.mem (record n i) ∧
      (∀ d < T.height, ∀ tag : Fin 7,
        y.mem (depthBase + 7 * d + tag.val) = clientLevelValues (firstTreeStage n) jStar d tag) ∧
      ∀ addr < depthBase, y.mem addr = (Data.init input : Data 36).mem addr := by
  intro input depthBase targetPtrBase answerPtrBase seedBase rootBase frontier hFit hBelow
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
  have haBound : ExecBounded W L readInitHeader x a 5 := by
    obtain ⟨steps, ht, he⟩ := ha
    exact ⟨steps, ht, read_init_header_bound he (by omega)⟩
  obtain ⟨b, hb, ⟨hbMem, _, hb1, hb2⟩, hbFrame⟩ :=
    TreeMain.execBounded_rename_post (L := L) (show stageBank.Injective from Fin.castLE_injective _) (by
      obtain ⟨b, hb, hPost⟩ :=
        RTwoTime.stage_code_exec_of_fits (a.comap stageBank) hn ha0 hNFit hPow
      exact ⟨b, ExecBounded.of_execWithin_regOnly (by decide) hb, hPost⟩)
  change b.mem = a.mem at hbMem
  change b.regs 1 = J at hb1
  change b.regs 2 = lagrangeWidth J at hb2
  have hb26 : b.regs 26 = depthBase := (hbFrame 26 (by decide)).trans ha26
  obtain ⟨c, hc, hc0, hc1, hc2, hc16, hc17, hc32, hcMem⟩ := initSetupInputs_execWithin b hW
  have hcBound : ExecBounded W L initSetupInputs b c 6 :=
    ExecBounded.of_execWithin_regOnly (by decide) hc
  have hc26 : c.regs 26 = depthBase := (hc.regs_eq (by decide)).trans hb26
  obtain ⟨d, hd, ⟨hdTable, hdMem, hd16, _, _⟩, hdFrame⟩ :=
    TreeMain.execBounded_rename_post (L := L) (show setupBank.Injective from Fin.castLE_injective _)
      (client_setup_execBounded (base := depthBase) T hStage
        (hc0.trans hb1) (hc1.trans hb2) hc2 hc16 (hc17.trans hb26)
        hTargetFit (show targetPtrBase ≤ L by omega) hDimensions hCounts hSeedFit)
  change (∀ addr, addr < depthBase ∨ targetPtrBase ≤ addr → d.mem addr = c.mem addr) at hdMem
  change d.regs 16 = seedLength J jStar T 0 at hd16
  have hd26 : d.regs 26 = depthBase := (hdFrame 26 (by decide)).trans hc26
  have hd32 : d.regs 32 = lagrangeWidth J := (hdFrame 32 (by decide)).trans (hc32.trans hb2)
  obtain ⟨e, he, he30, he16, heMem, heFrame⟩ := packed_word_count_code_exec_within
    (dst := 30) (len := 16) (width := 21) (rem := 22) (scratch := 23)
    (by decide) hW (hd16 ▸ hSeedFit)
  have heBound : ExecBounded W L (packedWordCountCode 30 16 21 22 23) d e 8 :=
    ExecBounded.of_execWithin_regOnly (by decide) he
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
  have hfBound : ExecBounded W L (initSeedInputs T.height descriptorCount) e f 12 := by
    obtain ⟨steps, ht, he⟩ := hf
    exact ⟨steps, ht, init_seed_inputs_bound he (by rw [hf27]; omega)⟩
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
    TreeMain.execBounded_rename_post (L := L) (show unpackBank.Injective from Fin.castLE_injective _)
      (unpack_execBounded seed (f.comap unpackBank) hW hf2
        (by change Fits W (f.regs 1 + seedLength J jStar T 0)
            rw [hf1]
            exact hFit.of_le hRootEnd)
        (by change f.regs 1 + seedLength J jStar T 0 ≤ L
            rw [hf1]
            exact hRootEnd.trans hBelow)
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
  have hhBound : ExecBounded W L initRecordInputs g h 4 := by
    obtain ⟨steps, ht, he⟩ := hh
    exact ⟨steps, ht, init_record_inputs_bound he (by omega)⟩
  have hIndexFit : Fits W i.val := hNFit.of_le i.isLt.le
  obtain ⟨y, hy, ⟨_, _, _, hyBits, hyMem⟩, hyFrame⟩ :=
    TreeMain.execBounded_rename_post (L := L) (show stageBank.Injective from Fin.castLE_injective _)
      (record_bits_execBounded (h.comap stageBank) hW
        (by change Fits W (h.regs 1 + h.regs 2); rw [hh1, hh2]; exact hFit)
        (by change Fits W (h.regs 0); rw [hh0]; exact hIndexFit)
        (by change h.regs 1 + h.regs 2 ≤ L; rw [hh1, hh2]; exact hBelow))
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
  · change ExecBounded W L (recordBitsCode.rename stageBank) h y (7 * h.regs 2 + 4) at hy
    rw [hh2] at hy
    unfold clientInitCode
    apply (haBound.seq (hb.seq (hcBound.seq (hd.seq (heBound.seq (hfBound.seq (hg.seq (hhBound.seq hy)))))))).mono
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

end DesignPIR.Lib.RTreeTime
