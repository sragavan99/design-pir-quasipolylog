import DesignPIR.Lib.RTwoTime.DirectSummaryPrepare
import DesignPIR.Lib.RTwoTime.DirectQueryOracle

/-! Evaluate one canonical cutoff query using its generated two-word entry stream. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit Summaries SummariesAlt TwoServers Tables

open private stage_le_cube one_le_stage_cube stage_small_le_pow stage_pow_le_slot
  query_cap_le_stage_cube branch_le_stage_cube
  entry_calls_le_stage_pow entry_instruction_cost_le stageBound_poly stageBound_mul
  stageBound_mono stageBound_add stageBound_const from DesignPIR.Lib.TwoServers.SummaryBounds

set_option autoImplicit false

private def summaryLocalBank : Fin 64 → Fin 83 := Fin.castLE (by decide)

private theorem summaryLocalBank_injective : Function.Injective summaryLocalBank :=
  Fin.castLE_injective (by decide)

/-- The bounded entry generator produces the canonical stream and preserves the evaluator stack.
The caller supplies the invariant for the generator inputs. -/
structure DirectSummaryGeneratorSpec {J jStar : ℕ} {labels : TruncationLabels J jStar}
    (W L time : ℕ) (ws : TwoSummaryWorkspace)
    (construction : TruncationConstruction labels) (η : Fin labels.count)
    (ready : (ℕ → ℕ) → Prop) (gen : Code Basis.standard 64) : Prop where
  exec : ∀ (x : Data 64) (ν : Fin (truncationBlocks J jStar))
      (u : lagrangeQueryDictionary jStar),
    ready x.mem → x.regs 0 = jStar → x.regs 1 = J → x.regs 2 = ν.val →
    x.regs 3 = finsetPositionMask u.val → x.regs 4 = ws.tree → x.regs 5 = ws.moduli →
    x.regs 6 = ws.descriptors → x.regs 7 = ws.frames → x.regs 8 = ws.stream →
    let stream := entryStream (pathEntryPlan construction η ν u.val) 0
    let words := 8 * stream.length
    ∃ y, ExecBounded W L gen x y time ∧
      y.regs 9 = ws.stream + words ∧ Fits W (ws.stream + words) ∧ ws.stream + words ≤ L ∧
      DisjointWords ws.stack ws.stackWords ws.stream words ∧ DirectEntryStreamAt W y ws.stream stream ∧
      FrameWords x y ws.scratch ws.scratchWords ∧
      (∀ k < ws.stackWords, y.mem (ws.stack + k) = x.mem (ws.stack + k))

private def summaryGeneratorArgs (jStar : ℕ) : Code Basis.standard 83 :=
  .seq (.op (.const 0 jStar)) <|
  .seq (.op (.copy 1 76)) <|
  .seq (.op (.copy 2 64)) <|
  .seq (.op (.copy 3 79)) <|
  .seq (.op (.copy 4 66)) <|
  .seq (.op (.copy 5 67)) <|
  .seq (.op (.copy 6 68)) <|
  .seq (.op (.copy 7 69)) <|
  .op (.copy 8 70)

private def summaryInterpreterArgs : Code Basis.standard 83 :=
  .seq (.op (.copy 0 70)) <|
  .seq (.op (.copy 1 9)) <|
  .seq (.op (.copy 2 71)) <|
  .seq (.op (.copy 32 77)) <|
  .seq (.op (.copy 33 78)) <|
  .seq (.op (.copy 35 65)) <|
  .seq (.op (.copy 36 75)) <|
  .seq (.op (.const 63 0))
    (.op (.copy 39 82))

/-- Generate and evaluate one canonical summary entry using the two-word query mask. -/
def directSummaryEntryEval (jStar : ℕ) (gen : Code Basis.standard 64) : Code Basis.standard 83 :=
  .seq (summaryGeneratorArgs jStar) <|
    .seq (gen.rename summaryLocalBank) <|
    .seq summaryInterpreterArgs ((directEntryInterpreterCode directQueryOracleCode directQueryOracleSlots).rename summaryLocalBank)

/-- The bounded loop costs for one entry, including the generator and interpreter setup. -/
def directSummaryEvalTime (J jStar genTime : ℕ) : ℕ :=
  let branch := (J - jStar) + loweringCount jStar (J - jStar)
  let calls := (2 * J) ^ (J ^ 2 / 2)
  genTime + ((branch + 1) * calls * entryInstructionCost J +
    calls * directQueryOracleCost (lagrangeWidth J) (lagrangeQueryCap J) + 6) + 18

private def summaryGeneratorInput (jStar : ℕ) (x : Data 83) : Data 83 :=
  ((((((((x.set 0 jStar).set 1 (x.regs 76)).set 2 (x.regs 64)).set 3 (x.regs 79)).set
    4 (x.regs 66)).set 5 (x.regs 67)).set 6 (x.regs 68)).set 7 (x.regs 69)).set 8 (x.regs 70)

private theorem summaryGeneratorArgs_exec {W L jStar : ℕ} {x : Data 83} (hf : Fits W jStar) :
    ExecBounded W L (summaryGeneratorArgs jStar) x (summaryGeneratorInput jStar x) 9 := by
  apply ExecBounded.of_execWithin_regOnly (by simp [summaryGeneratorArgs, IsRegOnlyCode, IsRegOnlyOp])
  unfold summaryGeneratorArgs summaryGeneratorInput
  wram_exec [hf]

private def summaryInterpreterInput (x : Data 83) : Data 83 :=
  ((((((((x.set 0 (x.regs 70)).set 1 (x.regs 9)).set 2 (x.regs 71)).set 32 (x.regs 77)).set
    33 (x.regs 78)).set 35 (x.regs 65)).set 36 (x.regs 75)).set 63 0).set 39 (x.regs 82)

private theorem summaryInterpreterArgs_exec {W L : ℕ} {x : Data 83} :
    ExecBounded W L summaryInterpreterArgs x (summaryInterpreterInput x) 9 := by
  apply ExecBounded.of_execWithin_regOnly (by simp [summaryInterpreterArgs, IsRegOnlyCode, IsRegOnlyOp])
  unfold summaryInterpreterArgs summaryInterpreterInput
  have hf : Fits W 0 := Nat.two_pow_pos W
  wram_exec [hf]

/-- The entry interpreter and the packed query use disjoint intervals below the frontier. -/
structure DirectSummaryEvalBounds (W L J jStar : ℕ) (ws : TwoSummaryWorkspace)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) : Prop where
  cutoff : 1 ≤ jStar
  cutoffFits : Fits W jStar
  positive : 0 < W
  width : lagrangeWidth J ≤ 2 * W
  degree : stageFieldDegree J < W
  cap : Fits W (lagrangeQueryCap J)
  table : Fits W (2 * (lagrangeWidth J + 1) *
    TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J))
  queryFits : Fits W (ws.query + (WordRAM.pack W q).length)
  queryBelow : ws.query + (WordRAM.pack W q).length ≤ L
  queryStack : DisjointWords ws.query (WordRAM.pack W q).length ws.stack ws.stackWords
  stackSize : 2 * ((J - jStar) + loweringCount jStar (J - jStar)) + 1 ≤ ws.stackWords
  stackFits : Fits W (ws.stack + ws.stackWords)
  stackBelow : ws.stack + ws.stackWords ≤ L
  stackStart : ws.scratch ≤ ws.stack
  stackEnd : ws.stack + ws.stackWords ≤ ws.scratch + ws.scratchWords
  scratchQuery : DisjointWords ws.scratch ws.scratchWords ws.query (WordRAM.pack W q).length

/-- The standard summary allocation encloses the stack and the arithmetic bounds
for the direct evaluator. The packed query ends before the summary output. -/
theorem directSummaryEvalBounds_of_workspace {W L J jStar base tree positions : ℕ}
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) (hCut : 1 ≤ jStar) (hJ : jStar ≤ J)
    (hWidth : lagrangeWidth J ≤ 2 * W) (hDegree : stageFieldDegree J < W)
    (hQuery : 3 + (WordRAM.pack W q).length ≤ base)
    (hFit : Fits W (twoSummaryWorkspaceEnd J jStar base))
    (hBelow : twoSummaryWorkspaceEnd J jStar base ≤ L) :
    DirectSummaryEvalBounds W L J jStar (twoSummaryWorkspace J jStar base tree positions) q := by
  let slot := twoSummarySlotWords J
  let outEnd := base + truncationBlocks J jStar
  let last := twoSummaryWorkspaceEnd J jStar base
  have hJ₁ := hCut.trans hJ
  have hBase : base ≤ last := by dsimp only [last, twoSummaryWorkspaceEnd]; omega
  have hSlot : slot ≤ last := by dsimp only [last, twoSummaryWorkspaceEnd, slot]; omega
  have hStack : outEnd + 3 * slot + slot ≤ last := by
    dsimp only [last, twoSummaryWorkspaceEnd, outEnd, slot]
    omega
  have hCutFit : Fits W jStar :=
    hFit.of_le ((Nat.le_succ_of_le hJ).trans ((twoSummary_moduli_le_slot hJ₁).trans hSlot))
  have hCapFit : Fits W (lagrangeQueryCap J) :=
    hFit.of_le (((stage_small_le_pow 2 (query_cap_le_stage_cube hJ₁)).trans
      (stage_pow_le_slot (by omega) le_rfl)).trans hSlot)
  refine
    { cutoff := hCut
      cutoffFits := hCutFit
      positive := Nat.zero_lt_of_lt hDegree
      width := hWidth
      degree := hDegree
      cap := hCapFit
      table := hFit.of_le ((twoSummary_table_arithmetic_le_slot hJ₁).trans hSlot)
      queryFits := hFit.of_le (hQuery.trans hBase)
      queryBelow := hQuery.trans (hBase.trans hBelow)
      queryStack := Or.inl (hQuery.trans (by change base ≤ outEnd + 3 * slot; dsimp [outEnd]; omega))
      stackSize := twoSummary_stack_le_slot hJ₁ hJ
      stackFits := hFit.of_le hStack
      stackBelow := hStack.trans hBelow
      stackStart := by change outEnd ≤ outEnd + 3 * slot; omega
      stackEnd := by change outEnd + 3 * slot + slot ≤ outEnd + 4 * slot; omega
      scratchQuery := Or.inr (hQuery.trans (Nat.le_add_right ..)) }

private theorem summaryGeneratorArgs_frame {W L jStar : ℕ} {x : Data 83} (hf : Fits W jStar)
    (i : Fin 83) (hi : 64 ≤ i.val) :
    (summaryGeneratorInput jStar x).regs i = x.regs i := by
  apply (summaryGeneratorArgs_exec (L := L) hf).toExecWithin.regs_eq
  have hn : ∀ k : Fin 83, k.val < 64 → i ≠ k := fun k hk h => by
    have he := congrArg Fin.val h
    omega
  let hp (k : Fin 83) (hk : k.val < 64) : some k ≠ some i :=
    fun h => hn k hk (Option.some.inj h).symm
  exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide),
    hp 5 (by decide), hp 6 (by decide), hp 7 (by decide), hp 8 (by decide)⟩

private theorem summaryInterpreterArgs_frame {W L : ℕ} {x : Data 83}
    (i : Fin 83) (hi : 64 ≤ i.val) :
    (summaryInterpreterInput x).regs i = x.regs i := by
  apply (summaryInterpreterArgs_exec (W := W) (L := L) (x := x)).toExecWithin.regs_eq
  have hn : ∀ k : Fin 83, k.val < 64 → i ≠ k := fun k hk h => by
    have he := congrArg Fin.val h
    omega
  let hp (k : Fin 83) (hk : k.val < 64) : some k ≠ some i :=
    fun h => hn k hk (Option.some.inj h).symm
  exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 32 (by decide), hp 33 (by decide),
    hp 35 (by decide), hp 36 (by decide), hp 63 (by decide), hp 39 (by decide)⟩

set_option maxHeartbeats 800000 in
private theorem direct_summary_entry_eval_exec {W L J jStar genTime : ℕ} {ws : TwoSummaryWorkspace}
    {labels : TruncationLabels J jStar} {construction : TruncationConstruction labels}
    {η : Fin labels.count} {ready : (ℕ → ℕ) → Prop}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {mask word : ℕ} {x : Data 83}
    {gen : Code Basis.standard 64}
    (hgen : DirectSummaryGeneratorSpec W L genTime ws construction η ready gen)
    (hb : DirectSummaryEvalBounds W L J jStar ws q)
    (ν : Fin (truncationBlocks J jStar)) (u : lagrangeQueryDictionary jStar) (z : Bits (lagrangeWidth J))
    (hfixed : DirectSummaryFixed (J := J) W ws mask word x) (hready : ready x.mem)
    (hpacked : Block.HoldsList ws.query (WordRAM.pack W q) x.mem)
    (hstack : ∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k)))
    (hν : x.regs 64 = ν.val) (hu : x.regs 79 = finsetPositionMask u.val)
    (hzLo : x.regs 65 = (TwoBuild.bitCode z).val % 2 ^ W)
    (hzHi : x.regs 82 = (TwoBuild.bitCode z).val / 2 ^ W) :
    ∃ y, ExecBounded W L (directSummaryEntryEval jStar gen) x y (directSummaryEvalTime J jStar genTime) ∧
      y.regs 3 = stageWord jStar ((pathEntryPlan construction η ν u.val).eval
        (cast (congrArg StageEntries construction.stage_eq.symm)
          (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z)))) ∧
      DirectSummaryFixed (J := J) W ws mask word y ∧ FrameWords x y ws.scratch ws.scratchWords ∧
      (∀ k < ws.stackWords, Fits W (y.mem (ws.stack + k))) := by
  let a := summaryGeneratorInput jStar x
  let stream := entryStream (pathEntryPlan construction η ν u.val) 0
  let words := 8 * stream.length
  have ha := summaryGeneratorArgs_exec (L := L) (x := x) hb.cutoffFits
  have hfixed' := hfixed.legacy
  obtain ⟨h66, h67, h68, h69, h70, h71, _, _, _, h75, h76, h77, h78⟩ := hfixed'
  change x.regs 66 = _ at h66
  change x.regs 67 = _ at h67
  change x.regs 68 = _ at h68
  change x.regs 69 = _ at h69
  change x.regs 70 = _ at h70
  change x.regs 71 = _ at h71
  change x.regs 75 = _ at h75
  change x.regs 76 = _ at h76
  change x.regs 77 = _ at h77
  change x.regs 78 = _ at h78
  obtain ⟨b, hbExec, ⟨hbEnd, hbFit, hbBelow, hbSep, hbStream, hbFrame, hbStack⟩, hbRegs⟩ :=
    TreeMain.execBounded_rename_post (f := summaryLocalBank) (x := a)
      summaryLocalBank_injective
      (Q := fun t => t.regs 9 = ws.stream + words ∧ Fits W (ws.stream + words) ∧
        ws.stream + words ≤ L ∧ DisjointWords ws.stack ws.stackWords ws.stream words ∧
        DirectEntryStreamAt W t ws.stream stream ∧ FrameWords (a.comap summaryLocalBank) t ws.scratch ws.scratchWords ∧
        ∀ k < ws.stackWords, t.mem (ws.stack + k) = x.mem (ws.stack + k)) (by
      apply hgen.exec (a.comap summaryLocalBank) ν u hready
      · change a.regs 0 = _; wram_simp [a, summaryGeneratorInput]
      · change a.regs 1 = _; wram_simp [a, summaryGeneratorInput, h76]
      · change a.regs 2 = _; wram_simp [a, summaryGeneratorInput, hν]
      · change a.regs 3 = _; wram_simp [a, summaryGeneratorInput, hu]
      · change a.regs 4 = _; wram_simp [a, summaryGeneratorInput, h66]
      · change a.regs 5 = _; wram_simp [a, summaryGeneratorInput, h67]
      · change a.regs 6 = _; wram_simp [a, summaryGeneratorInput, h68]
      · change a.regs 7 = _; wram_simp [a, summaryGeneratorInput, h69]
      · change a.regs 8 = _; wram_simp [a, summaryGeneratorInput, h70])
  have hbf (i : Fin 83) (hi : 64 ≤ i.val) : b.regs i = x.regs i := by
    refine (hbRegs i ?_).trans (summaryGeneratorArgs_frame (W := W) (L := L) hb.cutoffFits i hi)
    intro k he
    have hval : k.val = i.val := congrArg Fin.val he
    have := k.isLt
    omega
  let c := summaryInterpreterInput b
  have hc := summaryInterpreterArgs_exec (W := W) (L := L) (x := b)
  have hcPacked : Block.HoldsList ws.query (WordRAM.pack W q) c.mem :=
    hpacked.frame fun a' hlow hhigh => hbFrame a' (by
      have hsep := hb.scratchQuery
      unfold DisjointWords at hsep
      unfold OutsideWords
      omega)
  have hcStack (k : ℕ) (hk : k < ws.stackWords) : Fits W (c.mem (ws.stack + k)) := by
    change Fits W (b.mem (ws.stack + k))
    exact ((show b.mem (ws.stack + k) = x.mem (ws.stack + k) from hbStack k hk).symm ▸ hstack k hk)
  have htop := construction.stage_eq
  have horacle : DirectEntryOracleSpecBounded W L (2 * (jStar + (J - jStar)) ^ 2)
      (directQueryOracleCost (lagrangeWidth J) (lagrangeQueryCap J)) 0 0 ws.stack ws.stackWords
      directQueryOracleCode directQueryOracleSlots
      (cast (congrArg StageEntries htop.symm)
        (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z)))
      (DirectQueryOracleState W J ws.query 0 z q) := by
    generalize he : jStar + (J - jStar) = top at htop ⊢
    clear he
    subst top
    exact direct_query_oracle_specBounded (cap := 2 * J ^ 2) (saved := 0) (oracleBase := 0) (oracleWords := 0)
      z q hb.positive hb.width hb.cap hb.table hb.queryFits hb.queryBelow hb.queryStack
  have hCall : DirectQueryOracleState W J ws.query 0 z q
      ((c.comap summaryLocalBank).comap (entryOracleBank 32)) := by
    have h65 := (hbf 65 (by decide)).trans hzLo
    have h82 := (hbf 82 (by decide)).trans hzHi
    have h75' := (hbf 75 (by decide)).trans h75
    have h77' := (hbf 77 (by decide)).trans h77
    have h78' := (hbf 78 (by decide)).trans h78
    have h35 : c.regs 35 = (TwoBuild.bitCode z).val % 2 ^ W := by
      wram_simp [c, summaryInterpreterInput, h65]
    have h39 : c.regs 39 = (TwoBuild.bitCode z).val / 2 ^ W := by
      wram_simp [c, summaryInterpreterInput, h82]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hcPacked, ?_⟩
    · change c.regs 32 = _; wram_simp [c, summaryInterpreterInput, h77']
    · change c.regs 33 = _; wram_simp [c, summaryInterpreterInput, h78']
    · change RAddr.twoWordValue W (c.regs 35) (c.regs 39) = _
      rw [h35, h39, RAddr.twoWordValue_split]
    · change Fits W (c.regs 35)
      rw [h35]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · change Fits W (c.regs 39)
      rw [h39]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← pow_add, ← two_mul]
      exact (TwoBuild.bitCode z).isLt.trans_le (Nat.pow_le_pow_right two_pos hb.width)
    · change c.regs 36 = _; wram_simp [c, summaryInterpreterInput, h75']
    · change c.regs 63 = _; wram_simp [c, summaryInterpreterInput]
  have hcCursor : (c.comap summaryLocalBank).regs EntryRegs.cursor = ws.stream := by
    change c.regs 0 = ws.stream
    wram_simp [c, summaryInterpreterInput, (hbf 70 (by decide)).trans h70]
  have hcStackBase : (c.comap summaryLocalBank).regs EntryRegs.stackBase = ws.stack := by
    change c.regs 2 = ws.stack
    wram_simp [c, summaryInterpreterInput, (hbf 71 (by decide)).trans h71]
  have hcEnd : (c.comap summaryLocalBank).regs EntryRegs.streamEnd = ws.stream + words := by
    change c.regs 1 = ws.stream + words
    have hend : b.regs 9 = ws.stream + words := hbEnd
    wram_simp [c, summaryInterpreterInput, hend]
  have hcap : u.val.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp u.property).2
  obtain ⟨y, hy, ⟨hyValue, hyFrame, hyStack⟩, hyRegs⟩ :=
    TreeMain.execBounded_rename_post (f := summaryLocalBank) (x := c)
      summaryLocalBank_injective
      (Q := fun t => t.regs 3 = stageWord jStar ((pathEntryPlan construction η ν u.val).eval
        (cast (congrArg StageEntries htop.symm)
          (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z)))) ∧
        EntryFrame ws.stack ws.stackWords 0 0 (c.comap summaryLocalBank) t ∧
        ∀ k < ws.stackWords, Fits W (t.mem (ws.stack + k))) (by
      obtain ⟨t, ht, hv, _, hf, _, _, hs⟩ :=
        direct_entry_path_plan_interpreter_execBounded construction η ν u.val hb.cutoff hcap
          horacle (by simpa only [htop] using hb.degree) hb.stackSize hcCursor hcStackBase
          hb.stackFits hb.stackBelow (Or.inl (Nat.zero_le _)) hcStack hCall
          ⟨hcEnd, hbFit, hbBelow, hbSep, Or.inl (Nat.zero_le _), hbStream⟩
      exact ⟨t, ht, hv, hf, hs⟩)
  refine ⟨y, (ha.seq (hbExec.seq (hc.seq hy))).mono ?_, hyValue, hfixed.of_frame ?_, ?_, hyStack⟩
  · rw [htop]
    simp only [directSummaryEvalTime]
    omega
  · intro i hi _ _
    refine (hyRegs i ?_).trans ((summaryInterpreterArgs_frame (W := W) (L := L) i (by omega)).trans (hbf i (by omega)))
    intro k he
    have hval : k.val = i.val := congrArg Fin.val he
    have := k.isLt
    omega
  · intro p hp
    have hs := hb.stackStart
    have he := hb.stackEnd
    refine (hyFrame p ?_ (Or.inr (Nat.zero_le _))).trans (hbFrame p hp)
    unfold OutsideWords at *
    omega

/-- Supply the canonical bounded summary evaluator from a generator for the same pair. -/
theorem directSummaryEntryEval_spec {W L J jStar genTime : ℕ} {ws : TwoSummaryWorkspace}
    {T : TwoBuild.Truncation J jStar} {p : TabulationPair F2 T.labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop}
    {gen : Code Basis.standard 64}
    (hgen : DirectSummaryGeneratorSpec W L genTime ws T.construction p.1 ready gen)
    (hb : DirectSummaryEvalBounds W L J jStar ws q) :
    DirectSummaryEvalSpec W L (directSummaryEvalTime J jStar genTime) ws T p q ready
      (directSummaryEntryEval jStar gen) :=
  ⟨fun _x ν u z hfixed hready hpacked hstack hν hu hzLo hzHi =>
    direct_summary_entry_eval_exec hgen hb ν u z hfixed hready hpacked hstack hν hu hzLo hzHi⟩

/-- The word-width independent interpreter work adds a fixed cubic exponent to
any stage-power budget for the generator. -/
theorem directSummaryEvalTime_le_stage_pow {J jStar genTime C m : ℕ}
    (hCut : 1 ≤ jStar) (hJ : jStar ≤ J) (hGen : genTime ≤ 2 ^ (C * J ^ m)) :
    directSummaryEvalTime J jStar genTime ≤ 2 ^ ((C + 23) * J ^ max 3 m) := by
  let branch := (J - jStar) + loweringCount jStar (J - jStar)
  let calls := (2 * J) ^ (J ^ 2 / 2)
  let work := (branch + 1) * calls * entryInstructionCost J
  let query := calls * directQueryOracleCost (lagrangeWidth J) (lagrangeQueryCap J)
  let stagePower := J ^ max 3 m
  have hJ₁ := hCut.trans hJ
  have hBranch : branch ≤ 2 * J ^ 3 := branch_le_stage_cube hJ₁ hJ
  have hCube := one_le_stage_cube hJ₁
  have hRows : branch + 1 ≤ 2 ^ (5 * J ^ 3) :=
    stageBound_poly (k := 2) (m := 3) hJ₁ (show 3 ≤ 2 ^ 2 by decide) (by omega)
  have hWork : work ≤ 2 ^ (19 * J ^ 3) :=
    stageBound_mul (stageBound_mul hRows (entry_calls_le_stage_pow hJ₁))
      (entry_instruction_cost_le hJ₁)
  have hOracle : directQueryOracleCost (lagrangeWidth J) (lagrangeQueryCap J) ≤ 2 ^ (11 * J ^ 3) :=
    (directQueryOracleCost_le_stage_pow hJ₁).trans (Nat.pow_le_pow_right two_pos (by
      have := stage_le_cube hJ₁
      omega))
  have hQuery : query ≤ 2 ^ (13 * J ^ 3) :=
    stageBound_mul (entry_calls_le_stage_pow hJ₁) hOracle
  have hWorkQuery : work + query ≤ 2 ^ (20 * J ^ 3) :=
    stageBound_add hJ₁ hWork (stageBound_mono hQuery (by decide))
  have hInterpret : work + query + 24 ≤ 2 ^ (21 * J ^ 3) :=
    stageBound_add hJ₁ hWorkQuery (stageBound_const hJ₁ (show 24 ≤ 2 ^ 20 by decide))
  have hGenExp : C * J ^ m ≤ (C + 22) * stagePower :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hJ₁ (le_max_right _ _))
  have hInterpExp : 21 * J ^ 3 ≤ (C + 22) * stagePower :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hJ₁ (le_max_left _ _))
  have hPos : 1 ≤ stagePower := Nat.one_le_pow _ _ hJ₁
  change genTime + (work + query + 6) + 18 ≤ 2 ^ ((C + 23) * stagePower)
  calc
    _ = genTime + (work + query + 24) := by omega
    _ ≤ 2 ^ ((C + 22) * stagePower) + 2 ^ ((C + 22) * stagePower) :=
      Nat.add_le_add (hGen.trans (Nat.pow_le_pow_right two_pos hGenExp))
        (hInterpret.trans (Nat.pow_le_pow_right two_pos hInterpExp))
    _ = 2 ^ ((C + 22) * stagePower + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by
      have h : (C + 23) * stagePower = (C + 22) * stagePower + stagePower := by ring
      rw [h]
      exact Nat.add_le_add_left hPos _)

end DesignPIR.Lib.RTwoTime
