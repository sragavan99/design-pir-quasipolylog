import DesignPIR.Lib.TwoServers.QueryOracle
import DesignPIR.Lib.TwoBuild.Construction
import DesignPIR.Lib.SummariesAlt.SummaryWords
import DesignPIR.Lib.SummariesAlt.TraceGeometryAgreement
import DesignPIR.Lib.SummariesAlt.EmitPathGeometry

/-! Construct the common terminal summary array for the online and direct servers. -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables

set_option autoImplicit false

/-- The callback's fixed addresses and their scratch-region extents. -/
structure TwoSummaryWorkspace where
  tree : ℕ
  moduli : ℕ
  descriptors : ℕ
  frames : ℕ
  stream : ℕ
  stack : ℕ
  positions : ℕ
  query : ℕ
  scratch : ℕ
  scratchWords : ℕ
  stackWords : ℕ

private def summaryGeneratorBank : Fin 50 → Fin 80 := Fin.castLE (by decide)
private def summaryInterpreterBank : Fin 64 → Fin 80 := Fin.castLE (by decide)

/-- The bounded entry generator produces the canonical stream and preserves the evaluator stack.
The caller supplies the invariant for the generator inputs. -/
structure TwoSummaryGeneratorSpec {J jStar : ℕ} {labels : TruncationLabels J jStar}
    (W L time : ℕ) (ws : TwoSummaryWorkspace)
    (construction : TruncationConstruction labels) (η : Fin labels.count)
    (ready : (ℕ → ℕ) → Prop) : Prop where
  exec : ∀ (x : Data 50) (ν : Fin (truncationBlocks J jStar))
      (u : lagrangeQueryDictionary jStar),
    ready x.mem → x.regs 0 = jStar → x.regs 1 = J → x.regs 2 = ν.val →
    x.regs 3 = finsetPositionMask u.val → x.regs 4 = ws.tree → x.regs 5 = ws.moduli →
    x.regs 6 = ws.descriptors → x.regs 7 = ws.frames → x.regs 8 = ws.stream →
    let stream := entryStream (pathEntryPlan construction η ν u.val) 0
    let words := 8 * stream.length
    ∃ y, ExecBounded W L entryGeneratorCode x y time ∧
      y.regs 9 = ws.stream + words ∧ Fits W (ws.stream + words) ∧ ws.stream + words ≤ L ∧
      DisjointWords ws.stack ws.stackWords ws.stream words ∧ EntryStreamAt y ws.stream stream ∧
      FrameWords x y ws.scratch ws.scratchWords ∧
      (∀ k < ws.stackWords, y.mem (ws.stack + k) = x.mem (ws.stack + k))

private def summaryGeneratorArgs (jStar : ℕ) : Code Basis.standard 80 :=
  .seq (.op (.const 0 jStar)) <|
  .seq (.op (.copy 1 76)) <|
  .seq (.op (.copy 2 64)) <|
  .seq (.op (.copy 3 79)) <|
  .seq (.op (.copy 4 66)) <|
  .seq (.op (.copy 5 67)) <|
  .seq (.op (.copy 6 68)) <|
  .seq (.op (.copy 7 69)) <|
  .op (.copy 8 70)

private def summaryInterpreterArgs : Code Basis.standard 80 :=
  .seq (.op (.copy 0 70)) <|
  .seq (.op (.copy 1 9)) <|
  .seq (.op (.copy 2 71)) <|
  .seq (.op (.copy 32 77)) <|
  .seq (.op (.copy 33 78)) <|
  .seq (.op (.copy 35 65)) <|
  .seq (.op (.copy 36 75)) <|
  .op (.const 63 0)

private def summaryEntryEval (jStar : ℕ) : Code Basis.standard 80 :=
  .seq (summaryGeneratorArgs jStar) <|
    .seq (entryGeneratorCode.rename summaryGeneratorBank) <|
    .seq summaryInterpreterArgs ((entryInterpreterCode queryOracleCode queryOracleSlots).rename summaryInterpreterBank)

private def summaryEvalTime (J jStar genTime : ℕ) : ℕ :=
  let branch := (J - jStar) + loweringCount jStar (J - jStar)
  let calls := (2 * J) ^ (J ^ 2 / 2)
  genTime + ((branch + 1) * calls * entryInstructionCost J +
    calls * queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J) + 6) + 17

private def summaryGeneratorInput (jStar : ℕ) (x : Data 80) : Data 80 :=
  ((((((((x.set 0 jStar).set 1 (x.regs 76)).set 2 (x.regs 64)).set 3 (x.regs 79)).set
    4 (x.regs 66)).set 5 (x.regs 67)).set 6 (x.regs 68)).set 7 (x.regs 69)).set 8 (x.regs 70)

private theorem summaryGeneratorArgs_exec {W L jStar : ℕ} {x : Data 80} (hf : Fits W jStar) :
    ExecBounded W L (summaryGeneratorArgs jStar) x (summaryGeneratorInput jStar x) 9 := by
  apply ExecBounded.of_execWithin_regOnly (by simp [summaryGeneratorArgs, IsRegOnlyCode, IsRegOnlyOp])
  unfold summaryGeneratorArgs summaryGeneratorInput
  wram_exec [hf]

private def summaryInterpreterInput (x : Data 80) : Data 80 :=
  (((((((x.set 0 (x.regs 70)).set 1 (x.regs 9)).set 2 (x.regs 71)).set 32 (x.regs 77)).set
    33 (x.regs 78)).set 35 (x.regs 65)).set 36 (x.regs 75)).set 63 0

private theorem summaryInterpreterArgs_exec {W L : ℕ} {x : Data 80} :
    ExecBounded W L summaryInterpreterArgs x (summaryInterpreterInput x) 8 := by
  apply ExecBounded.of_execWithin_regOnly (by simp [summaryInterpreterArgs, IsRegOnlyCode, IsRegOnlyOp])
  unfold summaryInterpreterArgs summaryInterpreterInput
  have hf : Fits W 0 := Nat.two_pow_pos W
  wram_exec [hf]

def TwoSummaryFixed {J : ℕ} (ws : TwoSummaryWorkspace)
    (sharedMask sharedWord : ℕ) (x : Data 80) : Prop :=
  x.regs 66 = ws.tree ∧ x.regs 67 = ws.moduli ∧ x.regs 68 = ws.descriptors ∧
  x.regs 69 = ws.frames ∧ x.regs 70 = ws.stream ∧ x.regs 71 = ws.stack ∧
  x.regs 72 = ws.positions ∧ x.regs 73 = sharedMask ∧ x.regs 74 = sharedWord ∧
  x.regs 75 = ws.query ∧ x.regs 76 = J ∧ x.regs 77 = lagrangeWidth J ∧
  x.regs 78 = lagrangeQueryCap J

private theorem TwoSummaryFixed.of_frame {J : ℕ} {ws : TwoSummaryWorkspace} {mask word : ℕ}
    {x y : Data 80} (hx : TwoSummaryFixed (J := J) ws mask word x)
    (h : ∀ i : Fin 80, 66 ≤ i.val → y.regs i = x.regs i) :
    TwoSummaryFixed (J := J) ws mask word y := by
  simpa only [TwoSummaryFixed, h _ (by decide : 66 ≤ (66 : Fin 80).val),
    h _ (by decide : 66 ≤ (67 : Fin 80).val), h _ (by decide : 66 ≤ (68 : Fin 80).val),
    h _ (by decide : 66 ≤ (69 : Fin 80).val), h _ (by decide : 66 ≤ (70 : Fin 80).val),
    h _ (by decide : 66 ≤ (71 : Fin 80).val), h _ (by decide : 66 ≤ (72 : Fin 80).val),
    h _ (by decide : 66 ≤ (73 : Fin 80).val), h _ (by decide : 66 ≤ (74 : Fin 80).val),
    h _ (by decide : 66 ≤ (75 : Fin 80).val), h _ (by decide : 66 ≤ (76 : Fin 80).val),
    h _ (by decide : 66 ≤ (77 : Fin 80).val), h _ (by decide : 66 ≤ (78 : Fin 80).val)] using hx

/-- The entry interpreter and the packed query use disjoint intervals below the frontier. -/
structure TwoSummaryEvalBounds (W L J jStar : ℕ) (ws : TwoSummaryWorkspace)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) : Prop where
  cutoff : 1 ≤ jStar
  cutoffFits : Fits W jStar
  width : lagrangeWidth J ≤ W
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

private theorem summaryGeneratorArgs_frame {W L jStar : ℕ} {x : Data 80} (hf : Fits W jStar)
    (i : Fin 80) (hi : 64 ≤ i.val) :
    (summaryGeneratorInput jStar x).regs i = x.regs i := by
  apply (summaryGeneratorArgs_exec (L := L) hf).toExecWithin.regs_eq
  have hn : ∀ k : Fin 80, k.val < 64 → i ≠ k := fun k hk h => by
    have he := congrArg Fin.val h
    omega
  let hp (k : Fin 80) (hk : k.val < 64) : some k ≠ some i :=
    fun h => hn k hk (Option.some.inj h).symm
  exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide),
    hp 5 (by decide), hp 6 (by decide), hp 7 (by decide), hp 8 (by decide)⟩

private theorem summaryInterpreterArgs_frame {W L : ℕ} {x : Data 80}
    (i : Fin 80) (hi : 64 ≤ i.val) :
    (summaryInterpreterInput x).regs i = x.regs i := by
  apply (summaryInterpreterArgs_exec (W := W) (L := L) (x := x)).toExecWithin.regs_eq
  have hn : ∀ k : Fin 80, k.val < 64 → i ≠ k := fun k hk h => by
    have he := congrArg Fin.val h
    omega
  let hp (k : Fin 80) (hk : k.val < 64) : some k ≠ some i :=
    fun h => hn k hk (Option.some.inj h).symm
  exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hp 32 (by decide), hp 33 (by decide),
    hp 35 (by decide), hp 36 (by decide), hp 63 (by decide)⟩

private theorem summaryEntryEval_exec {W L J jStar genTime : ℕ} {ws : TwoSummaryWorkspace}
    {labels : TruncationLabels J jStar} {construction : TruncationConstruction labels}
    {η : Fin labels.count} {ready : (ℕ → ℕ) → Prop}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {mask word : ℕ} {x : Data 80}
    (hgen : TwoSummaryGeneratorSpec W L genTime ws construction η ready)
    (hb : TwoSummaryEvalBounds W L J jStar ws q)
    (ν : Fin (truncationBlocks J jStar)) (u : lagrangeQueryDictionary jStar) (z : Bits (lagrangeWidth J))
    (hfixed : TwoSummaryFixed (J := J) ws mask word x) (hready : ready x.mem)
    (hpacked : Block.HoldsList ws.query (WordRAM.pack W q) x.mem)
    (hstack : ∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k)))
    (hν : x.regs 64 = ν.val) (hu : x.regs 79 = finsetPositionMask u.val)
    (hz : x.regs 65 = (TwoBuild.bitCode z).val) :
    ∃ y, ExecBounded W L (summaryEntryEval jStar) x y (summaryEvalTime J jStar genTime) ∧
      y.regs 3 = stageWord jStar ((pathEntryPlan construction η ν u.val).eval
        (cast (congrArg StageEntries construction.stage_eq.symm)
          (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z)))) ∧
      TwoSummaryFixed (J := J) ws mask word y ∧ FrameWords x y ws.scratch ws.scratchWords ∧
      (∀ k < ws.stackWords, Fits W (y.mem (ws.stack + k))) := by
  let a := summaryGeneratorInput jStar x
  let stream := entryStream (pathEntryPlan construction η ν u.val) 0
  let words := 8 * stream.length
  have ha := summaryGeneratorArgs_exec (L := L) (x := x) hb.cutoffFits
  have hfixed' := hfixed
  obtain ⟨h66, h67, h68, h69, h70, h71, _, _, _, h75, h76, h77, h78⟩ := hfixed'
  obtain ⟨b, hbExec, ⟨hbEnd, hbFit, hbBelow, hbSep, hbStream, hbFrame, hbStack⟩, hbRegs⟩ :=
    TreeMain.execBounded_rename_post (f := summaryGeneratorBank) (x := a)
      (by decide : Function.Injective summaryGeneratorBank)
      (Q := fun t => t.regs 9 = ws.stream + words ∧ Fits W (ws.stream + words) ∧
        ws.stream + words ≤ L ∧ DisjointWords ws.stack ws.stackWords ws.stream words ∧
        EntryStreamAt t ws.stream stream ∧ FrameWords (a.comap summaryGeneratorBank) t ws.scratch ws.scratchWords ∧
        ∀ k < ws.stackWords, t.mem (ws.stack + k) = x.mem (ws.stack + k)) (by
      apply hgen.exec (a.comap summaryGeneratorBank) ν u hready
      · change a.regs 0 = _; wram_simp [a, summaryGeneratorInput]
      · change a.regs 1 = _; wram_simp [a, summaryGeneratorInput, h76]
      · change a.regs 2 = _; wram_simp [a, summaryGeneratorInput, hν]
      · change a.regs 3 = _; wram_simp [a, summaryGeneratorInput, hu]
      · change a.regs 4 = _; wram_simp [a, summaryGeneratorInput, h66]
      · change a.regs 5 = _; wram_simp [a, summaryGeneratorInput, h67]
      · change a.regs 6 = _; wram_simp [a, summaryGeneratorInput, h68]
      · change a.regs 7 = _; wram_simp [a, summaryGeneratorInput, h69]
      · change a.regs 8 = _; wram_simp [a, summaryGeneratorInput, h70])
  have hbf (i : Fin 80) (hi : 64 ≤ i.val) : b.regs i = x.regs i := by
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
  have horacle : EntryOracleSpecBounded W L (2 * (jStar + (J - jStar)) ^ 2)
      (queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J)) 0 0 ws.stack ws.stackWords
      queryOracleCode queryOracleSlots
      (cast (congrArg StageEntries htop.symm)
        (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z)))
      (QueryOracleState W J ws.query 0 z q) := by
    generalize he : jStar + (J - jStar) = top at htop ⊢
    clear he
    subst top
    exact query_oracle_specBounded (cap := 2 * J ^ 2) (saved := 0) (oracleBase := 0) (oracleWords := 0)
      z q hb.width hb.cap hb.table hb.queryFits hb.queryBelow hb.queryStack
  have hCall : QueryOracleState W J ws.query 0 z q
      ((c.comap summaryInterpreterBank).comap (entryOracleBank 32)) := by
    have h65 := (hbf 65 (by decide)).trans hz
    have h75' := (hbf 75 (by decide)).trans h75
    have h77' := (hbf 77 (by decide)).trans h77
    have h78' := (hbf 78 (by decide)).trans h78
    refine ⟨?_, ?_, ?_, ?_, hcPacked, ?_⟩
    · change c.regs 32 = _; wram_simp [c, summaryInterpreterInput, h77']
    · change c.regs 33 = _; wram_simp [c, summaryInterpreterInput, h78']
    · change c.regs 35 = _; wram_simp [c, summaryInterpreterInput, h65]
    · change c.regs 36 = _; wram_simp [c, summaryInterpreterInput, h75']
    · change c.regs 63 = _; wram_simp [c, summaryInterpreterInput]
  have hcCursor : (c.comap summaryInterpreterBank).regs EntryRegs.cursor = ws.stream := by
    change c.regs 0 = ws.stream
    wram_simp [c, summaryInterpreterInput, (hbf 70 (by decide)).trans h70]
  have hcStackBase : (c.comap summaryInterpreterBank).regs EntryRegs.stackBase = ws.stack := by
    change c.regs 2 = ws.stack
    wram_simp [c, summaryInterpreterInput, (hbf 71 (by decide)).trans h71]
  have hcEnd : (c.comap summaryInterpreterBank).regs EntryRegs.streamEnd = ws.stream + words := by
    change c.regs 1 = ws.stream + words
    have hend : b.regs 9 = ws.stream + words := hbEnd
    wram_simp [c, summaryInterpreterInput, hend]
  have hcap : u.val.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp u.property).2
  obtain ⟨y, hy, ⟨hyValue, hyFrame, hyStack⟩, hyRegs⟩ :=
    TreeMain.execBounded_rename_post (f := summaryInterpreterBank) (x := c)
      (by decide : Function.Injective summaryInterpreterBank)
      (Q := fun t => t.regs 3 = stageWord jStar ((pathEntryPlan construction η ν u.val).eval
        (cast (congrArg StageEntries htop.symm)
          (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z)))) ∧
        EntryFrame ws.stack ws.stackWords 0 0 (c.comap summaryInterpreterBank) t ∧
        ∀ k < ws.stackWords, Fits W (t.mem (ws.stack + k))) (by
      obtain ⟨t, ht, hv, _, hf, _, _, hs⟩ :=
        entry_path_plan_interpreter_execBounded construction η ν u.val hb.cutoff hcap
          horacle (by simpa only [htop] using hb.degree) hb.stackSize hcCursor hcStackBase
          hb.stackFits hb.stackBelow (Or.inl (Nat.zero_le _)) hcStack hCall
          ⟨hcEnd, hbFit, hbBelow, hbSep, Or.inl (Nat.zero_le _), hbStream⟩
      exact ⟨t, ht, hv, hf, hs⟩)
  refine ⟨y, (ha.seq (hbExec.seq (hc.seq hy))).mono ?_, hyValue, hfixed.of_frame ?_, ?_, hyStack⟩
  · rw [htop]
    simp only [summaryEvalTime]
    omega
  · intro i hi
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

/-- The frozen cutoff table, in little-endian summary order. -/
abbrev TwoSummaryCoordinate (jStar : ℕ) := TableCoordinate F2 (lagrangeQueryDictionary jStar)

abbrev twoSummaryCount (jStar : ℕ) := Fintype.card (TwoSummaryCoordinate jStar)

noncomputable def twoSummaryCoord (jStar : ℕ) :
    TwoSummaryCoordinate jStar ≃ Fin (twoSummaryCount jStar) :=
  TwoBuild.tableCoord (lagrangeQueryDictionary jStar) TwoBuild.binaryLetter

private def summaryScatterInit (jStar : ℕ) : Code Basis.standard 80 :=
  .seq (.op (.const 10 (lagrangeWidth jStar))) <|
  .seq (.op (.bin .mul 10 64 10)) <|
  .seq (.op (.bin .add 10 72 10)) <|
  .seq (.op (.const 11 0)) <|
  .seq (.op (.const 12 0)) <|
  .seq (.op (.const 13 1)) <|
  .op (.const 19 0)

private def summaryScatterLetter (offset letter : ℕ) : Code Basis.standard 80 :=
  .seq (.op (.const 14 offset)) <|
  .seq (.op (.bin .add 14 10 14)) <|
  .seq (.op (.load 15 14)) <|
  .seq (.op (.bin .shiftLeft 16 13 15)) <|
  .seq (.op (.bin .or 11 11 16)) <|
  .seq (.op (.const 16 letter)) <|
  .seq (.op (.bin .shiftLeft 16 16 15)) <|
  .op (.bin .or 12 12 16)

private def summaryScatterFinish (mask : ℕ) : Code Basis.standard 80 :=
  .seq (.op (.const 79 mask)) <|
  .seq (.op (.bin .xor 17 74 12)) <|
  .seq (.op (.bin .and 17 17 73)) <|
  .seq (.op (.bin .and 17 17 11)) <|
  .op (.bin .or 65 74 12)

private def summaryScatterLetters {k : ℕ} (letters : List (Fin k × F2)) : Code Basis.standard 80 :=
  (letters.map fun (p, a) => summaryScatterLetter p.val a.val).foldr Code.seq (.op (.copy 13 13))

private noncomputable def summaryLetters {jStar : ℕ} (c : TwoSummaryCoordinate jStar) :
    List (Fin (lagrangeWidth jStar) × F2) :=
  List.ofFn fun i : Fin c.1.val.card =>
    let p := c.1.val.orderIsoOfFin rfl i
    (p.val, c.2 p)

private noncomputable def summaryScatter (jStar : ℕ) (c : TwoSummaryCoordinate jStar) :
    Code Basis.standard 80 :=
  .seq (summaryScatterInit jStar) <|
    .seq (summaryScatterLetters (summaryLetters c)) (summaryScatterFinish (finsetPositionMask c.1.val))

private noncomputable def summaryEntryCase (jStar : ℕ) (i : Fin (twoSummaryCount jStar)) :
    Code Basis.standard 80 :=
  .seq (summaryScatter jStar ((twoSummaryCoord jStar).symm i))
    (.branch (.eq 17 19) (summaryEntryEval jStar) (.op (.const 3 0)))

private noncomputable def twoSummaryEntry (jStar : ℕ) : Code Basis.standard 80 :=
  (List.finRange (twoSummaryCount jStar)).foldr
    (fun i rest => .seq (.op (.const 18 i.val)) (.branch (.eq 65 18) (summaryEntryCase jStar i) rest))
    (.op (.const 3 0))

private theorem summaryScatterInit_exec {W L jStar row : ℕ} {x : Data 80}
    (hrow : x.regs 72 + x.regs 64 * lagrangeWidth jStar = row)
    (hf : Fits W row) (hw : Fits W (lagrangeWidth jStar)) (hW : 0 < W) :
    ∃ y, ExecBounded W L (summaryScatterInit jStar) x y 7 ∧ y.mem = x.mem ∧
      y.regs 10 = row ∧ y.regs 11 = 0 ∧ y.regs 12 = 0 ∧ y.regs 13 = 1 ∧ y.regs 19 = 0 := by
  let y := ((((x.set 10 row).set 11 0).set 12 0).set 13 1).set 19 0
  have hm := hf.of_le (show x.regs 64 * lagrangeWidth jStar ≤ row by omega)
  have hzero : Fits W 0 := Nat.two_pow_pos _
  have hone : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  refine ⟨y, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  apply ExecBounded.of_execWithin_regOnly (by simp [summaryScatterInit, IsRegOnlyCode, IsRegOnlyOp, Op.bin])
  unfold summaryScatterInit
  wram_exec [hw, hm, hrow, hf, hzero, hone]
  ext i <;> simp [y, Data.set, Function.update_idem]

private theorem summaryBin {W L : ℕ} {x : Data 80}
    {op : BinOp} {d a b : Fin 80} {v : ℕ}
    (he : op.eval (x.regs a) (x.regs b) = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin op d a b)) x (x.set d v) 1 := by
  have h := ExecBounded.bin (L := L) (d := d) (f := op) (i := a) (j := b) (he.symm ▸ hf)
  rwa [he] at h

private theorem summaryScatterLetter_exec {W L m offset row pos : ℕ} {letter : F2} {x : Data 80}
    (hwidth : m ≤ W) (hr : x.regs 10 = row) (hp : x.mem (row + offset) = pos) (hpos : pos < m)
    (hfit : Fits W (row + offset)) (haddr : row + offset < L) (hone : x.regs 13 = 1)
    (hm : x.regs 11 < 2 ^ m) (hb : x.regs 12 < 2 ^ m) :
    ∃ y, ExecBounded W L (summaryScatterLetter offset letter.val) x y 8 ∧ y.mem = x.mem ∧
      y.regs 11 = x.regs 11 ||| (1 <<< pos) ∧ y.regs 12 = x.regs 12 ||| (letter.val <<< pos) := by
  let a := x.set 14 offset
  let b := a.set 14 (row + offset)
  let c := b.set 15 pos
  let d := c.set 16 (1 <<< pos)
  let e := d.set 11 (x.regs 11 ||| (1 <<< pos))
  let f := e.set 16 letter.val
  let g := f.set 16 (letter.val <<< pos)
  let y := g.set 12 (x.regs 12 ||| (letter.val <<< pos))
  have hpow : 2 ^ m ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hwidth
  have hm' : 1 <<< pos < 2 ^ m := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hpos
  have hb' : letter.val <<< pos < 2 ^ m := by
    simp only [Nat.shiftLeft_eq, one_mul] at hm' ⊢
    exact (Nat.mul_le_mul_right _ (show letter.val ≤ 1 by have := letter.val_lt; omega)).trans_lt (by simpa only [one_mul] using hm')
  have hain : ExecBounded (B := Basis.standard) W L (.op (.const 14 offset)) x a 1 := ExecBounded.const (hfit.of_le (by omega))
  have hbin : ExecBounded W L (.op (.bin .add 14 10 14)) a b 1 :=
    summaryBin (by wram_simp [a, hr]) hfit
  have hlt : b.regs 14 < L := by simpa only [b, Data.set_regs_self] using haddr
  have hcin : ExecBounded (B := Basis.standard) W L (.op (.load 15 14)) b c 1 := by
    simpa only [c, b, a, Data.set_regs_self, Data.set_mem, hp] using (ExecBounded.load (B := Basis.standard) (w := W) hlt (d := 15))
  have hdin : ExecBounded W L (.op (.bin .shiftLeft 16 13 15)) c d 1 :=
    summaryBin (by wram_simp [a, b, c, hone]) (hm'.trans_le hpow)
  have hein : ExecBounded W L (.op (.bin .or 11 11 16)) d e 1 :=
    summaryBin (by wram_simp [a, b, c, d]) ((Nat.or_lt_two_pow hm hm').trans_le hpow)
  have hletter : Fits W letter.val := letter.val_lt.trans_le (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ W))
  have hfin : ExecBounded (B := Basis.standard) W L (.op (.const 16 letter.val)) e f 1 := ExecBounded.const hletter
  have hgin : ExecBounded W L (.op (.bin .shiftLeft 16 16 15)) f g 1 :=
    summaryBin (by wram_simp [a, b, c, d, e, f]) (hb'.trans_le hpow)
  have hyin : ExecBounded W L (.op (.bin .or 12 12 16)) g y 1 :=
    summaryBin (by wram_simp [a, b, c, d, e, f, g]) ((Nat.or_lt_two_pow hb hb').trans_le hpow)
  exact ⟨y, hain.seq (hbin.seq (hcin.seq (hdin.seq (hein.seq (hfin.seq (hgin.seq hyin)))))), rfl, rfl, rfl⟩

private theorem summaryScatterLetter_fixed {offset letter : ℕ} {i : Fin 80} (hi : 64 ≤ i.val) :
    (summaryScatterLetter offset letter).Preserves i := by
  have hp (k : Fin 80) (hk : k.val < 64) : some k ≠ some i := by
    intro h
    have he := congrArg Fin.val (Option.some.inj h)
    omega
  exact ⟨hp 14 (by decide), hp 14 (by decide), hp 15 (by decide), hp 16 (by decide),
    hp 11 (by decide), hp 16 (by decide), hp 16 (by decide), hp 12 (by decide)⟩

private def scatterMask {k m : ℕ} (embed : Fin k ↪ Fin m) (letters : List (Fin k × F2)) (seed : ℕ) : ℕ :=
  letters.foldl (fun mask (p, _) => mask ||| (1 <<< (embed p).val)) seed

private def scatterOnes {k m : ℕ} (embed : Fin k ↪ Fin m) (letters : List (Fin k × F2)) (seed : ℕ) : ℕ :=
  letters.foldl (fun word (p, a) => word ||| (a.val <<< (embed p).val)) seed

private theorem summaryScatterLetters_exec {W L k m row : ℕ} {embed : Fin k ↪ Fin m}
    (letters : List (Fin k × F2)) (hW : m ≤ W) (hfit : Fits W (row + k)) (hbelow : row + k ≤ L)
    {x : Data 80} (hr : x.regs 10 = row) (hne : x.regs 13 = 1)
    (hm : x.regs 11 < 2 ^ m) (hv : x.regs 12 < 2 ^ m)
    (hmem : ∀ p, x.mem (row + p.val) = (embed p).val) :
    ∃ y, ExecBounded W L (summaryScatterLetters letters) x y (8 * letters.length + 1) ∧
      y.mem = x.mem ∧ y.regs 11 = scatterMask embed letters (x.regs 11) ∧
      y.regs 12 = scatterOnes embed letters (x.regs 12) ∧
      y.regs 19 = x.regs 19 ∧ (∀ i : Fin 80, 64 ≤ i.val → y.regs i = x.regs i) := by
  induction letters generalizing x with
  | nil =>
    have hx : x.set 13 (x.regs 13) = x := by ext i <;> simp [Data.set]
    refine ⟨x, ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simpa only [summaryScatterLetters, List.map_nil, List.foldr_nil, List.length_nil, Nat.mul_zero,
      Nat.zero_add, hx] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (d := 13) (s := 13) (x := x))
  | cons a tail ih =>
    obtain ⟨p, digit⟩ := a
    have hpk := p.isLt
    have hpos := (embed p).isLt
    have hpow : 1 <<< (embed p).val < 2 ^ m := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) hpos
    have hdigit : digit.val <<< (embed p).val < 2 ^ m := by
      simp only [Nat.shiftLeft_eq, one_mul] at hpow ⊢
      exact (Nat.mul_le_mul_right _ (show digit.val ≤ 1 by have := digit.val_lt; omega)).trans_lt (by simpa only [one_mul] using hpow)
    obtain ⟨z, hz, hzm, hzMask, hzOnes⟩ := summaryScatterLetter_exec (L := L) (row := row) (offset := p.val) (letter := digit) hW hr (hmem p) hpos
      (hfit.of_le (by omega)) (by omega) hne hm hv
    obtain ⟨y, hy, hym, hyMask, hyOnes, hy19, hyRegs⟩ := ih
      ((hz.regs_eq (by simp +decide [summaryScatterLetter, Code.Preserves, Op.dest] : (summaryScatterLetter p.val digit.val).Preserves 10)).trans hr)
      ((hz.regs_eq (by simp +decide [summaryScatterLetter, Code.Preserves, Op.dest] : (summaryScatterLetter p.val digit.val).Preserves 13)).trans hne)
      (hzMask.symm ▸ Nat.or_lt_two_pow hm hpow) (hzOnes.symm ▸ Nat.or_lt_two_pow hv hdigit)
      (fun i => hzm.symm ▸ hmem i)
    refine ⟨y, (hz.seq hy).mono ?_, hym.trans hzm,
      by simpa only [scatterMask, List.foldl_cons, ← hzMask] using hyMask,
      by simpa only [scatterOnes, List.foldl_cons, ← hzOnes] using hyOnes,
      hy19.trans (hz.regs_eq (by simp +decide [summaryScatterLetter, Code.Preserves, Op.dest] : (summaryScatterLetter p.val digit.val).Preserves 19)),
      fun i hi => (hyRegs i hi).trans (hz.regs_eq (summaryScatterLetter_fixed hi))⟩
    rw [List.length_cons]
    omega

private theorem scatterMask_eq {k m : ℕ} (embed : Fin k ↪ Fin m)
    (letters : List (Fin k × F2)) (seed : ℕ) :
    scatterMask embed letters seed = seed ||| positionMask (letters.map fun a => (embed a.1).val) := by
  induction letters generalizing seed with
  | nil => simp [scatterMask, positionMask]
  | cons a tail ih =>
    obtain ⟨p, digit⟩ := a
    simp only [scatterMask, List.foldl_cons] at ih ⊢
    rw [ih, List.map_cons, positionMask_cons, Nat.or_assoc]

private theorem scatterOnes_eq {k m : ℕ} (embed : Fin k ↪ Fin m)
    (letters : List (Fin k × F2)) (seed : ℕ) :
    scatterOnes embed letters seed = seed |||
      positionMask ((letters.filter fun a => decide (a.2.val = 1)).map fun a => (embed a.1).val) := by
  induction letters generalizing seed with
  | nil => simp [scatterOnes, positionMask]
  | cons a tail ih =>
    obtain ⟨p, digit⟩ := a
    simp only [scatterOnes, List.foldl_cons] at ih ⊢
    rw [ih]
    have h := digit.val_lt
    by_cases hd : digit.val = 1
    · simp only [hd, List.filter_cons, decide_true, ↓reduceIte, List.map_cons, positionMask_cons, Nat.or_assoc]
    · have hz : digit.val = 0 := by omega
      simp [hz]

private theorem summaryLetters_mem {jStar : ℕ} (c : TwoSummaryCoordinate jStar)
    (a : Fin (lagrangeWidth jStar) × F2) :
    a ∈ summaryLetters c ↔ ∃ p : c.1.val, (p.val, c.2 p) = a := by
  unfold summaryLetters
  rw [List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => ⟨c.1.val.orderIsoOfFin rfl i, hi⟩,
    fun ⟨p, hp⟩ => ⟨(c.1.val.orderIsoOfFin rfl).symm p, by simpa only [OrderIso.apply_symm_apply] using hp⟩⟩

private theorem summaryScatterMask_testBit {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) (i : ℕ) :
    (scatterMask embed (summaryLetters c) 0).testBit i =
      decide (∃ p : c.1.val, (embed p.val).val = i) := by
  rw [scatterMask_eq, Nat.zero_or, positionMask_testBit, decide_eq_decide]
  constructor
  · intro h
    obtain ⟨a, ha, hi⟩ := List.mem_map.mp h
    obtain ⟨p, rfl⟩ := (summaryLetters_mem c a).mp ha
    exact ⟨p, hi⟩
  · rintro ⟨p, rfl⟩
    exact List.mem_map.mpr ⟨(p.val, c.2 p), (summaryLetters_mem c _).mpr ⟨p, rfl⟩, rfl⟩

private theorem summaryScatterOnes_testBit {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) (i : ℕ) :
    (scatterOnes embed (summaryLetters c) 0).testBit i =
      decide (∃ p : c.1.val, (embed p.val).val = i ∧ (c.2 p).val = 1) := by
  rw [scatterOnes_eq, Nat.zero_or, positionMask_testBit, decide_eq_decide]
  constructor
  · intro h
    obtain ⟨a, ha, hi⟩ := List.mem_map.mp h
    obtain ⟨hm, hbit⟩ := List.mem_filter.mp ha
    obtain ⟨p, rfl⟩ := (summaryLetters_mem c a).mp hm
    exact ⟨p, hi, of_decide_eq_true hbit⟩
  · rintro ⟨p, rfl, hp⟩
    refine List.mem_map.mpr ⟨(p.val, c.2 p), List.mem_filter.mpr ⟨?_, decide_eq_true hp⟩, rfl⟩
    exact (summaryLetters_mem c _).mpr ⟨p, rfl⟩

private theorem scatterBits_lt {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) :
    scatterMask embed (summaryLetters c) 0 < 2 ^ m ∧ scatterOnes embed (summaryLetters c) 0 < 2 ^ m := by
  rw [scatterMask_eq, scatterOnes_eq, Nat.zero_or, Nat.zero_or]
  constructor <;> apply positionMask_lt <;>
    rintro p hp <;> obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp <;> exact (embed a.1).isLt

private theorem bitOfWord_testBit {m : ℕ} (x : Bits m) (i : Fin m) :
    (wordOfBits x).testBit i.val = decide ((x i).val = 1) := by
  rw [test_bit_eq_decide_word_bit, word_bit_word_of_bits, dite_eq_left i.isLt]

private theorem summarySharedMask_testBit {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    (finsetPositionMask S).testBit i.val = decide (i ∈ S) := by
  rw [finsetPositionMask, positionMask_testBit, decide_eq_decide, List.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ => (Fin.ext h : p = i) ▸ ((Finset.mem_sort (· ≤ ·)).1 hp),
    fun hi => ⟨i, (Finset.mem_sort (· ≤ ·)).2 hi, rfl⟩⟩

def summarySharedBits {m : ℕ} {S : Finset (Fin m)} (γ : S → F2) : Bits m :=
  fun p => if hp : p ∈ S then γ ⟨p, hp⟩ else 0

private def summaryActiveEmbedding {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) : c.1.val ↪ Fin m :=
  (Function.Embedding.subtype fun r => r ∈ c.1.val).trans embed

private theorem summaryLetters_at {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) (p : c.1.val) :
    (scatterMask embed (summaryLetters c) 0).testBit (embed p.val).val = true ∧
    (scatterOnes embed (summaryLetters c) 0).testBit (embed p.val).val = decide ((c.2 p).val = 1) := by
  rw [summaryScatterMask_testBit, summaryScatterOnes_testBit]
  refine ⟨decide_eq_true ⟨p, rfl⟩, ?_⟩
  rw [decide_eq_decide]
  exact ⟨fun ⟨a, he, ha⟩ => (Subtype.ext (embed.injective (Fin.ext he)) : a = p) ▸ ha,
    fun hp => ⟨p, rfl, hp⟩⟩

private theorem summaryScatter_conflict {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) {S : Finset (Fin m)} (γ : S → F2) :
    (((wordOfBits (summarySharedBits γ) ^^^ scatterOnes embed (summaryLetters c) 0) &&&
      finsetPositionMask S) &&& scatterMask embed (summaryLetters c) 0) = 0 ↔
      wordConsistent (summaryActiveEmbedding embed c) γ c.2 := by
  let mask := scatterMask embed (summaryLetters c) 0
  let ones := scatterOnes embed (summaryLetters c) 0
  have bits (i : ℕ) :
      ((((wordOfBits (summarySharedBits γ) ^^^ ones) &&& finsetPositionMask S) &&& mask).testBit i) =
      (((wordOfBits (summarySharedBits γ)).testBit i ^^ ones.testBit i) &&
        (finsetPositionMask S).testBit i && mask.testBit i) := by
    simp only [Nat.testBit_and, Nat.testBit_xor]
  constructor
  · intro h p hp
    let i := embed p.val
    change i ∈ S at hp
    have hbit := congrArg (fun n : ℕ => n.testBit i.val) h
    simp only [Nat.zero_testBit] at hbit
    rw [bits, bitOfWord_testBit, summarySharedBits, dite_eq_left hp, summarySharedMask_testBit,
      decide_eq_true hp, (summaryLetters_at embed c p).1, (summaryLetters_at embed c p).2] at hbit
    apply ZMod.val_injective 2
    change (c.2 p).val = (γ ⟨i, hp⟩).val
    have hl := (c.2 p).val_lt
    have hr := (γ ⟨i, hp⟩).val_lt
    by_cases hleft : (c.2 p).val = 1 <;> by_cases hright : (γ ⟨i, hp⟩).val = 1 <;>
      simp [hleft, hright] at hbit <;> omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bits]
    simp only [Nat.zero_testBit]
    by_cases hm : mask.testBit i = true
    · obtain ⟨p, rfl⟩ := of_decide_eq_true ((summaryScatterMask_testBit embed c i).symm.trans hm)
      by_cases hs : embed p.val ∈ S
      · have he : c.2 p = γ ⟨embed p.val, hs⟩ := h p hs
        have hz := (summaryLetters_at embed c p)
        rw [bitOfWord_testBit, summarySharedBits, dite_eq_left hs, summarySharedMask_testBit,
          decide_eq_true hs, hz.2, hz.1, he]
        simp
      · rw [summarySharedMask_testBit, decide_eq_false hs]
        simp
    · have hm' : mask.testBit i = false := Bool.eq_false_iff.mpr hm
      simp [hm']

private theorem summaryScatter_word {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) {S : Finset (Fin m)} (γ : S → F2)
    (h : wordConsistent (summaryActiveEmbedding embed c) γ c.2) :
    wordOfBits (summarySharedBits γ) ||| scatterOnes embed (summaryLetters c) 0 =
      (TwoBuild.bitCode (completeWord 0 γ (summaryActiveEmbedding embed c) c.2)).val := by
  rw [← word_of_bits_eq_two_bit_code]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < m
  · let p : Fin m := ⟨i, hi⟩
    change ((wordOfBits (summarySharedBits γ)).testBit p.val || _) = _
    rw [bitOfWord_testBit (summarySharedBits γ) p,
      bitOfWord_testBit (completeWord 0 γ (summaryActiveEmbedding embed c) c.2) p]
    by_cases hs : p ∈ S
    · rw [summarySharedBits, dite_eq_left hs, completeWord, dite_eq_left hs]
      by_cases hon : (scatterOnes embed (summaryLetters c) 0).testBit i = true
      · obtain ⟨a, ha, hb⟩ := of_decide_eq_true ((summaryScatterOnes_testBit embed c i).symm.trans hon)
        have he : embed a.val = p := Fin.ext ha
        have hval : (γ ⟨p, hs⟩).val = 1 := by
          let hs' : embed a.val ∈ S := he.symm ▸ hs
          have he' : (⟨embed a.val, hs'⟩ : S) = ⟨p, hs⟩ := Subtype.ext he
          have hword := h a hs'
          change c.2 a = γ ⟨embed a.val, hs'⟩ at hword
          rwa [← he', ← hword]
        simp [hon, hval]
      · simp [Bool.eq_false_iff.mpr hon]
    · rw [summarySharedBits, dite_eq_right hs, completeWord, dite_eq_right hs]
      simp only [ZMod.val_zero, Nat.zero_ne_one, decide_false, Bool.false_or]
      by_cases ha : p ∈ Set.range (summaryActiveEmbedding embed c)
      · rw [dite_eq_left ha]
        have he : embed ha.choose.val = p := ha.choose_spec
        simpa only [he] using (summaryLetters_at embed c ha.choose).2
      · rw [dite_eq_right ha, summaryScatterOnes_testBit, ZMod.val_zero]
        rw [decide_eq_decide]
        exact ⟨fun ⟨a, he, _⟩ => (ha ⟨a, Fin.ext he⟩).elim, fun h0 => (Nat.zero_ne_one h0).elim⟩
  · have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ i)
    rw [Nat.testBit_eq_false_of_lt ((word_of_bits_lt _).trans_le hPow),
      Nat.testBit_eq_false_of_lt ((scatterBits_lt embed c).2.trans_le hPow),
      Nat.testBit_eq_false_of_lt ((word_of_bits_lt _).trans_le hPow)]
    rfl

private theorem summaryScatterInit_preserves {jStar : ℕ} {i : Fin 80} (hi : 64 ≤ i.val) :
    (summaryScatterInit jStar).Preserves i := by
  have hp (k : Fin 80) (hk : k.val < 64) : some k ≠ some i := by
    intro h
    have he := congrArg Fin.val (Option.some.inj h)
    omega
  exact ⟨hp 10 (by decide), hp 10 (by decide), hp 10 (by decide), hp 11 (by decide),
    hp 12 (by decide), hp 13 (by decide), hp 19 (by decide)⟩

private theorem summaryScatterFinish_exec {W L m mask : ℕ} {x : Data 80}
    (hW : m ≤ W) (hmask : Fits W mask) (hshared : x.regs 74 < 2 ^ m) (hones : x.regs 12 < 2 ^ m) :
    ∃ y, ExecBounded W L (summaryScatterFinish mask) x y 5 ∧ y.mem = x.mem ∧
      y.regs 79 = mask ∧ y.regs 65 = x.regs 74 ||| x.regs 12 ∧
      y.regs 17 = (((x.regs 74 ^^^ x.regs 12) &&& x.regs 73) &&& x.regs 11) ∧
      y.regs 19 = x.regs 19 ∧ y.regs 64 = x.regs 64 ∧
      (∀ i : Fin 80, 66 ≤ i.val → i ≠ 79 → y.regs i = x.regs i) := by
  let a := x.regs 74 ^^^ x.regs 12
  let b := a &&& x.regs 73
  let c := b &&& x.regs 11
  let d := x.regs 74 ||| x.regs 12
  let y := ((x.set 79 mask).set 17 c).set 65 d
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hW
  have ha : Fits W a := (Nat.xor_lt_two_pow hshared hones).trans_le hp
  have hb : Fits W b := ha.of_le Nat.and_le_left
  have hc : Fits W c := hb.of_le Nat.and_le_left
  have hd : Fits W d := (Nat.or_lt_two_pow hshared hones).trans_le hp
  have hExec : ExecBounded W L (summaryScatterFinish mask) x y 5 := by
    apply ExecBounded.of_execWithin_regOnly (by simp [summaryScatterFinish, IsRegOnlyCode, IsRegOnlyOp, Op.bin])
    unfold summaryScatterFinish
    wram_exec [hmask, ha, hb, hc, hd]
    ext i <;> simp [y, a, b, c, d, Data.set, Function.update_idem]
  refine ⟨y, hExec, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi hi79
  have hi17 : i ≠ 17 := by rintro rfl; contradiction
  have hi65 : i ≠ 65 := by rintro rfl; contradiction
  simp only [y, Data.set_regs_of_ne hi65, Data.set_regs_of_ne hi17, Data.set_regs_of_ne hi79]

/-- The terminal geometry omits the preceding array of answer masks. Its first word
is the image of terminal position zero for terminal zero. -/
def TwoSummaryPositionsAt {J jStar : ℕ} (base : ℕ) (path : TruncationPath J jStar)
    (mem : ℕ → ℕ) : Prop :=
  ∀ (ν : Fin (truncationBlocks J jStar)) (p : Fin (lagrangeWidth jStar)),
    mem (base + ν.val * lagrangeWidth jStar + p.val) = (path.terminalEmbedding ν p).val

def TwoSummaryPositionWords (J jStar : ℕ) : ℕ := truncationBlocks J jStar * lagrangeWidth jStar

private theorem summaryScatter_exec {W L J jStar : ℕ} {ws : TwoSummaryWorkspace}
    {path : TruncationPath J jStar} {x : Data 80} {γ : path.sharedPositions → F2}
    (ν : Fin (truncationBlocks J jStar)) (c : TwoSummaryCoordinate jStar)
    (hW : 0 < W) (hw : lagrangeWidth J ≤ W) (hcutWidth : lagrangeWidth jStar ≤ W)
    (hfit : Fits W (ws.positions + TwoSummaryPositionWords J jStar))
    (hbelow : ws.positions + TwoSummaryPositionWords J jStar ≤ L)
    (hν : x.regs 64 = ν.val)
    (hfixed : TwoSummaryFixed (J := J) ws (finsetPositionMask path.sharedPositions)
      (wordOfBits (summarySharedBits γ)) x)
    (hpositions : TwoSummaryPositionsAt ws.positions path x.mem) :
    ∃ y, ExecBounded W L (summaryScatter jStar c) x y (8 * c.1.val.card + 13) ∧
      y.mem = x.mem ∧ y.regs 64 = ν.val ∧ y.regs 79 = finsetPositionMask c.1.val ∧
      TwoSummaryFixed (J := J) ws (finsetPositionMask path.sharedPositions)
        (wordOfBits (summarySharedBits γ)) y ∧
      ((Cond.eq (17 : Fin 80) 19).Holds y ↔ wordConsistent (summaryActiveEmbedding (path.terminalEmbedding ν) c) γ c.2) ∧
      (wordConsistent (summaryActiveEmbedding (path.terminalEmbedding ν) c) γ c.2 →
        y.regs 65 = (TwoBuild.bitCode (completeWord 0 γ (summaryActiveEmbedding (path.terminalEmbedding ν) c) c.2)).val) := by
  let row := ws.positions + ν.val * lagrangeWidth jStar
  let e := path.terminalEmbedding ν
  have hR : row + lagrangeWidth jStar ≤ ws.positions + TwoSummaryPositionWords J jStar := by
    have h := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
    rw [Nat.succ_mul] at h
    unfold row TwoSummaryPositionWords
    omega
  have hf := hfit.of_le hR
  have h72 := hfixed.2.2.2.2.2.2.1
  have h73 := hfixed.2.2.2.2.2.2.2.1
  have h74 := hfixed.2.2.2.2.2.2.2.2.1
  obtain ⟨a, ha, ham, haRow, haMask, haOnes, haOne, haZero⟩ := summaryScatterInit_exec
    (L := L) (x := x) (row := row) (jStar := jStar)
    (by rw [h72, hν]) (hf.of_le (Nat.le_add_right _ _)) (hcutWidth.trans_lt Nat.lt_two_pow_self) hW
  obtain ⟨b, hb, hbm, hbMask, hbOnes, hbZero, hbRegs⟩ := summaryScatterLetters_exec
    (embed := e) (summaryLetters c) hw hf (hR.trans hbelow) haRow haOne
    (haMask.symm ▸ Nat.two_pow_pos _) (haOnes.symm ▸ Nat.two_pow_pos _)
    (fun p => by rw [ham]; exact hpositions ν p)
  have hbKeep (i : Fin 80) (hi : 64 ≤ i.val) : b.regs i = x.regs i :=
    (hbRegs i hi).trans (ha.regs_eq (summaryScatterInit_preserves hi))
  rw [haMask] at hbMask
  rw [haOnes] at hbOnes
  have hb74 := (hbKeep 74 (by decide)).trans h74
  have hb73 := (hbKeep 73 (by decide)).trans h73
  obtain ⟨y, hy, hym, hyMask, hyWord, hyConflict, hyZero, hyν, hyRegs⟩ := summaryScatterFinish_exec
    hw ((finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hcutWidth))
    (hb74.symm ▸ word_of_bits_lt _) (hbOnes.symm ▸ (scatterBits_lt e c).2)
  have hkeep (i : Fin 80) (hi : 66 ≤ i.val) (hi' : i ≠ 79) : y.regs i = x.regs i :=
    (hyRegs i hi hi').trans (hbKeep i (by omega))
  replace hfixed : TwoSummaryFixed (J := J) ws (finsetPositionMask path.sharedPositions)
      (wordOfBits (summarySharedBits γ)) y := by
    unfold TwoSummaryFixed at hfixed ⊢
    simpa only [hkeep 66 (by decide) (by decide), hkeep 67 (by decide) (by decide),
      hkeep 68 (by decide) (by decide), hkeep 69 (by decide) (by decide), hkeep 70 (by decide) (by decide),
      hkeep 71 (by decide) (by decide), hkeep 72 (by decide) (by decide), hkeep 73 (by decide) (by decide),
      hkeep 74 (by decide) (by decide), hkeep 75 (by decide) (by decide), hkeep 76 (by decide) (by decide),
      hkeep 77 (by decide) (by decide), hkeep 78 (by decide) (by decide)] using hfixed
  refine ⟨y, (ha.seq (hb.seq hy)).mono ?_, hym.trans (hbm.trans ham),
    hyν.trans ((hbKeep 64 (by decide)).trans hν), hyMask, hfixed, ?_, ?_⟩
  · rw [summaryLetters, List.length_ofFn]
    omega
  · rw [Cond.holds_eq, hyConflict, hyZero, hbZero, haZero, hb74, hbOnes, hb73, hbMask]
    exact summaryScatter_conflict e c γ
  · intro h
    rw [hyWord, hb74, hbOnes]
    exact summaryScatter_word e c γ h

private def twoSummarySlots : SummaryWordsSlots 80 := ⟨64, 65, 3, by decide⟩

/-- Read-only input and separate workspaces for one invocation of the summary producer. -/
structure TwoSummaryBounds (W L J jStar base : ℕ) (ws : TwoSummaryWorkspace)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) : Prop where
  eval : TwoSummaryEvalBounds W L J jStar ws q
  positive : 0 < W
  cutoffWidth : lagrangeWidth jStar ≤ W
  tableCount : Fits W (twoSummaryCount jStar)
  summaryWidth : summaryLength jStar 2 ≤ W
  outputFits : Fits W (base + truncationBlocks J jStar)
  outputBelow : base + truncationBlocks J jStar ≤ L
  positionsFit : Fits W (ws.positions + TwoSummaryPositionWords J jStar)
  positionsBelow : ws.positions + TwoSummaryPositionWords J jStar ≤ L
  scratchPositions : DisjointWords ws.scratch ws.scratchWords ws.positions (TwoSummaryPositionWords J jStar)
  scratchOutput : DisjointWords ws.scratch ws.scratchWords base (truncationBlocks J jStar)
  outputPositions : DisjointWords base (truncationBlocks J jStar) ws.positions (TwoSummaryPositionWords J jStar)
  outputQuery : DisjointWords base (truncationBlocks J jStar) ws.query (WordRAM.pack W q).length

def twoSummaryEntryTime (J jStar genTime : ℕ) : ℕ :=
  summaryEvalTime J jStar genTime + 8 * lagrangeQueryCap jStar + 16 + 3 * twoSummaryCount jStar

def twoSummaryTime (J jStar genTime : ℕ) : ℕ :=
  summaryWordsTime (truncationBlocks J jStar) (twoSummaryCount jStar) (twoSummaryEntryTime J jStar genTime)

/-- The callback's persistent register and memory inputs. The caller supplies the accepted
preorder path and stage modulus table in `generatorReady`. -/
structure TwoSummaryReady {J jStar : ℕ} (W : ℕ) (ws : TwoSummaryWorkspace)
    {labels : TruncationLabels J jStar} (p : TabulationPair F2 labels)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (generatorReady : (ℕ → ℕ) → Prop) (x : Data 80) : Prop where
  fixed : TwoSummaryFixed (J := J) ws (finsetPositionMask (labels.path p.1).sharedPositions)
    (wordOfBits (summarySharedBits p.2)) x
  generator : generatorReady x.mem
  packed : Block.HoldsList ws.query (WordRAM.pack W q) x.mem
  positions : TwoSummaryPositionsAt ws.positions (labels.path p.1) x.mem
  stack : ∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k))

private theorem TwoSummaryReady.set {W J jStar : ℕ} {ws : TwoSummaryWorkspace}
    {labels : TruncationLabels J jStar} {p : TabulationPair F2 labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 80}
    (hx : TwoSummaryReady W ws p q ready x) {r : Fin 80} (hr : r.val < 66) (v : ℕ) :
    TwoSummaryReady W ws p q ready (x.set r v) := by
  refine ⟨hx.fixed.of_frame ?_, hx.generator, hx.packed, hx.positions, hx.stack⟩
  intro i hi
  exact Data.set_regs_of_ne (fun he => by have hh := congrArg Fin.val he; omega) _

private theorem positionFrame {J jStar r a len b : ℕ} {path : TruncationPath J jStar} {x y : Data r}
    (hf : FrameWords x y a len) (hsep : DisjointWords a len b (TwoSummaryPositionWords J jStar))
    (hp : TwoSummaryPositionsAt b path x.mem) : TwoSummaryPositionsAt b path y.mem := by
  intro ν k
  have hstep := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
  rw [Nat.succ_mul] at hstep
  have hlt : ν.val * lagrangeWidth jStar + k.val < TwoSummaryPositionWords J jStar := by
    have := k.isLt
    unfold TwoSummaryPositionWords
    omega
  rw [Nat.add_assoc, hf _ (outside_words_of_disjoint hsep hlt), ← Nat.add_assoc]
  exact hp ν k

private theorem framePacked {W J r a len b : ℕ} {x y : Data r}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))}
    (hf : FrameWords x y a len) (hsep : DisjointWords a len b (WordRAM.pack W q).length)
    (hp : Block.HoldsList b (WordRAM.pack W q) x.mem) : Block.HoldsList b (WordRAM.pack W q) y.mem :=
  hp.frame fun k hl hh => hf k (by unfold OutsideWords; unfold DisjointWords at hsep; omega)

private theorem twoSummaryEntryCase_exec {W L J jStar base genTime : ℕ} {ws : TwoSummaryWorkspace}
    {T : TwoBuild.Truncation J jStar} {p : TabulationPair F2 T.labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 80}
    (hgen : TwoSummaryGeneratorSpec W L genTime ws T.construction p.1 ready)
    (hstable : ∀ mem mem', ready mem →
      (∀ a, OutsideWords ws.scratch ws.scratchWords a → mem' a = mem a) → ready mem')
    (hb : TwoSummaryBounds W L J jStar base ws q)
    (ν : Fin (truncationBlocks J jStar)) (i : Fin (twoSummaryCount jStar))
    (hx : TwoSummaryReady W ws p q ready x) (hν : x.regs 64 = ν.val) :
    ∃ y, ExecBounded W L (summaryEntryCase jStar i) x y
        (summaryEvalTime J jStar genTime + 8 * lagrangeQueryCap jStar + 16) ∧
      y.regs 3 = stageWord jStar (summaryEntryRows 0 T.data p
        (fun c => q (TwoBuild.queryCoord J c)) (twoSummaryCoord jStar) ν i) ∧
      TwoSummaryReady W ws p q ready y ∧ FrameWords x y ws.scratch ws.scratchWords := by
  classical
  let c := (twoSummaryCoord jStar).symm i
  have hcap : c.1.val.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp c.1.property).2
  let φ := summaryActiveEmbedding ((T.labels.path p.1).terminalEmbedding ν) c
  have hentry := summary_entry_rows_eq_path_plan 0 T.valid T.matchesData p ν
    (fun u => q (TwoBuild.queryCoord J u)) (twoSummaryCoord jStar) i
  change _ = (if wordConsistent φ p.2 c.2 then
    (pathEntryPlan T.construction p.1 ν c.1.val).eval
      (cast (congrArg StageEntries T.construction.stage_eq.symm)
        (EntryVector.ofBinary (tableRead (fun p => q (TwoBuild.queryCoord J p)) (completeWord 0 p.2 φ c.2))))
    else 0) at hentry
  obtain ⟨a, ha, ham, haν, haMask, haFixed, haConsistent, haWord⟩ := summaryScatter_exec
    ν c hb.positive hb.eval.width hb.cutoffWidth hb.positionsFit hb.positionsBelow hν hx.fixed hx.positions
  by_cases hcons : wordConsistent φ p.2 c.2
  · obtain ⟨y, hy, hyV, hyR, hyM, hyStack⟩ := summaryEntryEval_exec hgen hb.eval ν c.1 _ haFixed
      (ham.symm ▸ hx.generator) (ham.symm ▸ hx.packed) (ham.symm ▸ hx.stack) haν haMask (haWord hcons)
    have hframe : FrameWords x y ws.scratch ws.scratchWords := by
      intro b h
      exact (hyM b h).trans (congrFun ham b)
    refine ⟨y, (ha.seq (ExecBounded.branch_pos (haConsistent.mpr hcons) hy)).mono (by omega),
      ?_, ⟨hyR, hstable x.mem y.mem hx.generator hframe, framePacked hframe hb.eval.scratchQuery hx.packed,
        positionFrame hframe hb.scratchPositions hx.positions, hyStack⟩, hframe⟩
    rw [hentry, ite_eq_left hcons]
    exact hyV
  · let y := a.set 3 0
    have ht : ExecBounded W L (.op (.const 3 0) : Code Basis.standard 80) a y 1 :=
      ExecBounded.const (Nat.two_pow_pos _)
    have hy : TwoSummaryReady W ws p q ready y :=
      (show TwoSummaryReady W ws p q ready a from
        ⟨haFixed, ham.symm ▸ hx.generator, ham.symm ▸ hx.packed, ham.symm ▸ hx.positions, ham.symm ▸ hx.stack⟩).set
          (by decide) 0
    exact ⟨y, (ha.seq (ExecBounded.branch_neg (fun hh => hcons (haConsistent.mp hh)) ht)).mono (by omega),
      by rw [hentry, ite_eq_right hcons, stage_word_zero]; rfl, hy, fun b _ => congrFun ham b⟩

private theorem summaryDispatch_exec {N W L cost scratch scratchWords : ℕ} {i : Fin N} {ready finished : Data 80 → Prop}
    {post : Data 80 → ℕ} (cases : Fin N → Code Basis.standard 80) (ordinals : List (Fin N))
    (hi : i ∈ ordinals) (hN : Fits W N)
    (hcase : ∀ x, ready x → x.regs 65 = i.val →
      ∃ y, ExecBounded W L (cases i) x y cost ∧ y.regs 3 = post x ∧ finished y ∧
        FrameWords x y scratch scratchWords)
    (hset : ∀ x v, ready x → ready (x.set 18 v))
    (hpost : ∀ x v, post (x.set 18 v) = post x)
    {x : Data 80} (hx : ready x) (hxVal : x.regs 65 = i.val) :
    ∃ y, ExecBounded W L
      (ordinals.foldr (fun k rest => .seq (.op (.const 18 k.val)) (.branch (.eq 65 18) (cases k) rest))
        (.op (.const 3 0))) x y (cost + 3 * ordinals.length) ∧
      y.regs 3 = post x ∧ finished y ∧ FrameWords x y scratch scratchWords := by
  induction ordinals generalizing x with
  | nil => simp at hi
  | cons k rest ih =>
    let a := x.set 18 k.val
    have ha : ExecBounded W L (.op (.const 18 k.val) : Code Basis.standard 80) x a 1 :=
      ExecBounded.const (hN.of_le k.isLt.le)
    have haReg : a.regs 65 = i.val := hxVal
    by_cases he : k = i
    · subst k
      obtain ⟨y, hy, hyV, hyR, hyF⟩ := hcase a (hset x _ hx) haReg
      have hc : (Cond.eq (65 : Fin 80) 18).Holds a := by rw [Cond.holds_eq, haReg]; rfl
      exact ⟨y, (ha.seq (ExecBounded.branch_pos hc hy)).mono (by simp only [List.length_cons]; omega),
        hyV.trans (hpost _ _), hyR, hyF⟩
    · obtain ⟨y, hy, hyV, hyR, hyF⟩ := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm he))
        (hset x _ hx) haReg
      have hc : ¬ (Cond.eq (65 : Fin 80) 18).Holds a := by
        rw [Cond.holds_eq, haReg]
        intro h
        exact he (Fin.ext h.symm)
      exact ⟨y, (ha.seq (ExecBounded.branch_neg hc hy)).mono (by simp only [List.length_cons]; omega),
        hyV.trans (hpost _ _), hyR, hyF⟩

private theorem positionRows_get {n w : ℕ} (f : Fin n → Fin w → ℕ) (i : Fin n) (p : Fin w) :
    (List.ofFn fun k => List.ofFn (f k)).flatten[i.val * w + p.val]? = some (f i p) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using p.isLt)]
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using p.isLt), List.getElem_ofFn]
    · have hw : (List.ofFn (f 0)).length = w := List.length_ofFn
      rw [List.getElem?_append_right (by rw [hw, Fin.val_succ, Nat.succ_mul]; omega),
        hw, Fin.val_succ, Nat.succ_mul,
        show i.val * w + w + p.val - w = i.val * w + p.val by omega]
      exact ih (fun k => f k.succ) i

/-- The proof of accepted trace geometry supplies the position rows at their runtime base. -/
theorem twoSummaryPositionsAt_of_geometry {J jStar geom : ℕ} {T : TwoBuild.Truncation J jStar}
    (η : Fin T.labels.count) {mem : ℕ → ℕ}
    (hgeom : Block.HoldsList geom
      ((decodedPathOfTrace (J - jStar) (T.construction.label η).val).geometryWords jStar) mem) :
    TwoSummaryPositionsAt (geom + truncationBlocks J jStar) (T.labels.path η) mem := by
  rw [(decodedPathOfLabel_geometry T.construction T.valid η).2.2] at hgeom
  intro ν p
  let masks := List.ofFn fun i => finsetPositionMask ((T.labels.path η).terminalAnswerSet i)
  let rows := List.ofFn fun i => List.ofFn fun q => ((T.labels.path η).terminalEmbedding i q).val
  have hmasks : masks.length = truncationBlocks J jStar := List.length_ofFn
  have hread : (masks ++ rows.flatten)[truncationBlocks J jStar + ν.val * lagrangeWidth jStar + p.val]? =
      some ((T.labels.path η).terminalEmbedding ν p).val := by
    rw [List.getElem?_append_right (by rw [hmasks]; omega), hmasks,
      show truncationBlocks J jStar + ν.val * lagrangeWidth jStar + p.val - truncationBlocks J jStar =
        ν.val * lagrangeWidth jStar + p.val by omega]
    exact positionRows_get (fun a b => ((T.labels.path η).terminalEmbedding a b).val) ν p
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hread
  have hget := hgeom.get _ hi
  rw [hv] at hget
  simpa only [Nat.add_assoc] using hget

/-- Normalize the register returned by compact shared-word expansion to the producer input. -/
theorem twoSummary_shared_word {m : ℕ} {S : Finset (Fin m)} (γ : S → F2) :
    expandedSharedWord (finsetPositionMask S) (TwoBuild.wordCode TwoBuild.binaryLetter S γ).val m =
      wordOfBits (summarySharedBits γ) := by
  apply expanded_shared_word_of_word_code
  intro i
  have h := summarySharedMask_testBit S i
  rw [test_bit_eq_decide_word_bit] at h
  have hlt := word_bit_lt (finsetPositionMask S) i.val
  rw [decide_eq_decide] at h
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]; exact h.mpr hi
  · rw [ite_eq_right hi]
    let v := wordBit (finsetPositionMask S) i.val
    change v = 0
    have hbound : v < 2 := hlt
    have hne : v ≠ 1 := fun he => hi (h.mp he)
    omega

/-- Registers 0–3 hold the output base, terminal count, table count and field width.
Registers 76–88 hold the preorder tree, stage moduli, descriptors, generator frames,
entry stream, interpreter stack, terminal position rows, shared mask, expanded shared
word, packed query base, top stage, top width and top cap. -/
noncomputable def twoSummaryCode (jStar : ℕ) : Code Basis.standard 90 :=
  summaryWordsCode (twoSummaryEntry jStar) twoSummarySlots

private theorem twoSummary_extend {m : ℕ} {A : Type} {shared : Finset (Fin m)}
    (φ : A ↪ Fin m) {γ : shared → F2} {σ : A → F2} (h : wordConsistent φ γ σ) :
    ∃ z : Bits m, (fun r : shared => z r) = γ ∧ z ∘ φ = σ :=
  ⟨completeWord 0 γ φ σ, completeWord_shared 0 γ φ σ, completeWord_active 0 γ φ σ h⟩

private noncomputable def twoSummaryReadEntries {J : ℕ} (z : Bits (lagrangeWidth J)) :
    TableFamily F2 (lagrangeQueryDictionary J) →ₗ[F2] StageEntries J :=
  LinearMap.pi fun u => if hu : u ∈ lagrangeQueryDictionary J then
    (Algebra.linearMap F2 (StageField J)).comp (LinearMap.proj ⟨⟨u, hu⟩, fun r => z r⟩)
  else 0

private theorem twoSummary_read_entries {J : ℕ} (z : Bits (lagrangeWidth J))
    (Y : TableFamily F2 (lagrangeQueryDictionary J)) :
    twoSummaryReadEntries z Y = EntryVector.ofBinary (tableRead Y z) := by
  funext u
  by_cases hu : u ∈ lagrangeQueryDictionary J <;>
    simp [twoSummaryReadEntries, EntryVector.ofBinary, tableRead, hu]

private theorem twoSummary_entry_eq {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels) (ν : Fin (truncationBlocks J jStar))
    (u : Finset (Fin (lagrangeWidth jStar))) (Y : TableFamily F2 (lagrangeQueryDictionary J))
    (z z' : Bits (lagrangeWidth J))
    (hshared : ∀ r : (T.labels.path p.1).sharedPositions, z r = z' r)
    (hactive : ∀ r : u, z ((T.labels.path p.1).terminalEmbedding ν r) =
      z' ((T.labels.path p.1).terminalEmbedding ν r)) :
    T.data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) u =
      T.data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z')) u := by
  refine T.dataValid.coordinate_support p.1 ν u _ _ fun v hv => ?_
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
  let φ := (T.labels.path p.1).terminalEmbedding ν
  have hread : (fun r : (u.image φ ∪ s : Finset (Fin (lagrangeWidth J))) => z r) =
      (fun r : (u.image φ ∪ s : Finset (Fin (lagrangeWidth J))) => z' r) := by
    funext r
    rcases mem_union.mp r.property with hr | hr
    · obtain ⟨q, hq, he⟩ := mem_image.mp hr
      have ha : z (φ q) = z' (φ q) := hactive ⟨q, hq⟩
      rwa [he] at ha
    · exact hshared ⟨r, mem_powerset.mp hs hr⟩
  simp only [EntryVector.ofBinary, tableRead]
  split
  · rw [hread]
  · rfl

private noncomputable def twoSummarySlot {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels) (ν : Fin (truncationBlocks J jStar))
    (c : TwoSummaryCoordinate jStar) (i : Fin (stageFieldDegree jStar)) :
    TableFamily F2 (lagrangeQueryDictionary J) →ₗ[F2] F2 := by
  classical
  let φ := summaryActiveEmbedding ((T.labels.path p.1).terminalEmbedding ν) c
  exact if hc : wordConsistent φ p.2 c.2 then
    let z := (twoSummary_extend φ hc).choose
    (stageFieldBasis jStar).coord i ∘ₗ LinearMap.proj c.1.val ∘ₗ T.data.entryMap p.1 ν ∘ₗ twoSummaryReadEntries z
  else 0

private theorem twoSummary_summarize_slot {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels) (ν : Fin (truncationBlocks J jStar))
    (c : TwoSummaryCoordinate jStar) (i : Fin (stageFieldDegree jStar))
    (Y : TableFamily F2 (lagrangeQueryDictionary J)) :
    (TwoBuild.summaries T p ν).summarize Y (TwoBuild.binarySummaryLayout jStar (c, i)) =
      twoSummarySlot T p ν c i Y := by
  classical
  simp only [TwoBuild.summaries, Block.summaryFamily, LinearMap.pi_apply]
  split
  · rename_i h
    have he : h.choose = (c, i) := (TwoBuild.binarySummaryLayout jStar).injective h.choose_spec
    rw [he]; rfl
  · rename_i h
    exact (h (Set.mem_range_self (c, i))).elim

/-- The frozen binary summary family uses the table ordering of its concrete slot layout. -/
theorem twoSummary_binary_layout {J jStar : ℕ} (T : TwoBuild.Truncation J jStar) :
    IsSummaryLayout T.data (TwoBuild.summaries T) (TwoBuild.binarySummaryLayout jStar) := by
  classical
  intro p ν
  refine ⟨?_, ?_, ?_⟩
  · intro c i Y z hz hactive
    rw [twoSummary_summarize_slot]
    let φ := summaryActiveEmbedding ((T.labels.path p.1).terminalEmbedding ν) c
    have hc : wordConsistent φ p.2 c.2 := by
      intro r hr
      rw [← hactive, ← hz]
      rfl
    unfold twoSummarySlot
    have he : wordConsistent (summaryActiveEmbedding ((T.labels.path p.1).terminalEmbedding ν) c) p.2 c.2 := hc
    rw [dite_eq_left he]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, twoSummary_read_entries]
    have hchosen := (twoSummary_extend φ hc).choose_spec
    apply congrArg ((stageFieldBasis jStar).coord i)
    apply twoSummary_entry_eq T p ν c.1.val Y
    · intro r
      exact (congrFun hchosen.1 r).trans (congrFun hz r).symm
    · intro r
      exact (congrFun hchosen.2 r).trans (congrFun hactive r).symm
  · intro c i Y hc
    rw [twoSummary_summarize_slot]
    unfold twoSummarySlot
    have he : ¬wordConsistent (summaryActiveEmbedding ((T.labels.path p.1).terminalEmbedding ν) c) p.2 c.2 := hc
    rw [dite_eq_right he]
    rfl
  · intro Y i hi
    simp only [TwoBuild.summaries, Block.summaryFamily, LinearMap.pi_apply, dite_eq_right hi, LinearMap.zero_apply]

set_option maxHeartbeats 800000 in
/-- The same canonical binary summary words are returned for both call sites. All remaining
memory is framed by the output and scratch ranges, and the fixed callback inputs survive. -/
theorem twoSummaryCode_execBounded {W L J jStar base genTime : ℕ} {ws : TwoSummaryWorkspace}
    {T : TwoBuild.Truncation J jStar} {p : TabulationPair F2 T.labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 90}
    (hgen : TwoSummaryGeneratorSpec W L genTime ws T.construction p.1 ready)
    (hstable : ∀ mem mem', ready mem →
      (∀ a, OutsideWords ws.scratch ws.scratchWords a → mem' a = mem a) → ready mem')
    (hstore : ∀ mem a v, ready mem → base ≤ a → a < base + truncationBlocks J jStar →
      Fits W v → ready (Function.update mem a v))
    (hb : TwoSummaryBounds W L J jStar base ws q)
    (hbase : x.regs 0 = base) (hd : x.regs 1 = truncationBlocks J jStar)
    (hcount : x.regs 2 = twoSummaryCount jStar) (hdegree : x.regs 3 = stageFieldDegree jStar)
    (hx : TwoSummaryReady W ws p q ready (x.comap (summaryWordsBank 80))) :
    ∃ y, ExecBounded W L (twoSummaryCode jStar) x y (twoSummaryTime J jStar genTime) ∧
      (∀ ν : Fin (truncationBlocks J jStar), y.mem (base + ν.val) =
        (TwoBuild.bitCode ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord J u)))).val) ∧
      SummaryWordsFrame x y base (truncationBlocks J jStar) ws.scratch ws.scratchWords ∧
      TwoSummaryReady W ws p q ready (y.comap (summaryWordsBank 80)) ∧
      y.regs 0 = base ∧ y.regs 1 = truncationBlocks J jStar ∧
      y.regs 2 = twoSummaryCount jStar ∧ y.regs 3 = stageFieldDegree jStar := by
  let Y : TableFamily F2 (lagrangeQueryDictionary J) := fun c => q (TwoBuild.queryCoord J c)
  have hl := twoSummary_binary_layout T
  have hCallback : SummaryWordsCallback W L (twoSummaryEntryTime J jStar genTime) base
      ws.scratch ws.scratchWords (twoSummaryEntry jStar) twoSummarySlots
      (summaryEntryRows 0 T.data p Y (twoSummaryCoord jStar)) (TwoSummaryReady W ws p q ready) := by
    constructor
    · intro a ν i ha
      let b := (a.set 64 ν.val).set 65 i.val
      have hbReady : TwoSummaryReady W ws p q ready b := (ha.set (by decide) _).set (by decide) _
      let inv := fun t : Data 80 => TwoSummaryReady W ws p q ready t ∧ t.regs 64 = ν.val
      obtain ⟨y, hy, hyV, hyR, hyF⟩ := summaryDispatch_exec (ready := inv) (finished := TwoSummaryReady W ws p q ready)
        (post := fun _ => stageWord jStar (summaryEntryRows 0 T.data p Y (twoSummaryCoord jStar) ν i))
        (summaryEntryCase jStar) (List.finRange (twoSummaryCount jStar)) (List.mem_finRange _) hb.tableCount
        (fun t ht _ => by
          obtain ⟨u, hu, huV, huR, huF⟩ := twoSummaryEntryCase_exec hgen hstable hb ν i ht.1 ht.2
          exact ⟨u, hu, huV, huR, huF⟩)
        (fun t v ht => ⟨ht.1.set (by decide) _, ht.2⟩) (fun _ _ => rfl)
        (x := b) ⟨hbReady, rfl⟩ rfl
      refine ⟨y, ?_, hyV, hyR, hyF⟩
      simpa only [twoSummaryEntry, twoSummaryEntryTime, List.length_finRange, twoSummarySlots] using hy
    · intro a k v ha hka hkb hv
      have hf : FrameWords a (a.write k v) base (truncationBlocks J jStar) := fun j hj =>
        Data.write_mem_of_ne (x := a) (a := k) (b := j) (by unfold OutsideWords at hj; omega) v
      refine ⟨ha.fixed, hstore a.mem k v ha.generator hka hkb hv, framePacked hf hb.outputQuery ha.packed,
        positionFrame hf hb.outputPositions ha.positions, ?_⟩
      intro m hm
      rw [Data.write_mem_of_ne]
      · exact ha.stack m hm
      · have hs := hb.scratchOutput
        have hstart := hb.eval.stackStart
        have hend := hb.eval.stackEnd
        unfold DisjointWords at hs
        omega
  have hLayoutVal (c : TwoSummaryCoordinate jStar) (i : Fin (stageFieldDegree jStar)) :
      (TwoBuild.binarySummaryLayout jStar (c, i)).val = i.val + stageFieldDegree jStar * (twoSummaryCoord jStar c).val :=
    TwoBuild.summaryLayout_val jStar TwoBuild.binaryLetter (by simp) c i
  obtain ⟨y, hy, hyWords, hyFrame, hyReady, hyRegs⟩ := summary_words_for_layout_execBounded 0 hl
    (twoSummaryCoord jStar) hLayoutVal p Y hCallback hb.positive (by simpa using hb.summaryWidth)
    hb.outputFits hb.outputBelow hb.scratchOutput hbase hd hcount hdegree hx
  exact ⟨y, hy, fun ν => (hyWords ν).trans (word_of_bits_eq_two_bit_code _), hyFrame, hyReady, hyRegs⟩

/-! ## Canonical generator and its persistent input -/

/-- The generator reads the accepted preorder tree and the stage-indexed modulus table. -/
structure TwoSummaryGeneratorMemory (ws : TwoSummaryWorkspace) (path : DecodedPath) (J : ℕ)
    (mem : ℕ → ℕ) : Prop where
  tree : Block.HoldsList ws.tree path.workspaceWords mem
  moduli : EntryModuliAt ws.moduli J mem

/-- The accepted preorder and moduli survive changes to a disjoint memory interval. -/
theorem TwoSummaryGeneratorMemory.frame {ws : TwoSummaryWorkspace} {path : DecodedPath} {J base words : ℕ}
    {mem after : ℕ → ℕ} (h : TwoSummaryGeneratorMemory ws path J mem)
    (ht : DisjointWords base words ws.tree path.workspaceWords.length)
    (hm : DisjointWords base words ws.moduli (J + 1))
    (hf : ∀ a, OutsideWords base words a → after a = mem a) :
    TwoSummaryGeneratorMemory ws path J after := by
  refine ⟨h.tree.frame ?_, ?_⟩
  · intro a ha hb
    apply hf
    unfold DisjointWords at ht
    unfold OutsideWords
    omega
  · intro k hk
    rw [hf _ (outside_words_of_disjoint hm (Nat.lt_succ_of_le hk)), h.moduli k hk]

/-- A completed output-word store preserves the generator's two read-only inputs. -/
theorem TwoSummaryGeneratorMemory.store {ws : TwoSummaryWorkspace} {path : DecodedPath} {J base words a v : ℕ}
    {mem : ℕ → ℕ} (h : TwoSummaryGeneratorMemory ws path J mem)
    (ht : DisjointWords base words ws.tree path.workspaceWords.length)
    (hm : DisjointWords base words ws.moduli (J + 1))
    (ha : base ≤ a) (hb : a < base + words) :
    TwoSummaryGeneratorMemory ws path J (Function.update mem a v) := by
  apply h.frame ht hm
  intro k hk
  apply Function.update_of_ne
  unfold OutsideWords at hk
  omega

/-- The number of words reserved for the chosen branch descriptors. -/
def twoSummaryDescriptorWords (J jStar : ℕ) : ℕ := 6 * entryLevelCount jStar (J - jStar)

/-- The number of words reserved for the entry generator's DFS frames. -/
def twoSummaryGeneratorFrameWords (J jStar : ℕ) : ℕ := 6 * (entryLevelCount jStar (J - jStar) + 1)

/-- One eight-word instruction per evaluation level and per query call. -/
def twoSummaryStreamWords (J jStar : ℕ) : ℕ :=
  8 * (((J - jStar) + loweringCount jStar (J - jStar)) + 1) * (2 * J) ^ (J ^ 2 / 2)

theorem twoSummary_stream_words_le {J jStar : ℕ} {labels : TruncationLabels J jStar}
    (construction : TruncationConstruction labels) (η : Fin labels.count)
    (ν : Fin (truncationBlocks J jStar)) (u : Finset (Fin (lagrangeWidth jStar))) :
    8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ twoSummaryStreamWords J jStar := by
  let plan := pathEntryPlan construction η ν u
  have hd : entryPlanDepth plan ≤ (J - jStar) + loweringCount jStar (J - jStar) := by
    simpa only [plan, pathEntryPlan, Nat.zero_add] using
      (entry_terminal_plan_depth_le (B := 0) (J - jStar) (construction.label η).val ν
        EntryPlan.query (fun _ => Nat.zero_le _) u)
  have hc : plan.calls ≤ (2 * J) ^ (J ^ 2 / 2) := by
    simpa only [plan, pathEntryPlan, construction.stage_eq] using calls_terminalPlan_query_le (J - jStar) (construction.label η).val ν u
  unfold twoSummaryStreamWords
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (entry_stream_length_le plan 0).trans (Nat.mul_le_mul (Nat.succ_le_succ hd) hc)

/-- The three generator write ranges lie before the evaluation stack inside one scratch interval.
The accepted preorder and modulus table lie outside this interval. -/
structure TwoSummaryGeneratorBounds (W L J jStar streamWords : ℕ) (ws : TwoSummaryWorkspace) : Prop where
  numeric : EntryLevelsFit W J
  width : lagrangeWidth J < W
  degree : stageFieldDegree J ≤ W
  treeFits : Fits W (ws.tree + nodeWorkspaceWords jStar (J - jStar))
  moduliFit : Fits W (ws.moduli + J)
  descriptorsFit : Fits W (ws.descriptors + twoSummaryDescriptorWords J jStar)
  framesFit : Fits W (ws.frames + twoSummaryGeneratorFrameWords J jStar)
  streamFits : Fits W (ws.stream + streamWords)
  treeBelow : ws.tree + nodeWorkspaceWords jStar (J - jStar) ≤ L
  moduliBelow : ws.moduli + J + 1 ≤ L
  scratchBelow : ws.scratch + ws.scratchWords ≤ L
  scratchStart : ws.scratch ≤ ws.descriptors
  descriptorsEnd : ws.descriptors + twoSummaryDescriptorWords J jStar ≤ ws.frames
  framesEnd : ws.frames + twoSummaryGeneratorFrameWords J jStar ≤ ws.stream
  streamEnd : ws.stream + streamWords ≤ ws.stack
  stackEnd : ws.stack + ws.stackWords ≤ ws.scratch + ws.scratchWords
  scratchTree : DisjointWords ws.scratch ws.scratchWords ws.tree (nodeWorkspaceWords jStar (J - jStar))
  scratchModuli : DisjointWords ws.scratch ws.scratchWords ws.moduli (J + 1)
  streamSize : twoSummaryStreamWords J jStar ≤ streamWords

/-- The accepted preorder array occupies the decoder's exact tree interval. -/
theorem twoSummaryGenerator_tree_length {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (η : Fin T.labels.count) :
    (decodedPathOfTrace (J - jStar) (T.construction.label η).val).workspaceWords.length =
      nodeWorkspaceWords jStar (J - jStar) :=
  (geometryWorkspace_decodedPathOfTrace T.valid.1 _ (T.construction.label η).property).length_words

/-- Scratch writes preserve the accepted preorder and stage table for the next coordinate. -/
theorem twoSummaryGenerator_ready_stable {W L J jStar streamWords : ℕ} {ws : TwoSummaryWorkspace}
    (T : TwoBuild.Truncation J jStar) (η : Fin T.labels.count)
    (h : TwoSummaryGeneratorBounds W L J jStar streamWords ws) :
    let path := decodedPathOfTrace (J - jStar) (T.construction.label η).val
    ∀ mem after, TwoSummaryGeneratorMemory ws path J mem →
      (∀ a, OutsideWords ws.scratch ws.scratchWords a → after a = mem a) →
      TwoSummaryGeneratorMemory ws path J after := by
  intro path mem after hm hf
  refine hm.frame ?_ h.scratchModuli hf
  simpa only [path, twoSummaryGenerator_tree_length] using h.scratchTree

/-- Completed summary stores preserve the accepted preorder and stage table. -/
theorem twoSummaryGenerator_ready_store {W J jStar base : ℕ} {ws : TwoSummaryWorkspace}
    (T : TwoBuild.Truncation J jStar) (η : Fin T.labels.count)
    (ht : DisjointWords base (truncationBlocks J jStar) ws.tree (nodeWorkspaceWords jStar (J - jStar)))
    (hm : DisjointWords base (truncationBlocks J jStar) ws.moduli (J + 1)) :
    let path := decodedPathOfTrace (J - jStar) (T.construction.label η).val
    ∀ mem a v, TwoSummaryGeneratorMemory ws path J mem → base ≤ a → a < base + truncationBlocks J jStar →
      Fits W v → TwoSummaryGeneratorMemory ws path J (Function.update mem a v) := by
  intro path mem a v hmem ha hb _
  refine hmem.store ?_ hm ha hb
  simpa only [path, twoSummaryGenerator_tree_length] using ht

/-- Instantiate the summary producer's generator contract with the canonical bounded program. -/
theorem twoSummaryGeneratorSpec_of_bounds {W L J jStar streamWords : ℕ} {ws : TwoSummaryWorkspace}
    (T : TwoBuild.Truncation J jStar) (η : Fin T.labels.count)
    (h : TwoSummaryGeneratorBounds W L J jStar streamWords ws) :
    let path := decodedPathOfTrace (J - jStar) (T.construction.label η).val
    TwoSummaryGeneratorSpec W L (entryGeneratorCost jStar (J - jStar)) ws T.construction η
      (TwoSummaryGeneratorMemory ws path J) := by
  dsimp only
  constructor
  intro x ν u hmem hb ht hn hu htree hmod hd hf hs
  have hsize := (twoSummary_stream_words_le T.construction η ν u.val).trans h.streamSize
  have htop := T.construction.stage_eq
  have hs₀ := h.scratchStart
  have hs₁ := h.descriptorsEnd
  have hs₂ := h.framesEnd
  have hs₃ := h.streamEnd
  have hs₄ := h.stackEnd
  have hsL := h.scratchBelow
  have htd := h.scratchTree
  have hmd := h.scratchModuli
  obtain ⟨y, hy, hyEnd, hyStream, hyFrame⟩ := entry_generator_code_execBounded
    (L := L) (streamSpace := streamWords) x T.construction T.valid η ν u.val hb (ht.trans htop.symm) hn
    (by rw [entry_mask_eq_finset_position_mask]; exact hu) htree hmod hd hf hs
    (by simpa only [htop] using h.numeric) (by simpa only [htop] using h.width) hmem.tree
    (by simpa only [htop] using hmem.moduli)
    (entry_decoded_path_words_fit (J - jStar) (T.construction.label η).val
      (by simpa only [htop] using h.width.le) (by simpa only [htop] using h.degree))
    h.treeFits (by simpa only [Nat.add_assoc, htop] using h.moduliFit) h.descriptorsFit h.framesFit h.streamFits
    (by unfold DisjointWords at htd ⊢; unfold twoSummaryDescriptorWords at hs₁; omega)
    (by rw [htop]; unfold DisjointWords at hmd ⊢; unfold twoSummaryDescriptorWords at hs₁; omega)
    (Or.inl hs₁) (Or.inl (by unfold twoSummaryDescriptorWords at hs₁; omega)) (Or.inl hs₂)
    h.treeBelow (by simpa only [Nat.add_assoc, htop] using h.moduliBelow)
    (by unfold twoSummaryDescriptorWords at hs₁; omega)
    (by unfold twoSummaryGeneratorFrameWords at hs₂; omega) (by omega) hsize
  refine ⟨y, hy, hyEnd, h.streamFits.of_le (by omega), by omega, Or.inr (by omega), hyStream, ?_, ?_⟩
  · intro a ha
    apply hyFrame <;> unfold OutsideWords at ha ⊢ <;>
      unfold twoSummaryDescriptorWords at hs₁ <;> unfold twoSummaryGeneratorFrameWords at hs₂ <;> omega
  · intro i hi
    apply hyFrame <;> apply Or.inr <;> unfold twoSummaryDescriptorWords at hs₁ <;>
      unfold twoSummaryGeneratorFrameWords at hs₂ <;> omega

end DesignPIR.Lib.TwoServers
