import DesignPIR.Lib.TwoServers.SummaryBounds

/-! Assemble the direct server's exact terminal summary array from bounded two-word callbacks. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM Finset RamKit Summaries SummariesAlt Tables TwoServers
open private summaryActiveEmbedding positionFrame framePacked summaryEvalTime
  from DesignPIR.Lib.TwoServers.SummaryPrepare

set_option autoImplicit false

/-- The first 80 slots keep the original summary callback's register numbering. -/
def directSummaryLegacyBank : Fin 80 → Fin 83 := Fin.castLE (by decide)

/-- Slots 80 and 81 carry the high shared mask and expanded shared word. -/
structure DirectSummaryFixed {J : ℕ} (W : ℕ) (ws : TwoSummaryWorkspace)
    (sharedMask sharedWord : ℕ) (x : Data 83) : Prop where
  legacy : TwoSummaryFixed (J := J) ws (sharedMask % 2 ^ W) (sharedWord % 2 ^ W)
    (x.comap directSummaryLegacyBank)
  maskHigh : x.regs 80 = sharedMask / 2 ^ W
  wordHigh : x.regs 81 = sharedWord / 2 ^ W

/-- Restrict a terminal embedding to the selected cutoff positions. -/
abbrev directSummaryActiveEmbedding {jStar m : ℕ} (embed : Fin (lagrangeWidth jStar) ↪ Fin m)
    (c : TwoSummaryCoordinate jStar) : c.1.val ↪ Fin m :=
  summaryActiveEmbedding embed c

/-- Numeric and disjointness premises for the direct summary producer. -/
structure DirectSummaryBounds (W L J jStar base : ℕ) (ws : TwoSummaryWorkspace)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) : Prop where
  positive : 0 < W
  width : lagrangeWidth J ≤ 2 * W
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
  scratchQuery : DisjointWords ws.scratch ws.scratchWords ws.query (WordRAM.pack W q).length
  stackStart : ws.scratch ≤ ws.stack
  stackEnd : ws.stack + ws.stackWords ≤ ws.scratch + ws.scratchWords

/-- The shared allocation separates the output, its scratch, and the read-only inputs. -/
theorem directSummaryBounds_of_workspace {W L J jStar base tree positions : ℕ}
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hCut : 1 ≤ jStar) (hStage : jStar ≤ J) (hWidth : lagrangeWidth J ≤ 2 * W)
    (hCutWidth : lagrangeWidth jStar ≤ W) (hSummary : summaryLength jStar 2 ≤ W)
    (hQuery : 3 + (WordRAM.pack W q).length ≤ base)
    (hPositions : positions + TwoSummaryPositionWords J jStar ≤ base)
    (hFit : Fits W (twoSummaryWorkspaceEnd J jStar base))
    (hBelow : twoSummaryWorkspaceEnd J jStar base ≤ L) :
    DirectSummaryBounds W L J jStar base (twoSummaryWorkspace J jStar base tree positions) q := by
  let outEnd := base + truncationBlocks J jStar
  let slot := twoSummarySlotWords J
  have hJ := hCut.trans hStage
  have hOut : outEnd ≤ twoSummaryWorkspaceEnd J jStar base := Nat.le_add_right _ _
  have hBase : base ≤ twoSummaryWorkspaceEnd J jStar base := (Nat.le_add_right _ _).trans hOut
  have hSlot : slot ≤ twoSummaryWorkspaceEnd J jStar base := by
    change slot ≤ outEnd + 5 * slot
    omega
  have hPos : 0 < W := by
    have hLag : 0 < lagrangeWidth jStar := by
      unfold lagrangeWidth
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := jStar)
      omega
    exact hLag.trans_le hCutWidth
  refine
    { positive := hPos
      width := hWidth
      cutoffWidth := hCutWidth
      tableCount := hFit.of_le ((twoSummary_count_le_slot hJ hStage).trans hSlot)
      summaryWidth := hSummary
      outputFits := hFit.of_le hOut
      outputBelow := hOut.trans hBelow
      positionsFit := hFit.of_le (hPositions.trans hBase)
      positionsBelow := hPositions.trans (hBase.trans hBelow)
      scratchPositions := Or.inr (hPositions.trans (Nat.le_add_right ..))
      scratchOutput := Or.inr le_rfl
      outputPositions := Or.inr hPositions
      outputQuery := Or.inr hQuery
      scratchQuery := Or.inr (hQuery.trans (Nat.le_add_right ..))
      stackStart := by change outEnd ≤ outEnd + 3 * slot; omega
      stackEnd := by change outEnd + 3 * slot + slot ≤ outEnd + 4 * slot; omega }

/-- The caller supplies the generator invariant alongside the fixed input words. -/
structure DirectSummaryReady {J jStar : ℕ} (W : ℕ) (ws : TwoSummaryWorkspace)
    {labels : TruncationLabels J jStar} (p : TabulationPair F2 labels)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (generatorReady : (ℕ → ℕ) → Prop) (x : Data 83) : Prop where
  fixed : DirectSummaryFixed (J := J) W ws (finsetPositionMask (labels.path p.1).sharedPositions)
    (wordOfBits (summarySharedBits p.2)) x
  generator : generatorReady x.mem
  packed : Block.HoldsList ws.query (WordRAM.pack W q) x.mem
  positions : TwoSummaryPositionsAt ws.positions (labels.path p.1) x.mem
  stack : ∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k))

/-- Scatter the selected cutoff letters onto the two-word completed root query. -/
structure DirectSummaryScatterSpec {J jStar : ℕ} (W L : ℕ) (ws : TwoSummaryWorkspace)
    {labels : TruncationLabels J jStar} (p : TabulationPair F2 labels)
    (scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83) : Prop where
  exec : ∀ (x : Data 83) (ν : Fin (truncationBlocks J jStar)) (c : TwoSummaryCoordinate jStar),
    x.regs 64 = ν.val →
    DirectSummaryFixed (J := J) W ws (finsetPositionMask (labels.path p.1).sharedPositions)
      (wordOfBits (summarySharedBits p.2)) x →
    TwoSummaryPositionsAt ws.positions (labels.path p.1) x.mem →
    ∃ y, ExecBounded W L (scatter c) x y (14 * c.1.val.card + 21) ∧ y.mem = x.mem ∧
      y.regs 64 = ν.val ∧ y.regs 79 = finsetPositionMask c.1.val ∧
      DirectSummaryFixed (J := J) W ws (finsetPositionMask (labels.path p.1).sharedPositions)
        (wordOfBits (summarySharedBits p.2)) y ∧
      let φ := directSummaryActiveEmbedding ((labels.path p.1).terminalEmbedding ν) c
      ((Cond.eq (17 : Fin 83) 19).Holds y ↔ wordConsistent φ p.2 c.2) ∧
      (wordConsistent φ p.2 c.2 →
        let z := TwoBuild.bitCode (completeWord 0 p.2 φ c.2)
        y.regs 65 = z.val % 2 ^ W ∧ y.regs 82 = z.val / 2 ^ W)

/-- Execute the original path plan on the packed table read at the completed query. -/
structure DirectSummaryEvalSpec {J jStar : ℕ} (W L time : ℕ) (ws : TwoSummaryWorkspace)
    (T : TwoBuild.Truncation J jStar) (p : TabulationPair F2 T.labels)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) (ready : (ℕ → ℕ) → Prop)
    (eval : Code Basis.standard 83) : Prop where
  exec : ∀ (x : Data 83) (ν : Fin (truncationBlocks J jStar))
    (u : lagrangeQueryDictionary jStar) (z : Bits (lagrangeWidth J)),
    DirectSummaryFixed (J := J) W ws (finsetPositionMask (T.labels.path p.1).sharedPositions)
      (wordOfBits (summarySharedBits p.2)) x →
    ready x.mem → Block.HoldsList ws.query (WordRAM.pack W q) x.mem →
    (∀ k < ws.stackWords, Fits W (x.mem (ws.stack + k))) →
    x.regs 64 = ν.val → x.regs 79 = finsetPositionMask u.val →
    x.regs 65 = (TwoBuild.bitCode z).val % 2 ^ W → x.regs 82 = (TwoBuild.bitCode z).val / 2 ^ W →
    ∃ y, ExecBounded W L eval x y time ∧
      y.regs 3 = stageWord jStar ((pathEntryPlan T.construction p.1 ν u.val).eval
        (cast (congrArg StageEntries T.construction.stage_eq.symm)
          (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z)))) ∧
      DirectSummaryFixed (J := J) W ws (finsetPositionMask (T.labels.path p.1).sharedPositions)
        (wordOfBits (summarySharedBits p.2)) y ∧
      FrameWords x y ws.scratch ws.scratchWords ∧
      (∀ k < ws.stackWords, Fits W (y.mem (ws.stack + k)))

private def directSummarySlots : SummaryWordsSlots 83 := ⟨64, 65, 3, by decide⟩

private noncomputable def directSummaryEntryCase {jStar : ℕ}
    (scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83)
    (eval : Code Basis.standard 83) (i : Fin (twoSummaryCount jStar)) : Code Basis.standard 83 :=
  .seq (scatter ((twoSummaryCoord jStar).symm i))
    (.branch (.eq 17 19) eval (.op (.const 3 0)))

private noncomputable def directSummaryEntry (jStar : ℕ)
    (scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83)
    (eval : Code Basis.standard 83) : Code Basis.standard 83 :=
  (List.finRange (twoSummaryCount jStar)).foldr (fun i rest =>
    .seq (.op (.const 18 i.val)) (.branch (.eq 65 18) (directSummaryEntryCase scatter eval i) rest))
    (.op (.const 3 0))

/-- Pack one word per cutoff summary using the two-word query callback. -/
noncomputable def directSummaryCode (jStar : ℕ)
    (scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83)
    (eval : Code Basis.standard 83) : Code Basis.standard 93 :=
  summaryWordsCode (directSummaryEntry jStar scatter eval) directSummarySlots

def directSummaryEntryTime (jStar evalTime : ℕ) : ℕ :=
  evalTime + 14 * lagrangeQueryCap jStar + 24 + 3 * twoSummaryCount jStar

def directSummaryTime (J jStar evalTime : ℕ) : ℕ :=
  summaryWordsTime (truncationBlocks J jStar) (twoSummaryCount jStar)
    (directSummaryEntryTime jStar evalTime)

/-- The legacy arithmetic allowance also covers dispatch and the widened scatter when
the entry interpreter's own cost is supplied as a parameter. -/
theorem directSummary_time_le_twoSummaryTime {J jStar evalTime : ℕ}
    (hCut : 1 ≤ jStar) (hStage : jStar ≤ J) :
    directSummaryTime J jStar evalTime ≤ twoSummaryTime J jStar evalTime := by
  let calls := (2 * J) ^ (J ^ 2 / 2)
  have hJ := hCut.trans hStage
  have hCalls : 1 ≤ calls := Nat.one_le_pow _ _ (by omega)
  have hCap : lagrangeQueryCap jStar ≤ lagrangeQueryCap J :=
    Nat.add_le_add_left (Nat.choose_le_choose _ hStage) _
  have hOracle : 9 * lagrangeQueryCap J + 57 ≤
      calls * queryOracleCost (lagrangeWidth J) (lagrangeQueryCap J) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hCalls)
    rw [Nat.one_mul]
    unfold queryOracleCost
    omega
  have hEntry : directSummaryEntryTime jStar evalTime ≤ twoSummaryEntryTime J jStar evalTime := by
    dsimp only [directSummaryEntryTime, twoSummaryEntryTime, summaryEvalTime]
    dsimp only [calls] at hOracle
    omega
  unfold directSummaryTime twoSummaryTime summaryWordsTime
  gcongr

/-- An entry-evaluation bound exponential in a stage power bounds the entire direct summary. -/
theorem directSummary_time_from_eval_bound {J jStar evalTime C m : ℕ}
    (hCut : 1 ≤ jStar) (hStage : jStar ≤ J) (hEval : evalTime ≤ 2 ^ (C * J ^ m)) :
    directSummaryTime J jStar evalTime ≤ 2 ^ ((C + 65) * J ^ max 3 m) :=
  (directSummary_time_le_twoSummaryTime hCut hStage).trans
    (twoSummary_time_from_generator_bound hCut hStage hEval)

/-- A register frame keeps the fixed callback inputs available across both calls. -/
theorem DirectSummaryFixed.of_frame {W J : ℕ} {ws : TwoSummaryWorkspace} {mask word : ℕ}
    {x y : Data 83} (hx : DirectSummaryFixed (J := J) W ws mask word x)
    (h : ∀ i : Fin 83, 66 ≤ i.val → i ≠ 79 → i ≠ 82 → y.regs i = x.regs i) :
    DirectSummaryFixed (J := J) W ws mask word y := by
  have hkeep (i : Fin 80) (hi : 66 ≤ i.val) (hi' : i.val < 79) :
      (y.comap directSummaryLegacyBank).regs i = (x.comap directSummaryLegacyBank).regs i :=
    h _ hi (fun he => by have := congrArg Fin.val he; change i.val = 79 at this; omega)
      (fun he => by have := congrArg Fin.val he; change i.val = 82 at this; omega)
  have hl : TwoSummaryFixed (J := J) ws (mask % 2 ^ W) (word % 2 ^ W)
      (y.comap directSummaryLegacyBank) := by
    have hl := hx.legacy
    unfold TwoSummaryFixed at hl ⊢
    simpa only [hkeep 66 (by decide) (by decide), hkeep 67 (by decide) (by decide),
      hkeep 68 (by decide) (by decide), hkeep 69 (by decide) (by decide), hkeep 70 (by decide) (by decide),
      hkeep 71 (by decide) (by decide), hkeep 72 (by decide) (by decide), hkeep 73 (by decide) (by decide),
      hkeep 74 (by decide) (by decide), hkeep 75 (by decide) (by decide), hkeep 76 (by decide) (by decide),
      hkeep 77 (by decide) (by decide), hkeep 78 (by decide) (by decide)] using hl
  exact ⟨hl, (h 80 (by decide) (by decide) (by decide)).trans hx.maskHigh,
    (h 81 (by decide) (by decide) (by decide)).trans hx.wordHigh⟩

private theorem DirectSummaryReady.set {W J jStar : ℕ} {ws : TwoSummaryWorkspace}
    {labels : TruncationLabels J jStar} {p : TabulationPair F2 labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 83}
    (hx : DirectSummaryReady W ws p q ready x) {r : Fin 83} (hr : r.val < 66) (v : ℕ) :
    DirectSummaryReady W ws p q ready (x.set r v) := by
  refine ⟨hx.fixed.of_frame ?_, hx.generator, hx.packed, hx.positions, hx.stack⟩
  intro i hi _ _
  exact Data.set_regs_of_ne (fun he => by have hh := congrArg Fin.val he; omega) _

private theorem directSummaryEntryCase_exec {W L J jStar base evalTime : ℕ} {ws : TwoSummaryWorkspace}
    {T : TwoBuild.Truncation J jStar} {p : TabulationPair F2 T.labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 83}
    {scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83} {eval : Code Basis.standard 83}
    (hscatter : DirectSummaryScatterSpec W L ws p scatter)
    (heval : DirectSummaryEvalSpec W L evalTime ws T p q ready eval)
    (hstable : ∀ mem mem', ready mem →
      (∀ a, OutsideWords ws.scratch ws.scratchWords a → mem' a = mem a) → ready mem')
    (hb : DirectSummaryBounds W L J jStar base ws q)
    (ν : Fin (truncationBlocks J jStar)) (i : Fin (twoSummaryCount jStar))
    (hx : DirectSummaryReady W ws p q ready x) (hν : x.regs 64 = ν.val) :
    ∃ y, ExecBounded W L (directSummaryEntryCase scatter eval i) x y
        (evalTime + 14 * lagrangeQueryCap jStar + 24) ∧
      y.regs 3 = stageWord jStar (summaryEntryRows 0 T.data p
        (fun c => q (TwoBuild.queryCoord J c)) (twoSummaryCoord jStar) ν i) ∧
      DirectSummaryReady W ws p q ready y ∧ FrameWords x y ws.scratch ws.scratchWords := by
  classical
  let c := (twoSummaryCoord jStar).symm i
  have hcap : c.1.val.card ≤ lagrangeQueryCap jStar := (Finset.mem_filter.mp c.1.property).2
  let φ := directSummaryActiveEmbedding ((T.labels.path p.1).terminalEmbedding ν) c
  have hentry := summary_entry_rows_eq_path_plan 0 T.valid T.matchesData p ν
    (fun u => q (TwoBuild.queryCoord J u)) (twoSummaryCoord jStar) i
  change _ = (if wordConsistent φ p.2 c.2 then
    (pathEntryPlan T.construction p.1 ν c.1.val).eval
      (cast (congrArg StageEntries T.construction.stage_eq.symm)
        (EntryVector.ofBinary (tableRead (fun p => q (TwoBuild.queryCoord J p)) (completeWord 0 p.2 φ c.2))))
    else 0) at hentry
  obtain ⟨a, ha, ham, haν, haMask, haFixed, haConsistent, haWord⟩ :=
    hscatter.exec x ν c hν hx.fixed hx.positions
  by_cases hcons : wordConsistent φ p.2 c.2
  · obtain ⟨y, hy, hyV, hyR, hyM, hyStack⟩ := heval.exec a ν c.1 _ haFixed
      (ham.symm ▸ hx.generator) (ham.symm ▸ hx.packed) (ham.symm ▸ hx.stack) haν haMask
      (haWord hcons).1 (haWord hcons).2
    have hframe : FrameWords x y ws.scratch ws.scratchWords := by
      intro b h
      exact (hyM b h).trans (congrFun ham b)
    refine ⟨y, (ha.seq (ExecBounded.branch_pos (haConsistent.mpr hcons) hy)).mono (by omega),
      ?_, ⟨hyR, hstable x.mem y.mem hx.generator hframe, framePacked hframe hb.scratchQuery hx.packed,
        positionFrame hframe hb.scratchPositions hx.positions, hyStack⟩, hframe⟩
    rw [hentry, ite_eq_left hcons]
    exact hyV
  · let y := a.set 3 0
    have ht : ExecBounded W L (.op (.const 3 0) : Code Basis.standard 83) a y 1 :=
      ExecBounded.const (Nat.two_pow_pos _)
    have hy : DirectSummaryReady W ws p q ready y :=
      (show DirectSummaryReady W ws p q ready a from
        ⟨haFixed, ham.symm ▸ hx.generator, ham.symm ▸ hx.packed, ham.symm ▸ hx.positions, ham.symm ▸ hx.stack⟩).set
          (by decide) 0
    exact ⟨y, (ha.seq (ExecBounded.branch_neg (fun hh => hcons (haConsistent.mp hh)) ht)).mono (by omega),
      by rw [hentry, ite_eq_right hcons, stage_word_zero]; rfl, hy, fun b _ => congrFun ham b⟩

private theorem summaryDispatch_exec {N W L cost scratch scratchWords : ℕ} {i : Fin N} {ready finished : Data 83 → Prop}
    {post : Data 83 → ℕ} (cases : Fin N → Code Basis.standard 83) (ordinals : List (Fin N))
    (hi : i ∈ ordinals) (hN : Fits W N)
    (hcase : ∀ x, ready x → x.regs 65 = i.val →
      ∃ y, ExecBounded W L (cases i) x y cost ∧ y.regs 3 = post x ∧ finished y ∧
        FrameWords x y scratch scratchWords)
    (hset : ∀ x v, ready x → ready (x.set 18 v))
    (hpost : ∀ x v, post (x.set 18 v) = post x)
    {x : Data 83} (hx : ready x) (hxVal : x.regs 65 = i.val) :
    ∃ y, ExecBounded W L
      (ordinals.foldr (fun k rest => .seq (.op (.const 18 k.val)) (.branch (.eq 65 18) (cases k) rest))
        (.op (.const 3 0))) x y (cost + 3 * ordinals.length) ∧
      y.regs 3 = post x ∧ finished y ∧ FrameWords x y scratch scratchWords := by
  induction ordinals generalizing x with
  | nil => simp at hi
  | cons k rest ih =>
    let a := x.set 18 k.val
    have ha : ExecBounded W L (.op (.const 18 k.val) : Code Basis.standard 83) x a 1 :=
      ExecBounded.const (hN.of_le k.isLt.le)
    have haReg : a.regs 65 = i.val := hxVal
    by_cases he : k = i
    · subst k
      obtain ⟨y, hy, hyV, hyR, hyF⟩ := hcase a (hset x _ hx) haReg
      have hc : (Cond.eq (65 : Fin 83) 18).Holds a := by rw [Cond.holds_eq, haReg]; rfl
      exact ⟨y, (ha.seq (ExecBounded.branch_pos hc hy)).mono (by simp only [List.length_cons]; omega),
        hyV.trans (hpost _ _), hyR, hyF⟩
    · obtain ⟨y, hy, hyV, hyR, hyF⟩ := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm he))
        (hset x _ hx) haReg
      have hc : ¬ (Cond.eq (65 : Fin 83) 18).Holds a := by
        rw [Cond.holds_eq, haReg]
        intro h
        exact he (Fin.ext h.symm)
      exact ⟨y, (ha.seq (ExecBounded.branch_neg hc hy)).mono (by simp only [List.length_cons]; omega),
        hyV.trans (hpost _ _), hyR, hyF⟩

set_option maxHeartbeats 800000 in
/-- Return the canonical binary summary array. All remaining
memory is framed by the output and scratch ranges, and the fixed callback inputs survive. -/
theorem directSummaryCode_execBounded {W L J jStar base evalTime : ℕ} {ws : TwoSummaryWorkspace}
    {T : TwoBuild.Truncation J jStar} {p : TabulationPair F2 T.labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 93}
    {scatter : TwoSummaryCoordinate jStar → Code Basis.standard 83} {eval : Code Basis.standard 83}
    (hscatter : DirectSummaryScatterSpec W L ws p scatter)
    (heval : DirectSummaryEvalSpec W L evalTime ws T p q ready eval)
    (hstable : ∀ mem mem', ready mem →
      (∀ a, OutsideWords ws.scratch ws.scratchWords a → mem' a = mem a) → ready mem')
    (hstore : ∀ mem a v, ready mem → base ≤ a → a < base + truncationBlocks J jStar →
      Fits W v → ready (Function.update mem a v))
    (hb : DirectSummaryBounds W L J jStar base ws q)
    (hbase : x.regs 0 = base) (hd : x.regs 1 = truncationBlocks J jStar)
    (hcount : x.regs 2 = twoSummaryCount jStar) (hdegree : x.regs 3 = stageFieldDegree jStar)
    (hx : DirectSummaryReady W ws p q ready (x.comap (summaryWordsBank 83))) :
    ∃ y, ExecBounded W L (directSummaryCode jStar scatter eval) x y (directSummaryTime J jStar evalTime) ∧
      (∀ ν : Fin (truncationBlocks J jStar), y.mem (base + ν.val) =
        (TwoBuild.bitCode ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord J u)))).val) ∧
      SummaryWordsFrame x y base (truncationBlocks J jStar) ws.scratch ws.scratchWords ∧
      DirectSummaryReady W ws p q ready (y.comap (summaryWordsBank 83)) ∧
      y.regs 0 = base ∧ y.regs 1 = truncationBlocks J jStar ∧
      y.regs 2 = twoSummaryCount jStar ∧ y.regs 3 = stageFieldDegree jStar := by
  let Y : TableFamily F2 (lagrangeQueryDictionary J) := fun c => q (TwoBuild.queryCoord J c)
  have hl := twoSummary_binary_layout T
  have hCallback : SummaryWordsCallback W L (directSummaryEntryTime jStar evalTime) base
      ws.scratch ws.scratchWords (directSummaryEntry jStar scatter eval) directSummarySlots
      (summaryEntryRows 0 T.data p Y (twoSummaryCoord jStar)) (DirectSummaryReady W ws p q ready) := by
    constructor
    · intro a ν i ha
      let b := (a.set 64 ν.val).set 65 i.val
      have hbReady : DirectSummaryReady W ws p q ready b := (ha.set (by decide) _).set (by decide) _
      let inv := fun t : Data 83 => DirectSummaryReady W ws p q ready t ∧ t.regs 64 = ν.val
      obtain ⟨y, hy, hyV, hyR, hyF⟩ := summaryDispatch_exec (ready := inv) (finished := DirectSummaryReady W ws p q ready)
        (post := fun _ => stageWord jStar (summaryEntryRows 0 T.data p Y (twoSummaryCoord jStar) ν i))
        (directSummaryEntryCase scatter eval) (List.finRange (twoSummaryCount jStar)) (List.mem_finRange _) hb.tableCount
        (fun t ht _ => by
          obtain ⟨u, hu, huV, huR, huF⟩ := directSummaryEntryCase_exec hscatter heval hstable hb ν i ht.1 ht.2
          exact ⟨u, hu, huV, huR, huF⟩)
        (fun t v ht => ⟨ht.1.set (by decide) _, ht.2⟩) (fun _ _ => rfl)
        (x := b) ⟨hbReady, rfl⟩ rfl
      refine ⟨y, ?_, hyV, hyR, hyF⟩
      simpa only [directSummaryEntry, directSummaryEntryTime, List.length_finRange, directSummarySlots] using hy
    · intro a k v ha hka hkb hv
      have hf : FrameWords a (a.write k v) base (truncationBlocks J jStar) := fun j hj =>
        Data.write_mem_of_ne (x := a) (a := k) (b := j) (by unfold OutsideWords at hj; omega) v
      refine ⟨ha.fixed.of_frame (fun _ _ _ _ => rfl), hstore a.mem k v ha.generator hka hkb hv, framePacked hf hb.outputQuery ha.packed,
        positionFrame hf hb.outputPositions ha.positions, ?_⟩
      intro m hm
      rw [Data.write_mem_of_ne]
      · exact ha.stack m hm
      · have hs := hb.scratchOutput
        have hstart := hb.stackStart
        have hend := hb.stackEnd
        unfold DisjointWords at hs
        omega
  have hLayoutVal (c : TwoSummaryCoordinate jStar) (i : Fin (stageFieldDegree jStar)) :
      (TwoBuild.binarySummaryLayout jStar (c, i)).val = i.val + stageFieldDegree jStar * (twoSummaryCoord jStar c).val :=
    TwoBuild.summaryLayout_val jStar TwoBuild.binaryLetter (by simp) c i
  obtain ⟨y, hy, hyWords, hyFrame, hyReady, hyRegs⟩ := summary_words_for_layout_execBounded 0 hl
    (twoSummaryCoord jStar) hLayoutVal p Y hCallback hb.positive (by simpa using hb.summaryWidth)
    hb.outputFits hb.outputBelow hb.scratchOutput hbase hd hcount hdegree hx
  exact ⟨y, hy, fun ν => (hyWords ν).trans (word_of_bits_eq_two_bit_code _), hyFrame, hyReady, hyRegs⟩

end DesignPIR.Lib.RTwoTime
