import DesignPIR.Lib.TwoServers.WideSummarySetup
import DesignPIR.Lib.TwoServers.WidePairRank
import DesignPIR.Lib.TwoServers.SummaryBounds

/-! # Produce the exact per-terminal query summaries for an accepted pair -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM RamKit Summaries SummariesAlt Tables

/-- The caller supplies the output base in r29, above its input and decoded geometry. -/
noncomputable def wideSummaryCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (wideSummarySetupCode jStar) <|
    .seq wideSummaryMemoryCode ((twoSummaryCode jStar).rename wideSummaryBank)

def wideSummaryTime (J jStar genTime : ℕ) : ℕ :=
  31 + (wideSummaryMemoryTime J + twoSummaryTime J jStar genTime)

private theorem summary_pos_word_lt {J jStar : ℕ} (ν : Fin (truncationBlocks J jStar))
    (i : Fin (lagrangeWidth jStar)) :
    ν.val * lagrangeWidth jStar + i.val < TwoSummaryPositionWords J jStar := by
  have h := Nat.mul_le_mul_right (lagrangeWidth jStar) (Nat.succ_le_of_lt ν.isLt)
  rw [Nat.succ_mul] at h
  unfold TwoSummaryPositionWords
  omega

set_option maxHeartbeats 1800000 in
theorem wideSummaryCode_execBounded {W L H J jStar base genTime : ℕ}
    {T : TwoBuild.Truncation J jStar} {p : TabulationPair F2 T.labels}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord J))} {ready : (ℕ → ℕ) → Prop} {x : Data 160}
    (hCut : 1 ≤ jStar) (hJ : jStar ≤ J) (hW : lagrangeWidth J ≤ W)
    (hDegree : stageFieldDegree J < W) (hSummary : summaryLength jStar 2 ≤ W)
    (h5 : x.regs 5 = 1) (h11 : x.regs 11 = J) (h14 : x.regs 14 = truncationBlocks J jStar)
    (h29 : x.regs 29 = base) (hp : WideRankedPairData H T p x)
    (hQuery : 3 + (WordRAM.pack W q).length ≤ base)
    (hPack : Block.HoldsList 3 (WordRAM.pack W q) x.mem)
    (hPos : x.regs 24 + TwoSummaryPositionWords J jStar ≤ base)
    (hFit : Fits W (twoSummaryWorkspaceEnd J jStar base))
    (hBelow : twoSummaryWorkspaceEnd J jStar base ≤ L)
    (hGen : TwoSummaryGeneratorSpec W L genTime
      (twoSummaryWorkspace J jStar base (x.regs 30) (x.regs 24)) T.construction p.1 ready)
    (hReady : ∀ mem, (∀ a < base, mem a = x.mem a) →
      EntryModuliAt (twoSummaryWorkspace J jStar base (x.regs 30) (x.regs 24)).moduli J mem → ready mem)
    (hStable : ∀ mem mem', ready mem →
      (∀ a, OutsideWords (twoSummaryWorkspace J jStar base (x.regs 30) (x.regs 24)).scratch
        (twoSummaryWorkspace J jStar base (x.regs 30) (x.regs 24)).scratchWords a → mem' a = mem a) → ready mem')
    (hStore : ∀ mem a v, ready mem → base ≤ a → a < base + truncationBlocks J jStar →
      Fits W v → ready (Function.update mem a v)) :
    ∃ y, ExecBounded W L (wideSummaryCode jStar) x y (wideSummaryTime J jStar genTime) ∧
      (∀ ν : Fin (truncationBlocks J jStar), y.mem (base + ν.val) =
        (TwoBuild.bitCode ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord J u)))).val) ∧
      (∀ a < base, y.mem a = x.mem a) ∧ ∀ r : Fin 160, r.val < 32 → y.regs r = x.regs r := by
  let d := truncationBlocks J jStar
  let first := base + d
  let slot := twoSummarySlotWords J
  let ws := twoSummaryWorkspace J jStar base (x.regs 30) (x.regs 24)
  have hJ1 := hCut.trans hJ
  have hjCube : J ≤ J ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hJ1 (show 1 ≤ 3 by decide)
  have hcube1 := hJ1.trans hjCube
  have hRoom : J + 1 + stageFieldDegree J < slot := by
    change J + 1 + 4 * (J + 1) < 2 ^ (64 * J ^ 3)
    exact (show J + 1 + 4 * (J + 1) ≤ 64 * J ^ 3 by omega).trans_lt Nat.lt_two_pow_self
  have hFi : Fits W (first + 5 * slot) := hFit
  have hs : slot ≤ first + 5 * slot := by omega
  have hSlot := hFi.of_le hs
  have hSetupWide : Fits W (2 ^ (J + 1)) := hSlot.of_le (Nat.pow_le_pow_right two_pos (by omega))
  have hSetupCap : Fits W (J * (J - 1)) := hSlot.of_le (by
    have h := (Nat.mul_le_mul_left J (Nat.sub_le J 1)).trans (show J * J ≤ J ^ 3 by
      rw [← pow_two]
      exact Nat.pow_le_pow_right hJ1 (by decide))
    exact (h.trans (by omega : J ^ 3 ≤ 64 * J ^ 3)).trans Nat.lt_two_pow_self.le)
  have hSetupDegree : Fits W (stageFieldDegree jStar) := hSlot.of_le (by
    unfold stageFieldDegree at hRoom ⊢
    omega)
  have hSetupCount : Fits W (twoSummaryCount jStar) := hSlot.of_le (twoSummary_count_le_slot hJ1 hJ)
  have hEnd : Fits W (x.regs 29 + d + 5 * slot) := h29.symm ▸ hFi
  obtain ⟨a, ha, ha64, ha65, ha66, ha67, ha140, ha141, ha142, ha143, ha144, ha145,
    ha146, ha147, ha148, ha149, ha150, ha151, ha152, ha157, ha32, ha33, haMem, haRegs⟩ :=
    wideSummarySetupCode_execBounded (L := L) hJ1 h5 h11 h14 hSetupCount hSetupDegree hSetupWide hSetupCap hEnd hRoom
  simp only [h29] at ha64 ha141 ha142 ha143 ha144 ha145 ha32
  obtain ⟨b, hb, hbMod, hbZero, hbMem, hbRegs⟩ := wideSummaryMemoryCode_execBounded
    (L := L) (J := J) (first := first) hDegree hFi hBelow hRoom
    ((haRegs 5 (by decide)).trans h5) ha32 ha33 ha141 ha145 ha157
  have keep (r : Fin 160) (hr : 64 ≤ r.val) (hr' : r.val < 154) : b.regs r = a.regs r :=
    hbRegs r (Or.inr hr) hr'
  have hBefore (i : ℕ) (hi : i < base) : b.mem i = x.mem i :=
    (hbMem i (hi.trans_le (Nat.le_add_right _ _))).trans (congrFun haMem i)
  have hbBounds := twoSummaryBounds_of_workspace (tree := x.regs 30) q hCut hJ hW hDegree hSummary hQuery hPos hFit hBelow
  let v := b.comap wideSummaryBank
  let u := v.comap (summaryWordsBank 80)
  have hWord : x.regs 27 = wordOfBits (summarySharedBits p.2) := by
    rw [hp.sharedWord, hp.sharedMask, twoSummary_shared_word]
  have hFixed : TwoSummaryFixed (J := J) ws (finsetPositionMask (T.labels.path p.1).sharedPositions)
      (wordOfBits (summarySharedBits p.2)) u := by
    exact ⟨(keep 140 (by decide) (by decide)).trans ha140, (keep 141 (by decide) (by decide)).trans ha141,
      (keep 142 (by decide) (by decide)).trans ha142, (keep 143 (by decide) (by decide)).trans ha143,
      (keep 144 (by decide) (by decide)).trans ha144, (keep 145 (by decide) (by decide)).trans ha145,
      (keep 146 (by decide) (by decide)).trans ha146,
      (keep 147 (by decide) (by decide)).trans (ha147.trans hp.sharedMask),
      (keep 148 (by decide) (by decide)).trans (ha148.trans hWord),
      (keep 149 (by decide) (by decide)).trans ha149, (keep 150 (by decide) (by decide)).trans ha150,
      (keep 151 (by decide) (by decide)).trans ha151, (keep 152 (by decide) (by decide)).trans ha152⟩
  have hPosAt : TwoSummaryPositionsAt ws.positions (T.labels.path p.1) x.mem := by
    change TwoSummaryPositionsAt (x.regs 24) (T.labels.path p.1) x.mem
    rw [hp.positions]
    exact twoSummaryPositionsAt_of_geometry p.1 hp.geometryWords
  have hbReady : TwoSummaryReady W ws p q ready u := by
    refine ⟨hFixed, hReady b.mem hBefore hbMod, ?_, ?_, ?_⟩
    · intro i
      change b.mem (3 + i.val) = _
      have hi : i.val < (WordRAM.pack W q).length := i.isLt
      exact (hBefore _ (by omega)).trans (hPack i)
    · intro ν i
      change b.mem (x.regs 24 + ν.val * lagrangeWidth jStar + i.val) = _
      have h := summary_pos_word_lt ν i
      rw [hBefore _ (by omega)]
      exact hPosAt ν i
    · intro i hi
      change Fits W (b.mem (first + 3 * slot + i))
      have hz : b.mem (first + 3 * slot + i) = 0 := hbZero i hi
      rw [hz]
      exact Nat.two_pow_pos W
  have hbBase : v.regs 0 = base := (keep 64 (by decide) (by decide)).trans ha64
  have hbD : v.regs 1 = d := (keep 65 (by decide) (by decide)).trans ha65
  have hbCount : v.regs 2 = twoSummaryCount jStar := (keep 66 (by decide) (by decide)).trans ha66
  have hbDegree : v.regs 3 = stageFieldDegree jStar := (keep 67 (by decide) (by decide)).trans ha67
  obtain ⟨y, hy, ⟨hySummaries, hyMem⟩, hyKeep⟩ := TreeMain.execBounded_rename_post
    (x := b) wideSummaryBank_inj (Q := fun z =>
      (∀ ν : Fin d, z.mem (base + ν.val) =
        (TwoBuild.bitCode ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord J u)))).val) ∧
      SummaryWordsFrame v z base d ws.scratch ws.scratchWords) (by
        obtain ⟨z, hz, hzOut, hzMem, _⟩ :=
          twoSummaryCode_execBounded hGen hStable hStore hbBounds hbBase hbD hbCount hbDegree hbReady
        exact ⟨z, hz, hzOut, hzMem⟩)
  refine ⟨y, ha.seq (hb.seq hy), hySummaries, ?_, ?_⟩
  · intro i hi
    exact (hyMem i (Or.inl hi) (Or.inl (hi.trans_le (Nat.le_add_right _ _)))).trans (hBefore i hi)
  · intro r hr
    exact (hyKeep r (fun j h => by have hv := congrArg Fin.val h; change 64 + j.val = r.val at hv; omega)).trans
      ((hbRegs r (Or.inl hr) (by omega)).trans (haRegs r hr))

end DesignPIR.Lib.TwoServers
