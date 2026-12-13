import DesignPIR.Lib.TwoServers.CanonicalWideOnline
import DesignPIR.Lib.TwoServers.WidePathInput
import DesignPIR.Lib.TwoServers.SummaryOffset
import DesignPIR.Lib.TwoServers.StoredRead
import DesignPIR.Lib.TwoServers.PrepSetup
import CslibFrontier.Computability.WordRAM.InputArray

/-! # Finish the online contribution from the query summaries -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

private def onlineSummaryBank : Fin 9 → Fin 160 := ![23, 14, 24, 6, 25, 26, 27, 28, 29]
private def onlineStoredBank : Fin 9 → Fin 160 := ![0, 14, 6, 18, 4, 7, 8, 9, 23]

/-- The preparation returns an answer coordinate and a terminal summary word array. -/
def WideOnlineSummaryAt {W L J jStar : ℕ} (hjStar : 1 ≤ jStar) (hJ : jStar < J)
    (T : TwoBuild.Truncation J jStar) (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (k : Fin (scannedPairs J jStar)) (x : Data 160) : Prop :=
  let d := truncationBlocks J jStar
  match pairAt (canonicalPairIndex hjStar hJ T) k with
  | none => x.regs 4 = 0 ∧ x.regs 3 = (emptyAnswerCoord J).val
  | some p => x.regs 4 = 1 ∧
    x.regs 3 = (TwoBuild.answerCoord J (tabulationCoordinate T.dataValid.labels_valid p)).val ∧
    Fits W (x.regs 23 + d) ∧ x.regs 23 + d ≤ L ∧
    ∀ i : Fin d, x.mem (x.regs 23 + i.val) = (TwoBuild.bitCode
      ((tabulationReadAddress (TwoBuild.summaries T)
        (fun u => q (TwoBuild.queryCoord J u)) p).2 i)).val

/-- Concatenate terminal summaries and read the bit from the current pair's stored region. -/
def wideOnlineFinishCode (jStar : ℕ) : Code Basis.standard 160 :=
  .branch (.eq 4 5) (.seq (.op (.const 24 (summaryLength jStar 2))) <|
    .seq (summaryOffsetCode.rename onlineSummaryBank) ((storedReadCode jStar).rename onlineStoredBank))
    (.op (.copy 4 4))

def wideOnlineFinishSteps (J jStar : ℕ) : ℕ := 9 * truncationBlocks J jStar + 23

private theorem onlineStored_holds {W n jStar : ℕ} {x : Data 160}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))}
    {stored : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar)} {b : Fin 2}
    (hW : 0 < W)
    (h : ServerInputInvariant false W n jStar ([n, b.val] ++ pack W q ++ pack W stored)
      (x.comap twoServerBank)) : Block.HoldsList (x.regs 18) (pack W stored) x.mem := by
  have he : x.regs 18 = serverPayloadBase W n := h.saved.payloadBase_eq
  rw [he]
  let pre := [n, b.val] ++ pack W q
  have hpre : pre.length + 1 = serverPayloadBase W n := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil, RamKit.length_pack hW, serverPayloadBase]
    rw [TwoClient.query_length_eq_card]
    omega
  have hpack := Data.init_realizes_append (r := 64) pre (pack W stored) []
  rw [List.append_nil, hpre] at hpack
  intro i
  change (x.comap twoServerBank).mem (serverPayloadBase W n + i.val) = _
  rw [h.readOnly _ ?_]
  · exact hpack i
  · unfold serverOutputHeader
    apply Nat.add_lt_add_left
    change i.val < RamKit.packedWordCount W
      (2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar))
    rw [← padded_length_eq (firstTreeStage n) jStar]
    exact (RamKit.length_pack hW stored) ▸ i.isLt

set_option maxHeartbeats 1600000 in
theorem wideOnlineFinishCode_execBounded {W L n jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (b : Fin 2) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (stored : Bits (TwoBuild.paddedLength (firstTreeStage n) jStar))
    (hW : 0 < W) (hfit : Fits W (payloadLength false n jStar))
    (haddr : Fits W (serverOutputHeader false W n jStar))
    (hL : serverOutputHeader false W n jStar ≤ L)
    (k : Fin (scannedPairs (firstTreeStage n) jStar)) (x : Data 160)
    (hx : ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar)
      (serverOutputHeader false W n jStar + 1) (x.comap twoServerBank))
    (hxI : ServerInputInvariant false W n jStar ([n, b.val] ++ pack W q ++ pack W stored)
      (x.comap twoServerBank)) (hready : WideOnlineSummaryAt (W := W) (L := L) hjStar hJ T q k x) :
    ∃ y, ExecBounded W L (wideOnlineFinishCode jStar) x y (wideOnlineFinishSteps (firstTreeStage n) jStar) ∧
      (∀ r : Fin 160, r.val ≤ 22 → (r.val < 4 ∨ r = 5 ∨ 10 ≤ r.val) → y.regs r = x.regs r) ∧ y.mem = x.mem ∧
      y.regs 3 = (onlineContribution hjStar hJ T stored q k.val).1.val ∧
      y.regs 4 = (onlineContribution hjStar hJ T stored q k.val).2.val := by
  let J := firstTreeStage n
  let d := truncationBlocks J jStar
  let μ := summaryLength jStar (Fintype.card F2)
  let code := canonicalPairIndex hjStar hJ T
  have hOne : x.regs 5 = 1 := hx.increment_eq
  have hD : x.regs 14 = d := hxI.saved.blocks_eq
  have hB : x.regs 18 = serverPayloadBase W n := hxI.saved.payloadBase_eq
  have hv : onlineContribution hjStar hJ T stored q k.val =
      (pairAt code k).elim (emptyAnswerCoord J, 0) (fun p =>
        (TwoBuild.answerCoord J (tabulationCoordinate T.dataValid.labels_valid p),
         stored (TwoBuild.canonicalAddress hjStar hJ T
           (tabulationReadAddress (TwoBuild.summaries T) (fun u => q (TwoBuild.queryCoord J u)) p)))) := by
    unfold onlineContribution codedContribution
    exact dite_eq_left k.isLt
  unfold WideOnlineSummaryAt at hready
  rw [show canonicalPairIndex hjStar hJ T = code from rfl] at hready
  cases hcase : pairAt code k with
  | none =>
    rw [hcase] at hready hv
    have hbad : ¬ (Cond.eq (4 : Fin 160) 5).Holds x := by
      simp [Cond.holds_eq, hready.1, hOne]
    have hskip : ExecBounded W L (.op (.copy 4 4) : Code Basis.standard 160) x x 1 := by
      have h : x.set 4 (x.regs 4) = x := by ext i <;> simp [Data.set]
      simpa only [h] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (d := 4) (s := 4) (x := x))
    refine ⟨x, (ExecBounded.branch_neg hbad hskip).mono (by unfold wideOnlineFinishSteps; omega),
      fun _ _ _ => rfl, rfl, ?_, ?_⟩
    · rw [hv]; exact hready.2
    · rw [hv]; exact hready.1
  | some p =>
    rw [hcase] at hready hv
    obtain ⟨hFlag, hCoord, hEnd, hBelow, hSummaries⟩ := hready
    have hgood : (Cond.eq (4 : Fin 160) 5).Holds x := by rw [Cond.holds_eq, hFlag, hOne]
    have hd : 0 < d := Nat.two_pow_pos _
    have hFit : Fits W (2 ^ (d * μ)) := hfit.of_le (prepRegionBits_le_payload n jStar)
    have hMu : Fits W μ := hFit.of_le ((Nat.le_mul_of_pos_left μ hd).trans Nat.lt_two_pow_self.le)
    let t := x.set 24 μ
    have ht : ExecBounded W L (.op (.const 24 μ) : Code Basis.standard 160) x t 1 := ExecBounded.const hMu
    let read := tabulationReadAddress (TwoBuild.summaries T) (fun u => q (TwoBuild.queryCoord J u)) p
    let bit := TwoBuild.canonicalAddress hjStar hJ T read
    obtain ⟨z, hz, ⟨hzOff, hzm, hz14⟩, hzOther⟩ :=
      TreeMain.execBounded_rename_post (x := t) (by decide : Function.Injective onlineSummaryBank)
        (Q := fun a => a.regs 3 = (TwoBuild.summaryTupleCode d μ read.2).val ∧
          a.mem = x.mem ∧ a.regs 1 = x.regs 14) (by
        obtain ⟨a, ha, haOff, ham⟩ := summaryOffsetCode_execBounded
          (x := t.comap onlineSummaryBank) hW hd hEnd hBelow hFit rfl hD rfl read.2 hSummaries
        exact ⟨a, ha, haOff, ham, ha.toExecWithin.regs_eq (by decide)⟩)
    have hzKeep (r : Fin 160) (hr : r.val ≤ 22) (h6 : r ≠ 6) : z.regs r = x.regs r := by
      by_cases h14 : r = 14
      · subst r
        exact hz14
      have hrs : r ≠ 24 := by rintro rfl; omega
      refine (hzOther r ?_).trans (Data.set_regs_of_ne hrs _)
      intro j hj
      have hSlots : ∀ i : Fin 9, 22 < (onlineSummaryBank i).val ∨
          onlineSummaryBank i = 6 ∨ onlineSummaryBank i = 14 := by decide
      rcases hSlots j with hh | hh | hh
      · rw [hj] at hh
        omega
      · exact h6 (hj.symm.trans hh)
      · exact h14 (hj.symm.trans hh)
    have hpair : code p = k := by
      unfold pairAt at hcase
      split at hcase
      next hp => exact (congrArg code (Option.some.inj hcase)).symm.trans hp.choose_spec
      next => cases hcase
    have hpd : Fits W (TwoBuild.paddedLength J jStar) := by
      rw [TwoBuild.paddedLength, padded_length_eq J jStar]
      exact hfit
    have hzD : z.regs 14 = d := hz14.trans hD
    have hzB : z.regs 18 = serverPayloadBase W n := (hzKeep 18 (by decide) (by decide)).trans hB
    have hz0 : z.regs 0 = k.val := (hzKeep 0 (by decide) (by decide)).trans hx.index_eq
    have hbit : bit.val = z.regs 0 * 2 ^ (z.regs 14 * summaryLength jStar 2) + z.regs 6 := by
      change z.regs 6 = (TwoBuild.summaryTupleCode d μ read.2).val at hzOff
      simp only [bit, canonicalAddress_eq_region, regionBits]
      change (code p).val * 2 ^ (d * summaryLength jStar 2) +
        (TwoBuild.summaryTupleCode d μ read.2).val = _
      rw [hpair, ← hzOff, hz0, hzD]
    have hpa : z.regs 18 + RamKit.packedWordCount W (TwoBuild.paddedLength J jStar) =
        serverOutputHeader false W n jStar := by
      rw [hzB, TwoBuild.paddedLength, padded_length_eq J jStar]
      rfl
    have hzPack : Block.HoldsList (z.regs 18) (pack W stored) z.mem := by
      have hm : z.mem = x.mem := hzm
      rw [hm, hzKeep 18 (by decide) (by decide)]
      exact onlineStored_holds hW hxI
    obtain ⟨y, hy, ⟨hybit, hymem, hkeep⟩, hyf⟩ := TreeMain.execBounded_rename_post
      (x := z) (by decide : Function.Injective onlineStoredBank)
      (storedReadCode_execBounded (x := z.comap onlineStoredBank) hW
        (by change 1 ≤ z.regs 14; rw [hzD]; exact Nat.one_le_two_pow)
        (by change Fits W (2 ^ (z.regs 14 * summaryLength jStar 2)); rw [hzD]; exact hFit)
        hpd (by change Fits W (z.regs 18 + _); rwa [hpa]) hzPack bit hbit
        (by change z.regs 18 + _ ≤ L; rwa [hpa]))
    have hyKeep (r : Fin 160) (hr : r.val ≤ 22) (hframe : r.val < 4 ∨ r = 5 ∨ 10 ≤ r.val) : y.regs r = x.regs r := by
      have keepRead (i : Fin 9) (hi : i.val < 4) : y.regs (onlineStoredBank i) = z.regs (onlineStoredBank i) :=
        hkeep i hi
      have h4 : r ≠ 4 := by rintro rfl; rcases hframe with h | h | h <;> contradiction
      have h6 : r ≠ 6 := by rintro rfl; rcases hframe with h | h | h <;> contradiction
      refine (show y.regs r = z.regs r from ?_).trans (hzKeep r hr h6)
      by_cases h0 : r = 0
      · subst r; exact keepRead 0 (by decide)
      by_cases h14 : r = 14
      · subst r; exact keepRead 1 (by decide)
      by_cases h18 : r = 18
      · subst r; exact keepRead 3 (by decide)
      apply hyf
      intro a ha
      have hSlots : ∀ i : Fin 9, onlineStoredBank i = 0 ∨ onlineStoredBank i = 14 ∨
          onlineStoredBank i = 6 ∨ onlineStoredBank i = 18 ∨ onlineStoredBank i = 4 ∨
          7 ≤ (onlineStoredBank i).val ∧ (onlineStoredBank i).val ≤ 9 ∨ 22 < (onlineStoredBank i).val := by decide
      rcases hSlots a with h | h | h | h | h | h | h
      · exact h0 (ha.symm.trans h)
      · exact h14 (ha.symm.trans h)
      · exact h6 (ha.symm.trans h)
      · exact h18 (ha.symm.trans h)
      · exact h4 (ha.symm.trans h)
      · rw [ha] at h
        rcases hframe with hh | hh | hh
        · omega
        · rw [hh] at h; exact (by decide : ¬ (7 ≤ (5 : Fin 160).val)) h.1
        · omega
      · rw [ha] at h
        omega

    refine ⟨y, ?_, hyKeep, (show y.mem = z.mem from hymem).trans hzm, ?_, ?_⟩
    · apply (ExecBounded.branch_pos hgood (ht.seq (hz.seq hy))).mono
      unfold wideOnlineFinishSteps
      change 1 + (9 * d + 7 + 14) + 1 ≤ 9 * d + 23
      omega
    · rw [hv, hyKeep 3 (by decide) (by decide)]
      exact hCoord
    · rw [hv]
      exact hybit

end DesignPIR.Lib.TwoServers
