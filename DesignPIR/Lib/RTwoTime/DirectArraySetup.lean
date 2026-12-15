import DesignPIR.Lib.TwoServers.DirectArraySetup

/-! Set up the direct scan using the match on valid database records. -/

namespace DesignPIR.Lib.RTwoTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM TwoServers Finset
open scoped BigOperators

open private directArraySetupCode_execBounded directInput_database_holds
  from DesignPIR.Lib.TwoServers.DirectArraySetup

/-- The retained arrays and the test that recognizes records in the decoded pair's fiber. -/
structure DirectPairMatchArrays {n jStar : ℕ} (W L : ℕ)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (p : TabulationPair F2 T.labels)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) (x : Data 64) : Prop where
  fits : RecordFactorFits W L jStar (directArrayLayout n jStar x)
  recordMatch : ∀ i : Fin n, i.val &&& x.regs 26 = x.regs 27 ↔
    (recordPair p.1 (TwoBuild.record n i)).2 = p.2
  position : ∀ (ν : Fin (truncationBlocks (firstTreeStage n) jStar)) (u : Fin (lagrangeWidth jStar)),
    x.mem ((directArrayLayout n jStar x).positions jStar ν.val + u.val) =
      ((T.labels.path p.1).terminalEmbedding ν u).val
  summary : ∀ (ν : Fin (truncationBlocks (firstTreeStage n) jStar)),
    x.mem (x.regs 24 + ν.val) = (TwoBuild.bitCode
      ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)))).val
  mask : ∀ (ν : Fin (truncationBlocks (firstTreeStage n) jStar)),
    x.mem (x.regs 23 + ν.val) = (TwoBuild.bitCode (setMask ((T.labels.path p.1).terminalAnswerSet ν))).val
  multiplier : ∃ ζ : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar,
    (∀ ν, x.mem (x.regs 25 + ν.val) = RamKit.stageWord jStar (ζ ν)) ∧
    ∀ ν u, T.data.functional p.1 ν u = stageProjection jStar (ζ ν * u)

set_option maxHeartbeats 1000000 in
/-- The record test and terminal multipliers determine the exact contribution of a canonical pair. -/
theorem directPairTerminalArgs_canonical_sum_of_match {n jStar : ℕ}
    (hjStar : 1 ≤ jStar) (hj : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (p : TabulationPair F2 T.labels)
    (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (weight : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar)
    (c : RecordFactorLayout) (hc : c.count = truncationBlocks (firstTreeStage n) jStar)
    (hMatch : ∀ i : Fin n, i.val &&& c.sharedMask = c.sharedRecord ↔
      (recordPair p.1 (TwoBuild.record n i)).2 = p.2)
    (hWeight : ∀ ν z, T.data.functional p.1 ν z = stageProjection jStar (weight ν * z)) :
    (∑ i : Fin n, db i * recordFactorProduct jStar c i.val
      (fun ν => directPairTerminalArgs T p q weight i (Fin.cast hc ν))) =
      (directContribution hjStar hj T db q ((canonicalPairIndex hjStar hj T) p).val).2 := by
  classical
  let shared := (T.labels.path p.1).sharedPositions
  let mask := (TwoBuild.bitCode (setMask shared)).val
  let word := expandedSharedWord mask (TwoBuild.wordCode TwoBuild.binaryLetter shared p.2).val
    (lagrangeWidth (firstTreeStage n))
  let canonical : RecordFactorLayout := { c with sharedMask := mask, sharedRecord := word }
  have hMask : IsPositionMask mask shared := by
    intro u
    change RamKit.wordBit (TwoBuild.bitCode (setMask shared)).val u.val = _
    rw [TwoBuild.bitCode_val]
    change RamKit.wordBit (RamKit.wordOfBits (setMask shared)) u.val = _
    rw [RamKit.word_bit_word_of_bits, dite_eq_left u.isLt]
    by_cases hu : u ∈ shared
    · simp [setMask, hu, ZMod.val_one]
    · simp [setMask, hu]
  have hSame : (∑ i : Fin n, db i * recordFactorProduct jStar c i.val
      (fun ν => directPairTerminalArgs T p q weight i (Fin.cast hc ν))) =
      ∑ i : Fin n, db i * recordFactorProduct jStar canonical i.val
        (fun ν => directPairTerminalArgs T p q weight i (Fin.cast hc ν)) := by
    apply sum_congr rfl
    intro i _
    have hCanonical : i.val &&& mask = word ↔ (recordPair p.1 (TwoBuild.record n i)).2 = p.2 := by
      rw [← TwoBuild.bitCode_record_val i]
      exact record_mask_eq_expanded_iff hMask p.2 (TwoBuild.record n i)
    have hEq : (i.val &&& c.sharedMask = c.sharedRecord) =
        (i.val &&& canonical.sharedMask = canonical.sharedRecord) :=
      propext ((hMatch i).trans hCanonical.symm)
    simp only [recordFactorProduct, hEq]
    rfl
  exact hSame.trans (directPairTerminalArgs_canonical_sum hjStar hj T p db q weight canonical hc hMask
    rfl hWeight)

set_option maxHeartbeats 800000 in
/-- The prepared arrays realize the exact scan inputs for a valid canonical pair. -/
theorem directArraySetupCode_match_ready {W L n jStar : ℕ} {x : Data 64} {b : Fin 2}
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (p : TabulationPair F2 T.labels)
    (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (hW : 0 < W) (hfit : Fits W (serverOutputHeader true W n jStar))
    (hbelow : serverOutputHeader true W n jStar ≤ L)
    (hI : ServerInputInvariant true W n jStar ([n, b.val] ++ pack W q ++ pack W db) x)
    (hArrays : DirectPairMatchArrays W L T p q x) :
    ∃ y, ExecBounded W L directArraySetupCode x y 8 ∧ y.mem = x.mem ∧
      (∀ r : Fin 64, r.val < 31 → y.regs r = x.regs r) ∧
      DirectPairScanReady W L jStar (truncationBlocks (firstTreeStage n) jStar) db
        (directContribution hjStar hJ T db q ((canonicalPairIndex hjStar hJ T) p).val).2 y := by
  let c := directArrayLayout n jStar x
  obtain ⟨ζ, hweights, hζ⟩ := hArrays.multiplier
  let args (i : Fin n) (ν : Fin c.count) := directPairTerminalArgs T p q ζ i ν
  obtain ⟨y, he, hym, hy31, hy32, hregs, hyArgs⟩ := directArraySetupCode_execBounded (L := L) hI.saved
  have hDB := directInput_database_holds hW hI
  have hAddress (i : Fin n) : serverPayloadBase W n + i.val / W < serverOutputHeader true W n jStar := by
    have hdiv := RamKit.div_lt_pack_length hW db i
    rw [RamKit.length_pack hW] at hdiv
    exact Nat.add_lt_add_left hdiv _
  refine ⟨y, he, hym, hregs, c, args, rfl, ?_, ?_⟩
  · refine ⟨hy32, fun i => hfit.of_le (by rw [hy31]; exact (hAddress i).le),
      fun i => (by rw [hy31]; exact (hAddress i).trans_le hbelow),
      by rwa [hym, hy31], hArrays.fits, hyArgs, ?_⟩
    intro i
    rw [hym]
    exact directPairTerminalArgs_from_arrays T p q ζ c rfl x.mem hArrays.position hweights hArrays.summary hArrays.mask i
  · exact directPairTerminalArgs_canonical_sum_of_match hjStar hJ T p db q ζ c rfl hArrays.recordMatch hζ

set_option maxHeartbeats 850000 in
/-- Install the bounded scan arguments for an occupied pair and preserve the zero contribution
for an unused pair code. -/
theorem directArrayFinishCode_match_execBounded {n jStar W L : ℕ}
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2)
    (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (hW : 0 < W) (hfit : Fits W (serverOutputHeader true W n jStar))
    (hbelow : serverOutputHeader true W n jStar ≤ L)
    (k : Fin (scannedPairs (firstTreeStage n) jStar)) (x : Data 64)
    (hx : ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar)
      (serverOutputHeader true W n jStar + 1) x)
    (hxI : ServerInputInvariant true W n jStar ([n, b.val] ++ pack W q ++ pack W db) x)
    (hxp : Block.HoldsList (serverOutputHeader true W n jStar + 1)
      (pack W (contributionPrefix (directContribution hjStar hJ T db q) k.val)) x.mem)
    (hready : match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs 4 = 0 ∧ x.regs 3 = (emptyAnswerCoord (firstTreeStage n)).val
      | some p => x.regs 4 = 1 ∧
        x.regs 3 = (TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p)).val ∧
        DirectPairMatchArrays W L T p q x) :
    ∃ y, ExecBounded W L directArrayFinishCode x y 9 ∧
      ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar) (serverOutputHeader true W n jStar + 1) y ∧
      ServerInputInvariant true W n jStar ([n, b.val] ++ pack W q ++ pack W db) y ∧
      Block.HoldsList (serverOutputHeader true W n jStar + 1)
        (pack W (contributionPrefix (directContribution hjStar hJ T db q) k.val)) y.mem ∧
      y.regs 3 = (directContribution hjStar hJ T db q k.val).1.val ∧
      DirectPairPrepared W L jStar (truncationBlocks (firstTreeStage n) jStar) db
        (directContribution hjStar hJ T db q k.val).2 y := by
  let code := canonicalPairIndex hjStar hJ T
  cases hpair : pairAt code k with
  | none =>
    refine directArrayFinishCode_execBounded hjStar hJ T b db q hW hfit hbelow k x hx hxI hxp ?_
    have hp : pairAt (canonicalPairIndex hjStar hJ T) k = none := hpair
    rw [hp] at hready ⊢
    exact hready
  | some p =>
    have hp : pairAt (canonicalPairIndex hjStar hJ T) k = some p := hpair
    rw [hp] at hready
    have hk : code p = k := by
      unfold pairAt at hpair
      split at hpair
      next hex => exact (congrArg code (Option.some.inj hpair)).symm.trans hex.choose_spec
      next => cases hpair
    have hcoord : (directContribution hjStar hJ T db q k.val).1 =
        TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p) := by
      rw [directContribution, codedContribution, dite_eq_left k.isLt, hp]
      rfl
    have hgood : (Cond.eq (4 : Fin 64) 5).Holds x := by
      rw [Cond.holds_eq, hready.1, hx.increment_eq]
    obtain ⟨y, hy, hym, hframe, hscan⟩ :=
      directArraySetupCode_match_ready hjStar hJ T p db q hW hfit hbelow hxI hready.2.2
    have hyP : Block.HoldsList (serverOutputHeader true W n jStar + 1)
        (pack W (contributionPrefix (directContribution hjStar hJ T db q) k.val)) y.mem := by rwa [hym]
    refine ⟨y, ExecBounded.branch_pos hgood hy,
      ⟨(hframe 0 (by decide)).trans hx.index_eq, (hframe 1 (by decide)).trans hx.limit_eq,
        (hframe 2 (by decide)).trans hx.base_eq, (hframe 5 (by decide)).trans hx.increment_eq⟩,
      ⟨hxI.saved.of_metadata_frame (fun r _ hr => hframe r (by omega)),
        fun a ha => (congrFun hym a).trans (hxI.readOnly a ha)⟩, hyP, ?_, ?_⟩
    · rw [hcoord, hframe 3 (by decide)]
      exact hready.2.1
    · refine Or.inr ⟨(hframe 4 (by decide)).trans hready.1, ?_⟩
      change DirectPairScanReady W L jStar (truncationBlocks (firstTreeStage n) jStar) db
        (directContribution hjStar hJ T db q (code p).val).2 y at hscan
      rwa [hk] at hscan

end DesignPIR.Lib.RTwoTime
