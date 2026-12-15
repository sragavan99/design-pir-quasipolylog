import DesignPIR.Lib.TwoServers.DirectPrepare
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.InputArray

/-! # Install the bounded direct scan's arguments from a decoded pair's arrays -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

def directArraySetupCode : Code Basis.standard 64 :=
  .seq (.op (.copy 31 18)) <|
  .seq (.op (.copy 32 10)) <|
  .seq (.op (.copy 41 14)) <|
  .seq (.op (.copy 42 26)) <|
  .seq (.op (.copy 43 27)) <|
  .seq (.op (.copy 44 23)) <|
  .seq (.op (.copy 45 24)) (.op (.copy 46 25))

/-- The array producer uses registers 23–27 for geometry, summaries, multipliers,
the shared mask and the expanded shared word. -/
def directArrayLayout (n jStar : ℕ) (x : Data 64) : RecordFactorLayout :=
  ⟨truncationBlocks (firstTreeStage n) jStar, x.regs 26, x.regs 27, x.regs 23, x.regs 24, x.regs 25⟩

/-- The decoded pair data needed to interpret the retained arrays. -/
structure DirectPairArrays {n jStar : ℕ} (W L : ℕ)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (p : TabulationPair F2 T.labels)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) (x : Data 64) : Prop where
  fits : RecordFactorFits W L jStar (directArrayLayout n jStar x)
  sharedMask : IsPositionMask (x.regs 26) (T.labels.path p.1).sharedPositions
  sharedWord : x.regs 27 = expandedSharedWord (x.regs 26)
    (TwoBuild.wordCode TwoBuild.binaryLetter (T.labels.path p.1).sharedPositions p.2).val
    (lagrangeWidth (firstTreeStage n))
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

private theorem directArraySetupCode_execBounded {W L n jStar : ℕ} {x : Data 64}
    (hs : ServerRegisters true W n jStar x) :
    ∃ y, ExecBounded W L directArraySetupCode x y 8 ∧ y.mem = x.mem ∧
      y.regs 31 = serverPayloadBase W n ∧ y.regs 32 = n ∧
      (∀ r : Fin 64, r.val < 31 → y.regs r = x.regs r) ∧
      RecordFactorRegisters (directArrayLayout n jStar x) (y.regs 40)
        ((y.comap directPairScanBank).comap (TreeServers.scanOracleBank 24)) := by
  have hrun : ∃ y, ExecWithin W directArraySetupCode x y 8 ∧ y.mem = x.mem ∧
      y.regs 31 = serverPayloadBase W n ∧ y.regs 32 = n ∧
      (∀ r : Fin 64, r.val < 31 → y.regs r = x.regs r) ∧
      RecordFactorRegisters (directArrayLayout n jStar x) (y.regs 40)
        ((y.comap directPairScanBank).comap (TreeServers.scanOracleBank 24)) := by
    unfold directArraySetupCode
    wram_exec [hs.payloadBase_eq, hs.count_eq, hs.blocks_eq]
    refine ⟨rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro r hr
    have hn (i : Fin 64) (hi : 31 ≤ i.val) : r ≠ i := by rintro rfl; omega
    simp [hn 31 (by decide), hn 32 (by decide), hn 41 (by decide), hn 42 (by decide), hn 43 (by decide),
      hn 44 (by decide), hn 45 (by decide), hn 46 (by decide)]
  obtain ⟨y, hy, hrest⟩ := hrun
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hrest⟩

private theorem directInput_database_holds {W n jStar : ℕ} {b : Fin 2} {db : Bits n}
    {q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))} {x : Data 64}
    (hW : 0 < W)
    (hI : ServerInputInvariant true W n jStar ([n, b.val] ++ pack W q ++ pack W db) x) :
    Block.HoldsList (serverPayloadBase W n) (pack W db) x.mem := by
  let pre := [n, b.val] ++ pack W q
  have hp : pre.length + 1 = serverPayloadBase W n := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil, RamKit.length_pack hW,
      serverPayloadBase, TwoClient.query_length_eq_card]
    omega
  have hpack := Data.init_realizes_append (r := 64) pre (pack W db) []
  rw [List.append_nil, hp] at hpack
  intro i
  change x.mem (serverPayloadBase W n + i.val) = _
  rw [hI.readOnly _ ?_]
  · exact hpack i
  · unfold serverOutputHeader
    apply Nat.add_lt_add_left
    change i.val < RamKit.packedWordCount W n
    exact (RamKit.length_pack hW db) ▸ i.isLt

set_option maxHeartbeats 800000 in
/-- The prepared arrays realize the exact scan inputs for a valid canonical pair. -/
theorem directArraySetupCode_ready {W L n jStar : ℕ} {x : Data 64} {b : Fin 2}
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (p : TabulationPair F2 T.labels)
    (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (hW : 0 < W) (hfit : Fits W (serverOutputHeader true W n jStar))
    (hbelow : serverOutputHeader true W n jStar ≤ L)
    (hI : ServerInputInvariant true W n jStar ([n, b.val] ++ pack W q ++ pack W db) x)
    (hArrays : DirectPairArrays W L T p q x) :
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
  · exact directPairTerminalArgs_canonical_sum hjStar hJ T p db q ζ c rfl
      hArrays.sharedMask hArrays.sharedWord hζ

/-- The query-dependent preparation preserves the scan state and gives semantic
specifications of the three arrays for a valid pair. -/
def DirectPairArrayPrepareSpec {n jStar : ℕ} (W L time : ℕ) (hjStar : 1 ≤ jStar)
    (hJ : jStar < firstTreeStage n) (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (prepare : Code Basis.standard 64) : Prop :=
  let N := scannedPairs (firstTreeStage n) jStar
  let base := serverOutputHeader true W n jStar + 1
  let input := [n, b.val] ++ pack W q ++ pack W db
  let value := directContribution hjStar hJ T db q
  ∀ (k : Fin N) (s : Data 64), ContributionRegs k.val N base s →
    ServerInputInvariant true W n jStar input s →
    Block.HoldsList base (pack W (contributionPrefix value k.val)) s.mem →
    ∃ x, ExecBounded W L prepare s x time ∧ ContributionRegs k.val N base x ∧
      ServerInputInvariant true W n jStar input x ∧
      Block.HoldsList base (pack W (contributionPrefix value k.val)) x.mem ∧
      match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs 4 = 0 ∧ x.regs 3 = (emptyAnswerCoord (firstTreeStage n)).val
      | some p => x.regs 4 = 1 ∧
        x.regs 3 = (TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p)).val ∧
        DirectPairArrays W L T p q x

/-- Transfer valid pair arrays to the direct scan bank. -/
def directArrayFinishCode : Code Basis.standard 64 :=
  .branch (.eq 4 5) directArraySetupCode (.op (.copy 4 4))

/-- Attach the register setup to the prepared arrays for a valid pair. -/
def directArrayPrepareCode (prepare : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq prepare directArrayFinishCode

set_option maxHeartbeats 850000 in
theorem directArrayFinishCode_execBounded {n jStar W L : ℕ}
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
        DirectPairArrays W L T p q x) :
    ∃ y, ExecBounded W L directArrayFinishCode x y 9 ∧
      ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar) (serverOutputHeader true W n jStar + 1) y ∧
      ServerInputInvariant true W n jStar ([n, b.val] ++ pack W q ++ pack W db) y ∧
      Block.HoldsList (serverOutputHeader true W n jStar + 1)
        (pack W (contributionPrefix (directContribution hjStar hJ T db q) k.val)) y.mem ∧
      y.regs 3 = (directContribution hjStar hJ T db q k.val).1.val ∧
      DirectPairPrepared W L jStar (truncationBlocks (firstTreeStage n) jStar) db
        (directContribution hjStar hJ T db q k.val).2 y := by
  classical
  let i := k.val
  have hi := k.isLt
  let code := canonicalPairIndex hjStar hJ T
  have hval : directContribution hjStar hJ T db q i =
      (pairAt code k).elim (emptyAnswerCoord (firstTreeStage n), 0) (fun p =>
        (TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p),
          (directContribution hjStar hJ T db q (code p).val).2)) := by
    have hcontrib (i : ℕ) (hi : i < scannedPairs (firstTreeStage n) jStar) :
        directContribution hjStar hJ T db q i = (pairAt code ⟨i, hi⟩).elim
          (emptyAnswerCoord (firstTreeStage n), 0) (fun p =>
            (TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p),
              ∑ j : Fin n, if (recordPair p.1 (TwoBuild.record n j)).2 = p.2 then
                db j * ∏ ν, (TwoBuild.summaries T p ν).evaluate
                  ((TwoBuild.summaries T p ν).summarize (fun u => q (TwoBuild.queryCoord (firstTreeStage n) u)))
                  (TwoBuild.record n j ∘ (T.labels.path p.1).terminalEmbedding ν)
              else 0)) := dite_eq_left hi
    rw [hcontrib i hi]
    congr 1
    funext p
    rw [hcontrib (code p).val (code p).isLt, pairAt_apply]
    rfl
  change (match pairAt code k with | none => _ | some _ => _) at hready
  cases hpair : pairAt code k with
  | none =>
    rw [hpair] at hready hval
    have hbad : ¬ (Cond.eq (4 : Fin 64) 5).Holds x := by
      simp [Cond.holds_eq, hready.1, hx.increment_eq]
    have hskip : ExecBounded (B := Basis.standard) W L (.op (.copy 4 4)) x x 1 := by
      have h : x.set 4 (x.regs 4) = x := by ext r <;> simp [Data.set]
      simpa only [h] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L)
        (x := x) (d := 4) (s := 4))
    refine ⟨x, (ExecBounded.branch_neg hbad hskip).mono (by omega), hx, hxI, hxp, ?_, ?_⟩
    · rw [hval]
      exact hready.2
    · rw [hval]
      exact Or.inl ⟨hready.1, rfl⟩
  | some p =>
    rw [hpair] at hready hval
    have hgood : (Cond.eq (4 : Fin 64) 5).Holds x := by
      rw [Cond.holds_eq, hready.1, hx.increment_eq]
    obtain ⟨y, hy, hym, hframe, hscan⟩ := directArraySetupCode_ready hjStar hJ T p db q hW hfit hbelow hxI hready.2.2
    have hyP : Block.HoldsList (serverOutputHeader true W n jStar + 1)
        (pack W (contributionPrefix (directContribution hjStar hJ T db q) i)) y.mem := by rwa [hym]
    refine ⟨y, ExecBounded.branch_pos hgood hy,
      ⟨(hframe 0 (by decide)).trans hx.index_eq, (hframe 1 (by decide)).trans hx.limit_eq,
        (hframe 2 (by decide)).trans hx.base_eq, (hframe 5 (by decide)).trans hx.increment_eq⟩,
      ⟨hxI.saved.of_metadata_frame (fun r _ hr => hframe r (by omega)),
        fun a ha => (congrFun hym a).trans (hxI.readOnly a ha)⟩, hyP, ?_, ?_⟩
    · rw [hval, hframe 3 (by decide)]
      exact hready.2.1
    · rw [hval]
      exact Or.inr ⟨(hframe 4 (by decide)).trans hready.1, hscan⟩

theorem directArrayPrepareCode_spec {n jStar W L time : ℕ}
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2)
    (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (prepare : Code Basis.standard 64) (hW : 0 < W)
    (hfit : Fits W (serverOutputHeader true W n jStar))
    (hbelow : serverOutputHeader true W n jStar ≤ L)
    (hprep : DirectPairArrayPrepareSpec W L time hjStar hJ T b db q prepare) :
    DirectPairPreparationSpecBounded W L n jStar (time + 9) _
      ([n, b.val] ++ pack W q ++ pack W db) db (directContribution hjStar hJ T db q)
      (directArrayPrepareCode prepare) := by
  intro i s hi hs hI hp
  let k : Fin (scannedPairs (firstTreeStage n) jStar) := ⟨i, hi⟩
  obtain ⟨x, he, hx, hxI, hxp, hready⟩ := hprep k s hs hI hp
  obtain ⟨y, hy, hyR, hyI, hyP, hyCoord, hyData⟩ :=
    directArrayFinishCode_execBounded hjStar hJ T b db q hW hfit hbelow k x hx hxI hxp hready
  exact ⟨y, he.seq hy, hyR, hyI, hyP, hyCoord, hyData⟩

/-- Array preparation works at every admitted word width and keeps all addresses under
one linear frontier. -/
def CanonicalDirectArrays (truncation : Legacy.Statements.prop_truncation)
    (jStar : ℕ) (hjStar : 1 ≤ jStar) (prepare : Code Basis.standard 64)
    (cost : ℕ → ℕ) (k n₀ frontier : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    (serverOutputHeader true W n jStar + 1 +
      RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) ≤ frontier * n) ∧
      ∀ (b : Fin 2) (db : Bits n) (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))),
        let T := TwoBuild.canonicalTruncation truncation hjStar hJ
        DirectPairArrayPrepareSpec W (frontier * n) (cost n) hjStar hJ T b db q prepare

set_option maxHeartbeats 600000 in
theorem canonicalDirectPrepare_of_arrays (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {prepare : Code Basis.standard 64}
    {cost : ℕ → ℕ} {k n₀ frontier : ℕ}
    (hprep : CanonicalDirectArrays truncation jStar hjStar prepare cost k n₀ frontier) :
    ∃ k' n', CanonicalDirectPrepare truncation jStar hjStar (directArrayPrepareCode prepare)
      (fun n => cost n + 9) k' n' frontier := by
  let K := max 3 (storageStride jStar + 1) + 3
  obtain ⟨N, _, hN⟩ := TwoMain.eventually_server_setup_fits jStar hjStar
  refine ⟨max k K, max n₀ N, fun n hn hJ W hW => ?_⟩
  have hW₀ : logWidth k n ≤ W := (logWidth_mono (le_max_left k K) le_rfl).trans hW
  have hW₁ : logWidth K n ≤ W := (logWidth_mono (le_max_right k K) le_rfl).trans hW
  obtain ⟨hwidth, _, _, hfit, _⟩ := hN n (le_of_max_le_right hn) true hW₁
  change Fits W (4 + TwoClient.queryLength (firstTreeStage n) + n +
    TwoClient.answerLength (firstTreeStage n)) at hfit
  have hAddr : Fits W (serverOutputHeader true W n jStar) := hfit.of_le (by
    have hq := RamKit.packed_word_count_le hwidth (TwoClient.queryLength (firstTreeStage n))
    have hn := RamKit.packed_word_count_le hwidth n
    unfold serverOutputHeader serverPayloadBase payloadLength
    simp only [↓reduceIte]
    omega)
  obtain ⟨hBelow, h⟩ := hprep n (le_of_max_le_left hn) hJ W hW₀
  have hAddrBelow : serverOutputHeader true W n jStar ≤ frontier * n := by omega
  refine ⟨hBelow, ?_⟩
  intro b db q
  let T := TwoBuild.canonicalTruncation truncation hjStar hJ
  exact directArrayPrepareCode_spec (n := n) (jStar := jStar) (W := W) (L := frontier * n)
    (time := cost n) hjStar hJ T b db q prepare hwidth hAddr hAddrBelow (h b db q)

end DesignPIR.Lib.TwoServers
