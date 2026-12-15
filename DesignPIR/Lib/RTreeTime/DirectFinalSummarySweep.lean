import DesignPIR.Lib.RTreeTime.DirectFinalSummaryBounds
import DesignPIR.Lib.RTreeTime.DirectFinalSummaryInit
import DesignPIR.Lib.RTreeTime.DirectFinalSummaryTime
import DesignPIR.Lib.RTreeTime.DirectNonrootSummary

/-! Pack the frozen summaries of an occupied direct TREE leaf. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain TreeServers TwoServers

open private finalTerminalBranchZero from DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation

set_option autoImplicit false

/-- The ordinal decoder uses the fixed lookup depth for this cutoff and leaf depth. -/
noncomputable def directFinalSummaryPrepareCode (jStar level : ℕ) :
    Code Basis.standard (directFinalSummaryOracleRegisters level + 184) :=
  let lookup := leafTerminalSummaryLookupDepth jStar level
  let prep := if level = 0 then directRootCoordinatePrepareCode jStar lookup
    else directNonrootCoordinatePrepareCode jStar (alphabetBits jStar level) lookup
  prep.rename (finalTerminalPrepareBank (directFinalSummaryOracleRegisters level + 14))

/-- The coordinate initializer runs the appropriate retained geometry loader. -/
def directFinalSummaryCoordinateInitCode {r level : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (decoder : Fin 144 → Fin r) (jStar : ℕ) : Code Basis.standard r :=
  if level = 0 then directRootSummaryInitCode (directFinalSummaryPrepareBank native) decoder jStar
  else directNonrootSummaryInitCode (directFinalSummaryPrepareBank native) decoder jStar level

/-- The two coordinate initializers have fixed step counts. -/
def directFinalSummaryCoordinateInitTime (level : ℕ) : ℕ := if level = 0 then 27 else 23

/-- The full summary setup fits the same stage-power scale as its sweep. -/
theorem direct_final_summary_init_time_le_exp {J level : ℕ} (hJ : 1 ≤ J) :
    ((directFinalSummaryCoordinateInitTime level + 43 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (7 * (J : ℝ) ^ (2 * level + 3)) := by
  have hInit : directFinalSummaryCoordinateInitTime level + 43 ≤ 70 := by
    unfold directFinalSummaryCoordinateInitTime
    split <;> decide
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hP : 1 ≤ (J : ℝ) ^ (2 * level + 3) := one_le_pow₀ hJR
  calc
    _ ≤ (70 : ℝ) := by exact_mod_cast hInit
    _ ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      change (7 : ℝ) ≤ 7 * (J : ℝ) ^ (2 * level + 3)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (by norm_num : 0 ≤ (7 : ℝ))

/-- The selected coordinate routine's exact preparation cost at lookup depth. -/
noncomputable def directFinalSummaryPrepareTime (j jStar level : ℕ) : ℕ :=
  let lookup := leafTerminalSummaryLookupDepth jStar level
  if level = 0 then directRootCoordinatePrepareTime jStar lookup
  else directNonrootCoordinatePrepareTime j jStar lookup

/-- The fixed lookup takes at most the coordinate allowance used in the stage-power bound. -/
theorem direct_final_summary_sweep_time_mono_lookup
    {j jStar level coords N genTime providerCost evalTime : ℕ}
    (hLookup : leafTerminalSummaryLookupDepth jStar level ≤ j - jStar)
    (hEval : evalTime ≤ (if level = 0 then 5 else 4) +
      (directSelectorUnitTime j jStar genTime (directFinalEntryOracleTime j N providerCost) + 1)) :
    summaryWordsTime (truncationBlocks j jStar) coords
      (directFinalSummaryPrepareTime j jStar level + evalTime + 4) ≤
      directFinalSummarySweepTime j jStar level N coords genTime providerCost := by
  have hPrepare : directFinalSummaryPrepareTime j jStar level ≤
      (if level = 0 then directRootCoordinatePrepareTime jStar (j - jStar)
        else directNonrootCoordinatePrepareTime j jStar (j - jStar)) := by
    by_cases hLevel : level = 0
    · simp only [directFinalSummaryPrepareTime, ite_eq_left hLevel, directRootCoordinatePrepareTime]
      omega
    · simp only [directFinalSummaryPrepareTime, ite_eq_right hLevel, directNonrootCoordinatePrepareTime]
      omega
  unfold directFinalSummarySweepTime directFinalSummaryCoordinateTime summaryWordsTime
  dsimp only
  gcongr

/-- Use the terminal alphabet enumeration associated with the fixed cutoff. -/
abbrev directFinalSummaryLetter {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) :
    u.Alphabet ≃ Fin (2 ^ alphabetBits jStar level) :=
  u.letterCoord.trans (finCongr (congrArg (2 ^ ·) (alphabet_bits_eq J jStar level)))

/-- The terminal coordinate ordinal in the same order used by the summary layout. -/
noncomputable def directFinalSummaryTableCoord {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) :
    TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar) ≃
      Fin (Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))) :=
  let letter := directFinalSummaryLetter u
  let hCard := (Fintype.card_congr letter).trans (Fintype.card_fin _)
  TwoBuild.tableCoord (lagrangeQueryDictionary jStar) (letter.trans (finCongr hCard.symm))

/-- The fixed root or nonroot preparation and supplied entry evaluation feed the packed summary loop. -/
noncomputable def directFinalSummarySweepCode {r level : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (jStar : ℕ) (evaluate : Code Basis.standard (directFinalSummaryOracleRegisters level + 184)) :
    Code Basis.standard r :=
  let pr := directFinalSummaryOracleRegisters level + 14
  (finalTerminalSummaryPreparationCode (directFinalSummaryPrepareCode jStar level) evaluate
    (finalTerminalPackedSummarySlots pr) (finalTerminalPrepareBank pr 67) (finalTerminalBranchZero pr)).rename native

open Classical in
/-- The exact field callback needed by the direct sweep. -/
abbrev DirectFinalSummaryCoordinateCall {n J jStar level j W L H stride scratch scratchWords evalTime : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (hj : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (evaluate : Code Basis.standard (directFinalSummaryOracleRegisters level + 184))
    (ready : Data (directFinalSummaryOracleRegisters level + 184) → Prop) : Prop :=
  let pr := directFinalSummaryOracleRegisters level + 14
  FinalTerminalCoordinateCall (W := W) (L := L) (base := H + 8 * stride) (scratch := scratch)
    (scratchWords := scratchWords) (prepTime := directFinalSummaryPrepareTime j jStar level)
    (evalTime := evalTime)
    p (directFinalSummaryPrepareCode jStar level) evaluate (finalTerminalPackedSummarySlots pr)
    (finalTerminalPrepareBank pr 67) (finalTerminalBranchZero pr)
    (directFinalSummaryTableCoord u) u.diamond (cfg.stage j hj).data
    (u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
      (fun i => query ((u.leafLayout cfg hj).queryCoord i))) ready

/-- The fixed table cardinality agrees with the typed leaf coordinate count. -/
theorem direct_final_summary_table_coord_count {n J jStar level j : ℕ} (u : TaskAt n J jStar level j) :
    Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)) =
      leafTerminalCoordinateCount jStar (alphabetBits jStar level) :=
  Fintype.card_congr (Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => directFinalSummaryLetter u)

set_option maxHeartbeats 1000000 in
open Classical in
/-- The exact field callback fills the packed terminal summaries using the canonical coordinate order. -/
theorem direct_final_summary_sweep_execBounded
    {r W L n J jStar level j H stride scratch scratchWords evalTime : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (hNative : native.Injective)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (hj : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (evaluate : Code Basis.standard (directFinalSummaryOracleRegisters level + 184))
    (ready : Data (directFinalSummaryOracleRegisters level + 184) → Prop)
    (hCall : DirectFinalSummaryCoordinateCall (W := W) (L := L) (H := H) (stride := stride)
      (scratch := scratch) (scratchWords := scratchWords) (evalTime := evalTime)
      u (configuration tower trunc hStar) hj query κ p evaluate ready)
    {x : Data r} (hW : 0 < W) (hWidth : summaryLength jStar (Fintype.card u.Alphabet) ≤ W)
    (hFit : Fits W (H + 8 * stride + truncationBlocks j jStar))
    (hBound : H + 8 * stride + truncationBlocks j jStar ≤ L)
    (hDisjoint : DisjointWords scratch scratchWords (H + 8 * stride) (truncationBlocks j jStar))
    (hBase : x.regs (directFinalSummaryOutputBank native 0) = H + 8 * stride)
    (hCount : x.regs (directFinalSummaryOutputBank native 1) = truncationBlocks j jStar)
    (hCoords : x.regs (directFinalSummaryOutputBank native 2) = leafTerminalCoordinateCount jStar (alphabetBits jStar level))
    (hDegree : x.regs (directFinalSummaryOutputBank native 3) = stageFieldDegree jStar)
    (hReady : ready (x.comap (directFinalSummaryCallbackBank native))) :
    ∃ y, ExecBounded W L (directFinalSummarySweepCode native jStar evaluate) x y
        (summaryWordsTime (truncationBlocks j jStar) (leafTerminalCoordinateCount jStar (alphabetBits jStar level))
          (directFinalSummaryPrepareTime j jStar level + evalTime + 4)) ∧
      LeafTerminalSummariesAt u (configuration tower trunc hStar) hj query κ p
        (directFinalSummaryOutputBank native 0) (directFinalSummaryOutputBank native 1) (H + 8 * stride) y ∧
      SummaryWordsFrame x y (H + 8 * stride) (truncationBlocks j jStar) scratch scratchWords ∧
      (∀ k, (∀ i, native i ≠ k) → y.regs k = x.regs k) := by
  let cfg := configuration tower trunc hStar
  let letter := directFinalSummaryLetter u
  let hCard := (Fintype.card_congr letter).trans (Fintype.card_fin _)
  let typed := letter.trans (finCongr hCard.symm)
  let hPos : 1 ≤ Fintype.card u.Alphabet := hCard.symm ▸ Nat.one_le_two_pow
  have hLayout : cfg.summaryLayout u.letterCoord = TwoBuild.summaryLayout jStar typed hPos := by
    simp only [cfg, configuration]
    congr 1
  have hSummary := canonical_leaf_summary_layout tower trunc hStar u hj
  change IsSummaryLayout (cfg.stage j hj).data (u.summaries cfg hj) (cfg.summaryLayout u.letterCoord) at hSummary
  rw [hLayout] at hSummary
  let Y := u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
    (fun i => query ((u.leafLayout cfg hj).queryCoord i))
  obtain ⟨y, hy, ⟨hyWords, hyFrame, _, hyBase, hyCount, _, _⟩, hyRegs⟩ := execBounded_rename_post
    (x := x) hNative (final_terminal_summary_preparation_execBounded
      (x := x.comap native) p _ evaluate _ _ _ (directFinalSummaryTableCoord u) u.diamond hSummary
      (fun c b => TwoBuild.summaryLayout_val jStar typed hPos c b) Y ready hCall
      hW hWidth hFit hBound hDisjoint hBase hCount
      (hCoords.trans (direct_final_summary_table_coord_count u).symm) hDegree hReady)
  refine ⟨y, ?_, ⟨hyBase, hyCount, hyWords⟩, hyFrame, hyRegs⟩
  rwa [← direct_final_summary_table_coord_count u]

/-- The summary words have the same encoding as the scanner's direct terminal address. -/
theorem direct_final_summary_scan_words {r n J jStar level j address : ℕ}
    {u : TaskAt n J jStar level j} {cfg : Configuration jStar} {hj : jStar < j}
    {query : Bits (targetLength J jStar (level + 1))} {κ : u.I}
    {p : TabulationPair u.Alphabet (cfg.stage j hj).labels} {base count : Fin r} {x : Data r}
    (h : LeafTerminalSummariesAt u cfg hj query κ p base count address x)
    (ν : Fin (truncationBlocks j jStar)) :
    x.mem (x.regs base + ν.val) = (leafSummaryCode ((directLeafTerminalAddress u cfg hj query κ p).2 ν)).val := by
  rw [h.base_eq]
  simpa only [directLeafTerminalAddress, onlineLeafTerminalSummaries, leafSummaryCode_val, wordOfBits]
    using h.words ν

/-- Mount the initialized loop and retain the exact terminal summary words and the prefix frame. -/
theorem direct_final_summary_of_init_execBounded
    {r W L n J jStar level j H stride scratch scratchWords initTime evalTime : ℕ}
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (hNative : native.Injective)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (hj : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (init : Code Basis.standard r)
    (evaluate : Code Basis.standard (directFinalSummaryOracleRegisters level + 184))
    (coordinateReady : Data 87 → Prop) (ready : Data (directFinalSummaryOracleRegisters level + 184) → Prop)
    (hCall : DirectFinalSummaryCoordinateCall (W := W) (L := L) (H := H) (stride := stride)
      (scratch := scratch) (scratchWords := scratchWords) (evalTime := evalTime)
      u (configuration tower trunc hStar) hj query κ p evaluate ready)
    {x : Data r}
    (hInit : ∃ a, ExecBounded W L init x a initTime ∧
      DirectFinalSummaryInitAt (W := W) (H := H) (stride := stride) native query coordinateReady x a)
    (hReady : ∀ a, DirectFinalSummaryInitAt (W := W) (H := H) (stride := stride) native query coordinateReady x a →
      ready (a.comap (directFinalSummaryCallbackBank native)))
    (hW : 0 < W) (hWidth : summaryLength jStar (Fintype.card u.Alphabet) ≤ W)
    (hFit : Fits W (H + 8 * stride + truncationBlocks j jStar))
    (hBound : H + 8 * stride + truncationBlocks j jStar ≤ L)
    (hScratch : H + 8 * stride + truncationBlocks j jStar ≤ scratch) :
    ∃ y, ExecBounded W L (.seq init (directFinalSummarySweepCode native jStar evaluate)) x y
        (initTime + summaryWordsTime (truncationBlocks j jStar) (leafTerminalCoordinateCount jStar (alphabetBits jStar level))
          (directFinalSummaryPrepareTime j jStar level + evalTime + 4)) ∧
      LeafTerminalSummariesAt u (configuration tower trunc hStar) hj query κ p
        (directFinalSummaryOutputBank native 0) (directFinalSummaryOutputBank native 1) (H + 8 * stride) y ∧
      SummaryWordsFrame x y (H + 8 * stride) (truncationBlocks j jStar) scratch scratchWords ∧
      (∀ k, (∀ i, native i ≠ k) → y.regs k = x.regs k) ∧
      (∀ a < H + 8 * stride, y.mem a = x.mem a) := by
  obtain ⟨a, ha, haInit⟩ := hInit
  obtain ⟨y, hy, hySummary, hyFrame, hyRegs⟩ :=
    direct_final_summary_sweep_execBounded native hNative tower trunc hStar u hj query κ p evaluate ready
      hCall hW hWidth hFit hBound (Or.inr hScratch) haInit.base
      (haInit.terminals.trans (congrArg (truncationBlocks · jStar) u.stage_eq).symm)
      haInit.coordinates haInit.degree (hReady a haInit)
  have hFrame : SummaryWordsFrame x y (H + 8 * stride) (truncationBlocks j jStar) scratch scratchWords :=
    fun i hs hsc => (hyFrame i hs hsc).trans (congrFun haInit.mem i)
  exact ⟨y, ha.seq hy, hySummary, hFrame, fun k hk => (hyRegs k hk).trans (haInit.registers k hk),
    fun i hi => hFrame i (Or.inl hi) (Or.inl (hi.trans_le (Nat.le_trans (Nat.le_add_right ..) hScratch)))⟩

end DesignPIR.Lib.RTreeTime
