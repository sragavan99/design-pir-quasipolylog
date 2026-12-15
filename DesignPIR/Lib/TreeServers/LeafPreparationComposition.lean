import DesignPIR.Lib.TreeServers.LeafPreparationPrefixBounds
import DesignPIR.Lib.TreeServers.OnlineLeafProbeSetup
import DesignPIR.Lib.TreeServers.FinalTerminalSummaryPreparation
import DesignPIR.Lib.TreeServers.DirectLeafProbeSetup
import DesignPIR.Lib.TreeServers.DirectLeafScalarBounds
import DesignPIR.Lib.TreeServers.CanonicalAncestorScalarSweep
import DesignPIR.Lib.TreeServers.AnswerCoordinateDecode
import DesignPIR.Lib.TreeServers.CanonicalDecodingWeightPreparation
import DesignPIR.Lib.TreeServers.SharedCompletion
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Guard the shared preparation of a leaf probe by the decoded component's validity. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeMain TwoServers

/-- Geometry and field setup always runs. Only an occupied component reaches
the terminal summaries, coefficient construction, and probe setup. -/
def leafPreparationCode {r : ℕ} (banks : LeafPreparationBanks r) (jStar level maxDepth : ℕ)
    (occupied : Code Basis.standard r) : Code Basis.standard r :=
  .seq (leafPreparationPrefixCode banks jStar (level + 1) maxDepth)
    (.branch (.eq (leafPreparationValidityReg banks) (leafPreparationDecoderBank banks 131)) occupied
      (.op (.copy (leafPreparationValidityReg banks) (leafPreparationValidityReg banks))))

/-- The scalar state is framed on both paths. On the occupied path, its exact
typed component index is available to the continuation. -/
theorem leaf_preparation_execBounded
    {r W L n jStar level j maxDepth T : ℕ} (banks : LeafPreparationBanks r)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {u : TaskAt n (firstTreeStage n) jStar level j} (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    (occupied : Code Basis.standard r)
    (ready : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level) → Data r → Prop)
    (hn : 2 ≤ n) (hStage : (level + 1) * jStar < firstTreeStage n) (hW : 0 < W)
    (hWidth : logWidth (leafPreparationWidth jStar level) n ≤ W)
    (hSize : answerScratchSliceCount maxDepth ≤ n) (hFit : Fits W L) :
    let J := firstTreeStage n
    let H := answerLeafScratchBase mode W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let cfg := configuration tower trunc hStar
    H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    J + 1 ≤ span →
    (∀ i origin x, LeafScalarFrame (W := W) banks.fold mode input value i x →
      x.regs banks.component = i.divNat.val →
      LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        H J jStar (level + 1) i.divNat.val span trunc hStar origin x →
      x.regs (leafPreparationValidityReg banks) = 1 →
      ∀ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels),
        onlineLeafSlot i.divNat = (u.leafLayout cfg hj).componentCoord (κ, p) →
        ∃ y, ExecBounded W L occupied x y T ∧ LeafScalarFrame (W := W) banks.fold mode input value i y ∧
          y.regs (leafPreparationValidityReg banks) = 1 ∧ ready i y) →
    ∀ i x, LeafScalarFrame (W := W) banks.fold mode input value i x →
      x.regs banks.component = i.divNat.val →
      ∃ y, ExecBounded W L (leafPreparationCode banks jStar level maxDepth occupied) x y
          (leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + T + 3) ∧
        LeafScalarFrame (W := W) banks.fold mode input value i y ∧
        (y.regs (leafPreparationValidityReg banks) = 1 → ready i y) ∧
        (y.regs (leafPreparationValidityReg banks) ≠ 1 →
          onlineLeafSlot i.divNat ∉ Set.range (u.leafLayout cfg hj).componentCoord) := by
  dsimp only
  intro hEnd hCompRoom hStageRoom hOccupied i x hx hComponent
  obtain ⟨hJFit, hCompFit, hLagrange, hField, hShift⟩ := leaf_preparation_width_fits hn hStage hWidth
  obtain ⟨z, hz, hzFrame, hzComponent, hzPrepared⟩ := leaf_preparation_prefix_execBounded
    (maxDepth := maxDepth) banks trunc hStar hx hComponent hW hStage hJFit hCompFit hLagrange hField hShift
    (leaf_preparation_ancestor_time_le hStage.le) hSize hFit hEnd hCompRoom hStageRoom
  let valid := leafPreparationValidityReg banks
  let one := leafPreparationDecoderBank banks 131
  have hOne : z.regs one = 1 := hzPrepared.ancestors.layout.one
  have hTest : (Cond.eq valid one).Holds z ↔ z.regs valid = 1 := by
    rw [Cond.holds_eq, hOne]
  have hzOccupied : z.regs valid = 1 ↔
      onlineLeafSlot i.divNat ∈ Set.range (u.leafLayout (configuration tower trunc hStar) hj).componentCoord :=
    hzPrepared.occupied_iff tower trunc hStar hj hu i.divNat
  by_cases hv : z.regs valid = 1
  · obtain ⟨⟨κ, p⟩, hp⟩ := hzOccupied.mp hv
    obtain ⟨y, hy, hyFrame, hyValid, hyReady⟩ := hOccupied i x z hzFrame hzComponent hzPrepared hv κ p hp.symm
    have hRun := hz.seq (hy.branch_pos (neg := .op (.copy valid valid)) (hTest.mpr hv))
    exact ⟨y, hRun.mono (by omega), hyFrame, fun _ => hyReady, fun h => (h hyValid).elim⟩
  · have hIdle : ExecBounded (B := Basis.standard) W L (.op (.copy valid valid)) z z 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := z) (d := valid) (s := valid))
    have hRun := hz.seq (hIdle.branch_neg (pos := occupied) (hv ∘ hTest.mp))
    exact ⟨z, hRun.mono (by omega), hzFrame, fun he => (hv he).elim, fun _ => hv ∘ hzOccupied.mpr⟩

open Summaries SummariesAlt Tables

/-- Work above the end of slice 1 preserves the prepared component, including
both retained modulus tables. -/
theorem LeafPreparedComponent.frame_slices {r H J jStar count slot span : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {origin x y : Data r}
    (hx : LeafPreparedComponent decoder header H J jStar count slot span trunc hStar origin x)
    (hWorkspace : prepComponentWorkspaceEnd H J jStar count ≤ H + span) (hTableRoom : J + 1 ≤ span)
    (hRegs : ∀ i, y.regs (decoder i) = x.regs (decoder i))
    (hHeader : ∀ i, y.regs (header i) = x.regs (header i))
    (hMem : ∀ a < H + 2 * span, y.mem a = x.mem a) :
    LeafPreparedComponent decoder header H J jStar count slot span trunc hStar origin y := by
  have hDegree : prepComponentModuliBase H J jStar count + stageFieldDegree J < H + span := by
    have h := hWorkspace
    unfold prepComponentWorkspaceEnd prepComponentScalarBase at h
    omega
  refine ⟨hx.ancestors.frame_before_moduli hRegs (fun a ha => hMem a (by omega)), ?_, ?_⟩
  · exact ⟨(hHeader 0).trans hx.header.initialStage, (hHeader 2).trans hx.header.degree,
      (hHeader 3).trans hx.header.scratchBase, (hHeader 4).trans hx.header.sliceWidth,
      (hHeader 5).trans hx.header.componentBase, (hHeader 6).trans hx.header.stageModuliBase⟩
  · intro hv
    obtain ⟨hm, hd, hs⟩ := hx.modulus ((hRegs 94).symm.trans hv)
    exact ⟨(hHeader 1).trans hm, fun m hm hle => (hMem _ (by omega)).trans (hd m hm hle),
      fun k hk => (hMem _ (by omega)).trans (hs k hk)⟩

/-- Native summary writer outputs which both probes consume. -/
structure LeafTerminalSummariesAt {n J jStar level j r : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (hj : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (base count : Fin r) (address : ℕ) (x : Data r) : Prop where
  base_eq : x.regs base = address
  count_eq : x.regs count = truncationBlocks j jStar
  words : ∀ ν : Fin (truncationBlocks j jStar), x.mem (address + ν.val) =
    wordOfBits (onlineLeafTerminalSummaries u cfg hj query κ p ν)

/-- A summary table can survive the decoding-weight sweep and subsequent
register transfers when those calls frame the summary words. -/
theorem LeafTerminalSummariesAt.frame {n J jStar level j r : ℕ} {u : TaskAt n J jStar level j}
    {cfg : Configuration jStar} {hj : jStar < j}
    {query : Bits (targetLength J jStar (level + 1))} {κ : u.I}
    {p : TabulationPair u.Alphabet (cfg.stage j hj).labels}
    {base count : Fin r} {address : ℕ} {x y : Data r}
    (hx : LeafTerminalSummariesAt u cfg hj query κ p base count address x)
    (hBase : y.regs base = x.regs base) (hCount : y.regs count = x.regs count)
    (hWords : ∀ a, address ≤ a → a < address + truncationBlocks j jStar → y.mem a = x.mem a) :
    LeafTerminalSummariesAt u cfg hj query κ p base count address y :=
  ⟨hBase.trans hx.base_eq, hCount.trans hx.count_eq,
    fun ν => (hWords _ (Nat.le_add_right ..) (Nat.add_lt_add_left ν.isLt _)).trans (hx.words ν)⟩

private noncomputable def leafSummaryReadEntries {Alphabet : Type} {j : ℕ}
    (z : Fin (lagrangeWidth j) → Alphabet) :
    TableFamily Alphabet (lagrangeQueryDictionary j) →ₗ[F2] StageEntries j :=
  LinearMap.pi fun u => if hu : u ∈ lagrangeQueryDictionary j then
    (Algebra.linearMap F2 (StageField j)).comp (LinearMap.proj ⟨⟨u, hu⟩, fun r => z r⟩)
  else 0

private theorem leaf_summary_read_entries {Alphabet : Type} {j : ℕ}
    (z : Fin (lagrangeWidth j) → Alphabet) (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    leafSummaryReadEntries z Y = EntryVector.ofBinary (tableRead Y z) := by
  funext u
  by_cases hu : u ∈ lagrangeQueryDictionary j <;>
    simp [leafSummaryReadEntries, EntryVector.ofBinary, tableRead, hu]

open Classical in
private theorem leaf_summary_extend {Alphabet X R : Type} (diamond : Alphabet)
    {shared : Finset X} (φ : R ↪ X) {γ : shared → Alphabet} {σ : R → Alphabet}
    (h : wordConsistent φ γ σ) :
    ∃ z : X → Alphabet, (fun r : shared => z r) = γ ∧ z ∘ φ = σ :=
  ⟨completeWord diamond γ φ σ, completeWord_shared diamond γ φ σ, completeWord_active diamond γ φ σ h⟩

open Classical in
private noncomputable def leafSummarySlot {Alphabet : Type} [Nonempty Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (b : Fin (stageFieldDegree jStar)) :
    TableFamily Alphabet (lagrangeQueryDictionary j) →ₗ[F2] F2 := by
  let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans ((labels.path p.1).terminalEmbedding ν)
  exact if hc : wordConsistent φ p.2 c.2 then
    let z := (leaf_summary_extend (Classical.arbitrary Alphabet) φ hc).choose
    (stageFieldBasis jStar).coord b ∘ₗ LinearMap.proj c.1.val ∘ₗ data.entryMap p.1 ν ∘ₗ leafSummaryReadEntries z
  else 0

set_option maxHeartbeats 600000 in
open Classical in
/-- The configured block summaries use the concrete field-coordinate layout. -/
theorem canonical_leaf_summary_layout {n J jStar level j : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (hj : jStar < j) :
    let cfg := configuration tower trunc hStar
    IsSummaryLayout (cfg.stage j hj).data (u.summaries cfg hj) (cfg.summaryLayout u.letterCoord) := by
  dsimp only
  let cfg := configuration tower trunc hStar
  let data := (cfg.stage j hj).data
  let layout := cfg.summaryLayout u.letterCoord
  have : Nonempty u.Alphabet := ⟨u.diamond⟩
  change IsSummaryLayout data (Block.summaryFamily data layout) layout
  intro p ν
  have hSlot (c : TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))
      (b : Fin (stageFieldDegree jStar)) (Y : TableFamily u.Alphabet (lagrangeQueryDictionary j)) :
      (Block.summaryFamily data layout p ν).summarize Y (layout (c, b)) = leafSummarySlot data p ν c b Y := by
    simp only [Block.summaryFamily, LinearMap.pi_apply]
    split
    · rename_i h
      rw [show h.choose = (c, b) from layout.injective h.choose_spec]
      rfl
    · rename_i h
      exact (h (Set.mem_range_self (c, b))).elim
  refine ⟨?_, ?_, ?_⟩
  · intro c i Y z hz hactive
    rw [hSlot]
    let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
      (((cfg.stage j hj).labels.path p.1).terminalEmbedding ν)
    have hc : wordConsistent φ p.2 c.2 := by
      intro r hr
      rw [← hactive, ← hz]
      rfl
    unfold leafSummarySlot
    rw [dite_eq_left hc]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, leaf_summary_read_entries]
    let z' := (leaf_summary_extend (Classical.arbitrary u.Alphabet) φ hc).choose
    have hz' := (leaf_summary_extend (Classical.arbitrary u.Alphabet) φ hc).choose_spec
    apply congrArg ((stageFieldBasis jStar).coord i)
    apply (cfg.stage j hj).valid.coordinate_support p.1 ν c.1.val
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    let θ := ((cfg.stage j hj).labels.path p.1).terminalEmbedding ν
    have he : (fun r : (c.1.val.image θ ∪ s : Finset (Fin (lagrangeWidth j))) => z' r) =
        (fun r : (c.1.val.image θ ∪ s : Finset (Fin (lagrangeWidth j))) => z r) := by
      funext r
      rcases Finset.mem_union.mp r.property with hr | hr
      · obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hr
        have hq' : z' (θ q) = z (θ q) := (congrFun hz'.2 ⟨q, hq⟩).trans (congrFun hactive ⟨q, hq⟩).symm
        rwa [he] at hq'
      · exact (congrFun hz'.1 ⟨r, Finset.mem_powerset.mp hs hr⟩).trans
          (congrFun hz ⟨r, Finset.mem_powerset.mp hs hr⟩).symm
    simp only [EntryVector.ofBinary, tableRead]
    split
    · rw [he]
    · rfl
  · intro c i Y hc
    rw [hSlot, leafSummarySlot]
    exact congrArg (fun f : TableFamily u.Alphabet (lagrangeQueryDictionary j) →ₗ[F2] F2 => f Y)
      (dite_eq_right hc)
  · intro Y b hb
    simp only [Block.summaryFamily, LinearMap.pi_apply, dite_eq_right hb, LinearMap.zero_apply]

set_option maxHeartbeats 1200000 in
open Classical in
/-- Run the native packed summaries with the canonical leaf coordinates and
frame the component data, both modulus tables, and the current fold. -/
theorem canonical_leaf_terminal_summaries_execBounded
    {pr r W L n jStar level j depth base scratch scratchWords providerCost H span : ℕ}
    (banks : LeafPreparationBanks r) (native : Fin (pr + 180) → Fin r)
    (hNative : native.Injective) (hSep : ∀ k i, native k ≠ banks.fold i)
    (hWork : ∀ k i, native k ≠ banks.work i) (hComponent : ∀ k, native k ≠ banks.component)
    (regs : FinalPackedEntryOracleRegs pr) (provider : Code Basis.standard pr)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) :
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let m := alphabetBits jStar level
    let letter := u.letterCoord.trans (finCongr (congrArg (2 ^ ·) (alphabet_bits_eq J jStar level)))
    let hCard : Fintype.card u.Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
    let coord := TwoBuild.tableCoord (lagrangeQueryDictionary jStar) (letter.trans (finCongr hCard.symm))
    let prepTime := finalTerminalCoordinatePrepareTime j jStar depth
    let evalTime := finalTerminalPackedEvaluateTime j jStar (targetLength J jStar (level + 1)) providerCost
    ∀ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
      (ready : Data (pr + 170) → Prop),
    let Y := u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
      (fun s => query ((u.leafLayout cfg hj).queryCoord s))
    FinalTerminalCoordinateCall (W := W) (L := L) (base := base) (scratch := scratch)
      (scratchWords := scratchWords) (prepTime := prepTime) (evalTime := evalTime)
      p ((finalTerminalCoordinatePrepareCode jStar m depth).rename (finalTerminalPrepareBank pr))
      (finalTerminalPackedEvaluateCode regs provider) (finalTerminalPackedSummarySlots pr)
      (finalTerminalPrepareBank pr 67) (Fin.last (pr + 169)) coord u.diamond (cfg.stage j hj).data Y ready →
    ∀ {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
      {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {origin x : Data r},
    LeafScalarFrame (W := W) banks.fold mode input value i x →
    LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
      H J jStar (level + 1) i.divNat.val span trunc hStar origin x →
    0 < W → answerLeafScratchBase mode W n jStar level ≤ H →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span → J + 1 ≤ span →
    H + 2 * span ≤ base → H + 2 * span ≤ scratch →
    summaryLength jStar (Fintype.card u.Alphabet) ≤ W →
    Fits W (base + truncationBlocks j jStar) → base + truncationBlocks j jStar ≤ L →
    DisjointWords scratch scratchWords base (truncationBlocks j jStar) →
    x.regs (native 0) = base → x.regs (native 1) = truncationBlocks j jStar →
    x.regs (native 2) = Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar)) →
    x.regs (native 3) = stageFieldDegree jStar →
    ready ((x.comap native).comap (summaryWordsBank (pr + 170))) →
    ∃ y, ExecBounded W L ((finalTerminalPackedSummaryCode jStar m depth regs provider).rename native) x y
        (summaryWordsTime (truncationBlocks j jStar) (Fintype.card
          (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))) (prepTime + evalTime + 4)) ∧
      LeafScalarFrame (W := W) banks.fold mode input value i y ∧
      LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        H J jStar (level + 1) i.divNat.val span trunc hStar origin y ∧
      LeafTerminalSummariesAt u cfg hj query κ p (native 0) (native 1) base y ∧
      y.regs (leafPreparationValidityReg banks) = x.regs (leafPreparationValidityReg banks) ∧
      y.regs banks.component = x.regs banks.component ∧
      SummaryWordsFrame x y base (truncationBlocks j jStar) scratch scratchWords := by
  dsimp only
  intro κ p ready hCall mode input value i origin x hx hp hW hScratchBase hWorkRoom hTable
    hLowSummary hLowScratch hWidth hFit hBelow hDisjoint hBase hCount hCoord hDegree hReady
  let cfg := configuration tower trunc hStar
  let J := firstTreeStage n
  let m := alphabetBits jStar level
  let letter := u.letterCoord.trans (finCongr (congrArg (2 ^ ·) (alphabet_bits_eq J jStar level)))
  let hCard : Fintype.card u.Alphabet = 2 ^ m := (Fintype.card_congr letter).trans (Fintype.card_fin _)
  let typed := letter.trans (finCongr hCard.symm)
  let hPos : 1 ≤ Fintype.card u.Alphabet := hCard.symm ▸ Nat.one_le_two_pow
  have hLayout : cfg.summaryLayout u.letterCoord = TwoBuild.summaryLayout jStar typed hPos := by
    simp only [cfg, configuration]
    congr 1
  have hSummary := canonical_leaf_summary_layout tower trunc hStar u hj
  change IsSummaryLayout (cfg.stage j hj).data (u.summaries cfg hj) (cfg.summaryLayout u.letterCoord) at hSummary
  rw [hLayout] at hSummary
  obtain ⟨y, hy, ⟨hyWords, hyMem, _, hyBase, hyCount, _, _⟩, hyRegs⟩ := execBounded_rename_post
    (x := x) hNative (final_terminal_packed_summary_execBounded p regs provider letter u.diamond _ ready
      hSummary hCall hW hWidth hFit hBelow hDisjoint
      hBase hCount hCoord hDegree hReady)
  have hMem (a : ℕ) (ha : a < H + 2 * span) : y.mem a = x.mem a :=
    hyMem a (Or.inl (ha.trans_le hLowSummary)) (Or.inl (ha.trans_le hLowScratch))
  have hyFrame := hx.frame_scratch hW (fun i _ => hyRegs _ (fun k => hSep k i))
    (fun a ha => hMem a (by omega))
  refine ⟨y, hy, hyFrame, hp.frame_slices hWorkRoom hTable ?_ ?_ hMem,
    ⟨hyBase, hyCount, hyWords⟩, ?_, hyRegs _ hComponent, hyMem⟩
  · intro k
    exact hyRegs _ (fun j => hWork j _)
  · intro k
    exact hyRegs _ (fun j => hWork j _)
  · exact hyRegs _ (fun j => hWork j _)

open Classical in
/-- The common occupied work supplies the exact packed summaries and decoding
coefficient to either probe, and keeps the prefix available for the direct setup. -/
def LeafOccupiedPreparation {n jStar level j r W L T H span base : ℕ}
    (banks : LeafPreparationBanks r) (u : TaskAt n (firstTreeStage n) jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hj : jStar < j) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (mode : ServerSetupMode) (input : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level))
    (baseReg countReg weightReg : Fin r) (code : Code Basis.standard r) : Prop :=
  let cfg := configuration tower trunc hStar
  let layout := u.leafLayout cfg hj
  ∀ (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)) (origin x : Data r),
    LeafScalarFrame (W := W) banks.fold mode input value i x →
    x.regs banks.component = i.divNat.val →
    LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
      H (firstTreeStage n) jStar (level + 1) i.divNat.val span trunc hStar origin x →
    x.regs (leafPreparationValidityReg banks) = 1 →
    ∀ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels),
    onlineLeafSlot i.divNat = layout.componentCoord (κ, p) →
    ∃ y, ExecBounded W L code x y T ∧ LeafScalarFrame (W := W) banks.fold mode input value i y ∧
      y.regs banks.component = i.divNat.val ∧ y.regs (leafPreparationValidityReg banks) = 1 ∧
      LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        H (firstTreeStage n) jStar (level + 1) i.divNat.val span trunc hStar origin y ∧
      LeafTerminalSummariesAt u cfg hj query κ p baseReg countReg base y ∧
      (let (o, s) := layout.answerCoord.symm i.modNat;
        y.regs weightReg = (u.task.decodingCoefficient u.arity_le u.diamond o κ
          (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p) s.val).val)

set_option maxHeartbeats 700000 in
open Classical in
/-- Append the verified online argument setup to the common occupied work and
produce the packed online answer callback's preparation premise. -/
theorem online_leaf_preparation_of_shared {n jStar level j b r W L T maxDepth base : ℕ}
    (banks : LeafPreparationBanks r) (native : Fin 18 → Fin r) (baseReg countReg : Fin r)
    (hNative : native.Injective) (hSep : ∀ i k, native k ≠ banks.fold i)
    (hInputs : ∀ k, native k ≠ banks.component ∧ native k ≠ baseReg ∧ native k ≠ countReg)
    (hValidSep : ∀ k, native k ≠ leafPreparationValidityReg banks)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (stored : Bits (u.leaf (configuration tower trunc hStar) hj).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (common : Code Basis.standard r)
    (hn : 2 ≤ n) (hStage : (level + 1) * jStar < firstTreeStage n) (hW : 0 < W)
    (hWidth : logWidth (leafPreparationWidth jStar level) n ≤ W)
    (hSize : answerScratchSliceCount maxDepth ≤ n) (hFit : Fits W L)
    (hStored : Fits W (2 ^ storageBits (firstTreeStage n) jStar level))
    (hSummary : base + truncationBlocks j jStar ≤ L) :
    let J := firstTreeStage n
    let H := answerLeafScratchBase .online W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let cfg := configuration tower trunc hStar
    H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    J + 1 ≤ span →
    LeafOccupiedPreparation (W := W) (L := L) (T := T) (H := H) (span := span) (base := base)
      banks u tower trunc hStar hj query .online (n :: b :: (pack W query ++ pack W stored))
      (onlineLeafFlattenedContribution u cfg hj stored query) baseReg countReg (native 10) common →
    OnlineLeafPreparation (b := b) (W := W) (L := L)
      (Tprep := leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + (T + 8) + 3)
      u cfg hj banks.fold native banks.component (leafPreparationValidityReg banks) stored query
      (leafPreparationCode banks jStar level maxDepth <|
        .seq common (onlineLeafProbeSetupCode banks.fold native banks.component baseReg countReg jStar level)) := by
  dsimp only
  intro hEnd hPrepRoom hTable hCommon
  apply leaf_preparation_execBounded banks tower trunc hStar hj hu _ _ hn hStage hW hWidth hSize hFit
    hEnd hPrepRoom hTable
  intro i origin x hx hComp hp hv κ p hSlot
  obtain ⟨a, ha, haFrame, haComp, haValid, _, haSummary, haWeight⟩ := hCommon i origin x hx hComp hp hv κ p hSlot
  obtain ⟨y, hy, hyFrame, hyOccupied, _, hyRegs⟩ := online_leaf_probe_setup_execBounded
    (base := base) u (configuration tower trunc hStar) hj banks.fold native banks.component baseReg countReg
    hNative hSep hInputs stored query κ p haFrame hW hStored hSlot haComp haSummary.base_eq haSummary.count_eq
    (hFit.of_le hSummary) hSummary haSummary.words haWeight
  exact ⟨y, ha.seq hy, hyFrame, (hyRegs _ hValidSep).trans haValid, hyOccupied⟩

/-- The register used for a static input of the terminal coordinate preparation. -/
abbrev leafSummaryPrepareRegister {pr r : ℕ} (native : Fin (pr + 180) → Fin r) (k : Fin 87) : Fin r :=
  native (summaryWordsBank (pr + 170) (finalTerminalPrepareBank pr k))

private abbrev leafSummaryCoordinateSources : Fin 12 → Fin 12 := ![4, 1, 5, 6, 5, 7, 8, 5, 9, 7, 10, 11]
private abbrev leafSummaryCoordinateTargets : Fin 12 → Fin 87 := ![0, 2, 3, 20, 22, 23, 35, 37, 38, 39, 41, 42]

/-- Copy the summary base, terminal count, field-coordinate count, cutoff degree,
geometry, cutoff width, shared completion, letter width, pair scratch,
parent width, shared mask, and compact shared word to their native inputs. -/
def leafSummaryArgsCode {pr r : ℕ} (native : Fin (pr + 180) → Fin r) (source : Fin 12 → Fin r) :
    Code Basis.standard r :=
  .seq (copyBank (source ∘ Fin.castAdd 8) (native ∘ Fin.castLE (by omega)) (source 0))
    (copyBank (source ∘ leafSummaryCoordinateSources)
      (leafSummaryPrepareRegister native ∘ leafSummaryCoordinateTargets) (source 0))

/-- Install the static registers used by the summary writer and its terminal completion. -/
theorem leaf_summary_args_execBounded {pr r W L j jStar m base geom record pairs mask shared coordinates : ℕ}
    (native : Fin (pr + 180) → Fin r) (source : Fin 12 → Fin r) (hNative : native.Injective)
    (hSeparate : ∀ i k, source i ≠ native k) {x : Data r}
    (hSource : ∀ i, x.regs (source i) = (![base, truncationBlocks j jStar, coordinates,
      stageFieldDegree jStar, geom, lagrangeWidth jStar, record, m, pairs, lagrangeWidth j, mask,
      shared] : Fin 12 → ℕ) i) :
    ∃ y, ExecBounded W L (leafSummaryArgsCode native source) x y 18 ∧
      y.regs (native 0) = base ∧ y.regs (native 1) = truncationBlocks j jStar ∧
      y.regs (native 2) = coordinates ∧ y.regs (native 3) = stageFieldDegree jStar ∧
      FinalTerminalCoordinatePrepareAt j jStar m geom pairs record mask shared
        (y.comap (leafSummaryPrepareRegister native)) ∧
      y.mem = x.mem ∧ ∀ k, (∀ i, native i ≠ k) → y.regs k = x.regs k := by
  let outer : Fin 4 → Fin (pr + 180) := Fin.castLE (by omega)
  let prepare := leafSummaryPrepareRegister native
  have hOuter : outer.Injective := fun _ _ he => Fin.ext (congrArg (fun q : Fin (pr + 180) => q.val) he)
  have hPrepare : prepare.Injective := by
    intro i k he
    apply Fin.ext
    have hval := congrArg Fin.val (hNative he)
    change (pr + 82 + i.val) + 10 = (pr + 82 + k.val) + 10 at hval
    omega
  have hTargets : leafSummaryCoordinateTargets.Injective := by decide
  obtain ⟨a, ha, haMem, haCopies, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (source ∘ Fin.castAdd 8) (native ∘ outer) (source 0) (hNative.comp hOuter)
    (fun i k => hSeparate _ _) W L x
  obtain ⟨y, hy, hyMem, hyCopies, hyKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (source ∘ leafSummaryCoordinateSources) (prepare ∘ leafSummaryCoordinateTargets) (source 0)
    (hPrepare.comp hTargets) (fun i k => hSeparate _ _) W L a
  have hyOuter (i : Fin 4) : y.regs (native (outer i)) = x.regs (source (i.castAdd 8)) :=
    (hyKeep _ (fun k he => by
      have hval := congrArg Fin.val (hNative he)
      change (pr + 82 + (leafSummaryCoordinateTargets k).val) + 10 = i.val at hval
      have := i.isLt
      omega)).trans (haCopies i)
  have hyPrepare (i : Fin 12) :
      y.regs (prepare (leafSummaryCoordinateTargets i)) = x.regs (source (leafSummaryCoordinateSources i)) :=
    (hyCopies i).trans (haKeep _ (fun k => (hSeparate _ _).symm))
  exact ⟨y, ha.seq hy, (hyOuter 0).trans (hSource 0), (hyOuter 1).trans (hSource 1),
    (hyOuter 2).trans (hSource 2), (hyOuter 3).trans (hSource 3),
    ⟨(hyPrepare 0).trans (hSource 4), (hyPrepare 1).trans (hSource 1), (hyPrepare 2).trans (hSource 5),
      (hyPrepare 3).trans (hSource 6), (hyPrepare 4).trans (hSource 5), (hyPrepare 5).trans (hSource 7),
      (hyPrepare 6).trans (hSource 8), (hyPrepare 7).trans (hSource 5), (hyPrepare 8).trans (hSource 9),
      (hyPrepare 9).trans (hSource 7), (hyPrepare 10).trans (hSource 10), (hyPrepare 11).trans (hSource 11)⟩,
    hyMem.trans haMem, fun k hk => (hyKeep k (fun i => hk _)).trans (haKeep k (fun i => hk _))⟩

/-- The final row's retained geometry and shared letters belong to the typed
pair chosen by the canonical padded component coordinate. -/
theorem LeafPreparedComponent.terminal_geometry
    {n J jStar level j r H slot span : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n J jStar level j) (hj : jStar < j) :
    let cfg := configuration tower trunc hStar
    ∀ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels),
    slot = ((u.leafLayout cfg hj).componentCoord (κ, p)).val →
    LeafPreparedComponent decoder header H J jStar (level + 1) slot span trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    let path := decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val
    let geom := prepComponentGeometryBase H J jStar (level + 1) level
    let shared := ((cfg.stage j hj).labels.path p.1).sharedPositions
    Block.HoldsList (prepComponentCandidateBase H J jStar (level + 1) level + 1) path.workspaceWords x.mem ∧
    Block.HoldsList geom (path.geometryWords jStar) x.mem ∧
    x.mem (prepComponentHeaderBase H (level + 1) + 5 * level + 1) = recordPositionMask shared ∧
    x.mem (H + 6 * level + 5) = (packedSharedCode u.letterCoord shared p.2).val := by
  dsimp only
  intro κ p hSlot hp hv
  let cfg := configuration tower trunc hStar
  let stage := certifiedStage trunc hStar hj
  let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
  let row := Fin.last level
  have hDigit : (cfg.pairCoord hj u.letterCoord p).val = componentPairDigit J jStar (level + 1) slot row := by
    change slot = (u.childComponentCoord cfg hj (κ, p)).val at hSlot
    rw [hSlot, componentPairDigit_used_last]
  obtain ⟨hPreorder, hGeometry, hHeader⟩ := (hp.ancestors.rows row (Nat.lt_succ_self _) hv).occupied u tower hj p hDigit
  have hMask := (decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).2.1
  have hShared := (canonicalComponentPair_split u tower trunc hStar hj p).2
  rw [shared_word_code_eq_digits, TwoBuild.listCode_binaryDigits_of_lt (packedSharedCode u.letterCoord _ p.2).isLt]
    at hShared
  refine ⟨hPreorder, hGeometry, ?_, ?_⟩
  · have hx := hHeader.get 1 (by change 1 < 5; decide)
    change x.mem (prepComponentHeaderBase H (level + 1) + 5 * level + 1) = path.sharedMask at hx
    exact hx.trans (hMask.trans (finset_position_mask_eq_record_position_mask _))
  · have hx := hp.ancestors.component row 5
    rw [← hDigit] at hx
    exact hx.trans hShared

set_option maxHeartbeats 2200000 in
open Classical in
/-- Append the checked direct scanner setup without regenerating its geometry,
modulus tables, terminal summaries, or decoding weight. -/
theorem direct_leaf_preparation_of_shared {n jStar level j b r W L T maxDepth base : ℕ}
    (banks : LeafPreparationBanks r) (multiplier : Fin 89 → Fin r) (native : Fin 76 → Fin r)
    (baseReg countReg : Fin r)
    (hSep : (⟨banks.fold, leafPreparationDecoderBank banks, multiplier, native, baseReg, countReg⟩ :
      DirectLeafSetupBanks r).Separate)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (common : Code Basis.standard r)
    (hn : 2 ≤ n) (hStage : (level + 1) * jStar < firstTreeStage n) (hW : 0 < W)
    (hWidth : logWidth (leafPreparationWidth jStar level) n ≤ W)
    (hDirectWidth : logWidth (directLeafProbeSetupWidth jStar level) n ≤ W)
    (hSize : answerScratchSliceCount maxDepth ≤ n) (hFit : Fits W L)
    (hSummary : base + truncationBlocks j jStar ≤ L) :
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let cfg := configuration tower trunc hStar
    let probe : DirectLeafSetupBanks r :=
      ⟨banks.fold, leafPreparationDecoderBank banks, multiplier, native, baseReg, countReg⟩
    H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    H + span ≤ base →
    J + 1 ≤ span →
    LeafOccupiedPreparation (W := W) (L := L) (T := T) (H := H) (span := span) (base := base)
      banks u tower trunc hStar hj query .direct (n :: b :: (pack W query ++ pack W db))
      (directLeafFlattenedContribution u cfg hj db query) baseReg countReg (native 75) common →
    DirectLeafPreparation (b := b) (W := W) (L := L)
      (Tprep := leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) +
        (T + directLeafProbeSetupTime j jStar level) + 3)
      (Tprobe := canonicalDirectLeafProbeTime n J jStar level)
      u cfg hj banks.fold native banks.component (leafPreparationValidityReg banks) db query
      (leafPreparationCode banks jStar level maxDepth (.seq common (directLeafProbeSetupCode probe jStar level))) := by
  dsimp only
  intro hEnd hPrepRoom hLowSummary hTable hCommon
  apply leaf_preparation_execBounded banks tower trunc hStar hj hu _ _ hn hStage hW hWidth hSize hFit
    hEnd hPrepRoom hTable
  intro i origin x hx hComp hp hv κ p hSlot
  obtain ⟨a, ha, haFrame, _, haValid, haPrefix, haSummary, haWeight⟩ := hCommon i origin x hx hComp hp hv κ p hSlot
  let cfg := configuration tower trunc hStar
  let layout := u.leafLayout cfg hj
  let o := (layout.answerCoord.symm i.modNat).1
  let s := (layout.answerCoord.symm i.modNat).2
  have he : layout.answerCoord.symm i.modNat = (o, s) := rfl
  change (let (o, s) := layout.answerCoord.symm i.modNat; _) at haWeight
  rw [he] at haWeight
  have haModuli := (haPrefix.modulus haValid).2.1
  have haWords (ν : Fin (truncationBlocks j jStar)) : a.mem (base + ν.val) =
      (leafSummaryCode ((directLeafTerminalAddress u cfg hj query κ p).2 ν)).val := by
    simpa only [directLeafTerminalAddress, onlineLeafTerminalSummaries, leafSummaryCode_val, wordOfBits]
      using haSummary.words ν
  obtain ⟨hWord, hLetter, hOffset, hCoefficient⟩ := direct_leaf_probe_setup_width_fits hu hn hj hDirectWidth
  obtain ⟨hJFit, _, hLagrange, hField, _⟩ := leaf_preparation_width_fits hn hStage hWidth
  let probe : DirectLeafSetupBanks r :=
    ⟨banks.fold, leafPreparationDecoderBank banks, multiplier, native, baseReg, countReg⟩
  obtain ⟨y, hy, hyFrame, hyBase, hySize, hyValid, hyReady⟩ := direct_leaf_probe_setup_execBounded
    probe hSep u hu hj κ p query o s haFrame hSlot haPrefix.ancestors haValid haModuli haSummary.base_eq
    haSummary.count_eq haWords haWeight hWord hLetter hOffset hCoefficient hLagrange.le hField hJFit hW hFit
    le_rfl (hPrepRoom.trans hLowSummary) hSummary
  refine ⟨y, ha.seq hy, hyFrame, hyValid, ?_⟩
  unfold DirectLeafOccupied
  change (let (o, s) := layout.answerCoord.symm i.modNat; _)
  rw [he]
  exact ⟨κ, p, _, _, _, hSlot, hyBase, hySize, hyReady, (direct_leaf_probe_time_eq hu κ _).le⟩

/-- Evidence retained while the occupied continuation installs its probe. -/
structure LeafOccupiedFrame {r n jStar level W H span : ℕ}
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    (banks : LeafPreparationBanks r) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)) (origin x : Data r) : Prop where
  fold : LeafScalarFrame (W := W) banks.fold mode input value i x
  component : x.regs banks.component = i.divNat.val
  valid : x.regs (leafPreparationValidityReg banks) = 1
  prepared : LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
    H (firstTreeStage n) jStar (level + 1) i.divNat.val span trunc hStar origin x

set_option maxHeartbeats 850000 in
open Classical in
/-- Compose the checked ancestor scalar sweep with the leaf summary and
coefficient calls supplied by the exact row provider. -/
theorem leaf_occupied_preparation_of_sweeps {r W L n jStar level j H span base summaryTime weightTime : ℕ}
    (banks : LeafPreparationBanks r) (scalarBank : Fin 89 → Fin r)
    (hScalarBank : scalarBank.Injective) (hScalarWork : ∀ k i, scalarBank k ≠ banks.work i)
    (hScalarFold : ∀ k i, scalarBank k ≠ banks.fold i) (hScalarComp : ∀ k, scalarBank k ≠ banks.component)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    (baseReg countReg weightReg : Fin r) (summarize weigh : Code Basis.standard r)
    (hW : 0 < W) (hScratch : answerLeafScratchBase mode W n jStar level ≤ H) :
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let scalarTime := canonicalAncestorScalarStageTime J jStar
    let scalar := canonicalAncestorScalarSweepCode (banks.fold 5) (leafPreparationDecoderBank banks)
      (leafPreparationHeaderBank banks) scalarBank jStar level
    let frame := LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
      banks trunc hStar
    let rows := CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span
    AncestorScalarSpace W L H J jStar (level + 1) span → J < span →
    (∀ i origin x κ (p : TabulationPair u.Alphabet (cfg.stage j hj).labels),
      frame i origin x → rows i.divNat.val x.mem →
      onlineLeafSlot i.divNat = (u.leafLayout cfg hj).componentCoord (κ, p) →
      ∃ y, ExecBounded W L summarize x y summaryTime ∧ frame i origin y ∧ rows i.divNat.val y.mem ∧
        LeafTerminalSummariesAt u cfg hj query κ p baseReg countReg base y) →
    (∀ i origin x κ (p : TabulationPair u.Alphabet (cfg.stage j hj).labels),
      frame i origin x → rows i.divNat.val x.mem →
      onlineLeafSlot i.divNat = (u.leafLayout cfg hj).componentCoord (κ, p) →
      LeafTerminalSummariesAt u cfg hj query κ p baseReg countReg base x →
      ∃ y, ExecBounded W L weigh x y weightTime ∧ frame i origin y ∧
        LeafTerminalSummariesAt u cfg hj query κ p baseReg countReg base y ∧
        (let (o, s) := (u.leafLayout cfg hj).answerCoord.symm i.modNat;
          y.regs weightReg = (u.task.decodingCoefficient u.arity_le u.diamond o κ
            (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p) s.val).val)) →
    LeafOccupiedPreparation (W := W) (L := L) (H := H) (span := span) (base := base)
      (T := (1 + level * scalarTime) + (summaryTime + weightTime))
      banks u tower trunc hStar hj query mode input value baseReg countReg weightReg
      (.seq scalar (.seq summarize weigh)) := by
  dsimp only
  intro hScalarSpace hStageRoom hSummarize hWeigh i origin x hx hComponent hp hv κ p hSlot
  have hSlotVal := (congrArg Fin.val hSlot).symm
  obtain ⟨a, ha, haRows, haPrepared, haMem, haRegs⟩ := canonical_ancestor_scalar_sweep_execBounded
    tower trunc hStar hj hu κ p hSlotVal (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
    scalarBank (banks.fold 5) hScalarBank (fun i k => hScalarWork k _) (fun i k => hScalarWork k _)
    hScalarSpace hStageRoom (fun k hk => canonical_ancestor_scalar_stage_time_le
      ((Nat.mul_le_mul_right _ (show k + 1 ≤ level + 1 by omega)).trans hScalarSpace.stage.le)) hp hv
  have haFrame := hx.frame_scratch hW (fun i _ => haRegs _ (fun k => hScalarFold k i)) (fun addr hd =>
    haMem addr (Or.inl (by omega)) (Or.inl (by omega)))
  have haState : LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
      banks trunc hStar i origin a := ⟨haFrame, (haRegs _ hScalarComp).trans hComponent,
      (haRegs _ (fun k => hScalarWork k _)).trans hv, haPrepared⟩
  obtain ⟨b, hb, hbState, hbRows, hbSummary⟩ := hSummarize i origin a κ p haState haRows hSlot
  obtain ⟨y, hy, hyState, hySummary, hyWeight⟩ := hWeigh i origin b κ p hbState hbRows hSlot hbSummary
  exact ⟨y, ha.seq (hb.seq hy), hyState.fold, hyState.component, hyState.valid, hyState.prepared, hySummary, hyWeight⟩

open TreeClient

private abbrev radixDimensionsBank : Fin 16 → Fin 18 := Fin.castAdd 2

private def leafWeightRadixStore (level : ℕ) : Code Basis.standard 18 :=
  .seq (.op (.const 17 (7 * level + 3))) <|
  .seq (.op (.bin .add 17 16 17)) <|
  .seq (.op (.store 17 5)) <|
  .seq (.op (.copy 1 4)) (.op (.copy 2 6))

private def leafWeightRadixStep (jStar level : ℕ) : Code Basis.standard 18 :=
  .seq ((messageDimensionsCode jStar level).rename radixDimensionsBank) (leafWeightRadixStore level)

/-- Compute the answer radices at their usual dimension-table offsets. Registers
0–2 carry the root stage and running dimensions. Register 16 is the table base. -/
def leafWeightRadicesCode (jStar first : ℕ) : ℕ → Code Basis.standard 18
  | 0 => .op (.copy 0 0)
  | count + 1 => .seq (leafWeightRadixStep jStar first) (leafWeightRadicesCode jStar (first + 1) count)

def leafWeightRadicesTime (J jStar first : ℕ) : ℕ → ℕ
  | 0 => 1
  | count + 1 => messageDimensionsTime J jStar first + 5 + leafWeightRadicesTime J jStar (first + 1) count

private theorem leaf_weight_radix_store_execBounded {W L J jStar first base : ℕ} {x : Data 18}
    (hJ : x.regs 0 = J) (hBase : x.regs 16 = base)
    (hNextN : x.regs 4 = targetLength J jStar (first + 1))
    (hNextR : x.regs 6 = outputCount J jStar (first + 1))
    (hRadix : x.regs 5 = answerWeightCount J jStar first)
    (hFit : Fits W (base + (7 * first + 3))) (hBound : base + (7 * first + 3) < L) :
    ∃ y, ExecBounded W L (leafWeightRadixStore first) x y 5 ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar (first + 1) ∧
      y.regs 2 = outputCount J jStar (first + 1) ∧ y.regs 16 = base ∧
      y.mem = Function.update x.mem (base + (7 * first + 3)) (answerWeightCount J jStar first) := by
  let a := x.set 17 (7 * first + 3)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 17 (7 * first + 3))) x a 1 :=
    ExecBounded.const (hFit.of_le (Nat.le_add_left ..))
  let b := a.set 17 (base + (7 * first + 3))
  have hVal : BinOp.add.eval (a.regs 16) (a.regs 17) = base + (7 * first + 3) := by
    simp [a, Data.set, hBase, BinOp.eval]
  have hb : ExecBounded W L (.op (.bin .add 17 16 17)) a b 1 := by
    simpa only [b, hVal] using (ExecBounded.bin (w := W) (L := L) (x := a) (d := 17) (i := 16)
      (j := 17) (f := .add) (hVal.symm ▸ hFit))
  have hAddress : b.regs 17 = base + (7 * first + 3) := Data.set_regs_self ..
  have hWord : b.regs 5 = answerWeightCount J jStar first := by simp [b, a, Data.set, hRadix]
  let c := b.write (base + (7 * first + 3)) (answerWeightCount J jStar first)
  have hc : ExecBounded (B := Basis.standard) W L (.op (.store 17 5)) b c 1 := by
    have h := ExecBounded.store (B := Basis.standard) (w := W) (x := b) (a := 17) (s := 5)
      (hAddress.symm ▸ hBound)
    rw [hAddress, hWord] at h
    exact h
  let d := c.set 1 (c.regs 4)
  let y := d.set 2 (d.regs 6)
  have hd : ExecBounded (B := Basis.standard) W L (.op (.copy 1 4)) c d 1 := ExecBounded.copy
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 2 6)) d y 1 := ExecBounded.copy
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq hy))), ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [y, d, c, b, a, Data.set, Data.write, hJ, hBase, hNextN, hNextR]

private theorem leaf_weight_radix_step_execBounded {W L J jStar first base : ℕ} {x : Data 18}
    (hStage : first * jStar ≤ J) (hJ : x.regs 0 = J)
    (hN : x.regs 1 = targetLength J jStar first) (hR : x.regs 2 = outputCount J jStar first)
    (hBase : x.regs 16 = base) (hSizes : MessageDimensionsFit W J jStar first)
    (hFit : Fits W (base + (7 * first + 3))) (hBound : base + (7 * first + 3) < L) :
    ∃ y, ExecBounded W L (leafWeightRadixStep jStar first) x y (messageDimensionsTime J jStar first + 5) ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar (first + 1) ∧
      y.regs 2 = outputCount J jStar (first + 1) ∧ y.regs 16 = base ∧
      y.mem = Function.update x.mem (base + (7 * first + 3)) (answerWeightCount J jStar first) := by
  have hDimensions : ∃ y, ExecBounded W L (messageDimensionsCode jStar first)
      (x.comap radixDimensionsBank) y (messageDimensionsTime J jStar first) ∧
      y.regs 0 = J ∧ y.regs 4 = targetLength J jStar (first + 1) ∧
      y.regs 5 = answerWeightCount J jStar first ∧ y.regs 6 = outputCount J jStar (first + 1) ∧
      y.mem = x.mem := by
    obtain ⟨y, hy, hyJ, _, _, hyN, hyRadix, hyR, _, _, hyMem⟩ :=
      messageDimensionsCode_execWithin (x := x.comap radixDimensionsBank) hStage hJ hN hR hSizes
    exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold messageDimensionsCode; repeat' constructor) hy,
      hyJ, hyN, hyRadix, hyR, hyMem⟩
  obtain ⟨a, ha, ⟨haJ, haN, haRadix, haR, haMem⟩, haRegs⟩ := execBounded_rename_post
    (Fin.castAdd_injective 16 2) hDimensions
  have haBase : a.regs 16 = base := (haRegs 16 (fun i he => by
    have hv : i.val = 16 := congrArg Fin.val he
    have := i.isLt
    omega)).trans hBase
  obtain ⟨y, hy, hyJ, hyN, hyR, hyBase, hyMem⟩ :=
    leaf_weight_radix_store_execBounded haJ haBase haN haR haRadix hFit hBound
  change a.mem = x.mem at haMem
  exact ⟨y, ha.seq hy, hyJ, hyN, hyR, hyBase, hyMem.trans (by rw [haMem])⟩

/-- Produce the exact colex divisors used by the answer-coordinate splitter. -/
theorem leaf_weight_radices_execBounded {W L J jStar first count base : ℕ} {x : Data 18}
    (hStage : (first + count) * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar first)
    (hR : x.regs 2 = outputCount J jStar first) (hBase : x.regs 16 = base)
    (hSizes : ∀ i, first ≤ i → i < first + count → MessageDimensionsFit W J jStar i)
    (hFit : Fits W (base + 7 * (first + count))) (hBelow : base + 7 * (first + count) ≤ L) :
    ∃ y, ExecBounded W L (leafWeightRadicesCode jStar first count) x y (leafWeightRadicesTime J jStar first count) ∧
      y.regs 16 = base ∧
      (∀ i, first ≤ i → i < first + count → y.mem (base + (7 * i + 3)) = answerWeightCount J jStar i) ∧
      FrameWords x y (base + 7 * first) (7 * count) := by
  induction count generalizing first x with
  | zero =>
    have hIdle : ExecBounded (B := Basis.standard) W L (.op (.copy 0 0)) x x 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 0) (s := 0))
    exact ⟨x, hIdle, hBase, fun _ hlo hhi => (by omega : False).elim, fun _ _ => rfl⟩
  | succ count ih =>
    obtain ⟨a, ha, haJ, haN, haR, haBase, haMem⟩ :=
      leaf_weight_radix_step_execBounded (L := L) ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hStage)
        hJ hN hR hBase (hSizes first le_rfl (by omega)) (hFit.of_le (by omega)) (by omega)
    have hNext : first + count.succ = first + 1 + count := by omega
    obtain ⟨y, hy, hyBase, hyRadices, hyMem⟩ := ih
      (hNext ▸ hStage) haJ haN haR haBase (fun i hlo hhi => hSizes i (by omega) (hNext.symm ▸ hhi))
      (hNext ▸ hFit) (hNext ▸ hBelow)
    refine ⟨y, ha.seq hy, hyBase, ?_, ?_⟩
    · intro i hlo hhi
      rcases hlo.eq_or_lt with rfl | hlo
      · exact (hyMem _ (Or.inl (by omega))).trans (by rw [haMem, Function.update_self])
      · exact hyRadices i hlo (hNext ▸ hhi)
    · intro addr hOutside
      exact (hyMem addr (by rcases hOutside with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))).trans
        (by rw [haMem, Function.update_of_ne (by rcases hOutside with h | h <;> omega)])

private abbrev weightRadixBank : Fin 18 → Fin 23 := Fin.castAdd 5
private abbrev weightDigitBank : Fin 6 → Fin 23 := ![18, 16, 19, 20, 21, 22]

private def leafWeightRootCode : Code Basis.standard 23 :=
  .seq (.op (.const 2 1)) <|
  .seq (.op (.bin .add 17 0 2)) <|
  .seq (.op (.bin .shiftLeft 1 2 17)) (.op (.bin .sub 1 1 2))

/-- Build the divisors and decode the flattened answer's monomial ordinals.
Registers 0, 16, 18 and 19 supply the stage, table base, answer ordinal, and
destination for the stage-ordered digits. -/
def leafWeightDigitsCode (jStar count : ℕ) : Code Basis.standard 23 :=
  .seq leafWeightRootCode <|
    .seq ((leafWeightRadicesCode jStar 0 count).rename weightRadixBank)
      ((answerCoordinateDecodeCode count).rename weightDigitBank)

private theorem leaf_weight_root_execBounded {W L J : ℕ} {x : Data 23}
    (hJ : x.regs 0 = J) (hFit : Fits W (2 ^ (J + 1))) :
    ∃ y, ExecBounded W L leafWeightRootCode x y 4 ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J 0 0 ∧ y.regs 2 = 1 ∧ y.mem = x.mem ∧
      ∀ i : Fin 23, 2 < i.val → i ≠ 17 → y.regs i = x.regs i := by
  have hOne := hFit.of_le (Nat.one_le_two_pow (n := J + 1))
  have hStage := hFit.of_le (show J + 1 ≤ 2 ^ (J + 1) from Nat.lt_two_pow_self.le)
  have hShift : Fits W (1 <<< (J + 1)) := by simpa only [Nat.shiftLeft_eq, one_mul] using hFit
  have hWidth := hFit.of_le (Nat.sub_le (2 ^ (J + 1)) 1)
  have h : ∃ y, Exec W leafWeightRootCode x y 4 ∧
      y.regs 0 = J ∧ y.regs 1 = lagrangeWidth J ∧ y.regs 2 = 1 ∧ y.mem = x.mem ∧
      ∀ i : Fin 23, 2 < i.val → i ≠ 17 → y.regs i = x.regs i := by
    unfold leafWeightRootCode
    wram_exec (disch := assumption) [hJ, hOne, hStage, hShift, hWidth, Nat.shiftLeft_eq, one_mul]
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · wram_simp [hJ]
    · wram_simp [lagrangeWidth, Nat.shiftLeft_eq, one_mul]
    · wram_simp []
    · intro i hi hne
      have hi₁ : i ≠ 1 := fun he => by have hn := congrArg Fin.val he; omega
      have hi₂ : i ≠ 2 := fun he => by have hn := congrArg Fin.val he; omega
      wram_simp [hi₁, hi₂, hne]
  obtain ⟨y, hy, hPost⟩ := h
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by unfold leafWeightRootCode; repeat' constructor) hy.within, hPost⟩

/-- The existing mixed-radix decoder now receives the exact running dimensions,
and writes only the staged divisor block and the stage-ordered digits. -/
theorem leaf_weight_digits_execBounded {W L J jStar count table digits answer : ℕ} {x : Data 23}
    (hStage : count * jStar ≤ J) (hJ : x.regs 0 = J) (hTable : x.regs 16 = table)
    (hAnswer : x.regs 18 = answer) (hDigits : x.regs 19 = digits)
    (hFits : ∀ i < count, MessageDimensionsFit W J jStar i)
    (hRoot : Fits W (2 ^ (J + 1))) (hAnswerFit : Fits W answer) (hAnswerBound : answer < outputCount J jStar count)
    (hTableFit : Fits W (table + 7 * count)) (hTableBound : table + 7 * count ≤ L)
    (hDigitFit : Fits W (digits + count)) (hDigitBound : digits + count ≤ L)
    (hSep : DisjointWords table (7 * count) digits count) :
    ∃ y, ExecBounded W L (leafWeightDigitsCode jStar count) x y
        (4 + (leafWeightRadicesTime J jStar 0 count + (8 * count + 1))) ∧
      y.regs 19 = digits ∧
      Block.HoldsList digits (List.ofFn (answerMonomialDigit J jStar count answer)) y.mem ∧
      ∀ a, OutsideWords table (7 * count) a → OutsideWords digits count a → y.mem a = x.mem a := by
  obtain ⟨a, ha, haJ, haN, haR, haMem, haRegs⟩ := leaf_weight_root_execBounded (L := L) hJ hRoot
  have haT : a.regs 16 = table := (haRegs 16 (by decide) (by decide)).trans hTable
  have hStage' : (0 + count) * jStar ≤ J := by simpa only [Nat.zero_add] using hStage
  have hTableFit' : Fits W (table + 7 * (0 + count)) := by simpa only [Nat.zero_add] using hTableFit
  obtain ⟨b, hb, ⟨hbT, hbRadix, hbMem⟩, hbRegs⟩ := execBounded_rename_post (Fin.castAdd_injective 18 5)
    (leaf_weight_radices_execBounded (x := a.comap weightRadixBank) hStage' haJ haN haR haT
      (fun i _ hi => hFits i (by simpa only [Nat.zero_add] using hi)) hTableFit'
      (by simpa only [Nat.zero_add] using hTableBound))
  have hbRadices i (hi : i < count) : b.mem (table + (7 * i + 3)) = answerWeightCount J jStar i :=
    hbRadix i (Nat.zero_le _) (by simpa only [Nat.zero_add] using hi)
  have hKeep (i : Fin 23) (hi : 18 ≤ i.val) : b.regs i = x.regs i := by
    refine (hbRegs i ?_).trans (haRegs i (by omega) ?_)
    · intro k e
      have hv : k.val = i.val := congrArg Fin.val e
      have := k.isLt
      omega
    · intro e
      have hv := congrArg Fin.val e
      change i.val = 17 at hv
      omega
  have hbAnswer : (b.comap weightDigitBank).regs 0 = answer := (hKeep 18 (by decide)).trans hAnswer
  have hbDigits : (b.comap weightDigitBank).regs 2 = digits := (hKeep 19 (by decide)).trans hDigits
  obtain ⟨y, hy, ⟨_, _, hyDigits, hyWords, hyMem⟩, _⟩ :=
    execBounded_rename_post (show weightDigitBank.Injective by decide)
      (answer_coordinate_decode_execBounded (x := b.comap weightDigitBank) hbAnswer hbT hbDigits
        hAnswerBound hAnswerFit hTableFit hDigitFit hTableBound hDigitBound hSep hbRadices)
  refine ⟨y, ha.seq (hb.seq hy), hyDigits, ?_, ?_⟩
  · intro i
    have hi : i.val < count := by simpa only [List.length_ofFn] using i.isLt
    change y.mem (digits + i.val) = (List.ofFn (answerMonomialDigit J jStar count answer))[i.val]
    rw [List.getElem_ofFn]
    exact hyWords ⟨i.val, hi⟩
  · intro addr hTable' hDigit'
    exact (hyMem addr hDigit').trans ((hbMem addr (by simpa only [Nat.mul_zero, Nat.add_zero] using hTable')).trans
      (congrFun haMem addr))

private def leafSharedCompletionInit (m : ℕ) : Code Basis.standard 27 :=
  .seq (.op (.const 1 0)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 4 m)) (.op (.const 5 0))

/-- Complete only the shared positions of an occupied component. Inputs 0, 3,
6 and 7 supply the pair scratch, parent width, shared mask and compact word. -/
def leafSharedCompletionCode (m : ℕ) : Code Basis.standard 27 :=
  .seq (leafSharedCompletionInit m) terminalCompletionCode

theorem leaf_shared_completion_execBounded {Alphabet : Type} {W L base width m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) (shared : Finset (Fin width)) (letters : shared → Alphabet)
    {x : Data 27} (hW : 0 < W) (hBase : x.regs 0 = base) (hWidth : x.regs 3 = width)
    (hMask : x.regs 6 = recordPositionMask shared)
    (hShared : x.regs 7 = (packedSharedCode letter shared letters).val)
    (hFit : Fits W (base + 2 * width)) (hBelow : base + 2 * width ≤ L)
    (hMaskFit : Fits W (recordPositionMask shared)) (hDigitFit : Fits W (2 ^ m))
    (hWord : m * width ≤ W) :
    ∃ y, ExecBounded W L (leafSharedCompletionCode m) x y
        (4 + (regionAssignmentsTime 0 width + 10 * width + 8)) ∧
      y.regs 21 = (recordCode letter (sharedCompletionRecord letter shared letters)).val ∧
      FrameWords x y base (2 * width) := by
  have hSharedFit : Fits W (packedSharedCode letter shared letters).val :=
    (packedSharedCode letter shared letters).isLt.trans_le
      (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (by simpa using shared.card_le_univ)).trans hWord))
  have hM := hDigitFit.of_le (show m ≤ 2 ^ m from Nat.lt_two_pow_self.le)
  have hInit : ∃ y, Exec W (leafSharedCompletionInit m) x y 4 ∧ y.mem = x.mem ∧
      RegionAssignmentsCall W base 0 0 width m 0 (recordPositionMask shared)
        (packedSharedCode letter shared letters).val (fun _ => 0) (y.comap (Fin.castAdd 9)) := by
    unfold leafSharedCompletionInit
    wram_exec [hM]
    refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hMaskFit, hSharedFit, hDigitFit, ?_, ?_⟩⟩
    · wram_simp [Data.comap_regs, show Fin.castAdd 9 (0 : Fin 18) = 0 by decide, hBase]
    · rfl
    · rfl
    · wram_simp [Data.comap_regs, show Fin.castAdd 9 (3 : Fin 18) = 3 by decide, hWidth]
    · rfl
    · rfl
    · wram_simp [Data.comap_regs, show Fin.castAdd 9 (6 : Fin 18) = 6 by decide, hMask]
    · wram_simp [Data.comap_regs, show Fin.castAdd 9 (7 : Fin 18) = 7 by decide, hShared]
    · exact fun _ hi => (Nat.not_lt_zero _ hi).elim
    · exact fits_zero _
    · simpa only [Nat.zero_add] using hFit
    · exact fits_zero _
    · simpa only [Nat.zero_le, max_eq_right] using hWord
    · exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  obtain ⟨a, ha, haMem, haReady⟩ := hInit
  have haBounded : ExecBounded W L (leafSharedCompletionInit m) x a 4 :=
    ExecBounded.of_execWithin_regOnly (by unfold leafSharedCompletionInit; repeat' constructor) ha.within
  obtain ⟨y, hy, hyWord, _, hyMem⟩ :=
    shared_completion_execBounded letter shared letters hW (Nat.zero_le _) hBelow haReady
  exact ⟨y, haBounded.seq hy, hyWord, fun k hk => (hyMem k hk).trans (congrFun haMem k)⟩

/-- Every decoded colex digit indexes the corresponding answer dictionary. -/
theorem answer_monomial_digit_lt {J jStar count answer : ℕ}
    (hAnswer : answer < outputCount J jStar count) (i : Fin count) :
    answerMonomialDigit J jStar count answer i < answerWeightCount J jStar i.val := by
  induction count generalizing answer with
  | zero => exact i.elim0
  | succ count ih =>
    let radix := answerWeightCount J jStar count
    have hMul : outputCount J jStar (count + 1) = outputCount J jStar count * radix := rfl
    have hRadix : 0 < radix := by
      by_contra! h
      have hz : radix = 0 := by omega
      rw [hMul, hz, Nat.mul_zero] at hAnswer
      omega
    induction i using Fin.lastCases with
    | last => simpa only [answerMonomialDigit, Fin.lastCases_last, Fin.val_last] using Nat.mod_lt answer hRadix
    | cast i =>
      have hPrefix : answer / radix < outputCount J jStar count := by
        rw [Nat.div_lt_iff_lt_mul hRadix, ← hMul]
        exact hAnswer
      simpa only [answerMonomialDigit, Fin.lastCases_castSucc, Fin.val_castSucc, radix] using ih hPrefix i

/-- Framing the scalar slice retains every ancestor scalar seen by the provider. -/
theorem CanonicalAncestorScalarRowsAt.frame_slice
    {n J jStar level H span slot : ℕ} {tower : Legacy.Statements.lem_tower}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {before after : ℕ → ℕ}
    (h : CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span slot before)
    (hRoom : level * truncationBlocks J jStar ≤ span)
    (hMem : ∀ a, H + 2 * span ≤ a → a < H + 3 * span → after a = before a) :
    CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span slot after := by
  intro i j v hj p hp ν
  have hStage : j ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
  have hCount : truncationBlocks j jStar ≤ truncationBlocks J jStar :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hStage _)
  have hNext := (Nat.mul_le_mul_right (truncationBlocks J jStar) (Nat.succ_le_of_lt i.isLt)).trans hRoom
  rw [Nat.succ_mul] at hNext
  exact (hMem _ (by omega) (by have := ν.isLt.trans_le hCount; omega)).trans (h i v hj p hp ν)

set_option maxHeartbeats 650000 in
open Classical in
/-- The decoding sweep consumes the ordered colex digits and exact stage rows.
Its protected frame keeps the prefix and the already packed summary words. -/
theorem leaf_weight_preserving_summaries_execBounded
    {r W L n jStar j level H span T left right initialFrontier rowBudget limit summaryBase : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n (firstTreeStage n) jStar level j}
    (hu : CanonicalTaskAncestry cfg u) (hj : jStar < j)
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {origin x : Data r}
    (banks : LeafPreparationBanks r)
    (hx : LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
      banks trunc hStar i origin x)
    (baseReg countReg : Fin r) (hSummary : LeafTerminalSummariesAt u cfg hj query κ p baseReg countReg summaryBase x)
    (loop : Fin 11 → Fin r) (gather : Fin 7 → Fin r) (digits result : Fin r)
    (hLoop : loop.Injective) (hGather : gather.Injective) (emit : Code Basis.standard r)
    (keep : Fin r → Prop) (hLoopKeep : ∀ j, ¬keep (loop j)) (hGatherKeep : ∀ j, ¬keep (gather j))
    (hResultKeep : ¬keep result) (hFoldKeep : ∀ j, keep (banks.fold j)) (hDigitsKeep : keep digits)
    (hPrefixKeep : ∀ j, keep (banks.work j)) (hComponentKeep : keep banks.component)
    (hBaseKeep : keep baseReg) (hCountKeep : keep countReg)
    {rowLength : Fin (level + 1) → ℕ}
    (ordinal : (j : Fin (level + 1)) → Fin (rowLength j)) (coefficients : (j : Fin (level + 1)) → Bits (rowLength j))
    (hDigits : ∀ k, (ordinal k).val = answerMonomialDigit (firstTreeStage n) jStar (level + 1) i.modNat.val k)
    (hOrdinals : Block.HoldsList right (List.ofFn
      (answerMonomialDigit (firstTreeStage n) jStar (level + 1) i.modNat.val)) x.mem)
    (hCallback : TerminalQuerySizedRowCallbackFramed (W := W) (L := L) (d := level + 1) (μ := 1)
      loop emit T left initialFrontier rowBudget keep
      (fun addr => summaryBase ≤ addr ∧ addr < summaryBase + truncationBlocks j jStar) x
      (rowLength := fun j _ => rowLength j) (fun j _ => coefficients j))
    (hW : 0 < W) (hCount : x.regs (loop 0) = level + 1) (hOne : x.regs (loop 1) = 1)
    (hBase : x.regs (loop 2) = left) (hFrontier : x.regs (loop 3) = initialFrontier)
    (hRight : x.regs digits = right) (hReadOnly : right + (level + 1) ≤ left)
    (hDisjoint : left + (level + 1) ≤ initialFrontier)
    (hSpace : initialFrontier + (level + 1) * rowBudget ≤ limit) (hFit : Fits W limit) (hLimit : limit ≤ L)
    (hFoldBefore : answerLeafScratchBase mode W n jStar level ≤ left)
    (hBefore : H + 2 * span ≤ left) (hSummaryAfter : limit ≤ summaryBase)
    (hWork : prepComponentWorkspaceEnd H (firstTreeStage n) jStar (level + 1) ≤ H + span)
    (hTable : firstTreeStage n + 1 ≤ span) :
    let (o, s) := (u.leafLayout cfg hj).answerCoord.symm i.modNat
    List.ofFn (fun k => coefficients k (ordinal k)) = canonicalLeafDecodingWeights u hj o κ p s.val →
    ∃ y, ExecBounded W L (canonicalDecodingWeightPreparationCode level loop gather digits result emit) x y
        (canonicalDecodingWeightPreparationCost level T) ∧
      LeafOccupiedFrame (W := W) (H := H) (span := span) (mode := mode) (input := input) (value := value)
        banks trunc hStar i origin y ∧
      LeafTerminalSummariesAt u cfg hj query κ p baseReg countReg summaryBase y ∧
      y.regs result = (u.task.decodingCoefficient u.arity_le u.diamond o κ
        (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p) s.val).val := by
  let layout := u.leafLayout cfg hj
  let o := (layout.answerCoord.symm i.modNat).1
  let s := (layout.answerCoord.symm i.modNat).2
  have hPair : layout.answerCoord.symm i.modNat = (o, s) := rfl
  change (let (o, s) := layout.answerCoord.symm i.modNat; _)
  rw [hPair]
  intro hWeights
  have hOrdinals' : Block.HoldsList right (List.ofFn fun k => (ordinal k).val) x.mem := by
    simpa only [hDigits] using hOrdinals
  obtain ⟨y, hy, hyWeight, hyFrame, hyMem, hyKeep⟩ := canonical_decoding_weight_preparation_execBounded
    hu hj o κ p s.val hx.fold loop gather digits result hLoop hGather emit keep hLoopKeep hGatherKeep hResultKeep
    hFoldKeep hDigitsKeep ordinal coefficients hWeights hCallback hW hCount hOne hBase hFrontier hRight hOrdinals'
    hReadOnly hDisjoint hSpace hFit hLimit hFoldBefore hSummaryAfter
  have hyPrepared := hx.prepared.frame_slices hWork hTable (fun k => hyKeep _ (hPrefixKeep _))
    (fun k => hyKeep _ (hPrefixKeep _)) (fun addr haddr => hyMem addr (Or.inl (haddr.trans_le hBefore)))
  exact ⟨y, hy, ⟨hyFrame, (hyKeep _ hComponentKeep).trans hx.component,
    (hyKeep _ (hPrefixKeep _)).trans hx.valid, hyPrepared⟩,
    hSummary.frame (hyKeep _ hBaseKeep) (hyKeep _ hCountKeep) (fun addr hlo hhi => hyMem addr (Or.inr ⟨hlo, hhi⟩)),
    hyWeight⟩

end DesignPIR.Lib.TreeServers
