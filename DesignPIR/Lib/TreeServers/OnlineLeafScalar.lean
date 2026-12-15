import DesignPIR.Lib.TreeMain.CanonicalLeaf
import DesignPIR.Lib.TreeServers.AnswerInputBlocks
import DesignPIR.Lib.TreeServers.FrozenTerminalQuerySummaries
import DesignPIR.Lib.TreeServers.LeafScalarProbe

/-! Read the stored probe and weight it at an occupied online leaf component. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeMain TwoServers Classical

set_option autoImplicit false

/-- The summary tuple at the frozen address of an occupied leaf component. -/
noncomputable def onlineLeafTerminalSummaries {n J jStar level j : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) :
    Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card u.Alphabet)) :=
  (tabulationReadAddress (u.summaries cfg h)
    (u.task.maskedTable u.arity_le u.diamond (lagrangeQueryDictionary j) κ
      (fun s => query ((u.leafLayout cfg h).queryCoord s))) p).2

/-- The occupied branch receives the exact summary words and decoding coefficient
from the common leaf preparation. -/
structure OnlineLeafProbeReady {n J jStar level j : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (W L : ℕ) (x : Data 18)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) : Prop where
  slot : x.regs 1 = ((u.leafLayout cfg h).componentCoord (κ, p)).val
  region_size : x.regs 2 = 2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card u.Alphabet))
  weight : x.regs 10 = (u.task.decodingCoefficient u.arity_le u.diamond o κ
    (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s.val).val
  summary_count : x.regs 12 = truncationBlocks j jStar
  summary_width : x.regs 13 = summaryLength jStar (Fintype.card u.Alphabet)
  summary_fit : Fits W (x.regs 11 + truncationBlocks j jStar)
  summary_below : x.regs 11 + truncationBlocks j jStar ≤ L
  offset_fit : Fits W (summaryLength jStar (Fintype.card u.Alphabet) * truncationBlocks j jStar)
  offset_width : summaryLength jStar (Fintype.card u.Alphabet) * truncationBlocks j jStar ≤ W
  summary_mem : ∀ ν : Fin (truncationBlocks j jStar), x.mem (x.regs 11 + ν.val) =
    (leafSummaryCode (onlineLeafTerminalSummaries u cfg h query κ p ν)).val

/-- The terminal summary writer's result is the input the occupied reader expects. -/
theorem online_leaf_terminal_summaries_eq {n J jStar level j : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (query : Bits (targetLength J jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) :
    terminalQuerySummary query
      (frozenTerminalQueryCoefficientRows u.task u.arity_le u.diamond
        (u.summaries cfg h) κ p (u.leafLayout cfg h).queryCoord) =
      onlineLeafTerminalSummaries u cfg h query κ p :=
  frozen_terminal_query_summary_eq u.task u.arity_le u.diamond
    (u.summaries cfg h) κ p (u.leafLayout cfg h).queryCoord query

/-- The occupied online probe and its final copy into the fold's contribution register. -/
def onlineLeafScalarProbeCode {r : ℕ} (bank : Fin 64 → Fin r)
    (native : Fin 18 → Fin r) : Code Basis.standard r :=
  bankedLeafScalarProbeCode bank native 4 packedOnlineProbeCode

private theorem online_leaf_stored_length {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j) :
    (u.leaf cfg h).storedLength = 2 ^ storageBits (firstTreeStage n) jStar level :=
  (u.leaf_storage cfg h).trans (stored_length_eq_two_pow ..)

/-- Read and weight one bit from the actual packed stored-server input. The native
bank and final copy preserve the input, partial answer and split coordinate. -/
theorem online_leaf_scalar_probe_execBounded {n jStar level j W L r b : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (stored : Bits (u.leaf cfg h).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    {bank : Fin 64 → Fin r} {native : Fin 18 → Fin r} (hBank : bank.Injective)
    (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    {value : ℕ → Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hx : LeafScalarFrame (W := W) bank .online (n :: b :: (pack W query ++ pack W stored)) value i x)
    (hReady : OnlineLeafProbeReady u cfg h W L (x.comap native) query κ p o s)
    (hW : 0 < W) (hBase : x.regs (native 0) = x.regs (bank 28))
    (hStoredFit : Fits W (2 ^ storageBits (firstTreeStage n) jStar level))
    (hFit : Fits W (answerLeafHeader .online W n jStar level))
    (hBelow : answerLeafHeader .online W n jStar level ≤ L) :
    ∃ y, ExecBounded W L (onlineLeafScalarProbeCode bank native) x y (8 * truncationBlocks j jStar + 17) ∧
      LeafScalarFrame (W := W) bank .online (n :: b :: (pack W query ++ pack W stored)) value i y ∧
      y.regs (bank 4) = (componentContribution u.task u.arity_le u.diamond (cfg.stage j h)
        (u.leafLayout cfg h) (onlineLeafProbe u.task u.arity_le u.diamond (cfg.stage j h)
          (u.summaries cfg h) (u.leafLayout cfg h) stored query)
        ((u.leafLayout cfg h).componentCoord (κ, p)) ((u.leafLayout cfg h).answerCoord (o, s))).val ∧
      y.mem = x.mem := by
  have hStorage := online_leaf_stored_length u cfg h
  have hStoredFit' : Fits W (u.leaf cfg h).storedLength := by rwa [hStorage]
  have hInput := hx.input_frame.holds_packed_inputs (L := L) (show ServerSetupMode.online ≠ .prep by simp)
    hW (query := query) (payload := stored) rfl hStorage hFit hBelow
  have hAddr := hInput.payload_fit
  have hAddrBelow := hInput.payload_below
  rw [length_pack hW] at hAddr hAddrBelow
  have hProbe := packed_online_probe_exec_leaf (x := x.comap native) (u.leafLayout cfg h) (κ, p)
    (onlineLeafTerminalSummaries u cfg h query κ p) stored
    (u.task.decodingCoefficient u.arity_le u.diamond o κ
      (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s.val)
    hW hBase hReady.slot hReady.region_size hReady.weight rfl hReady.summary_count hReady.summary_width
    hStoredFit' hAddr hAddrBelow hReady.summary_fit hReady.summary_below
    hReady.offset_fit hReady.offset_width hInput.payload_holds hReady.summary_mem
  obtain ⟨y, hy, hyFrame, hyBit, hyMem⟩ :=
    banked_leaf_scalar_probe_execBounded hBank hNative hSep hx hProbe
  refine ⟨y, hy, hyFrame, ?_, hyMem⟩
  rw [component_contribution_apply]
  simpa only [onlineLeafProbe, leafReadAddress, onlineLeafTerminalSummaries, tabulationReadAddress] using hyBit

/-- Cast the padded component index to the length used by the leaf's typed layout. -/
abbrev onlineLeafSlot {n jStar level : ℕ} (slot : Fin (answerLeafComponents n jStar level)) :
    Fin (depirLevelBounds (firstTreeStage n) jStar (level + 1)).componentCount :=
  Fin.cast (component_count_eq_two_pow ..).symm slot

/-- The weighted online contribution at each padded component and answer coordinate. -/
noncomputable def onlineLeafComponentContribution {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (stored : Bits (u.leaf cfg h).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (slot : Fin (answerLeafComponents n jStar level)) : Bits (answerLeafLength n jStar level) :=
  componentContribution u.task u.arity_le u.diamond (cfg.stage j h) (u.leafLayout cfg h)
    (onlineLeafProbe u.task u.arity_le u.diamond (cfg.stage j h) (u.summaries cfg h)
      (u.leafLayout cfg h) stored query) (onlineLeafSlot slot)

/-- Enumerate the padded component slots and their answer coordinates. -/
noncomputable def onlineLeafFlattenedContribution {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (stored : Bits (u.leaf cfg h).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) :
    ℕ → Contribution (answerLeafLength n jStar level) :=
  flattenedLeafContribution (output_count_pos ..) (onlineLeafComponentContribution u cfg h stored query)

/-- On an occupied slot, the decoded component and native arguments are exact. -/
def OnlineLeafOccupied {n jStar level j W L r : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)) (x : Data r) : Prop :=
  let layout := u.leafLayout cfg h
  let (o, s) := layout.answerCoord.symm i.modNat
  ∃ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels),
    onlineLeafSlot i.divNat = layout.componentCoord (κ, p) ∧
    x.regs (native 0) = x.regs (bank 28) ∧
    OnlineLeafProbeReady u cfg h W L (x.comap native) query κ p o s

/-- Common leaf preparation leaves the packed input and partial answer intact,
and distinguishes an occupied component from an unused padded slot. -/
def OnlineLeafPreparation {n jStar level j b W L Tprep r : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r) (component valid : Fin r)
    (stored : Bits (u.leaf cfg h).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) (prepare : Code Basis.standard r) : Prop :=
  let value := onlineLeafFlattenedContribution u cfg h stored query
  let input := n :: b :: (pack W query ++ pack W stored)
  ∀ i x, LeafScalarFrame (W := W) bank .online input value i x →
    x.regs component = i.divNat.val →
    ∃ y, ExecBounded W L prepare x y Tprep ∧ LeafScalarFrame (W := W) bank .online input value i y ∧
      (y.regs valid = 1 → OnlineLeafOccupied (W := W) (L := L) u cfg h bank native query i y) ∧
      (y.regs valid ≠ 1 → onlineLeafSlot i.divNat ∉ Set.range (u.leafLayout cfg h).componentCoord)

set_option maxHeartbeats 1200000 in
/-- The online callback reads occupied slots and contributes zero at unused padding. -/
theorem online_leaf_callback_of_preparation {n jStar level j b W L Tprep r : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r) (component valid : Fin r)
    (hBank : bank.Injective) (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    (hComponent : ∀ k, bank k ≠ component)
    (stored : Bits (u.leaf cfg h).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (prepare : Code Basis.standard r)
    (hW : 0 < W) (hStoredFit : Fits W (2 ^ storageBits (firstTreeStage n) jStar level))
    (hFit : Fits W (answerLeafHeader .online W n jStar level))
    (hBelow : answerLeafHeader .online W n jStar level ≤ L)
    (hCount : Fits W (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hPrepare : OnlineLeafPreparation (b := b) (W := W) (L := L) (Tprep := Tprep)
      u cfg h bank native component valid stored query prepare) :
    AnswerLeafCallbackInBank bank .online W L n jStar level
      (Tprep + (8 * truncationBlocks j jStar + 17) + 5)
      (n :: b :: (pack W query ++ pack W stored)) (onlineLeafFlattenedContribution u cfg h stored query)
      (leafScalarCode bank component valid prepare (onlineLeafScalarProbeCode bank native)) := by
  let f := onlineLeafComponentContribution u cfg h stored query
  apply leaf_scalar_callback_of_prepared bank hBank component valid hComponent .online _ (output_count_pos ..)
    f prepare _ (OnlineLeafOccupied (W := W) (L := L) u cfg h bank native query) hCount
  · intro i x hx hSlot
    obtain ⟨y, hy, hyFrame, hyUsed, hyPadding⟩ := hPrepare i x hx hSlot
    refine ⟨y, hy, hyFrame, hyUsed, fun hUnused => ?_⟩
    change onlineLeafComponentContribution u cfg h stored query i.divNat i.modNat = 0
    unfold onlineLeafComponentContribution componentContribution
    rw [dite_eq_right (hyPadding hUnused)]
  · intro i x hx hOccupied
    let layout := u.leafLayout cfg h
    let o := (layout.answerCoord.symm i.modNat).1
    let s := (layout.answerCoord.symm i.modNat).2
    have ho : layout.answerCoord.symm i.modNat = (o, s) := rfl
    have hCoord : layout.answerCoord (o, s) = i.modNat :=
      (congrArg layout.answerCoord ho).symm.trans (layout.answerCoord.apply_symm_apply i.modNat)
    unfold OnlineLeafOccupied at hOccupied
    change (let (o, s) := layout.answerCoord.symm i.modNat; _) at hOccupied
    rw [ho] at hOccupied
    obtain ⟨κ, p, hSlot, hBase, hReady⟩ := hOccupied
    obtain ⟨y, hy, hyFrame, hyBit, _⟩ := online_leaf_scalar_probe_execBounded u cfg h stored query
      κ p o s hBank hNative hSep hx hReady hW hBase hStoredFit hFit hBelow
    refine ⟨y, hy, hyFrame, ?_⟩
    change y.regs (bank 4) = (onlineLeafComponentContribution u cfg h stored query i.divNat i.modNat).val
    unfold onlineLeafComponentContribution
    rw [hSlot, ← hCoord]
    exact hyBit

/-- The sum of all padded online contributions is the frozen leaf answer. -/
theorem online_leaf_flattened_contribution_eq_answer {n jStar level j : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (stored : Bits (u.leaf cfg h).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1))) :
    contributionPrefix (onlineLeafFlattenedContribution u cfg h stored query)
      (answerLeafComponents n jStar level * answerLeafLength n jStar level) =
      (u.leaf cfg h).answer stored query := by
  let layout := u.leafLayout cfg h
  let summaries := u.summaries cfg h
  let stage := cfg.stage j h
  have hLeaf := flattened_online_leaf_contributions u.task u.arity_le u.diamond stage summaries
    layout stored query (output_count_pos ..)
  unfold onlineLeafFlattenedContribution
  rw [contributionPrefix_flattenedLeafContribution] at hLeaf ⊢
  change (fun o => ∑ slot, onlineLeafComponentContribution u cfg h stored query slot o) =
    leafAnswer u.task u.arity_le u.diamond stage summaries layout stored query
  rw [← hLeaf]
  funext i
  exact Fintype.sum_equiv (finCongr (component_count_eq_two_pow ..).symm) _ _ (fun _ => rfl)

private theorem online_leaf_scheme_query_length {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) :
    (scheme cfg n t hn ht hJ).qlen b = targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1) := by
  rw [scheme_queryLength cfg hn ht hJ b, server_leaf_depth cfg hn ht hJ b]

/-- The input query at the numeric length of its canonical leaf. -/
noncomputable def onlineLeafSchemeQuery {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (query : Bits ((scheme cfg n t hn ht hJ).qlen b)) :
    Bits (targetLength (firstTreeStage n) jStar (serverLeafLevel t b + 1)) :=
  fun i => query (Fin.cast (online_leaf_scheme_query_length cfg hn ht hJ b).symm i)

private theorem pack_online_leaf_query {a b W : ℕ} (e : a = b) (query : Bits a) :
    pack W (fun i : Fin b => query (Fin.cast e.symm i)) = pack W query := by
  subst b
  rfl

private theorem pack_online_leaf_input_output {n t W : ℕ} (P : PreprocessedPIRScheme n t)
    (b : Fin t) (db : Bits n) (query : Bits (P.qlen b)) {d : DepirStoredServer (Bits n)}
    (hd : serverAt P b = d) :
    pack W (d.prep db) = pack W (P.prep b db) ∧
    pack W (d.answer (d.prep db) (fun i => query
      (Fin.cast (congrArg DepirStoredServer.queryLength hd).symm i))) =
      pack W (P.answer b (P.prep b db) query) := by
  subst d
  exact ⟨rfl, rfl⟩

/-- A uniform common preparation with the complete online word and step bounds. -/
def OnlineLeafPreparationFor {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (ht : 2 ≤ t) : Prop :=
  let cfg := configuration tower trunc hj
  ∃ (C : ℝ) (k n₀ r : ℕ) (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r)
    (component valid : Fin r) (prepare : Fin (t + 1) → Code Basis.standard r),
    bank.Injective ∧ native.Injective ∧ (∀ i k, native k ≠ bank i) ∧ (∀ i, bank i ≠ component) ∧
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)) (W : ℕ), logWidth k n ≤ W →
      let P := scheme cfg n t hn ht hJ
      let ℓ := serverLeafLevel t b
      ∀ (a : Bits n × Bits (P.qlen b)),
        ∃ (j : ℕ) (u : TaskAt n (firstTreeStage n) jStar ℓ j) (h : jStar < j) (L Tprep : ℕ),
          CanonicalTaskAncestry cfg u ∧ serverAt P b = u.leaf cfg h ∧
          0 < W ∧ Fits W (2 ^ storageBits (firstTreeStage n) jStar ℓ) ∧
          Fits W (answerLeafHeader .online W n jStar ℓ) ∧
          Fits W (answerLeafComponents n jStar ℓ * answerLeafLength n jStar ℓ) ∧
          answerLeafScratchBase .online W n jStar ℓ ≤ L ∧
          ((Tprep + (8 * truncationBlocks j jStar + 17) + 5 : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * ℓ + 3)) ∧
          OnlineLeafPreparation (b := b.val) (W := W) (L := L) (Tprep := Tprep)
            u cfg h bank native component valid ((u.leaf cfg h).prep a.1)
            (onlineLeafSchemeQuery cfg hn ht hJ b a.2) (prepare b)

set_option maxHeartbeats 1200000 in
/-- A uniform common preparation supplies the exact online answer scalars. -/
theorem online_answer_scalars_of_leaf_preparation {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (ht : 2 ≤ t)
    (source : OnlineLeafPreparationFor tower trunc hj ht) :
    AnswerScalarsFor (configuration tower trunc hj) ht .online (fun _ => 1) (fun _ _ => True) := by
  let cfg := configuration tower trunc hj
  obtain ⟨C, k, n₀, r, bank, native, component, valid, prepare, hBank, hNative, hSep, hComponent, hSource⟩ := source
  refine ⟨C, k, n₀, r, bank, fun b => leafScalarCode bank component valid (prepare b)
    (onlineLeafScalarProbeCode bank native), hBank, ?_⟩
  intro n hn₀ hn hJ b W hW
  dsimp only
  intro a
  let ℓ := serverLeafLevel t b
  let query := onlineLeafSchemeQuery cfg hn ht hJ b a.2
  obtain ⟨j, u, h, L, Tprep, _, hServer, hWpos, hStored, hFit, hCount, hBelow, hTime, hPrepare⟩ :=
    hSource n hn₀ hn hJ b W hW a
  let stored := (u.leaf cfg h).prep a.1
  have hTransport := pack_online_leaf_input_output (W := W) _ b a.1 a.2 hServer
  refine ⟨L, Tprep + (8 * truncationBlocks j jStar + 17) + 5,
    onlineLeafFlattenedContribution u cfg h stored query, trivial, ?_, hBelow, ?_, ?_⟩
  · simpa only [one_mul] using hTime
  · have hCall := online_leaf_callback_of_preparation u cfg h bank native component valid
      hBank hNative hSep hComponent stored query (prepare b) hWpos hStored hFit
      (show answerLeafHeader .online W n jStar ℓ ≤ L from
        (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hBelow)) hCount hPrepare
    have hQuery : pack W query = pack W a.2 :=
      pack_online_leaf_query (online_leaf_scheme_query_length cfg hn ht hJ b) a.2
    have hPayload : pack W stored = pack W ((scheme cfg n t hn ht hJ).prep b a.1) := hTransport.1
    rw [hQuery, hPayload] at hCall
    exact hCall
  · rw [online_leaf_flattened_contribution_eq_answer]
    exact hTransport.2

/-- The common preparation and the checked online probe give the server callbacks. -/
theorem online_callbacks_of_leaf_preparation {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (ht : 2 ≤ t)
    (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    (source : OnlineLeafPreparationFor tower trunc hj ht) :
    OnlineCallbacksFor (configuration tower trunc hj) ht :=
  online_callbacks_of_scalars htree hcounts _ ht
    (online_answer_scalars_of_leaf_preparation tower trunc hj ht source)

end DesignPIR.Lib.TreeServers
