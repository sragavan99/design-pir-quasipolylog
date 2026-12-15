import DesignPIR.Lib.RTreeTime.OnlineCallback
import DesignPIR.Lib.RTreeTime.OnlineFinish
import DesignPIR.Lib.RTreeTime.OnlineLeafPrep
import DesignPIR.Lib.RTreeTime.OnlineScalar
import DesignPIR.Lib.RTreeTime.OnlineStart
import DesignPIR.Lib.RTreeTime.OnlineFinite
import DesignPIR.Lib.RTreeTime.OnlineTimeBound

/-! The online server runs the prepared leaves on the packed common stored string. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTimingFacts TreeBuild TreeMain TreeServers TwoServers
open private canonical_online_fold_separate canonical_leaf_component_separate canonical_server_leaf_task
  from DesignPIR.Lib.TreeServers.CanonicalLeafCallbacks
open private answer_leaf_registers_of_frame from DesignPIR.Lib.RAddr.TreeServerFold
open private online_leaf_scheme_query_length pack_online_leaf_query pack_online_leaf_input_output
  from DesignPIR.Lib.TreeServers.OnlineLeafScalar

private abbrev activeRegisters (depth : ℕ) := canonicalLeafCallbackRegisters depth + 35
private abbrev activeEmbed (depth : ℕ) : Fin (canonicalLeafCallbackRegisters depth) → Fin (activeRegisters depth) :=
  Fin.castAdd 35
private abbrev activeScratch (depth : ℕ) : Fin 35 → Fin (activeRegisters depth) :=
  Fin.natAdd (canonicalLeafCallbackRegisters depth)
private abbrev activeBank (depth : ℕ) : Fin 64 → Fin (activeRegisters depth) :=
  activeEmbed depth ∘ canonicalLeafFoldBank depth
private abbrev activeNative (depth : ℕ) : Fin 18 → Fin (activeRegisters depth) :=
  activeEmbed depth ∘ canonicalLeafOnlineBank depth
private abbrev activeComponent (depth : ℕ) : Fin (activeRegisters depth) :=
  activeEmbed depth (canonicalLeafComponentReg depth)
private abbrev activeValid (depth : ℕ) : Fin (activeRegisters depth) :=
  activeEmbed depth (leafPreparationValidityReg (canonicalLeafPreparationBanks depth))

private theorem active_scratch_ne (depth : ℕ) (i : Fin 35) (k : Fin (canonicalLeafCallbackRegisters depth)) :
    activeScratch depth i ≠ activeEmbed depth k := by
  intro he
  have h : canonicalLeafCallbackRegisters depth + i.val = k.val := congrArg Fin.val he
  have := k.isLt
  omega

private noncomputable def activeLeafCode {t : ℕ} (ht : 2 ≤ t) (jStar : ℕ) (b : Fin (t + 1)) :
    Code Basis.standard (activeRegisters (Nat.clog 2 (t + 1)) + 3) :=
  let depth := Nat.clog 2 (t + 1)
  let bank := activeBank depth
  let scratch := activeScratch depth
  let emit := commonStoredCallbackCode bank (activeComponent depth) (activeValid depth)
    ((commonOnlineLeafPrepCode ht jStar b).rename (activeEmbed depth))
    (commonOnlineScalarCode bank (activeNative depth) (scratch 32))
  .seq (onlineLeafStartCode bank scratch jStar b) <|
    .seq (commonStoredFoldCode bank emit) (onlineLeafFinishCode bank)

/-- Fixed dispatch and online code for the chosen tree and cutoff. -/
noncomputable def activeTreeOnlineCode {t : ℕ} (ht : 2 ≤ t) (jStar : ℕ) :
    Code Basis.standard (activeRegisters (Nat.clog 2 (t + 1)) + 3) :=
  let bank := activeBank (Nat.clog 2 (t + 1))
  dispatchLeafFromInitCode ((bank 0).castAdd 3) ((bank 1).castAdd 3) (activeLeafCode ht jStar)

/-- Location of the computed list pointer in the code's fixed register bank. -/
def activeTreeOnlineOut (t : ℕ) : Fin (activeRegisters (Nat.clog 2 (t + 1)) + 3) :=
  ((activeBank (Nat.clog 2 (t + 1))) answerLeafOutputReg).castAdd 3

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
open Classical in
private theorem active_leaf_code_execBounded {n t jStar j W B T : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (u : TaskAt n (firstTreeStage n) jStar (treeParentLevel b) j) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (treeConfiguration hStar) u)
    (hServer : serverAt (treeLegacy n t jStar hn ht hStar hJ) b = u.leaf (treeConfiguration hStar) hj)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (treeParentLevel b + 1)))
    (hb : OnlineAdmissionBounds n t jStar W (TREE n t jStar hn ht hStar hJ).dlen B b) :
    let depth := Nat.clog 2 (t + 1)
    let level := treeParentLevel b
    let J := firstTreeStage n
    let P := TREE n t jStar hn ht hStar hJ
    let cfg := treeConfiguration hStar
    let stored := (u.leaf cfg hj).prep db
    let common := P.prep db
    let A := answerLeafLength n jStar level
    let count := answerLeafComponents n jStar level * A
    let S := answerLeafScratchBase .online W n jStar level
    let L := S + n
    let localLength := 2 ^ storageBits J jStar level
    let span := n / answerScratchSliceCount depth
    let queryWords := pack W query
    let commonWords := pack W common
    let payload := commonWords.take (packedWordCount W localLength)
    let virt := n :: b.val :: (queryWords ++ payload)
    let full := n :: b.val :: (queryWords ++ commonWords)
    let value := onlineLeafFlattenedContribution u cfg hj stored query
    let Tprep := leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + (T + 8) + 3
    let Tscalar := 4 * (2 + Tprep) + (9 * truncationBlocks j jStar + 22) + 3
    let output := pack W ((u.leaf cfg hj).answer stored query)
    let summary := canonicalLeafSummaryBank depth level (server_leaf_level_lt_clog ht b).le
    LeafOccupiedPreparation (W := W) (L := L) (T := T) (H := S) (span := span)
      (base := S + 8 * span) (canonicalLeafPreparationBanks depth) u Legacy.lem_tower Legacy.prop_truncation
      hStar hj query .online virt value (summary 0) (summary 1) (canonicalLeafWeightReg .online depth)
      (canonicalLeafOccupiedCode ht jStar .online b) →
    ∃ z, ExecBounded W B (activeLeafCode ht jStar b) (Data.init full) z
        (onlineLeafStartTime n jStar b + count * (Tscalar + 38) + 2 + 2) ∧
      outputList z.mem (z.regs (activeTreeOnlineOut t)) = output ∧
      z.regs (activeTreeOnlineOut t) + output.length < B := by
  intro depth level J P cfg stored common A count S L localLength span queryWords commonWords payload
    virt full value Tprep Tscalar output summary hOccupied
  let H := answerLeafHeader .online W n jStar level
  let gap := onlineGapSize W P.dlen localLength
  let bank := activeBank depth
  let lift := activeEmbed depth
  let native := activeNative depth
  let scratch := activeScratch depth
  let saved := scratch 32
  let offset := leafOffset (treeLayout n t jStar hn ht hStar hJ) b
  let f := onlineLeafComponentContribution u cfg hj stored query
  let prep := (commonOnlineLeafPrepCode ht jStar b).rename lift
  let probe := commonOnlineScalarCode bank native saved
  let emit := commonStoredCallbackCode bank (activeComponent depth) (activeValid depth) prep probe
  have hlift := Fin.castAdd_injective (canonicalLeafCallbackRegisters depth) 35
  have hbank := hlift.comp (canonical_leaf_fold_bank_injective depth)
  have hNative := hlift.comp (canonical_leaf_online_bank_injective depth)
  have hDisjoint (i j) : scratch i ≠ bank j := active_scratch_ne depth i _
  have hSavedBank (i) : saved ≠ bank i := hDisjoint 32 i
  have hFit : Fits W (L + gap) := hb.translated
  have hFrontier : L + gap ≤ B := hb.frontier
  have hBelow : H + 1 + packedWordCount W A ≤ L := Nat.le_add_right S n
  have hHeight : level + 1 ≤ (tree t).height := by
    rw [← tree_leafDepth ht b]
    exact leaf_depth_le_height (tree t) (leaves t b)
  have hStage : (level + 1) * jStar ≤ J :=
    (Nat.mul_le_mul_right jStar (hHeight.trans (tree_height_le t))).trans hJ.le
  have hStorage : Fits W (u.leaf cfg hj).storedLength := by
    change Fits W (u.leaf (treeConfiguration hStar) hj).storedLength
    rw [← congrArg DepirStoredServer.storedLength hServer]
    change Fits W ((treeLegacy n t jStar hn ht hStar hJ).dlen b)
    rw [treeLegacy_storageLength, timingTreeLeafStorage, stored_length_eq_two_pow]
    exact hb.stored level (by omega)
  have hALen : Fits W A := (hb.selector.dimensions level le_rfl).output
  let I (x : Data (activeRegisters depth)) :=
    AnswerLeafInvariant .online W n jStar level virt (x.comap bank) ∧ x.regs saved = offset
  let ready (i : Fin count) (x : Data (activeRegisters depth)) :=
    OnlineLeafOccupied (W := W) (L := L) u cfg hj bank native query i x ∧ H ≤ x.regs (native 11)
  obtain ⟨x, y, hy, hyMatch, hxRegs, hxI, hxPack, hySaved, hyGap⟩ :=
    online_leaf_start_execBounded bank hbank scratch (Fin.natAdd_injective ..) hDisjoint hn ht hStar hJ b query common
      value hb.width_pos hb.database hb.selector.initial_stage hStage hb.selector.dimensions hb.stored hb.total
      hb.count hBelow hFit
  have hxSaved : x.regs saved = offset := (hyMatch.regs saved).symm.trans hySaved
  have hEmit : CommonStoredCallback W L H gap A (H + 1) count Tscalar bank value I full emit := by
    apply common_stored_callback_of_preparation bank hbank (activeComponent depth) (activeValid depth)
      (fun i h => canonical_leaf_component_separate depth i (hlift h)) saved offset
      (active_scratch_ne depth 32 _) hSavedBank virt full f (output_count_pos ..) prep probe ready hb.count hFit
    · intro i a ha hComp haSaved
      have haFrame : LeafScalarFrame (W := W) (canonicalLeafFoldBank depth) .online virt value i (a.comap lift) :=
        ⟨ha.fold_regs, ha.input_frame, ha.answer_frame, ha.coordinate⟩
      obtain ⟨v, hv, ⟨hvFrame, hvReady, hvPad⟩, hvKeep⟩ := TreeMain.execBounded_rename_post (x := a) hlift
        (common_online_leaf_prep_execBounded ht hStar hJ b u hj hu query payload value hb hOccupied
          i (a.comap lift) haFrame hComp)
      refine ⟨v, hv, ⟨hvFrame.fold_regs, hvFrame.input_frame, hvFrame.answer_frame, hvFrame.coordinate⟩,
        ?_, ?_, (hvKeep _ (fun k => (active_scratch_ne depth 32 k).symm)).trans haSaved⟩
      · intro hValid
        exact hvReady hValid
      · intro hBad
        unfold f onlineLeafComponentContribution componentContribution
        have hUnused : onlineLeafSlot i.divNat ∉ Set.range (u.leafLayout cfg hj).componentCoord := hvPad hBad
        exact dite_eq_right hUnused
    · intro i a z ha hReady haMatch haGap haSaved
      have haReady := hReady.1
      have haScratch := hReady.2
      have hLocal : localLength ≤ P.dlen := online_local_length_le hn ht hStar hJ b
      let base := TreeServers.serverPayloadBase .online W (targetLength J jStar (level + 1))
      have hBase : (n :: b.val :: queryWords).length + 1 = base := by
        simp only [List.length_cons, queryWords, length_pack hb.width_pos, base, TreeServers.serverPayloadBase]
        change packedWordCount W (targetLength J jStar (level + 1)) + 1 + 1 + 1 = _
        omega
      have hStart : (n :: b.val :: queryWords).length + 1 + packedWordCount W localLength = H := by
        rw [hBase]
        rfl
      obtain ⟨hMem, hBound⟩ := online_gap_holds_packed (n :: b.val :: queryWords) common hb.width_pos hLocal
        (show _ ≤ L by rw [hStart]; exact (Nat.le_succ H).trans ((Nat.le_add_right ..).trans hBelow))
        (by rwa [hStart]) (by
          intro k hlo hhi
          rw [hStart] at hlo hhi
          exact haGap k hlo hhi) (by
          intro k hk
          rw [hStart] at hk
          exact ha.input_frame.inputMemory k hk)
      rw [hBase] at hMem hBound
      obtain ⟨w, q, hq, hqMatch, hwFrame, hwBit, hqMem, hwSaved⟩ := common_online_scalar_execBounded
        hn ht hStar hJ b u hj hServer db query bank native saved hbank hNative
        (fun i k h => canonical_online_fold_separate depth i k (hlift h))
        (fun k => (active_scratch_ne depth 32 _).symm) hSavedBank virt hb.width_pos hFit hb.total hStorage
        i ha haReady haScratch haMatch haSaved hBound hMem
      exact ⟨w, q, hq, hqMatch, hwFrame, hwBit, hqMem, hwSaved.trans haSaved⟩
  have hStable (a c : Data (activeRegisters depth)) (ha : I a)
      (hRegs : ∀ k : Fin 64, 10 ≤ k.val → c.regs (bank k) = a.regs (bank k))
      (hKeep : ∀ k, (∀ j, bank j ≠ k) → c.regs k = a.regs k)
      (k : Fin A) (bit : F2) (hMem : c.mem = xorPackedBit W (H + 1) k.val bit.val a.mem) : I c := by
    refine ⟨⟨answer_leaf_registers_of_frame ha.1.registers hRegs, ?_⟩,
      (hKeep saved (fun j => (hSavedBank j).symm)).trans ha.2⟩
    intro addr hAddr
    change c.mem addr = _
    have hAddr' : addr < H := hAddr
    have hne : addr ≠ H + 1 + k.val / W :=
      (hAddr'.trans_le ((Nat.le_succ H).trans (Nat.le_add_right ..))).ne
    rw [hMem, xorPackedBit_outside_word _ hne]
    exact ha.1.inputMemory addr hAddr
  obtain ⟨a, z, hz, hzMatch, _, haI, haPack⟩ := common_stored_fold_execBounded bank hbank value I full emit
    hb.width_pos hb.count hALen hFit hBelow hStable hEmit hxRegs ⟨hxI, hxSaved⟩ hxPack hyMatch hyGap
  obtain ⟨v, hv, hvOutput, hvBelow⟩ := online_leaf_finish_execBounded bank hbank hb.width_pos
    (contributionPrefix value count) haI.1.registers hBelow hFit hzMatch haPack
  have hResult : contributionPrefix value count = (u.leaf cfg hj).answer stored query :=
    online_leaf_flattened_contribution_eq_answer u cfg hj stored query
  rw [hResult] at hvOutput hvBelow
  have hRun := hy.seq (hz.seq hv)
  change ExecBounded W (L + gap) (activeLeafCode ht jStar b) (Data.init full) v
    (onlineLeafStartTime n jStar b + (count * (Tscalar + 38) + 2 + 2)) at hRun
  have hExec : ExecBounded W (L + gap) (activeLeafCode ht jStar b) (Data.init full) v
      (onlineLeafStartTime n jStar b + count * (Tscalar + 38) + 2 + 2) := by
    simpa only [Nat.add_assoc] using hRun
  exact ⟨v, ExecBounded.mono_bound hFrontier hExec, hvOutput, hvBelow.trans_le hFrontier⟩

private theorem active_online_input_fits {n t jStar W B : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (hb : OnlineAdmissionBounds n t jStar W (TREE n t jStar hn ht hStar hJ).dlen B b)
    (a : Bits n × Bits ((TREE n t jStar hn ht hStar hJ).qlen b)) :
    InputFits W (serverInput (TREE n t jStar hn ht hStar hJ).toPreprocessedPIRScheme b W a) := by
  let P := TREE n t jStar hn ht hStar hJ
  let level := treeParentLevel b
  let localLength := 2 ^ storageBits (firstTreeStage n) jStar level
  have hQ : P.qlen b = targetLength (firstTreeStage n) jStar (level + 1) :=
    online_leaf_scheme_query_length (treeConfiguration hStar) hn ht hJ b
  have hLocal := online_local_length_le hn ht hStar hJ b
  have hPacked : packedWordCount W localLength ≤ packedWordCount W P.dlen := by
    rw [packed_word_count_eq hb.width_pos, packed_word_count_eq hb.width_pos]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hLocal W) 1)
  refine ⟨hb.translated.of_le ?_, ?_⟩
  · change ([n, b.val] ++ pack W a.2 ++ pack W (P.prep a.1)).length ≤ _
    simp only [List.length_cons, List.length_nil, List.length_append, length_pack hb.width_pos]
    change P.qlen b = _ at hQ
    rw [hQ]
    change 2 + packedWordCount W (targetLength (firstTreeStage n) jStar (level + 1)) + packedWordCount W P.dlen ≤
      3 + packedWordCount W (targetLength (firstTreeStage n) jStar (level + 1)) + packedWordCount W localLength + 1 +
      packedWordCount W (answerLeafLength n jStar level) + n +
      (packedWordCount W P.dlen - packedWordCount W localLength)
    omega
  · intro v hv
    change v ∈ [n, b.val] ++ pack W a.2 ++ pack W (P.prep a.1) at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | hv
    · exact hb.database.of_le (by omega)
    · exact hb.server.of_le (le_max_right ..)
    · exact pack_fits _ hv
    · exact pack_fits _ hv

private theorem packed_answer_congr {n s W : ℕ} {P Q : PIRScheme n s} (e : P = Q)
    (b : Fin s) (db : Bits n) (query : Bits (P.qlen b)) :
    pack W (P.answer b db query) = pack W (Q.answer b db (fun i => query
      (Fin.cast (congrArg (fun S : PIRScheme n s => S.qlen b) e).symm i))) := by
  cases e
  rfl

set_option maxHeartbeats 1000000 in
open Classical in
/-- The fixed online server on all sufficiently large active tree sizes. -/
theorem active_tree_online_for (hcounts : Statements.lem_depir_counts) {t jStar : ℕ}
    (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : ActiveTreeOnlineFor ht hStar := by
  obtain ⟨Kaddr, nAdmission, hAdmission⟩ := online_admission_for Legacy.lem_depir_tree hcounts ht hStar
  obtain ⟨C, nOccupied, hOccupied⟩ := online_leaf_occupied_for Legacy.lem_tower Legacy.prop_truncation hStar ht hcounts
  obtain ⟨C', _, hTime⟩ := online_common_answer_time_le hcounts ht hStar C
  refine ⟨C', Kaddr, _, max nAdmission nOccupied, (activeTreeOnlineCode ht jStar).program (activeTreeOnlineOut t), ?_⟩
  intro n hn₀ hn hJ b
  let P := TREE n t jStar hn ht hStar hJ
  let cfg := treeConfiguration hStar
  let level := treeParentLevel b
  let B := storedAddressBound n P.dlen Kaddr
  let depth := Nat.clog 2 (t + 1)
  let bank := activeBank depth
  let out := activeTreeOnlineOut t
  have hbank : bank.Injective := (Fin.castAdd_injective _ _).comp (canonical_leaf_fold_bank_injective depth)
  apply RAddr.runsWithinAddressBound_of_execBounded out
  · intro W hW a
    exact active_online_input_fits hn ht hStar hJ b (hAdmission n ((le_max_left ..).trans hn₀) hn hJ b W hW) a
  · intro W hW a
    let hb := hAdmission n ((le_max_left ..).trans hn₀) hn hJ b W hW
    let query := onlineLeafSchemeQuery cfg hn ht hJ b a.2
    let common := P.prep a.1
    let localLength := 2 ^ storageBits (firstTreeStage n) jStar level
    let payload := (pack W common).take (packedWordCount W localLength)
    obtain ⟨j, u, hj, hu, hServer⟩ := canonical_server_leaf_task cfg hn ht hJ b
    let value := onlineLeafFlattenedContribution u cfg hj ((u.leaf cfg hj).prep a.1) query
    obtain ⟨T, hT, hOcc⟩ := hOccupied n ((le_max_right ..).trans hn₀) hn hJ b W P.dlen B hb
      j u hj hu query payload value
    obtain ⟨z, hz, hzOutput, hzBelow⟩ := active_leaf_code_execBounded hn ht hStar hJ b u hj hu hServer a.1 query hb hOcc
    have hQuery : pack W query = pack W a.2 :=
      pack_online_leaf_query (online_leaf_scheme_query_length cfg hn ht hJ b) a.2
    have hOutput : pack W ((u.leaf cfg hj).answer ((u.leaf cfg hj).prep a.1) query) =
        pack W (P.answer b (P.prep a.1) a.2) := by
      have hh := (pack_online_leaf_input_output (W := W) (treeLegacy n t jStar hn ht hStar hJ) b a.1 a.2 hServer).2
      change _ = pack W (P.toPIRScheme.answer b a.1 a.2)
      exact hh.trans (packed_answer_congr (TREE_toPIRScheme n t jStar hn ht hStar hJ).symm b a.1 a.2)
    have hinterior : 2 < B := by
      have h := hb.frontier
      change answerLeafHeader .online W n jStar level + 1 + packedWordCount W (answerLeafLength n jStar level) + n + _ ≤ B at h
      change 3 + _ + _ + 1 + _ + n + _ ≤ B at h
      omega
    let tail := pack W a.2 ++ pack W common
    let Q (v : Data (activeRegisters depth + 3)) :=
      outputList v.mem (v.regs out) = pack W (P.answer b (P.prep a.1) a.2) ∧
        v.regs out + (pack W (P.answer b (P.prep a.1) a.2)).length < B
    obtain ⟨v, ⟨m, hm, he⟩, hvOut, hvBound⟩ := dispatch_leaf_from_init_execBounded
      ((bank 0).castAdd 3) ((bank 1).castAdd 3)
      (fun h => (by decide : (0 : Fin 64) ≠ 1) (hbank (Fin.castAdd_injective _ _ h)))
      (activeLeafCode ht jStar) b tail hb.server hinterior Q
      ⟨z, hQuery ▸ hz, hzOutput.trans hOutput, hOutput ▸ hzBelow⟩
    refine ⟨v, m, he, ?_, hvOut, hvBound⟩
    have hRuntime := hTime n hJ b j T (u.stage_eq.trans_le (Nat.sub_le ..)) hT
    apply (Nat.add_le_add_right hm 1).trans
    change _ ≤ onlineTreeAllowance C' n jStar level
    simpa only [Nat.add_assoc] using hRuntime

end DesignPIR.Lib.RTreeTime
