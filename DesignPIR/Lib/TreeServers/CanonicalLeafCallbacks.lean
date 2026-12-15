import DesignPIR.Lib.TreeServers.CanonicalLeafPreparationBounds
import DesignPIR.Lib.TreeServers.RecursiveSelectorCostBounds

/-! Uniform online and direct callbacks from one canonical occupied leaf preparation. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit TreeBuild TreeMain TwoServers

set_option autoImplicit false

private theorem canonical_leaf_component_separate (depth : ℕ) (i : Fin 64) :
    canonicalLeafFoldBank depth i ≠ canonicalLeafComponentReg depth := by
  intro he
  have h : 0 + i.val = 64 := congrArg Fin.val he
  omega

private theorem canonical_online_fold_separate (depth : ℕ) (i : Fin 64) (k : Fin 18) :
    canonicalLeafOnlineBank depth k ≠ canonicalLeafFoldBank depth i := by
  intro he
  have h : 320 + k.val = 0 + i.val := congrArg Fin.val he
  omega

private theorem canonical_direct_fold_separate (depth : ℕ) (i : Fin 64) (k : Fin 76) :
    canonicalLeafDirectBank depth k ≠ canonicalLeafFoldBank depth i := by
  intro he
  have h : 320 + k.val = 0 + i.val := congrArg Fin.val he
  omega

private theorem canonical_online_inputs_separate {depth level : ℕ} (h : level ≤ depth) (k : Fin 18) :
    canonicalLeafOnlineBank depth k ≠ canonicalLeafComponentReg depth ∧
    canonicalLeafOnlineBank depth k ≠ canonicalLeafSummaryBank depth level h 0 ∧
    canonicalLeafOnlineBank depth k ≠ canonicalLeafSummaryBank depth level h 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hv : 320 + k.val = 64 := congrArg Fin.val he
    omega
  · intro he
    have hv : 320 + k.val = 552 := congrArg Fin.val he
    omega
  · intro he
    have hv : 320 + k.val = 553 := congrArg Fin.val he
    omega

private theorem canonical_online_valid_separate (depth : ℕ) (k : Fin 18) :
    canonicalLeafOnlineBank depth k ≠ leafPreparationValidityReg (canonicalLeafPreparationBanks depth) := by
  intro he
  have h : 320 + k.val = 159 := congrArg Fin.val he
  omega

private def canonicalDirectLeafSetupBanks (depth level : ℕ) (h : level ≤ depth) :
    DirectLeafSetupBanks (canonicalLeafCallbackRegisters depth) :=
  ⟨canonicalLeafFoldBank depth, leafPreparationDecoderBank (canonicalLeafPreparationBanks depth),
    canonicalLeafScalarBank depth, canonicalLeafDirectBank depth,
    canonicalLeafSummaryBank depth level h 0, canonicalLeafSummaryBank depth level h 1⟩

private theorem canonical_direct_leaf_setup_separate {depth level : ℕ} (h : level ≤ depth) :
    (canonicalDirectLeafSetupBanks depth level h).Separate := by
  refine ⟨?_, canonical_leaf_scalar_bank_injective depth, canonical_leaf_direct_bank_injective depth,
    ?_, ?_, (fun k i => canonical_direct_fold_separate depth i k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (canonicalLeafPreparationBanks depth).workInjective.comp
    exact Fin.castAdd_injective 144 22
  · intro k i he
    have hv : 65 + k.val = 0 + i.val := congrArg Fin.val he
    omega
  · intro k i he
    have hv : 231 + k.val = 0 + i.val := congrArg Fin.val he
    omega
  · intro k i he
    have hv : 231 + k.val = 65 + i.val := congrArg Fin.val he
    omega
  · intro k i he
    have hv : 320 + k.val = 65 + i.val := congrArg Fin.val he
    omega
  · intro k i he
    have hv : 320 + k.val = 231 + i.val := congrArg Fin.val he
    omega
  · intro k
    refine ⟨?_, ?_⟩
    · intro he
      have hv : 65 + k.val = 552 := congrArg Fin.val he
      omega
    · intro he
      have hv : 65 + k.val = 553 := congrArg Fin.val he
      omega
  · intro k
    refine ⟨?_, ?_⟩
    · intro he
      have hv : 231 + k.val = 552 := congrArg Fin.val he
      omega
    · intro he
      have hv : 231 + k.val = 553 := congrArg Fin.val he
      omega
  · intro k
    refine ⟨?_, ?_⟩
    · intro he
      have hv : 320 + k.val = 552 := congrArg Fin.val he
      omega
    · intro he
      have hv : 320 + k.val = 553 := congrArg Fin.val he
      omega

/-- Weight output expected by the prepared probe for the selected mode. -/
def canonicalLeafWeightReg (mode : ServerSetupMode) (depth : ℕ) :
    Fin (canonicalLeafCallbackRegisters depth) :=
  match mode with
  | .direct => canonicalLeafDirectBank depth 75
  | _ => canonicalLeafOnlineBank depth 10

/-- A uniform common program runs within the leaf's slice window and returns
its summary rows and exact decoding weight on every occupied component. -/
def CanonicalLeafOccupiedFor {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t)
    (common : ServerSetupMode → Fin (t + 1) → Code Basis.standard
      (canonicalLeafCallbackRegisters (Nat.clog 2 (t + 1)))) : Prop :=
  let depth := Nat.clog 2 (t + 1)
  let cfg := configuration tower trunc hStar
  ∃ (C : ℝ) (k n₀ : ℕ), ∀ n ≥ n₀, ∀ (_hn : 2 ≤ n) (_hJ : depth * jStar < firstTreeStage n)
    (mode : ServerSetupMode) (_ : mode ≠ .prep) (b : Fin (t + 1)) (W : ℕ), logWidth k n ≤ W →
    CanonicalLeafPreparationBounds mode n t jStar W b →
    let level := serverLeafLevel t b
    let H := answerLeafScratchBase mode W n jStar level
    let span := n / answerScratchSliceCount depth
    let summary := canonicalLeafSummaryBank depth level (server_leaf_level_lt_clog ht b).le
    ∀ j (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j),
      CanonicalTaskAncestry cfg u →
      ∀ (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
        (payload : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level)),
        ∃ T : ℕ, (T : ℝ) ≤ (2 : ℝ) ^ (C * (firstTreeStage n : ℝ) ^ (2 * level + 3)) ∧
          LeafOccupiedPreparation (W := W) (L := H + n) (H := H) (span := span) (base := H + 8 * span)
            (canonicalLeafPreparationBanks depth) u tower trunc hStar hj query mode
            (n :: b.val :: (pack W query ++ payload)) value
            (summary 0) (summary 1) (canonicalLeafWeightReg mode depth) (common mode b) (T := T)

private theorem canonical_server_leaf_task {n t jStar : ℕ} (cfg : Configuration jStar)
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1)) :
    ∃ (j : ℕ) (u : TaskAt n (firstTreeStage n) jStar (serverLeafLevel t b) j) (hj : jStar < j),
      CanonicalTaskAncestry cfg u ∧ serverAt (scheme cfg n t hn ht hJ) b = u.leaf cfg hj := by
  have h := scheme_inverse_leaf_parent cfg hn ht hJ b
  rw [server_leaf_depth cfg hn ht hJ b] at h
  obtain ⟨level, j, u, hj, hDepth, hServer, hu⟩ := h
  have hLevel : level = serverLeafLevel t b := by omega
  subst level
  exact ⟨j, u, hj, hu, hServer⟩

private theorem canonical_leaf_time_mono {J level T : ℕ} {A K : ℝ} (h : A ≤ K)
    (ht : (T : ℝ) ≤ (2 : ℝ) ^ (A * (J : ℝ) ^ (2 * level + 3))) :
    (T : ℝ) ≤ (2 : ℝ) ^ (K * (J : ℝ) ^ (2 * level + 3)) :=
  ht.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right h (by positivity)))

private theorem canonical_online_setup_time_le {J level : ℕ} (hJ : 1 ≤ J) :
    (8 : ℝ) ≤ (2 : ℝ) ^ (31 * (J : ℝ) ^ (2 * level + 3)) := by
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : (1 : ℝ) ≤ (J : ℝ) ^ (2 * level + 3) := one_le_pow₀ hJr
  calc
    8 = (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hp])

set_option maxHeartbeats 1200000 in
open Classical in
/-- Finish the online witness by appending the stored-bit probe setup. -/
theorem online_leaf_preparation_for_of_occupied {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t)
    (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    (common : ServerSetupMode → Fin (t + 1) → Code Basis.standard
      (canonicalLeafCallbackRegisters (Nat.clog 2 (t + 1))))
    (hCommon : CanonicalLeafOccupiedFor tower trunc hStar ht common) :
    OnlineLeafPreparationFor tower trunc hStar ht := by
  let cfg := configuration tower trunc hStar
  let depth := Nat.clog 2 (t + 1)
  let banks := canonicalLeafPreparationBanks depth
  let native := canonicalLeafOnlineBank depth
  obtain ⟨C, k, n₁, hCommon⟩ := hCommon
  obtain ⟨n₂, hBounds⟩ := canonical_leaf_preparation_bounds htree hcounts cfg ht
  let K : ℝ := max C (max (canonicalLeafPrefixTimeCoefficient t : ℝ) 31)
  refine ⟨max (K + 3) 1 + 5, max k (canonicalLeafCallbackWidth t jStar), max n₁ n₂,
    canonicalLeafCallbackRegisters depth, banks.fold, native, banks.component, leafPreparationValidityReg banks,
    fun b => let level := serverLeafLevel t b
             let summary := canonicalLeafSummaryBank depth level (server_leaf_level_lt_clog ht b).le
             leafPreparationCode banks jStar level depth (.seq (common .online b)
               (onlineLeafProbeSetupCode banks.fold native banks.component (summary 0) (summary 1) jStar level)),
    canonical_leaf_fold_bank_injective depth, canonical_leaf_online_bank_injective depth,
    canonical_online_fold_separate depth, canonical_leaf_component_separate depth, ?_⟩
  intro n hn₀ hn hJ b W hW
  dsimp only
  intro a
  let level := serverLeafLevel t b
  let H := answerLeafScratchBase .online W n jStar level
  let span := n / answerScratchSliceCount depth
  let hLevel : level < depth := server_leaf_level_lt_clog ht b
  let summary := canonicalLeafSummaryBank depth level hLevel.le
  have h := hBounds n ((le_max_right ..).trans hn₀) hn hJ .online b W
    ((logWidth_mono (le_max_right ..) le_rfl).trans hW)
  obtain ⟨j, u, hj, hu, hServer⟩ := canonical_server_leaf_task cfg hn ht hJ b
  let query := onlineLeafSchemeQuery cfg hn ht hJ b a.2
  let stored := (u.leaf cfg hj).prep a.1
  have hStage : (level + 1) * jStar < firstTreeStage n :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hLevel)).trans_lt hJ
  have hJpos : 1 ≤ firstTreeStage n := by omega
  have hjle : j ≤ firstTreeStage n := u.stage_eq.trans_le (Nat.sub_le ..)
  obtain ⟨T, hT, hOccupied⟩ := hCommon n ((le_max_left ..).trans hn₀) hn hJ .online (by intro h; cases h) b W
    ((logWidth_mono (le_max_left ..) le_rfl).trans hW) h j u hj hu query
    (pack W stored)
    (onlineLeafFlattenedContribution u cfg hj stored query)
  let prefixTime := leafPreparationPrefixTime (firstTreeStage n) (level + 1)
    (leafPreparationAncestorTime (firstTreeStage n))
  have hK : (31 : ℝ) ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hTime : ((prefixTime + (T + 8) + 3 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((K + 3) * (firstTreeStage n : ℝ) ^ (2 * level + 3)) :=
    canonical_leaf_preparation_time_le hJpos (by linarith only [hK])
      (canonical_leaf_time_mono ((le_max_left ..).trans (le_max_right ..)) (canonical_leaf_prefix_time_le hJpos b))
      (canonical_leaf_time_mono (le_max_left ..) hT)
      (canonical_leaf_time_mono hK (canonical_online_setup_time_le hJpos))
  refine ⟨j, u, hj, H + n, prefixTime + (T + 8) + 3, hu, hServer, h.width_pos, h.stored, h.header,
    h.count, Nat.le_add_right _ _, online_leaf_callback_time_le (K + 3) hJpos hjle hTime, ?_⟩
  exact online_leaf_preparation_of_shared banks native (summary 0) (summary 1)
    (canonical_leaf_online_bank_injective depth) (canonical_online_fold_separate depth)
    (canonical_online_inputs_separate hLevel.le) (canonical_online_valid_separate depth)
    tower trunc hStar u hj hu stored query (common .online b)
    hn hStage h.width_pos h.prefix_width h.selector.room.count h.selector.scratch h.stored
    (canonical_leaf_summary_end_le h hjle) le_rfl (h.selector.room.component level hLevel.le H)
    h.selector.room.moduli hOccupied

set_option maxHeartbeats 1200000 in
open Classical in
/-- Finish the direct witness by appending the scanner setup and using the same
slice window for its linear address bound. -/
theorem direct_leaf_preparation_for_of_occupied {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t)
    (htree : Legacy.Statements.lem_depir_tree) (hcounts : Statements.lem_depir_counts)
    (common : ServerSetupMode → Fin (t + 1) → Code Basis.standard
      (canonicalLeafCallbackRegisters (Nat.clog 2 (t + 1))))
    (hCommon : CanonicalLeafOccupiedFor tower trunc hStar ht common) :
    DirectLeafPreparationFor tower trunc hStar ht := by
  let cfg := configuration tower trunc hStar
  let depth := Nat.clog 2 (t + 1)
  let banks := canonicalLeafPreparationBanks depth
  let native := canonicalLeafDirectBank depth
  obtain ⟨C, k, n₁, hCommon⟩ := hCommon
  obtain ⟨n₂, hBounds⟩ := canonical_leaf_preparation_bounds htree hcounts cfg ht
  let K : ℝ := max C (max (canonicalLeafPrefixTimeCoefficient t : ℝ) 31)
  obtain ⟨D, hDirect⟩ := direct_leaf_callback_time_le (t := t) (jStar := jStar) (K + 3)
  refine ⟨D, max k (canonicalLeafCallbackWidth t jStar), max n₁ n₂, canonicalLeafCallbackRegisters depth,
    banks.fold, native, banks.component, leafPreparationValidityReg banks,
    fun b => let level := serverLeafLevel t b
             let hLevel := (server_leaf_level_lt_clog ht b).le
             leafPreparationCode banks jStar level depth (.seq (common .direct b)
               (directLeafProbeSetupCode (canonicalDirectLeafSetupBanks depth level hLevel) jStar level)),
    canonical_leaf_fold_bank_injective depth, canonical_leaf_direct_bank_injective depth,
    canonical_direct_fold_separate depth, canonical_leaf_component_separate depth, ?_⟩
  intro n hn₀ hn hJ b W hW
  dsimp only
  intro a
  let level := serverLeafLevel t b
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount depth
  let hLevel : level < depth := server_leaf_level_lt_clog ht b
  let summary := canonicalLeafSummaryBank depth level hLevel.le
  have h := hBounds n ((le_max_right ..).trans hn₀) hn hJ .direct b W
    ((logWidth_mono (le_max_right ..) le_rfl).trans hW)
  obtain ⟨j, u, hj, hu, hServer⟩ := canonical_server_leaf_task cfg hn ht hJ b
  let query := directLeafSchemeQuery cfg hn ht hJ b a.2
  have hStage : (level + 1) * jStar < firstTreeStage n :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hLevel)).trans_lt hJ
  have hJpos : 1 ≤ firstTreeStage n := by omega
  have hjle : j ≤ firstTreeStage n := u.stage_eq.trans_le (Nat.sub_le ..)
  obtain ⟨T, hT, hOccupied⟩ := hCommon n ((le_max_left ..).trans hn₀) hn hJ .direct (by intro h; cases h) b W
    ((logWidth_mono (le_max_left ..) le_rfl).trans hW) h j u hj hu query
    (pack W a.1)
    (directLeafFlattenedContribution u cfg hj a.1 query)
  let prefixTime := leafPreparationPrefixTime (firstTreeStage n) (level + 1)
    (leafPreparationAncestorTime (firstTreeStage n))
  let probeSetupTime := directLeafProbeSetupTime j jStar level
  have hK : (31 : ℝ) ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hProbe : (probeSetupTime : ℝ) ≤ (2 : ℝ) ^ (31 * (firstTreeStage n : ℝ) ^ (2 * level + 3)) := by
    change (directLeafProbeSetupTime j jStar level : ℝ) ≤ _
    rw [u.stage_eq]
    exact direct_leaf_probe_setup_stage_bound hStar hStage.le
  have hTime : ((prefixTime + (T + probeSetupTime) + 3 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((K + 3) * (firstTreeStage n : ℝ) ^ (2 * level + 3)) :=
    canonical_leaf_preparation_time_le hJpos (by linarith only [hK])
      (canonical_leaf_time_mono ((le_max_left ..).trans (le_max_right ..)) (canonical_leaf_prefix_time_le hJpos b))
      (canonical_leaf_time_mono (le_max_left ..) hT) (canonical_leaf_time_mono hK hProbe)
  let Tprep := prefixTime + (T + probeSetupTime) + 3
  refine ⟨j, u, hj, H + n, Tprep, canonicalDirectLeafProbeTime n (firstTreeStage n) jStar level,
    hu, hServer, h.width_pos, h.database, h.header, h.count, Nat.le_add_right _ _, h.direct_frontier rfl, ?_, ?_⟩
  · have hOne : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact hDirect n b Tprep (by omega) hJpos <| hTime.trans (le_mul_of_one_le_left (by positivity) hOne)
  · exact direct_leaf_preparation_of_shared banks (canonicalLeafScalarBank depth) native (summary 0) (summary 1)
      (canonical_direct_leaf_setup_separate hLevel.le) tower trunc hStar u hj hu a.1 query (common .direct b)
      hn hStage h.width_pos h.prefix_width h.probe_width h.selector.room.count h.selector.scratch
      (canonical_leaf_summary_end_le h hjle) le_rfl (h.selector.room.component level hLevel.le H)
      (show H + span ≤ H + 8 * span by omega) h.selector.room.moduli hOccupied

end DesignPIR.Lib.TreeServers
