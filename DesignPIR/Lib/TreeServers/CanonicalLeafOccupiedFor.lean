import DesignPIR.Lib.TreeServers.CanonicalLeafOccupied
import DesignPIR.Lib.TreeServers.CanonicalLeafOccupiedTime
import DesignPIR.Lib.TreeServers.CanonicalLeafTerminalSummaryBounds
import DesignPIR.Lib.TreeServers.CanonicalLeafWeightBounds

/-! Uniform occupied preparation for both modes at the canonical TREE leaves. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM Filter RamKit SummariesAlt TreeBuild TwoServers

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
open Classical in
/-- Take one threshold for the finite leaf family and charge all occupied calls
to their fixed leaf exponent. -/
theorem canonical_leaf_occupied_for {t jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (ht : 2 ≤ t)
    (hcounts : Statements.lem_depir_counts) :
    CanonicalLeafOccupiedFor tower trunc hStar ht (canonicalLeafOccupiedCode ht jStar) := by
  let depth := Nat.clog 2 (t + 1)
  let Csummary := canonicalLeafSummaryTimeCoefficient jStar depth (canonicalSelectorTimeCoefficient jStar depth)
  let Cweight := canonicalLeafWeightTimeCoefficient jStar depth
  let C := max (canonicalLeafScalarTimeCoefficient jStar depth : ℝ) (max Csummary Cweight) + 3
  obtain ⟨nSummary, hSummary⟩ := eventually_atTop.mp (eventually_canonical_leaf_terminal_summary_bounds ht hStar)
  obtain ⟨nWeight, hWeight⟩ := eventually_atTop.mp (eventually_canonical_leaf_weight_bounds hcounts ht hStar)
  refine ⟨C, 0, max nSummary nWeight, ?_⟩
  intro n hn₀ hn hJ mode hMode b W _ hb
  let level := serverLeafLevel t b
  have hLevel : level < depth := server_leaf_level_lt_clog ht b
  have hSummaryBounds := hSummary n ((le_max_left ..).trans hn₀) mode W b hb
  have hWeightBounds := hWeight n ((le_max_right ..).trans hn₀) hJ mode W b hb
  dsimp only
  intro j u hj hu query payload value
  let J := firstTreeStage n
  let N := targetLength J jStar (level + 1)
  let coords := Fintype.card (TableCoordinate u.Alphabet (lagrangeQueryDictionary jStar))
  let TS := canonicalLeafSummaryTime j jStar N coords (canonicalSelectorProviderTime n jStar level)
  let TW := canonicalLeafWeightInitTime J jStar level +
    canonicalDecodingWeightPreparationCost level (3 * (level + 1) + canonicalLeafWeightRowTime n jStar level)
  have hJpos : 1 ≤ J := by omega
  have hTS : (TS : ℝ) ≤ (2 : ℝ) ^ (Csummary * (J : ℝ) ^ (2 * level + 3)) :=
    canonical_leaf_summary_time_le hcounts hStar hJ hLevel u hj.le (hb.selector.cost level le_rfl)
  have hTW : (TW : ℝ) ≤ (2 : ℝ) ^ (Cweight * (J : ℝ) ^ (2 * level + 3)) :=
    canonical_leaf_weight_time_le hcounts hStar hJ hLevel
  refine ⟨_, canonical_leaf_occupied_time_le (jStar := jStar) hJpos hLevel.le hTS hTW, ?_⟩
  exact canonical_leaf_occupied_execBounded tower trunc hStar ht hcounts hn hJ mode hMode b hb
    hSummaryBounds hWeightBounds u hj hu query payload value

end DesignPIR.Lib.TreeServers
