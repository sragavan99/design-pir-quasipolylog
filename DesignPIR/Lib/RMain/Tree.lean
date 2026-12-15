import DesignPIR.Lib.RMain.Common
import DesignPIR.Lib.RProbes.Two
import DesignPIR.Lib.RProbes.Tree
import DesignPIR.Lib.RTreeTime.Contracts
import DesignPIR.Lib.RTreeTime.Shape
import DesignPIR.Lib.TreeMain.Bounds

/-! Assemble the timed tree on the common layout at the least admissible stage. -/

namespace DesignPIR.Lib.RMain

open Cslib.WordRAM DesignPIR.WordRAM Filter RTimingFacts RTreeTime

/-- The time and probe bounds and the ordered layout hold for the same fixed tree scheme. -/
def TreeTimed {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) : Prop :=
  let depth := Nat.clog 2 (t + 1)
  let jStar := TreeBuild.leastStage t ε hε
  let α := DepirT.storageExponent depth jStar
  let Ccomm := DepirT.commCoefficient depth jStar
  ∃ (Cclient Kserver Kprep KclientAddr KstoredAddr : ℝ) (degree rQ rR rS rP rL : ℕ)
    (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
    (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
    (pL : Program Basis.standard rL) (n₀ : ℕ), 2 ≤ n₀ ∧
    ∀ n ≥ n₀, ∃ (hn : 2 ≤ n) (hJ : depth * jStar < firstTreeStage n),
      let hStar := TreeBuild.leastStage_pos t ε hε
      let P := TREE n t jStar hn ht hStar hJ
      let L := treeLayout n t jStar hn ht hStar hJ
      let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
      let clientB := clientAddressBound P.toPIRScheme.comm KclientAddr degree
      let storedB := storedAddressBound n P.dlen KstoredAddr
      P.DepirTConclusion α ε Ccomm ((t + 1 : ℕ) * ((2 : ℝ) ^ α)) 2 ∧
      P.FollowsCanonicalTree L ε ∧ P.LeafProbeBounds L ε 2 ∧
      ClientQueryWithinAddressBound pQ P clientB clientTime ∧
      ClientReconstructWithinAddressBound pR P clientB clientTime ∧
      ServerWithinAddressBound pS P storedB ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
      PrepWithinAddressBound pP P storedB ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
      LengthsWithinAddressBound pL P storedB clientTime

set_option maxHeartbeats 1500000 in
theorem treeTimed_of_party_bounds (hCounts : Statements.lem_depir_counts)
    {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (hCanonical : TreeCanonical)
    {Kclient KclientAddr Klengths : ℝ} {degree : ℕ}
    (hClient : TreeClientPrograms Kclient KclientAddr degree ht (TreeBuild.leastStage_pos t ε hε))
    (hPrep : TreePrepPrograms ht (TreeBuild.leastStage_pos t ε hε))
    (hOnline : TreeOnlinePrograms ht hε)
    (hLengths : TreeLengthsPrograms Klengths ht (TreeBuild.leastStage_pos t ε hε)) :
    TreeTimed ht hε := by
  let depth := Nat.clog 2 (t + 1)
  let jStar := TreeBuild.leastStage t ε hε
  let α := DepirT.storageExponent depth jStar
  let Ccomm := DepirT.commCoefficient depth jStar
  let Kmax := max Kclient Klengths
  let Cclient := Ccomm + (⌈Kmax * (t : ℝ) * 2 ^ jStar⌉₊ : ℝ) + 4
  obtain ⟨rQ, rR, pQ, pR, hClient⟩ := hClient
  obtain ⟨Kprep, KpAddr, rP, pP, hPrep⟩ := hPrep
  obtain ⟨Cserver, KsAddr, rS, pS, hOnline⟩ := hOnline
  obtain ⟨KlAddr, rL, pL, hLengths⟩ := hLengths
  obtain ⟨nProbe, hnProbe, hProbe⟩ := RProbes.tree_probe_bounds hCounts ht hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((RTreeTime.eventually_tree_range ht hε).and (TreeMain.eventually_chosen_leaf_work_le hCounts t hε Cserver))
  let KstoredAddr := max KpAddr (max KsAddr KlAddr)
  refine ⟨Cclient, 2, Kprep, KclientAddr, KstoredAddr, degree, rQ, rR, rS, rP, rL,
    pQ, pR, pS, pP, pL, max nProbe n₀, by omega, fun n hn => ?_⟩
  obtain ⟨⟨hn₄, hRange⟩, hWork⟩ := hn₀ n (le_of_max_le_right hn)
  obtain ⟨hn₂, hJ, hConclusion, hLeafProbes⟩ := hProbe n (le_of_max_le_left hn)
  have hStar := TreeBuild.leastStage_pos t ε hε
  let P := TREE n t jStar hn₂ ht hStar hJ
  let m := 2 * depth + 1
  have hm : 1 ≤ m := by simp [m]
  have hComm : (P.toPIRScheme.comm : ℝ) ≤ (2 : ℝ) ^ (Ccomm * loglog n ^ m) :=
    hConclusion.2.2.1
  have hClientBudget := TreeMain.tree_client_time_le (t := t) (jStar := jStar) hn₄ hm
    (le_max_left Kclient Klengths) hComm
  have hLengthsBudget := TreeMain.tree_client_time_le (t := t) (jStar := jStar) hn₄ hm
    (le_max_right Kclient Klengths) hComm
  obtain ⟨hq, hr⟩ := hClient hn₂ hJ
  refine ⟨hn₂, hJ, hConclusion,
    ⟨jStar, least_timing_stage t ε hε, hRange, hCanonical hn₂ ht hStar hJ⟩, hLeafProbes,
    RAddr.runsWithinAddressBound_mono hq le_rfl hClientBudget,
    RAddr.runsWithinAddressBound_mono hr le_rfl hClientBudget, ?_,
    RAddr.runsWithinAddressBound_mono (hPrep hn₂ hJ)
      (storedAddressBound_mono n P.dlen (le_max_left _ _)) le_rfl,
    RAddr.runsWithinAddressBound_mono (hLengths hn₂ hJ)
      (storedAddressBound_mono n P.dlen ((le_max_right KsAddr KlAddr).trans (le_max_right _ _)))
      hLengthsBudget⟩
  intro b
  obtain ⟨ℓ, hDepth, _⟩ := tree_leaf_bounds hn₂ ht hStar hJ b
  exact RAddr.runsWithinAddressBound_mono (hOnline hn₂ hRange b ℓ hDepth)
    (storedAddressBound_mono n P.dlen ((le_max_left KsAddr KlAddr).trans (le_max_right _ _)))
    (Nat.floor_le_floor (hWork ℓ))

set_option maxHeartbeats 1200000 in
/-- The depth-one case uses the same two-server construction at `min 1 ε`. -/
theorem thm_depir_t_of_treeTimed (hTwo : Statements.thm_depir_two)
    (hTree : ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε), TreeTimed ht hε) :
    Statements.thm_depir_t := by
  intro t ht ε hε
  by_cases hOne : t = 1
  · subst t
    obtain ⟨_, Ccomm, Cclient, KclientAddr, degree, hTwo⟩ := hTwo
    obtain ⟨α, Kstorage, Kanswer, Kserver, Kprep, KstoredAddr, rQ, rR, rS, rP, rL,
      pQ, pR, pS, pP, pL, n₀, _, hn₀, hTwo⟩ :=
      hTwo (min 1 ε) (lt_min one_pos hε) (min_le_left _ _)
    refine ⟨α, Ccomm + 1, Kstorage, max Kanswer 0, Cclient, max Kserver 0, Kprep,
      KclientAddr, KstoredAddr, degree, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL, max n₀ 4,
      hn₀.trans (le_max_left _ _), fun n hn => ?_⟩
    obtain ⟨P, hc, hCanonical, hq, hr, hs, hp, hl⟩ := hTwo n (le_of_max_le_left hn)
    have hn₄ := le_of_max_le_right hn
    have hDepth : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
    refine ⟨P, ?_⟩
    simp only [hDepth]
    refine ⟨RProbes.depirTConclusion_of_two hn₄ (min_le_right _ _) hc, fun _ => hCanonical,
      fun h => by omega, hq, hr, fun b => ?_, hp, hl⟩
    exact RAddr.runsWithinAddressBound_mono (hs b) le_rfl
      (Nat.floor_le_floor (TreeMain.mul_rpow_le_max_zero (by omega) (min_le_right _ _)))
  · have ht₂ : 2 ≤ t := by omega
    obtain ⟨Cclient, Kserver, Kprep, KclientAddr, KstoredAddr, degree, rQ, rR, rS, rP, rL,
      pQ, pR, pS, pP, pL, n₀, hn₀, hTree⟩ := hTree ht₂ hε
    let depth := Nat.clog 2 (t + 1)
    let jStar := TreeBuild.leastStage t ε hε
    let α := DepirT.storageExponent depth jStar
    refine ⟨α, DepirT.commCoefficient depth jStar, (t + 1 : ℕ) * ((2 : ℝ) ^ α), 2,
      Cclient, Kserver, Kprep, KclientAddr, KstoredAddr, degree, rQ, rR, rS, rP, rL,
      pQ, pR, pS, pP, pL, n₀, hn₀, fun n hn => ?_⟩
    obtain ⟨hn₂, hJ, hC, hCanonical, hLeaf, hQ, hR, hS, hP, hL⟩ := hTree n hn
    exact ⟨TREE n t jStar hn₂ ht₂ (TreeBuild.leastStage_pos t ε hε) hJ, hC,
      fun ht₁ => (hOne ht₁).elim, fun _ => ⟨_, hCanonical, hLeaf⟩, hQ, hR, hS, hP, hL⟩

end DesignPIR.Lib.RMain
