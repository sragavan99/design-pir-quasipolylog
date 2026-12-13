import DesignPIR.Lib.TreeMain.Assembly
import DesignPIR.Lib.TreeMain.Bounds

/-! Assemble the uniform party programs on the family of per-leaf schemes. -/

namespace DesignPIR.Lib.TreeMain

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- Assemble the timed conclusion for a fixed family once its programs meet the leaf,
preprocessing, and client budgets. The family can require a stage inequality to be defined. -/
theorem timed_tree_of_programs {t : ℕ} {R : ℕ → Prop}
    (F : ∀ n, R n → PreprocessedPIRScheme n (t + 1))
    (hcounts : Statements.lem_depir_counts) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ᶠ n in atTop, R n) {α Ccomm Kstorage Kanswer : ℝ}
    (hconclusion : ∀ᶠ n in atTop, ∀ hn : R n, (F n hn).DepirTConclusion α ε Ccomm Kstorage Kanswer)
    (hclient :
      let jStar := TreeBuild.leastStage t ε hε
      ∃ (Kclient : ℝ) (rQ rR : ℕ) (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
        (kC : ℕ), ∀ᶠ n in atTop, ∀ hn : R n,
        let P := F n hn
        let time := ⌊Kclient * (t : ℝ) * 2 ^ jStar * (firstTreeStage n : ℝ) ^ 2 *
            P.toPIRScheme.comm⌋₊
        ClientQueryWithin pQ kC P time ∧ ClientReconstructWithin pR kC P time)
    (hserver :
      let jStar := TreeBuild.leastStage t ε hε
      ∃ (Cserver : ℝ) (rS : ℕ) (pS : Program Basis.standard rS) (kS : ℕ),
        ∀ᶠ n in atTop, ∀ hn : R n, let P := F n hn
        ∀ b : Fin (t + 1), ∃ ℓ : Fin (Nat.clog 2 (t + 1)),
          let J := firstTreeStage n
          let I := (depirLevelBounds J jStar (ℓ.val + 1)).componentCount
          RunsWithin pS kS n (serverInput P b) (fun W a => pack W (P.answer b (P.prep b a.1) a.2))
            ⌊(I : ℝ) * (2 : ℝ) ^ (Cserver * (J : ℝ) ^ (2 * ℓ.val + 3))⌋₊)
    (hprep :
      ∃ (Kprep : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (kP : ℕ),
        ∀ᶠ n in atTop, ∀ hn : R n,
        let P := F n hn
        ∀ b, RunsWithin pP kP n (prepInput P b) (fun W x => pack W (P.prep b x))
          ⌊Kprep * (P.dlen b : ℝ) * Real.logb 2 n⌋₊)
    (hlengths :
      let jStar := TreeBuild.leastStage t ε hε
      ∃ (Klengths : ℝ) (rL : ℕ) (pL : Program Basis.standard rL) (kL : ℕ),
        ∀ᶠ n in atTop, ∀ hn : R n,
        let P := F n hn
        LengthsWithin pL kL P ⌊Klengths * (t : ℝ) * 2 ^ jStar *
          (firstTreeStage n : ℝ) ^ 2 * P.toPIRScheme.comm⌋₊) :
    ∃ (Cclient Kserver Kprep : ℝ) (rQ rR rS rP rL : ℕ)
      (pQ : Program Basis.standard rQ) (pR : Program Basis.standard rR)
      (pS : Program Basis.standard rS) (pP : Program Basis.standard rP)
      (pL : Program Basis.standard rL) (k kC n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ hn : R n,
        let P := F n hn
        let depth := Nat.clog 2 (t + 1)
        let clientTime := ⌊(2 : ℝ) ^ (Cclient * loglog n ^ (2 * depth + 1))⌋₊
        P.DepirTConclusion α ε Ccomm Kstorage Kanswer ∧
        ClientQueryWithin pQ kC P clientTime ∧
        ClientReconstructWithin pR kC P clientTime ∧
        ServerWithin pS k P ⌊Kserver * (n : ℝ) ^ ε⌋₊ ∧
        PrepWithin pP k P ⌊Kprep * (n : ℝ) ^ α * Real.logb 2 n⌋₊ ∧
        LengthsWithin pL k P clientTime := by
  let jStar := TreeBuild.leastStage t ε hε
  let depth := Nat.clog 2 (t + 1)
  obtain ⟨Kclient, rQ, rR, pQ, pR, kC, hclient⟩ := hclient
  obtain ⟨Cserver, rS, pS, kS, hserver⟩ := hserver
  obtain ⟨Kprep, rP, pP, kP, hprep⟩ := hprep
  obtain ⟨Klengths, rL, pL, kL, hlengths⟩ := hlengths
  let Cclient := Ccomm + (⌈max Kclient Klengths * (t : ℝ) * 2 ^ jStar⌉₊ : ℝ) + 4
  have hbudget := eventually_chosen_leaf_work_le hcounts t hε Cserver
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (hR.and (hconclusion.and (hclient.and (hserver.and (hprep.and (hlengths.and hbudget))))))
  refine ⟨Cclient, 2, max Kprep 0 * Kstorage, rQ, rR, rS, rP, rL, pQ, pR, pS, pP, pL,
    max kS (max kP kL), kC, max n₀ 4, by omega, fun n hn => ?_⟩
  obtain ⟨hvalid, hconcl, hclients, hserve, hprepare, hLength, hleaf⟩ := hn₀ n (le_of_max_le_left hn)
  let P := F n hvalid
  obtain ⟨hQ, hReconstruct⟩ := hclients hvalid
  let m := 2 * depth + 1
  have hm : 1 ≤ m := by simp [m]
  have hn₄ : 4 ≤ n := le_of_max_le_right hn
  have h1 : _ := tree_client_time_le (t := t) (jStar := jStar) hn₄ hm
    (le_max_left Kclient Klengths) (hconcl hvalid).2.2.1
  have h2 : _ := tree_client_time_le (t := t) (jStar := jStar) hn₄ hm
    (le_max_right Kclient Klengths) (hconcl hvalid).2.2.1
  refine ⟨hvalid, hconcl hvalid, TwoMain.runsWithin_mono hQ le_rfl h1,
    TwoMain.runsWithin_mono hReconstruct le_rfl h1,
    serverWithin_of_leaf_work (le_max_left kS (max kP kL)) (hserve hvalid) hleaf, ?_,
    TwoMain.runsWithin_mono (hLength hvalid) (by omega) h2⟩
  intro b
  exact TwoMain.runsWithin_mono
    (prepWithin_of_storage (show 2 ≤ n by omega) (hconcl hvalid) (hprepare hvalid) b)
    (by omega) le_rfl

end DesignPIR.Lib.TreeMain
