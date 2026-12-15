import DesignPIR.Lib.TwoServers.PreprocessFold
import DesignPIR.Lib.TwoMain.ServerInputs

/-! # The frozen preprocessing bound from a region callback -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- Preprocessing work left to a region callback. The callback runs on an input containing
the original database and advances the canonical padded storage by one candidate region. -/
def CanonicalPrepEmitter (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (emit : Code Basis.standard 64) (cost : ℕ → ℕ) (k n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    ∀ (b : Fin 2) (db : Bits n),
      let T := TwoBuild.canonicalTruncation truncation hjStar hJ
      PrepRegionSpec W n jStar (cost n) _ ([n, b.val] ++ pack W db)
        (canonicalStoragePrefix hjStar hJ T db) emit

set_option maxHeartbeats 1000000 in
/-- Any region callback satisfying the canonical output and work specifications gives
the preprocessing role of the fixed two-server scheme. -/
theorem canonicalPrepWithin_of_emitter (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {emit : Code Basis.standard 64}
    {cost : ℕ → ℕ} {k n₀ : ℕ} {K : ℝ}
    (hcallback : CanonicalPrepEmitter truncation jStar hjStar emit cost k n₀)
    (hcost : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
      truncationBlocks (firstTreeStage n) jStar) :
    ∃ k' n', ∀ n ≥ n',
      let P := TwoBuild.scheme truncation n jStar hjStar
      PrepWithin (prepFoldProgram jStar emit) k' P
        ⌊(max K 0 + 4) * (P.dlen 0 : ℝ) * Real.logb 2 n⌋₊ := by
  let kset := max 3 (storageStride jStar + 1) + 6
  obtain ⟨nset, hsmall, hset⟩ := eventually_prep_setup_fits jStar hjStar
  obtain ⟨ntime, htime⟩ := eventually_atTop.mp (eventually_prepFold_steps_le jStar hjStar K cost hcost)
  let N := max nset (max n₀ ntime)
  refine ⟨max kset k, N, fun n hn => ?_⟩
  have hnset : nset ≤ n := (le_max_left _ _).trans hn
  have hn0 : n₀ ≤ n := ((le_max_left _ _).trans (le_max_right nset _)).trans hn
  have hnt : ntime ≤ n := ((le_max_right _ _).trans (le_max_right nset _)).trans hn
  have htwo : 2 ≤ n := hsmall.trans hnset
  have hmin : logWidth kset n ≤ logWidth kset n := le_rfl
  have hJ := (hset n hnset hmin).2.2.2.2.2
  let T := TwoBuild.canonicalTruncation truncation hjStar hJ
  let s := TwoBuild.paddedStorage n jStar (TwoBuild.summaries T) T.dataValid.labels_valid
    (TwoBuild.canonicalAddress hjStar hJ T)
  dsimp only
  rw [TwoBuild.scheme_eq_padded truncation n jStar hjStar hJ]
  intro b W hW
  have hWset : logWidth kset n ≤ W := (logWidth_mono (le_max_left _ _) le_rfl).trans hW
  have hWcall : logWidth k n ≤ W := (logWidth_mono (le_max_right _ _) le_rfl).trans hW
  obtain ⟨hwidth, hsize, hscan, hpad, haddr, _⟩ := hset n hnset hWset
  have hfitI : Fits W (n + 2) :=
    hsize.of_le ((show n + 2 ≤ 2 * n by omega).trans (le_max_left _ _))
  have hfB : Fits W b.val := hfitI.of_le (by have := b.isLt; omega)
  change (∀ db, InputFits W (prepInput (TwoBuild.storageScheme s) b W db)) ∧ _
  refine ⟨TwoMain.prep_input_fits _ b hwidth hfB hfitI, ?_⟩
  intro db w hw _
  subst w
  let input := prepInput (TwoBuild.storageScheme s) b W db
  have hmem : (Data.init input : Data 64).mem 1 = n := by
    rw [Data.init_mem_succ]
    rfl
  have hdata : input.length + 1 ≤ prepOutputHeader W n :=
    (prepInput_length_eq_header (TwoBuild.storageScheme s) b db hwidth).le
  obtain ⟨steps, he, hsteps⟩ := prepFoldProgram_executesList emit
    (canonicalStoragePrefix hjStar hJ T db) hwidth htwo hjStar hJ.le hmem hdata
    (padded_length_eq _ _) (canonicalStoragePrefix_zero hjStar hJ T db) hsize hscan hpad haddr
    (hcallback n hn0 hJ W hWcall b db)
  have heFinal := canonicalStoragePrefix_complete hjStar hJ T db ▸ he
  exact ⟨steps, heFinal, hsteps.trans (htime n hnt)⟩

end DesignPIR.Lib.TwoServers
