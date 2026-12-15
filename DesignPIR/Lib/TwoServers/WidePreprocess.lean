import DesignPIR.Lib.TwoServers.CanonicalPreprocess

/-! # Preprocessing with a full-width per-region callback -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- A wide callback retains the preprocessing metadata in the designated register bank
and produces the next prefix in the same output layout. -/
def WidePrepRegionSpec {r : ℕ} (bank : Fin 64 → Fin r) (W n jStar T len : ℕ)
    (input : List ℕ) (written : ℕ → Bits len) (emit : Code Basis.standard r) : Prop :=
  let base := prepOutputBase W n
  let N := scannedPairs (firstTreeStage n) jStar
  ∀ i (s : Data r), i < N → ContributionRegs i N base (s.comap bank) →
    PrepInputInvariant W n jStar input (s.comap bank) →
    Block.HoldsList base (pack W (written i)) s.mem →
    ∃ x, ExecWithin W emit s x T ∧ ContributionRegs i N base (x.comap bank) ∧
      PrepInputInvariant W n jStar input (x.comap bank) ∧
      Block.HoldsList base (pack W (written (i + 1))) x.mem

private def widePrepFoldBody {r : ℕ} (bank : Fin 64 → Fin r) (emit : Code Basis.standard r) :
    Code Basis.standard r :=
  .seq emit (.op (.bin .add (bank 0) (bank 0) (bank 5)))

/-- Only setup and the scan control use the designated bank. The callback can use the
whole register file. -/
def widePrepFoldCode {r : ℕ} (bank : Fin 64 → Fin r) (jStar : ℕ) (emit : Code Basis.standard r) :
    Code Basis.standard r :=
  .seq ((prepSetupCode jStar).rename bank) <|
    .seq (.loop (.lt (bank 0) (bank 1)) (widePrepFoldBody bank emit))
      (.op (.store (bank 22) (bank 19)))

def widePrepFoldProgram {r : ℕ} (bank : Fin 64 → Fin r) (jStar : ℕ) (emit : Code Basis.standard r) :
    Program Basis.standard r :=
  (widePrepFoldCode bank jStar emit).program (bank 22)

/-- The preprocessing fold with a wide callback writes the exact packed output
under the same step bound as the 64-register fold. -/
theorem widePrepFoldProgram_executesList {r W n jStar T len : ℕ} {input : List ℕ}
    (bank : Fin 64 → Fin r) (hbank : Function.Injective bank)
    (emit : Code Basis.standard r) (written : ℕ → Bits len)
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hx : (Data.init input : Data r).mem 1 = n)
    (hinput : input.length + 1 ≤ prepOutputHeader W n)
    (hlen : len = payloadLength false n jStar) (hzero : written 0 = fun _ => 0)
    (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (hpad : Fits W (payloadLength false n jStar)) (haddr : Fits W (prepScratchBase W n jStar))
    (hemit : WidePrepRegionSpec bank W n jStar T len input written emit) :
    ∃ steps, ExecutesList W (widePrepFoldProgram bank jStar emit) (.init input)
        (pack W (written (scannedPairs (firstTreeStage n) jStar))) steps ∧
      steps ≤ prepFoldSteps n jStar T := by
  let base := prepOutputBase W n
  let N := scannedPairs (firstTreeStage n) jStar
  let I (x : Data r) := PrepInputInvariant W n jStar input (x.comap bank)
  let P (i : ℕ) (x : Data r) := ContributionRegs i N base (x.comap bank) ∧ I x ∧
    Block.HoldsList base (pack W (written i)) x.mem
  let initial : Data r := .init input
  obtain ⟨s, hs, ⟨hregs, hsave, hmem⟩, _⟩ := ExecWithin.rename_post (x := initial) hbank
    (prepSetupCode_exec (x := initial.comap bank) hW hn hj hJ hx hsize hscan hpad haddr)
  change s.mem = initial.mem at hmem
  have hinit : P 0 s := by
    refine ⟨hregs, ⟨hsave, fun a _ => congrFun hmem a⟩, ?_⟩
    rw [hzero, hmem]
    exact holds_zero_after_input hinput
  have hsIndex : s.regs (bank 0) = 0 := hregs.index_eq
  have hcount : Fits W N := hscan.of_le (le_max_right _ _)
  have hbody (x : Data r) (hp : P (x.regs (bank 0)) x) (hi : x.regs (bank 0) < N) :
      ∃ y, ExecWithin W (widePrepFoldBody bank emit) x y (T + 1) ∧ P (x.regs (bank 0) + 1) y ∧
        y.regs (bank 0) = x.regs (bank 0) + 1 := by
    let i := x.regs (bank 0)
    obtain ⟨z, hz, hzregs, hzI, hzp⟩ := hemit i x hi hp.1 hp.2.1 hp.2.2
    let y := z.set (bank 0) (i + 1)
    have hfit : Fits W (i + 1) := hcount.of_le (Nat.succ_le_of_lt hi)
    have hinc : Exec W (.op (.bin .add (bank 0) (bank 0) (bank 5))) z y 1 := by
      have he : z.regs (bank 0) + z.regs (bank 5) = i + 1 :=
        congrArg₂ (· + ·) hzregs.index_eq hzregs.increment_eq
      simpa only [BinOp.eval, he] using (Exec.bin (f := .add) (d := bank 0) (i := bank 0)
        (j := bank 5) (x := z) (by change Fits W (z.regs (bank 0) + z.regs (bank 5)); rwa [he]))
    have hycomap : y.comap bank = (z.comap bank).set 0 (i + 1) := by
      dsimp only [y]
      rw [Data.comap_set hbank]
    have hyreg : ContributionRegs (i + 1) N base (y.comap bank) := by
      rw [hycomap]
      exact ⟨rfl, hzregs.limit_eq, hzregs.base_eq, hzregs.increment_eq⟩
    have hframe (a : Fin 64) (ha : 10 ≤ a.val) (_ : a.val ≤ 22) :
        (y.comap bank).regs a = (z.comap bank).regs a := by
      have hne : a ≠ 0 := by rintro rfl; contradiction
      rw [hycomap, Data.set_regs_of_ne hne]
    exact ⟨y, hz.seq hinc.within, ⟨hyreg, ⟨hzI.saved.of_frame hframe, hzI.readOnly⟩, hzp⟩, hyreg.index_eq⟩
  obtain ⟨t, ht, htP, _⟩ := ExecWithin.loop_count (N := N) (index := bank 0) (limit := bank 1) P
    (fun _ h => h.1.limit_eq) hbody (x := s) (by rw [hsIndex]; exact Nat.zero_le _)
    (by rw [hsIndex]; exact hinit)
  rw [hsIndex, Nat.sub_zero] at ht
  have hheader : t.regs (bank 22) = prepOutputHeader W n := htP.2.1.saved.header_eq
  have hwords : t.regs (bank 19) = (pack W (written N)).length := by
    rw [RamKit.length_pack hW, hlen]
    exact htP.2.1.saved.outputWords_eq
  obtain ⟨y, hy, hyhdr, hresult⟩ := finishPackedOutput_exec hheader hwords htP.2.2
  have hfit : Fits W (y.regs (bank 22) + (pack W (written N)).length) := by
    rw [hyhdr, RamKit.length_pack hW, hlen]
    apply haddr.of_le
    unfold prepScratchBase prepOutputBase
    omega
  have hout : outputList y.mem (y.regs (bank 22)) = pack W (written N) := by rwa [hyhdr]
  obtain ⟨steps, hsteps, hex⟩ := hs.seq (ht.seq hy.within)
  have he := hex.executesList (bank 22) (by rwa [hout])
  rw [hout] at he
  simp only [show T + 1 + 2 = T + 3 by omega] at hsteps
  exact ⟨steps + 1, he, by dsimp [prepFoldSteps, N] at *; omega⟩

/-- Preprocessing work left to a region callback. The callback runs on an input containing
the original database and advances the canonical padded storage by one candidate region. -/
def WideCanonicalPrepEmitter {r : ℕ} (bank : Fin 64 → Fin r) (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (emit : Code Basis.standard r) (cost : ℕ → ℕ) (k n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    ∀ (b : Fin 2) (db : Bits n),
      let T := TwoBuild.canonicalTruncation truncation hjStar hJ
      WidePrepRegionSpec bank W n jStar (cost n) _ ([n, b.val] ++ pack W db)
        (canonicalStoragePrefix hjStar hJ T db) emit

set_option maxHeartbeats 1000000 in
/-- Any region callback satisfying the canonical output and work specifications gives
the preprocessing role of the fixed two-server scheme. -/
theorem canonicalPrepWithin_of_wide_emitter {r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : Function.Injective bank) (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {emit : Code Basis.standard r}
    {cost : ℕ → ℕ} {k n₀ : ℕ} {K : ℝ}
    (hcallback : WideCanonicalPrepEmitter bank truncation jStar hjStar emit cost k n₀)
    (hcost : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
      truncationBlocks (firstTreeStage n) jStar) :
    ∃ k' n', ∀ n ≥ n',
      let P := TwoBuild.scheme truncation n jStar hjStar
      PrepWithin (widePrepFoldProgram bank jStar emit) k' P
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
  have hmem : (Data.init input : Data r).mem 1 = n := by
    rw [Data.init_mem_succ]
    rfl
  have hdata : input.length + 1 ≤ prepOutputHeader W n :=
    (prepInput_length_eq_header (TwoBuild.storageScheme s) b db hwidth).le
  obtain ⟨steps, he, hsteps⟩ := widePrepFoldProgram_executesList bank hbank emit
    (canonicalStoragePrefix hjStar hJ T db) hwidth htwo hjStar hJ.le hmem hdata
    (padded_length_eq _ _) (canonicalStoragePrefix_zero hjStar hJ T db) hsize hscan hpad haddr
    (hcallback n hn0 hJ W hWcall b db)
  have heFinal := canonicalStoragePrefix_complete hjStar hJ T db ▸ he
  exact ⟨steps, heFinal, hsteps.trans (htime n hnt)⟩

end DesignPIR.Lib.TwoServers
