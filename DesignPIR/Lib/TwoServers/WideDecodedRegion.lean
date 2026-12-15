import DesignPIR.Lib.TwoServers.PrepDecodedRegion
import DesignPIR.Lib.TwoServers.WidePreprocess

/-! # Reuse the prepared-region routines after a wider path decoder -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- The region decoder may keep private parser and field arithmetic registers.
The table generator sees the decoded geometry and weights in its original bank. -/
def WideRegionDecodeSpec {r n jStar : ℕ} (bank : Fin 64 → Fin r)
    (W time : ℕ) (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (db : Bits n)
    (input : List ℕ) (decode : Code Basis.standard r) : Prop :=
  let N := scannedPairs (firstTreeStage n) jStar
  let base := prepOutputBase W n
  ∀ (k : Fin N) (s : Data r), ContributionRegs k.val N base (s.comap bank) →
    PrepInputInvariant W n jStar input (s.comap bank) →
    Block.HoldsList base (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) s.mem →
    ∃ x, ExecWithin W decode s x time ∧ ContributionRegs k.val N base (x.comap bank) ∧
      PrepInputInvariant W n jStar input (x.comap bank) ∧
      Block.HoldsList base (pack W (canonicalStoragePrefix hjStar hJ T db k.val)) x.mem ∧
      match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs (bank 4) = 0
      | some p => x.regs (bank 4) = 1 ∧ DecodedRegionData T W p (x.comap bank)

/-- Use the same table construction, tabulation, and packed region copy as the narrow fold. -/
noncomputable def wideDecodedRegionCode {r : ℕ} (bank : Fin 64 → Fin r)
    (jStar : ℕ) (decode : Code Basis.standard r) : Code Basis.standard r :=
  .seq decode <|
    ((prepDecodedTablesCode jStar).seq emitPreparedRegionCode).rename bank

set_option maxHeartbeats 1000000 in
theorem wideDecodedRegionCode_spec {r W n jStar time : ℕ}
    (bank : Fin 64 → Fin r) (hbank : Function.Injective bank)
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (b : Fin 2) (decode : Code Basis.standard r)
    (hw : RegionWorkspace W n jStar) (hn : Fits W n)
    (hdecode : WideRegionDecodeSpec bank W time hjStar hJ T db ([n, b.val] ++ pack W db) decode) :
    WidePrepRegionSpec bank W n jStar (preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar time))
      _ ([n, b.val] ++ pack W db) (canonicalStoragePrefix hjStar hJ T db)
      (wideDecodedRegionCode bank jStar decode) := by
  intro i s hi hs hI hp
  let k : Fin (scannedPairs (firstTreeStage n) jStar) := ⟨i, hi⟩
  let input := [n, b.val] ++ pack W db
  obtain ⟨x, he, hx, hxI, hxp, hready⟩ := hdecode k s hs hI hp
  obtain ⟨y, hy, ⟨hyRegs, hyI, hyP⟩, _⟩ := ExecWithin.rename_post (x := x) hbank
    (Q := fun z => ContributionRegs k.val (scannedPairs (firstTreeStage n) jStar)
      (prepOutputBase W n) z ∧ PrepInputInvariant W n jStar input z ∧
      Block.HoldsList (prepOutputBase W n)
        (pack W (canonicalStoragePrefix hjStar hJ T db (k.val + 1))) z.mem) (by
      obtain ⟨a, ha, haR, haI, haP, haData⟩ :=
        prepDecodedTablesCode_exec hjStar hJ T db b hw hn k (x.comap bank) hx hxI hxp hready
      obtain ⟨z, hz, hzR, hzI, hzP⟩ :=
        emitPreparedRegionCode_exec hjStar hJ T db input k a haR haI haP haData
      exact ⟨z, ha.seq hz, hzR, hzI, hzP⟩)
  refine ⟨y, (he.seq hy).mono ?_, hyRegs, hyI, hyP⟩
  dsimp [preparedRegionSteps, prepDecodedRegionSteps]
  omega

/-- The wider decoder is chosen independently of the input size and admitted word width. -/
def CanonicalWideRegionDecode {r : ℕ} (bank : Fin 64 → Fin r)
    (truncation : Legacy.Statements.prop_truncation) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    (decode : Code Basis.standard r) (cost : ℕ → ℕ) (k n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, ∀ hJ : jStar < firstTreeStage n, ∀ W, logWidth k n ≤ W →
    ∀ (b : Fin 2) (db : Bits n),
      let T := TwoBuild.canonicalTruncation truncation hjStar hJ
      WideRegionDecodeSpec bank W (cost n) hjStar hJ T db ([n, b.val] ++ pack W db) decode

/-- A width-uniform decoder and the standard table workspace give the wide emitter. -/
theorem canonicalWidePrepEmitter_of_decode {r : ℕ} (bank : Fin 64 → Fin r)
    (hbank : Function.Injective bank) (truncation : Legacy.Statements.prop_truncation)
    {jStar : ℕ} (hjStar : 1 ≤ jStar) {decode : Code Basis.standard r}
    {cost : ℕ → ℕ} {k n₀ : ℕ}
    (hdecode : CanonicalWideRegionDecode bank truncation jStar hjStar decode cost k n₀) :
    ∃ k' n', WideCanonicalPrepEmitter bank truncation jStar hjStar
      (wideDecodedRegionCode bank jStar decode)
      (fun n => preparedRegionSteps n jStar (prepDecodedRegionSteps n jStar (cost n))) k' n' := by
  obtain ⟨N, _, hW⟩ := eventually_prepRegionWorkspace jStar hjStar
  refine ⟨max k (prepRegionWidth jStar), max n₀ N, fun n hn hJ W hwidth b db => ?_⟩
  have hk := (logWidth_mono (le_max_left k (prepRegionWidth jStar)) (le_rfl : n ≤ n)).trans hwidth
  have hk' := (logWidth_mono (le_max_right k (prepRegionWidth jStar)) (le_rfl : n ≤ n)).trans hwidth
  obtain ⟨_, hsize, _, hw⟩ := hW n (le_of_max_le_right hn) hk'
  have hfit : Fits W n := hsize.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  exact wideDecodedRegionCode_spec bank hbank hjStar hJ _ db b decode hw hfit
    (hdecode n (le_of_max_le_left hn) hJ W hk b db)

end DesignPIR.Lib.TwoServers
