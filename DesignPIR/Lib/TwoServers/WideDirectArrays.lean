import DesignPIR.Lib.TwoServers.DirectArraySetup
import DesignPIR.Lib.TwoServers.WideServerFold

/-! # Consume the exact per-pair arrays in the wide direct server -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM

/-- Array preparation uses the wide bank, with its output exposed through the narrow
scan interface. It preserves the initialized database, packed query and answer prefix. -/
def WideDirectPairArrayPrepareSpec {r n jStar : ℕ} (bank : Fin 64 → Fin r)
    (W L time : ℕ) (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2) (db : Bits n)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (prepare : Code Basis.standard r) : Prop :=
  let N := scannedPairs (firstTreeStage n) jStar
  let base := serverOutputHeader true W n jStar + 1
  let input := [n, b.val] ++ pack W q ++ pack W db
  let value := directContribution hjStar hJ T db q
  ∀ (k : Fin N) (s : Data r), ContributionRegs k.val N base (s.comap bank) →
    ServerInputInvariant true W n jStar input (s.comap bank) →
    Block.HoldsList base (pack W (contributionPrefix value k.val)) s.mem →
    ∃ x, ExecBounded W L prepare s x time ∧ ContributionRegs k.val N base (x.comap bank) ∧
      ServerInputInvariant true W n jStar input (x.comap bank) ∧
      Block.HoldsList base (pack W (contributionPrefix value k.val)) x.mem ∧
      match pairAt (canonicalPairIndex hjStar hJ T) k with
      | none => x.regs (bank 4) = 0 ∧ x.regs (bank 3) = (emptyAnswerCoord (firstTreeStage n)).val
      | some p => x.regs (bank 4) = 1 ∧
        x.regs (bank 3) =
          (TwoBuild.answerCoord (firstTreeStage n) (tabulationCoordinate T.dataValid.labels_valid p)).val ∧
        DirectPairArrays W L T p q (x.comap bank)

/-- Attach the established argument setup and bounded scan to the wide array producer. -/
noncomputable def wideDirectArrayContributionCode {r : ℕ} (bank : Fin 64 → Fin r)
    (jStar : ℕ) (prepare : Code Basis.standard r) : Code Basis.standard r :=
  .seq prepare ((directPairContributionCode jStar directArrayFinishCode).rename bank)

set_option maxHeartbeats 850000 in
/-- One completed array preparation gives the exact direct contribution with the
same address frontier, database, and packed answer prefix. -/
theorem wideDirectArrayContributionCode_spec {r W L n jStar time : ℕ}
    (bank : Fin 64 → Fin r) (hbank : Function.Injective bank)
    (hjStar : 1 ≤ jStar) (hJ : jStar < firstTreeStage n)
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (b : Fin 2) (db : Bits n)
    (q : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (prepare : Code Basis.standard r) (hW : 0 < W) (hTable : terminalTableSize jStar ≤ W)
    (hn : Fits W n) (hfit : Fits W (serverOutputHeader true W n jStar))
    (hbelow : serverOutputHeader true W n jStar ≤ L)
    (hprep : WideDirectPairArrayPrepareSpec bank W L time hjStar hJ T b db q prepare) :
    WideServerContributionSpecBounded bank true W L n jStar
      (directPreparedCost jStar (fun _ => time + 9) n) _
      ([n, b.val] ++ pack W q ++ pack W db) (directContribution hjStar hJ T db q)
      (wideDirectArrayContributionCode bank jStar prepare) := by
  intro i s hi hs hI hp
  let k : Fin (scannedPairs (firstTreeStage n) jStar) := ⟨i, hi⟩
  let base := serverOutputHeader true W n jStar + 1
  let N := scannedPairs (firstTreeStage n) jStar
  let input := [n, b.val] ++ pack W q ++ pack W db
  let value := directContribution hjStar hJ T db q
  obtain ⟨x, he, hx, hxI, hxp, hready⟩ := hprep k s hs hI hp
  let P (z : Data 64) : Prop :=
    ContributionRegs i N base z ∧ ServerInputInvariant true W n jStar input z ∧
      Block.HoldsList base (pack W (contributionPrefix value i)) z.mem ∧
      z.regs 3 = (value i).1.val ∧ z.regs 4 = (value i).2.val
  have hscan : ∃ z, ExecBounded W L (directPairContributionCode jStar directArrayFinishCode)
      (x.comap bank) z (9 + (directPairScanSteps jStar n (truncationBlocks (firstTreeStage n) jStar) + 2)) ∧
      P z := by
    obtain ⟨a, ha, haR, haI, haP, haCoord, haData⟩ :=
      directArrayFinishCode_execBounded hjStar hJ T b db q hW hfit hbelow k
        (x.comap bank) hx hxI hxp hready
    obtain ⟨z, hz, hzValue, hzMem, hzFrame⟩ :=
      directPairPreparedCode_execBounded hW hTable hn haR.increment_eq haData
    have hregs (r : Fin 64) (hlo : 10 ≤ r.val) (hhi : r.val ≤ 22) :
        z.regs r = a.regs r := hzFrame r (by omega) (by rintro rfl; omega)
    have hzR : ContributionRegs i N base z :=
      ⟨(hzFrame 0 (by decide) (by decide)).trans haR.index_eq,
        (hzFrame 1 (by decide) (by decide)).trans haR.limit_eq,
        (hzFrame 2 (by decide) (by decide)).trans haR.base_eq,
        (hzFrame 5 (by decide) (by decide)).trans haR.increment_eq⟩
    have hzI : ServerInputInvariant true W n jStar input z :=
      ⟨haI.saved.of_metadata_frame hregs, fun a ha => (congrFun hzMem a).trans (haI.readOnly a ha)⟩
    have hzP : Block.HoldsList base (pack W (contributionPrefix value i)) z.mem := by rwa [hzMem]
    exact ⟨z, ha.seq hz, hzR, hzI, hzP,
      (hzFrame 3 (by decide) (by decide)).trans haCoord, hzValue⟩
  obtain ⟨y, hy, ⟨hyR, hyI, hyp, hyCoord, hyValue⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) hbank (Q := P) hscan
  refine ⟨y, (he.seq hy).mono ?_, hyR, hyI, hyp, hyCoord, hyValue⟩
  dsimp only [directPreparedCost]
  omega

end DesignPIR.Lib.TwoServers
