import DesignPIR.Lib.TwoServers.CanonicalRegions
import DesignPIR.Lib.TwoServers.PrepSetup
import DesignPIR.Lib.TwoServers.ServerFold
import DesignPIR.Lib.TwoServers.ServerCost

/-! # The online-independent preprocessing loop and final padded output -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Filter

/-- The region callback retains the preprocessing metadata and the original database words. -/
structure PrepInputInvariant (W n jStar : ℕ) (input : List ℕ) (x : Data 64) : Prop where
  saved : PrepRegisters W n jStar x
  readOnly : ∀ a < prepOutputHeader W n, x.mem a = (Data.init input : Data 64).mem a

/-- One preprocessing callback is responsible for advancing the packed output by one region. -/
def PrepRegionSpec (W n jStar T len : ℕ) (input : List ℕ) (written : ℕ → Bits len)
    (emit : Code Basis.standard 64) : Prop :=
  let base := prepOutputBase W n
  let N := scannedPairs (firstTreeStage n) jStar
  ∀ i (s : Data 64), i < N → ContributionRegs i N base s →
    PrepInputInvariant W n jStar input s →
    Block.HoldsList base (pack W (written i)) s.mem →
      ∃ x, ExecWithin W emit s x T ∧ ContributionRegs i N base x ∧
        PrepInputInvariant W n jStar input x ∧
        Block.HoldsList base (pack W (written (i + 1))) x.mem

private def prepFoldBody (emit : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq emit (.op (Op.bin .add 0 0 5))

/-- Initialize, produce each region's packed bits, and write the resulting list length. -/
def prepFoldCode (jStar : ℕ) (emit : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq (prepSetupCode jStar) <|
    .seq (.loop (.lt 0 1) (prepFoldBody emit)) (.op (.store 22 19))

def prepFoldProgram (jStar : ℕ) (emit : Code Basis.standard 64) : Program Basis.standard 64 :=
  (prepFoldCode jStar emit).program 22

def prepFoldSteps (n jStar T : ℕ) : ℕ :=
  prepSetupSteps n jStar + scannedPairs (firstTreeStage n) jStar * (T + 3) + 4

/-- Any routine producing the prescribed next region suffices for the native preprocessing
execution, including the list header and the final halt. -/
theorem prepFoldProgram_executesList {W n jStar T len : ℕ} {input : List ℕ}
    (emit : Code Basis.standard 64) (written : ℕ → Bits len)
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hx : (Data.init input : Data 64).mem 1 = n)
    (hinput : input.length + 1 ≤ prepOutputHeader W n)
    (hlen : len = payloadLength false n jStar) (hzero : written 0 = fun _ => 0)
    (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (hpad : Fits W (payloadLength false n jStar)) (haddr : Fits W (prepScratchBase W n jStar))
    (hemit : PrepRegionSpec W n jStar T len input written emit) :
    ∃ steps, ExecutesList W (prepFoldProgram jStar emit) (.init input)
        (pack W (written (scannedPairs (firstTreeStage n) jStar))) steps ∧
      steps ≤ prepFoldSteps n jStar T := by
  let base := prepOutputBase W n
  let N := scannedPairs (firstTreeStage n) jStar
  let I := PrepInputInvariant W n jStar input
  let P := fun i x => ContributionRegs i N base x ∧ I x ∧
    Block.HoldsList base (pack W (written i)) x.mem
  obtain ⟨s, hs, hregs, hsave, hmem⟩ := prepSetupCode_exec hW hn hj hJ hx hsize hscan hpad haddr
  have hinit : P 0 s := by
    refine ⟨hregs, ⟨hsave, fun a _ => congrFun hmem a⟩, ?_⟩
    rw [hzero, hmem]
    exact holds_zero_after_input hinput
  have hcount : Fits W N := hscan.of_le (le_max_right _ _)
  have hbody (x : Data 64) (hp : P (x.regs 0) x) (hi : x.regs 0 < N) :
      ∃ y, ExecWithin W (prepFoldBody emit) x y (T + 1) ∧ P (x.regs 0 + 1) y ∧
        y.regs 0 = x.regs 0 + 1 := by
    let i := x.regs 0
    obtain ⟨z, hz, hzregs, hzI, hzp⟩ := hemit i x hi hp.1 hp.2.1 hp.2.2
    let y := z.set 0 (i + 1)
    have hfit : Fits W (i + 1) := hcount.of_le (Nat.succ_le_of_lt hi)
    have hinc : Exec W (.op (Op.bin .add 0 0 5) : Code Basis.standard 64) z y 1 := by
      have he : z.regs 0 + z.regs 5 = i + 1 := by rw [hzregs.index_eq, hzregs.increment_eq]
      simpa only [BinOp.eval, he] using (Exec.bin (f := .add) (d := 0) (i := 0) (j := 5) (x := z)
        (by change Fits W (z.regs 0 + z.regs 5); rwa [he]))
    have hyreg : ContributionRegs (i + 1) N base y := by
      constructor <;> simp [y, Data.set, hzregs.limit_eq, hzregs.base_eq, hzregs.increment_eq, N, base]
    have hframe (a : Fin 64) (ha : 10 ≤ a.val) (ha' : a.val ≤ 22) : y.regs a = z.regs a := by
      have hne : a ≠ 0 := by rintro rfl; contradiction
      simp [y, Data.set, hne]
    exact ⟨y, hz.seq hinc.within, ⟨hyreg, ⟨hzI.saved.of_frame hframe, hzI.readOnly⟩, hzp⟩,
      hyreg.index_eq⟩
  obtain ⟨t, ht, htP, _⟩ := ExecWithin.loop_count (N := N) (index := 0) (limit := 1) P
    (fun _ h => h.1.limit_eq) hbody (x := s) (by rw [hregs.index_eq]; exact Nat.zero_le _)
    (by rw [hregs.index_eq]; exact hinit)
  rw [hregs.index_eq, Nat.sub_zero] at ht
  have hwords : t.regs 19 = (pack W (written N)).length := by
    rw [htP.2.1.saved.outputWords_eq, RamKit.length_pack hW, hlen]
  obtain ⟨y, hy, hyhdr, hresult⟩ := finishPackedOutput_exec htP.2.1.saved.header_eq hwords htP.2.2
  have hfit : Fits W (y.regs 22 + (pack W (written N)).length) := by
    rw [hyhdr, RamKit.length_pack hW, hlen]
    apply haddr.of_le
    unfold prepScratchBase prepOutputBase
    omega
  have hout : outputList y.mem (y.regs 22) = pack W (written N) := by rwa [hyhdr]
  obtain ⟨steps, hsteps, hex⟩ := hs.seq (ht.seq hy.within)
  have he := hex.executesList 22 (by rwa [hout])
  rw [hout] at he
  simp only [show T + 1 + 2 = T + 3 by omega] at hsteps
  exact ⟨steps + 1, he, by dsimp [prepFoldSteps, N] at *; omega⟩

/-- A constant times the region size times the block count pays for the preprocessing loop. -/
theorem eventually_prepFold_steps_le (jStar : ℕ) (hjStar : 1 ≤ jStar) (K : ℝ) (cost : ℕ → ℕ)
    (hcost : ∀ᶠ n : ℕ in atTop, (cost n : ℝ) ≤ K * (regionBits (firstTreeStage n) jStar : ℝ) *
      truncationBlocks (firstTreeStage n) jStar) :
    ∀ᶠ n : ℕ in atTop, prepFoldSteps n jStar (cost n) ≤
      ⌊(max K 0 + 4) * (TwoBuild.paddedLength (firstTreeStage n) jStar : ℝ) * Real.logb 2 n⌋₊ := by
  filter_upwards [hcost, eventually_pair_work_le_slack jStar 1 12,
    DepirT.tendsto_firstTreeStage.eventually_ge_atTop jStar, eventually_ge_atTop (2 : ℕ)]
    with n hT hsetup hJ hn
  let J := firstTreeStage n
  let B := regionBits J jStar
  let D := TwoBuild.paddedLength J jStar
  let d := truncationBlocks J jStar
  let N := scannedPairs J jStar
  let L := Real.logb 2 n
  let K' := max K 0
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast regionBits_pos J jStar
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (J - jStar))
  have hL : (d : ℝ) ≤ L := truncationBlocks_le_logb hn hjStar hJ
  have hK : 0 ≤ K' := le_max_right ..
  have hN : (N : ℝ) * B ≤ D := by exact_mod_cast scannedPairs_mul_regionBits_le J jStar
  have hdD : (2 : ℝ) ^ d ≤ D := by
    change (2 : ℝ) ^ d ≤ (TwoBuild.paddedLength J jStar : ℝ)
    rw [TwoBuild.paddedLength, padded_length_eq]
    norm_cast
    apply Nat.pow_le_pow_right Nat.zero_lt_two
    have hs : 1 ≤ storageStride jStar := by unfold storageStride; omega
    simpa only [one_mul] using Nat.mul_le_mul_right d hs
  have hinit : (prepSetupSteps n jStar + 4 : ℝ) ≤ D := by
    have hpre : prepSetupSteps n jStar + 4 ≤ serverSetupSteps n jStar + 4 := by
      unfold prepSetupSteps serverSetupSteps
      omega
    apply le_trans _ hdD
    apply le_trans _ hsetup
    rw [pow_one, show (12 : ℝ) * (J : ℝ) = ((12 * J : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hpre.trans (server_setup_steps_le hn hjStar hJ)
  have htime : (cost n + 3 : ℝ) ≤ (K' + 3) * B * d := by
    have hleft : (cost n : ℝ) ≤ K' * B * d :=
      hT.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
    have hright : (3 : ℝ) ≤ 3 * B * d := by
      calc
        3 ≤ 3 * (B : ℝ) := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hd
    nlinarith only [hleft, hright]
  have hloop : (N : ℝ) * (cost n + 3) ≤ (K' + 3) * D * L := by
    calc
      _ ≤ (N : ℝ) * ((K' + 3) * B * d) := mul_le_mul_of_nonneg_left htime (by positivity)
      _ = (K' + 3) * ((N : ℝ) * B) * d := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hN (by positivity)) hL (by positivity) (by positivity)
  have hinit' : (prepSetupSteps n jStar + 4 : ℝ) ≤ D * L :=
    hinit.trans (le_mul_of_one_le_right (by positivity) (hd.trans hL))
  apply Nat.le_floor
  unfold prepFoldSteps
  push_cast
  change (prepSetupSteps n jStar : ℝ) + (N : ℝ) * (cost n + 3) + 4 ≤ (K' + 4) * D * L
  linarith only [hloop, hinit']

end DesignPIR.Lib.TwoServers
