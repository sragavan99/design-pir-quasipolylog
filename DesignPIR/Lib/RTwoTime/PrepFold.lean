
import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.RTwoTime.PrepRegionSpec

/-! The legacy padded preprocessing fold with strict memory and output certificates. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoServers

private theorem isRegOnly_rename {r s : ℕ} (f : Fin r → Fin s) {c : Code Basis.standard r}
    (h : IsRegOnlyCode c) : IsRegOnlyCode (c.rename f) := by
  induction c with
  | op o => cases o <;> exact h
  | seq _ _ iha ihb | branch _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | loop _ _ ih => exact ih h
  | rand => exact h

private theorem bounded_const_load {r W L m : ℕ} {reg : Fin r}
    {body : Code Basis.standard r} {x y : Data r}
    (hL : 1 < L) (hOne : Fits W 1) (hbody : IsRegOnlyCode body)
    (h : Exec W (.seq (.op (.const reg 1)) (.seq (.op (.load reg reg)) body)) x y m) :
    ExecBoundedExact W L (.seq (.op (.const reg 1)) (.seq (.op (.load reg reg)) body)) x y m := by
  cases h with
  | seq hConst hRest =>
    cases hConst with
    | op hc =>
      rw [Op.eval_const, Data.put_of_fits hOne] at hc
      cases Option.some.inj hc
      cases hRest with
      | seq hLoad hExec =>
        cases hLoad with
        | op hl =>
          have hb : (Op.load (B := Basis.standard) reg reg).BoundedAccess L (x.set reg 1) := by
            simpa [Op.BoundedAccess, Data.set] using hL
          exact .seq (.op trivial (by rw [Op.eval_const, Data.put_of_fits hOne]))
            (.seq (.op hb hl) (.of_exec_regOnly hbody hExec))

private theorem prepSetupCode_execBounded_of_execWithin {W L jStar M : ℕ}
    {x y : Data 64} (hL : 1 < L) (hW : 0 < W)
    (h : ExecWithin W (prepSetupCode jStar) x y M) :
    ExecBounded W L (prepSetupCode jStar) x y M := by
  obtain ⟨steps, hsteps, he⟩ := h
  refine ⟨steps, hsteps, ?_⟩
  unfold prepSetupCode at he ⊢
  cases he with
  | seq hs ha =>
    refine .seq ?_ (.of_exec_regOnly ?_ ha)
    · unfold serverCountsCode at hs ⊢
      apply bounded_const_load hL (Nat.one_lt_two_pow hW.ne') _ hs
      refine ⟨isRegOnly_rename _ (by decide), isRegOnly_rename _ (scanCountCode_isRegOnly _), ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      exact isRegOnly_rename _ (by unfold paddedLengthCode; trivial)
    · unfold RamKit.packedWordCountCode
      trivial

/-- Run the legacy region fold with a bounded emitter and an already normalized input. -/
theorem widePrepFoldCode_execBounded {r W L n jStar T len : ℕ} {input : List ℕ}
    (bank : Fin 64 → Fin r) (hbank : Function.Injective bank)
    (emit : Code Basis.standard r) (written : ℕ → Bits len)
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    {initial : Data r} (hmemInit : initial.mem = (Data.init input : Data r).mem)
    (hx : initial.mem 1 = n)
    (hinput : input.length + 1 ≤ prepOutputHeader W n)
    (hlen : len = payloadLength false n jStar) (hzero : written 0 = fun _ => 0)
    (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (hpad : Fits W (payloadLength false n jStar)) (haddr : Fits W (prepScratchBase W n jStar))
    (hL : prepScratchBase W n jStar ≤ L)
    (hemit : WidePrepRegionSpecBounded bank W L n jStar T len input written emit) :
    ∃ y steps, ExecBoundedExact W L (widePrepFoldCode bank jStar emit) initial y steps ∧
      steps + 1 ≤ prepFoldSteps n jStar T ∧
      outputList y.mem (y.regs (bank 22)) =
        pack W (written (scannedPairs (firstTreeStage n) jStar)) ∧
      y.regs (bank 22) + (pack W (written (scannedPairs (firstTreeStage n) jStar))).length < L := by
  let base := prepOutputBase W n
  let N := scannedPairs (firstTreeStage n) jStar
  let I (x : Data r) := PrepInputInvariant W n jStar input (x.comap bank)
  let P (i : ℕ) (x : Data r) := ContributionRegs i N base (x.comap bank) ∧ I x ∧
    Block.HoldsList base (pack W (written i)) x.mem
  have h1L : 1 < L := by
    unfold prepScratchBase prepOutputBase prepOutputHeader at hL
    omega
  obtain ⟨t, ht, hTregs, hTsave, hTmem⟩ :=
    prepSetupCode_exec (x := initial.comap bank) hW hn hj hJ hx hsize hscan hpad haddr
  obtain ⟨s, hs, ⟨hregs, hsave, hmem⟩, _⟩ := TreeMain.execBounded_rename_post (x := initial) hbank
    (Q := fun z => ContributionRegs 0 N base z ∧ PrepRegisters W n jStar z ∧ z.mem = initial.mem)
    ⟨t, prepSetupCode_execBounded_of_execWithin h1L hW ht, hTregs, hTsave, hTmem⟩
  change s.mem = initial.mem at hmem
  have hinit : P 0 s := by
    refine ⟨hregs, ⟨hsave, fun a _ => congrFun (hmem.trans hmemInit) a⟩, ?_⟩
    rw [hzero, hmem, hmemInit]
    exact holds_zero_after_input hinput
  have hsIndex : s.regs (bank 0) = 0 := hregs.index_eq
  have hcount : Fits W N := hscan.of_le (le_max_right _ _)
  let body := Code.seq emit (.op (.bin .add (bank 0) (bank 0) (bank 5)))
  have hbody (x : Data r) (hp : P (x.regs (bank 0)) x) (hi : x.regs (bank 0) < N) :
      ∃ y, ExecBounded W L body x y (T + 1) ∧ P (x.regs (bank 0) + 1) y ∧
        y.regs (bank 0) = x.regs (bank 0) + 1 := by
    let i := x.regs (bank 0)
    obtain ⟨z, hz, hzregs, hzI, hzp⟩ := hemit i x hi hp.1 hp.2.1 hp.2.2
    let y := z.set (bank 0) (i + 1)
    have hfit : Fits W (i + 1) := hcount.of_le (Nat.succ_le_of_lt hi)
    have hinc : ExecBounded W L (.op (.bin .add (bank 0) (bank 0) (bank 5))) z y 1 := by
      have he : z.regs (bank 0) + z.regs (bank 5) = i + 1 :=
        congrArg₂ (· + ·) hzregs.index_eq hzregs.increment_eq
      simpa only [BinOp.eval, he] using (ExecBounded.bin (L := L) (f := .add) (d := bank 0) (i := bank 0)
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
    exact ⟨y, hz.seq hinc, ⟨hyreg, ⟨hzI.saved.of_frame hframe, hzI.readOnly⟩, hzp⟩, hyreg.index_eq⟩
  obtain ⟨t, ht, htP, _⟩ := TreeMain.execBounded_loop_count (N := N) (index := bank 0) (limit := bank 1) (body := body) P
    (fun _ h => h.1.limit_eq) hbody (x := s) (by rw [hsIndex]; exact Nat.zero_le _)
    (by rw [hsIndex]; exact hinit)
  rw [hsIndex, Nat.sub_zero] at ht
  have hheader : t.regs (bank 22) = prepOutputHeader W n := htP.2.1.saved.header_eq
  have hwords : t.regs (bank 19) = (pack W (written N)).length := by
    rw [RamKit.length_pack hW, hlen]
    exact htP.2.1.saved.outputWords_eq
  obtain ⟨y, hy, hyhdr, hresult⟩ := finishPackedOutput_exec hheader hwords htP.2.2
  have hAddr : t.regs (bank 22) < L := by
    rw [hheader]
    unfold prepScratchBase prepOutputBase at hL
    omega
  have hyB : ExecBounded W L (.op (.store (bank 22) (bank 19)) : Code Basis.standard r) t y 1 := by
    cases hy with
    | op hy => exact (ExecBoundedExact.op (o := Op.store (B := Basis.standard) (bank 22) (bank 19)) hAddr hy).within
  have hout : outputList y.mem (y.regs (bank 22)) = pack W (written N) := by rwa [hyhdr]
  obtain ⟨steps, hsteps, hex⟩ := hs.seq (ht.seq hyB)
  refine ⟨y, steps, hex, ?_, hout, ?_⟩
  · simp only [show T + 1 + 2 = T + 3 by omega] at hsteps
    dsimp [prepFoldSteps, N] at *
    omega
  · rw [hyhdr, RamKit.length_pack hW, hlen]
    unfold prepScratchBase prepOutputBase at hL
    omega

end DesignPIR.Lib.RTwoTime
