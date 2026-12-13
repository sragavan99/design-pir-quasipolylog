import DesignPIR.Lib.TwoServers.ScanCount
import DesignPIR.Lib.TwoServers.StoredLength
import DesignPIR.Lib.TwoServers.FoldContributions
import DesignPIR.Lib.TwoClient.Sizes
import DesignPIR.Lib.RamKit.PackedLayout

/-! # Initialize the shared server scan from the input header and logical lengths -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM Summaries

/-- The payload after the query is either the packed original database or the padded storage. -/
def payloadLength (fromDatabase : Bool) (n jStar : ℕ) : ℕ :=
  if fromDatabase then n else 2 ^ (storageStride jStar * truncationBlocks (firstTreeStage n) jStar)

/-- The input starts with its list length, then the record count and the server index. -/
def serverPayloadBase (W n : ℕ) : ℕ :=
  3 + RamKit.packedWordCount W (TwoClient.queryLength (firstTreeStage n))

/-- The output list begins immediately after the input. -/
def serverOutputHeader (fromDatabase : Bool) (W n jStar : ℕ) : ℕ :=
  serverPayloadBase W n + RamKit.packedWordCount W (payloadLength fromDatabase n jStar)

/-- Stable registers supplying the query and payload layout to a contribution callback. -/
structure ServerRegisters (fromDatabase : Bool) (W n jStar : ℕ) (x : Data 64) : Prop where
  count_eq : x.regs 10 = n
  stage_eq : x.regs 11 = firstTreeStage n
  query_eq : x.regs 12 = TwoClient.queryLength (firstTreeStage n)
  answer_eq : x.regs 13 = TwoClient.answerLength (firstTreeStage n)
  blocks_eq : x.regs 14 = truncationBlocks (firstTreeStage n) jStar
  path_eq : x.regs 15 = pathCodeLength (firstTreeStage n) jStar
  shared_eq : x.regs 16 = (2 * jStar + 3) * truncationBlocks (firstTreeStage n) jStar
  payload_eq : x.regs 17 = payloadLength fromDatabase n jStar
  payloadBase_eq : x.regs 18 = serverPayloadBase W n
  answerWords_eq : x.regs 19 = RamKit.packedWordCount W (TwoClient.answerLength (firstTreeStage n))
  scratch_eq : x.regs 20 = serverOutputHeader fromDatabase W n jStar + 1 +
    RamKit.packedWordCount W (TwoClient.answerLength (firstTreeStage n))
  header_eq : x.regs 22 = serverOutputHeader fromDatabase W n jStar

theorem ServerRegisters.of_frame {mode W n jStar} {x y : Data 64}
    (h : ServerRegisters mode W n jStar x)
    (hf : ∀ i : Fin 64, 10 ≤ i.val → y.regs i = x.regs i) :
    ServerRegisters mode W n jStar y :=
  ⟨(hf _ (by decide)).trans h.count_eq, (hf _ (by decide)).trans h.stage_eq,
    (hf _ (by decide)).trans h.query_eq, (hf _ (by decide)).trans h.answer_eq,
    (hf _ (by decide)).trans h.blocks_eq, (hf _ (by decide)).trans h.path_eq,
    (hf _ (by decide)).trans h.shared_eq, (hf _ (by decide)).trans h.payload_eq,
    (hf _ (by decide)).trans h.payloadBase_eq, (hf _ (by decide)).trans h.answerWords_eq,
    (hf _ (by decide)).trans h.scratch_eq, (hf _ (by decide)).trans h.header_eq⟩

theorem ServerRegisters.of_metadata_frame {mode W n jStar} {x y : Data 64}
    (h : ServerRegisters mode W n jStar x)
    (hf : ∀ i : Fin 64, 10 ≤ i.val → i.val ≤ 22 → y.regs i = x.regs i) :
    ServerRegisters mode W n jStar y :=
  ⟨(hf _ (by decide) (by decide)).trans h.count_eq, (hf _ (by decide) (by decide)).trans h.stage_eq,
    (hf _ (by decide) (by decide)).trans h.query_eq, (hf _ (by decide) (by decide)).trans h.answer_eq,
    (hf _ (by decide) (by decide)).trans h.blocks_eq, (hf _ (by decide) (by decide)).trans h.path_eq,
    (hf _ (by decide) (by decide)).trans h.shared_eq, (hf _ (by decide) (by decide)).trans h.payload_eq,
    (hf _ (by decide) (by decide)).trans h.payloadBase_eq, (hf _ (by decide) (by decide)).trans h.answerWords_eq,
    (hf _ (by decide) (by decide)).trans h.scratch_eq, (hf _ (by decide) (by decide)).trans h.header_eq⟩

private def clientSizesBank : Fin 16 → Fin 64 :=
  ![10, 11, 32, 33, 34, 35, 36, 37, 38, 39, 12, 13, 40, 41, 42, 43]

private def scanCountBank : Fin 11 → Fin 64 :=
  ![11, 32, 15, 14, 33, 34, 35, 36, 37, 16, 1]

private def paddedLengthBank : Fin 16 → Fin 64 :=
  ![32, 11, 33, 34, 35, 36, 37, 38, 39, 40, 12, 13, 41, 17, 42, 43]

def serverCountsCode (fromDatabase : Bool) (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (.op (.const 10 1)) <|
  .seq (.op (.load 10 10)) <|
  .seq (TwoClient.clientSizesCode.rename clientSizesBank) <|
  .seq ((scanCountCode jStar).rename scanCountBank) <|
    if fromDatabase then .op (.copy 17 10) else (paddedLengthCode jStar).rename paddedLengthBank

private def serverAddressesCode : Code Basis.standard 64 :=
  .seq (RamKit.packedWordCountCode 18 12 32 33 34) <|
  .seq (RamKit.packedWordCountCode 22 17 32 33 34) <|
  .seq (RamKit.packedWordCountCode 19 13 32 33 34) <|
  .seq (.op (.const 34 3)) <|
  .seq (.op (Op.bin .add 18 34 18)) <|
  .seq (.op (Op.bin .add 22 18 22)) <|
  .seq (.op (.const 5 1)) <|
  .seq (.op (Op.bin .add 2 22 5)) <|
  .seq (.op (Op.bin .add 20 2 19))
       (.op (.const 0 0))

def serverSetupCode (fromDatabase : Bool) (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (serverCountsCode fromDatabase jStar) serverAddressesCode

def serverSetupSteps (n jStar : ℕ) : ℕ :=
  TwoClient.clientSizesSteps n + 13 * (firstTreeStage n - jStar) + 54

theorem serverCountsCode_exec {fromDatabase : Bool} {W n jStar : ℕ} {x : Data 64}
    (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n) (hx : x.mem 1 = n)
    (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (hpayload : Fits W (payloadLength fromDatabase n jStar)) :
    ∃ y, ExecWithin W (serverCountsCode fromDatabase jStar) x y
        (TwoClient.clientSizesSteps n + 13 * (firstTreeStage n - jStar) + 23) ∧
      y.regs 1 = scannedPairs (firstTreeStage n) jStar ∧
      y.regs 10 = n ∧ y.regs 11 = firstTreeStage n ∧
      y.regs 12 = TwoClient.queryLength (firstTreeStage n) ∧
      y.regs 13 = TwoClient.answerLength (firstTreeStage n) ∧
      y.regs 14 = truncationBlocks (firstTreeStage n) jStar ∧
      y.regs 15 = pathCodeLength (firstTreeStage n) jStar ∧
      y.regs 16 = (2 * jStar + 3) * truncationBlocks (firstTreeStage n) jStar ∧
      y.regs 17 = payloadLength fromDatabase n jStar ∧ y.mem = x.mem := by
  let J := firstTreeStage n
  have hJq : J ≤ J ^ 2 := by
    rw [pow_two]
    by_cases h : J = 0
    · simp [h]
    · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
  have hsmall : Fits W J := hscan.of_le ((by omega : J ≤ 8 * J ^ 2 + 8).trans (le_max_left _ _))
  have h1 : Fits W 1 := hsmall.of_le (hj.trans hJ)
  let x1 := x.set 10 1
  let x2 := x1.set 10 n
  have hcst : Exec W (.op (.const 10 1) : Code Basis.standard 64) x x1 1 := Exec.const h1
  have hl : x1.mem (x1.regs 10) = n := by simp [x1, Data.set, hx]
  have hload : Exec W (.op (.load 10 10) : Code Basis.standard 64) x1 x2 1 := by
    simpa only [hl] using (Exec.load (w := W) (x := x1) (d := 10) (a := 10))
  have hinput : (x2.comap clientSizesBank).regs 0 = n := by
    change x2.regs 10 = n
    simp [x2, Data.set]
  obtain ⟨a, ha, ⟨hma, hna, hja, _, hqa, haa⟩, _⟩ := ExecWithin.rename_post
    (by decide : Function.Injective clientSizesBank)
    (TwoClient.client_sizes_code_exec (x2.comap clientSizesBank) hn hinput hsize)
  change a.regs 10 = n at hna
  change a.regs 11 = J at hja
  change a.regs 12 = TwoClient.queryLength J at hqa
  change a.regs 13 = TwoClient.answerLength J at haa
  obtain ⟨b, hb, ⟨hjb, hpb, hdb, hsb, hnb, hmb⟩, hfb⟩ := ExecWithin.rename_post
    (by decide : Function.Injective scanCountBank) (scanCountCode_execWithin
      (x := a.comap scanCountBank) (show (a.comap scanCountBank).regs 0 = J from hja) hj hJ hscan)
  change b.regs 11 = J at hjb
  change b.regs 15 = pathCodeLength J jStar at hpb
  change b.regs 14 = truncationBlocks J jStar at hdb
  change b.regs 16 = (2 * jStar + 3) * truncationBlocks J jStar at hsb
  change b.regs 1 = scannedPairs J jStar at hnb
  have hb10 := (hfb 10 (by decide)).trans hna
  have hb12 := (hfb 12 (by decide)).trans hqa
  have hb13 := (hfb 13 (by decide)).trans haa
  have hbmem : b.mem = x.mem := hmb.trans hma
  cases fromDatabase with
  | true =>
    let c := b.set 17 (b.regs 10)
    have hc : Exec W (.op (.copy 17 10) : Code Basis.standard 64) b c 1 := Exec.copy
    refine ⟨c, ?_, ?_⟩
    · unfold serverCountsCode
      exact (hcst.within.seq (hload.within.seq (ha.seq (hb.seq hc.within)))).mono (by omega)
    · simp [c, Data.set, hnb, hb10, hjb, hb12, hb13, hdb, hpb, hsb, hbmem, payloadLength, J]
  | false =>
    have hpad : Fits W (2 ^ (storageStride jStar * truncationBlocks J jStar)) := hpayload
    obtain ⟨c, hc, ⟨hpc, hqc, hac, hmc, hjc⟩, hfc⟩ := Exec.rename_post
      (by decide : Function.Injective paddedLengthBank)
      (paddedLengthCode_exec (x := b.comap paddedLengthBank)
        (show (b.comap paddedLengthBank).regs 1 = J from hjb) hJ hsmall hpad)
    refine ⟨c, ?_, hfc 1 (by decide) |>.trans hnb, hfc 10 (by decide) |>.trans hb10,
      hjc, hqc.trans hb12, hac.trans hb13, hfc 14 (by decide) |>.trans hdb,
      hfc 15 (by decide) |>.trans hpb, hfc 16 (by decide) |>.trans hsb, hpc, hmc.trans hbmem⟩
    · unfold serverCountsCode
      exact (hcst.within.seq (hload.within.seq (ha.seq (hb.seq hc.within)))).mono (by simp [J]; omega)

theorem serverPackedWordCount_exec {W : ℕ} {x : Data 64} {dst len : Fin 64}
    (hinj : Function.Injective ![dst, len, 32, 33, 34]) (hW : 0 < W) (hfit : Fits W (x.regs len)) :
    ∃ y, ExecWithin W (RamKit.packedWordCountCode dst len 32 33 34) x y 8 ∧
      y.regs dst = RamKit.packedWordCount W (x.regs len) ∧ y.mem = x.mem ∧
      ∀ i : Fin 64, i.val < 32 → i ≠ dst → y.regs i = x.regs i := by
  obtain ⟨y, he, hd, hl, hm, hf⟩ := RamKit.packed_word_count_code_exec_within hinj hW hfit
  refine ⟨y, he, hd, hm, fun i hi hid => ?_⟩
  by_cases hil : i = len
  · subst i
    exact hl
  · exact hf i hid hil (fun h => by subst i; contradiction)
      (fun h => by subst i; contradiction) (fun h => by subst i; contradiction)

/-- Set up the input and output geometry while leaving the query and payload unchanged.
The initial packed answer consists of the zero words past the end of the input list. -/
theorem serverSetupCode_exec {fromDatabase : Bool} {W n jStar : ℕ} {x : Data 64}
    (hW : 0 < W) (hn : 2 ≤ n) (hj : 1 ≤ jStar) (hJ : jStar ≤ firstTreeStage n)
    (hx : x.mem 1 = n) (hsize : Fits W (TwoClient.clientSizesWordBound n))
    (hscan : Fits W (max (8 * firstTreeStage n ^ 2 + 8) (scannedPairs (firstTreeStage n) jStar)))
    (haddress : Fits W (4 + TwoClient.queryLength (firstTreeStage n) +
      payloadLength fromDatabase n jStar + TwoClient.answerLength (firstTreeStage n))) :
    ∃ y, ExecWithin W (serverSetupCode fromDatabase jStar) x y (serverSetupSteps n jStar) ∧
      ContributionRegs 0 (scannedPairs (firstTreeStage n) jStar)
        (serverOutputHeader fromDatabase W n jStar + 1) y ∧
      ServerRegisters fromDatabase W n jStar y ∧ y.mem = x.mem := by
  let J := firstTreeStage n
  let qlen := TwoClient.queryLength J
  let alen := TwoClient.answerLength J
  let plen := payloadLength fromDatabase n jStar
  let qw := RamKit.packedWordCount W qlen
  let pw := RamKit.packedWordCount W plen
  let aw := RamKit.packedWordCount W alen
  have ha (v : ℕ) (hv : v ≤ 4 + qlen + plen + alen) : Fits W v := haddress.of_le hv
  obtain ⟨s, hs, hs1, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hsm⟩ :=
    serverCountsCode_exec hn hj hJ hx hsize hscan (ha plen (by omega))
  have hq : Fits W (s.regs 12) := hs12 ▸ ha qlen (by omega)
  obtain ⟨a, hae, ha18, ham, haf⟩ := serverPackedWordCount_exec
    (x := s) (dst := 18) (len := 12) (by decide) hW hq
  have hp : Fits W (a.regs 17) := by
    rw [haf 17 (by decide) (by decide), hs17]
    exact ha plen (by omega)
  obtain ⟨b, hbe, hb22, hbm, hbf⟩ := serverPackedWordCount_exec
    (x := a) (dst := 22) (len := 17) (by decide) hW hp
  have hal : Fits W (b.regs 13) := by
    rw [hbf 13 (by decide) (by decide), haf 13 (by decide) (by decide), hs13]
    exact ha alen (by omega)
  obtain ⟨c, hce, hc19, hcm, hcf⟩ := serverPackedWordCount_exec
    (x := b) (dst := 19) (len := 13) (by decide) hW hal
  have hf (i : Fin 64) (hi : i.val ≤ 17) : c.regs i = s.regs i := by
    have hlt : i.val < 32 := by omega
    have hne (j : Fin 64) (hj : 17 < j.val) : i ≠ j := by
      rintro rfl
      omega
    rw [hcf i hlt (hne _ (by decide)), hbf i hlt (hne _ (by decide)), haf i hlt (hne _ (by decide))]
  have hc18 : c.regs 18 = qw := by
    rw [hcf 18 (by decide) (by decide), hbf 18 (by decide) (by decide), ha18, hs12]
  have hc22 : c.regs 22 = pw := by
    rw [hcf 22 (by decide) (by decide), hb22, haf 17 (by decide) (by decide), hs17]
  have hc19' : c.regs 19 = aw := by
    rw [hc19, hbf 13 (by decide) (by decide), haf 13 (by decide) (by decide), hs13]
  have hqle : qw ≤ qlen := RamKit.packed_word_count_le hW qlen
  have hple : pw ≤ plen := RamKit.packed_word_count_le hW plen
  have hale : aw ≤ alen := RamKit.packed_word_count_le hW alen
  have h0 : Fits W 0 := ha _ (by omega)
  have h1 : Fits W 1 := ha _ (by omega)
  have h3 : Fits W 3 := ha _ (by omega)
  have h18 : Fits W (3 + qw) := ha _ (by omega)
  have h22 : Fits W (3 + qw + pw) := ha _ (by omega)
  have h2 : Fits W (3 + qw + pw + 1) := ha _ (by omega)
  have h20 : Fits W (3 + qw + pw + 1 + aw) := ha _ (by omega)
  have htail : ∃ y, Exec W
      (.seq (.op (.const 34 3)) <|
      .seq (.op (Op.bin .add 18 34 18)) <|
      .seq (.op (Op.bin .add 22 18 22)) <|
      .seq (.op (.const 5 1)) <|
      .seq (.op (Op.bin .add 2 22 5)) <|
      .seq (.op (Op.bin .add 20 2 19))
         (.op (.const 0 0)) : Code Basis.standard 64) c y 7 ∧
      ContributionRegs 0 (scannedPairs J jStar) (3 + qw + pw + 1) y ∧
      ServerRegisters fromDatabase W n jStar y ∧ y.mem = x.mem := by
    have hmem : c.mem = x.mem := hcm.trans (hbm.trans (ham.trans hsm))
    wram_exec [hc18, hc22, hc19', h3, h18, h22, h1, h2, h20, h0]
    constructor
    · constructor <;> simp [Data.set, hf, hs1, J]
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmem⟩
      all_goals simp [Data.set, hf, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hc19',
        serverPayloadBase, serverOutputHeader, J, qlen, alen, plen, qw, pw, aw]
  obtain ⟨y, hy, hregs, hsave, hmem⟩ := htail
  refine ⟨y, ?_, hregs, hsave, hmem⟩
  exact hs.seq (hae.seq (hbe.seq (hce.seq hy.within)))

private theorem isRegOnly_rename {r s : ℕ} (f : Fin r → Fin s) {c : Code Basis.standard r}
    (h : IsRegOnlyCode c) : IsRegOnlyCode (c.rename f) := by
  induction c with
  | op o => cases o <;> exact h
  | seq _ _ iha ihb | branch _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | loop _ _ ih => exact ih h
  | rand => exact h

private theorem serverCounts_tail_isRegOnly (fromDatabase : Bool) (jStar : ℕ) :
    IsRegOnlyCode (.seq (TwoClient.clientSizesCode.rename clientSizesBank) <|
      .seq ((scanCountCode jStar).rename scanCountBank) <|
        if fromDatabase then (.op (.copy 17 10) : Code Basis.standard 64)
        else (paddedLengthCode jStar).rename paddedLengthBank) := by
  refine ⟨by decide, isRegOnly_rename _ (scanCountCode_isRegOnly _), ?_⟩
  cases fromDatabase with
  | true => trivial
  | false =>
    apply isRegOnly_rename
    unfold paddedLengthCode
    repeat' constructor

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

/-- Setup reads the record count at address 1. All other instructions operate on registers. -/
theorem serverSetupCode_execBounded_of_execWithin {fromDatabase : Bool} {W L jStar M : ℕ}
    {x y : Data 64} (hL : 1 < L) (hW : 0 < W)
    (h : ExecWithin W (serverSetupCode fromDatabase jStar) x y M) :
    ExecBounded W L (serverSetupCode fromDatabase jStar) x y M := by
  obtain ⟨steps, hsteps, he⟩ := h
  refine ⟨steps, hsteps, ?_⟩
  unfold serverSetupCode at he ⊢
  cases he with
  | seq hs ha =>
    exact .seq (bounded_const_load hL (fits_one hW.ne')
      (serverCounts_tail_isRegOnly fromDatabase jStar) hs)
      (.of_exec_regOnly (by decide) ha)

end DesignPIR.Lib.TwoServers
