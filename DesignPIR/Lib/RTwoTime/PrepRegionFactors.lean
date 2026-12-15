import DesignPIR.Lib.RTables.Segments
import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TwoServers.PrepRegionFactors

/-! # Bounded execution of the packed factor table emitter -/

namespace DesignPIR.Lib.RTwoTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.Lib.Tables DesignPIR.Lib.TwoServers
open TwoServers.FactorEmitReg

open private regionFactorStore regionFactorBit regionFactorTable RegionBitRegs RegionTableRegs
  region_factor_bank_ne factor_table_end_le region_factor_bit_exec region_factor_table_exec
  from DesignPIR.Lib.TwoServers.RegionFactors

attribute [local simp] RTables.segmentAddresses RTables.segmentData RTables.stepData_bin
  RTables.stepData_const RTables.stepData_copy RTables.stepData_load RTables.stepData_store
  RTables.stepData_width RTables.boundedAccess_bin RTables.boundedAccess_const
  RTables.boundedAccess_copy RTables.boundedAccess_load RTables.boundedAccess_store
  RTables.boundedAccess_width Data.set_regs_self Data.set_regs_of_ne Data.write_regs Data.set_mem

private abbrev BoundedFactorOracle {r : ℕ} (W L d q μ evalCost : ℕ)
    (oracle : Code Basis.standard r) (slots : RegionFactorOracleRegs r)
    (invariant : Data r → Prop) : Prop :=
  ∀ (z : Data r) (ν : Fin d) (h : Fin (2 ^ μ)) (σ : Fin q), invariant z →
    ∃ z', ExecBounded W L oracle (setFactorArgs slots z ν h σ) z' evalCost

private theorem factor_store_checks {r W L a i : ℕ} {x : Data (r + 16)}
    (ha : x.regs dest = a) (hi : x.regs index = i) (hw : x.regs wordSize = W)
    (hz : x.regs zero = 0) (hb : a + i / W < L) :
    RTables.Checks W L regionFactorStore x (fun _ => True) := by
  apply RTables.Checks.segment
  · by_cases he : i % W = 0 <;>
      simp (disch := exact of_decide_eq_true rfl) only [regionFactorStore, ha, hi, hw, hz,
        Cond.holds_eq, RTables.segmentAddresses, RTables.segmentData, RTables.stepData_bin,
        RTables.stepData_const, RTables.stepData_load, RTables.boundedAccess_bin,
        RTables.boundedAccess_const, RTables.boundedAccess_load, RTables.boundedAccess_store,
        Data.set_regs_self, Data.set_regs_of_ne, BinOp.eval, he, hb,
        ite_eq_left, ite_eq_right, and_true]
  · trivial

private def factorArgsCode {r : ℕ} (slots : RegionFactorOracleRegs r) :
    Code Basis.standard (r + 16) :=
  let blockArg := regionFactorOracleBank r slots.block
  let summaryArg := regionFactorOracleBank r slots.summary
  let letterArg := regionFactorOracleBank r slots.letter
  ram[blockArg ← block; summaryArg ← index / alphabet; letterArg ← index % alphabet]

private theorem factor_bit_checks {r W L d q μ phi scratch scratchWords evalCost j : ℕ}
    {Φ : Fin d → Bits (2 ^ μ * q)} {oracle : Code Basis.standard r}
    {slots : RegionFactorOracleRegs r} {invariant : Data r → Prop}
    (h : RegionFactorSpec W d q μ phi scratch scratchWords evalCost Φ oracle slots invariant)
    (hOutput : phi + d * tableWords W (2 ^ μ * q) ≤ L)
    (hOracle : BoundedFactorOracle W L d q μ evalCost oracle slots invariant)
    (ν : Fin d) {x : Data (r + 16)}
    (hr : RegionBitRegs W q (2 ^ μ * q) ν (phi + ν.val * tableWords W (2 ^ μ * q)) j x)
    (hI : invariant (x.comap (regionFactorOracleBank r))) (hj : j < 2 ^ μ * q)
    (hp : PackedPrefixAt W x (phi + ν.val * tableWords W (2 ^ μ * q)) (Φ ν) j) :
    RTables.Checks W L (regionFactorBit oracle slots) x
      (fun y =>
        RegionBitRegs W q (2 ^ μ * q) ν (phi + ν.val * tableWords W (2 ^ μ * q)) (j + 1) y ∧
        invariant (y.comap (regionFactorOracleBank r)) ∧
        PackedPrefixAt W y (phi + ν.val * tableWords W (2 ^ μ * q)) (Φ ν) (j + 1)) := by
  let F := tableWords W (2 ^ μ * q)
  let a := phi + ν.val * F
  let bank := regionFactorOracleBank r
  have hBank := region_factor_oracle_bank_injective r
  let hh : Fin (2 ^ μ) := ⟨j / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
  let σ : Fin q := ⟨j % q, Nat.mod_lt _ h.alphabet_pos⟩
  have hsafe : RTables.Checks W L (regionFactorBit oracle slots) x (fun _ => True) := by
    rcases hr with ⟨hw, hq, _, hν, ha, hi, h1, h0⟩
    have hFit := h.table_bits_fit.of_le hj.le
    have hDiv := hFit.of_le (Nat.div_le_self j q)
    have hMod := hFit.of_le (Nat.mod_le j q)
    have hargs : ∃ y, Exec W (factorArgsCode slots) x y 3 ∧
        y.comap bank = setFactorArgs slots (x.comap bank) ν hh σ := by
      unfold factorArgsCode
      wram_exec [hν, hi, hq, hDiv, hMod]
      change (((x.set (bank slots.block) ν.val).set (bank slots.summary) (j / q)).set
        (bank slots.letter) (j % q)).comap bank = _
      rw [Data.comap_set hBank, Data.comap_set hBank, Data.comap_set hBank]
      rfl
    obtain ⟨z, hz, harg⟩ := hargs
    have hArgsBound : ExecBounded W L (factorArgsCode slots) x z 3 :=
      ExecBounded.of_execWithin_regOnly ⟨trivial, trivial, trivial⟩ hz.within
    change RTables.Checks W L (appendCode (factorArgsCode slots)
      (.seq (oracle.rename bank) (.seq (.op (.copy bit (bank slots.result))) regionFactorStore))) x _
    refine RTables.Checks.append (RTables.Checks.of_bounded hArgsBound (show z = z from rfl)) ?_
    rintro _ rfl
    have hcall := hOracle (x.comap bank) ν hh σ hI
    rw [← harg] at hcall
    obtain ⟨out, hout, _, hkeep⟩ := TreeMain.execBounded_rename_post hBank
      (Q := fun _ => True) (let ⟨y, hy⟩ := hcall; ⟨y, hy, trivial⟩)
    have keep (i : Fin (r + 16)) (hi' : i.val < 16) : out.regs i = x.regs i := by
      rw [hkeep i (region_factor_bank_ne hi')]
      exact hz.regs_eq ⟨fun hc => region_factor_bank_ne hi' _ (Option.some.inj hc),
        fun hc => region_factor_bank_ne hi' _ (Option.some.inj hc),
        fun hc => region_factor_bank_ne hi' _ (Option.some.inj hc)⟩
    refine RTables.Checks.seq (RTables.Checks.of_bounded hout (show out = out from rfl)) ?_
    rintro _ rfl
    refine RTables.Checks.seq
      (RTables.Checks.segment_state (c := .op (.copy bit (bank slots.result))) trivial) ?_
    rintro _ rfl
    have hpack : (pack W (Φ ν)).length = F := length_pack_eq_table_words h.width_pos
      (Nat.mul_pos (Nat.two_pow_pos _) h.alphabet_pos) _
    have hword := div_lt_length_pack h.width_pos (Φ ν) ⟨j, hj⟩
    rw [hpack] at hword
    have hEnd : a + F ≤ L := (factor_table_end_le ν.isLt).trans hOutput
    exact factor_store_checks
      ((Data.set_regs_of_ne (by exact of_decide_eq_true rfl) _).trans
        ((keep dest (by exact of_decide_eq_true rfl)).trans ha))
      ((Data.set_regs_of_ne (by exact of_decide_eq_true rfl) _).trans
        ((keep index (by exact of_decide_eq_true rfl)).trans hi))
      ((Data.set_regs_of_ne (by exact of_decide_eq_true rfl) _).trans
        ((keep wordSize (by exact of_decide_eq_true rfl)).trans hw))
      ((Data.set_regs_of_ne (by exact of_decide_eq_true rfl) _).trans
        ((keep zero (by exact of_decide_eq_true rfl)).trans h0))
      ((Nat.add_lt_add_left hword a).trans_le hEnd)
  obtain ⟨y, hy, hRegs, hInv, hPrefix, _⟩ := region_factor_bit_exec h ν hr hI hj hp
  exact RTables.Checks.of_bounded (hsafe.at_execWithin hy) ⟨hRegs, hInv, hPrefix⟩

private def factorTableAdvance {r : ℕ} : Code Basis.standard (r + 16) :=
  ram[dest ← dest + wordCount; block ← block + one]

private theorem factor_table_checks {r W L d q μ phi scratch scratchWords evalCost : ℕ}
    {Φ : Fin d → Bits (2 ^ μ * q)} {oracle : Code Basis.standard r}
    {slots : RegionFactorOracleRegs r} {invariant : Data r → Prop}
    (h : RegionFactorSpec W d q μ phi scratch scratchWords evalCost Φ oracle slots invariant)
    (hOutput : phi + d * tableWords W (2 ^ μ * q) ≤ L)
    (hOracle : BoundedFactorOracle W L d q μ evalCost oracle slots invariant)
    (ν : Fin d) {x : Data (r + 16)}
    (hr : RegionTableRegs W d q μ phi ν x)
    (hI : invariant (x.comap (regionFactorOracleBank r))) :
    RTables.Checks W L (regionFactorTable oracle slots) x
      (fun y => RegionTableRegs W d q μ phi (ν.val + 1) y ∧ invariant (y.comap (regionFactorOracleBank r))) := by
  let len := 2 ^ μ * q
  let F := tableWords W len
  let a := phi + ν.val * F
  let bank := regionFactorOracleBank r
  have hsafe : RTables.Checks W L (regionFactorTable oracle slots) x (fun _ => True) := by
    change RTables.Checks W L (.seq (.op (.const index 0))
      (.seq (.loop (.lt index bitCount) (regionFactorBit oracle slots)) factorTableAdvance)) x _
    refine RTables.Checks.seq (RTables.Checks.segment_state (c := .op (.const index 0)) trivial) ?_
    rintro _ rfl
    let P (s : Data (r + 16)) :=
      RegionBitRegs W q len ν a (s.regs index) s ∧ invariant (s.comap bank) ∧
        PackedPrefixAt W s a (Φ ν) (s.regs index)
    have hstart : P (x.set index 0) := by
      rcases hr with ⟨hw, hq, hlen, hν, ha, h1, h0, _, _⟩
      unfold P
      rw [Data.set_regs_self]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
      · rw [Data.set_regs_of_ne (by exact of_decide_eq_true rfl), hw]
      · rw [Data.set_regs_of_ne (by exact of_decide_eq_true rfl), hq]
      · rw [Data.set_regs_of_ne (by exact of_decide_eq_true rfl), hlen]
      · rw [Data.set_regs_of_ne (by exact of_decide_eq_true rfl), hν]
      · rw [Data.set_regs_of_ne (by exact of_decide_eq_true rfl), ha]
      · rw [Data.set_regs_of_ne (by exact of_decide_eq_true rfl), h1]
      · rw [Data.set_regs_of_ne (by exact of_decide_eq_true rfl), h0]
      · rw [Data.comap_set_of_forall_ne _ _ _ (region_factor_bank_ne (by exact of_decide_eq_true rfl))]
        exact hI
      · exact fun _ hk => (Nat.not_lt_zero _ hk).elim
    refine RTables.Checks.seq (RTables.Checks.loop (P := P) ?_ hstart) ?_
    · intro s hs hc
      have hlt : s.regs index < len := by simpa only [Cond.holds_lt, hs.1.2.2.1] using hc
      refine (factor_bit_checks h hOutput hOracle ν hs.1 hs.2.1 hlt hs.2.2).mono ?_
      intro t ht
      unfold P
      rw [ht.1.2.2.2.2.2.1]
      exact ht
    · intro t _
      exact RTables.Checks.segment (by simp [factorTableAdvance]) trivial
  obtain ⟨y, hy, hRegs, hInv, _, _⟩ := region_factor_table_exec h ν hr hI
  exact RTables.Checks.of_bounded (hsafe.at_execWithin hy) ⟨hRegs, hInv⟩

private def factorEmitterSetup {r : ℕ} : Code Basis.standard (r + 16) :=
  ram[
    one ← #1; zero ← #0; wordSize ← width%;
    bitCount ← one <<< summaryWidth; bitCount ← bitCount * alphabet;
    wordCount ← bitCount - one; wordCount ← wordCount / wordSize; wordCount ← wordCount + one;
    block ← #0; dest ← base
  ]

/-- Fill the original packed factor arrays using a bounded evaluator. Its allowed reads are
specified by the evaluator's execution certificate, which can include read-only data outside
the scratch and output regions. -/
theorem region_factors_execBounded {r W L d q μ phi scratch scratchWords evalCost : ℕ}
    {Φ : Fin d → Bits (2 ^ μ * q)} {oracle : Code Basis.standard r}
    {slots : RegionFactorOracleRegs r} {invariant : Data r → Prop} {x : Data (r + 16)}
    (h : RegionFactorSpec W d q μ phi scratch scratchWords evalCost Φ oracle slots invariant)
    (hOutput : phi + d * tableWords W (2 ^ μ * q) ≤ L) (hScratch : scratch + scratchWords ≤ L)
    (hOracle : ∀ (z : Data r) (ν : Fin d) (h : Fin (2 ^ μ)) (σ : Fin q), invariant z →
      ∃ z', ExecBounded W L oracle (setFactorArgs slots z ν h σ) z' evalCost)
    (hd : 0 < d) (hDegree : x.regs degree = d) (hAlphabet : x.regs alphabet = q)
    (hWidth : x.regs summaryWidth = μ) (hBase : x.regs base = phi)
    (hI : invariant (x.comap (regionFactorOracleBank r))) :
    ∃ y, ExecBounded W L (regionFactorsCode oracle slots) x y (d * (2 ^ μ * q) * (evalCost + 40)) ∧
      (∀ ν : Fin d, PackedTableAt W y (phi + ν.val * tableWords W (2 ^ μ * q)) (Φ ν)) ∧
      invariant (y.comap (regionFactorOracleBank r)) ∧
      ∀ k, OutsideWords scratch scratchWords k →
        OutsideWords phi (d * tableWords W (2 ^ μ * q)) k → y.mem k = x.mem k := by
  let bank := regionFactorOracleBank r
  let E := max (phi + d * tableWords W (2 ^ μ * q)) (scratch + scratchWords)
  have hE : E ≤ L := max_le hOutput hScratch
  have hsafe : RTables.Checks W L (regionFactorsCode oracle slots) x (fun _ => True) := by
    change RTables.Checks W L (appendCode factorEmitterSetup
      (.loop (.lt block degree) (regionFactorTable oracle slots))) x _
    refine RTables.Checks.append (RTables.Checks.segment_state (by simp [factorEmitterSetup])) ?_
    rintro _ rfl
    let P (s : Data (r + 16)) :=
      RegionTableRegs W d q μ phi (s.regs block) s ∧ invariant (s.comap bank)
    have hSetup : P (RTables.segmentData W factorEmitterSetup x) := by
      unfold P
      refine ⟨?_, ?_⟩
      · simp (disch := exact of_decide_eq_true rfl) only [RegionTableRegs, factorEmitterSetup,
          RTables.segmentData, RTables.stepData_const, RTables.stepData_width, RTables.stepData_bin,
          RTables.stepData_copy, Data.set_regs_self, Data.set_regs_of_ne, hDegree, hAlphabet,
          hWidth, hBase, tableWords, BinOp.eval, Nat.shiftLeft_eq, Nat.one_mul, Nat.zero_mul, Nat.add_zero,
          and_self]
      · unfold factorEmitterSetup
        simp only [RTables.segmentData, RTables.stepData_const, RTables.stepData_width,
          RTables.stepData_bin, RTables.stepData_copy]
        repeat rw [Data.comap_set_of_forall_ne _ _ _ (region_factor_bank_ne (by exact of_decide_eq_true rfl))]
        exact hI
    refine (RTables.Checks.loop (P := P) ?_ hSetup).mono (fun _ _ => trivial)
    intro s hs hc
    have hlt : s.regs block < d := by simpa only [Cond.holds_lt, hs.1.2.2.2.2.2.2.2.1] using hc
    let ν : Fin d := ⟨s.regs block, hlt⟩
    refine (factor_table_checks h ((le_max_left _ _).trans hE) hOracle ν hs.1 hs.2).mono ?_
    intro t ht
    unfold P
    rw [ht.1.2.2.2.1]
    exact ht
  obtain ⟨y, steps, he, ht, hTables, hInvariant, hFrame⟩ :=
    region_factors_exec h hd hDegree hAlphabet hWidth hBase hI
  exact ⟨y, ⟨steps, ht, (hsafe y steps he).1⟩, hTables, hInvariant, hFrame⟩


open private terminalTableFetchCode terminalTableBank from DesignPIR.Lib.TwoServers.TerminalTables
open private prepFactorSetup prepFactorBank prepFactorBank_inj prepFactorSetup_exec
  from DesignPIR.Lib.TwoServers.PrepRegionFactors

private theorem isRegOnly_rename {r s : ℕ} (f : Fin r → Fin s) {c : Code Basis.standard r}
    (h : IsRegOnlyCode c) : IsRegOnlyCode (c.rename f) := by
  induction c with
  | op o => cases o <;> exact h
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | loop _ _ ih => exact ih h
  | rand _ _ => exact h

private theorem terminal_oracle_bounded {W L j d g wt i steps : ℕ} {x y : Data 12}
    (hg : g + d ≤ L) (hwt : wt + d ≤ L) (hi : i < d)
    (h0 : x.regs 0 = i) (h4 : x.regs 4 = d) (h5 : x.regs 5 = g) (h6 : x.regs 6 = wt)
    (he : Exec W (terminalTableOracle j) x y steps) :
    ExecBoundedExact W L (terminalTableOracle j) x y steps := by
  have hrev : d - 1 - i < d := by omega
  have hg' : g + (d - 1 - i) < L := (Nat.add_lt_add_left hrev g).trans_le hg
  have hwt' : wt + (d - 1 - i) < L := (Nat.add_lt_add_left hrev wt).trans_le hwt
  have hfetch : RTables.segmentAddresses W L terminalTableFetchCode x := by
    simp (disch := decide) [terminalTableFetchCode, h0, h4, h5, h6, hg', hwt']
  unfold terminalTableOracle at he ⊢
  cases he with
  | seq hf hy =>
    exact .seq ((RTables.Checks.segment (Q := fun _ => True) hfetch trivial) _ _ hf).1
      (ExecBoundedExact.of_exec_regOnly (isRegOnly_rename _ (evalTerminalCode_isRegOnly j)) hy)

/-- The original two-server packed-factor builder uses only addresses below the workspace
endpoint, including the mask and multiplier reads of the terminal oracle. -/
theorem prepRegionFactorsCode_execBounded {W Frontier n jStar : ℕ} {x : Data 64}
    (hw : RegionWorkspace W n jStar) (hs : PrepRegisters W n jStar x)
    (hb : DecodedRegionWorkspace W n jStar (x.regs 23) (x.regs 25))
    {ζ : Fin (truncationBlocks (firstTreeStage n) jStar) → StageField jStar}
    {masks : Fin (truncationBlocks (firstTreeStage n) jStar) → Finset (Fin (lagrangeWidth jStar))}
    (hData : PrepTerminalData jStar (truncationBlocks (firstTreeStage n) jStar) ζ masks x)
    (hL : prepRegionWorkspaceEnd W n jStar ≤ Frontier) :
    ∃ y, ExecBounded W Frontier (prepRegionFactorsCode jStar) x y (prepRegionFactorsSteps n jStar) ∧
      (∀ ν, PackedTableAt W y (prepRegionFactorBase W n jStar + ν.val *
        tableWords W (2 ^ summaryLength jStar 2 * 2 ^ lagrangeWidth jStar))
        (terminalFactorTables jStar ζ masks ν)) ∧
      (∀ r : Fin 64, r.val < 32 → y.regs r = x.regs r) ∧
      ∀ a < prepRegionFactorBase W n jStar, y.mem a = x.mem a := by
  let d := truncationBlocks (firstTreeStage n) jStar
  let q := 2 ^ lagrangeWidth jStar
  let μ := summaryLength jStar 2
  let len := 2 ^ μ * q
  let phi := prepRegionFactorBase W n jStar
  let H := prepScratchBase W n jStar
  let B := prepRegionBits n jStar
  let g := x.regs 23
  let wt := x.regs 25
  have hW : 0 < W := by have := hw.width_ge; omega
  have hd : 0 < d := Nat.two_pow_pos _
  have hBits : d * len ≤ B := prepRegion_factorBits_le hw.blocks_ge
  have hBits' : len ≤ B := (Nat.le_mul_of_pos_left _ hd).trans hBits
  have hWords : d * tableWords W len ≤ B := prepRegion_factorWords_le hw.blocks_ge
  have hFit := hw.workspace_fits
  change Fits W (H + 6 * B) at hFit
  have hgf : Fits W (g + d) := (hw.geometry_fits hb).of_le (Nat.le_add_right _ _)
  have hwf : Fits W (wt + d) := hw.weights_fits hb
  have hsep : prepRegionArrayBase W n jStar ≤ phi := by
    change H + B ≤ H + 2 * B
    omega
  have hgSep : g + d ≤ phi := ((Nat.le_add_right _ _).trans hb.geometry_end).trans hsep
  have hwSep : wt + d ≤ phi := hb.weights_end.trans hsep
  have hOutEnd : phi + d * tableWords W len ≤ H + 6 * B := by
    change H + 2 * B + d * tableWords W len ≤ H + 6 * B
    omega
  have hOutBelow : phi + d * tableWords W len ≤ Frontier := hOutEnd.trans hL
  have hPhiBelow : phi ≤ Frontier := (Nat.le_add_right _ _).trans hOutBelow
  obtain ⟨s, he, hdreg, hqreg, hμreg, hpreg, hdo, hg, hwt, hm, hr⟩ := prepFactorSetup_exec hs hw
  let sb := s.comap prepFactorBank
  have hI : TerminalTableData jStar d g wt ζ masks (sb.comap (regionFactorOracleBank 12)) :=
    ⟨hdo, hg, hwt, fun ν => (congrFun hm _).trans (hData.masksAt ν),
      fun ν => (congrFun hm _).trans (hData.weightsAt ν)⟩
  have hSpec := terminalTableOracle_spec ζ masks hW hw.terminalTable_le hgf hwf hgSep hwSep
    (hFit.of_le (hBits'.trans (by omega))) (hFit.of_le hOutEnd)
  have hOracle : BoundedFactorOracle W Frontier d q μ 19 (terminalTableOracle jStar)
      terminalTableSlots (TerminalTableData jStar d g wt ζ masks) := by
    intro z ν h σ hz
    obtain ⟨u, steps, he, ht, _, _, _⟩ := hSpec.oracle_exec z ν h σ hz
    let arg := setFactorArgs terminalTableSlots z ν.val h.val σ.val
    have h0 : arg.regs 0 = ν.val := by simp (disch := decide) [arg, setFactorArgs, terminalTableSlots]
    have h4 : arg.regs 4 = d := by
      simp (disch := decide) [arg, setFactorArgs, terminalTableSlots, hz.degree]
    have h5 : arg.regs 5 = g := by
      simp (disch := decide) [arg, setFactorArgs, terminalTableSlots, hz.maskBase]
    have h6 : arg.regs 6 = wt := by
      simp (disch := decide) [arg, setFactorArgs, terminalTableSlots, hz.weightBase]
    exact ⟨u, steps, ht,
      terminal_oracle_bounded (hgSep.trans hPhiBelow) (hwSep.trans hPhiBelow) ν.isLt h0 h4 h5 h6 he⟩
  obtain ⟨y, hy, ⟨hyout, hym⟩, hyreg⟩ := TreeMain.execBounded_rename_post prepFactorBank_inj
    (Q := fun t =>
      (∀ ν, PackedTableAt W t (phi + ν.val * tableWords W len) (terminalFactorTables jStar ζ masks ν)) ∧
      ∀ a < phi, t.mem a = s.mem a) (by
    obtain ⟨t, ht, hresult, _, hframe⟩ :=
      region_factors_execBounded hSpec hOutBelow (by simp) hOracle hd (x := sb)
        hdreg hqreg hμreg hpreg hI
    refine ⟨t, ht, hresult, ?_⟩
    intro a ha
    exact hframe a (Or.inr (Nat.zero_le _)) (Or.inl ha))
  have heBound : ExecBounded W Frontier (prepFactorSetup jStar) x s 8 :=
    ExecBounded.of_execWithin_regOnly (by exact of_decide_eq_true rfl) he.within
  refine ⟨y, heBound.seq hy, hyout, ?_, ?_⟩
  · intro r hlt
    apply (hyreg r ?_).trans (hr r hlt)
    intro j hj
    have hv := congrArg Fin.val hj
    change 32 + j.val = r.val at hv
    omega
  · intro a ha
    exact (hym a ha).trans (congrFun hm a)

end DesignPIR.Lib.RTwoTime
