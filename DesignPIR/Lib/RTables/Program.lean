import DesignPIR.Lib.RTables.LoopAddresses
import DesignPIR.Lib.Tables.TabulateProgram
import DesignPIR.Lib.RAddr.Core

/-! # The address footprint of the tabulation program -/

namespace DesignPIR.Lib.RTables

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Tables DesignPIR.Lib.Tables.TabulateReg

attribute [local simp] segmentAddresses segmentData stepData_bin stepData_load stepData_const
  stepData_store stepData_copy stepData_width boundedAccess_bin boundedAccess_load
  boundedAccess_const boundedAccess_store boundedAccess_copy boundedAccess_width
  Data.set_regs_self Data.set_regs_of_ne Data.write_regs Data.set_mem

private theorem tabulate_power_addresses {W L d q : ℕ} {x : Data 32}
    (hq : 0 < q) (hd : Fits W d) (hpow : Fits W (q ^ d))
    (hdegree : x.regs degree = d) (halph : x.regs alphabet = q) (h1 : x.regs one = 1)
    (hstage : x.regs stage = 0) (hcount : x.regs count = 1) :
    Checks W L (.loop (.lt stage degree) tabulatePowerStep) x (fun y => y.regs count = q ^ d) := by
  obtain ⟨y, he, hy, -, -⟩ := tabulate_power_exec hq hd hpow hdegree halph h1 hstage hcount
  exact Checks.of_bounded (ExecBounded.of_execWithin_regOnly (by decide) he) hy

private def tabulateCoreSetup : Code Basis.standard 32 :=
  ram[
    one ← #1; two ← #2; zero ← #0; wordSize ← width%;
    summaryCount ← one <<< summaryWidth;
    resultCount ← summaryWidth * degree; resultCount ← one <<< resultCount;
    factorWords ← summaryCount * alphabet; factorWords ← factorWords - one;
    factorWords ← factorWords / wordSize; factorWords ← factorWords + one;
    count ← #1; stage ← #0
  ]

private def tabulateBuffers : Code Basis.standard 32 :=
  ram[
    source ← scratchBase; dest ← scratchBase + resultCount;
    stage ← #0; stride ← #1; factor ← factorBase
  ]

/-- The packed tabulation routine reads and writes below the maximum of its array, factor,
output and scratch endpoints. This checks the existing code independently of its output proof. -/
theorem tabulate_code_addresses {W L d q μ a phi out scratch : ℕ} {x : Data 32}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q)))
    (hW : 0 < W) (hq : 0 < q) (hqs : q ≤ 2 ^ μ)
    (hdf : Fits W d) (hpow : Fits W (q ^ d))
    (ha : a + q ^ d ≤ L) (hphi : phi + d * tableWords W (2 ^ μ * q) ≤ L)
    (ho : out + 2 ^ (μ * d) ≤ L) (hs : scratch + 2 * 2 ^ (μ * d) ≤ L)
    (hrd : x.regs degree = d) (hrq : x.regs alphabet = q) (hrμ : x.regs summaryWidth = μ)
    (hra : x.regs arrayBase = a) (hrphi : x.regs factorBase = phi)
    (hro : x.regs outputBase = out) (hrs : x.regs scratchBase = scratch) :
    Checks W L tabulateCode x (fun _ => True) := by
  let B := 2 ^ (μ * d)
  let F := tableWords W (2 ^ μ * q)
  have hqB : q ^ d ≤ B := by
    rw [show B = (2 ^ μ) ^ d by simp [B, pow_mul]]
    exact Nat.pow_le_pow_left hqs _
  have hsA : scratch + q ^ d ≤ L := by omega
  change Checks W L (appendCode tabulateCoreSetup
    (.seq (.loop (.lt stage degree) tabulatePowerStep)
      (.seq (.op (.const entry 0))
        (.seq (.loop (.lt entry count) tabulateUnpackStep)
          (appendCode tabulateBuffers
            (.seq (.loop (.lt stage degree) tabulateStageStep)
              (.seq (.op (.const entry 0)) (.loop (.lt entry resultCount) tabulatePackStep)))))))) x _
  refine Checks.append (Checks.segment_state (by simp [tabulateCoreSetup])) ?_
  intro s hsetup
  have hstatic (i : Fin 32) (hp : tabulateCoreSetup.Preserves i) : s.regs i = x.regs i := by
    rw [hsetup]
    exact segment_regs_eq hp
  have hd : s.regs degree = d := (hstatic _ (by decide)).trans hrd
  have hq' : s.regs alphabet = q := (hstatic _ (by decide)).trans hrq
  have hwidth : s.regs wordSize = W := by
    simp (disch := decide) [hsetup, tabulateCoreSetup]
  have hone : s.regs one = 1 := by
    simp (disch := decide) [hsetup, tabulateCoreSetup]
  have hzero : s.regs zero = 0 := by
    simp (disch := decide) [hsetup, tabulateCoreSetup]
  have htwo : s.regs two = 2 := by
    simp (disch := decide) [hsetup, tabulateCoreSetup]
  have hstage : s.regs stage = 0 := by
    simp (disch := decide) [hsetup, tabulateCoreSetup]
  have hcount : s.regs count = 1 := by
    simp (disch := decide) [hsetup, tabulateCoreSetup]
  have hsummary : s.regs summaryCount = 2 ^ μ := by
    simp (disch := decide) [hsetup, tabulateCoreSetup, hrμ, Nat.shiftLeft_eq]
  have hresult : s.regs resultCount = B := by
    simp (disch := decide) [hsetup, tabulateCoreSetup, hrd, hrμ, B, Nat.shiftLeft_eq]
  have hfactorWords : s.regs factorWords = F := by
    simp (disch := decide) [hsetup, tabulateCoreSetup, hrq, hrμ, F, tableWords, Nat.shiftLeft_eq]
  refine Checks.seq (tabulate_power_addresses hq hdf hpow hd hq' hone hstage hcount).frame ?_
  intro p hp
  refine Checks.seq (Checks.segment_state (c := .op (.const entry 0)) trivial) ?_
  rintro _ rfl
  let u := p.set entry 0
  have hu (i : Fin 32) (h : i ≠ entry) : u.regs i = p.regs i := Data.set_regs_of_ne h 0
  have huKeep (i : Fin 32) (hi : i ≠ entry) (hp' : tabulatePowerStep.Preserves i) :
      u.regs i = s.regs i := (hu i hi).trans (hp.2 i hp')
  have huWidth := (huKeep wordSize (by decide) (by decide)).trans hwidth
  have huA := (huKeep arrayBase (by decide) (by decide)).trans ((hstatic _ (by decide)).trans hra)
  have huScratch := (huKeep scratchBase (by decide) (by decide)).trans ((hstatic _ (by decide)).trans hrs)
  have huCount := (hu count (by decide)).trans hp.1
  refine Checks.seq (tabulate_unpack_addresses ha hsA huWidth huA huScratch huCount).frame ?_
  intro v hv
  have hvKeep (i : Fin 32) (hu' : tabulateUnpackStep.Preserves i) (hi : i ≠ entry)
      (hp' : tabulatePowerStep.Preserves i) : v.regs i = s.regs i :=
    (hv.2 i hu').trans (huKeep i hi hp')
  have hvWidth := (hvKeep wordSize (by decide) (by decide) (by decide)).trans hwidth
  have hvScratch := (hvKeep scratchBase (by decide) (by decide) (by decide)).trans
    ((hstatic _ (by decide)).trans hrs)
  have hvResult := (hvKeep resultCount (by decide) (by decide) (by decide)).trans hresult
  have hvPhi := (hvKeep factorBase (by decide) (by decide) (by decide)).trans
    ((hstatic _ (by decide)).trans hrphi)
  have hvOut := (hvKeep outputBase (by decide) (by decide) (by decide)).trans
    ((hstatic _ (by decide)).trans hro)
  have hvZero := (hvKeep zero (by decide) (by decide) (by decide)).trans hzero
  have hvCount := (hv.2 count (by decide)).trans huCount
  refine Checks.append (Checks.segment_state (by simp [tabulateBuffers])) ?_
  intro t ht
  have htKeep (i : Fin 32) (hb : tabulateBuffers.Preserves i) : t.regs i = v.regs i := by
    rw [ht]
    exact segment_regs_eq hb
  have htStage : t.regs stage = 0 := by simp (disch := decide) [ht, tabulateBuffers]
  have htStride : t.regs stride = 1 := by simp (disch := decide) [ht, tabulateBuffers]
  have htFactor : t.regs factor = phi := by simp (disch := decide) [ht, tabulateBuffers, hvPhi]
  have htSource : t.regs source = scratch := by simp (disch := decide) [ht, tabulateBuffers, hvScratch]
  have htDest : t.regs dest = scratch + B := by
    simp (disch := decide) [ht, tabulateBuffers, hvScratch, hvResult]
  have htAll : TabulateStageRegs W d q μ scratch phi (t.regs stage) t := by
    rw [htStage]
    refine ⟨(htKeep _ (by decide)).trans hvWidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htStage, ?_, ?_,
      Or.inl ⟨htSource, htDest⟩⟩
    · exact (htKeep _ (by decide)).trans ((hvKeep _ (by decide) (by decide) (by decide)).trans hd)
    · exact (htKeep _ (by decide)).trans ((hvKeep _ (by decide) (by decide) (by decide)).trans hq')
    · exact (htKeep _ (by decide)).trans ((hvKeep _ (by decide) (by decide) (by decide)).trans hsummary)
    · simpa only [pow_zero] using htStride
    · simpa [tabulateStageCount] using (htKeep _ (by decide)).trans hvCount
    · simpa only [zero_mul, Nat.add_zero] using htFactor
    · exact (htKeep _ (by decide)).trans ((hvKeep _ (by decide) (by decide) (by decide)).trans hfactorWords)
    · exact (htKeep _ (by decide)).trans ((hvKeep _ (by decide) (by decide) (by decide)).trans hone)
    · exact (htKeep _ (by decide)).trans ((hvKeep _ (by decide) (by decide) (by decide)).trans htwo)
  refine Checks.seq (tabulate_stages_addresses tables hW hq hqs hs hphi htAll).frame ?_
  intro z hz
  refine Checks.seq (Checks.segment_state (c := .op (.const entry 0)) trivial) ?_
  rintro _ rfl
  have hzSource : z.regs source + B ≤ L := (scratch_pair_bounds hz.1.buffers).2.1.trans hs
  have hzWidth := hz.1.width_eq
  have hzOut := (hz.2 outputBase (by decide)).trans ((htKeep _ (by decide)).trans hvOut)
  have hzResult := (hz.2 resultCount (by decide)).trans ((htKeep _ (by decide)).trans hvResult)
  have hzZero := (hz.2 zero (by decide)).trans ((htKeep _ (by decide)).trans hvZero)
  exact tabulate_pack_addresses hzSource ho
    ((Data.set_regs_of_ne (x := z) (by decide : wordSize ≠ entry) 0).trans hzWidth)
    (Data.set_regs_of_ne (x := z) (by decide : source ≠ entry) 0)
    ((Data.set_regs_of_ne (x := z) (by decide : outputBase ≠ entry) 0).trans hzOut)
    ((Data.set_regs_of_ne (x := z) (by decide : resultCount ≠ entry) 0).trans hzResult)
    ((Data.set_regs_of_ne (x := z) (by decide : zero ≠ entry) 0).trans hzZero)


/-- A call to the tabulation routine returns the same packed contraction and memory frame
with a bound on its executed loads and stores. -/
theorem tabulate_code_exec_bounded {W L d q μ a phi out scratch : ℕ}
    {tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))} {x : Data 32}
    (h : TabulateCall W d q μ a phi out scratch tables x)
    (ha : a + q ^ d ≤ L) (hp : phi + d * tableWords W (2 ^ μ * q) ≤ L)
    (ho : out + 2 ^ (μ * d) ≤ L) (hs : scratch + 2 * 2 ^ (μ * d) ≤ L) :
    ∃ y steps, ExecBoundedExact W L tabulateCode x y steps ∧
      steps ≤ 110 * (d * q * 2 ^ (μ * d)) ∧
      PackedTableAt W y out (tabulateResult tables) ∧
      ∀ j, OutsideWords out (WordRAM.pack W (tabulateResult tables)).length j →
        OutsideWords scratch (2 * 2 ^ (μ * d)) j → y.mem j = x.mem j := by
  have hw : 0 < W := lt_of_lt_of_le (by decide) h.width_ge
  have hpow := h.input_end_fits.of_le (Nat.le_add_left (q ^ d) a)
  have hb := tabulate_code_addresses tables hw h.alphabet_pos h.alphabet_le h.degree_fits
    hpow ha hp ho hs h.degree_reg h.alphabet_reg h.summary_reg h.array_reg h.factor_reg
    h.output_reg h.scratch_reg
  obtain ⟨y, steps, he, htime, hresult, hframe⟩ := tabulate_code_exec h
  exact ⟨y, steps, (hb y steps he).1, htime, hresult, hframe⟩

private def tabulateListSetup : Code Basis.standard 32 :=
  ram[
    zero ← #0; one ← #1;
    temp ← #1; degree ← *temp;
    temp ← #2; alphabet ← *temp;
    temp ← #3; summaryWidth ← *temp;
    arrayBase ← #4; outputBase ← #1; wordSize ← width%;
    resultCount ← summaryWidth * degree; resultCount ← one <<< resultCount;
    temp ← *zero; scratchBase ← temp + resultCount; scratchBase ← scratchBase + one;
    count ← #1; stage ← #0
  ]

private def tabulateListFactorBase : Code Basis.standard 32 :=
  ram[
    factorBase ← count - one; factorBase ← factorBase / wordSize;
    factorBase ← factorBase + one; factorBase ← factorBase + arrayBase
  ]

private def tabulateListFinish : Code Basis.standard 32 :=
  ram[
    one ← #1; zero ← #0; wordSize ← width%;
    resultCount ← summaryWidth * degree; resultCount ← one <<< resultCount;
    temp ← resultCount - one; temp ← temp / wordSize; temp ← temp + one;
    *zero ← temp
  ]

private theorem tableWords_le {W n : ℕ} (hn : 0 < n) : tableWords W n ≤ n := by
  unfold tableWords
  have h := Nat.div_le_self (n - 1) W
  omega

/-- The packed list wrapper keeps all accesses below `L` when it covers the tabulation workspace. -/
theorem tabulate_list_addresses {W L d q μ : ℕ}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) (hW : 0 < W)
    (hq : 0 < q) (hqs : q ≤ 2 ^ μ) (hd : 0 < d)
    (hF : Fits W (4 * (q ^ d + d * (2 ^ μ * q) + 2 ^ (μ * d)) + 8))
    (hL : 4 * (q ^ d + d * (2 ^ μ * q) + 2 ^ (μ * d)) + 8 ≤ L) :
    Checks W L tabulateListCode (Data.init (tabulateInput W tables)) (fun _ => True) := by
  let input := tabulateInput W tables
  let x : Data 32 := Data.init input
  let A := tableWords W (q ^ d)
  let F := tableWords W (2 ^ μ * q)
  let B := 2 ^ (μ * d)
  let scratch := input.length + B + 1
  let phi := A + 4
  have hB : 0 < B := by simp [B]
  have hqPow : 0 < q ^ d := pow_pos hq _
  have hqF : 0 < 2 ^ μ * q := Nat.mul_pos (by simp) hq
  have hA : (WordRAM.pack W tables.1).length = A :=
    length_pack_eq_table_words hW hqPow _
  have hF' : (WordRAM.pack W (tables.2 ⟨0, hd⟩)).length = F :=
    length_pack_eq_table_words hW hqF _
  have hLen : input.length = 3 + A + d * F := by
    simp only [input, tabulateInput, List.length_append, List.length_cons, List.length_nil, hA,
      pack_all_length_eq]
    simp only [WordRAM.pack, List.length_ofFn] at hF'
    rw [hF']
  have hA_le : A ≤ q ^ d := tableWords_le hqPow
  have hFactors_le : d * F ≤ d * (2 ^ μ * q) := Nat.mul_le_mul_left d (tableWords_le hqF)
  have hd_le : d ≤ d * (2 ^ μ * q) := Nat.le_mul_of_pos_right d hqF
  have hdegreeFits : Fits W d := hF.of_le (by omega)
  have hpowFits : Fits W (q ^ d) := hF.of_le (by omega)
  have h0Mem : x.mem 0 = input.length := Data.init_mem_zero _
  have h1Mem : x.mem 1 = d := rfl
  have h2Mem : x.mem 2 = q := rfl
  have h3Mem : x.mem 3 = μ := rfl
  have hL' : 4 * (q ^ d + d * (2 ^ μ * q) + B) + 8 ≤ L := hL
  have h3L : 3 < L := by omega
  have hArray : 4 + q ^ d ≤ L := by omega
  have hPhi : phi + d * F ≤ L := by dsimp only [phi]; omega
  have hOut : 1 + B ≤ L := by omega
  have hScratch : scratch + 2 * B ≤ L := by dsimp only [scratch]; omega
  change Checks W L (appendCode tabulateListSetup
    (.seq (.loop (.lt stage degree) tabulatePowerStep)
      (appendCode tabulateListFactorBase (.seq tabulateCode tabulateListFinish)))) x _
  refine Checks.append (Checks.segment_state ?_) ?_
  · simp (disch := decide) [tabulateListSetup, show 0 < L by omega, show 1 < L by omega,
      show 2 < L by omega, h3L]
  intro s hs
  have hsD : s.regs degree = d := by simp (disch := decide) [hs, tabulateListSetup, h1Mem]
  have hsQ : s.regs alphabet = q := by simp (disch := decide) [hs, tabulateListSetup, h2Mem]
  have hsMu : s.regs summaryWidth = μ := by simp (disch := decide) [hs, tabulateListSetup, h3Mem]
  have hsA : s.regs arrayBase = 4 := by simp (disch := decide) [hs, tabulateListSetup]
  have hsOut : s.regs outputBase = 1 := by simp (disch := decide) [hs, tabulateListSetup]
  have hsScratch : s.regs scratchBase = scratch := by
    simp (disch := decide) [hs, tabulateListSetup, h0Mem, h1Mem, h3Mem, scratch, B, Nat.shiftLeft_eq]
  have hsW : s.regs wordSize = W := by simp (disch := decide) [hs, tabulateListSetup]
  have hsOne : s.regs one = 1 := by simp (disch := decide) [hs, tabulateListSetup]
  have hsStage : s.regs stage = 0 := by simp (disch := decide) [hs, tabulateListSetup]
  have hsCount : s.regs count = 1 := by simp (disch := decide) [hs, tabulateListSetup]
  refine Checks.seq (tabulate_power_addresses hq hdegreeFits hpowFits hsD hsQ hsOne hsStage hsCount).frame ?_
  intro p hp
  have hpW := (hp.2 wordSize (by decide)).trans hsW
  have hpOne := (hp.2 one (by decide)).trans hsOne
  have hpA := (hp.2 arrayBase (by decide)).trans hsA
  refine Checks.append (Checks.segment_state (by simp [tabulateListFactorBase])) ?_
  intro c hc
  have keep (i : Fin 32) (hbase : tabulateListFactorBase.Preserves i) (hpower : tabulatePowerStep.Preserves i) :
      c.regs i = s.regs i := by
    rw [hc]
    exact (segment_regs_eq hbase).trans (hp.2 i hpower)
  have hcPhi : c.regs factorBase = phi := by
    simp (disch := decide) [hc, tabulateListFactorBase, hpW, hpOne, hpA, hp.1, phi, A, tableWords]
  refine Checks.seq (tabulate_code_addresses tables hW hq hqs hdegreeFits hpowFits hArray hPhi hOut hScratch
    ((keep degree (by decide) (by decide)).trans hsD) ((keep alphabet (by decide) (by decide)).trans hsQ)
    ((keep summaryWidth (by decide) (by decide)).trans hsMu) ((keep arrayBase (by decide) (by decide)).trans hsA)
    hcPhi ((keep outputBase (by decide) (by decide)).trans hsOut)
    ((keep scratchBase (by decide) (by decide)).trans hsScratch)) ?_
  intro t _
  apply Checks.segment
  · simpa (disch := decide) [tabulateListFinish] using (show 0 < L by omega)
  · trivial

/-- The fixed packed tabulator meets the time allowance with an address bound of eight times
the input-and-output bit count, at every word length admitted by that bound. -/
theorem tabulate_address_bounded : Statements.lem_tabulate := by
  refine ⟨151, 8, 32, tabulateListCode.program zero, ?_⟩
  intro μ q d hq hqs hd n
  have hA : 0 < q ^ d := pow_pos (show 0 < q from hq) d
  have hF : 1 ≤ d * (2 ^ μ * q) := Nat.mul_pos hd (Nat.mul_pos (by simp) hq)
  have hB : 1 ≤ 2 ^ (μ * d) := Nat.one_le_two_pow
  have hn : 3 ≤ n := by
    dsimp only [n]
    omega
  have hFloor : ⌊(8 : ℝ) * (n : ℝ)⌋₊ = 8 * n := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.floor_natCast (R := ℝ) (8 * n))
  rw [hFloor]
  have admission (W : ℕ) (hW : n + 8 * n ≤ 2 ^ W) : 3 ≤ W ∧ Fits W (4 * n + 8) := by
    refine ⟨?_, RAddr.fits_of_address_admission hW (by omega)⟩
    by_contra! hsmall
    have hw : 2 ^ W ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply RAddr.runsWithinAddressBound_of_execBounded zero
  · intro W hW tables
    obtain ⟨hw, hf⟩ := admission W hW
    exact tabulate_input_fits tables (by omega) hq hd hf
  · intro W hW tables
    obtain ⟨hw, hf⟩ := admission W hW
    have ha := tabulate_list_addresses tables (by omega) hq hqs hd hf
      (show 4 * n + 8 ≤ 8 * n by omega)
    obtain ⟨y, he, hy, hout⟩ := tabulate_list_exec tables hw hq hqs hd hf
    obtain ⟨m, hm, he⟩ := ha.at_execWithin he
    refine ⟨y, m, he, ?_, by simpa only [hy] using hout, ?_⟩
    · have hpos : 1 ≤ d * q * 2 ^ (μ * d) := Nat.mul_pos (Nat.mul_pos hd hq) (by simp)
      apply Nat.le_floor
      exact_mod_cast (show m + 1 ≤ 151 * (d * q * 2 ^ (μ * d)) by omega)
    · rw [hy, Nat.zero_add]
      have hlen := length_pack_le_self (by omega : 1 ≤ W) (tabulateResult tables)
      unfold n
      omega

end DesignPIR.Lib.RTables
