import DesignPIR.Lib.RTables.Segments
import DesignPIR.Lib.Tables.TabulateStages

/-! # Address bounds for tabulation's packing and contraction loops -/

namespace DesignPIR.Lib.RTables

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Tables DesignPIR.Lib.Tables.TabulateReg

attribute [local simp] segmentAddresses segmentData stepData_bin stepData_load stepData_const
  stepData_store stepData_copy stepData_width boundedAccess_bin boundedAccess_load
  boundedAccess_const boundedAccess_store boundedAccess_copy boundedAccess_width
  Data.set_regs_self Data.set_regs_of_ne Data.write_regs Data.set_mem

/-- The unpack loop accesses the input words and the first scratch array. -/
theorem tabulate_unpack_addresses {W L a scratch n : ℕ} {x : Data 32}
    (ha : a + n ≤ L) (hs : scratch + n ≤ L)
    (hw : x.regs wordSize = W) (hbase : x.regs arrayBase = a)
    (htmp : x.regs scratchBase = scratch) (hcount : x.regs count = n) :
    Checks W L (.loop (.lt entry count) tabulateUnpackStep) x (fun _ => True) := by
  let P (s : Data 32) :=
    s.regs wordSize = W ∧ s.regs arrayBase = a ∧ s.regs scratchBase = scratch ∧ s.regs count = n
  apply Checks.mono (P := P) (Checks.loop ?_ ⟨hw, hbase, htmp, hcount⟩) (fun _ _ => trivial)
  intro s h hc
  rcases h with ⟨hw, hb, ht, hn⟩
  have hi : s.regs entry < n := by simpa only [Cond.holds_lt, hn] using hc
  have hd : s.regs entry / W ≤ s.regs entry := Nat.div_le_self _ _
  apply Checks.segment
  · simp (disch := decide) [tabulateUnpackStep, hw, hb, ht]
    omega
  · simp (disch := decide) [P, tabulateUnpackStep, hw, hb, ht, hn]

/-- The pack loop reads the result scratch array and writes and rereads the packed output. -/
theorem tabulate_pack_addresses {W L src out n : ℕ} {x : Data 32}
    (hs : src + n ≤ L) (ho : out + n ≤ L)
    (hw : x.regs wordSize = W) (hsrc : x.regs source = src)
    (hout : x.regs outputBase = out) (hcount : x.regs resultCount = n)
    (hzero : x.regs zero = 0) :
    Checks W L (.loop (.lt entry resultCount) tabulatePackStep) x (fun _ => True) := by
  let P (s : Data 32) :=
    s.regs wordSize = W ∧ s.regs source = src ∧ s.regs outputBase = out ∧
    s.regs resultCount = n ∧ s.regs zero = 0
  apply Checks.mono (P := P)
    (Checks.loop ?_ ⟨hw, hsrc, hout, hcount, hzero⟩) (fun _ _ => trivial)
  intro s h hc
  rcases h with ⟨hw, hb, hout, hn, hz⟩
  have hi : s.regs entry < n := by simpa only [Cond.holds_lt, hn] using hc
  have hd : s.regs entry / W ≤ s.regs entry := Nat.div_le_self _ _
  apply Checks.segment
  · simp (disch := decide) [tabulatePackStep, hw, hb, hout, hz, Cond.holds_eq]
    split <;> simp (disch := decide) <;> omega
  · simp (disch := decide) [P, tabulatePackStep, hw, hz, Cond.holds_eq]
    split <;> simp (disch := decide) [hw, hb, hout, hn, hz]


private theorem tabulate_letters_addresses {W L d q μ e : ℕ} {x : Data 32}
    (c : ContractionStage W d q μ) (hW : 0 < W)
    (hsrc : c.inputAddr + c.prevCount ≤ L) (hphi : c.factorAddr + c.factorLen ≤ L)
    (he : e < c.nextCount) (hw : x.regs wordSize = W) (hq : x.regs alphabet = q)
    (hs : x.regs source = c.inputAddr) (hf : x.regs factor = c.factorAddr)
    (hstride : x.regs stride = c.stride) (hlo : x.regs low = e % c.stride)
    (hhi : x.regs high = e / c.nextStride * q) (hrow : x.regs row = e / c.stride % c.radix * q) :
    Checks W L (.loop (.lt letter alphabet) tabulateLetterStep) x (fun _ => True) := by
  let P (s : Data 32) :=
    s.regs wordSize = W ∧ s.regs alphabet = q ∧ s.regs source = c.inputAddr ∧
    s.regs factor = c.factorAddr ∧ s.regs stride = c.stride ∧ s.regs low = e % c.stride ∧
    s.regs high = e / c.nextStride * q ∧ s.regs row = e / c.stride % c.radix * q
  refine Checks.mono (P := P)
    (Checks.loop ?_ ⟨hw, hq, hs, hf, hstride, hlo, hhi, hrow⟩) (fun _ _ => trivial)
  intro s h hc
  rcases h with ⟨hw, hq, hs, hf, hstride, hlo, hhi, hrow⟩
  have hl : s.regs letter < q := by simpa only [Cond.holds_lt, hq] using hc
  let old := tabulateOldIndex q c.stride c.nextStride e (s.regs letter)
  let pos := e / c.stride % c.radix * q + s.regs letter
  have hold : old < c.prevCount := tabulate_old_index_lt (by simp) c.index.isLt he hl
  have hpos : pos < c.radix * q := calc
    _ < e / c.stride % c.radix * q + q := Nat.add_lt_add_left hl _
    _ = (e / c.stride % c.radix + 1) * q := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt _ (by simp))
  have hfword : pos / W < c.factorLen := div_lt_length_pack hW c.factors ⟨pos, hpos⟩
  apply Checks.segment
  · have ha : c.inputAddr + old < L := by omega
    have hb : c.factorAddr + pos / W < L := by omega
    simpa (disch := decide) [tabulateLetterStep, hw, hs, hf, hstride, hlo, hhi, hrow,
      old, pos, tabulateOldIndex, Nat.add_assoc] using And.intro ha hb
  · simp (disch := decide) [P, tabulateLetterStep, hw, hq, hs, hf, hstride, hlo, hhi, hrow]

private def tabulateEntrySetup : Code Basis.standard 32 :=
  ram[
    low ← entry % stride; high ← entry / nextStride; high ← high * alphabet;
    row ← entry / stride; row ← row % summaryCount; row ← row * alphabet;
    acc ← #0; letter ← #0
  ]

private def tabulateEntryStore : Code Basis.standard 32 :=
  ram[addr ← dest + entry; *addr ← acc; entry ← entry + one]

private theorem tabulate_entry_addresses {W L d q μ e : ℕ} {x : Data 32}
    (c : ContractionStage W d q μ) (hW : 0 < W)
    (hsrc : c.inputAddr + c.prevCount ≤ L) (hdest : c.outputAddr + c.nextCount ≤ L)
    (hphi : c.factorAddr + c.factorLen ≤ L) (he : e < c.nextCount) (hr : c.EntryRegs e x) :
    Checks W L tabulateEntryStep x (c.EntryRegs (e + 1)) := by
  rcases hr with ⟨hw, hq, hs, hd, hf, hrad, hstride, hnext, hc, h1, h2, hi⟩
  change Checks W L (appendCode tabulateEntrySetup
    (.seq (.loop (.lt letter alphabet) tabulateLetterStep) tabulateEntryStore)) x _
  refine Checks.append (Checks.segment_state ?_) ?_
  · simp [tabulateEntrySetup]
  intro s hsetup
  have hregs (i : Fin 32) :
      s.regs i = (segmentData W tabulateEntrySetup x).regs i := by rw [hsetup]
  have hsW : s.regs wordSize = W := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hw]
  have hsQ : s.regs alphabet = q := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hq]
  have hss : s.regs source = c.inputAddr := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hs]
  have hsf : s.regs factor = c.factorAddr := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hf]
  have hstride' : s.regs stride = c.stride := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hstride]
  have hlo : s.regs low = e % c.stride := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hi, hstride]
  have hhi : s.regs high = e / c.nextStride * q := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hi, hnext, hq]
  have hrow : s.regs row = e / c.stride % c.radix * q := by
    simp (disch := decide) [hregs, tabulateEntrySetup, hi, hstride, hrad, hq]
  have hsLetter := tabulate_letters_addresses c hW hsrc hphi he hsW hsQ hss hsf hstride' hlo hhi hrow
  refine Checks.seq hsLetter.frame ?_
  intro t ht
  have hkeep (i : Fin 32) (hp : tabulateLetterStep.Preserves i) : t.regs i = s.regs i := ht.2 i hp
  have htEntry : t.regs entry = e := by
    rw [hkeep entry (by decide)]
    simp (disch := decide) [hregs, tabulateEntrySetup, hi]
  have htDest : t.regs dest = c.outputAddr := by
    rw [hkeep dest (by decide)]
    simp (disch := decide) [hregs, tabulateEntrySetup, hd]
  have htOne : t.regs one = 1 := by
    rw [hkeep one (by decide)]
    simp (disch := decide) [hregs, tabulateEntrySetup, h1]
  apply Checks.segment
  · have ha : c.outputAddr + e < L := by omega
    simpa (disch := decide) [tabulateEntryStore, htEntry, htDest] using ha
  · simp (disch := decide) [ContractionStage.EntryRegs, tabulateEntryStore, htEntry, htOne, htDest]
    repeat' apply And.intro
    all_goals first
      | exact (hkeep _ (by decide)).trans hsW
      | exact (hkeep _ (by decide)).trans hsQ
      | exact (hkeep _ (by decide)).trans hss
      | exact (hkeep _ (by decide)).trans hsf
      | exact (hkeep _ (by decide)).trans hstride'
      | rw [hkeep _ (by decide)]; simp (disch := decide) [hregs, tabulateEntrySetup, hrad, hnext, hc, h2]

private theorem tabulate_entries_addresses {W L d q μ : ℕ} {x : Data 32}
    (c : ContractionStage W d q μ) (hW : 0 < W)
    (hsrc : c.inputAddr + c.prevCount ≤ L) (hdest : c.outputAddr + c.nextCount ≤ L)
    (hphi : c.factorAddr + c.factorLen ≤ L) (hr : c.EntryRegs (x.regs entry) x) :
    Checks W L (.loop (.lt entry count) tabulateEntryStep) x (fun _ => True) := by
  let P (s : Data 32) := c.EntryRegs (s.regs entry) s
  refine Checks.mono (P := P) (Checks.loop ?_ hr) (fun _ _ => trivial)
  intro s hs hc
  have he : s.regs entry < c.nextCount :=
    (Cond.holds_lt.mp hc).trans_le (Nat.le_of_eq hs.2.2.2.2.2.2.2.2.1)
  refine (tabulate_entry_addresses c hW hsrc hdest hphi he hs).mono ?_
  intro t ht
  change c.EntryRegs (t.regs entry) t
  rw [ht.2.2.2.2.2.2.2.2.2.2.2]
  exact ht


private def tabulateStageSetup : Code Basis.standard 32 :=
  ram[
    nextStride ← stride * summaryCount;
    count ← count / alphabet; count ← count * summaryCount;
    entry ← #0
  ]

private def tabulateStageAdvance : Code Basis.standard 32 :=
  ram[
    temp ← source; source ← dest; dest ← temp; stride ← nextStride;
    factor ← factor + factorWords; stage ← stage + one
  ]

private theorem tabulate_stage_addresses {W L d q μ : ℕ} {x : Data 32}
    (c : ContractionStage W d q μ) (hW : 0 < W) (hq : 0 < q)
    (hsrc : c.inputAddr + c.prevCount ≤ L) (hdest : c.outputAddr + c.nextCount ≤ L)
    (hphi : c.factorAddr + c.factorLen ≤ L) (hr : c.ControlRegs x) :
    Checks W L tabulateStageStep x c.FinishedRegs := by
  rcases hr with ⟨hw, ha, hs, hd, hf, hrad, hstride, hcount, h1, h2, hstage, hfactorWords⟩
  have hstride' : c.stride * c.radix = c.nextStride := by
    rw [show c.nextStride = c.radix ^ (c.index.val + 1) from rfl, pow_succ]
  have hcount' : c.prevCount / q * c.radix = c.nextCount :=
    (tabulate_stage_count_succ hq c.index.isLt).symm
  change Checks W L (appendCode tabulateStageSetup
    (.seq (.loop (.lt entry count) tabulateEntryStep) tabulateStageAdvance)) x _
  refine Checks.append (Checks.segment_state ?_) ?_
  · simp [tabulateStageSetup]
  intro s hsetup
  have hsRegs : c.EntryRegs 0 s := by
    rw [hsetup]
    simp (disch := decide) [ContractionStage.EntryRegs, tabulateStageSetup, hw, ha, hs, hd, hf,
      hrad, hstride, hcount, hstride', hcount', h1, h2]
  have hentry : s.regs entry = 0 := hsRegs.2.2.2.2.2.2.2.2.2.2.2
  refine Checks.seq (tabulate_entries_addresses c hW hsrc hdest hphi (hentry.symm ▸ hsRegs)).frame ?_
  intro t ht
  have hkeep (i : Fin 32) (hp : tabulateEntryStep.Preserves i) : t.regs i = s.regs i := ht.2 i hp
  have hstable (i : Fin 32) (hp : tabulateEntryStep.Preserves i) (hset : tabulateStageSetup.Preserves i) :
      t.regs i = x.regs i := by
    rw [hkeep i hp, hsetup]
    exact segment_regs_eq hset
  have htNext : t.regs nextStride = c.nextStride :=
    (hkeep _ (by decide)).trans hsRegs.2.2.2.2.2.2.2.1
  have htCount : t.regs count = c.nextCount :=
    (hkeep _ (by decide)).trans hsRegs.2.2.2.2.2.2.2.2.1
  apply Checks.segment
  · simp [tabulateStageAdvance]
  · have htSrc := (hstable source (by decide) (by decide)).trans hs
    have htDst := (hstable dest (by decide) (by decide)).trans hd
    have htFac := (hstable factor (by decide) (by decide)).trans hf
    have htFacWords := (hstable factorWords (by decide) (by decide)).trans hfactorWords
    have htStage := (hstable stage (by decide) (by decide)).trans hstage
    have htOne := (hstable one (by decide) (by decide)).trans h1
    have htTwo := (hstable two (by decide) (by decide)).trans h2
    have htW := (hstable wordSize (by decide) (by decide)).trans hw
    have htAlph := (hstable alphabet (by decide) (by decide)).trans ha
    have htRad := (hstable summaryCount (by decide) (by decide)).trans hrad
    simp (disch := decide) [ContractionStage.FinishedRegs, tabulateStageAdvance, htSrc, htDst,
      htFac, htFacWords, htStage, htOne, htTwo, htW, htAlph, htRad, htNext, htCount]

/-- Each contraction stage stays in the two scratch buffers and its packed factor table. -/
theorem tabulate_stages_addresses {W L d q μ scratch phi : ℕ} {x : Data 32}
    (tables : Bits (q ^ d) × (Fin d → Bits (2 ^ μ * q))) (hW : 0 < W)
    (hq : 0 < q) (hqs : q ≤ 2 ^ μ)
    (hs : scratch + 2 * 2 ^ (μ * d) ≤ L)
    (hp : phi + d * tableWords W (2 ^ μ * q) ≤ L)
    (hr : TabulateStageRegs W d q μ scratch phi (x.regs stage) x) :
    Checks W L (.loop (.lt stage degree) tabulateStageStep) x
      (fun y => TabulateStageRegs W d q μ scratch phi (y.regs stage) y) := by
  let P (s : Data 32) := TabulateStageRegs W d q μ scratch phi (s.regs stage) s
  refine Checks.loop (P := P) ?_ hr
  intro s h hc
  have hi : s.regs stage < d := by simpa only [Cond.holds_lt, h.degree_eq] using hc
  let i : Fin d := ⟨s.regs stage, hi⟩
  let B := 2 ^ (μ * d)
  let F := tableWords W (2 ^ μ * q)
  let c : ContractionStage W d q μ :=
    ⟨tables, i, s.regs source, s.regs dest, phi + i.val * F⟩
  have hcl : c.factorLen = F := length_pack_eq_table_words hW (Nat.mul_pos (by simp) hq) _
  have hprev : c.prevCount ≤ B := by
    simpa only [B, ← pow_mul] using tabulate_stage_count_le hqs hi.le
  have hnext : c.nextCount ≤ B := by
    simpa only [B, ← pow_mul] using tabulate_stage_count_le hqs hi
  have hspan : i.val * F + F ≤ d * F := by
    rw [← Nat.add_one_mul]
    exact Nat.mul_le_mul_right F hi
  obtain ⟨_, hsrc, _, hdest⟩ := scratch_pair_bounds h.buffers
  have hSrc : c.inputAddr + c.prevCount ≤ L :=
    (Nat.add_le_add_left hprev _).trans (hsrc.trans hs)
  have hDest : c.outputAddr + c.nextCount ≤ L :=
    (Nat.add_le_add_left hnext _).trans (hdest.trans hs)
  have hPhi : c.factorAddr + c.factorLen ≤ L := by
    change phi + i.val * F + c.factorLen ≤ L
    rw [hcl, Nat.add_assoc]
    exact (Nat.add_le_add_left hspan phi).trans hp
  have hControl : c.ControlRegs s :=
    ⟨h.width_eq, h.alphabet_eq, rfl, rfl, h.factor_eq, h.summary_eq, h.stride_eq,
      h.count_eq, h.one_eq, h.two_eq, rfl, h.factor_words_eq.trans hcl.symm⟩
  refine (tabulate_stage_addresses c hW hq hSrc hDest hPhi hControl).frame.mono ?_
  intro t ht
  rcases ht with ⟨⟨hw, ha, hs', hd', hf, hr, hst, hco, h1, h2, hidx, hfw⟩, hframe⟩
  unfold P
  rw [hidx]
  refine ⟨hw, (hframe degree (by decide)).trans h.degree_eq, ha, hr, hst, hco, ?_,
    hfw.trans hcl, hidx, h1, h2, ?_⟩
  · rw [hf, hcl]
    change phi + i.val * F + F = phi + (i.val + 1) * F
    rw [Nat.add_one_mul, Nat.add_assoc]
  · rw [hs', hd']
    rcases h.buffers with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩

end DesignPIR.Lib.RTables
