import DesignPIR.Lib.RTables.Segments
import DesignPIR.Lib.RTreeTime.ClientPack
import DesignPIR.Lib.TreeServers.PrepRegionSource

open private inverseFillBody inverseFillCode inverse_fill_code_exec
  inversePackBody inversePackCode inverse_pack_code_exec inverseRecordValidCode
  inversePaddingCode inverseSentinelCode inverseRejectCode inverse_padding_code_exec
  inverse_sentinel_code_exec inverse_reject_code_exec inverseFillBank inversePackBank inverseAssembleBank
  loadInverseDescriptorCode load_inverse_descriptor_exec inverseStageBank
  inversePathNop inverse_path_nop_exec inverseRootZeroCode region_blocks_le_child_width
  inverseInitialFillBank inverseInitialClearCode inverseInitialLoadCode inverseInitialArrayStep
  inverseInitialPrefix inverse_initial_prefix_step InverseInitialState InverseInitialState.mk
  InverseInitialState.baseReg InverseInitialState.limit InverseInitialState.cursor
  InverseInitialState.lookupFrame InverseInitialState.packed
  from DesignPIR.Lib.TreeServers.RecordInverse

open private assemblePairBody assembleRegionRecordCore assemblePair_loop_step
  AssembleInvariant AssembleInvariant.mk AssembleInvariant.count AssembleInvariant.pairBase
  AssembleInvariant.recordBase AssembleInvariant.result AssembleInvariant.one
  RegionRecordResult.empty assembleRegionRecordCore_execWithin
  from DesignPIR.Lib.TreeServers.RegionRecord

/-! Address bounds for the canonical tree preprocessing inverse. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeServers Tables RTables Finset

attribute [local simp] segmentAddresses segmentData stepData_bin stepData_load stepData_const
  stepData_store stepData_copy stepData_width boundedAccess_bin boundedAccess_load
  boundedAccess_const boundedAccess_store boundedAccess_copy boundedAccess_width
  Data.set_regs_self Data.set_regs_of_ne Data.write_regs Data.set_mem BinOp.eval

private theorem inverse_fill_code_execBounded {W L base width value : ℕ} {x : Data 6} (hW : 0 < W)
    (hbase : x.regs 0 = base) (hwidth : x.regs 1 = width) (hv : x.regs 2 = value)
    (hend : Fits W (base + width)) (hAddress : base + width ≤ L) :
    ∃ y, ExecBounded W L inverseFillCode x y (5 * width + 4) ∧
      (∀ p < width, y.mem (base + p) = value) ∧
      (∀ a, a < base ∨ base + width ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y, he, hFilled, hFrame⟩ := inverse_fill_code_exec hW hbase hwidth hv hend
  refine ⟨y, ?_, hFilled, hFrame⟩
  refine Checks.at_execWithin (P := fun _ => True) ?_ he
  unfold inverseFillCode
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  let P (z : Data 6) := z.regs 0 = base ∧ z.regs 1 = width
  have hInitial : P ((x.set 3 0).set 4 1) := ⟨hbase, hwidth⟩
  refine (Checks.loop (P := P) ?_ hInitial).mono (fun _ _ => trivial)
  intro z hz hcond
  have hi : z.regs 3 < width := by simpa only [Cond.holds_lt, hz.2] using hcond
  refine Checks.segment ?_ ?_
  · have ha : base + z.regs 3 < L := by omega
    simpa (disch := decide) [inverseFillBody, hz.1] using ha
  · simp (disch := decide) [inverseFillBody, P, hz.1, hz.2]

private theorem inverse_pack_code_execBounded {W L base width m : ℕ} {x : Data 9} (hW : 0 < W)
    (hbase : x.regs 0 = base) (hwidth : x.regs 1 = width) (hmReg : x.regs 2 = m)
    (hend : Fits W (base + width)) (hm : m * width ≤ W)
    (hdigits : ∀ j < width, x.mem (base + j) < 2 ^ m) (hAddress : base + width ≤ L) :
    ∃ y, ExecBounded W L inversePackCode x y (8 * width + 5) ∧
      y.regs 3 = packedRecordWords x.mem base m width ∧ y.mem = x.mem := by
  obtain ⟨y, he, hPacked, hMem⟩ := inverse_pack_code_exec hW hbase hwidth hmReg hend hm hdigits
  refine ⟨y, ?_, hPacked, hMem⟩
  refine Checks.at_execWithin (P := fun _ => True) ?_ he
  unfold inversePackCode
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  let P (z : Data 9) := z.regs 0 = base ∧ z.regs 1 = width
  have hInitial : P (((x.set 3 0).set 4 0).set 5 1) := ⟨hbase, hwidth⟩
  refine (Checks.loop (P := P) ?_ hInitial).mono (fun _ _ => trivial)
  intro z hz hcond
  have hi : z.regs 4 < width := by simpa only [Cond.holds_lt, hz.2] using hcond
  refine Checks.segment ?_ ?_
  · have ha : base + z.regs 4 < L := by omega
    simpa (disch := decide) [inversePackBody, hz.1] using ha
  · simp (disch := decide) [inversePackBody, P, hz.1, hz.2]

private theorem assemble_region_record_core_execBounded {W L width : ℕ} {x : Data 11}
    {position letter : ℕ → ℕ} (hW : 0 < W)
    (bounds : RegionRecordBounds W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3)
      width position letter x.mem)
    (hPairs : x.regs 0 + 2 * x.regs 2 ≤ L) (hRecord : x.regs 1 + width ≤ L) :
    ∃ y, ExecBounded W L assembleRegionRecordCore x y (15 * x.regs 2 + 5) ∧
      RegionRecordResult (x.regs 1) (x.regs 2) (x.regs 3) width position letter x.mem y.mem (y.regs 4) ∧
      ∀ i : Fin 4, y.regs (i.castLE (by decide)) = x.regs (i.castLE (by decide)) := by
  obtain ⟨y, he, hResult, hRegs⟩ := assembleRegionRecordCore_execWithin hW bounds
  refine ⟨y, ?_, hResult, hRegs⟩
  refine Checks.at_execWithin (P := fun _ => True) ?_ he
  unfold assembleRegionRecordCore
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  refine Checks.seq (Checks.segment_state (by trivial)) ?_
  rintro _ rfl
  let P (z : Data 11) := AssembleInvariant x width position letter (z.regs 5) z
  have hInitial : P (((x.set 4 1).set 5 0).set 6 1) := by
    exact AssembleInvariant.mk rfl rfl rfl rfl rfl (RegionRecordResult.empty bounds.sentinel)
  refine (Checks.loop (P := P) ?_ hInitial).mono (fun _ _ => trivial)
  intro z hz hcond
  let i := z.regs 5
  have hi : i < x.regs 2 := by simpa only [Cond.holds_lt, (AssembleInvariant.count hz)] using hcond
  have hposRead : z.mem (z.regs 0 + (i + i)) = position i := by
    rw [(AssembleInvariant.pairBase hz), ← Nat.two_mul]
    exact ((AssembleInvariant.result hz).wordsOutside _ (bounds.pairsOutside i hi).1).trans (bounds.pairPosition i hi)
  have hPair0 : z.regs 0 + (i + i) < L := by
    rw [(AssembleInvariant.pairBase hz)]
    omega
  have hPair1 : z.regs 0 + (i + i) + 1 < L := by
    rw [(AssembleInvariant.pairBase hz)]
    omega
  have hRec : z.regs 1 + position i < L := by
    rw [(AssembleInvariant.recordBase hz)]
    exact (Nat.add_lt_add_left (bounds.positionLt i hi) _).trans_le hRecord
  have hsafe : Checks W L assemblePairBody z (fun _ => True) := by
    refine Checks.segment ?_ trivial
    dsimp only [i] at hposRead hPair0 hPair1 hRec
    simp (disch := decide) [assemblePairBody, Cond.holds_eq, AssembleInvariant.one hz,
      hposRead, hPair0, hPair1, hRec]
  obtain ⟨v, hv, hState, hIndex⟩ := assemblePair_loop_step bounds hz hi
  have hiPost : P v := by
    unfold P
    rw [hIndex]
    exact hState
  exact Checks.of_bounded (hsafe.at_execWithin hv) hiPost

private theorem assemble_region_record_execBounded {W L r width : ℕ} {x : Data r}
    {position letter : ℕ → ℕ}
    (bank : Fin 11 → Fin r) (hbank : Function.Injective bank) (hW : 0 < W)
    (bounds : RegionRecordBounds W (x.regs (bank 0)) (x.regs (bank 1)) (x.regs (bank 2))
      (x.regs (bank 3)) width position letter x.mem)
    (hPairs : x.regs (bank 0) + 2 * x.regs (bank 2) ≤ L) (hRecord : x.regs (bank 1) + width ≤ L) :
    ∃ y, ExecBounded W L (assembleRegionRecordCode bank) x y (15 * x.regs (bank 2) + 5) ∧
      RegionRecordResult (x.regs (bank 1)) (x.regs (bank 2)) (x.regs (bank 3))
        width position letter x.mem y.mem (y.regs (bank 4)) ∧
      (∀ i : Fin 4, y.regs (bank (i.castLE (by decide))) = x.regs (bank (i.castLE (by decide)))) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, he, ⟨hResult, hRegs⟩, hFrame⟩ :=
    TreeMain.execBounded_rename_post hbank (assemble_region_record_core_execBounded
      (x := x.comap bank) hW bounds hPairs hRecord)
  exact ⟨y, he, hResult, hRegs, hFrame⟩

set_option maxHeartbeats 1200000 in
private theorem inverse_record_valid_code_execBounded {W L pairBase recordBase geom count width m child mask shared : ℕ}
    {positions : ℕ → ℕ} {x : Data 32} (hW : 0 < W)
    (call : RecordInverseCall W pairBase recordBase geom count width m child mask shared positions x)
    (hGeometry : geom + count ≤ L) (hPairs : pairBase + 2 * (count + width) ≤ L)
    (hRecord : recordBase + width ≤ L)
    (hpad : child >>> (m * count) = 0) :
    let pairs := regionAssignments positions child mask shared m count width
    ∃ y, ExecBounded W L inverseRecordValidCode x y
      (regionAssignmentsTime count width + 2 + (5 * width + 4) + (15 * pairs.length + 5) + (8 * width + 7)) ∧
      RecordInverseResult pairBase recordBase count width m child pairs x y := by
  let pairs := regionAssignments positions child mask shared m count width
  have hlen : pairs.length ≤ count + width := by
    change (regionAssignments positions child mask shared m count width).length ≤ _
    simpa [regionAssignments] using shared_rank_le mask width
  obtain ⟨a, ha, ⟨haCount, haMem, haInputs⟩, haFrame⟩ := TreeMain.execBounded_rename_post
    (Fin.castAdd_injective 18 14) (region_assignments_code_execBounded call.assignments hGeometry hPairs)
  have ha4 : a.regs 4 = m := (haInputs 4).trans call.assignments.letterBits_reg
  have ha3 : a.regs 3 = width := (haInputs 3).trans call.assignments.width_reg
  have ha0 : a.regs 0 = pairBase := (haInputs 0).trans call.assignments.pairBase_reg
  have ha18 : a.regs 18 = recordBase := (haFrame 18 (by decide)).trans call.recordBase_reg
  obtain ⟨b, hb, hbQ, hbOne, hbMem⟩ := inverse_sentinel_code_exec ha4 call.assignments.digit_fits
  have hb' : ExecBounded W L inverseSentinelCode a b 2 :=
    ExecBounded.of_execWithin_regOnly (by decide) hb
  have hb18 : b.regs 18 = recordBase := (hb.regs_eq (by decide)).trans ha18
  have hb3 : b.regs 3 = width := (hb.regs_eq (by decide)).trans ha3
  have hb4 : b.regs 4 = m := (hb.regs_eq (by decide)).trans ha4
  have hb0 : b.regs 0 = pairBase := (hb.regs_eq (by decide)).trans ha0
  have hb8 : b.regs 8 = pairs.length := (hb.regs_eq (by decide)).trans haCount
  have hfill : ∃ y, ExecBounded W L inverseFillCode (b.comap inverseFillBank) y (5 * width + 4) ∧
      (∀ p < width, y.mem (recordBase + p) = 2 ^ m) ∧
      (∀ a, a < recordBase ∨ recordBase + width ≤ a → y.mem a = b.mem a) :=
    inverse_fill_code_execBounded hW hb18 hb3 hbQ call.record_end_fits hRecord
  obtain ⟨c, hc, ⟨hcSentinel, hcMem⟩, hcFrame⟩ := TreeMain.execBounded_rename_post
    (show inverseFillBank.Injective by decide) hfill
  change ∀ a, a < recordBase ∨ recordBase + width ≤ a → c.mem a = b.mem a at hcMem
  have hc18 : c.regs 18 = recordBase := (hc.regs_eq (by decide)).trans hb18
  have hc0 : c.regs 0 = pairBase := (hcFrame 0 (by decide)).trans hb0
  have hc8 : c.regs 8 = pairs.length := (hcFrame 8 (by decide)).trans hb8
  have hcQ : c.regs 21 = 2 ^ m := (hc.regs_eq (by decide)).trans hbQ
  have hsep (i : ℕ) (hi : i < pairs.length) :
      (pairBase + 2 * i < recordBase ∨ recordBase + width ≤ pairBase + 2 * i) ∧
      (pairBase + 2 * i + 1 < recordBase ∨ recordBase + width ≤ pairBase + 2 * i + 1) := by
    have hdis := call.disjoint
    omega
  have hbounds : RegionRecordBounds W (c.regs (inverseAssembleBank 0)) (c.regs (inverseAssembleBank 1))
      (c.regs (inverseAssembleBank 2)) (c.regs (inverseAssembleBank 3)) width
      (fun i => (pairs.getD i (0, 0)).1) (fun i => (pairs.getD i (0, 0)).2) c.mem := by
    change RegionRecordBounds W (c.regs 0) (c.regs 18) (c.regs 8) (c.regs 21) width _ _ c.mem
    rw [hc0, hc18, hc8, hcQ]
    refine ⟨call.assignments.pair_fits.of_le (by omega), ?_, ?_, call.position_lt,
      call.letter_lt, ?_, ?_, hcSentinel, hsep⟩
    · intro i hi
      exact call.assignments.pair_fits.of_le (by omega)
    · intro p hp
      exact call.record_end_fits.of_le (Nat.add_le_add_left hp.le _)
    · intro i hi
      rw [hcMem _ (hsep i hi).1, hbMem]
      exact haMem.position i hi
    · intro i hi
      rw [hcMem _ (hsep i hi).2, hbMem]
      exact haMem.letter i hi
  have hPairs' : c.regs (inverseAssembleBank 0) + 2 * c.regs (inverseAssembleBank 2) ≤ L := by
    change c.regs 0 + 2 * c.regs 8 ≤ L
    rw [hc0, hc8]
    omega
  have hRecord' : c.regs (inverseAssembleBank 1) + width ≤ L := by
    change c.regs 18 + width ≤ L
    rwa [hc18]
  obtain ⟨d, hd, hdAsm, _, hdFrame⟩ := assemble_region_record_execBounded inverseAssembleBank
    (by decide) hW hbounds hPairs' hRecord'
  change ExecBounded W L _ _ _ (15 * c.regs 8 + 5) at hd
  rw [hc8] at hd
  change RegionRecordResult (c.regs 18) (c.regs 8) (c.regs 21) width _ _ c.mem d.mem (d.regs 19) at hdAsm
  rw [hc18, hc8, hcQ] at hdAsm
  have hdOne : d.regs 22 = 1 := (hdFrame 22 (by decide)).trans ((hcFrame 22 (by decide)).trans hbOne)
  have hd18 : d.regs 18 = recordBase := (hd.regs_eq (by decide)).trans hc18
  have hd3 : d.regs 3 = width := (hdFrame 3 (by decide)).trans ((hc.regs_eq (by decide)).trans hb3)
  have hd4 : d.regs 4 = m := (hdFrame 4 (by decide)).trans ((hcFrame 4 (by decide)).trans hb4)
  let finish : Code Basis.standard 32 :=
    .branch (.eq 19 22) (inversePackCode.rename inversePackBank) (.op (.const 20 0))
  obtain ⟨y, hy, hyFlag, hyData, hyZero, hyMem⟩ : ∃ y,
      ExecBounded W L finish d y (8 * width + 7) ∧
      y.regs 19 = d.regs 19 ∧ (y.regs 19 = 1 → y.regs 20 = packedRecordWords d.mem recordBase m width) ∧
      (y.regs 19 = 0 → y.regs 20 = 0) ∧ y.mem = d.mem := by
    by_cases hdFlag : d.regs 19 = 1
    · have hdDigits (p : ℕ) (hp : p < width) : d.mem (recordBase + p) < 2 ^ m := by
        obtain ⟨i, hi, he⟩ := call.cover ⟨p, hp⟩
        change (pairs.getD i (0, 0)).1 = p at he
        rw [← he, hdAsm.assigned hdFlag i hi]
        exact call.letter_lt i hi
      have hwidth : m * width ≤ W :=
        (Nat.mul_le_mul_left m (le_max_right count width)).trans call.assignments.total_bits
      have hp : ∃ y, ExecBounded W L inversePackCode (d.comap inversePackBank) y (8 * width + 5) ∧
          y.regs 3 = packedRecordWords d.mem recordBase m width ∧ y.mem = d.mem :=
        inverse_pack_code_execBounded hW hd18 hd3 hd4 call.record_end_fits hwidth hdDigits hRecord
      obtain ⟨y, hy, ⟨hyValue, hyMem⟩, hyFrame⟩ := TreeMain.execBounded_rename_post
        (show inversePackBank.Injective by decide) hp
      have hcond : (Cond.eq 19 22).Holds d := by simp [Cond.holds_eq, hdOne, hdFlag]
      have hyFlag := hyFrame 19 (by decide)
      refine ⟨y, (hy.branch_pos hcond).mono (by omega), hyFlag, fun _ => hyValue, ?_, hyMem⟩
      intro hz
      omega
    · have hz := hdAsm.flagBit.resolve_right hdFlag
      have hcond : ¬ (Cond.eq 19 22).Holds d := by simp [Cond.holds_eq, hdOne, hdFlag]
      let y := d.set 20 0
      have hy : ExecBounded W L (.op (.const 20 0) : Code Basis.standard 32) d y 1 :=
        ExecBounded.const (fits_zero W)
      have hyFlag : y.regs 19 = d.regs 19 := rfl
      refine ⟨y, (hy.branch_neg hcond).mono (by omega), hyFlag, ?_, fun _ => rfl, rfl⟩
      intro hh
      omega
  refine ⟨y, ?_, ?_⟩
  · change ExecBounded W L inverseRecordValidCode x y
      (regionAssignmentsTime count width + 2 + (5 * width + 4) + (15 * pairs.length + 5) + (8 * width + 7))
    exact (ha.seq (hb'.seq (hc.seq (hd.seq hy)))).mono (by omega)
  refine ⟨hyFlag ▸ hdAsm.flagBit, ?_, ?_, hyZero, ?_, ?_⟩
  · rw [hyFlag, hdAsm.consistent, and_iff_right hpad]
  · intro h
    simpa only [hyMem] using hyData h
  · intro _
    refine ⟨c.mem, ?_⟩
    simpa only [hyMem, hyFlag] using hdAsm
  · intro p hp hr
    exact (congrFun hyMem p).trans ((hdAsm.wordsOutside p hr).trans
      ((hcMem p hr).trans ((congrFun hbMem p).trans (haMem.frame p hp))))

/-- Reject nonzero high padding, otherwise invert the checked assignments and pack their
parent record. The caller supplies the decoded geometry row and valid pair placement. -/
private theorem record_inverse_code_execBounded {W L pairBase recordBase geom count width m child mask shared : ℕ}
    {positions : ℕ → ℕ} {x : Data 32} (hW : 0 < W)
    (call : RecordInverseCall W pairBase recordBase geom count width m child mask shared positions x)
    (hGeometry : geom + count ≤ L) (hPairs : pairBase + 2 * (count + width) ≤ L)
    (hRecord : recordBase + width ≤ L) :
    let pairs := regionAssignments positions child mask shared m count width
    ∃ y, ExecBounded W L recordInverseCode x y (recordInverseTime count width) ∧
      RecordInverseResult pairBase recordBase count width m child pairs x y := by
  let pairs := regionAssignments positions child mask shared m count width
  have hlen : pairs.length ≤ count + width := by
    change (regionAssignments positions child mask shared m count width).length ≤ _
    simpa [regionAssignments] using shared_rank_le mask width
  have hwidth : m * count ≤ W :=
    (Nat.mul_le_mul_left m (le_max_left count width)).trans call.assignments.total_bits
  obtain ⟨a, ha, haZero, haHigh, haMem⟩ := inverse_padding_code_exec
    call.assignments.count_reg call.assignments.letterBits_reg call.assignments.terminal_reg
    call.assignments.terminal_fits hwidth
  have ha' : ExecBounded W L inversePaddingCode x a 3 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha
  by_cases hpad : child >>> (m * count) = 0
  · have hcond : (Cond.eq 24 23).Holds a := by simp [Cond.holds_eq, haZero, haHigh, hpad]
    have hcall : RecordInverseCall W pairBase recordBase geom count width m child mask shared positions a := by
      refine ⟨?_, (ha.regs_eq (by decide)).trans call.recordBase_reg, call.record_end_fits,
        call.disjoint, call.position_lt, call.letter_lt, call.cover⟩
      have hgeometry := call.assignments
      refine ⟨(ha.regs_eq (by decide)).trans hgeometry.pairBase_reg,
        (ha.regs_eq (by decide)).trans hgeometry.geom_reg,
        (ha.regs_eq (by decide)).trans hgeometry.count_reg,
        (ha.regs_eq (by decide)).trans hgeometry.width_reg,
        (ha.regs_eq (by decide)).trans hgeometry.letterBits_reg,
        (ha.regs_eq (by decide)).trans hgeometry.terminal_reg,
        (ha.regs_eq (by decide)).trans hgeometry.mask_reg,
        (ha.regs_eq (by decide)).trans hgeometry.shared_reg, ?_,
        hgeometry.geom_fits, hgeometry.pair_fits, hgeometry.terminal_fits,
        hgeometry.mask_fits, hgeometry.shared_fits, hgeometry.digit_fits, hgeometry.total_bits,
        hgeometry.disjoint⟩
      intro j hj
      change a.mem _ = _
      rw [haMem]
      exact hgeometry.geometry j hj
    obtain ⟨y, hy, hpost⟩ := inverse_record_valid_code_execBounded hW hcall hGeometry hPairs hRecord hpad
    refine ⟨y, (ha'.seq (hy.branch_pos hcond)).mono ?_, ?_⟩
    · unfold regionAssignmentsTime recordInverseTime
      dsimp only [pairs] at hlen
      omega
    · exact ⟨hpost.flagBit, hpost.valid, hpost.packed, hpost.rejected, hpost.assembled,
        fun p hp hr => (hpost.frame p hp hr).trans (congrFun haMem p)⟩
  · have hcond : ¬ (Cond.eq 24 23).Holds a := by simp [Cond.holds_eq, haZero, haHigh, hpad]
    obtain ⟨y, hy, hyFlag, hyResult, hyMem⟩ := inverse_reject_code_exec (W := W) (x := a)
    have hy' : ExecBounded W L inverseRejectCode a y 2 :=
      ExecBounded.of_execWithin_regOnly (by decide) hy
    refine ⟨y, (ha'.seq (hy'.branch_neg hcond)).mono ?_, ?_⟩
    · unfold recordInverseTime
      omega
    · refine ⟨Or.inl hyFlag, ?_, ?_, fun _ => hyResult, ?_, ?_⟩
      · simp [hyFlag, hpad]
      · simp [hyFlag]
      · exact fun h => (hpad h).elim
      · exact fun p _ _ => congrFun (hyMem.trans haMem) p

/-- The original descriptor stage accesses only the selected row, its geometry, and
the pair and record workspaces. -/
private theorem inverse_stage_code_execBounded {W L i : ℕ} {x : Data 40} (hW : 0 < W)
    (row : InverseDescriptor) (positions : ℕ → ℕ)
    (hone : x.regs 37 = 1) (hfit : Fits W (x.regs 32 + 6 * i + 5))
    (hRowAddress : x.regs 32 + 6 * i + 5 < L)
    (hGeometryAddress : row.geometryPositionBase + row.positionCount ≤ L)
    (hPairAddress : x.regs 33 + 2 * (row.positionCount + row.recordWidth) ≤ L)
    (hRecordAddress : x.regs 34 + row.recordWidth ≤ L)
    (hrow : Block.HoldsList (x.regs 32 + 6 * i) row.words x.mem)
    (hcall : ∀ a, InverseStageLoaded row x a →
      RecordInverseCall W (x.regs 33) (x.regs 34) row.geometryPositionBase row.positionCount
        row.recordWidth row.letterBits (x.regs 20) row.sharedMask row.sharedWord positions
        (a.comap inverseStageBank)) :
    let pairs := regionAssignments positions (x.regs 20) row.sharedMask row.sharedWord row.letterBits
      row.positionCount row.recordWidth
    ∃ y, ExecBounded W L (inverseStageCode i) x y (recordInverseTime row.positionCount row.recordWidth + 16) ∧
      RecordInverseResult (x.regs 33) (x.regs 34) row.positionCount row.recordWidth row.letterBits
        (x.regs 20) pairs (x.comap inverseStageBank) (y.comap inverseStageBank) ∧
      y.regs 32 = x.regs 32 ∧ y.regs 33 = x.regs 33 ∧ y.regs 34 = x.regs 34 ∧ y.regs 37 = x.regs 37 := by
  obtain ⟨a, ha, haLoaded⟩ := load_inverse_descriptor_exec row hone hfit hrow
  have haBound : ExecBounded W L (loadInverseDescriptorCode i) x a 16 := by
    refine Checks.at_execWithin (P := fun _ => True) ?_ ha
    refine Checks.segment ?_ trivial
    simp (disch := decide) [loadInverseDescriptorCode, hone]
    omega
  obtain ⟨y, hy, hresult, hframe⟩ := TreeMain.execBounded_rename_post (Fin.castAdd_injective 32 8)
    (record_inverse_code_execBounded hW (hcall a haLoaded) hGeometryAddress hPairAddress hRecordAddress)
  refine ⟨y, (haBound.seq hy).mono (by omega), ?_, (hframe 32 (by decide)).trans haLoaded.descriptorBase,
    (hframe 33 (by decide)).trans haLoaded.pairScratch, (hframe 34 (by decide)).trans haLoaded.recordScratch,
    (hframe 37 (by decide)).trans haLoaded.one⟩
  exact ⟨hresult.flagBit, hresult.valid, hresult.packed, hresult.rejected, hresult.assembled,
    fun p hp hr => (hresult.frame p hp hr).trans (congrFun haLoaded.mem p)⟩

open Classical in
/-- A row for one selected component. The packed child enters in slot 20, and
the resulting optional parent code agrees with the typed padded inverse. -/
private theorem inverse_stage_code_exec_paddedBounded {Alphabet : Type}
    {W L i j jStar m : ℕ} {x : Data 40} (hW : 0 < W) (hm : 0 < m)
    (letter : Alphabet ≃ Fin (2 ^ m)) (diamond : Alphabet) (hzero : (letter diamond).val = 0)
    (labels : TruncationLabels j jStar) (p : TabulationPair Alphabet labels)
    (hpath : (labels.path p.1).Valid)
    (z : Fin (lagrangeWidth (j - jStar)) → Fin (lagrangeWidth jStar) → Alphabet)
    (hchild : x.regs 20 = (recordCode (TreeBuild.childLetterCoord letter) z).val)
    (hchildWidth : m * lagrangeWidth jStar * lagrangeWidth (j - jStar) ≤ W)
    (geomBase : ℕ) (positions : ℕ → ℕ)
    (hgeom : ∀ (ν : Fin (truncationBlocks j jStar)) (k : Fin (lagrangeWidth jStar)),
      positions (ν.val * lagrangeWidth jStar + k.val) = ((labels.path p.1).terminalEmbedding ν k).val)
    (space : InverseStageSpace W i
      ⟨recordPositionMask (labels.path p.1).sharedPositions,
        (packedSharedCode letter (labels.path p.1).sharedPositions p.2).val, lagrangeWidth j, m,
        geomBase, truncationBlocks j jStar * lagrangeWidth jStar⟩ positions x)
    (hRowAddress : x.regs 32 + 6 * i + 5 < L)
    (hGeometryAddress : geomBase + truncationBlocks j jStar * lagrangeWidth jStar ≤ L)
    (hPairAddress : x.regs 33 + 2 * (truncationBlocks j jStar * lagrangeWidth jStar + lagrangeWidth j) ≤ L)
    (hRecordAddress : x.regs 34 + lagrangeWidth j ≤ L) :
    let count := truncationBlocks j jStar * lagrangeWidth jStar
    let width := lagrangeWidth j
    ∃ y, ExecBounded W L (inverseStageCode i) x y (recordInverseTime count width + 16) ∧
      inversePathValue y = (recoverPaddedParent diamond labels p (region_blocks_le_child_width j jStar) z).map
        (fun word => (recordCode letter word).val) ∧
      (∀ a, (a < x.regs 33 ∨ x.regs 33 + 2 * (count + width) ≤ a) →
        (a < x.regs 34 ∨ x.regs 34 + width ≤ a) → y.mem a = x.mem a) ∧
      ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q := by
  let path := labels.path p.1
  let width := lagrangeWidth j
  let count := truncationBlocks j jStar * lagrangeWidth jStar
  let row : InverseDescriptor := ⟨recordPositionMask path.sharedPositions,
    (packedSharedCode letter path.sharedPositions p.2).val, width, m, geomBase, count⟩
  have hspace : InverseStageSpace W i row positions x := space
  have hwidth : m * width ≤ W :=
    (Nat.mul_le_mul_left m (le_max_right count width)).trans hspace.wordBits
  have hmask : Fits W row.sharedMask :=
    (word_of_bits_lt (ind path.sharedPositions)).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_left _ hm).trans hwidth))
  have hshared : Fits W row.sharedWord :=
    (packedSharedCode letter path.sharedPositions p.2).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left m (card_le_univ _)).trans
        (by simpa only [Fintype.card_fin] using hwidth)))
  have hchildFit : Fits W (x.regs 20) := by
    rw [hchild]
    exact (recordCode (TreeBuild.childLetterCoord letter) z).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) hchildWidth)
  have hcall (a : Data 40) (ha : InverseStageLoaded row x a) :
      RecordInverseCall W (x.regs 33) (x.regs 34) geomBase count width m (x.regs 20)
        row.sharedMask row.sharedWord positions (a.comap inverseStageBank) := by
    obtain ⟨hpos, hletter, hcover⟩ := region_assignments_cover path hpath positions hgeom
      (terminal := x.regs 20) (shared := row.sharedWord) (m := m)
    refine ⟨?_, ha.recordBase, hspace.recordFits, hspace.buffersDisjoint, hpos, hletter, hcover⟩
    refine ⟨ha.pairBase, ha.geomBase, ha.count, ha.width, ha.letterBits, ha.child, ha.mask, ha.shared,
      ?_, hspace.geomFits, hspace.pairFits, hchildFit, hmask, hshared, hspace.digitFits, hspace.wordBits,
      hspace.geomOutsidePairs⟩
    intro k hk
    exact (congrFun ha.mem (geomBase + k)).trans (hspace.geomStored k hk)
  obtain ⟨y, hy, hyResult, _⟩ := inverse_stage_code_execBounded hW row positions hspace.one hspace.rowFits
    hRowAddress hGeometryAddress hPairAddress hRecordAddress hspace.rowStored hcall
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · rw [hchild] at hyResult
    have hresult := record_inverse_result_padded letter diamond hzero path hpath positions hgeom p.2 z
      (region_blocks_le_child_width j jStar) hyResult
    change _ = inversePathValue y at hresult
    unfold recoverPaddedParent
    by_cases hpad : ∀ k : Fin (lagrangeWidth (j - jStar)), truncationBlocks j jStar ≤ k.val →
        z k = fun _ => diamond
    · rw [ite_eq_left hpad] at hresult ⊢
      exact hresult.symm
    · rw [ite_eq_right hpad] at hresult ⊢
      exact hresult.symm
  · have hcount : (regionAssignments positions (x.regs 20) row.sharedMask row.sharedWord m count width).length ≤
        count + width := by
      simpa [regionAssignments] using shared_rank_le row.sharedMask width
    intro a ha hr
    apply hyResult.frame a _ hr
    change a < x.regs 33 ∨ x.regs 33 + 2 *
      (regionAssignments positions (x.regs 20) row.sharedMask row.sharedWord m count width).length ≤ a
    exact ha.imp id (fun h => by omega)
  · intro q hq ht
    apply hy.regs_eq
    change (loadInverseDescriptorCode i).Preserves q ∧ (recordInverseCode.rename inverseStageBank).Preserves q
    constructor
    · change (loadInverseDescriptorCode 0).Preserves q
      exact (show ∀ k : Fin 40, 32 ≤ k.val → k ≠ 38 → (loadInverseDescriptorCode 0).Preserves k by
        decide) q hq ht
    · apply Code.preserves_rename_of_forall_ne
      intro k hk
      have hk' : (inverseStageBank k).val < 32 := k.isLt
      rw [hk] at hk'
      omega

/-- Recovered indices use a single packed database address. Rejection and
out-of-range indices return zero. -/
private theorem inverse_root_read_code_execBounded {W L n : ℕ} {x : Data 40} (hW : 0 < W)
    (db : Bits n) (hone : x.regs 37 = 1) (hlen : x.regs 36 = n) (hn : Fits W n)
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (haddr : ∀ i : Fin n, Fits W (x.regs 35 + i.val / W))
    (hBelow : ∀ i : Fin n, x.regs 35 + i.val / W < L) :
    ∃ y, ExecBounded W L inverseRootReadCode x y 10 ∧
      y.regs 21 = (inverseRootValue db (inversePathValue x)).val ∧ y.mem = x.mem := by
  have hzero : ExecBounded W L inverseRootZeroCode x (x.set 21 0) 1 := ExecBounded.const (fits_zero W)
  unfold inverseRootReadCode
  by_cases hv : x.regs 19 = 1
  · have hvalid : (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
    by_cases hi : x.regs 20 < n
    · have hindex : (Cond.lt 20 36).Holds x := by rwa [Cond.holds_lt, hlen]
      let i : Fin n := ⟨x.regs 20, hi⟩
      obtain ⟨y, hy, hvalue, _, _, hmem, _⟩ := read_bit_code_execBounded_of_pack
        (x := x) (dst := 21) (base := 35) (index := 20) (width := 30) (addr := 22) (offset := 23)
        (by decide) hW i rfl (hn.of_le hi.le) hdb (haddr i) (hBelow i)
      exact ⟨y, (hy.branch_pos hindex).branch_pos hvalid,
        by simpa only [inversePathValue, ite_eq_left hv, inverseRootValue, dite_eq_left hi] using hvalue, hmem⟩
    · have hindex : ¬(Cond.lt 20 36).Holds x := by rwa [Cond.holds_lt, hlen]
      refine ⟨x.set 21 0, ((hzero.branch_neg hindex).branch_pos hvalid).mono (by decide), ?_, rfl⟩
      simp [Data.set, inversePathValue, hv, inverseRootValue, hi]
  · have hvalid : ¬(Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
    refine ⟨x.set 21 0, (hzero.branch_neg hvalid).mono (by decide), ?_, rfl⟩
    simp [Data.set, inversePathValue, hv, inverseRootValue]

/-- Run the inverse on the actual selected component path. The terminal input may
already be rejected. Descriptors, database and all other memory before scratch survive. -/
private theorem inverse_path_code_exec_recoverBounded {n J jStar j e W L T keep : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (z : Option (Fin (lagrangeWidth j) → Alphabet))
    {x : Data 40} (hW : 0 < W) (hone : x.regs 37 = 1)
    (hkeep : keep ≤ x.regs 33 ∧ keep ≤ x.regs 34)
    (hStage : inversePathDepth path * jStar ≤ J)
    (hPair : x.regs 33 + 4 * lagrangeWidth J ≤ x.regs 34)
    (hRecord : x.regs 34 + lagrangeWidth J ≤ L)
    (hready : InversePathReady W T keep geometry x path κ)
    (hz : inversePathValue x = z.map (fun v => (recordCode (inversePathLetterCode path) v).val)) :
    ∃ y, ExecBounded W L (inversePathCode (inversePathDepth path)) x y
        (inversePathDepth path * (T + 2) + 1) ∧
      inversePathValue y = (z.bind (recoverRootRecord path κ)).map
        (fun r => (recordCode (m := 1) TwoBuild.binaryLetter r).val) ∧
      (∀ a < keep, y.mem a = x.mem a) ∧
      ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q := by
  induction path generalizing x with
  | root =>
    refine ⟨x, ?_, ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
    · simpa only [inversePathDepth, inversePathCode, Nat.zero_mul, Nat.zero_add] using
        (ExecBounded.of_execWithin_regOnly (L := L)
          (by trivial : IsRegOnlyCode inversePathNop) (inverse_path_nop_exec (W := W) (x := x)))
    · cases z <;> exact hz
  | @child j e Alphabet X I O _ _ _ _ _ D task diamond parent hParent stage _ _ _ _ ih =>
    rw [inversePathDepth, inversePathCode]
    rw [InversePathReady] at hready
    obtain ⟨hancestor, hstage, hchildWidth, hgeom⟩ := hready
    cases z with
    | none =>
      have hflag : x.regs 19 ≠ 1 := by
        intro hf
        simp [inversePathValue, hf] at hz
      have hcond : ¬ (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
      have hnop : ExecBounded W L inversePathNop x x 1 :=
        ExecBounded.of_execWithin_regOnly (by trivial) inverse_path_nop_exec
      refine ⟨x, (hnop.branch_neg hcond).mono ?_, hz,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
      rw [Nat.succ_mul]
      omega
    | some z =>
      have hDepth : (inversePathDepth parent + 1) * jStar ≤ J := hStage
      have hSmallStage : inversePathDepth parent * jStar ≤ J :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hDepth
      have hj : jStar ≤ j := by
        rw [inverse_path_stage_eq parent]
        rw [Nat.add_mul, Nat.one_mul] at hDepth
        omega
      have hWidth : lagrangeWidth j ≤ lagrangeWidth J := by
        have hjJ : j ≤ J := (inverse_path_stage_eq parent).trans_le (Nat.sub_le ..)
        unfold lagrangeWidth
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hjJ 1)) 1
      have hCount := inverse_terminal_count_le_width hj
      have hKeepAddress : keep ≤ L := hkeep.2.trans ((Nat.le_add_right _ _).trans hRecord)
      have hPairs : x.regs 33 + 2 * (truncationBlocks j jStar * lagrangeWidth jStar + lagrangeWidth j) ≤ L := by
        omega
      have hRecords : x.regs 34 + lagrangeWidth j ≤ L := by omega
      have hflag : x.regs 19 = 1 := by
        by_contra hf
        simp [inversePathValue, hf] at hz
      have hcond : (Cond.eq 19 37).Holds x := by rwa [Cond.holds_eq, hone]
      have hrecord : x.regs 20 = (recordCode (TreeBuild.childLetterCoord (inversePathLetterCode parent)) z).val := by
        rw [inversePathValue, ite_eq_left hflag] at hz
        exact Option.some.inj hz
      obtain ⟨a, ha, hav, haMem, haRegs⟩ := inverse_stage_code_exec_paddedBounded hW
        (inverse_path_letter_bits_pos parent) (inversePathLetterCode parent) diamond
        (inverse_path_letter_code_zero parent) stage.labels κ.2
        (stage.valid.labels_valid.path_valid κ.2.1) z hrecord hchildWidth
        (geometry (inversePathDepth parent)).1 (geometry (inversePathDepth parent)).2 hgeom hstage.space
        (hstage.descriptorEnd.trans_le hKeepAddress) (hstage.geometryEnd.trans hKeepAddress) hPairs hRecords
      have hmem (k : ℕ) (hk : k < keep) : a.mem k = x.mem k :=
        haMem k (Or.inl (hk.trans_le hkeep.1)) (Or.inl (hk.trans_le hkeep.2))
      have hone' := (haRegs 37 (by decide) (by decide)).trans hone
      have hkeep' : keep ≤ a.regs 33 ∧ keep ≤ a.regs 34 := by
        rw [haRegs 33 (by decide) (by decide), haRegs 34 (by decide) (by decide)]
        exact hkeep
      have hPair' : a.regs 33 + 4 * lagrangeWidth J ≤ a.regs 34 := by
        rwa [haRegs 33 (by decide) (by decide), haRegs 34 (by decide) (by decide)]
      have hRecord' : a.regs 34 + lagrangeWidth J ≤ L := by
        rwa [haRegs 34 (by decide) (by decide)]
      obtain ⟨y, hy, hyv, hyMem, hyRegs⟩ := ih κ.1 _ hone' hkeep' hSmallStage hPair' hRecord'
        (InversePathReady.transfer parent κ.1 hancestor haRegs hmem) hav
      have ha' := ha.mono hstage.time
      refine ⟨y, ((ha'.seq hy).branch_pos hcond).mono ?_, hyv,
        fun k hk => (hyMem k hk).trans (hmem k hk),
        fun q hq ht => (hyRegs q hq ht).trans (haRegs q hq ht)⟩
      rw [Nat.succ_mul]
      omega

/-- Evaluate the padded array entry using only the decoded component rows and a
single packed database read after successful inversion. -/
private theorem inverse_array_lookup_code_exec_paddedBounded {n J jStar j e W L T keep : ℕ} {Alphabet X I O : Type}
    {D : ℕ} {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (hD : D ≤ lagrangeWidth j)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (z : Fin (lagrangeWidth j) → Alphabet) (db : Bits n)
    {x : Data 40} (hW : 0 < W) (hone : x.regs 37 = 1) (hlen : x.regs 36 = n) (hn : Fits W n)
    (hkeep : keep ≤ x.regs 33 ∧ keep ≤ x.regs 34)
    (hStage : inversePathDepth path * jStar ≤ J)
    (hPair : x.regs 33 + 4 * lagrangeWidth J ≤ x.regs 34)
    (hRecord : x.regs 34 + lagrangeWidth J ≤ L)
    (hready : InversePathReady W T keep geometry x path κ)
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hdbEnd : x.regs 35 + (pack W db).length ≤ keep)
    (haddr : ∀ i : Fin n, Fits W (x.regs 35 + i.val / W))
    (hz : inversePathValue x = some (recordCode (inversePathLetterCode path) z).val) :
    ∃ y, ExecBounded W L (inverseArrayLookupCode (inversePathDepth path)) x y
        (inversePathDepth path * (T + 2) + 11) ∧
      y.regs 21 = (TreeMain.paddedArrayLookup path hD db κ z).val ∧
      (∀ a < keep, y.mem a = x.mem a) ∧
      ∀ q : Fin 40, 32 ≤ q.val → q ≠ 38 → y.regs q = x.regs q := by
  obtain ⟨a, ha, hav, hamem, hareg⟩ := inverse_path_code_exec_recoverBounded path κ geometry (some z)
    hW hone hkeep hStage hPair hRecord hready hz
  have hbase := hareg 35 (by decide) (by decide)
  have hlen' := (hareg 36 (by decide) (by decide)).trans hlen
  have hone' := (hareg 37 (by decide) (by decide)).trans hone
  have hpack' : Block.HoldsList (a.regs 35) (pack W db) a.mem := by
    rw [hbase]
    intro k
    have hk : k.val < (pack W db).length := k.isLt
    have hkEnd : x.regs 35 + k.val < keep := by omega
    exact (hamem _ hkEnd).trans (hdb.get _ hk)
  have hKeepAddress : keep ≤ L := hkeep.2.trans ((Nat.le_add_right _ _).trans hRecord)
  have hBelow (i : Fin n) : a.regs 35 + i.val / W < L := by
    rw [hbase]
    exact ((Nat.add_lt_add_left (div_lt_pack_length hW db i) _).trans_le hdbEnd).trans_le hKeepAddress
  obtain ⟨y, hy, hyv, hymem⟩ := inverse_root_read_code_execBounded hW db hone' hlen' hn hpack'
    (fun i => hbase.symm ▸ haddr i) hBelow
  refine ⟨y, (ha.seq hy).mono (by omega), ?_, fun k hk => (congrFun hymem k).trans (hamem k hk), ?_⟩
  · rw [hyv, hav]
    change (inverseRootValue db ((recoverRootRecord path κ z).map
      (fun r => (recordCode (m := 1) TwoBuild.binaryLetter r).val))).val = _
    rw [inverse_root_value_eq_read_root_word, padded_array_lookup_eq_recover_root]
  · intro q hq hq38
    have hp : inverseRootReadCode.Preserves q :=
      (show ∀ r : Fin 40, 32 ≤ r.val → inverseRootReadCode.Preserves r by decide) q hq
    exact (hy.regs_eq hp).trans (hareg q hq hq38)

private theorem inverse_initial_clear_execBounded {W L N base : ℕ} {x : Data 48} (hW : 0 < W)
    (bits : Bits N) (hbase : x.regs 40 = base) (hN : x.regs 42 = N) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N)) (hAddress : base + packedWordCount W N ≤ L) :
    ∃ y, ExecBounded W L inverseInitialClearCode x y (5 * packedWordCount W N + 14) ∧
      InverseInitialState (W := W) bits base x 0 y := by
  obtain ⟨a, ha, haCount, haN, haMem, haFrame⟩ := packed_word_count_code_exec_within
    (x := x) (dst := 43) (len := 42) (width := 44) (rem := 45) (scratch := 46)
    (by decide) hW (hN.symm ▸ hfitN)
  have haBound : ExecBounded W L (packedWordCountCode 43 42 44 45 46) x a 8 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha
  let b := a.set 44 0
  have hb : ExecBounded W L (.op (.const 44 0) : Code Basis.standard 48) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hbbase : b.regs 40 = base := (haFrame 40 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbase
  have hbN : b.regs 42 = N := haN.trans hN
  have hbcount : b.regs 43 = packedWordCount W N := haCount.trans (congrArg (packedWordCount W) hN)
  have hclear : ∃ c, ExecBounded W L inverseFillCode (b.comap inverseInitialFillBank) c
      (5 * packedWordCount W N + 4) ∧
      (∀ p < packedWordCount W N, c.mem (base + p) = 0) ∧
      ∀ k, k < base ∨ base + packedWordCount W N ≤ k → c.mem k = b.mem k :=
    inverse_fill_code_execBounded hW hbbase hbcount rfl hend hAddress
  obtain ⟨c, hc, ⟨hcClear, hcMem⟩, hcFrame⟩ := TreeMain.execBounded_rename_post
    (show inverseInitialFillBank.Injective by decide) hclear
  change ∀ p < packedWordCount W N, c.mem (base + p) = 0 at hcClear
  let y := c.set 41 0
  have hy : ExecBounded W L (.op (.const 41 0) : Code Basis.standard 48) c y 1 :=
    ExecBounded.const (fits_zero W)
  have hrun : ExecBounded W L inverseInitialClearCode x y (5 * packedWordCount W N + 14) :=
    (haBound.seq (hb.seq (hc.seq hy))).mono (by omega)
  have hmem (k : ℕ) (hk : k < base) : y.mem k = x.mem k :=
    (hcMem k (Or.inl hk)).trans (congrFun haMem k)
  refine ⟨y, hrun, ?_⟩
  refine InverseInitialState.mk ((hrun.regs_eq (by decide)).trans hbase)
    ((hrun.regs_eq (by decide)).trans hN) rfl ⟨?_, hmem⟩ ?_
  · intro q _ _
    apply hrun.regs_eq
    exact (show ∀ q : Fin 40, inverseInitialClearCode.Preserves (inverseInitialBank q) by decide) q
  · intro k
    have hk : k.val < (pack W (inverseInitialPrefix bits 0)).length := k.isLt
    have hk' : k.val < packedWordCount W N := by simpa only [length_pack hW] using hk
    change c.mem (base + k.val) = (pack W (inverseInitialPrefix bits 0))[k.val]
    rw [hcClear _ hk', get_elem_pack _ _ hk]
    unfold wordOfBits
    symm
    apply sum_eq_zero
    intro j _
    simp [chunkBits, inverseInitialPrefix]

private theorem inverse_initial_array_step_execBounded {W L N base depth T i : ℕ} {origin x : Data 48}
    (bits : Bits N) (hW : 0 < W) (hone : origin.regs 37 = 1) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N)) (hAddress : base + packedWordCount W N ≤ L)
    (hlookup : ∀ (k : Fin N) (a : Data 40), InitialLookupFrame base origin a →
      a.regs 19 = 1 → a.regs 20 = k.val →
      ∃ b, ExecBounded W L (inverseArrayLookupCode depth) a b T ∧ b.regs 21 = (bits k).val ∧
        (∀ p < base + packedWordCount W N, b.mem p = a.mem p) ∧
        InitialLookupFrame base origin b)
    (hx : InverseInitialState (W := W) bits base origin i x) (hi : i < N) :
    ∃ y, ExecBounded W L (inverseInitialArrayStep depth) x y (T + 15) ∧
      InverseInitialState (W := W) bits base origin (i + 1) y ∧ y.regs 41 = i + 1 := by
  let k : Fin N := ⟨i, hi⟩
  let a := (x.set 20 (x.regs 41)).set 19 (x.regs 37)
  have ha : ExecBounded W L inverseInitialLoadCode x a 2 := by
    exact (ExecBounded.copy (x := x) (d := 20) (s := 41)).seq
      (ExecBounded.copy (x := x.set 20 (x.regs 41)) (d := 19) (s := 37))
  have haReady : InitialLookupFrame base origin (a.comap inverseInitialBank) := by
    refine ⟨?_, (InverseInitialState.lookupFrame hx).2⟩
    intro q hq hq38
    have hp := (show ∀ q : Fin 40, 32 ≤ q.val →
      inverseInitialLoadCode.Preserves (inverseInitialBank q) by decide) q hq
    exact (ha.regs_eq hp).trans ((InverseInitialState.lookupFrame hx).1 q hq hq38)
  have haFlag : (a.comap inverseInitialBank).regs 19 = 1 :=
    ((InverseInitialState.lookupFrame hx).1 37 (by decide) (by decide)).trans hone
  have haCode : (a.comap inverseInitialBank).regs 20 = k.val := (InverseInitialState.cursor hx)
  obtain ⟨b, hb, ⟨hbBit, hbMem, hbReady⟩, hbOuter⟩ := TreeMain.execBounded_rename_post
    (Fin.castAdd_injective 40 8) (hlookup k _ haReady haFlag haCode)
  change b.regs 21 = (bits k).val at hbBit
  have hxBase : x.regs 40 = base := InverseInitialState.baseReg hx
  have hbBase : b.regs 40 = base := (hbOuter 40 (by decide)).trans hxBase
  have hxIndex : x.regs 41 = i := InverseInitialState.cursor hx
  have hbIndex : b.regs 41 = i := (hbOuter 41 (by decide)).trans hxIndex
  have hxN : x.regs 42 = N := InverseInitialState.limit hx
  have hbN : b.regs 42 = N := (hbOuter 42 (by decide)).trans hxN
  have hm (p : ℕ) (hp : p < (pack W (inverseInitialPrefix bits i)).length) : b.mem (base + p) =
      x.mem (base + p) := by
    rw [length_pack hW] at hp
    exact hbMem _ (by omega)
  have hpack : Block.HoldsList base (pack W (inverseInitialPrefix bits i)) b.mem := by
    intro p
    exact (hm p.val p.isLt).trans ((InverseInitialState.packed hx).get _ p.isLt)
  have hfitIndex : Fits W (b.regs 41) := hbIndex.symm ▸ hfitN.of_le hi.le
  have hword := div_lt_pack_length hW (inverseInitialPrefix bits i) k
  have haddr : Fits W (b.regs 40 + b.regs 41 / W) := by
    rw [hbBase, hbIndex]
    exact hend.of_le (Nat.add_le_add_left (by simpa only [length_pack hW] using hword.le) _)
  have hmemFit : Fits W (b.mem (b.regs 40 + b.regs 41 / W)) := by
    rw [hbBase, hbIndex, hpack.get (i / W) hword]
    exact pack_fits _ (List.getElem_mem _)
  have hBelow : b.regs 40 + b.regs 41 / W < L := by
    rw [hbBase, hbIndex]
    exact ((Nat.add_lt_add_left (by simpa only [length_pack hW] using hword) _)).trans_le hAddress
  obtain ⟨c, hc, hcMem, hcBase, hcIndex, _, hcRegs⟩ := client_write_bit_execBounded
    (x := b) (base := 40) (index := 41) (src := 21) (width := 43) (addr := 44)
    (offset := 45) (mask := 46) (word := 47) (by decide) hW hfitIndex haddr hmemFit
    (hbBit.symm ▸ (bits k).val_lt) hBelow
  have hcOne : c.regs 37 = 1 :=
    (hcRegs 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hbReady.1 37 (by decide) (by decide)).trans hone)
  let y := c.set 41 (i + 1)
  have hnext : Fits W (i + 1) := hfitN.of_le (by omega)
  have hy : ExecBounded W L (.op (.bin .add 41 41 37) : Code Basis.standard 48) c y 1 := by
    simpa only [y, BinOp.eval, hcIndex, hbIndex, hcOne] using
      (ExecBounded.bin (w := W) (x := c) (d := 41) (i := 41) (j := 37) (f := .add)
        (by simpa only [BinOp.eval, hcIndex, hbIndex, hcOne] using hnext))
  have hpackedNext : Block.HoldsList base (pack W (inverseInitialPrefix bits (i + 1))) y.mem := by
    change Block.HoldsList base _ c.mem
    rw [hcMem, hbBase, hbIndex, hbBit, ← inverse_initial_prefix_step bits k]
    exact holds_pack_write_bit hW hpack k (bits k)
  have hbaseMem (p : ℕ) (hp : p < base) : y.mem p = origin.mem p := by
    change c.mem p = origin.mem p
    have hne : p ≠ base + b.regs 41 / W := (hp.trans_le (Nat.le_add_right _ _)).ne
    rw [hcMem, hbBase, write_bit_outside_word _ hne]
    exact hbReady.2 p hp
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono (by omega),
    InverseInitialState.mk (hcBase.trans hbBase) ((hc.regs_eq (by decide)).trans hbN) rfl
      ⟨?_, hbaseMem⟩ hpackedNext, rfl⟩
  intro q hq hq38
  have hp : (writeBitCode 40 41 21 43 44 45 46 47 : Code Basis.standard 48).Preserves (inverseInitialBank q) :=
    (show ∀ q : Fin 40, 32 ≤ q.val →
      (writeBitCode 40 41 21 43 44 45 46 47 : Code Basis.standard 48).Preserves (inverseInitialBank q)
      by decide) q hq
  have hyKeep : (.op (.bin .add 41 41 37) : Code Basis.standard 48).Preserves (inverseInitialBank q) :=
    (show ∀ q : Fin 40, (.op (.bin .add 41 41 37) : Code Basis.standard 48).Preserves (inverseInitialBank q)
      by decide) q
  exact (hy.regs_eq hyKeep).trans ((hc.regs_eq hp).trans (hbReady.1 q hq hq38))

/-- Initialize one tabulation array using the inverse lookup at each terminal record code. -/
private theorem inverse_initial_array_code_execBounded {W L N base depth T : ℕ} {x : Data 48}
    (bits : Bits N) (hW : 0 < W) (hone : x.regs 37 = 1)
    (hbase : x.regs 40 = base) (hN : x.regs 42 = N) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N)) (hAddress : base + packedWordCount W N ≤ L)
    (hlookup : ∀ (k : Fin N) (a : Data 40), InitialLookupFrame base x a →
      a.regs 19 = 1 → a.regs 20 = k.val →
      ∃ b, ExecBounded W L (inverseArrayLookupCode depth) a b T ∧ b.regs 21 = (bits k).val ∧
        (∀ p < base + packedWordCount W N, b.mem p = a.mem p) ∧ InitialLookupFrame base x b) :
    ∃ y, ExecBounded W L (inverseInitialArrayCode depth) x y
        (5 * packedWordCount W N + 16 + N * (T + 17)) ∧
      Block.HoldsList base (pack W bits) y.mem ∧
      y.regs 40 = base ∧ InitialLookupFrame base x (y.comap inverseInitialBank) := by
  obtain ⟨a, ha, haI⟩ := inverse_initial_clear_execBounded hW bits hbase hN hfitN hend hAddress
  let P := InverseInitialState (W := W) bits base x
  have haIn : P (a.regs 41) a := (InverseInitialState.cursor haI).symm ▸ haI
  obtain ⟨y, hy, hyI, _⟩ := TreeMain.execBounded_loop_count (body := inverseInitialArrayStep depth)
    (index := 41) (limit := 42) (T := T + 15) P (fun _ h => (InverseInitialState.limit h))
    (fun _ h hk => inverse_initial_array_step_execBounded bits hW hone hfitN hend hAddress hlookup h hk)
    (x := a) (by rw [(InverseInitialState.cursor haI)]; exact Nat.zero_le _) haIn
  have heq : inverseInitialPrefix bits N = bits := by
    funext k
    exact ite_eq_left k.isLt
  refine ⟨y, (ha.seq hy).mono ?_, heq ▸ (InverseInitialState.packed hyI), (InverseInitialState.baseReg hyI), (InverseInitialState.lookupFrame hyI)⟩
  rw [(InverseInitialState.cursor haI), Nat.sub_zero]
  have he : T + 15 + 2 = T + 17 := by omega
  rw [he]
  omega


/-- The bounded inverse supplies the initializer's exact bits directly from the
normalized descriptors, without an algorithmic hypothesis for individual entries. -/
private theorem inverse_initial_array_code_exec_paddedBounded {n J jStar j e D N W L base T : ℕ} {Alphabet X I O : Type}
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) (κ : I) (hD : D ≤ lagrangeWidth j)
    (hN : N ≤ 2 ^ (inversePathLetterBits path * lagrangeWidth j))
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (db : Bits n)
    {x : Data 48} (hW : 0 < W) (hone : x.regs 37 = 1) (hbase : x.regs 40 = base) (hsize : x.regs 42 = N)
    (hlen : x.regs 36 = n) (hn : Fits W n) (hfitN : Fits W N)
    (hend : Fits W (base + packedWordCount W N))
    (hscratch : base + packedWordCount W N ≤ x.regs 33 ∧ base + packedWordCount W N ≤ x.regs 34)
    (hready : InversePathReady W T base geometry (x.comap inverseInitialBank) path κ)
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hdbEnd : x.regs 35 + (pack W db).length ≤ base)
    (hStage : inversePathDepth path * jStar ≤ J)
    (hPair : x.regs 33 + 4 * lagrangeWidth J ≤ x.regs 34)
    (hRecord : x.regs 34 + lagrangeWidth J ≤ L) :
    ∃ y, ExecBounded W L (inverseInitialArrayCode (inversePathDepth path)) x y
        (5 * packedWordCount W N + 16 + N * (inversePathDepth path * (T + 2) + 28)) ∧
      Block.HoldsList base (pack W (inverseInitialBits path κ hD hN db)) y.mem ∧
      y.regs 40 = base ∧ InitialLookupFrame base x (y.comap inverseInitialBank) := by
  let keep := base + packedWordCount W N
  have hkeep : base ≤ keep := Nat.le_add_right _ _
  have hlookup (k : Fin N) (a : Data 40) (ha : InitialLookupFrame base x a)
      (hflag : a.regs 19 = 1) (hcode : a.regs 20 = k.val) :
      ∃ b, ExecBounded W L (inverseArrayLookupCode (inversePathDepth path)) a b
          (inversePathDepth path * (T + 2) + 11) ∧
        b.regs 21 = (inverseInitialBits path κ hD hN db k).val ∧
        (∀ p < keep, b.mem p = a.mem p) ∧ InitialLookupFrame base x b := by
    have haBase : a.regs 35 = x.regs 35 := ha.1 35 (by decide) (by decide)
    have haDbEnd : a.regs 35 + (pack W db).length ≤ base := haBase.symm ▸ hdbEnd
    have haddr (p : Fin n) : Fits W (a.regs 35 + p.val / W) :=
      hend.of_le (((Nat.add_le_add_left (div_lt_pack_length hW db p).le _).trans haDbEnd).trans hkeep)
    have haDb : Block.HoldsList (a.regs 35) (pack W db) a.mem := by
      rw [haBase]
      intro i
      have hi : i.val < (pack W db).length := i.isLt
      have hi' : x.regs 35 + i.val < base := by omega
      exact (ha.2 _ hi').trans (hdb.get _ hi)
    have haReady := (InversePathReady.transfer path κ hready ha.1 ha.2).le_keep path κ hkeep
    have haScratch : keep ≤ a.regs 33 ∧ keep ≤ a.regs 34 := by
      rw [ha.1 33 (by decide) (by decide), ha.1 34 (by decide) (by decide)]
      exact hscratch
    let z := (recordCode (inversePathLetterCode path)).symm (Fin.castLE hN k)
    have hz : inversePathValue a = some (recordCode (inversePathLetterCode path) z).val := by
      rw [inversePathValue, ite_eq_left hflag, hcode]
      simp [z]
    have haPair : a.regs 33 + 4 * lagrangeWidth J ≤ a.regs 34 := by
      rw [ha.1 33 (by decide) (by decide), ha.1 34 (by decide) (by decide)]
      exact hPair
    have haRecord : a.regs 34 + lagrangeWidth J ≤ L := by
      rw [ha.1 34 (by decide) (by decide)]
      exact hRecord
    obtain ⟨b, hb, hbBit, hbMem, hbRegs⟩ := inverse_array_lookup_code_exec_paddedBounded path κ hD
      geometry z db hW ((ha.1 37 (by decide) (by decide)).trans hone)
      ((ha.1 36 (by decide) (by decide)).trans hlen) hn haScratch hStage haPair haRecord haReady haDb
      (haDbEnd.trans hkeep) haddr hz
    exact ⟨b, hb, hbBit, hbMem,
      fun q hq hq38 => (hbRegs q hq hq38).trans (ha.1 q hq hq38),
      fun p hp => (hbMem p (hp.trans_le hkeep)).trans (ha.2 p hp)⟩
  have hBelow : base + packedWordCount W N ≤ L := hscratch.2.trans ((Nat.le_add_right _ _).trans hRecord)
  obtain ⟨y, hy, hyBits, hyBase, hyFrame⟩ := inverse_initial_array_code_execBounded
    (inverseInitialBits path κ hD hN db) hW hone hbase hsize hfitN hend hBelow hlookup
  refine ⟨y, hy.mono ?_, hyBits, hyBase, hyFrame⟩
  have htime : inversePathDepth path * (T + 2) + 11 + 17 = inversePathDepth path * (T + 2) + 28 :=
    by omega
  rw [htime]

open Classical TreeMain TreeBuild in
/-- Initialize exactly the first region table of the canonical leaf in packed memory. -/
private theorem inverse_initial_array_code_exec_task_regionBounded {n J jStar level j W L base T : ℕ}
    (u : TaskAt n J jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (hu : InverseTaskAt u) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (db : Bits n) {x : Data 48}
    (hW : 0 < W) (hone : x.regs 37 = 1) (hbase : x.regs 40 = base)
    (hlen : x.regs 36 = n) (hn : Fits W n)
    (hready : InversePathReady W T base geometry (x.comap inverseInitialBank) (u.child cfg h).path (κ, p))
    (hdb : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hdbEnd : x.regs 35 + (pack W db).length ≤ base)
    (hsize : x.regs 42 = (2 ^ (depirLevelBounds J jStar (level + 1)).alphabetLog) ^ truncationBlocks j jStar)
    (hfitN : Fits W (x.regs 42)) (hend : Fits W (base + packedWordCount W (x.regs 42)))
    (hscratch : base + packedWordCount W (x.regs 42) ≤ x.regs 33 ∧
      base + packedWordCount W (x.regs 42) ≤ x.regs 34)
    (hStage : (level + 1) * jStar ≤ J)
    (hPair : x.regs 33 + 4 * lagrangeWidth J ≤ x.regs 34)
    (hRecord : x.regs 34 + lagrangeWidth J ≤ L) :
    let tables := regionTables (u.summaries cfg h) p (padArray u.arity_le u.diamond (u.task.arrays db κ))
      (childLetterCoord u.letterCoord) leafSummaryCode
    ∃ y, ExecBounded W L (inverseInitialArrayCode (level + 1)) x y
        (5 * packedWordCount W (x.regs 42) + 16 + x.regs 42 * ((level + 1) * (T + 2) + 28)) ∧
      Tables.PackedTableAt W y base tables.1 ∧ y.regs 40 = base ∧
      InitialLookupFrame base x (y.comap inverseInitialBank) := by
  obtain ⟨hN, hArray⟩ := inverse_initial_bits_eq_task_region u cfg h hu κ p db
  have hDepth : inversePathDepth (u.child cfg h).path * jStar ≤ J := by
    rwa [(hu.child cfg h).pathDepth]
  obtain ⟨y, hy, hyArray, hyBase, hyFrame⟩ := inverse_initial_array_code_exec_paddedBounded
    (u.child cfg h).path (κ, p) (u.child cfg h).arity_le hN geometry db hW hone hbase hsize hlen hn
    (hsize ▸ hfitN) (hsize ▸ hend) (hsize ▸ hscratch) hready hdb hdbEnd hDepth hPair hRecord
  rw [(hu.child cfg h).pathDepth, ← hsize] at hy
  rw [hArray] at hyArray
  refine ⟨y, hy, ?_, hyBase, hyFrame⟩
  intro i hi
  exact (hyArray.get i hi).trans (List.getD_eq_getElem _ _ hi).symm


open Classical TreeMain TreeBuild in
/-- Run the fixed inverse initializer under the numerical end of its parent record
workspace. It produces the canonical packed region and preserves all earlier words. -/
theorem prep_canonical_inverse_execBounded
    {n jStar level j r W L arrayBase : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n (firstTreeStage n) jStar level j} (hu : CanonicalTaskAncestry cfg u)
    (hj : jStar < j) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (geometry : ℕ → ℕ × (ℕ → ℕ)) (db : Bits n) {x : Data 48}
    (hn : 2 ≤ n) (hW : 0 < W) (hLevel : level < r)
    (hStage : r * jStar ≤ firstTreeStage n) (hWidth : logWidth (2 ^ (r + 1)) n ≤ W)
    (hOne : x.regs 37 = 1) (hBase : x.regs 40 = arrayBase)
    (hLen : x.regs 36 = n) (hFitN : Fits W n)
    (hDB : Block.HoldsList (x.regs 35) (pack W db) x.mem)
    (hDBEnd : x.regs 35 + (pack W db).length ≤ arrayBase)
    (hSize : x.regs 42 = prepTerminalAlphabet jStar level ^ truncationBlocks j jStar)
    (hArrayEnd : Fits W (arrayBase + prepLeafRegionLength (firstTreeStage n) jStar level))
    (hPair : arrayBase + prepLeafRegionLength (firstTreeStage n) jStar level ≤ x.regs 33)
    (hParent : x.regs 33 + 4 * lagrangeWidth (firstTreeStage n) ≤ x.regs 34)
    (hRecordsEnd : Fits W (x.regs 34 + lagrangeWidth (firstTreeStage n)))
    (hRecordsAddress : x.regs 34 + lagrangeWidth (firstTreeStage n) ≤ L)
    (hRows : ∀ (i : Fin (level + 1)) {j'}
      (v : TaskAt n (firstTreeStage n) jStar i.val j') (h : jStar < j')
      (pair : TabulationPair v.Alphabet (cfg.stage j' h).labels),
      CanonicalTaskAncestry cfg v →
      componentPairDigit (firstTreeStage n) jStar (level + 1) ((u.child cfg hj).componentCoord (κ, p)).val i =
        (cfg.pairCoord h v.letterCoord pair).val →
      x.regs 32 + 6 * i.val + 5 < arrayBase ∧
      (geometry i.val).1 + truncationBlocks j' jStar * lagrangeWidth jStar ≤ arrayBase ∧
      Block.HoldsList (x.regs 32 + 6 * i.val)
        (inverseTaskDescriptor v cfg h pair (geometry i.val).1).words x.mem ∧
      (∀ a < truncationBlocks j' jStar * lagrangeWidth jStar,
        x.mem ((geometry i.val).1 + a) = (geometry i.val).2 a) ∧
      ∀ (ν : Fin (truncationBlocks j' jStar)) (k : Fin (lagrangeWidth jStar)),
        (geometry i.val).2 (ν.val * lagrangeWidth jStar + k.val) =
          (((cfg.stage j' h).labels.path pair.1).terminalEmbedding ν k).val) :
    let d := truncationBlocks j jStar
    let R := prepLeafRegionLength (firstTreeStage n) jStar level
    let K := (level + 1) * (80 * 2 ^ (r * jStar + 1) + 58) + 49
    let tables := regionTables (u.summaries cfg hj) p (padArray u.arity_le u.diamond (u.task.arrays db κ))
      (childLetterCoord u.letterCoord) leafSummaryCode
    ∃ y, ExecBounded W L (inverseInitialArrayCode (level + 1)) x y (K * (d * R)) ∧
      PackedTableAt W y arrayBase tables.1 ∧ ∀ a < arrayBase, y.mem a = x.mem a := by
  dsimp only
  let J := firstTreeStage n
  let d := truncationBlocks j jStar
  let R := prepLeafRegionLength J jStar level
  let N := prepTerminalAlphabet jStar level ^ d
  let K := 80 * 2 ^ (r * jStar + 1) + 56
  let T := K * 2 ^ (J - r * jStar)
  have hReady : InversePathReady W T arrayBase geometry (x.comap inverseInitialBank)
      (u.child cfg hj).path (κ, p) := by
    apply (CanonicalTaskAncestry.child hj hu).inverse_path_ready (κ, p) geometry
    intro i j' v h pair hv hDigit
    obtain ⟨hDesc, hGeo, hRow, hMem, hEmbed⟩ := hRows i v h pair hv hDigit
    have hStage' : j' ≤ J := v.stage_eq.le.trans (Nat.sub_le ..)
    have hRecord : lagrangeWidth j' ≤ lagrangeWidth (firstTreeStage n) := by
      unfold lagrangeWidth
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hStage' 1)) 1
    have hCount := inverse_terminal_count_le_width h.le
    have hPair' : x.regs 33 + 2 * (truncationBlocks j' jStar * lagrangeWidth jStar + lagrangeWidth j') ≤
        x.regs 34 := by omega
    obtain ⟨hCall, hChild⟩ := inverse_task_descriptor_before_scratch (x := x.comap inverseInitialBank) v cfg h pair (geometry i.val).2 hn
      (i.isLt.trans_le hLevel) hStage hWidth hOne (by omega : arrayBase ≤ x.regs 33)
      hDesc hGeo hPair' (hRecordsEnd.of_le (Nat.add_le_add_left hRecord _)) hRow hMem
    exact ⟨hCall, hChild, hEmbed⟩
  have hN : N ≤ R := by
    unfold N prepTerminalAlphabet R prepLeafRegionLength
    rw [← pow_mul, ← u.stage_eq]
    exact Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_right d (inverse_terminal_alphabet_bits_le_summary jStar (alphabetBits jStar level)))
  have hArray : packedWordCount W N ≤ prepLeafRegionLength (firstTreeStage n) jStar level :=
    (packed_word_count_le hW N).trans hN
  have hSize' : x.regs 42 = (2 ^ (depirLevelBounds J jStar (level + 1)).alphabetLog) ^ d := by
    rw [hSize, prepTerminalAlphabet, alphabet_bits_eq]
    change (2 ^ (lagrangeWidth jStar ^ level * lagrangeWidth jStar)) ^ d =
      (2 ^ (lagrangeWidth jStar ^ (level + 1))) ^ d
    rw [pow_succ]
  have hFitSize : Fits W (x.regs 42) := by
    rw [hSize]
    exact hArrayEnd.of_le (hN.trans (Nat.le_add_left R arrayBase))
  have hFitEnd : Fits W (arrayBase + packedWordCount W (x.regs 42)) := by
    rw [hSize]
    exact hArrayEnd.of_le (Nat.add_le_add_left hArray _)
  have hScratch : arrayBase + packedWordCount W (x.regs 42) ≤ x.regs 33 ∧
      arrayBase + packedWordCount W (x.regs 42) ≤ x.regs 34 := by
    rw [hSize]
    exact ⟨(Nat.add_le_add_left hArray _).trans hPair,
      (Nat.add_le_add_left hArray _).trans (by omega)⟩
  have hDepth : (level + 1) * jStar ≤ J := (Nat.mul_le_mul_right _ hLevel).trans hStage
  obtain ⟨y, hy, hyArray, _, hyFrame⟩ := inverse_initial_array_code_exec_task_regionBounded u cfg hj hu.inverse κ p
    geometry db hW hOne hBase hLen hFitN hReady hDB hDBEnd hSize' hFitSize hFitEnd hScratch
    hDepth hParent hRecordsAddress
  refine ⟨y, hy.mono ?_, hyArray, hyFrame.2⟩
  have hD : 2 ^ (J - r * jStar) ≤ d := by
    unfold d truncationBlocks
    have he : (level + 1) * jStar = level * jStar + jStar := by rw [Nat.add_mul, Nat.one_mul]
    rw [u.stage_eq, Nat.sub_sub, ← he]
    exact Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_left (Nat.mul_le_mul_right jStar hLevel) J)
  rw [hSize]
  exact inverse_initial_time_le (W := W) (depth := level + 1) hW hN (Nat.two_pow_pos _)
    (Nat.two_pow_pos _) (Nat.mul_le_mul_left K hD)

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries TreeBuild TwoServers


end DesignPIR.Lib.RTreeTime
