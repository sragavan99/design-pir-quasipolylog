import DesignPIR.Lib.RTreeTime.DirectFinalSummaryInit
import DesignPIR.Lib.RTreeTime.DirectTerminalRows

/-! Select the occupied leaf row and place the descendant's completed record buffer. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit TreeMain TreeServers

open private direct_terminal_select_preserves from DesignPIR.Lib.RTreeTime.DirectTerminalRows
open private LeafPreparationHeaderAt.frame from DesignPIR.Lib.TreeServers.LeafPreparationPrefix
open private PrepComponentLayoutRegisters.frame from DesignPIR.Lib.TreeServers.PrepRegionSource

set_option autoImplicit false

private def directFinalSummaryRecordBaseCode {r : ℕ} (header : Fin 7 → Fin r) (record : Fin r) :
    Code Basis.standard r :=
  .seq (.op (.const record 9)) <|
  .seq (.op (.bin .mul record record (header 4))) (.op (.bin .add record (header 3) record))

/-- Load the selected path pointers and give the descendant coordinate routine its record buffer. -/
def directFinalSummaryPreludeCode {r level : ℕ} (banks : LeafPreparationBanks r)
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r) : Code Basis.standard r :=
  let select := (prepComponentSelectRowCode level).rename (leafPreparationDecoderBank banks)
  if level = 0 then select else
    .seq select (directFinalSummaryRecordBaseCode (leafPreparationHeaderBank banks)
      (directFinalSummaryPrepareBank native 56))

/-- The row selection takes eleven instructions. Descendants also compute the record address. -/
def directFinalSummaryPreludeTime (level : ℕ) : ℕ := 11 + if level = 0 then 0 else 3

private theorem direct_final_summary_record_base_execBounded {r W L H J jStar span : ℕ}
    (header : Fin 7 → Fin r) (record : Fin r) (hSep : ∀ i, header i ≠ record)
    {x : Data r} (hHeader : LeafPreparationHeaderAt header J jStar H span x)
    (hFit : Fits W (H + 9 * span)) (hSpan : 0 < span) :
    ∃ y, ExecBounded W L (directFinalSummaryRecordBaseCode header record) x y 3 ∧
      y.regs record = H + 9 * span ∧ y.mem = x.mem ∧ (∀ k, record ≠ k → y.regs k = x.regs k) := by
  have hNine : Fits W 9 := hFit.of_le (by omega)
  have hProd : Fits W (9 * span) := hFit.of_le (Nat.le_add_left ..)
  obtain ⟨y, hy, hRecord, hMem⟩ : ∃ y, Exec W (directFinalSummaryRecordBaseCode header record) x y 3 ∧
      y.regs record = H + 9 * span ∧ y.mem = x.mem := by
    unfold directFinalSummaryRecordBaseCode
    wram_exec [hNine, hProd, hFit, Data.set_regs_of_ne (hSep 3), Data.set_regs_of_ne (hSep 4),
      hHeader.scratchBase, hHeader.sliceWidth]
    exact ⟨Data.set_regs_self .., rfl⟩
  have hyBounded : ExecBounded W L (directFinalSummaryRecordBaseCode header record) x y 3 :=
    ExecBounded.of_execWithin_regOnly (by unfold directFinalSummaryRecordBaseCode; repeat' constructor) hy.within
  refine ⟨y, hyBounded, hRecord, hMem, fun k hk => hyBounded.regs_eq ?_⟩
  simp [directFinalSummaryRecordBaseCode, Code.Preserves, Op.dest, Op.bin, hk]

/-- Selecting the current row and preparing its destination retain the accepted component and
all registers outside the row-address bank and the descendant record address. -/
theorem direct_final_summary_prelude_execBounded
    {r W L H J jStar level slot span : ℕ} (banks : LeafPreparationBanks r)
    (native : Fin (directFinalSummaryOracleRegisters level + 194) → Fin r)
    (hDecoderSep : ∀ i k, leafPreparationDecoderBank banks i ≠ native k)
    (hHeaderSep : ∀ i k, leafPreparationHeaderBank banks i ≠ native k)
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {origin x : Data r}
    (hPrepared : DirectLeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
      W H J jStar level slot span trunc hStar origin x)
    (hModuliFit : Fits W (prepComponentModuliBase H J jStar (level + 1)))
    (hRecordsFit : Fits W (H + 9 * span)) (hSpan : 0 < span) :
    ∃ y, ExecBounded W L (directFinalSummaryPreludeCode banks native) x y (directFinalSummaryPreludeTime level) ∧
      DirectLeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        W H J jStar level slot span trunc hStar origin y ∧
      PrepComponentRowRegisters H J jStar (level + 1) level (y.comap (leafPreparationDecoderBank banks)) ∧
      (level ≠ 0 → y.regs (directFinalSummaryPrepareBank native 56) = H + 9 * span) ∧ y.mem = x.mem ∧
      (∀ k, (∀ i : Fin 144, 104 ≤ i.val → i.val < 110 → leafPreparationDecoderBank banks i ≠ k) →
        (level ≠ 0 → directFinalSummaryPrepareBank native 56 ≠ k) → y.regs k = x.regs k) := by
  let decoder := leafPreparationDecoderBank banks
  let header := leafPreparationHeaderBank banks
  let record := directFinalSummaryPrepareBank native 56
  have hDecoder : decoder.Injective := banks.workInjective.comp (Fin.castAdd_injective ..)
  have hHeaderDecoder (i : Fin 7) (k : Fin 144) : header i ≠ decoder k := by
    intro h
    have hv := congrArg Fin.val (banks.workInjective h)
    change 144 + i.val = k.val at hv
    have := k.isLt
    omega
  have hSelect : ∃ a, ExecBounded W L (prepComponentSelectRowCode level) (x.comap decoder) a 11 ∧
      PrepComponentRowRegisters H J jStar (level + 1) level a ∧ a.mem = x.mem := by
    obtain ⟨a, ha, haRow, haMem⟩ :=
      prep_component_select_row_code_execWithin hPrepared.ancestors.layout (Nat.lt_succ_self level) hModuliFit
    refine ⟨a, ExecBounded.of_execWithin_regOnly ?_ ha, haRow, haMem⟩
    unfold prepComponentSelectRowCode
    repeat' constructor
  obtain ⟨a, ha, ⟨haRow, haMem⟩, haOutside⟩ := execBounded_rename_post (x := x) hDecoder hSelect
  have haKeep (k : Fin r)
      (hk : ∀ i : Fin 144, 104 ≤ i.val → i.val < 110 → decoder i ≠ k) : a.regs k = x.regs k := by
    apply ha.regs_eq
    apply Code.preserves_rename_of_forall
    intro i hi
    apply direct_terminal_select_preserves
    by_contra! h
    exact hk i h.1 h.2 hi
  have haHeader := LeafPreparationHeaderAt.frame hPrepared.headerAt
    (fun i _ => haOutside _ (fun k => (hHeaderDecoder i k).symm))
  have hFinish : ∃ y, ExecBounded W L (directFinalSummaryPreludeCode banks native) x y
      (directFinalSummaryPreludeTime level) ∧
      PrepComponentRowRegisters H J jStar (level + 1) level (y.comap decoder) ∧
      (level ≠ 0 → y.regs record = H + 9 * span) ∧ y.mem = x.mem ∧
      (∀ k, (∀ i : Fin 144, 104 ≤ i.val → i.val < 110 → decoder i ≠ k) →
        (level ≠ 0 → record ≠ k) → y.regs k = x.regs k) := by
    by_cases hLevel : level = 0
    · refine ⟨a, ?_, haRow, fun h => (h hLevel).elim, haMem, fun k hk _ => haKeep k hk⟩
      simpa only [directFinalSummaryPreludeCode, directFinalSummaryPreludeTime, ite_eq_left hLevel, Nat.add_zero] using ha
    · obtain ⟨y, hy, hyRecord, hyMem, hyKeep⟩ := direct_final_summary_record_base_execBounded header record
        (fun k => hHeaderSep k _) haHeader hRecordsFit hSpan
      have hyDecoder : y.comap decoder = a.comap decoder := by
        apply Data.ext
        · exact funext fun i => hyKeep _ (hDecoderSep i _).symm
        · exact hyMem
      refine ⟨y, ?_, hyDecoder.symm ▸ haRow, fun _ => hyRecord, hyMem.trans haMem,
        fun k hk hr => (hyKeep k (hr hLevel)).trans (haKeep k hk)⟩
      simpa only [directFinalSummaryPreludeCode, directFinalSummaryPreludeTime, ite_eq_right hLevel] using ha.seq hy
  obtain ⟨y, hy, hyRow, hyRecord, hyMem, hyKeep⟩ := hFinish
  have hyHeader (i : Fin 7) : y.regs (header i) = x.regs (header i) :=
    hyKeep _ (fun k _ _ => (hHeaderDecoder i k).symm) (fun _ => (hHeaderSep i _).symm)
  have hyDecoder (i : Fin 144) (hi : i.val < 104 ∨ 110 ≤ i.val) : y.regs (decoder i) = x.regs (decoder i) := by
    apply hyKeep _ ?_ (fun _ => (hDecoderSep i _).symm)
    intro k hLow hHigh h
    have hv := congrArg Fin.val (hDecoder h)
    omega
  have hyValid := hyDecoder 94 (Or.inl (by decide))
  have hAnc := hPrepared.ancestors
  refine ⟨y, hy, ⟨⟨PrepComponentLayoutRegisters.frame hAnc.layout (fun k hk => hyDecoder k (Or.inr (by omega))),
    ?_, ?_, ?_, ?_, ?_⟩, LeafPreparationHeaderAt.frame hPrepared.headerAt (fun k _ => hyHeader k), ?_⟩,
    hyRow, hyRecord, hyMem, hyKeep⟩
  · rw [show (y.comap decoder).regs 94 = (x.comap decoder).regs 94 from hyValid]
    exact hAnc.valid
  · intro hd hv
    rw [show (y.comap decoder).mem = (x.comap decoder).mem from hyMem]
    exact hAnc.root hd (hyValid.symm ▸ hv)
  · intro i hi hd hv
    rw [show (y.comap decoder).mem = (x.comap decoder).mem from hyMem]
    exact hAnc.rows i hi hd (hyValid.symm ▸ hv)
  · intro i k
    rw [show (y.comap decoder).mem = (x.comap decoder).mem from hyMem]
    exact hAnc.component i k
  · intro i hi
    rw [show (y.comap decoder).mem = (x.comap decoder).mem from hyMem]
    exact hAnc.preservedPrefix i hi
  · intro hv
    obtain ⟨hMod, hDegree, hStage⟩ := hPrepared.modulus (hyValid.symm ▸ hv)
    refine ⟨(hyHeader 1).trans hMod, ?_, ?_⟩
    · simpa only [hyMem] using hDegree
    · simpa only [hyMem] using hStage

end DesignPIR.Lib.RTreeTime
