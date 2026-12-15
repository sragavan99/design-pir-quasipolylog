import DesignPIR.Lib.Summaries.SelectorLinearTermBounds
import DesignPIR.Lib.Summaries.SelectorLinearTermSetup
import DesignPIR.Lib.TreeServers.SelectorTermCall

/-! Run a matching term from persistent inputs and a selected runtime mask row. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Tables Summaries SummariesAlt TreeClient

/-- The register reset runs on each matching term because the product uses
its input registers for the resulting row geometry. -/
def selectorLinearTermCallCode {r : ℕ} (unit : Code Basis.standard r)
    (slots : SummaryUnitSlots r) (mask : Fin r) : Code Basis.standard (r + 82) :=
  .seq (selectorLinearTermSetupCode r)
    ((selectorLinearTermCode unit slots mask).rename (selectorTermSetupCoreBank r))

def selectorLinearTermCallTime (j N cost : ℕ) : ℕ :=
  17 + (selectorLinearFactorsTime (2 ^ j) N cost +
    selectorProductTimeBound N (2 ^ j) (2 ^ j) (stageFieldDegree j))

/-- The term's row address depends on the allocation shape alone. -/
noncomputable def selectorLinearTermCallBase {Y : Type} [DecidableEq Y] {N : ℕ}
    (j rowBase : ℕ) (workspace : SelectorLinearTermWorkspace) (coord : Y ≃ Fin N) : ℕ :=
  let zero : Fin (2 ^ j) → (Y → F2) →ₗ[F2] StageField j := fun _ => 0
  let factors := selectorLinearFactors rowBase coord zero
  let caps := selectorLinearFactors_caps rowBase (2 ^ j) coord zero le_rfl
  (selectorPrepPlan (2 ^ j) 0 workspace.one workspace.rankBase factors caps).base

/-- Separation and endpoint conditions for the six writable intervals in a
term call. Every interval is contained within the writer's reserved workspace. -/
structure SelectorLinearTermCallLayout (W L N F outer span : ℕ)
    (regions : SelectorFactorRegions) (ws : SelectorLinearTermWorkspace) : Prop where
  scratchSize : selectorProductScratchBound N F ≤ ws.scratchWords
  scratchFit : Fits W ws.scratchWords
  prepOrder : ws.scratch + ws.scratchWords ≤ ws.descriptors
  descriptorOrder : ws.descriptors + 7 * F ≤ ws.rankBase
  metaOrder : regions.descriptors + 2 * F ≤ ws.scratch
  rowsOrder : regions.rows + F * (N + 1) ≤ ws.scratch
  oneOrder : ws.one + 1 ≤ ws.scratch
  oneRows : OutsideWords regions.rows (F * (N + 1)) ws.one
  oneMeta : OutsideWords regions.descriptors (2 * F) ws.one
  oneScratch : OutsideWords regions.scratch regions.scratchWords ws.one
  endFit : Fits W (ws.rankBase + selectorProductRankBound N F F)
  endBound : ws.rankBase + selectorProductRankBound N F F ≤ L
  rowsFrame : outer ≤ regions.rows ∧ regions.rows + F * (N + 1) ≤ outer + span
  metaFrame : outer ≤ regions.descriptors ∧ regions.descriptors + 2 * F ≤ outer + span
  nestedFrame : outer ≤ regions.scratch ∧ regions.scratch + regions.scratchWords ≤ outer + span
  prepFrame : outer ≤ ws.scratch ∧ ws.scratch + ws.scratchWords ≤ outer + span
  descFrame : outer ≤ ws.descriptors ∧ ws.descriptors + 7 * F ≤ outer + span
  rankFrame : outer ≤ ws.rankBase ∧ ws.rankBase + selectorProductRankBound N F F ≤ outer + span

/-- The term product uses only its own three intervals and leaves the
interpreter stack and ancestor provider workspace unchanged. -/
def SelectorLinearTermCallProductFrame {r : ℕ} (ws : SelectorLinearTermWorkspace)
    (N F : ℕ) (a b : Data r) : Prop :=
  ∀ addr, OutsideWords ws.scratch ws.scratchWords addr →
    OutsideWords ws.descriptors (7 * F) addr →
    OutsideWords ws.rankBase (selectorProductRankBound N F F) addr → b.mem addr = a.mem addr

private theorem term_outside_of_contained {outer span base len addr : ℕ}
    (h : outer ≤ base ∧ base + len ≤ outer + span) (ha : OutsideWords outer span addr) :
    OutsideWords base len addr :=
  ha.imp (fun hk => hk.trans_le h.1) (fun hk => h.2.trans hk)

open Classical in
/-- Execute the reset and exact product on the current mask row. The row lands
at the same fixed address for every matching term. -/
theorem selector_linear_term_call_execBounded {Y : Type} [Fintype Y] [DecidableEq Y]
    {r W L N j cost outer span : ℕ} {answer : Finset (Fin (lagrangeWidth j))}
    {regions : SelectorFactorRegions} {workspace : SelectorLinearTermWorkspace}
    {x : Data (r + 82)} {unit : Code Basis.standard r}
    {slots : SummaryUnitSlots r} {mask : Fin r} {ready : Data r → Prop}
    (coord : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth j)) → (Y → F2) →ₗ[F2] StageField j)
    (term : SelectorMatchingTerm j answer) (terms : Fin (2 ^ j) ≃ term.val.2)
    (units : SelectorLinearFactorUnits W L cost regions unit slots mask
      (fun i => finsetPositionMask (terms i).val)
      (fun i t => entry (terms i).val (Pi.single (coord.symm t) 1)) ready)
    (inputs : SelectorLinearTermSetupInputs (2 ^ j) N j regions workspace x)
    (bounds : SelectorLinearTermFactorBounds W L (2 ^ j) N regions)
    (layout : SelectorLinearTermCallLayout W L N (2 ^ j) outer span regions workspace)
    (hMasks : Block.HoldsList regions.source
      (List.ofFn fun i => finsetPositionMask (terms i).val) x.mem)
    (hReady : ready ((x.comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)))
    (hOne : x.mem workspace.one = stageWord j 1)
    (hW : stageFieldDegree j < W)
    (hReadyProduct : ∀ a b : Data r, ready a → a.regs = b.regs →
      SelectorLinearTermCallProductFrame workspace N (2 ^ j) a b → ready b) :
    ∃ y, ExecBounded W L (selectorLinearTermCallCode unit slots mask) x y
        (selectorLinearTermCallTime j N cost) ∧
      (∀ t : Fin (maskLength N (2 ^ j)),
        y.mem (selectorLinearTermCallBase j regions.rows workspace coord + t.val) =
          stageWord j (selectorTermRow coord (fun u x => entry u x) term t)) ∧
      ready ((y.comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)) ∧
      (∀ k : Fin 10, y.regs (selectorTermSetupInputBank r k) = x.regs (selectorTermSetupInputBank r k)) ∧
      FrameWords x y outer span ∧ y.mem workspace.one = x.mem workspace.one := by
  let F := 2 ^ j
  let forms : Fin F → (Y → F2) →ₗ[F2] StageField j := fun i => entry (terms i).val
  let factors := selectorLinearFactors regions.rows coord forms
  let caps := selectorLinearFactors_caps regions.rows F coord forms le_rfl
  let p := selectorPrepPlan F 0 workspace.one workspace.rankBase factors caps
  have hbase : p.base = selectorLinearTermCallBase j regions.rows workspace coord :=
    (selectorLinearFactors_product_footprint regions.rows workspace.one workspace.rankBase
      F coord forms (fun _ => 0) le_rfl).1
  obtain ⟨hWork, hEnd, hSpan, hTime⟩ :=
    selectorLinearFactors_product_bounds regions.rows F workspace coord forms le_rfl
      layout.scratchSize layout.scratchFit
  have hRankFrame : outer ≤ workspace.rankBase ∧
      workspace.rankBase + (p.endAddr - workspace.rankBase) ≤ outer + span :=
    ⟨layout.rankFrame.1, (Nat.add_le_add_left hSpan _).trans layout.rankFrame.2⟩
  obtain ⟨a, ha, haFactors, haPrep, haMod, haDegree, haUnit, haInputs, haMem⟩ :=
    selector_linear_term_setup_execBounded inputs bounds
  have hRun := selector_linear_term_execBounded coord entry term terms units haFactors
    (show Block.HoldsList regions.source _ (a.comap (selectorTermSetupCoreBank r)).mem from haMem.symm ▸ hMasks)
    (haUnit.symm ▸ hReady) hW layout.prepOrder layout.descriptorOrder layout.metaOrder layout.rowsOrder
    layout.oneOrder layout.oneRows layout.oneMeta layout.oneScratch (haMem.symm ▸ hOne) haPrep haMod haDegree
  have hReadyFrame (a b : Data r) (h : ready a) (hReg : a.regs = b.regs)
      (hf : SelectorLinearTermProductFrame a b workspace F p.endAddr) : ready b := by
    apply hReadyProduct a b h hReg
    intro addr hs hd hr
    refine hf addr hs hd (hr.imp id ?_)
    exact fun h => (Nat.add_le_add_left hSpan _).trans h
  obtain ⟨y, hy, ⟨_, _, _, _, hyRow, hyReady, hyFrame⟩, hyKeep⟩ :=
    TreeMain.execBounded_rename_post (x := a) (Fin.castLE_injective (by omega))
      (hRun hWork (layout.endFit.of_le hEnd) (hEnd.trans layout.endBound) hReadyFrame)
  refine ⟨y, (ha.seq hy).mono ?_, ?_, hyReady, ?_, ?_, ?_⟩
  · unfold selectorLinearTermCallTime
    exact Nat.add_le_add_left (Nat.add_le_add_left hTime _) _
  · intro t
    rw [← hbase]
    exact hyRow t
  · intro k
    have h : a.regs (selectorTermSetupInputBank r k) = x.regs (selectorTermSetupInputBank r k) := by
      fin_cases k
      · exact haInputs.count.trans inputs.count.symm
      · exact haInputs.rows.trans inputs.rows.symm
      · exact haInputs.metadata.trans inputs.metadata.symm
      · exact haInputs.targets.trans inputs.targets.symm
      · exact haInputs.scratch_eq.trans inputs.scratch_eq.symm
      · exact haInputs.descriptors.trans inputs.descriptors.symm
      · exact haInputs.one_eq.trans inputs.one_eq.symm
      · exact haInputs.rank.trans inputs.rank.symm
      · exact haInputs.modulus.trans inputs.modulus.symm
      · exact haInputs.degree.trans inputs.degree.symm
    exact (hyKeep _ (fun i => selectorTermSetupCore_outside_input r i k)).trans h
  · intro addr haddr
    refine (hyFrame addr (term_outside_of_contained layout.rowsFrame haddr)
      (term_outside_of_contained layout.metaFrame haddr)
      (term_outside_of_contained layout.nestedFrame haddr)
      (term_outside_of_contained layout.prepFrame haddr)
      (term_outside_of_contained layout.descFrame haddr)
      (term_outside_of_contained hRankFrame haddr)).trans (congrFun haMem addr)
  · have hOneScratch : workspace.one < workspace.scratch := by
      have h := layout.oneOrder
      omega
    have hOneDesc : workspace.one < workspace.descriptors :=
      hOneScratch.trans_le ((Nat.le_add_right ..).trans layout.prepOrder)
    have hOneRank : workspace.one < workspace.rankBase :=
      hOneDesc.trans_le ((Nat.le_add_right ..).trans layout.descriptorOrder)
    exact (hyFrame workspace.one layout.oneRows layout.oneMeta layout.oneScratch
      (.inl hOneScratch) (.inl hOneDesc) (.inl hOneRank)).trans (congrFun haMem workspace.one)


/-- Select the active mask row and invoke the exact fixed-shape matching product. -/
def selectorMatchingTermCallCode {r s : ℕ} (writer : Fin 56 → Fin s)
    (termBank : Fin (r + 82) → Fin s) (masks stride : Fin s)
    (unit : Code Basis.standard r) (slots : SummaryUnitSlots r) (mask : Fin r) :
    Code Basis.standard s :=
  selectorTermFromMaskRowsCode writer masks stride (termBank 0)
    ((selectorLinearTermCallCode unit slots mask).rename termBank)

open Classical in
/-- A wide selector writer consumes the correct field row on each iteration.
The term's workspace supports reusable nested unit evaluation and a fixed
output address across all term ordinals. -/
theorem selector_matching_term_call_callback {Y : Type} [Fintype Y] [DecidableEq Y]
    {r s W L N j cost outer span maskBase : ℕ}
    (writer : Fin 56 → Fin s) (termBank : Fin (r + 82) → Fin s)
    (masks stride : Fin s) (hTermBank : termBank.Injective)
    (hMaskSep : masks ≠ termBank 0) (hBankSep : ∀ i k, writer i ≠ termBank k)
    (tower : Legacy.Statements.lem_tower) (answer : Finset (Fin (lagrangeWidth j)))
    (coord : Y ≃ Fin N)
    (entry : Finset (Fin (lagrangeWidth j)) → (Y → F2) →ₗ[F2] StageField j)
    (regions : ℕ → SelectorFactorRegions) (rowBase : ℕ) (hRows : ∀ i, (regions i).rows = rowBase)
    (ws : SelectorLinearTermWorkspace) (origin : Data s) (ready : Data s → Prop)
    {unit : Code Basis.standard r} {slots : SummaryUnitSlots r} {mask : Fin r}
    (unitReady : Data r → Prop)
    (hMaskRegion : ∀ i : Fin (terminalMatchingTermCount j answer),
      (regions i).source = maskBase + i.val * 2 ^ j)
    (hArgs : ∀ x, ready x → x.regs masks = maskBase ∧ x.regs stride = 2 ^ j ∧
      Block.HoldsList maskBase (terminalTermMaskWords j answer) x.mem)
    (hFit : Fits W (maskBase + terminalMatchingTermCount j answer * 2 ^ j))
    (hW : stageFieldDegree j < W)
    (hUnits : ∀ i : Fin (terminalMatchingTermCount j answer),
      let term := terminalMatchingTermEquiv j answer i
      let terms := terminalTermFactorEquiv tower term
      SelectorLinearFactorUnits W L cost (regions i) unit slots mask
        (fun t => finsetPositionMask (terms t).val)
        (fun t q => entry (terms t).val (Pi.single (coord.symm q) 1)) unitReady)
    (hBounds : ∀ i : Fin (terminalMatchingTermCount j answer),
      SelectorLinearTermFactorBounds W L (2 ^ j) N (regions i))
    (hLayout : ∀ i : Fin (terminalMatchingTermCount j answer),
      SelectorLinearTermCallLayout W L N (2 ^ j) outer span (regions i) ws)
    (hInputs : ∀ (x : Data s) (i : Fin (terminalMatchingTermCount j answer)), ready x →
      let a := x.set (termBank 0) (maskBase + i.val * 2 ^ j)
      SelectorLinearTermSetupInputs (2 ^ j) N j (regions i) ws (a.comap termBank) ∧
      unitReady (((a.comap termBank).comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)) ∧
      a.mem ws.one = stageWord j 1)
    (hUnitFrame : ∀ a b : Data r, unitReady a → a.regs = b.regs →
      SelectorLinearTermCallProductFrame ws N (2 ^ j) a b → unitReady b)
    (hReady : ∀ (a b : Data s), ready a →
      FrameWords a b outer span →
      (∀ k, (∀ l, termBank l ≠ k) → b.regs k = a.regs k) →
      (∀ k : Fin 10, b.regs (termBank (selectorTermSetupInputBank r k)) =
        a.regs (termBank (selectorTermSetupInputBank r k))) →
      unitReady (((b.comap termBank).comap (selectorTermSetupCoreBank r)).comap (selectorTermUnitBank r)) →
      b.mem ws.one = a.mem ws.one → ready b) :
    WideSelectorTermCallback writer W L (selectorLinearTermCallBase j rowBase ws coord)
      outer span (selectorLinearTermCallTime j N cost + 2)
      (fun i => selectorTermRow coord (fun u x => entry u x) (terminalMatchingTermEquiv j answer i))
      ready origin (selectorMatchingTermCallCode writer termBank masks stride unit slots mask) := by
  apply selector_term_from_mask_rows_callback writer masks stride (termBank 0) tower answer
    ((selectorLinearTermCallCode unit slots mask).rename termBank) origin _ ready hMaskSep
    (fun k => hBankSep k 0) hArgs hFit
  intro x i hx _ _ a hMask
  obtain ⟨hInput, hUnit, hOne⟩ := hInputs x i hx
  have hMaskAddr : a.regs (termBank 0) = (regions i).source :=
    (Data.set_regs_self ..).trans (hMaskRegion i).symm
  obtain ⟨b, hb, ⟨hbRow, hbUnit, hbInput, hbFrame, hbOne⟩, hbKeep⟩ :=
    TreeMain.execBounded_rename_post (x := a) hTermBank
      (selector_linear_term_call_execBounded coord entry (terminalMatchingTermEquiv j answer i)
        (terminalTermFactorEquiv tower (terminalMatchingTermEquiv j answer i))
        (hUnits i) hInput (hBounds i) (hLayout i)
        (hMaskAddr ▸ hMask) hUnit hOne hW hUnitFrame)
  have hbOutside (k : Fin s) (hk : ∀ l, termBank l ≠ k) : b.regs k = x.regs k :=
    (hbKeep k hk).trans (Data.set_regs_of_ne (hk 0).symm _)
  have hbInputs (k : Fin 10) : b.regs (termBank (selectorTermSetupInputBank r k)) =
      x.regs (termBank (selectorTermSetupInputBank r k)) := by
    apply (hbInput k).trans
    apply Data.set_regs_of_ne
    intro h
    have hv := congrArg Fin.val (hTermBank h)
    change k.val + (r + 72) = 0 at hv
    omega
  have hbReady := hReady x b hx hbFrame hbOutside hbInputs hbUnit hbOne
  refine ⟨b, hb, ?_, hbFrame, hbReady, ?_, ?_⟩
  · rw [← hRows i.val]
    exact hbRow
  · intro k _
    exact hbKeep _ (fun l => (hBankSep k l).symm)
  · exact hbKeep _ (fun l => (hBankSep 25 l).symm)

end DesignPIR.Lib.TreeServers
