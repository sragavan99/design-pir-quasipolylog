import DesignPIR.Lib.RTreeTime.DirectSelectorStageFactor
import DesignPIR.Lib.RTreeTime.DirectSelectorParentCall
import DesignPIR.Lib.RTreeTime.DirectTreeNarrowEntryGenerator
import DesignPIR.Lib.RTreeTime.DirectFinalFieldEntry

/-! Retain the lifted record and ancestor path across matching-term unit calls. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM Finset RamKit RAddr RTwoTime Summaries SummariesAlt Tables TreeBuild
  TreeClient TreeMain TreeServers

set_option autoImplicit false

/-- The generator reads a split preorder at the root and a one-word preorder below it. -/
def directSelectorUnitPreorder (W d : ℕ) (path : DecodedPath) : List ℕ :=
  if d = 0 then wideRootWorkspaceWords W path else path.workspaceWords

/-- The path, geometry and moduli all lie in the provider's retained prefix. -/
structure DirectSelectorUnitSource (W j jStar d H stride tree modBase geom : ℕ)
    (path : DecodedPath) (memory : ℕ → ℕ) : Prop where
  preorder : Block.HoldsList tree (directSelectorUnitPreorder W d path) memory
  preorder_end : tree + (directSelectorUnitPreorder W d path).length ≤ canonicalSelectorProviderBase H stride
  geometry : Block.HoldsList geom (path.geometryWords jStar) memory
  geometry_end : geom + (path.geometryWords jStar).length ≤ canonicalSelectorProviderBase H stride
  moduli : EntryModuliAt modBase j memory
  moduli_end : modBase + j + 1 ≤ canonicalSelectorProviderBase H stride

/-- Persistent unit inputs in the disjoint generator, interpreter and parent oracle banks. -/
structure DirectSelectorUnitReady {n J jStar d j : ℕ}
    (W L H stride : ℕ) (v : TaskAt n J jStar d j) (z : Fin (lagrangeWidth j) → v.Alphabet)
    (recordBase stack stackWords tree modBase geom ordinal : ℕ)
    (ws : SelectorUnitEntryWorkspace) (path : DecodedPath) (memory : ℕ → ℕ)
    (x : Data (directStageFactorUnitRegs d)) : Prop where
  inputs : DirectTreeEntryInput j jStar ordinal (x.regs (directSelectorUnitMask (directStageFactorOracleRegs d)))
    tree modBase ws (x.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d)))
  stack_reg : x.regs (directSelectorUnitInterpreterBank (directStageFactorOracleRegs d) EntryRegs.stackBase) = stack
  stack_fit : ∀ k < stackWords, Fits W (x.mem (stack + k))
  parent : DirectSelectorParentReady W L H stride v z recordBase memory
    (x.comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d)))
  source : DirectSelectorUnitSource W j jStar d H stride tree modBase geom path memory

variable {n J jStar d j W L H stride recordBase stack stackWords tree modBase geom ordinal : ℕ}
variable {v : TaskAt n J jStar d j} {z : Fin (lagrangeWidth j) → v.Alphabet}
variable {ws : SelectorUnitEntryWorkspace} {path : DecodedPath} {memory : ℕ → ℕ}

/-- The mounted oracle sees the split root record or the exact descendant array
returned by physical completion. -/
theorem direct_selector_unit_mounted_ready
    {x : Data (DirectStageFactorSize d)}
    (hRecord : DirectParentRecordAt W L v.letterCoord z (directStageFactorRecord d recordBase) x)
    (hHeader : DirectSelectorReady d J jStar H stride memory
      (x.comap (directStageFactorOracleBank d ∘ directSelectorParentBank (recursiveSelectorRegisters 7 d))))
    (hWidth : x.regs (directStageFactorOracleBank d (directSelectorParentWidth (recursiveSelectorRegisters 7 d))) =
      lagrangeWidth j)
    (hCap : x.regs (directStageFactorOracleBank d (directSelectorParentCap (recursiveSelectorRegisters 7 d))) =
      lagrangeQueryCap j)
    (hInputs : DirectTreeEntryInput j jStar ordinal
      ((x.comap (directStageFactorUnitBank d)).regs (directSelectorUnitMask (directStageFactorOracleRegs d)))
      tree modBase ws
      ((x.comap (directStageFactorUnitBank d)).comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))))
    (hStack : x.regs (directStageFactorUnitBank d
      (directSelectorUnitInterpreterBank (directStageFactorOracleRegs d) EntryRegs.stackBase)) = stack)
    (hStackFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hSource : DirectSelectorUnitSource W j jStar d H stride tree modBase geom path memory) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory (x.comap (directStageFactorUnitBank d)) := by
  have hSame : (x.comap (directStageFactorUnitBank d)).comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d)) =
      x.comap (directStageFactorOracleBank d) := rfl
  refine ⟨hInputs, hStack, hStackFit, ?_, hSource⟩
  rw [hSame]
  refine ⟨hHeader, ?_, hWidth, hCap⟩
  cases d <;> exact hRecord

/-- The retained prefix supplies the generator's exact physical preorder. -/
theorem DirectSelectorUnitReady.preorder {x : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) :
    Block.HoldsList tree (directSelectorUnitPreorder W d path) x.mem :=
  hx.source.preorder.frame fun a _ ha => hx.parent.header.memory_eq a (ha.trans_le hx.source.preorder_end)

/-- The terminal geometry is still the one belonging to the selected path. -/
theorem DirectSelectorUnitReady.geometry {x : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) :
    Block.HoldsList geom (path.geometryWords jStar) x.mem :=
  hx.source.geometry.frame fun a _ ha => hx.parent.header.memory_eq a (ha.trans_le hx.source.geometry_end)

/-- The generator sees the retained stage moduli. -/
theorem DirectSelectorUnitReady.moduli {x : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) :
    EntryModuliAt modBase j x.mem := by
  intro k hk
  exact (hx.parent.header.memory_eq _ (by have := hx.source.moduli_end; omega)).trans (hx.source.moduli k hk)

/-- Selecting a matching-term mask supplies the cutoff argument to the entry generator. -/
theorem DirectSelectorUnitReady.generator_input {x : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) {u : Finset (Fin (lagrangeWidth jStar))}
    (hMask : x.regs (directSelectorUnitMask (directStageFactorOracleRegs d)) = finsetPositionMask u) :
    DirectTreeEntryInput j jStar ordinal (entryMask u) tree modBase ws
      (x.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))) := by
  rw [entry_mask_eq_finset_position_mask, ← hMask]
  exact hx.inputs

private theorem direct_selector_parent_ready_frame
    {a b : Data (directStageFactorOracleRegs d)}
    (ha : DirectSelectorParentReady W L H stride v z recordBase memory a)
    (hRegs : b.regs = a.regs)
    (hPrefix : ∀ addr < canonicalSelectorProviderBase H stride, b.mem addr = a.mem addr)
    (hRecord : ∀ addr, (directSelectorParentRecordLayout d recordBase).UsesWord (lagrangeWidth j) addr →
      b.mem addr = a.mem addr) :
    DirectSelectorParentReady W L H stride v z recordBase memory b :=
  ⟨ha.header.of_frame (fun _ => congrFun hRegs _) hPrefix,
    ha.record.frame (fun k _ => congrFun hRegs k) hRecord,
    (congrFun hRegs _).trans ha.width, (congrFun hRegs _).trans ha.cap⟩

private theorem direct_selector_unit_input_frame {a b : Data (directStageFactorUnitRegs d)}
    (ha : DirectTreeEntryInput j jStar ordinal
      (a.regs (directSelectorUnitMask (directStageFactorOracleRegs d))) tree modBase ws
      (a.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))))
    (hRegs : ∀ k : Fin 64, k.val < 9 → k ≠ 3 →
      b.regs (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) k) =
        a.regs (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) k)) :
    DirectTreeEntryInput j jStar ordinal
      (b.regs (directSelectorUnitMask (directStageFactorOracleRegs d))) tree modBase ws
      (b.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))) :=
  ⟨(hRegs 0 (by decide) (by decide)).trans ha.bottom_reg,
    (hRegs 1 (by decide) (by decide)).trans ha.top_reg,
    (hRegs 2 (by decide) (by decide)).trans ha.ordinal_reg, rfl,
    (hRegs 4 (by decide) (by decide)).trans ha.tree_reg,
    (hRegs 5 (by decide) (by decide)).trans ha.moduli_reg,
    (hRegs 6 (by decide) (by decide)).trans ha.descriptors_reg,
    (hRegs 7 (by decide) (by decide)).trans ha.frames_reg,
    (hRegs 8 (by decide) (by decide)).trans ha.stream_reg⟩

/-- Fixing the parent state and live inputs after evaluation restores the unit invariant. -/
theorem DirectSelectorUnitReady.finish {x y : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x)
    (hParent : DirectSelectorParentReady W L H stride v z recordBase memory
      (y.comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d))))
    (hRegs : ∀ k : Fin 64, k.val < 9 →
      y.regs (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) k) =
        x.regs (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) k))
    (hStack : y.regs (directSelectorUnitInterpreterBank (directStageFactorOracleRegs d) EntryRegs.stackBase) = stack)
    (hStackFit : ∀ k < stackWords, Fits W (y.mem (stack + k))) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory y :=
  ⟨direct_selector_unit_input_frame hx.inputs (fun k hk _ => hRegs k hk), hStack, hStackFit, hParent, hx.source⟩

/-- The memory used between unit calls is the prefix, stack and lifted parent record. -/
def DirectSelectorUnitReadWord (H stride d j recordBase stack stackWords addr : ℕ) : Prop :=
  addr < canonicalSelectorProviderBase H stride ∨
    (stack ≤ addr ∧ addr < stack + stackWords) ∨
    (directSelectorParentRecordLayout d recordBase).UsesWord (lagrangeWidth j) addr

/-- Preserve readiness under any memory frame covering the unit's retained words. -/
theorem DirectSelectorUnitReady.frame {x y : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (hRegs : y.regs = x.regs)
    (hMem : ∀ addr, DirectSelectorUnitReadWord H stride d j recordBase stack stackWords addr →
      y.mem addr = x.mem addr) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory y := by
  refine hx.finish (direct_selector_parent_ready_frame hx.parent ?_ ?_ ?_)
    (fun k _ => congrFun hRegs (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) k))
    ((congrFun hRegs (directSelectorUnitInterpreterBank (directStageFactorOracleRegs d) EntryRegs.stackBase)).trans hx.stack_reg) ?_
  · funext k
    exact congrFun hRegs (directSelectorUnitOracleBank (directStageFactorOracleRegs d) k)
  · exact fun a ha => hMem a (.inl ha)
  · exact fun a ha => hMem a (.inr (.inr ha))
  · intro k hk
    rw [hMem _ (.inr (.inl ⟨Nat.le_add_right .., Nat.add_lt_add_left hk _⟩))]
    exact hx.stack_fit k hk

/-- The cutoff mask can vary independently of the retained state. -/
theorem DirectSelectorUnitReady.select {x : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (mask : ℕ) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords tree modBase geom ordinal ws path memory
      (x.set (directSelectorUnitMask (directStageFactorOracleRegs d)) mask) := by
  have hNot (k : Fin (directStageFactorOracleRegs d)) :
      directSelectorUnitOracleBank (directStageFactorOracleRegs d) k ≠
        directSelectorUnitMask (directStageFactorOracleRegs d) := by
    intro he
    have h : 32 + k.val + 64 = 3 := congrArg Fin.val he
    omega
  refine ⟨direct_selector_unit_input_frame hx.inputs ?_, ?_, hx.stack_fit, ?_, hx.source⟩
  · intro k _ hk
    have hne : directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) k ≠
        directSelectorUnitMask (directStageFactorOracleRegs d) := by
      intro he
      have hv : (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d) k).val =
          (directSelectorUnitMask (directStageFactorOracleRegs d)).val := congrArg Fin.val he
      exact hk (Fin.ext (show k.val = (3 : Fin 64).val from hv))
    exact Data.set_regs_of_ne hne _
  · exact (Data.set_regs_of_ne (by intro h; have he : 2 + 64 = 3 := congrArg Fin.val h; omega) _).trans hx.stack_reg
  · simpa only [Data.comap_set_of_forall_ne _ _ _ hNot] using hx.parent

private theorem direct_selector_parent_ordinal_frame
    {x : Data (directStageFactorOracleRegs d)} (hx : DirectSelectorParentReady W L H stride v z recordBase memory x) (q : ℕ) :
    DirectSelectorParentReady W L H stride v z recordBase memory (x.set (3 : Fin (directStageFactorOracleRegs d)) q) := by
  refine ⟨hx.header.of_frame (fun k => ?_) (fun _ _ => rfl),
    hx.record.frame (fun k hk => Data.set_regs_of_ne ?_ _) (fun _ _ => rfl), ?_, ?_⟩
  · apply Data.set_regs_of_ne
    intro he
    have h : 31 + ((recursiveSelectorProviderSlots 7 d).global k).val = 3 := congrArg Fin.val he
    omega
  · cases d with
    | zero =>
      change k = _ ∨ k = _ at hk
      rcases hk with rfl | rfl <;> decide
    | succ d =>
      change k = _ at hk
      subst k
      exact Fin.ne_of_val_ne (by decide : (6 : ℕ) ≠ 3)
  · exact (Data.set_regs_of_ne (Fin.ne_of_val_ne (by decide : (4 : ℕ) ≠ 3)) _).trans hx.width
  · exact (Data.set_regs_of_ne (Fin.ne_of_val_ne (by decide : (5 : ℕ) ≠ 3)) _).trans hx.cap

/-- Install the ordinal without changing the generator inputs or the lifted parent record. -/
theorem DirectSelectorUnitReady.set_ordinal {x : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (q : ℕ) :
    let y := x.set (directSelectorUnitSlots (3 : Fin (directStageFactorOracleRegs d))).ordinal q
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords tree modBase geom ordinal ws path memory y ∧
      (y.comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d))).regs 3 = q ∧
      DirectSelectorParentReady W L H stride v z recordBase memory
        (y.comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d))) := by
  intro y
  have hBank : (directSelectorUnitOracleBank (directStageFactorOracleRegs d)).Injective := by
    intro k l he
    apply Fin.ext
    have h : 32 + k.val + 64 = 32 + l.val + 64 := congrArg Fin.val he
    omega
  have hOracle : y.comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d)) =
      (x.comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d))).set (3 : Fin (directStageFactorOracleRegs d)) q :=
    Data.comap_set hBank x (3 : Fin (directStageFactorOracleRegs d)) q
  have hParent : DirectSelectorParentReady W L H stride v z recordBase memory
      (y.comap (directSelectorUnitOracleBank (directStageFactorOracleRegs d))) := by
    rw [hOracle]
    exact direct_selector_parent_ordinal_frame hx.parent q
  refine ⟨hx.finish hParent ?_ ?_ hx.stack_fit, ?_, hParent⟩
  · intro k _
    apply Data.set_regs_of_ne
    intro he
    have h : k.val = 32 + 3 + 64 := congrArg Fin.val he
    have := k.isLt
    omega
  · refine (Data.set_regs_of_ne ?_ _).trans hx.stack_reg
    exact Fin.ne_of_val_ne (by decide : (2 + 64 : ℕ) ≠ 32 + 3 + 64)
  · rw [hOracle, Data.set_regs_self]

/-- The generator and interpreter use slices 0–3. The completed record occupies
the separate slice 10. -/
structure DirectSelectorUnitLayout (H stride d j recordBase stack stackWords : ℕ)
    (ws : SelectorUnitEntryWorkspace) : Prop where
  descriptors : ws.descriptors = canonicalSelectorSlice H stride (d + 1) 0
  frames : ws.frames = canonicalSelectorSlice H stride (d + 1) 1
  stream : ws.stream = canonicalSelectorSlice H stride (d + 1) 2
  stack_reg : stack = canonicalSelectorSlice H stride (d + 1) 3
  descriptors_room : ws.descriptorWords ≤ stride
  frames_room : ws.frameWords ≤ stride
  stream_room : ws.streamWords ≤ stride
  stack_room : stackWords ≤ stride
  record_start : canonicalSelectorSlice H stride (d + 1) 10 ≤ recordBase
  record_end : recordBase + lagrangeWidth j ≤ canonicalSelectorSlice H stride (d + 1) 11

theorem direct_selector_unit_provider_end (H stride d : ℕ) :
    canonicalSelectorProviderBase H stride + canonicalSelectorProviderSpan stride d =
      canonicalSelectorSlice H stride (d + 1) 0 := by
  simp [canonicalSelectorProviderBase, canonicalSelectorProviderSpan, canonicalSelectorSlice,
    answerProviderSlice, Nat.add_mul, Nat.add_assoc]

private theorem direct_selector_unit_record_word {addr : ℕ}
    (ha : (directSelectorParentRecordLayout d recordBase).UsesWord (lagrangeWidth j) addr) :
    recordBase ≤ addr ∧ addr < recordBase + lagrangeWidth j := by
  cases d with
  | zero => exact False.elim ha
  | succ d => exact ha

/-- The record is outside the previous provider's allocation. -/
theorem DirectSelectorUnitLayout.record_oracle
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (addr : ℕ) (ha : (directSelectorParentRecordLayout d recordBase).UsesWord (lagrangeWidth j) addr) :
    OutsideWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) addr := by
  apply Or.inr
  rw [direct_selector_unit_provider_end]
  exact (canonical_selector_slice_mono H stride (d + 1) (by decide : (0 : Fin 20) ≤ 10)).trans
    (h.record_start.trans (direct_selector_unit_record_word ha).1)

/-- Stack stores cannot change a parent record digit. -/
theorem DirectSelectorUnitLayout.record_stack
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (addr : ℕ) (ha : (directSelectorParentRecordLayout d recordBase).UsesWord (lagrangeWidth j) addr) :
    OutsideWords stack stackWords addr := by
  apply Or.inr
  rw [h.stack_reg]
  exact (canonical_selector_slice_end_le (i := 3) (k := 10) (by decide) h.stack_room).trans
    (h.record_start.trans (direct_selector_unit_record_word ha).1)

private theorem DirectSelectorUnitLayout.read_word_side
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    {addr : ℕ} (ha : DirectSelectorUnitReadWord H stride d j recordBase stack stackWords addr) :
    addr < canonicalSelectorSlice H stride (d + 1) 4 ∨ canonicalSelectorSlice H stride (d + 1) 10 ≤ addr := by
  rcases ha with hp | hs | hr
  · exact .inl (hp.trans_le (canonical_selector_slice_ge_outer H stride (d + 1) 4))
  · have hEnd : stack + stackWords ≤ canonicalSelectorSlice H stride (d + 1) 4 := by
      rw [h.stack_reg]
      exact canonical_selector_slice_end_le (i := 3) (by decide) h.stack_room
    exact .inl (hs.2.trans_le hEnd)
  · exact .inr (h.record_start.trans (direct_selector_unit_record_word hr).1)

private theorem DirectSelectorUnitLayout.read_word_below
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    {addr : ℕ} (ha : DirectSelectorUnitReadWord H stride d j recordBase stack stackWords addr) :
    addr < canonicalSelectorSlice H stride (d + 1) 11 := by
  rcases ha with hp | hs | hr
  · exact hp.trans_le (canonical_selector_slice_ge_outer H stride (d + 1) 11)
  · have hEnd : stack + stackWords ≤ (canonicalSelectorSlice H stride (d + 1) 11) := by
      rw [h.stack_reg]
      exact canonical_selector_slice_end_le (i := 3) (by decide) h.stack_room
    exact hs.2.trans_le hEnd
  · exact (direct_selector_unit_record_word hr).2.trans_le h.record_end

private theorem DirectSelectorUnitLayout.frame_middle
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    {x y : Data (directStageFactorUnitRegs d)} {base words : ℕ}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (hRegs : y.regs = x.regs) (hMem : FrameWords x y base words)
    (hStart : canonicalSelectorSlice H stride (d + 1) 4 ≤ base)
    (hEnd : base + words ≤ canonicalSelectorSlice H stride (d + 1) 10) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory y := by
  refine hx.frame hRegs (fun a ha => hMem a ?_)
  exact (h.read_word_side ha).imp (fun hl => hl.trans_le hStart) (fun hr => hEnd.trans hr)

/-- The entry generator preserves the mounted provider header, the ordinal and lifted record. -/
theorem DirectSelectorUnitLayout.generator_frame
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    {a b : Data (directStageFactorOracleRegs d)} {q : ℕ}
    (ha : a.regs 3 = q ∧
      DirectSelectorParentReady W L H stride v z recordBase memory a)
    (hRegs : b.regs = a.regs) (hMem : SelectorUnitEntryGenFrame ws a b) :
    b.regs 3 = q ∧
      DirectSelectorParentReady W L H stride v z recordBase memory b := by
  refine ⟨(congrFun hRegs (3 : Fin (directStageFactorOracleRegs d))).trans ha.1,
    direct_selector_parent_ready_frame ha.2 hRegs ?_ ?_⟩
  · intro addr hp
    apply hMem addr
    · exact .inl (hp.trans_le (h.descriptors ▸ canonical_selector_slice_ge_outer H stride (d + 1) 0))
    · exact .inl (hp.trans_le (h.frames ▸ canonical_selector_slice_ge_outer H stride (d + 1) 1))
    · exact .inl (hp.trans_le (h.stream ▸ canonical_selector_slice_ge_outer H stride (d + 1) 2))
  · intro addr ha
    have hBase := h.record_start.trans (direct_selector_unit_record_word ha).1
    apply hMem addr
    · rw [h.descriptors]
      exact .inr ((canonical_selector_slice_end_le (i := 0) (by decide : (0 : Fin 20) < 10)
        h.descriptors_room).trans hBase)
    · rw [h.frames]
      exact .inr ((canonical_selector_slice_end_le (i := 1) (by decide : (1 : Fin 20) < 10)
        h.frames_room).trans hBase)
    · rw [h.stream]
      exact .inr ((canonical_selector_slice_end_le (i := 2) (by decide : (2 : Fin 20) < 10)
        h.stream_room).trans hBase)

/-- Writes into the matrix of unit outputs preserve the next unit call. -/
theorem DirectSelectorUnitLayout.store_row {N index : ℕ}
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hRoom : CanonicalSelectorTermRoom N jStar stride)
    {x : Data (directStageFactorUnitRegs d)} {addr value : ℕ}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (hLow : (canonicalSelectorTermRegions H stride (d + 1) jStar index).rows ≤ addr)
    (hHigh : addr < (canonicalSelectorTermRegions H stride (d + 1) jStar index).rows + 2 ^ jStar * (N + 1)) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory (x.write addr value) := by
  change canonicalSelectorSlice H stride (d + 1) 4 ≤ addr at hLow
  change addr < canonicalSelectorSlice H stride (d + 1) 4 + 2 ^ jStar * (N + 1) at hHigh
  have hEnd : canonicalSelectorSlice H stride (d + 1) 4 + 2 ^ jStar * (N + 1) ≤ canonicalSelectorSlice H stride (d + 1) 10 :=
    canonical_selector_slice_end_le (i := 4) (by decide) hRoom.rows
  refine hx.frame rfl (fun a ha => Data.write_mem_of_ne ?_ value)
  intro he
  subst a
  rcases h.read_word_side ha with hp | hp <;> omega

/-- Building the linear factor descriptors leaves the unit state ready. -/
theorem DirectSelectorUnitLayout.store_descriptors {N index : ℕ}
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hRoom : CanonicalSelectorTermRoom N jStar stride)
    {x y : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (hRegs : y.regs = x.regs)
    (hMem : FrameWords x y (canonicalSelectorTermRegions H stride (d + 1) jStar index).descriptors
      (2 * 2 ^ jStar)) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory y :=
  h.frame_middle hx hRegs hMem
    (canonical_selector_slice_mono H stride (d + 1) (by decide : (4 : Fin 20) ≤ 5))
    (canonical_selector_slice_end_le (i := 5) (by decide : (5 : Fin 20) < 10) hRoom.metadata)

/-- Multiplying a matching term leaves the stack and lifted record available for the next term. -/
theorem DirectSelectorUnitLayout.of_product_frame {N : ℕ}
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hRoom : CanonicalSelectorTermRoom N jStar stride)
    {x y : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (hRegs : x.regs = y.regs)
    (hMem : SelectorLinearTermCallProductFrame (canonicalSelectorTermWorkspace H stride (d + 1))
      N (2 ^ jStar) x y) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory y := by
  refine hx.frame hRegs.symm (fun addr ha => hMem addr ?_ ?_ ?_)
  all_goals
    rcases h.read_word_side ha with hl | hr
    · exact .inl (hl.trans_le (canonical_selector_slice_mono H stride (d + 1) (by decide)))
    · apply Or.inr
      refine (canonical_selector_slice_end_le (k := 10) (by decide) ?_).trans hr
      first | exact le_rfl | exact hRoom.descriptors | exact hRoom.rank

/-- A writer row at or after slice 13 lies beyond all words read by the unit. -/
theorem DirectSelectorUnitLayout.of_output_frame {out words : ℕ}
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hOut : canonicalSelectorSlice H stride (d + 1) 13 ≤ out)
    {x y : Data (directStageFactorUnitRegs d)}
    (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory x) (hRegs : y.regs = x.regs)
    (hMem : FrameWords x y out words) :
    DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ordinal ws path memory y := by
  refine hx.frame hRegs (fun addr ha => hMem addr (.inl (?_)))
  exact (h.read_word_below ha).trans_le
    ((canonical_selector_slice_mono H stride (d + 1) (by decide : (11 : Fin 20) ≤ 13)).trans hOut)

/-- The four unit scratch slices are isolated from the earlier provider. -/
theorem DirectSelectorUnitLayout.interpreter_bounds {index : ℕ}
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hSize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 4))
    (hBound : canonicalSelectorSlice H stride (d + 1) 4 ≤ L) :
    let regions := canonicalSelectorTermRegions H stride (d + 1) jStar index
    SelectorUnitInterpreterBounds W L j jStar stack stackWords
      (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d)
      regions.scratch regions.scratchWords ws := by
  intro regions
  have hOrEnd := direct_selector_unit_provider_end H stride d
  have hDS : ws.descriptors + ws.descriptorWords ≤ stack := by
    rw [h.descriptors, h.stack_reg]
    exact canonical_selector_slice_end_le (i := 0) (by decide) h.descriptors_room
  have hFS : ws.frames + ws.frameWords ≤ stack := by
    rw [h.frames, h.stack_reg]
    exact canonical_selector_slice_end_le (i := 1) (by decide) h.frames_room
  have hSS : ws.stream + ws.streamWords ≤ stack := by
    rw [h.stream, h.stack_reg]
    exact canonical_selector_slice_end_le (i := 2) (by decide) h.stream_room
  have hEnd : stack + stackWords ≤ canonicalSelectorSlice H stride (d + 1) 4 := by
    rw [h.stack_reg]
    exact canonical_selector_slice_end_le (i := 3) (by decide) h.stack_room
  have hScratchEnd : regions.scratch + regions.scratchWords = canonicalSelectorSlice H stride (d + 1) 4 :=
    canonical_selector_unit_scratch_end H stride (d + 1)
  have hStackEnd := (Nat.le_add_right .. : stack ≤ stack + stackWords).trans hEnd
  have hMono := canonical_selector_slice_mono H stride (d + 1)
  have hOuter := canonical_selector_slice_ge_outer H stride (d + 1)
  refine
    { stack_size := hSize
      stack_fit := hFit.of_le hEnd
      stack_below := hEnd.trans hBound
      oracle_stack := .inl (h.stack_reg.symm ▸ (hOrEnd.le.trans (hMono (by decide : (0 : Fin 20) ≤ 3))))
      descriptors_stack := .inl hDS
      frames_stack := .inl hFS
      stream_stack := .inl hSS
      oracle_stream := .inl (h.stream.symm ▸ (hOrEnd.le.trans (hMono (by decide : (0 : Fin 20) ≤ 2))))
      descriptor_frame := ⟨h.descriptors.symm ▸ hOuter 0, hDS.trans (hStackEnd.trans hScratchEnd.ge)⟩
      frame_frame := ⟨h.frames.symm ▸ hOuter 1, hFS.trans (hStackEnd.trans hScratchEnd.ge)⟩
      stream_frame := ⟨h.stream.symm ▸ hOuter 2, hSS.trans (hStackEnd.trans hScratchEnd.ge)⟩
      stack_frame := ⟨h.stack_reg.symm ▸ hOuter 3, hEnd.trans hScratchEnd.ge⟩
      oracle_frame := ⟨le_rfl, hOrEnd.le.trans ((hMono (by decide : (0 : Fin 20) ≤ 4)).trans hScratchEnd.ge)⟩ }

/-- The retained component provides the exact preorder and geometry in either word layout. -/
theorem direct_selector_unit_source_of_retained
    {n J jStar j H level slot W stride modBase : ℕ}
    {tower : Legacy.Statements.lem_tower} {trunc : Legacy.Statements.prop_truncation}
    {hStar : 1 ≤ jStar} {i : Fin (level + 1)}
    {v : TaskAt n J jStar i.val j} {hj : jStar < j}
    {p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels}
    {memory : ℕ → ℕ}
    (h : DirectSelectorRetainedRow (H := H) (slot := slot) W tower trunc hStar i v hj p memory)
    (hModuli : EntryModuliAt modBase j memory) (hModuliEnd : modBase + j + 1 ≤ canonicalSelectorProviderBase H stride) :
    let path := decodedPathOfTrace (j - jStar) ((certifiedStage trunc hStar hj).trace.label p.1).val
    let tree := prepComponentCandidateBase H J jStar (level + 1) i.val + 1
    let geom := prepComponentGeometryBase H J jStar (level + 1) i.val
    tree + (directSelectorUnitPreorder W i.val path).length ≤ canonicalSelectorProviderBase H stride →
    geom + (path.geometryWords jStar).length ≤ canonicalSelectorProviderBase H stride →
    DirectSelectorUnitSource W j jStar i.val H stride tree modBase geom path memory := by
  intro path tree geom hTree hGeom
  refine ⟨?_, hTree, h.geometry, hGeom, hModuli, hModuliEnd⟩
  by_cases hz : i.val = 0
  · simp only [DirectSelectorRetainedRow, hz, ite_true] at h
    simpa only [tree, directSelectorUnitPreorder, hz, ite_true] using h.preorder
  · simp only [DirectSelectorRetainedRow, hz, ite_false] at h
    simpa only [directSelectorUnitPreorder, hz, ite_false] using h.1

/-- The common summary slot admits the widened generator buffers and native interpreter stack. -/
theorem direct_selector_unit_layout
    (hTop : 1 ≤ j) (hCut : jStar ≤ j)
    (hRoom : TwoServers.twoSummarySlotWords j ≤ stride) (hRecord : lagrangeWidth j ≤ stride) :
    let A := canonicalSelectorSlice H stride (d + 1)
    let ws := directSelectorUnitWorkspace j jStar (A 0) (A 1) (A 2) stride
    DirectSelectorUnitLayout H stride d j (A 10) (A 3)
      (canonicalSelectorStackWords jStar (j - jStar)) ws := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, le_rfl, ?_, le_rfl, ?_⟩
  · exact (directGenerator_descriptors_le_slot hTop hCut).trans hRoom
  · exact (directGenerator_frames_le_slot hTop hCut).trans hRoom
  · rw [canonical_selector_stack_words_eq]
    exact (TwoServers.twoSummary_stack_le_slot hTop hCut).trans hRoom
  · exact canonical_selector_slice_end_le (by decide) hRecord

/-- The retained path and the first three slices give bounded generator inputs
for either the split root or the narrow descendant. -/
theorem DirectSelectorUnitLayout.generator_bounds
    (h : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hWs : ws = directSelectorUnitWorkspace j jStar ws.descriptors ws.frames ws.stream ws.streamWords)
    (hNumeric : EntryLevelsFit W j)
    (hSource : DirectSelectorUnitSource W j jStar d H stride tree modBase geom path memory)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 4))
    (hBound : canonicalSelectorSlice H stride (d + 1) 4 ≤ L) :
    DirectGeneratorBounds W L j jStar (directSelectorUnitPreorder W d path).length ws.streamWords
      (directTreeEntryWorkspace tree modBase ws) := by
  have hOuter : canonicalSelectorProviderBase H stride ≤ canonicalSelectorSlice H stride (d + 1) 4 :=
    canonical_selector_slice_ge_outer H stride (d + 1) 4
  have hDesc : ws.descriptors + ws.descriptorWords ≤ ws.frames := by
    rw [h.descriptors, h.frames]
    exact canonical_selector_slice_end_le (by decide) h.descriptors_room
  have hFrames : ws.frames + ws.frameWords ≤ ws.stream := by
    rw [h.frames, h.stream]
    exact canonical_selector_slice_end_le (by decide) h.frames_room
  have hStream : ws.stream + ws.streamWords ≤ canonicalSelectorSlice H stride (d + 1) 4 := by
    rw [h.stream]
    exact canonical_selector_slice_end_le (by decide) h.stream_room
  have hStart : canonicalSelectorProviderBase H stride ≤ ws.descriptors := by
    rw [h.descriptors]
    exact canonical_selector_slice_ge_outer H stride (d + 1) 0
  exact direct_tree_entry_bounds hWs hNumeric (hFit.of_le (hSource.preorder_end.trans hOuter))
    (hFit.of_le ((Nat.le_succ _).trans (hSource.moduli_end.trans hOuter))) (hFit.of_le hStream)
    (hSource.preorder_end.trans (hOuter.trans hBound)) (hSource.moduli_end.trans (hOuter.trans hBound))
    (hStream.trans hBound) hDesc hFrames (Or.inr (hSource.preorder_end.trans hStart))
    (Or.inr (hSource.moduli_end.trans hStart))

/-- Run the checked split-root generator using the live unit state. -/
theorem DirectSelectorUnitReady.generate_root {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hc : construction.Valid)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar))) {x : Data (directStageFactorUnitRegs d)}
    (hd : d = 0) (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords tree modBase geom
      ν.val ws (decodedPathOfTrace (j - jStar) (construction.label η).val) memory x)
    (hMask : x.regs (directSelectorUnitMask (directStageFactorOracleRegs d)) = finsetPositionMask u)
    (hLayout : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hWs : ws = directSelectorUnitWorkspace j jStar ws.descriptors ws.frames ws.stream ws.streamWords)
    (hNumeric : EntryLevelsFit W j)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 4))
    (hBound : canonicalSelectorSlice H stride (d + 1) 4 ≤ L)
    (hj : jStar < j) (hBits : j + 1 < W) (hWidth : lagrangeWidth j ≤ 2 * W)
    (hChild : lagrangeWidth (j - 1) ≤ W) (hDegree : stageFieldDegree j ≤ W)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ ws.streamWords) :
    ∃ y, ExecBounded W L directCanonicalEntryGenerator
      (x.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))) y (directCanonicalEntryTime jStar j) ∧
      DirectSelectorUnitGenerated W L ws (entryStream (pathEntryPlan construction η ν u) 0)
        (x.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))) y := by
  apply direct_tree_root_entry_generator_execBounded construction hc η ν u
    (hx.generator_input hMask) hWs hj hBits hWidth hChild hDegree ?_ hx.moduli ?_ hSpace
  · simpa only [directSelectorUnitPreorder, hd, ite_true, Data.comap_mem] using hx.preorder
  · simpa only [directSelectorUnitPreorder, hd, ite_true] using
      hLayout.generator_bounds hWs hNumeric hx.source hFit hBound

/-- Run the checked one-word generator at a descendant using the live unit state. -/
theorem DirectSelectorUnitReady.generate_descendant {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hc : construction.Valid)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar))) {x : Data (directStageFactorUnitRegs d)}
    (hd : d ≠ 0) (hx : DirectSelectorUnitReady W L H stride v z recordBase stack stackWords tree modBase geom
      ν.val ws (decodedPathOfTrace (j - jStar) (construction.label η).val) memory x)
    (hMask : x.regs (directSelectorUnitMask (directStageFactorOracleRegs d)) = finsetPositionMask u)
    (hLayout : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hWs : ws = directSelectorUnitWorkspace j jStar ws.descriptors ws.frames ws.stream ws.streamWords)
    (hNumeric : EntryLevelsFit W j)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 4))
    (hBound : canonicalSelectorSlice H stride (d + 1) 4 ≤ L)
    (hWidth : lagrangeWidth j < W) (hDegree : stageFieldDegree j ≤ W)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ ws.streamWords) :
    ∃ y, ExecBounded W L directEntryGeneratorNarrowCode
      (x.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))) y (entryGeneratorCost jStar (j - jStar)) ∧
      DirectSelectorUnitGenerated W L ws (entryStream (pathEntryPlan construction η ν u) 0)
        (x.comap (directSelectorUnitGeneratorBank (directStageFactorOracleRegs d))) y := by
  apply direct_tree_narrow_entry_generator_execBounded construction hc η ν u
    (hx.generator_input hMask) hWs hWidth hDegree ?_ hx.moduli ?_ hSpace
  · simpa only [directSelectorUnitPreorder, ite_eq_right hd, Data.comap_mem] using hx.preorder
  · have hLen := (geometryWorkspace_decodedPathOfTrace hc.1 _ (construction.label η).property).length_words
    simpa only [directSelectorUnitPreorder, ite_eq_right hd, hLen] using
      hLayout.generator_bounds hWs hNumeric hx.source hFit hBound

set_option maxHeartbeats 700000 in
open Classical in
/-- Every matching-term unit call uses the mounted preceding provider and keeps
the concrete lifted-record readiness. -/
theorem direct_stage_factor_linear_units_ready
    {n J jStar d j W L H stride recordBase stack stackWords tree modBase geom genTime index : ℕ}
    {memory : ℕ → ℕ}
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (v : TaskAt n J jStar d j) (hj : jStar < j) [instAlphabet : DecidableEq v.Alphabet]
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (κ : v.I) (p : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → v.Alphabet)
    (z : Fin (lagrangeWidth j) → v.Alphabet)
    (hShared : (fun i : (((configuration tower trunc hStar).stage j hj).labels.path p.1).sharedPositions =>
      z i) = p.2)
    (hTerminal : z ∘ (((configuration tower trunc hStar).stage j hj).labels.path p.1).terminalEmbedding ν = σ)
    (term : SelectorMatchingTerm jStar ((((configuration tower trunc hStar).stage j hj).labels.path p.1).terminalAnswerSet ν))
    (ws : SelectorUnitEntryWorkspace) (gen : Code Basis.standard 64)
    (hLayout : DirectSelectorUnitLayout H stride d j recordBase stack stackWords ws)
    (hRoom : CanonicalSelectorTermRoom (targetLength J jStar (d + 1)) jStar stride)
    (hSize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hFit : Fits W (canonicalSelectorSlice H stride (d + 1) 4))
    (hBound : canonicalSelectorSlice H stride (d + 1) 4 ≤ L)
    (hWide : lagrangeWidth j ≤ 2 * W) (hNarrow : 0 < d → lagrangeWidth j ≤ W)
    (hPairSep : 0 < d → DisjointWords (canonicalNonrootRegions H stride d).factors.source
      (2 * lagrangeWidth j) recordBase (lagrangeWidth j))
    (hPrepare : ∀ k, d = k + 1 → ∀ l,
      (stages.prepare k).Preserves ((recursiveSelectorProviderSlots 7 (k + 1)).global l))
    (hProvider : DirectCanonicalSelectorProvider stages prepTime rowTime v κ W L H stride memory)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W) :
    let stage := certifiedStage trunc hStar hj
    let cfg := configuration tower trunc hStar
    let terms := terminalTermFactorEquiv tower term
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    let ready := DirectSelectorUnitReady W L H stride v z recordBase stack stackWords
      tree modBase geom ν.val ws path memory
    let oracleRegs := directStageFactorOracleRegs d
    let regs := directSelectorParentRegs (decodingWeightProviderRegs d).row
    let cost := directParentUnitOracleTime j
      (directSelectorParentCallTime d (directSelectorStageTime n J jStar prepTime rowTime d))
    (∀ a, 8 * (entryStream (pathEntryPlan stage.trace p.1 ν (terms a).val) 0).length ≤ ws.streamWords) →
    (∀ x a, ready x → x.regs (directSelectorUnitMask oracleRegs) = finsetPositionMask (terms a).val →
      let input := x.comap (directSelectorUnitGeneratorBank oracleRegs)
      let stream := entryStream (pathEntryPlan stage.trace p.1 ν (terms a).val) 0
      ∃ y, ExecBounded W L gen input y genTime ∧ DirectSelectorUnitGenerated W L ws stream input y) →
    SelectorLinearFactorUnits W L (directSelectorUnitTime j jStar genTime cost)
      (canonicalSelectorTermRegions H stride (d + 1) jStar index)
      (directSelectorUnitCode gen (directStageFactorOracleCode d (stages.code d)) regs.slots)
      (directSelectorUnitSlots regs.ordinal) (directSelectorUnitMask oracleRegs) (fun a => finsetPositionMask (terms a).val)
      (fun a q => maskedSelectorEntryLinear v.task v.arity_le v.diamond (v.summaries cfg hj)
        (cfg.summaryLayout v.letterCoord) κ p ν σ (terms a).val (Pi.single (v.queryCoord.symm q) 1)) ready := by
  intro stage cfg terms path ready oracleRegs regs cost hStream hGen
  let inv (q : Fin (targetLength J jStar (d + 1))) (a : Data oracleRegs) :=
    a.regs regs.ordinal = q.val ∧ DirectSelectorParentReady W L H stride v z recordBase memory a
  have hStack : canonicalSelectorProviderBase H stride ≤ stack :=
    hLayout.stack_reg.symm ▸ canonical_selector_slice_ge_outer H stride (d + 1) 3
  have hRecordSep : ∀ addr, (directSelectorParentRecordLayout d recordBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords (canonicalSelectorProviderBase H stride) (canonicalSelectorProviderSpan stride d) addr :=
    hLayout.record_oracle
  have hStackSep : ∀ addr, (directSelectorParentRecordLayout d recordBase).UsesWord (lagrangeWidth j) addr →
      OutsideWords stack stackWords addr :=
    hLayout.record_stack
  let regions := canonicalSelectorTermRegions H stride (d + 1) jStar index
  refine direct_recursive_selector_linear_units_of_path v.task v.arity_le v.diamond (v.summaries cfg hj)
    (cfg.summaryLayout v.letterCoord) κ p ν σ z hShared hTerminal v.queryCoord stage.trace_valid
    stage.trace_matches (canonical_leaf_summary_layout tower trunc hStar v hj) tower hStar term
    regions ws gen (directStageFactorOracleCode d (stages.code d)) regs.slots regs.ordinal ready
    inv (hLayout.interpreter_bounds (index := index) hSize hFit hBound) hW hStream ?_ hGen ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact ⟨hx.inputs.stream_reg, hx.stack_reg, hx.stack_fit⟩
  · intro q
    have hOracle := direct_stage_factor_oracle_specBounded (cap := 2 * (jStar + (j - jStar)) ^ 2)
      (W := W) (L := L) (H := H) (stride := stride) (arrayBase := recordBase)
      (stack := stack) (stackWords := stackWords) (memory := memory)
      stages prepTime rowTime v κ q z hWide hNarrow hPairSep hRecordSep hStack hStackSep hPrepare hProvider
    have hLifted := direct_entry_oracle_stage_cast stage.trace.stage_eq hOracle
    have hDec : instAlphabet = (fun a b : v.Alphabet => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    rw [hDec] at hLifted
    simpa only [cost, regs, inv] using hLifted
  · intro x a hx
    exact hx.select _
  · intro x q hx
    exact hx.set_ordinal q.val
  · intro q a b ha hr hm
    exact hLayout.generator_frame ha hr hm
  · intro x y q hx hy hr hs hf _
    exact hx.finish hy.2 hr hs hf
  · intro x a val hx hLow hHigh _
    exact hLayout.store_row (index := index) hRoom hx hLow hHigh
  · intro x y hx hr hm
    exact hLayout.store_descriptors (index := index) hRoom hx hr hm

end DesignPIR.Lib.RTreeTime
