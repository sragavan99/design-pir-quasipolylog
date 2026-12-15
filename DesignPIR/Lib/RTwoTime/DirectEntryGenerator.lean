import DesignPIR.Lib.RAddr.RootWorkspace
import DesignPIR.Lib.SummariesAlt.EntryInterpreter
import DesignPIR.Lib.RAddr.WideRotation
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! The direct entry generator's physical record encoding. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RAddr Summaries SummariesAlt Tables
open EntryGeneratorRegs

open private emitEntryRecord emit_entry_record_exec generator_emit_record_bounded
  finset_position_mask_test_bit from DesignPIR.Lib.SummariesAlt.EntryInterpreter

/-- Query masks occupy slots 2 and 3 in low-word-first order. The other instructions
use the original eight fields. -/
noncomputable def directEntryInstructionWords {top : ℕ} (W : ℕ) :
    EntryInstruction top → Fin 8 → ℕ
  | .query dst u => ![0, dst, entryMask u % 2 ^ W, entryMask u / 2 ^ W, 0, 0, 0, 0]
  | .child dst j point => (EntryInstruction.child (top := top) dst j point).words
  | .horner dst j point selected => (EntryInstruction.horner (top := top) dst j point selected).words
  | .clear dst => (EntryInstruction.clear (top := top) dst).words

/-- The physical words encode the exact semantic instruction list. -/
def DirectEntryStreamAt {r top : ℕ} (W : ℕ) (x : Data r) (pc : ℕ)
    (stream : List (EntryInstruction top)) : Prop :=
  ∀ (i : Fin stream.length) (k : Fin 8),
    x.mem (pc + 8 * i.val + k.val) = directEntryInstructionWords W (stream.get i) k

theorem DirectEntryStreamAt.of_mem_eq {r s W pc top : ℕ} {x : Data r} {y : Data s}
    {stream : List (EntryInstruction top)} (h : DirectEntryStreamAt W x pc stream)
    (hm : y.mem = x.mem) : DirectEntryStreamAt W y pc stream := by
  intro i k
  rw [hm, h i k]

theorem DirectEntryStreamAt.head {r W pc top : ℕ} {x : Data r}
    {ins : EntryInstruction top} {stream : List (EntryInstruction top)}
    (h : DirectEntryStreamAt W x pc (ins :: stream)) (k : Fin 8) :
    x.mem (pc + k.val) = directEntryInstructionWords W ins k := by
  simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, List.get_cons_zero] using h 0 k

theorem DirectEntryStreamAt.tail {r W pc top : ℕ} {x : Data r}
    {ins : EntryInstruction top} {stream : List (EntryInstruction top)}
    (h : DirectEntryStreamAt W x pc (ins :: stream)) :
    DirectEntryStreamAt W x (pc + 8) stream := by
  intro i k
  have hk := h i.succ k
  change x.mem (pc + 8 * (i.val + 1) + k.val) =
    directEntryInstructionWords W (stream.get i) k at hk
  rwa [show pc + 8 * (i.val + 1) + k.val = pc + 8 + 8 * i.val + k.val by omega] at hk

/-- The query's pair of physical words decodes to the full position mask. -/
theorem direct_query_instruction_mask {top : ℕ} (W dst : ℕ)
    (u : Finset (Fin (lagrangeWidth top))) :
    twoWordValue W (directEntryInstructionWords W (.query dst u) 2)
      (directEntryInstructionWords W (.query dst u) 3) = entryMask u :=
  twoWordValue_split W (entryMask u)

/-- Each query mask word fits when the root width is at most twice the physical width. -/
theorem direct_query_instruction_mask_fits {W top dst : ℕ}
    (u : Finset (Fin (lagrangeWidth top))) (hWidth : lagrangeWidth top ≤ 2 * W) :
    Fits W (directEntryInstructionWords W (.query dst u) 2) ∧
      Fits W (directEntryInstructionWords W (.query dst u) 3) := by
  constructor
  · exact Nat.mod_lt _ (Nat.two_pow_pos W)
  · change entryMask u / 2 ^ W < 2 ^ W
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).2
    rw [← pow_add, ← two_mul]
    rw [entry_mask_eq_finset_position_mask]
    exact (finsetPositionMask_fits u).trans_le (Nat.pow_le_pow_right two_pos hWidth)

/-- Queries that already fit a word keep their original physical encoding. -/
theorem direct_entry_instruction_words_of_fit {W top : ℕ} (ins : EntryInstruction top)
    (h : ∀ dst u, ins = .query dst u → Fits W (entryMask u)) :
    directEntryInstructionWords W ins = ins.words := by
  cases ins with
  | query dst u =>
    have hu := h dst u rfl
    funext k
    fin_cases k <;>
      simp [directEntryInstructionWords, EntryInstruction.words, Nat.mod_eq_of_lt hu,
        Nat.div_eq_of_lt hu]
  | child | horner | clear => rfl

/-- Every query position in a legacy stream stored in bounded data is strictly below the
physical word width. -/
theorem entry_stream_query_position_lt {r W top pc : ℕ} {x : Data r}
    {stream : List (EntryInstruction top)} (h : EntryStreamAt x pc stream) (hx : x.Bounded W)
    (i : Fin stream.length) {dst : ℕ} {u : Finset (Fin (lagrangeWidth top))}
    (hi : stream.get i = .query dst u) {pos : Fin (lagrangeWidth top)} (hp : pos ∈ u) :
    pos.val < W := by
  have hf := hx.2 (pc + 8 * i.val + 2)
  change Fits W (x.mem (pc + 8 * i.val + (2 : Fin 8).val)) at hf
  rw [h i 2, hi] at hf
  change Fits W (entryMask u) at hf
  rw [entry_mask_eq_finset_position_mask] at hf
  by_contra! hPos
  have hBit : (finsetPositionMask u).testBit pos.val = true := by
    simp [finset_position_mask_test_bit, hp]
  rw [Nat.testBit_eq_false_of_lt (hf.trans_le (Nat.pow_le_pow_right two_pos hPos))] at hBit
  contradiction

/-- The physical eight-word writer is shared by narrow and widened records. -/
def directEntryRecordCode : Code Basis.standard 50 := emitEntryRecord

/-- Store the fields of one exact direct instruction, and advance the output cursor by
eight words within the frontier. -/
theorem direct_entry_record_execBounded {W L top : ℕ} {x : Data 50}
    (ins : EntryInstruction top) (hone : x.regs one = 1)
    (hfit : Fits W (x.regs streamNext + 8)) (hBelow : x.regs streamNext + 8 ≤ L)
    (hFields : (![x.regs tag, x.regs dst, x.regs argA, x.regs argB, x.regs argC,
      x.regs degree, x.regs modulus, x.regs point] : Fin 8 → ℕ) =
        directEntryInstructionWords W ins) :
    ∃ y, ExecBounded W L directEntryRecordCode x y 16 ∧
      y.regs streamNext = x.regs streamNext + 8 ∧
      DirectEntryStreamAt W y (x.regs streamNext) [ins] ∧
      FrameWords x y (x.regs streamNext) 8 ∧
      (∀ i : Fin 50, i ≠ streamNext → y.regs i = x.regs i) := by
  obtain ⟨y, ⟨steps, hSteps, hExec⟩, hyEnd, hyWords, hyFrame, hyRegs⟩ :=
    emit_entry_record_exec hone hfit
  refine ⟨y, ⟨steps, hSteps, generator_emit_record_bounded hExec hone hBelow⟩,
    hyEnd, ?_, hyFrame, hyRegs⟩
  intro i k
  have hi : i = 0 := by
    have hk := i.isLt
    change i.val < 1 at hk
    apply Fin.ext
    change i.val = 0
    omega
  subst i
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, List.get_cons_zero]
  rw [hyWords k, hFields]

open private entry_path_shape_words entryLevelAccessOK entryLevelAccessOK.within
  entryBinAccess entryLevelConstAccess entryLevelCopyAccess entryLevelLoadAccess
  entryLevelSomeTail entryLevelPutTail from DesignPIR.Lib.SummariesAlt.EntryLevels
open private getElem?_flatMap_fixed from DesignPIR.Lib.RAddr.RootWorkspace

private theorem holds_list_get_some {mem : ℕ → ℕ} {base i v : ℕ} {xs : List ℕ}
    (h : Block.HoldsList base xs mem) (hi : xs[i]? = some v) :
    mem (base + i) = v := by
  have hLt : i < xs.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hi
    cases hi
  rw [List.getElem?_eq_getElem hLt, Option.some.injEq] at hi
  exact (h.get i hLt).trans hi

private theorem root_workspace_raw_lowering {row : DecodedNode} {left right : DecodedPath}
    {i : ℕ} {rl : DecodedLowering} (hrow : row.lowerings[i]? = some rl) (k : Fin 5) :
    (DecodedPath.node row left right).workspaceWords[9 + 5 * i + k.val]? = rl.words[k.val]? := by
  have hi : i < row.lowerings.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hrow
    cases hrow
  change (row.words ++ ((left.preorderRows ++ right.preorderRows).flatMap DecodedNode.words))[9 + 5 * i + k.val]? = _
  rw [List.getElem?_append_left (by rw [DecodedNode.length_words]; have := k.isLt; omega)]
  let header := [row.precedingStage, row.pivot, row.leftAnswer, row.rightAnswer, row.finalAnswer,
    row.liftedAnswer, row.basisIndex, row.leftPoint, row.rightPoint]
  change (header ++ row.lowerings.flatMap DecodedLowering.words)[9 + 5 * i + k.val]? = _
  rw [List.getElem?_append_right (show header.length ≤ 9 + 5 * i + k.val by change 9 ≤ _; omega),
    show 9 + 5 * i + k.val - header.length = 5 * i + k.val by change _ - 9 = _; omega]
  exact getElem?_flatMap_fixed DecodedLowering.words 5 (fun _ => rfl) hrow k.val k.isLt

/-- A root lowering's source data, split into its legacy low offsets and the high suffix. -/
structure DirectRootLoweringData (W : ℕ) (x : Data 50) (r : DecodedLowering) : Prop where
  keep : x.regs tag = r.keep.toNat
  currentLow : x.regs argA = r.current % 2 ^ W
  currentHigh : x.regs aux = r.current / 2 ^ W
  subsetLow : x.regs argB = r.subset % 2 ^ W
  subsetHigh : x.regs width = r.subset / 2 ^ W
  point : x.regs point = r.node

/-- Reconstruct both logical masks from the two physical fields of the lowering data. -/
theorem DirectRootLoweringData.masks {W : ℕ} {x : Data 50} {r : DecodedLowering}
    (h : DirectRootLoweringData W x r) :
    twoWordValue W (x.regs argA) (x.regs aux) = r.current ∧
      twoWordValue W (x.regs argB) (x.regs width) = r.subset := by
  rw [h.currentLow, h.currentHigh, h.subsetLow, h.subsetHigh, twoWordValue_split, twoWordValue_split]
  exact ⟨rfl, rfl⟩

private abbrev directRootSuffix : Fin 50 := 43

/-- Read the lowering selected by `counter`. Register 43 holds the high-suffix base.
The values in `argA,aux` and `argB,width` are the current and subset masks. -/
def directRootLoweringReadCode : Code Basis.standard 50 := ram[
    addr ← counter * five; addr ← node + addr; tmp ← #9; addr ← addr + tmp;
    tag ← *addr; addr ← addr + one; argA ← *addr; addr ← addr + two; argB ← *addr;
    addr ← addr + one; point ← *addr;
    tmp ← #3; addr ← counter * tmp; addr ← directRootSuffix + addr; addr ← addr + two; aux ← *addr;
    addr ← addr + two; width ← *addr
  ]

/-- Read one exact root lowering from the wide preorder source without departing from
either the original root row or its high-word suffix. -/
theorem direct_root_lowering_read_execBounded {W L tree bottom depth i : ℕ}
    (x : Data 50) {row : DecodedNode} {left right : DecodedPath} {r : DecodedLowering}
    (hRow : row.lowerings[i]? = some r)
    (hGeometry : GeometryWorkspace bottom (depth + 1) (.node row left right))
    (hSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) x.mem)
    (hAddr : x.regs node = tree) (hIndex : x.regs counter = i)
    (hSuffix : x.regs 43 = rootMaskSuffixBase tree bottom (depth + 1))
    (hc : EntryLevelConstants x)
    (hKeep : Fits W r.keep.toNat) (hPoint : Fits W r.node)
    (hFit : Fits W (tree + nodeWorkspaceWords bottom (depth + 1) +
      rootMaskSuffixSize bottom (depth + 1)))
    (hBelow : tree + nodeWorkspaceWords bottom (depth + 1) +
      rootMaskSuffixSize bottom (depth + 1) ≤ L) :
    ∃ y, ExecBounded W L directRootLoweringReadCode x y 18 ∧
      DirectRootLoweringData W y r ∧ y.mem = x.mem := by
  let suffix := rootMaskSuffixBase tree bottom (depth + 1)
  let wide := (DecodedPath.node row left right)
  have hLen := hGeometry.length_words
  change wide.workspaceWords.length = nodeWorkspaceWords bottom (depth + 1) at hLen
  have hLow (k : Fin 5) : x.mem (tree + (9 + 5 * i + k.val)) =
      ((![r.keep.toNat, r.current, r.next, r.subset, r.node] : Fin 5 → ℕ) k) % 2 ^ W := by
    apply holds_list_get_some hSource
    apply wideRootWorkspaceWords_low
    rw [root_workspace_raw_lowering hRow k]
    fin_cases k <;> rfl
  have hHigh (k : Fin 3) : x.mem (suffix + rootLoweringHighOffset i k) =
      (![r.current / 2 ^ W, r.next / 2 ^ W, r.subset / 2 ^ W] : Fin 3 → ℕ) k := by
    have hh := wideRootWorkspaceWords_high (W := W) (path := wide) (rootLoweringHighOffset i k)
    rw [rootMaskSuffixWords_lowering hRow k, hLen] at hh
    simpa only [suffix, rootMaskSuffixBase, Nat.add_assoc] using holds_list_get_some hSource hh
  have hi : i < row.lowerings.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hRow
    cases hRow
  have hCount : row.lowerings.length = bottom + depth := hGeometry.2.1
  let lo := tree + i * 5 + 9
  let hiBase := suffix + i * 3 + 2
  have hAll : tree + nodeWorkspaceWords bottom (depth + 1) +
      rootMaskSuffixSize bottom (depth + 1) ≤ L := hBelow
  have hLowEnd : lo + 4 < tree + nodeWorkspaceWords bottom (depth + 1) := by
    dsimp only [lo]
    rw [nodeWorkspaceWords]
    omega
  have hHighEnd : hiBase + 2 < tree + nodeWorkspaceWords bottom (depth + 1) +
      rootMaskSuffixSize bottom (depth + 1) := by
    dsimp only [hiBase, suffix, rootMaskSuffixBase, rootMaskSuffixSize]
    omega
  have h5i : Fits W (i * 5) := hFit.of_le (by dsimp only [lo] at hLowEnd; omega)
  have hLoStart : Fits W (tree + i * 5) := hFit.of_le (by dsimp only [lo] at hLowEnd; omega)
  have h9 : Fits W 9 := hFit.of_le (by dsimp only [lo] at hLowEnd; omega)
  have h3 : Fits W 3 := h9.of_le (by decide)
  have hLo (k : ℕ) (hk : k ≤ 4) : Fits W (lo + k) := hFit.of_le (by omega)
  have h3i : Fits W (i * 3) := hFit.of_le (by dsimp only [hiBase] at hHighEnd; omega)
  have hHiStart : Fits W (suffix + i * 3) := hFit.of_le (by dsimp only [hiBase] at hHighEnd; omega)
  have hHi (k : ℕ) (hk : k ≤ 2) : Fits W (hiBase + k) := hFit.of_le (by omega)
  have hk : x.mem lo = r.keep.toNat := by
    have h := hLow 0
    change x.mem (tree + (9 + 5 * i + 0)) = r.keep.toNat % 2 ^ W at h
    rwa [show tree + (9 + 5 * i + 0) = lo by dsimp [lo]; omega, Nat.mod_eq_of_lt hKeep] at h
  have ha : x.mem (lo + 1) = r.current % 2 ^ W := by
    have h := hLow 1
    change x.mem (tree + (9 + 5 * i + 1)) = r.current % 2 ^ W at h
    rwa [show tree + (9 + 5 * i + 1) = lo + 1 by dsimp [lo]; omega] at h
  have hb : x.mem (lo + 3) = r.subset % 2 ^ W := by
    have h := hLow 3
    change x.mem (tree + (9 + 5 * i + 3)) = r.subset % 2 ^ W at h
    rwa [show tree + (9 + 5 * i + 3) = lo + 3 by dsimp [lo]; omega] at h
  have hp : x.mem (lo + 4) = r.node := by
    have h := hLow 4
    change x.mem (tree + (9 + 5 * i + 4)) = r.node % 2 ^ W at h
    rwa [show tree + (9 + 5 * i + 4) = lo + 4 by dsimp [lo]; omega, Nat.mod_eq_of_lt hPoint] at h
  have haHi : x.mem hiBase = r.current / 2 ^ W := by
    have h := hHigh 0
    change x.mem (suffix + (2 + 3 * i + 0)) = r.current / 2 ^ W at h
    rwa [show suffix + (2 + 3 * i + 0) = hiBase by dsimp [hiBase]; omega] at h
  have hbHi : x.mem (hiBase + 2) = r.subset / 2 ^ W := by
    have h := hHigh 2
    change x.mem (suffix + (2 + 3 * i + 2)) = r.subset / 2 ^ W at h
    rwa [show suffix + (2 + 3 * i + 2) = hiBase + 2 by dsimp [hiBase]; omega] at h
  have hLo0 := hLo 0 (by decide)
  have hLo1 := hLo 1 (by decide)
  have hLo3 := hLo 3 (by decide)
  have hLo4 := hLo 4 le_rfl
  have hHi0 := hHi 0 (by decide)
  have hHi2 := hHi 2 le_rfl
  have hloEq : tree + i * 5 + 9 = lo := rfl
  have hhiEq : suffix + i * 3 + 2 = hiBase := rfl
  have hSuffix' : x.regs directRootSuffix = suffix := hSuffix
  have hLo31 : lo + 1 + 2 = lo + 3 := by omega
  have hLo41 : lo + 3 + 1 = lo + 4 := by omega
  have hLo0' : Fits W lo := by simpa only [Nat.add_zero] using hLo0
  have hHi0' : Fits W hiBase := by simpa only [Nat.add_zero] using hHi0
  let y₁ := ((x.set tmp 3).set addr (hiBase + 2)).set tag r.keep.toNat
  let y₂ := ((y₁.set argA (r.current % 2 ^ W)).set argB (r.subset % 2 ^ W)).set point r.node
  let y := (y₂.set aux (r.current / 2 ^ W)).set width (r.subset / 2 ^ W)
  refine ⟨y, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  apply entryLevelAccessOK.within
  · unfold directRootLoweringReadCode
    wram_exec [hc.hOne, hc.hTwo, hc.hFive, hAddr, hIndex, hSuffix', h5i, hLoStart, h9,
      hloEq, hLo0', hLo1, hLo3, hLo4, hk, ha, hb, hp, h3, h3i, hHiStart, hhiEq, hHi0', hHi2, haHi,
      hbHi, hLo31, hLo41]
    ext j
    · fin_cases j <;> rfl
    · rfl
  · unfold directRootLoweringReadCode
    wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
      entryLevelLoadAccess, entryLevelSomeTail, imp_true_iff, Op.eval_const, Op.eval_load,
      Op.eval_bin, BinOp.eval, entryLevelPutTail, Data.put_of_fits,
      hc.hOne, hc.hTwo, hc.hFive, hAddr, hIndex, hSuffix', h5i, hLoStart, h9,
      hloEq, hLo0', hLo1, hLo3, hLo4, hk, ha, hb, hp, h3, h3i, hHiStart, hhiEq, hHi0', hHi2, haHi,
      hbHi, hLo31, hLo41]
    omega

/-- A child retains its original preorder address in a wide root workspace. -/
def directEntryChildBase (tree bottom depth : ℕ) (right : Bool) : ℕ :=
  tree + (9 + 5 * (bottom + depth)) + if right then nodeWorkspaceWords bottom depth else 0

/-- All words in either fitting child remain equal to the legacy representation. -/
theorem direct_entry_child_workspace {W tree bottom depth : ℕ}
    {row : DecodedNode} {left right : DecodedPath} {mem : ℕ → ℕ}
    (side : Bool) (hShape : EntryPathShape bottom (depth + 1) (.node row left right))
    (hSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) mem)
    (hFits : ∀ v ∈ (if side then right else left).workspaceWords, Fits W v) :
    Block.HoldsList (directEntryChildBase tree bottom depth side)
      (if side then right else left).workspaceWords mem := by
  obtain ⟨hCount, _, hLeft, _⟩ := hShape
  have hRowLen : row.words.length = 9 + 5 * (bottom + depth) := by
    rw [DecodedNode.length_words, hCount]
  have hLeftLen := entry_path_shape_words hLeft
  have hList : (DecodedPath.node row left right).workspaceWords =
      row.words ++ (left.workspaceWords ++ right.workspaceWords) := by
    simp [DecodedPath.workspaceWords, DecodedPath.preorderRows, List.flatMap_append]
  rw [wideRootWorkspaceWords, hList, List.map_append, List.map_append] at hSource
  have hChildren := (Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp hSource).1).2
  rw [List.length_map, hRowLen] at hChildren
  obtain ⟨hLeftMap, hRightMap⟩ := Block.holdsList_append_iff.mp hChildren
  rw [List.length_map, hLeftLen] at hRightMap
  have hMap :
      (if side then right else left).workspaceWords.map (· % 2 ^ W) =
        (if side then right else left).workspaceWords := by
    conv_rhs => rw [← List.map_id (if side then right else left).workspaceWords]
    apply List.map_congr_left
    intro v hv
    exact Nat.mod_eq_of_lt (hFits v hv)
  cases side with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hMap ⊢
    rw [hMap] at hLeftMap
    simpa [directEntryChildBase] using hLeftMap
  | true =>
    simp only [ite_true] at hMap ⊢
    rw [hMap] at hRightMap
    simpa [directEntryChildBase] using hRightMap

/-- Run the existing child descriptor generator directly on the original preorder
offsets of an accepted wide workspace. Register 4 is supplied with the selected child
address, register 2 with its terminal ordinal, and register 1 with its stage. -/
theorem direct_entry_child_levels_execBounded {W L tree bottom depth modBase dest : ℕ}
    (x : Data 50) {row : DecodedNode} {left right : DecodedPath}
    (ν : Fin (2 ^ (depth + 1))) (hShape : EntryPathShape bottom (depth + 1) (.node row left right))
    (hSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) x.mem)
    (hNum : EntryLevelsFit W (bottom + depth)) (hc : EntryLevelConstants x)
    (hb : x.regs 0 = bottom) (ht : x.regs 1 = bottom + depth)
    (hModBase : x.regs 5 = modBase) (hLevel : x.regs 6 = dest)
    (hMod : EntryModuliAt modBase (bottom + depth) x.mem)
    (hModFit : Fits W (modBase + bottom + depth))
    (hDescFit : Fits W (dest + 6 * entryLevelCount bottom depth))
    (hTreeFit : Fits W (tree + nodeWorkspaceWords bottom (depth + 1)))
    (hModBelow : modBase + bottom + depth + 1 ≤ L)
    (hDescBelow : dest + 6 * entryLevelCount bottom depth ≤ L)
    (hTreeBelow : tree + nodeWorkspaceWords bottom (depth + 1) ≤ L)
    (hSepTree : DisjointWords dest (6 * entryLevelCount bottom depth) tree
      (nodeWorkspaceWords bottom (depth + 1)))
    (hSepMod : DisjointWords dest (6 * entryLevelCount bottom depth) modBase
      (bottom + depth + 1)) :
    let branch := splitTerminalIndex depth ν
    let child := if branch.1 then right else left
    let childBase := directEntryChildBase tree bottom depth branch.1
    x.regs 2 = branch.2.val → x.regs 4 = childBase →
    (∀ v ∈ child.workspaceWords, Fits W v) →
    ∃ y, ExecBounded W L entryLevelsCode x y (entryLevelsCost bottom depth) ∧
      y.regs 10 = dest + 6 * entryLevelCount bottom depth ∧ y.regs 12 = dest ∧
      Block.HoldsList dest ((entryBranchLevels bottom depth child branch.2).flatMap EntryLevel.words) y.mem ∧
      FrameWords x y dest (6 * entryLevelCount bottom depth) ∧
      (∀ i : Fin 50, i.val < 10 ∨ (27 ≤ i.val ∧ i.val ≤ 34) → y.regs i = x.regs i) := by
  intro branch child childBase hν hAddr hFits
  have hChild := direct_entry_child_workspace branch.1 hShape hSource hFits
  obtain ⟨_, _, hLeft, hRight⟩ := hShape
  have hcShape : EntryPathShape bottom depth child := by
    dsimp only [child]
    split <;> assumption
  have hStart : tree ≤ childBase := by unfold childBase directEntryChildBase; omega
  have hEnd : childBase + nodeWorkspaceWords bottom depth ≤
      tree + nodeWorkspaceWords bottom (depth + 1) := by
    unfold childBase directEntryChildBase
    rw [nodeWorkspaceWords]
    split <;> omega
  have hSep : DisjointWords dest (6 * entryLevelCount bottom depth) childBase
      (nodeWorkspaceWords bottom depth) := by
    unfold DisjointWords at hSepTree ⊢
    omega
  exact entry_levels_code_execBounded x child branch.2 hcShape hNum hc hb ht hν hAddr hModBase
    hLevel hChild hMod hFits (hTreeFit.of_le hEnd) hModFit hDescFit (hEnd.trans hTreeBelow)
    hModBelow hDescBelow hSep hSepMod

/-- A fitted preorder prefix is read in the original format even when the root suffix
is present. -/
theorem direct_entry_fitted_workspace {W tree : ℕ} {path : DecodedPath} {mem : ℕ → ℕ}
    (hSource : Block.HoldsList tree (wideRootWorkspaceWords W path) mem)
    (hFits : ∀ v ∈ path.workspaceWords, Fits W v) :
    Block.HoldsList tree path.workspaceWords mem := by
  rw [wideRootWorkspaceWords] at hSource
  have hPrefix := (Block.holdsList_append_iff.mp hSource).1
  have hm : path.workspaceWords.map (· % 2 ^ W) = path.workspaceWords := by
    conv_rhs => rw [← List.map_id path.workspaceWords]
    exact List.map_congr_left fun v hv => Nat.mod_eq_of_lt (hFits v hv)
  rwa [hm] at hPrefix

/-- When the top-stage width fits a single word, a legacy stream also represents the
direct encoding. -/
theorem direct_entry_stream_of_narrow {r W top pc : ℕ} {x : Data r}
    {stream : List (EntryInstruction top)} (h : EntryStreamAt x pc stream)
    (hWidth : lagrangeWidth top ≤ W) : DirectEntryStreamAt W x pc stream := by
  intro i k
  rw [h i k, direct_entry_instruction_words_of_fit]
  intro dst u _
  rw [entry_mask_eq_finset_position_mask]
  exact (finsetPositionMask_fits u).trans_le (Nat.pow_le_pow_right two_pos hWidth)

/-- The original generation routine occupies the first 50 slots of the direct bank. -/
def directEntryGeneratorNarrowCode : Code Basis.standard 64 :=
  entryGeneratorCode.rename (Fin.castAdd 14)

/-- The direct encoding can reuse the entire legacy generator at widths admitting
the full root mask. -/
theorem direct_entry_generator_narrow_execBounded {W L j jStar tree modBase dest frameAddr streamAddr streamSpace : ℕ}
    {labels : TruncationLabels j jStar} (x : Data 64) (construction : TruncationConstruction labels)
    (hvalid : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar)))
    (hb : x.regs 0 = jStar) (ht : x.regs 1 = jStar + (j - jStar)) (ho : x.regs 2 = ν.val)
    (hm : x.regs 3 = entryMask u)
    (hTree : x.regs 4 = tree) (hMod : x.regs 5 = modBase)
    (hLevel : x.regs 6 = dest) (hFrame : x.regs 7 = frameAddr) (hStream : x.regs 8 = streamAddr)
    (hnum : EntryLevelsFit W (jStar + (j - jStar)))
    (hWidth : lagrangeWidth (jStar + (j - jStar)) < W)
    (hDegree : stageFieldDegree (jStar + (j - jStar)) ≤ W)
    (hSource : Block.HoldsList tree
      (wideRootWorkspaceWords W (decodedPathOfTrace (j - jStar) (construction.label η).val)) x.mem)
    (hmod : EntryModuliAt modBase (jStar + (j - jStar)) x.mem)
    (htf : Fits W (tree + nodeWorkspaceWords jStar (j - jStar)))
    (hmf : Fits W (modBase + jStar + (j - jStar)))
    (hdf : Fits W (dest + 6 * entryLevelCount jStar (j - jStar)))
    (hff : Fits W (frameAddr + 6 * (entryLevelCount jStar (j - jStar) + 1)))
    (hsf : Fits W (streamAddr + streamSpace))
    (hsepT : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) tree (nodeWorkspaceWords jStar (j - jStar)))
    (hsepM : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) modBase (jStar + (j - jStar) + 1))
    (hsepDF : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)))
    (hsepDS : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) streamAddr streamSpace)
    (hsepFS : DisjointWords frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)) streamAddr streamSpace)
    (hTreeBound : tree + nodeWorkspaceWords jStar (j - jStar) ≤ L)
    (hModBound : modBase + jStar + (j - jStar) + 1 ≤ L)
    (hDescBound : dest + 6 * entryLevelCount jStar (j - jStar) ≤ L)
    (hFrameBound : frameAddr + 6 * (entryLevelCount jStar (j - jStar) + 1) ≤ L)
    (hStreamBound : streamAddr + streamSpace ≤ L)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ streamSpace) :
    ∃ y, ExecBounded W L directEntryGeneratorNarrowCode x y (entryGeneratorCost jStar (j - jStar)) ∧
      y.regs 9 = streamAddr + 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ∧
      DirectEntryStreamAt W y streamAddr (entryStream (pathEntryPlan construction η ν u) 0) ∧
      (∀ p, OutsideWords dest (6 * entryLevelCount jStar (j - jStar)) p →
        OutsideWords frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)) p →
        OutsideWords streamAddr streamSpace p → y.mem p = x.mem p) := by
  have hFits := entry_decoded_path_words_fit (j - jStar) (construction.label η).val hWidth.le hDegree
  have hPath := direct_entry_fitted_workspace hSource hFits
  obtain ⟨y, hy, ⟨hyEnd, hyStream, hyFrame⟩, _⟩ := TreeMain.execBounded_rename_post
    (x := x) (Fin.castAdd_injective 50 14)
    (entry_generator_code_execBounded (x.comap (Fin.castAdd 14)) construction hvalid η ν u
      hb ht ho hm hTree hMod hLevel hFrame hStream hnum hWidth hPath hmod hFits
      htf hmf hdf hff hsf hsepT hsepM hsepDF hsepDS hsepFS
      hTreeBound hModBound hDescBound hFrameBound hStreamBound hSpace)
  exact ⟨y, hy, hyEnd, (direct_entry_stream_of_narrow hyStream hWidth.le).of_mem_eq rfl, hyFrame⟩

open private readEntryFrame writeEntryFrame readEntryLevel entryHighestBit
  from DesignPIR.Lib.SummariesAlt.EntryInterpreter

abbrev directReg (r : Fin 50) : Fin 64 := r.castAdd 14

/-- Register holding the end of the narrow child-level descriptors. -/
abbrev directEntryChildEndReg : Fin 64 := 55

abbrev maskHigh : Fin 64 := 50
abbrev pendingHigh : Fin 64 := 51
abbrev argAHigh : Fin 64 := 52
abbrev argBHigh : Fin 64 := 53
abbrev rotateInputLow : Fin 64 := 43
abbrev rotateInputHigh : Fin 64 := 44

private def directReadWords (cursor : Fin 64) : List (Fin 64) → Code Basis.standard 64
  | [] => .op (.copy cursor cursor)
  | reg :: rest => .seq (.op (.load reg cursor)) <|
      .seq (.op (.bin .add cursor cursor (directReg one))) (directReadWords cursor rest)

private def directWriteWords (cursor : Fin 64) : List (Fin 64) → Code Basis.standard 64
  | [] => .op (.copy cursor cursor)
  | reg :: rest => .seq (.op (.store cursor reg)) <|
      .seq (.op (.bin .add cursor cursor (directReg one))) (directWriteWords cursor rest)

private theorem direct_read_words_exec {W L : ℕ} {x : Data 64} {cursor : Fin 64}
    (regs : List (Fin 64)) (hnodup : regs.Nodup) (hc : cursor ≠ directReg one)
    (hskip : ∀ i ∈ regs, i ≠ cursor ∧ i ≠ directReg one) (hone : x.regs (directReg one) = 1)
    (hfit : Fits W (x.regs cursor + regs.length)) (hbelow : x.regs cursor + regs.length ≤ L) :
    ∃ y, ExecBounded W L (directReadWords cursor regs) x y (2 * regs.length + 1) ∧
      y.mem = x.mem ∧ y.regs cursor = x.regs cursor + regs.length ∧
      (∀ i (hi : i < regs.length), y.regs regs[i] = x.mem (x.regs cursor + i)) ∧
      (∀ i, i ≠ cursor → i ∉ regs → y.regs i = x.regs i) := by
  induction regs generalizing x with
  | nil =>
    have h : x.set cursor (x.regs cursor) = x := by
      ext i
      · by_cases hi : i = cursor
        · subst i; exact Data.set_regs_self _ _ _
        · exact Data.set_regs_of_ne hi _
      · rfl
    refine ⟨x, ?_, rfl, by simp, by simp, fun _ _ _ => rfl⟩
    simpa only [directReadWords, List.length_nil, Nat.mul_zero, Nat.zero_add, h] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := cursor) (s := cursor))
  | cons reg rest ih =>
    have hreg := hskip reg List.mem_cons_self
    have hnod := List.nodup_cons.mp hnodup
    let a := x.set reg (x.mem (x.regs cursor))
    let b := a.set cursor (x.regs cursor + 1)
    have ha : ExecBounded (B := Basis.standard) W L (.op (.load reg cursor)) x a 1 :=
      ExecBounded.load (by simp only [List.length_cons] at hbelow; omega)
    have hb : ExecBounded W L (.op (.bin .add cursor cursor (directReg one))) a b 1 := by
      simpa only [b, a, BinOp.eval, Data.set_regs_of_ne hreg.1.symm,
        Data.set_regs_of_ne hreg.2.symm, hone] using
        (ExecBounded.bin (x := a) (f := .add) (d := cursor) (i := cursor) (j := directReg one)
          (by simp only [a, BinOp.eval, Data.set_regs_of_ne hreg.1.symm,
            Data.set_regs_of_ne hreg.2.symm, hone]; exact hfit.of_le (by simp)))
    have hbC : b.regs cursor = x.regs cursor + 1 := by simp only [b, Data.set_regs_self]
    have hbOne : b.regs (directReg one) = 1 := by
      simp only [b, Data.set_regs_of_ne hc.symm, a, Data.set_regs_of_ne hreg.2.symm, hone]
    have hEnd : b.regs cursor + rest.length = x.regs cursor + (reg :: rest).length := by
      rw [hbC, List.length_cons]
      omega
    obtain ⟨y, hy, hm, hcursor, hread, hkeep⟩ := ih hnod.2
      (fun i hi => hskip i (List.mem_cons_of_mem _ hi)) hbOne
      (hEnd.symm ▸ hfit) (hEnd.symm ▸ hbelow)
    refine ⟨y, (ha.seq (hb.seq hy)).mono ?_, hm, hcursor.trans hEnd, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, hkeep reg hreg.1 hnod.1, b,
          Data.set_regs_of_ne hreg.1, a, Data.set_regs_self, Nat.add_zero]
      | succ i =>
        have hi' : i < rest.length := by simpa using hi
        rw [List.getElem_cons_succ, hread i hi', hbC]
        change x.mem (x.regs cursor + 1 + i) = x.mem (x.regs cursor + (i + 1))
        rw [show x.regs cursor + 1 + i = x.regs cursor + (i + 1) by omega]
    · intro i hi hj
      have hmem := (show i ≠ reg ∧ i ∉ rest by simpa only [List.mem_cons, not_or] using hj)
      simp only [hkeep i hi hmem.2, b, Data.set_regs_of_ne hi, a, Data.set_regs_of_ne hmem.1]

private theorem direct_write_words_exec {W L : ℕ} {x : Data 64} {cursor : Fin 64}
    (regs : List (Fin 64)) (hc : cursor ≠ directReg one) (hskip : cursor ∉ regs)
    (hone : x.regs (directReg one) = 1)
    (hfit : Fits W (x.regs cursor + regs.length)) (hbelow : x.regs cursor + regs.length ≤ L) :
    ∃ y, ExecBounded W L (directWriteWords cursor regs) x y (2 * regs.length + 1) ∧
      y.regs cursor = x.regs cursor + regs.length ∧
      (∀ i (hi : i < regs.length), y.mem (x.regs cursor + i) = x.regs regs[i]) ∧
      FrameWords x y (x.regs cursor) regs.length ∧
      (∀ i, i ≠ cursor → y.regs i = x.regs i) := by
  induction regs generalizing x with
  | nil =>
    have h : x.set cursor (x.regs cursor) = x := by
      ext i
      · by_cases hi : i = cursor
        · subst i; exact Data.set_regs_self _ _ _
        · exact Data.set_regs_of_ne hi _
      · rfl
    refine ⟨x, ?_, by simp, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
    simpa only [directWriteWords, List.length_nil, Nat.mul_zero, Nat.zero_add, h] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := cursor) (s := cursor))
  | cons reg rest ih =>
    obtain ⟨hne, hrest⟩ := (show cursor ≠ reg ∧ cursor ∉ rest by simpa only [List.mem_cons, not_or] using hskip)
    let a := x.write (x.regs cursor) (x.regs reg)
    let b := a.set cursor (x.regs cursor + 1)
    have ha : ExecBounded (B := Basis.standard) W L (.op (.store cursor reg)) x a 1 :=
      ExecBounded.store (by simp only [List.length_cons] at hbelow; omega)
    have hb : ExecBounded W L (.op (.bin .add cursor cursor (directReg one))) a b 1 := by
      simpa only [b, a, BinOp.eval, Data.write_regs, hone] using
        (ExecBounded.bin (x := a) (f := .add) (d := cursor) (i := cursor) (j := directReg one)
          (by simp only [a, BinOp.eval, Data.write_regs, hone]; exact hfit.of_le (by simp)))
    have hbC : b.regs cursor = x.regs cursor + 1 := by simp only [b, Data.set_regs_self]
    have hbKeep (i : Fin 64) (hi : i ≠ cursor) : b.regs i = x.regs i := by
      simp only [b, Data.set_regs_of_ne hi, a, Data.write_regs]
    have hEnd : b.regs cursor + rest.length = x.regs cursor + (reg :: rest).length := by
      rw [hbC, List.length_cons]
      omega
    obtain ⟨y, hy, hcursor, hw, hframe, hkeep⟩ := ih hrest ((hbKeep _ hc.symm).trans hone)
      (hEnd.symm ▸ hfit) (hEnd.symm ▸ hbelow)
    refine ⟨y, (ha.seq (hb.seq hy)).mono ?_, hcursor.trans hEnd, ?_, ?_,
      fun i hi => (hkeep i hi).trans (hbKeep i hi)⟩
    · simp only [List.length_cons]; omega
    · intro i hi
      cases i with
      | zero =>
        rw [List.getElem_cons_zero, Nat.add_zero,
          hframe _ (Or.inl (by rw [hbC]; omega))]
        change a.mem (x.regs cursor) = x.regs reg
        exact Data.write_mem_self _ _ _
      | succ i =>
        have hi' : i < rest.length := by simpa using hi
        have he : x.regs cursor + (i + 1) = b.regs cursor + i := by rw [hbC]; omega
        rw [List.getElem_cons_succ, he, hw i hi', hbKeep _]
        exact fun hj => hrest (hj ▸ List.getElem_mem hi')
    · intro p hp
      have hp' : OutsideWords (b.regs cursor) rest.length p := by
        rcases hp with hl | hu
        · exact Or.inl (by rw [hbC]; omega)
        · exact Or.inr (hEnd.symm ▸ hu)
      have hne' : p ≠ x.regs cursor := by
        rcases hp with hl | hu <;> simp only [List.length_cons] at * <;> omega
      exact (hframe p hp').trans (Data.write_mem_of_ne hne' _)

def directFrameRegs : List (Fin 64) :=
  [directReg level, directReg mask, directReg dst, directReg phase, directReg pending,
    directReg selected, maskHigh, pendingHigh]

def directLevelRegs : List (Fin 64) :=
  [directReg tag, directReg argA, directReg argB, directReg degree, directReg modulus, directReg point]

private def directReadAt (base : Fin 64) (regs : List (Fin 64)) : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg addr) base)) (directReadWords (directReg addr) regs)

def directReadFrameCode : Code Basis.standard 64 :=
  directReadAt (directReg frame) directFrameRegs

def directWriteFrameCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg addr) (directReg frame))) (directWriteWords (directReg addr) directFrameRegs)

def directReadLevelCode : Code Basis.standard 64 :=
  .branch (.lt (directReg level) directEntryChildEndReg)
    (.seq (directReadAt (directReg level) directLevelRegs)
      (.seq (.op (.copy argAHigh (directReg zero))) (.op (.copy argBHigh (directReg zero)))))
    (directReadAt (directReg level) (directLevelRegs ++ [argAHigh, argBHigh]))

private theorem direct_read_at_exec {W L : ℕ} {x : Data 64} {base : Fin 64}
    (regs : List (Fin 64)) (hnodup : regs.Nodup)
    (hskip : ∀ i ∈ regs, i ≠ directReg addr ∧ i ≠ directReg one)
    (hone : x.regs (directReg one) = 1)
    (hfit : Fits W (x.regs base + regs.length)) (hbelow : x.regs base + regs.length ≤ L) :
    ∃ y, ExecBounded W L (directReadAt base regs) x y (2 * regs.length + 2) ∧
      y.mem = x.mem ∧ (∀ i (hi : i < regs.length), y.regs regs[i] = x.mem (x.regs base + i)) ∧
      (∀ i, i ≠ directReg addr → i ∉ regs → y.regs i = x.regs i) := by
  let a := x.set (directReg addr) (x.regs base)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy (directReg addr) base)) x a 1 :=
    ExecBounded.copy
  have haOne : a.regs (directReg one) = 1 := hone
  obtain ⟨y, hy, hm, _, hr, hk⟩ := direct_read_words_exec (x := a) regs hnodup
    (by decide) hskip haOne hfit hbelow
  refine ⟨y, (ha.seq hy).mono (by omega), hm, hr, ?_⟩
  exact fun i hi hn => (hk i hi hn).trans (Data.set_regs_of_ne hi _)

def directFrameWords (W : ℕ) (f : EntryGeneratorFrame) : Fin 8 → ℕ :=
  ![f.level, f.mask % 2 ^ W, f.destination, f.phase, f.pending % 2 ^ W, f.selected,
    f.mask / 2 ^ W, f.pending / 2 ^ W]

def directFieldsAt {n : ℕ} (mem : ℕ → ℕ) (base : ℕ) (row : Fin n → ℕ) : Prop :=
  ∀ i, mem (base + i.val) = row i

def directFrameRegisterWords (x : Data 64) : Fin 8 → ℕ :=
  fun i => x.regs (directFrameRegs.get i)

theorem direct_read_frame_exec {W L : ℕ} {x : Data 64} {data : Fin 8 → ℕ}
    (hone : x.regs (directReg one) = 1) (hfit : Fits W (x.regs (directReg frame) + 8))
    (hbelow : x.regs (directReg frame) + 8 ≤ L)
    (hdata : directFieldsAt x.mem (x.regs (directReg frame)) data) :
    ∃ y, ExecBounded W L directReadFrameCode x y 18 ∧ y.mem = x.mem ∧
      directFrameRegisterWords y = data ∧
      (∀ i, i ≠ directReg addr → i ∉ directFrameRegs → y.regs i = x.regs i) := by
  obtain ⟨y, hy, hm, hr, hk⟩ := direct_read_at_exec directFrameRegs (by decide)
    (by decide) hone hfit hbelow
  refine ⟨y, hy, hm, funext ?_, hk⟩
  exact fun i => (hr i i.isLt).trans (hdata i)

theorem direct_write_frame_exec {W L : ℕ} {x : Data 64}
    (hone : x.regs (directReg one) = 1) (hfit : Fits W (x.regs (directReg frame) + 8))
    (hbelow : x.regs (directReg frame) + 8 ≤ L) :
    ∃ y, ExecBounded W L directWriteFrameCode x y 18 ∧
      directFieldsAt y.mem (x.regs (directReg frame)) (directFrameRegisterWords x) ∧
      FrameWords x y (x.regs (directReg frame)) 8 ∧
      (∀ i, i ≠ directReg addr → y.regs i = x.regs i) := by
  let a := x.set (directReg addr) (x.regs (directReg frame))
  have ha : ExecBounded (B := Basis.standard) W L
      (.op (.copy (directReg addr) (directReg frame))) x a 1 := ExecBounded.copy
  have haOne : a.regs (directReg one) = 1 := hone
  obtain ⟨y, hy, _, hr, hf, hk⟩ := direct_write_words_exec (x := a) (cursor := directReg addr) directFrameRegs (by decide)
    (by decide) haOne hfit hbelow
  refine ⟨y, ha.seq hy, ?_, hf, fun i hi => (hk i hi).trans (Data.set_regs_of_ne hi _)⟩
  intro i
  have hmem : directFrameRegs.get i ∈ directFrameRegs := List.getElem_mem i.isLt
  have hne : directFrameRegs.get i ≠ directReg addr := fun he =>
    (by decide : directReg addr ∉ directFrameRegs) (he ▸ hmem)
  exact (hr i i.isLt).trans (Data.set_regs_of_ne hne _)

/-- The physical descriptor for a widened root row. The child rotation width and shift
are represented by the same fields as the masks in a lowering row. -/
def directWideEntryLevelWords (W : ℕ) (row : Fin 6 → ℕ) : Fin 8 → ℕ :=
  ![row 0, row 1 % 2 ^ W, row 2 % 2 ^ W, row 3, row 4, row 5,
    row 1 / 2 ^ W, row 2 / 2 ^ W]

def directLevelRegisterWords (x : Data 64) : Fin 8 → ℕ :=
  fun i => x.regs ((directLevelRegs ++ [argAHigh, argBHigh]).get i)

def DirectLevelAt (W : ℕ) (narrow : Bool) (mem : ℕ → ℕ) (base : ℕ)
    (row : Fin 6 → ℕ) : Prop :=
  if narrow then directFieldsAt mem base row ∧ Fits W (row 1) ∧ Fits W (row 2)
  else directFieldsAt mem base (directWideEntryLevelWords W row)

theorem direct_read_level_exec {W L : ℕ} {x : Data 64} {row : Fin 6 → ℕ}
    (hone : x.regs (directReg one) = 1) (hzero : x.regs (directReg zero) = 0)
    (hfit : Fits W (x.regs (directReg level) +
      (if x.regs (directReg level) < x.regs directEntryChildEndReg then 6 else 8)))
    (hbelow : x.regs (directReg level) +
      (if x.regs (directReg level) < x.regs directEntryChildEndReg then 6 else 8) ≤ L)
    (hdata : DirectLevelAt W (decide (x.regs (directReg level) < x.regs directEntryChildEndReg))
      x.mem (x.regs (directReg level)) row) :
    ∃ y, ExecBounded W L directReadLevelCode x y 20 ∧ y.mem = x.mem ∧
      directLevelRegisterWords y = directWideEntryLevelWords W row ∧
      (∀ i, i ≠ directReg addr → i ∉ (directLevelRegs ++ [argAHigh, argBHigh]) → y.regs i = x.regs i) := by
  by_cases hc : x.regs (directReg level) < x.regs directEntryChildEndReg
  · have hd : directFieldsAt x.mem (x.regs (directReg level)) row ∧
        Fits W (row 1) ∧ Fits W (row 2) := by simpa only [DirectLevelAt, hc, decide_true, ite_true] using hdata
    obtain ⟨a, ha, haM, haR, haK⟩ := direct_read_at_exec (base := directReg level)
      directLevelRegs (by decide) (by decide) hone
      (by change Fits W (x.regs (directReg level) + 6); simpa only [hc, ite_true] using hfit)
      (by change x.regs (directReg level) + 6 ≤ L; simpa only [hc, ite_true] using hbelow)
    have ha0 : a.regs (directReg zero) = 0 := (haK _ (by decide) (by decide)).trans hzero
    let b := a.set argAHigh 0
    have hb : ExecBounded (B := Basis.standard) W L (.op (.copy argAHigh (directReg zero))) a b 1 := by
      simpa only [b, ha0] using (ExecBounded.copy (x := a) (d := argAHigh) (s := directReg zero)
        (B := Basis.standard) (w := W) (L := L))
    have hb0 : b.regs (directReg zero) = 0 := (Data.set_regs_of_ne (by decide) _).trans ha0
    let y := b.set argBHigh 0
    have hy : ExecBounded (B := Basis.standard) W L (.op (.copy argBHigh (directReg zero))) b y 1 := by
      simpa only [y, hb0] using (ExecBounded.copy (x := b) (d := argBHigh) (s := directReg zero)
        (B := Basis.standard) (w := W) (L := L))
    refine ⟨y, (ExecBounded.branch_pos (show (Cond.lt (directReg level) directEntryChildEndReg).Holds x from hc)
      (ha.seq (hb.seq hy))).mono (by decide), haM, funext ?_, ?_⟩
    · have hread (i : Fin 6) : a.regs (directLevelRegs.get i) = row i :=
        (haR i i.isLt).trans (hd.1 i)
      have hread' (i : Fin 6) : y.regs (directLevelRegs.get i) = row i := by
        have hm : directLevelRegs.get i ∈ directLevelRegs := List.getElem_mem i.isLt
        have hA : directLevelRegs.get i ≠ argAHigh := fun he =>
          (by decide : argAHigh ∉ directLevelRegs) (he ▸ hm)
        have hB : directLevelRegs.get i ≠ argBHigh := fun he =>
          (by decide : argBHigh ∉ directLevelRegs) (he ▸ hm)
        exact ((Data.set_regs_of_ne hB _).trans (Data.set_regs_of_ne hA _)).trans (hread i)
      intro i
      fin_cases i
      · exact hread' 0
      · change y.regs (directReg argA) = row 1 % 2 ^ W
        rw [Nat.mod_eq_of_lt hd.2.1]
        exact hread' 1
      · change y.regs (directReg argB) = row 2 % 2 ^ W
        rw [Nat.mod_eq_of_lt hd.2.2]
        exact hread' 2
      · exact hread' 3
      · exact hread' 4
      · exact hread' 5
      · change y.regs argAHigh = row 1 / 2 ^ W
        rw [Nat.div_eq_of_lt hd.2.1]
        exact (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self _ _ _)
      · change y.regs argBHigh = row 2 / 2 ^ W
        rw [Nat.div_eq_of_lt hd.2.2]
        exact Data.set_regs_self _ _ _
    · intro i hi hm
      have h : i ∉ directLevelRegs ∧ i ≠ argAHigh ∧ i ≠ argBHigh := by
        simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] using hm
      exact ((Data.set_regs_of_ne h.2.2 _).trans (Data.set_regs_of_ne h.2.1 _)).trans (haK i hi h.1)
  · have hd : directFieldsAt x.mem (x.regs (directReg level)) (directWideEntryLevelWords W row) := by
      simpa only [DirectLevelAt, hc, decide_false, Bool.false_eq_true, ite_false] using hdata
    obtain ⟨y, hy, hm, hr, hk⟩ := direct_read_at_exec (base := directReg level)
      (directLevelRegs ++ [argAHigh, argBHigh]) (by decide) (by decide) hone
      (by change Fits W (x.regs (directReg level) + 8); simpa only [hc, ite_false] using hfit)
      (by change x.regs (directReg level) + 8 ≤ L; simpa only [hc, ite_false] using hbelow)
    exact ⟨y, ExecBounded.branch_neg hc hy, hm, funext fun i => (hr i i.isLt).trans (hd i), hk⟩

def directAdvanceLevelCode : Code Basis.standard 64 :=
  .branch (.lt (directReg level) directEntryChildEndReg)
    (.op (.bin .add (directReg level) (directReg level) (directReg six)))
    (.op (.bin .add (directReg level) (directReg level) (directReg eight)))

private def directResetFrameCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg phase) (directReg zero))) <|
  .seq (.op (.copy (directReg pending) (directReg zero))) <|
  .seq (.op (.copy pendingHigh (directReg zero))) (.op (.copy (directReg selected) (directReg zero)))

def directPushFrameCode : Code Basis.standard 64 :=
  .seq (.op (.bin .add (directReg frame) (directReg frame) (directReg eight))) <|
  .seq directAdvanceLevelCode (.seq directResetFrameCode directWriteFrameCode)

def directPopFrameCode : Code Basis.standard 64 :=
  .branch (.lt (directReg frameBase) (directReg frame))
    (.op (.bin .sub (directReg frame) (directReg frame) (directReg eight)))
    (.op (.copy (directReg running) (directReg zero)))

def directEmitQueryCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg tag) (directReg zero))) <|
  .seq (.op (.copy (directReg argA) (directReg mask))) <|
  .seq (.op (.copy (directReg argB) maskHigh)) <|
  .seq (.op (.copy (directReg argC) (directReg zero))) <|
  .seq (.op (.copy (directReg degree) (directReg zero))) <|
  .seq (.op (.copy (directReg modulus) (directReg zero))) <|
  .seq (.op (.copy (directReg point) (directReg zero))) <|
  .seq (directEntryRecordCode.rename directReg) directPopFrameCode

def directRotateBank : Fin 15 → Fin 64 :=
  ![13, 50, 43, 44, 19, 20, 54, 45, 46, 47, 48, 49, 58, 59, 60]

def directEnterChildCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg phase) (directReg one))) <|
  .seq directWriteFrameCode <|
  .seq (.op (.copy rotateInputLow (directReg mask))) <|
  .seq (.op (.copy rotateInputHigh maskHigh)) <|
  .seq (rotateTwoWordMaskCode.rename directRotateBank) directPushFrameCode

def directFinishChildCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg tag) (directReg one))) <|
  .seq (.op (.copy (directReg argA) (directReg dst))) <|
  .seq (.op (.bin .add (directReg argB) (directReg degree) (directReg four))) <|
  .seq (.op (.copy (directReg argC) (directReg zero))) <|
  .seq (directEntryRecordCode.rename directReg) directPopFrameCode

def directHighestBitBank (high : Bool) (i : Fin 50) : Fin 64 :=
  if high && i == pending then pendingHigh else directReg i

def directEnterTermCode (high : Bool) : Code Basis.standard 64 :=
  let bits := if high then pendingHigh else directReg pending
  let subset := if high then argBHigh else directReg argB
  let query := if high then maskHigh else directReg mask
  .seq (entryHighestBit.rename (directHighestBitBank high)) <|
  .seq (.op (.bin .and (directReg selected) subset (directReg argC))) <|
  .seq (.op (.bin .div (directReg selected) (directReg selected) (directReg argC))) <|
  .seq (.op (.bin .xor bits bits (directReg argC))) <|
  .seq (.op (.const (directReg phase) 3)) <|
  .seq directWriteFrameCode <|
  .seq (.op (.bin .or query query (directReg argC))) <|
  .seq (.op (.bin .add (directReg dst) (directReg dst) (directReg two))) directPushFrameCode

def directEmitAndResumeCode : Code Basis.standard 64 :=
  .seq (directEntryRecordCode.rename directReg) <|
  .seq (.op (.copy (directReg phase) (directReg two))) directWriteFrameCode

def directEnterLowerCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg pending) (directReg argA))) <|
  .seq (.op (.copy pendingHigh argAHigh)) <|
  .seq (.op (.copy (directReg phase) (directReg one))) <|
  .seq directWriteFrameCode <|
  .seq (.op (.bin .add (directReg dst) (directReg dst) (directReg one))) directPushFrameCode

def directFinishBaseCode : Code Basis.standard 64 :=
  .seq (.op (.const (directReg tag) 3)) <|
  .seq (.op (.copy (directReg argA) (directReg zero))) <|
  .seq (.op (.copy (directReg argB) (directReg zero))) <|
  .seq (.op (.copy (directReg argC) (directReg zero))) <|
  .seq (.op (.copy (directReg degree) (directReg zero))) <|
  .seq (.op (.copy (directReg modulus) (directReg zero))) <|
  .seq (.op (.copy (directReg point) (directReg zero))) directEmitAndResumeCode

def directFinishTermCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg tag) (directReg two))) <|
  .seq (.op (.bin .add (directReg argA) (directReg dst) (directReg two))) <|
  .seq (.op (.copy (directReg argB) (directReg selected))) <|
  .seq (.op (.bin .add (directReg argC) (directReg dst) (directReg one))) directEmitAndResumeCode

def directGenerateLowerCode : Code Basis.standard 64 :=
  .branch (.eq (directReg phase) (directReg zero)) directEnterLowerCode <|
  .branch (.eq (directReg phase) (directReg one)) directFinishBaseCode <|
  .branch (.eq (directReg phase) (directReg two))
    (.branch (.lt (directReg zero) pendingHigh) (directEnterTermCode true)
      (.branch (.lt (directReg zero) (directReg pending)) (directEnterTermCode false) directPopFrameCode))
    directFinishTermCode

/-- One depth-first traversal step on the mixed descriptor block. Narrow descriptors have
six words. Root descriptors and traversal frames carry their two high words in slots 6 and 7. -/
def directEntryTraversalStepCode : Code Basis.standard 64 :=
  .seq directReadFrameCode <|
  .branch (.lt (directReg level) (directReg levelEnd))
    (.seq directReadLevelCode <|
      .branch (.eq (directReg tag) (directReg zero))
        (.seq directAdvanceLevelCode directWriteFrameCode) <|
      .branch (.eq (directReg tag) (directReg one))
        (.branch (.eq (directReg phase) (directReg zero)) directEnterChildCode directFinishChildCode)
        directGenerateLowerCode)
    directEmitQueryCode

def directEntryTraversalInitCode : Code Basis.standard 64 :=
  .seq (.op (.copy (directReg streamNext) (directReg streamBase))) <|
  .seq (.op (.copy (directReg frame) (directReg frameBase))) <|
  .seq (.op (.copy (directReg level) (directReg levelBase))) <|
  .seq (.op (.copy (directReg mask) (directReg inputMask))) <|
  .seq (.op (.copy maskHigh (directReg zero))) <|
  .seq (.op (.copy (directReg dst) (directReg zero))) <|
  .seq (.op (.copy (directReg phase) (directReg zero))) <|
  .seq (.op (.copy (directReg pending) (directReg zero))) <|
  .seq (.op (.copy pendingHigh (directReg zero))) <|
  .seq (.op (.copy (directReg selected) (directReg zero))) <|
  .seq directWriteFrameCode (.op (.copy (directReg running) (directReg one)))

/-- Start with the staged descriptor block and emit the postfix query program. -/
def directEntryTraversalCode : Code Basis.standard 64 :=
  .seq directEntryTraversalInitCode
    (.loop (.lt (directReg zero) (directReg running)) directEntryTraversalStepCode)

/-- The frame area for the widened traversal uses eight words per active level. -/
def directEntryFrameWords (bottom depth : ℕ) : ℕ :=
  8 * (entryLevelCount bottom depth + 1)

/-- Narrow child descriptors keep their old stride. The final root step uses eight words
for its child descriptor and for each lowering row. -/
def directEntryDescriptorWords (bottom : ℕ) : ℕ → ℕ
  | 0 => 0
  | depth + 1 => 6 * entryLevelCount bottom depth + 8 * (bottom + depth + 1)

/-- The mixed-stride successor of the current descriptor cursor. -/
def directNextLevel (x : Data 64) : ℕ :=
  x.regs 12 + (if x.regs 12 < x.regs 55 then 6 else 8)

/-- The traversal uses constants staged in the same register bank as the narrow routine. -/
structure DirectEntryConstants (x : Data 64) : Prop where
  one : x.regs 27 = 1
  zero : x.regs 28 = 0
  two : x.regs 29 = 2
  four : x.regs 30 = 4
  six : x.regs 32 = 6
  eight : x.regs 34 = 8

theorem direct_advance_level_exec {W L : ℕ} {x : Data 64}
    (hsix : x.regs 32 = 6) (height : x.regs 34 = 8) (hfit : Fits W (directNextLevel x)) :
    ExecBounded W L directAdvanceLevelCode x (x.set 12 (directNextLevel x)) 3 := by
  by_cases h : x.regs 12 < x.regs 55
  · have hadd : ExecBounded (B := Basis.standard) W L (.op (.bin .add 12 12 32))
        x (x.set 12 (directNextLevel x)) 1 := by
      exact (show x.regs 12 + x.regs 32 = directNextLevel x by simp [directNextLevel, h, hsix]) ▸
        ExecBounded.bin (f := .add) (by simpa [BinOp.eval, directNextLevel, h, hsix] using hfit)
    exact (ExecBounded.branch_pos (show (Cond.lt (12 : Fin 64) 55).Holds x from h) hadd).mono (by decide)
  · have hadd : ExecBounded (B := Basis.standard) W L (.op (.bin .add 12 12 34))
        x (x.set 12 (directNextLevel x)) 1 := by
      exact (show x.regs 12 + x.regs 34 = directNextLevel x by simp [directNextLevel, h, height]) ▸
        ExecBounded.bin (f := .add) (by simpa [BinOp.eval, directNextLevel, h, height] using hfit)
    exact ExecBounded.branch_neg (show ¬ (Cond.lt (12 : Fin 64) 55).Holds x from h) hadd

/-- Advance to the next descriptor, write an empty-phase child frame, and retain the parent. -/
theorem direct_push_frame_exec {W L : ℕ} {x : Data 64}
    (hone : x.regs 27 = 1) (hzero : x.regs 28 = 0) (hsix : x.regs 32 = 6) (height : x.regs 34 = 8)
    (hLevel : Fits W (directNextLevel x)) (hFit : Fits W (x.regs 11 + 16)) (hBelow : x.regs 11 + 16 ≤ L) :
    ∃ y, ExecBounded W L directPushFrameCode x y 26 ∧ y.regs 11 = x.regs 11 + 8 ∧
      directFieldsAt y.mem (x.regs 11 + 8)
        ![directNextLevel x, x.regs 13, x.regs 14, 0, 0, 0, x.regs 50, 0] ∧
      FrameWords x y (x.regs 11 + 8) 8 ∧
      (∀ i, i ∉ ([11, 12, 15, 16, 17, 24, 51] : List (Fin 64)) → y.regs i = x.regs i) := by
  let a := x.set 11 (x.regs 11 + 8)
  let b := a.set 12 (directNextLevel x)
  let c := (((b.set 15 0).set 16 0).set 51 0).set 17 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.bin .add 11 11 34)) x a 1 := by
    simpa only [a, BinOp.eval, height] using
      (ExecBounded.bin (x := x) (f := .add) (d := 11) (i := 11) (j := 34)
        (by simp only [BinOp.eval, height]; exact hFit.of_le (by omega)))
  have haNext : directNextLevel a = directNextLevel x := rfl
  have hb : ExecBounded W L directAdvanceLevelCode a b 3 := by
    simpa only [b, haNext] using direct_advance_level_exec (x := a) hsix height (haNext.symm ▸ hLevel)
  have hc0 : b.regs 28 = 0 := hzero
  have hcWithin : ExecWithin (B := Basis.standard) W
      (.seq (.op (.copy 15 28)) (.seq (.op (.copy 16 28))
        (.seq (.op (.copy 51 28)) (.op (.copy 17 28))))) b c 4 := by
    wram_exec [hc0]
  have hc := ExecBounded.of_execWithin_regOnly (L := L) (by decide) hcWithin
  have hcOne : c.regs 27 = 1 := hone
  have hcFrame : c.regs 11 = x.regs 11 + 8 := rfl
  obtain ⟨y, hy, hyFields, hyMem, hyRegs⟩ := direct_write_frame_exec (x := c) (L := L) hcOne
    (by rw [show c.regs (directReg frame) = x.regs 11 + 8 from hcFrame]; exact hFit.of_le (by omega))
    (by rw [show c.regs (directReg frame) = x.regs 11 + 8 from hcFrame]; omega)
  refine ⟨y, ?_, (hyRegs 11 (by decide)).trans hcFrame, ?_, hyMem, ?_⟩
  · exact ha.seq (hb.seq (hc.seq hy))
  · intro i
    exact (hyFields i).trans (by fin_cases i <;> rfl)
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp only [hyRegs i hi.2.2.2.2.2.1, c, b, a, Data.set_regs_of_ne hi.1,
      Data.set_regs_of_ne hi.2.1, Data.set_regs_of_ne hi.2.2.1, Data.set_regs_of_ne hi.2.2.2.1,
      Data.set_regs_of_ne hi.2.2.2.2.1, Data.set_regs_of_ne hi.2.2.2.2.2.2]

theorem direct_pop_frame_exec {W L : ℕ} {x : Data 64} (height : x.regs 34 = 8)
    (hzero : x.regs 28 = 0) (hfit : Fits W (x.regs 11)) :
    ∃ y, ExecBounded W L directPopFrameCode x y 3 ∧ y.mem = x.mem ∧
      y.regs 11 = (if x.regs 7 < x.regs 11 then x.regs 11 - 8 else x.regs 11) ∧
      y.regs 35 = (if x.regs 7 < x.regs 11 then x.regs 35 else 0) ∧
      (∀ i, i ≠ 11 → i ≠ 35 → y.regs i = x.regs i) := by
  by_cases h : x.regs 7 < x.regs 11
  · let y := x.set 11 (x.regs 11 - 8)
    have he : ExecBounded (B := Basis.standard) W L (.op (.bin .sub 11 11 34)) x y 1 := by
      simpa only [y, BinOp.eval, height] using
        (ExecBounded.bin (x := x) (f := .sub) (d := 11) (i := 11) (j := 34)
          (hfit.of_le (Nat.sub_le ..)))
    refine ⟨y, (ExecBounded.branch_pos (show (Cond.lt (7 : Fin 64) 11).Holds x from h) he).mono
      (by decide), rfl, by simp [y, h, Data.set], by simp [y, h, Data.set], ?_⟩
    exact fun i hi _ => Data.set_regs_of_ne hi _
  · let y := x.set 35 0
    have he : ExecBounded (B := Basis.standard) W L (.op (.copy 35 28)) x y 1 := by
      simpa only [y, hzero] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 35) (s := 28))
    refine ⟨y, ExecBounded.branch_neg (show ¬ (Cond.lt (7 : Fin 64) 11).Holds x from h) he,
      rfl, by simp [y, h, Data.set], by simp [y, h, Data.set], ?_⟩
    exact fun i _ hi => Data.set_regs_of_ne hi _

end DesignPIR.Lib.RTwoTime
