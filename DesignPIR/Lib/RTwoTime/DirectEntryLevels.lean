import DesignPIR.Lib.RTwoTime.DirectEntryGenerator
import DesignPIR.Lib.RAddr.WideLoweringStores

/-! The direct entry builder uses six-word child descriptors and eight-word root
descriptors. Root mask fields carry separate low and high words. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM RAddr RamKit Summaries SummariesAlt Tables
open EntryGeneratorRegs

open private entryChildSelect entryAdvanceNode entryChildWorkspaceSize entryChildGeometry
  entryChildField entryStageSetup entry_advance_node_exec entry_child_workspace_size_exec
  entry_child_geometry_exec entry_child_field_exec entry_stage_setup_exec EntryLevelConstants.after
  EntryLevelsFit.mono split_terminal_index_div_mod holds_list_of_disjoint_frame
  entryLevelAccessOK entryLevelAccessOK.within entryBinAccess entryLevelConstAccess
  entryLevelCopyAccess entryLevelLoadAccess entryLevelSomeTail entryLevelPutTail
  from DesignPIR.Lib.SummariesAlt.EntryLevels

def directEntryChildWords (b d : ℕ) : ℕ := 6 * entryLevelCount b d

def directEntryRootWords (b d : ℕ) : ℕ := 8 * (b + d + 1)

def directEntryLevelWords (b d : ℕ) : ℕ := directEntryChildWords b d + directEntryRootWords b d

noncomputable def directEntryLoweringWords (W j : ℕ) (r : DecodedLowering) : List ℕ :=
  let l := entryLoweringLevel j r
  [l.tag, l.argA % 2 ^ W, l.argB % 2 ^ W, l.degree, l.modulus, l.point,
    l.argA / 2 ^ W, l.argB / 2 ^ W]

noncomputable def directEntryRootLevels (W j : ℕ) (row : DecodedNode) (right : Bool) : List ℕ :=
  (entryChildLevel j row right).words ++ [0, 0] ++ row.lowerings.flatMap (directEntryLoweringWords W j)

@[simp] theorem directEntryLoweringWords_length (W j : ℕ) (r : DecodedLowering) :
    (directEntryLoweringWords W j r).length = 8 := rfl

theorem directEntryLoweringList_length (W j : ℕ) (rs : List DecodedLowering) :
    (rs.flatMap (directEntryLoweringWords W j)).length = 8 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.flatMap_cons, List.length_append, directEntryLoweringWords_length,
      ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem directEntryRootLevels_length (W j : ℕ) (row : DecodedNode) (right : Bool) :
    (directEntryRootLevels W j row right).length = 8 * (row.lowerings.length + 1) := by
  simp only [directEntryRootLevels, List.length_append, EntryLevel.length_words,
    List.length_cons, List.length_nil, directEntryLoweringList_length, Nat.mul_succ, Nat.add_comm]

private abbrev descriptorBank : Fin 50 → Fin 64 := Fin.castAdd 14

private def childDescriptorBank (i : Fin 50) : Fin 64 :=
  if i = 1 then 50 else if i = 2 then 51 else if i = 4 then 52 else descriptorBank i

private theorem childDescriptorBank_injective : childDescriptorBank.Injective := by decide

private def rootSelectSetup : Code Basis.standard 50 := ram[
  stage ← top; stage ← stage - one; node ← treeBase; remainder ← ordinal
]

private def rootSelection : Code Basis.standard 50 :=
  .seq rootSelectSetup entryChildSelect

private def rootChooseChild : Code Basis.standard 50 :=
  .seq rootSelection entryAdvanceNode

private def rootLevelSources : List (Fin 50) := [tag, argA, argB, degree, modulus, point, aux, width]

private def rootZeroHigh : Code Basis.standard 50 := ram[aux ← zero; width ← zero]

private abbrev rootStoreOne : Fin 50 := 44

private def rootLevelStore : Code Basis.standard 50 :=
  .seq (.op (.copy rootStoreOne one)) (storeRegistersCode level rootStoreOne rootLevelSources)

private def rootChildLevelCode : Code Basis.standard 50 :=
  .seq rootSelection <|
  .seq entryChildGeometry <|
  .seq entryChildField (.seq rootZeroHigh rootLevelStore)

private def rootLoweringSetup : Code Basis.standard 50 :=
  .seq (.op (.copy stage top)) <|
  .seq entryChildWorkspaceSize <|
  .seq (.seq (.op (.bin .add 43 treeBase aux)) (.op (.copy node treeBase))) <|
  .seq entryStageSetup (.op (.copy counter zero))

private def rootLoweringFields : Code Basis.standard 50 :=
  .branch (.eq tag zero) (.op (.copy tag two)) ram[
    tag ← zero; argA ← zero; argB ← zero; point ← zero; aux ← zero; width ← zero
  ]

private def rootLoweringStep : Code Basis.standard 50 :=
  .seq directRootLoweringReadCode <|
  .seq rootLoweringFields <|
  .seq rootLevelStore (.op (.bin .add counter counter one))

private def rootLevelsCode : Code Basis.standard 50 :=
  .seq rootChildLevelCode <|
  .seq rootLoweringSetup (.loop (.lt counter stage) rootLoweringStep)

private def prepareChildBank : Code Basis.standard 64 :=
  .seq (.op (.copy 50 36)) (.seq (.op (.copy 51 40)) (.op (.copy 52 37)))

private def prepareRootLevel : Code Basis.standard 64 :=
  .seq (.op (.copy 55 10)) (.op (.copy 12 10))

/-- Build the selected staged descriptor list. Registers 0–8 and 27–34 keep the legacy
ABI. Register 55 is the end of the six-word region, and 10 is the end of the eight-word region. -/
def directEntryLevelsCode : Code Basis.standard 64 :=
  .seq (rootChooseChild.rename descriptorBank) <|
  .seq prepareChildBank <|
  .seq (entryLevelsCode.rename childDescriptorBank) <|
  .seq prepareRootLevel <|
  .seq (rootLevelsCode.rename descriptorBank) (.op (.copy 10 12))

def directEntryLevelsTime (b d : ℕ) : ℕ :=
  entryLevelsCost b d + 16 * (d + 1) + 52 * (b + d) + 100

/-- The decoded source path, numeric checks and disjoint storage for a selected
terminal's descriptors. Here `d` is the depth below the root. -/
structure DirectEntryLevelsCall (W L b d : ℕ) (row : DecodedNode) (left right : DecodedPath)
    (ν : Fin (2 ^ (d + 1))) (x : Data 64) : Prop where
  bottom_reg : x.regs 0 = b
  top_reg : x.regs 1 = b + d + 1
  ordinal_reg : x.regs 2 = ν.val
  constants : EntryLevelConstants (x.comap descriptorBank)
  eight_reg : x.regs 34 = 8
  shape : EntryPathShape b (d + 1) (.node row left right)
  geometry : GeometryWorkspace b (d + 1) (.node row left right)
  numeric : EntryLevelsFit W (b + d + 1)
  source : Block.HoldsList (x.regs 4) (wideRootWorkspaceWords W (.node row left right)) x.mem
  moduli : EntryModuliAt (x.regs 5) (b + d + 1) x.mem
  leftPoint_fit : Fits W row.leftPoint
  rightPoint_fit : Fits W row.rightPoint
  loweringPoint_fit : ∀ r ∈ row.lowerings, Fits W r.node
  child_fit : ∀ v ∈ (if (splitTerminalIndex d ν).1 then right else left).workspaceWords, Fits W v
  source_fit : Fits W (x.regs 4 + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1))
  moduli_fit : Fits W (x.regs 5 + b + d + 1)
  output_fit : Fits W (x.regs 6 + directEntryLevelWords b d)
  source_bound : x.regs 4 + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1) ≤ L
  moduli_bound : x.regs 5 + b + d + 2 ≤ L
  output_bound : x.regs 6 + directEntryLevelWords b d ≤ L
  source_sep : DisjointWords (x.regs 6) (directEntryLevelWords b d) (x.regs 4)
    (nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1))
  moduli_sep : DisjointWords (x.regs 6) (directEntryLevelWords b d) (x.regs 5) (b + d + 2)

/-- The numeric point fields of a root row fit independently of its position masks. -/
theorem direct_entry_trace_points_fit {W j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (hDegree : stageFieldDegree (j + 1) ≤ W) :
    let row := decodedNodeOfTrace stage ρ
    Fits W row.leftPoint ∧ Fits W row.rightPoint ∧
      ∀ r ∈ row.lowerings, Fits W r.node := by
  have hBelow : stageFieldDegree j ≤ W := by
    unfold stageFieldDegree at hDegree ⊢
    omega
  have hPoint (k : ℕ) (hk : stageFieldDegree k ≤ W) (p : StageField k) :
      Fits W (nodeIndex k p) :=
    (stage_word_lt k p).trans_le (Nat.pow_le_pow_right two_pos hk)
  dsimp only [decodedNodeOfTrace]
  rcases stage.childTrace.label ρ with ⟨β, i, left, right⟩
  refine ⟨hPoint j hBelow left.val, hPoint j hBelow right.val, ?_⟩
  intro r hr
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
  unfold decodedLoweringOfTrace
  split
  · exact fits_zero W
  · rename_i _ node _
    exact hPoint (j + 1) hDegree node.val

private theorem rootScalarFits {W j : ℕ} (h : EntryLevelsFit W (j + 1)) :
    Fits W (4 * (j + 2)) := h.scalar.of_le (by nlinarith only [Nat.zero_le j])

private theorem rootCountFits {W b d : ℕ} (h : EntryLevelsFit W (b + d + 1)) :
    Fits W (2 ^ (d + 1)) := h.geometry.of_le <|
  (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem root_point_cells {W tree : ℕ} {row : DecodedNode} {left right : DecodedPath}
    {mem : ℕ → ℕ} (h : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) mem)
    (hLeft : Fits W row.leftPoint) (hRight : Fits W row.rightPoint)
    (hPivot : Fits W row.pivot) :
    mem (tree + 1) = row.pivot ∧ mem (tree + 7) = row.leftPoint ∧ mem (tree + 8) = row.rightPoint := by
  have hcell (i n : ℕ) (hn : (DecodedPath.node row left right).workspaceWords[i]? = some n)
      (hf : Fits W n) : mem (tree + i) = n := by
    have hw := wideRootWorkspaceWords_low (W := W) hn
    rw [Nat.mod_eq_of_lt hf] at hw
    have hi : i < (wideRootWorkspaceWords W (.node row left right)).length := by
      by_contra! hs
      rw [List.getElem?_eq_none hs] at hw
      cases hw
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw
    exact (h.get i hi).trans hw
  exact ⟨hcell 1 _ rfl hPivot, hcell 7 _ rfl hLeft, hcell 8 _ rfl hRight⟩

private theorem rootSelectSetup_bounded {W L b d tree ord : ℕ} (x : Data 50)
    (htop : x.regs top = b + d + 1) (htree : x.regs treeBase = tree)
    (hord : x.regs ordinal = ord) (hc : EntryLevelConstants x) (hf : Fits W (b + d)) :
    ∃ y, ExecBounded W L rootSelectSetup x y 4 ∧
      y.regs stage = b + d ∧ y.regs node = tree ∧ y.regs remainder = ord ∧ y.mem = x.mem := by
  let y := (((x.set stage (b + d + 1)).set stage (b + d)).set node tree).set remainder ord
  have hy : ExecWithin W rootSelectSetup x y 4 := by
    unfold rootSelectSetup
    wram_exec [htop, htree, hord, hc.hOne, hf, Nat.add_sub_cancel]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, rfl, rfl, rfl, rfl⟩

private theorem rootSelect_bounded {W L b d tree : ℕ} (x : Data 50) (row : DecodedNode)
    (ν : Fin (2 ^ (d + 1))) (hc : EntryLevelConstants x)
    (hstage : x.regs stage = b + d) (hbottom : x.regs bottom = b)
    (hrem : x.regs remainder = ν.val) (hn : x.regs node = tree)
    (hLeft : x.mem (tree + 7) = row.leftPoint) (hRight : x.mem (tree + 8) = row.rightPoint)
    (haddr : Fits W (tree + 9)) (hcount : Fits W (2 ^ (d + 1))) (hbelow : tree + 9 ≤ L) :
    let branch := splitTerminalIndex d ν
    ∃ y, ExecBounded W L entryChildSelect x y 7 ∧
      y.regs side = branch.1.toNat ∧ y.regs remainder = branch.2.val ∧
      y.regs point = (if branch.1 then row.rightPoint else row.leftPoint) ∧ y.mem = x.mem := by
  let branch := splitTerminalIndex d ν
  let dir := branch.1.toNat
  let half := 2 ^ d
  let p := if branch.1 then row.rightPoint else row.leftPoint
  have hdir : dir ≤ 1 := by dsimp only [dir]; cases branch.1 <;> decide
  have hread : x.mem (tree + 7 + dir) = p := by
    dsimp only [dir, p]
    cases h : branch.1
    · simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false] using hLeft
    · simpa only [Bool.toNat_true, ite_true] using hRight
  have hfD : Fits W d := hcount.of_le <|
    (Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
  have hfHalf : Fits W half := hcount.of_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
  have hfDir : Fits W dir := haddr.of_le (by omega)
  have hfRem : Fits W branch.2.val := branch.2.isLt.trans hfHalf
  have hfAddr₁ : Fits W (tree + 7) := haddr.of_le (by omega)
  have hfAddr₂ : Fits W (tree + 7 + dir) := haddr.of_le (by omega)
  have hs : b + d - b = d := Nat.add_sub_cancel_left _ _
  have hp : 1 <<< d = half := by rw [Nat.shiftLeft_eq, one_mul]
  obtain ⟨hdiv, hmod⟩ := split_terminal_index_div_mod d ν
  have hdiv' : ν.val / half = dir := hdiv.symm
  have hmod' : ν.val % half = branch.2.val := hmod.symm
  let y := (((((x.set tmp d).set width half).set side dir).set remainder branch.2.val).set
    addr (tree + 7 + dir)).set point p
  refine ⟨y, ?_, rfl, rfl, rfl, rfl⟩
  apply entryLevelAccessOK.within
  · unfold entryChildSelect
    wram_exec [hc.hOne, hc.hSeven, hstage, hbottom, hrem, hn, hread, hfD, hfHalf,
      hfDir, hfRem, hfAddr₁, hfAddr₂, hs, hp, hdiv', hmod']
    ext reg
    · fin_cases reg <;> rfl
    · rfl
  · unfold entryChildSelect
    wram_simp [entryLevelAccessOK, entryBinAccess, entryLevelConstAccess, entryLevelCopyAccess,
      entryLevelLoadAccess, entryLevelSomeTail, imp_true_iff, Op.eval_copy, Op.eval_load,
      Op.eval_bin, BinOp.eval, entryLevelPutTail, Data.put_of_fits, hc.hOne, hc.hSeven, hstage,
      hbottom, hrem, hn, hread, hfD, hfHalf, hfDir, hfRem, hfAddr₁, hfAddr₂, hs, hp, hdiv', hmod']
    omega

private theorem rootSelection_bounded {W L b d tree : ℕ} (x : Data 50) (row : DecodedNode)
    (ν : Fin (2 ^ (d + 1))) (hc : EntryLevelConstants x)
    (hb : x.regs bottom = b) (htop : x.regs top = b + d + 1) (htree : x.regs treeBase = tree)
    (hord : x.regs ordinal = ν.val) (hNum : EntryLevelsFit W (b + d + 1))
    (hLeft : x.mem (tree + 7) = row.leftPoint) (hRight : x.mem (tree + 8) = row.rightPoint)
    (haddr : Fits W (tree + 9)) (hbelow : tree + 9 ≤ L) :
    let branch := splitTerminalIndex d ν
    ∃ y, ExecBounded W L rootSelection x y 11 ∧
      y.regs stage = b + d ∧ y.regs node = tree ∧ y.regs side = branch.1.toNat ∧
      y.regs remainder = branch.2.val ∧
      y.regs point = (if branch.1 then row.rightPoint else row.leftPoint) ∧ y.mem = x.mem := by
  obtain ⟨a, ha, hastage, hanode, harem, ham⟩ := rootSelectSetup_bounded (L := L) x htop htree
    hord hc (hNum.scalar.of_le (by nlinarith only [Nat.zero_le (b + d)]))
  obtain ⟨y, hy, hyside, hyrem, hyp, hym⟩ := rootSelect_bounded a row ν
    (EntryLevelConstants.after hc ha.toExecWithin (by decide)) hastage
    ((ha.regs_eq (by decide)).trans hb) harem hanode (ham.symm ▸ hLeft) (ham.symm ▸ hRight)
    haddr (rootCountFits hNum) hbelow
  exact ⟨y, ha.seq hy, (hy.regs_eq (by decide)).trans hastage,
    (hy.regs_eq (by decide)).trans hanode, hyside, hyrem, hyp, hym.trans ham⟩

private theorem rootChooseChild_bounded {W L b d tree : ℕ} (x : Data 50) (row : DecodedNode)
    (ν : Fin (2 ^ (d + 1))) (hc : EntryLevelConstants x)
    (hb : x.regs bottom = b) (htop : x.regs top = b + d + 1) (htree : x.regs treeBase = tree)
    (hord : x.regs ordinal = ν.val) (hNum : EntryLevelsFit W (b + d + 1))
    (hLeft : x.mem (tree + 7) = row.leftPoint) (hRight : x.mem (tree + 8) = row.rightPoint)
    (haddr : Fits W (tree + nodeWorkspaceWords b (d + 1)))
    (hbelow : tree + nodeWorkspaceWords b (d + 1) ≤ L) :
    let branch := splitTerminalIndex d ν
    ∃ y, ExecBounded W L rootChooseChild x y (8 * d + 21) ∧
      y.regs stage = b + d ∧ y.regs node = directEntryChildBase tree b d branch.1 ∧
      y.regs remainder = branch.2.val ∧ y.mem = x.mem := by
  have hhead : tree + 9 ≤ tree + nodeWorkspaceWords b (d + 1) := by
    rw [nodeWorkspaceWords]
    omega
  obtain ⟨a, ha, hastage, hanode, haside, harem, _, ham⟩ :=
    rootSelection_bounded x row ν hc hb htop htree hord hNum hLeft hRight
      (haddr.of_le hhead) (hhead.trans hbelow)
  obtain ⟨y, hy, hynode, hym⟩ := entry_advance_node_exec a (splitTerminalIndex d ν).1
    (EntryLevelConstants.after hc ha.toExecWithin (by decide)) hastage ((ha.regs_eq (by decide)).trans hb) haside hanode
    ((rootScalarFits hNum).of_le (by omega)) haddr
  exact ⟨y, (ha.seq (ExecBounded.of_execWithin_regOnly (by decide) hy)).mono (by omega),
    (hy.regs_eq (by decide)).trans hastage, hynode, (hy.regs_eq (by decide)).trans harem,
    hym.trans ham⟩

private theorem rootLevelStore_bounded {W L dest : ℕ} (x : Data 50)
    (hDest : x.regs level = dest) (hOne : x.regs one = 1)
    (hFit : Fits W (dest + 8)) (hBelow : dest + 8 ≤ L) :
    ∃ y, ExecBounded W L rootLevelStore x y 18 ∧ y.regs level = dest + 8 ∧
      Block.HoldsList dest (rootLevelSources.map x.regs) y.mem ∧ FrameWords x y dest 8 := by
  let a := x.set rootStoreOne (x.regs one)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy rootStoreOne one)) x a 1 :=
    ExecBounded.copy
  have haOne : a.regs rootStoreOne = 1 := (Data.set_regs_self ..).trans hOne
  have haDest : a.regs level = dest := (ha.regs_eq (by decide)).trans hDest
  have haWords : rootLevelSources.map a.regs = rootLevelSources.map x.regs := by
    apply List.map_congr_left
    intro r hr
    have hne : r ≠ rootStoreOne := fun e => (by decide : rootStoreOne ∉ rootLevelSources) (e ▸ hr)
    exact Data.set_regs_of_ne hne _
  have hLen : rootLevelSources.length = 8 := rfl
  obtain ⟨y, hy, hyDest, _, hyWords, hyFrame⟩ :=
    wideStoreRegisters_bounded (L := L) level rootStoreOne rootLevelSources a (by decide) haOne (by decide)
      (by rwa [haDest, hLen]) (by rwa [haDest, hLen])
  exact ⟨y, ha.seq hy, by rwa [haDest, hLen] at hyDest,
    by rwa [haDest, haWords] at hyWords, fun p hp => hyFrame p (by rwa [haDest, hLen])⟩

private theorem rootChildLevel_bounded {W L b d tree modBase dest : ℕ} (x : Data 50)
    (row : DecodedNode) (ν : Fin (2 ^ (d + 1))) (hc : EntryLevelConstants x)
    (hb : x.regs bottom = b) (htop : x.regs top = b + d + 1) (htree : x.regs treeBase = tree)
    (hord : x.regs ordinal = ν.val) (hmodBase : x.regs modulusBase = modBase)
    (hDest : x.regs level = dest) (hNum : EntryLevelsFit W (b + d + 1))
    (hLeft : x.mem (tree + 7) = row.leftPoint) (hRight : x.mem (tree + 8) = row.rightPoint)
    (hPivot : x.mem (tree + 1) = row.pivot) (hPivotLt : row.pivot < lagrangeWidth (b + d + 1))
    (hMod : x.mem (modBase + (b + d)) = stageModulus (b + d))
    (hTreeFit : Fits W (tree + 9)) (hModFit : Fits W (modBase + (b + d)))
    (hDestFit : Fits W (dest + 8)) (hTreeBound : tree + 9 ≤ L)
    (hModBound : modBase + (b + d) < L) (hDestBound : dest + 8 ≤ L) :
    ∃ y, ExecBounded W L rootChildLevelCode x y 47 ∧ y.regs level = dest + 8 ∧
      Block.HoldsList dest ((entryChildLevel (b + d) row (splitTerminalIndex d ν).1).words ++ [0, 0])
        y.mem ∧ FrameWords x y dest 8 := by
  let branch := splitTerminalIndex d ν
  obtain ⟨a, ha, hastage, hanode, haside, _, hap, ham⟩ :=
    rootSelection_bounded x row ν hc hb htop htree hord hNum hLeft hRight hTreeFit hTreeBound
  obtain ⟨g, hg, hgA, hgB, hgm⟩ := entry_child_geometry_exec a row branch.1
    (EntryLevelConstants.after hc ha.toExecWithin (by decide)) hastage haside hanode (ham.symm ▸ hPivot) hPivotLt
    hTreeFit (rootScalarFits hNum) hNum.geometry hTreeBound
  have hSelectGeom := ha.seq hg
  have hgm' : g.mem = x.mem := hgm.trans ham
  obtain ⟨f, hf, ⟨hfTag, hfA, hfB, hfDegree, hfMod, hfPoint⟩, hfm⟩ := entry_child_field_exec g row branch.1
    (EntryLevelConstants.after hc hSelectGeom.toExecWithin (by decide)) ((hg.regs_eq (by decide)).trans hastage)
    ((hSelectGeom.regs_eq (by decide)).trans hmodBase) (hgm'.symm ▸ hMod)
    hgA hgB ((hg.regs_eq (by decide)).trans hap) hModFit (rootScalarFits hNum) hModBound
  have hSelectField := ha.seq (hg.seq hf)
  have hfZero : f.regs zero = 0 := (hSelectField.regs_eq (by decide)).trans hc.hZero
  let z := (f.set aux 0).set width 0
  have hz : ExecBounded W L rootZeroHigh f z 2 := by
    unfold rootZeroHigh
    have h₁ : ExecBounded (B := Basis.standard) W L (.op (.copy aux zero)) f (f.set aux 0) 1 := by
      conv in f.set aux 0 => rw [← hfZero]
      exact ExecBounded.copy
    have h₂ : ExecBounded (B := Basis.standard) W L (.op (.copy width zero)) (f.set aux 0) z 1 := by
      have h : (f.set aux 0).regs zero = 0 := (Data.set_regs_of_ne (by decide) _).trans hfZero
      simpa only [z, h] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L)
        (x := f.set aux 0) (d := width) (s := zero))
    exact h₁.seq h₂
  have hpre := hSelectField.seq hz
  have hzLevel : z.regs level = dest := (hpre.regs_eq (by decide)).trans hDest
  have hzOne : z.regs one = 1 := (hpre.regs_eq (by decide)).trans hc.hOne
  obtain ⟨y, hy, hyLevel, hyWords, hyFrame⟩ :=
    rootLevelStore_bounded z hzLevel hzOne hDestFit hDestBound
  have hzWords : rootLevelSources.map z.regs =
      (entryChildLevel (b + d) row branch.1).words ++ [0, 0] := by
    simp (disch := decide) [rootLevelSources, EntryLevel.words, z, hfTag, hfA, hfB, hfDegree, hfMod, hfPoint]
  refine ⟨y, ha.seq (hg.seq (hf.seq (hz.seq hy))), hyLevel, hzWords ▸ hyWords, ?_⟩
  intro p hp
  rw [hyFrame p hp, show z.mem = f.mem from rfl, hfm, hgm, ham]

private theorem rootLoweringSetup_bounded {W L b d tree modBase : ℕ} (x : Data 50)
    (hc : EntryLevelConstants x) (hb : x.regs bottom = b) (ht : x.regs top = b + d + 1)
    (htree : x.regs treeBase = tree) (hmodBase : x.regs modulusBase = modBase)
    (hmod : EntryModuliAt modBase (b + d + 1) x.mem) (hNum : EntryLevelsFit W (b + d + 1))
    (htf : Fits W (tree + nodeWorkspaceWords b (d + 1)))
    (hmf : Fits W (modBase + b + d + 1)) (hmb : modBase + b + d + 2 ≤ L) :
    ∃ y, ExecBounded W L rootLoweringSetup x y (8 * (d + 1) + 15) ∧
      y.regs stage = b + d ∧ y.regs node = tree ∧
      y.regs 43 = rootMaskSuffixBase tree b (d + 1) ∧ y.regs counter = 0 ∧
      y.regs degree = stageFieldDegree (b + d + 1) ∧ y.regs modulus = stageModulus (b + d + 1) ∧
      y.mem = x.mem := by
  let a := x.set stage (x.regs top)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy stage top)) x a 1 :=
    ExecBounded.copy
  have haStage : a.regs stage = b + (d + 1) := by
    rw [show a.regs stage = x.regs top from Data.set_regs_self .., ht, Nat.add_assoc]
  have hTopFit : Fits W (b + (d + 1)) := (rootScalarFits hNum).of_le (by omega)
  have haConst := EntryLevelConstants.after hc ha.toExecWithin (by decide)
  obtain ⟨s, hs, hsSize, hsm⟩ := entry_child_workspace_size_exec a
    ((ha.regs_eq (by decide)).trans hb) haStage haConst hTopFit
    (htf.of_le (Nat.le_add_left ..)) (hNum.scalar.of_le (by omega))
  have hs : ExecBounded W L entryChildWorkspaceSize a s (8 * (d + 1) + 4) :=
    ExecBounded.of_execWithin_regOnly (by decide) hs
  have hsTree : s.regs treeBase = tree := ((ha.seq hs).regs_eq (by decide)).trans htree
  let p := (s.set 43 (tree + nodeWorkspaceWords b (d + 1))).set node tree
  have hp : ExecBounded (B := Basis.standard) W L
      (.seq (.op (.bin .add 43 treeBase aux)) (.op (.copy node treeBase))) s p 2 := by
    have hSum : BinOp.add.eval (s.regs treeBase) (s.regs aux) = tree + nodeWorkspaceWords b (d + 1) := by
      rw [hsTree, hsSize]
      rfl
    have h₁ : ExecBounded (B := Basis.standard) W L (.op (.bin .add 43 treeBase aux)) s
        (s.set 43 (tree + nodeWorkspaceWords b (d + 1))) 1 := by
      rw [← hSum] at htf ⊢
      exact ExecBounded.bin htf
    have h₂ : ExecBounded (B := Basis.standard) W L (.op (.copy node treeBase))
        (s.set 43 (tree + nodeWorkspaceWords b (d + 1))) p 1 := by
      have hReg : (s.set 43 (tree + nodeWorkspaceWords b (d + 1))).regs treeBase = tree :=
        (Data.set_regs_of_ne (by decide) _).trans hsTree
      simpa only [p, hReg] using (ExecBounded.copy (B := Basis.standard) (w := W) (L := L)
        (x := s.set 43 (tree + nodeWorkspaceWords b (d + 1))) (d := node) (s := treeBase))
    exact h₁.seq h₂
  have hpre := ha.seq (hs.seq hp)
  have hps : p.regs stage = b + d + 1 := by
    rw [(hs.seq hp).regs_eq (by decide), haStage, Nat.add_assoc]
  have hpm : p.mem = x.mem := hsm
  have hmod' : p.mem (modBase + (b + d + 1)) = stageModulus (b + d + 1) := by
    rw [hpm, hmod _ le_rfl]
  obtain ⟨v, hv, hvStage, _, hvDegree, hvMod, hvm⟩ := entry_stage_setup_exec (L := L) p
    (EntryLevelConstants.after hc hpre.toExecWithin (by decide)) hps
    ((hpre.regs_eq (by decide)).trans hmodBase) hmod' (by simpa only [← Nat.add_assoc] using hmf) (rootScalarFits hNum) (by omega)
  let y := v.set counter (v.regs zero)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy counter zero)) v y 1 :=
    ExecBounded.copy
  have hvZero := ((hpre.seq hv).regs_eq (reg := zero) (by decide)).trans hc.hZero
  refine ⟨y, ?_, (hy.regs_eq (by decide)).trans hvStage, ?_, ?_, ?_,
    (hy.regs_eq (by decide)).trans hvDegree, (hy.regs_eq (by decide)).trans hvMod, hvm.trans hpm⟩
  · exact (ha.seq (hs.seq (hp.seq (hv.seq hy)))).mono (by omega)
  · rw [(hv.seq hy).regs_eq (by decide), show p.regs node = tree from Data.set_regs_self ..]
  · rw [(hv.seq hy).regs_eq (by decide)]
    exact Data.set_regs_of_ne (by decide) _ |>.trans (Data.set_regs_self ..)
  · rw [show y.regs counter = v.regs zero from Data.set_regs_self .., hvZero]

private theorem rootLoweringFields_bounded {W L j : ℕ} (x : Data 50) (r : DecodedLowering)
    (hdata : DirectRootLoweringData W x r) (hc : EntryLevelConstants x)
    (hDegree : x.regs degree = stageFieldDegree (j + 1))
    (hMod : x.regs modulus = stageModulus (j + 1)) :
    ∃ y, ExecBounded W L rootLoweringFields x y 8 ∧
      rootLevelSources.map y.regs = directEntryLoweringWords W j r ∧ y.mem = x.mem := by
  cases h : r.keep with
  | false =>
    let y := x.set tag (x.regs two)
    have hcond : (Cond.eq tag zero).Holds x := by
      rw [Cond.holds_eq, hc.hZero, hdata.keep, h]
      rfl
    have he : ExecBounded (B := Basis.standard) W L (.op (.copy tag two)) x y 1 :=
      ExecBounded.copy
    refine ⟨y, (ExecBounded.branch_pos hcond he).mono (by decide), ?_, rfl⟩
    simp (disch := decide) [rootLevelSources, directEntryLoweringWords, entryLoweringLevel, h, y,
      hc.hTwo, hdata.currentLow, hdata.currentHigh,
      hdata.subsetLow, hdata.subsetHigh, hdata.point, hDegree, hMod]
  | true =>
    let y := (((((x.set tag 0).set argA 0).set argB 0).set point 0).set aux 0).set width 0
    have hcond : ¬ (Cond.eq tag zero).Holds x := by
      rw [Cond.holds_eq, hc.hZero, hdata.keep, h]
      decide
    have he : ExecWithin (B := Basis.standard) W
        ram[tag ← zero; argA ← zero; argB ← zero; point ← zero; aux ← zero; width ← zero] x y 6 := by
      wram_exec [hc.hZero]
    refine ⟨y, ExecBounded.branch_neg hcond (ExecBounded.of_execWithin_regOnly (by decide) he), ?_, rfl⟩
    simp (disch := decide) [rootLevelSources, directEntryLoweringWords, entryLoweringLevel, h, y,
      hDegree, hMod]

private theorem rootLoweringStep_bounded {W L b d tree dest i : ℕ} (x : Data 50)
    {row : DecodedNode} {left right : DecodedPath} {r : DecodedLowering}
    (hRow : row.lowerings[i]? = some r)
    (hGeometry : GeometryWorkspace b (d + 1) (.node row left right))
    (hSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) x.mem)
    (hNode : x.regs node = tree) (hNext : x.regs counter = i)
    (hSuffix : x.regs 43 = rootMaskSuffixBase tree b (d + 1))
    (hDest : x.regs level = dest) (hc : EntryLevelConstants x)
    (hDegree : x.regs degree = stageFieldDegree (b + d + 1))
    (hMod : x.regs modulus = stageModulus (b + d + 1))
    (hKeep : Fits W r.keep.toNat) (hPoint : Fits W r.node) (hCountFit : Fits W (i + 1))
    (hSourceFit : Fits W (tree + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1)))
    (hDestFit : Fits W (dest + 8))
    (hSourceBelow : tree + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1) ≤ L)
    (hDestBelow : dest + 8 ≤ L) :
    ∃ y, ExecBounded W L rootLoweringStep x y 45 ∧
      y.regs counter = i + 1 ∧ y.regs level = dest + 8 ∧
      Block.HoldsList dest (directEntryLoweringWords W (b + d) r) y.mem ∧
      FrameWords x y dest 8 := by
  obtain ⟨a, ha, hArgs, haMem⟩ := direct_root_lowering_read_execBounded x hRow hGeometry
    hSource hNode hNext hSuffix hc hKeep hPoint hSourceFit hSourceBelow
  obtain ⟨s, hs, hsWords, hsMem⟩ := rootLoweringFields_bounded a r hArgs
    (EntryLevelConstants.after hc ha.toExecWithin (by decide))
    ((ha.regs_eq (by decide)).trans hDegree) ((ha.regs_eq (by decide)).trans hMod)
  have hsDest := ((ha.seq hs).regs_eq (reg := level) (by decide)).trans hDest
  have hsOne := ((ha.seq hs).regs_eq (reg := one) (by decide)).trans hc.hOne
  obtain ⟨z, hz, hzDest, hzWords, hzFrame⟩ :=
    rootLevelStore_bounded s hsDest hsOne hDestFit hDestBelow
  have hzNext := ((ha.seq (hs.seq hz)).regs_eq (reg := counter) (by decide)).trans hNext
  have hzOne := ((ha.seq (hs.seq hz)).regs_eq (reg := one) (by decide)).trans hc.hOne
  let y := z.set counter (i + 1)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.bin .add counter counter one)) z y 1 := by
    have h : BinOp.add.eval (z.regs counter) (z.regs one) = i + 1 := by rw [hzNext, hzOne]; rfl
    rw [show y = z.set counter (i + 1) from rfl, ← h] at ⊢
    exact ExecBounded.bin (h.symm ▸ hCountFit)
  refine ⟨y, ha.seq (hs.seq (hz.seq hy)), Data.set_regs_self .., ?_, ?_, ?_⟩
  · exact (hy.regs_eq (by decide)).trans hzDest
  · exact hsWords ▸ hzWords
  · intro p hp
    rw [show y.mem = z.mem from rfl, hzFrame p hp, hsMem, haMem]

private structure RootLoweringState (W b d tree dest : ℕ)
    (row : DecodedNode) (origin : Data 50) (i : ℕ) (x : Data 50) : Prop where
  index_reg : x.regs counter = i
  stage_reg : x.regs stage = b + d
  level_reg : x.regs level = dest + 8 * i
  node_reg : x.regs node = tree
  suffix_reg : x.regs 43 = rootMaskSuffixBase tree b (d + 1)
  degree_reg : x.regs degree = stageFieldDegree (b + d + 1)
  modulus_reg : x.regs modulus = stageModulus (b + d + 1)
  constants : EntryLevelConstants x
  written : Block.HoldsList dest ((row.lowerings.take i).flatMap (directEntryLoweringWords W (b + d))) x.mem
  frame : FrameWords origin x dest (8 * i)

private theorem rootLowerings_bounded {W L b d tree dest : ℕ} (x : Data 50)
    {row : DecodedNode} {left right : DecodedPath}
    (hGeometry : GeometryWorkspace b (d + 1) (.node row left right))
    (hSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) x.mem)
    (hNode : x.regs node = tree) (hIndex : x.regs counter = 0) (hStage : x.regs stage = b + d)
    (hSuffix : x.regs 43 = rootMaskSuffixBase tree b (d + 1))
    (hDest : x.regs level = dest) (hc : EntryLevelConstants x)
    (hDegree : x.regs degree = stageFieldDegree (b + d + 1))
    (hMod : x.regs modulus = stageModulus (b + d + 1))
    (hNum : EntryLevelsFit W (b + d + 1)) (hPoint : ∀ r ∈ row.lowerings, Fits W r.node)
    (hSourceFit : Fits W (tree + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1)))
    (hDestFit : Fits W (dest + 8 * (b + d)))
    (hSourceBound : tree + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1) ≤ L)
    (hDestBound : dest + 8 * (b + d) ≤ L)
    (hSep : DisjointWords dest (8 * (b + d)) tree
      (nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1))) :
    ∃ y, ExecBounded W L (.loop (.lt counter stage) rootLoweringStep) x y (47 * (b + d) + 2) ∧
      y.regs level = dest + 8 * (b + d) ∧
      Block.HoldsList dest (row.lowerings.flatMap (directEntryLoweringWords W (b + d))) y.mem ∧
      FrameWords x y dest (8 * (b + d)) := by
  let P := RootLoweringState W b d tree dest row x
  have hLength : row.lowerings.length = b + d := hGeometry.2.1
  have hSourceWords := wideRootWorkspaceWords_length (W := W) hGeometry
  have hStart0 : P 0 x :=
    ⟨hIndex, hStage, by simpa using hDest, hNode, hSuffix, hDegree, hMod, hc,
      by simp [Block.holdsList_nil], fun _ _ => rfl⟩
  have hStart : P (x.regs counter) x := hIndex.symm ▸ hStart0
  have hBody (a : Data 50) (ha : P (a.regs counter) a) (hi : a.regs counter < b + d) :
      ∃ y, ExecBounded W L rootLoweringStep a y 45 ∧ P (a.regs counter + 1) y ∧
        y.regs counter = a.regs counter + 1 := by
    let i := a.regs counter
    have hi' : i < row.lowerings.length := hLength.symm ▸ hi
    let r := row.lowerings[i]
    have hRow : row.lowerings[i]? = some r := List.getElem?_eq_getElem hi'
    have hSep' : DisjointWords dest (8 * i) tree
        (wideRootWorkspaceWords W (.node row left right)).length := by
      rw [hSourceWords]
      unfold DisjointWords at hSep ⊢
      omega
    have haSource := holds_list_of_disjoint_frame hSource ha.frame hSep'
    have hKeepFit : Fits W r.keep.toNat :=
      hNum.scalar.of_le ((show r.keep.toNat ≤ 1 by cases r.keep <;> decide).trans (by omega))
    have hNextFit : Fits W (i + 1) := (rootScalarFits hNum).of_le (by omega)
    obtain ⟨y, hy, hyIndex, hyLevel, hyRow, hyFrame⟩ := rootLoweringStep_bounded a hRow
      hGeometry haSource ha.node_reg ha.index_reg ha.suffix_reg ha.level_reg ha.constants
      ha.degree_reg ha.modulus_reg hKeepFit (hPoint r (List.getElem_mem ..)) hNextFit
      hSourceFit (hDestFit.of_le (by omega)) hSourceBound (by omega)
    have hPrefix : Block.HoldsList dest
        ((row.lowerings.take i).flatMap (directEntryLoweringWords W (b + d))) y.mem := by
      apply holds_list_of_disjoint_frame ha.written hyFrame
      rw [directEntryLoweringList_length, List.length_take, Nat.min_eq_left hi'.le]
      exact Or.inr le_rfl
    have hyCombined : Block.HoldsList dest
        ((row.lowerings.take (i + 1)).flatMap (directEntryLoweringWords W (b + d))) y.mem := by
      rw [List.take_succ_eq_append_getElem hi', List.flatMap_append]
      have hOffset : dest + ((row.lowerings.take i).flatMap (directEntryLoweringWords W (b + d))).length =
          dest + 8 * i := by
        rw [directEntryLoweringList_length, List.length_take, Nat.min_eq_left hi'.le]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        hPrefix.append (hOffset.symm ▸ hyRow)
    refine ⟨y, hy, ⟨hyIndex, (hy.regs_eq (by decide)).trans ha.stage_reg, by omega,
      (hy.regs_eq (by decide)).trans ha.node_reg, (hy.regs_eq (by decide)).trans ha.suffix_reg,
      (hy.regs_eq (by decide)).trans ha.degree_reg, (hy.regs_eq (by decide)).trans ha.modulus_reg,
      EntryLevelConstants.after ha.constants hy.toExecWithin (by decide), hyCombined, ?_⟩, hyIndex⟩
    exact frame_words_trans (frame_words_of_subrange ha.frame le_rfl (by omega))
      (frame_words_of_subrange hyFrame (by omega) (by omega))
  obtain ⟨y, hy, hyP, _⟩ := TreeMain.execBounded_loop_count (index := counter) (limit := stage)
    P (fun _ h => h.stage_reg) hBody (by omega) hStart
  rw [hIndex, Nat.sub_zero] at hy
  refine ⟨y, by simpa only [Nat.mul_comm (b + d) 47] using hy, hyP.level_reg, ?_, hyP.frame⟩
  simpa only [← hLength, List.take_length] using hyP.written

private theorem rootLevels_bounded {W L b d tree modBase dest : ℕ} (x : Data 50)
    {row : DecodedNode} {left right : DecodedPath} (ν : Fin (2 ^ (d + 1)))
    (hShape : EntryPathShape b (d + 1) (.node row left right))
    (hGeometry : GeometryWorkspace b (d + 1) (.node row left right))
    (hc : EntryLevelConstants x) (hb : x.regs bottom = b) (htop : x.regs top = b + d + 1)
    (htree : x.regs treeBase = tree) (hord : x.regs ordinal = ν.val)
    (hmodBase : x.regs modulusBase = modBase) (hDest : x.regs level = dest)
    (hNum : EntryLevelsFit W (b + d + 1))
    (hSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) x.mem)
    (hMod : EntryModuliAt modBase (b + d + 1) x.mem)
    (hLeft : Fits W row.leftPoint) (hRight : Fits W row.rightPoint)
    (hPoint : ∀ r ∈ row.lowerings, Fits W r.node)
    (hTreeFit : Fits W (tree + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1)))
    (hModFit : Fits W (modBase + b + d + 1)) (hDestFit : Fits W (dest + directEntryRootWords b d))
    (hTreeBound : tree + nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1) ≤ L)
    (hModBound : modBase + b + d + 2 ≤ L) (hDestBound : dest + directEntryRootWords b d ≤ L)
    (hSepTree : DisjointWords dest (directEntryRootWords b d) tree
      (nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1)))
    (hSepMod : DisjointWords dest (directEntryRootWords b d) modBase (b + d + 2)) :
    ∃ y, ExecBounded W L rootLevelsCode x y (8 * (d + 1) + 47 * (b + d) + 64) ∧
      y.regs level = dest + directEntryRootWords b d ∧
      Block.HoldsList dest (directEntryRootLevels W (b + d) row (splitTerminalIndex d ν).1) y.mem ∧
      FrameWords x y dest (directEntryRootWords b d) := by
  let j := b + d
  have hHead : tree + 9 ≤ tree + nodeWorkspaceWords b (d + 1) := by
    rw [nodeWorkspaceWords]
    omega
  have hHeadRoom : 8 ≤ directEntryRootWords b d := by unfold directEntryRootWords; omega
  have hRootLen : directEntryRootWords b d = 8 + 8 * (b + d) := by
    unfold directEntryRootWords
    omega
  have hFit := hTreeFit.of_le (show tree + nodeWorkspaceWords b (d + 1) ≤ _ by omega)
  have hPivot := hShape.2.1
  have hPivotFit : Fits W row.pivot :=
    hNum.geometry.of_le (hPivot.le.trans ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide))))
  obtain ⟨hPivotMem, hLeftMem, hRightMem⟩ := root_point_cells hSource hLeft hRight hPivotFit
  obtain ⟨a, ha, haLevel, haWords, haFrame⟩ := rootChildLevel_bounded (L := L) x row ν hc hb htop htree hord
    hmodBase hDest hNum hLeftMem hRightMem hPivotMem hPivot (hMod j (by dsimp [j]; omega))
    (hFit.of_le hHead) (hModFit.of_le (by omega)) (hDestFit.of_le (by omega))
    (by omega) (by omega) (by omega)
  have haMod : EntryModuliAt modBase (b + d + 1) a.mem := by
    intro k hk
    rw [haFrame _ (outside_words_of_disjoint (lb := b + d + 2) ?_ (by omega)), hMod k hk]
    unfold DisjointWords at hSepMod ⊢
    omega
  have haSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) a.mem := by
    apply holds_list_of_disjoint_frame hSource haFrame
    rw [wideRootWorkspaceWords_length hGeometry]
    unfold DisjointWords at hSepTree ⊢
    omega
  obtain ⟨s, hs, hsStage, hsNode, hsSuffix, hsIndex, hsDegree, hsMod, hsMem⟩ :=
    rootLoweringSetup_bounded a (EntryLevelConstants.after hc ha.toExecWithin (by decide))
      ((ha.regs_eq (by decide)).trans hb) ((ha.regs_eq (by decide)).trans htop)
      ((ha.regs_eq (by decide)).trans htree) ((ha.regs_eq (by decide)).trans hmodBase)
      haMod hNum hFit hModFit hModBound
  have hsSep : DisjointWords (dest + 8) (8 * (b + d)) tree
      (nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1)) := by
    unfold DisjointWords at hSepTree ⊢
    omega
  obtain ⟨y, hy, hyLevel, hyRows, hyFrame⟩ := rootLowerings_bounded s hGeometry
    (hsMem.symm ▸ haSource) hsNode hsIndex hsStage hsSuffix ((hs.regs_eq (by decide)).trans haLevel)
    (EntryLevelConstants.after hc (ha.seq hs).toExecWithin (by decide))
    hsDegree hsMod hNum hPoint hTreeFit (hDestFit.of_le (by omega)) hTreeBound (by omega) hsSep
  have hHeadWords : Block.HoldsList dest
      ((entryChildLevel (b + d) row (splitTerminalIndex d ν).1).words ++ [0, 0]) y.mem := by
    apply holds_list_of_disjoint_frame (hsMem.symm ▸ haWords) hyFrame
    exact Or.inr le_rfl
  refine ⟨y, (ha.seq (hs.seq hy)).mono (by omega), by omega, ?_, ?_⟩
  · exact hHeadWords.append hyRows
  · intro p hp
    have hLow : OutsideWords dest 8 p := by unfold OutsideWords at hp ⊢; omega
    have hHigh : OutsideWords (dest + 8) (8 * (b + d)) p := by unfold OutsideWords at hp ⊢; omega
    rw [hyFrame p hHigh, hsMem, haFrame p hLow]

private def stableDescriptorReg {r : ℕ} (i : Fin r) : Prop :=
  i.val < 10 ∨ (27 ≤ i.val ∧ i.val ≤ 34)

private instance {r : ℕ} (i : Fin r) : Decidable (stableDescriptorReg i) := by
  unfold stableDescriptorReg
  infer_instance

private theorem descriptorConstants_transfer {x y : Data 50}
    (hc : EntryLevelConstants x)
    (h : ∀ i : Fin 50, 27 ≤ i.val → i.val ≤ 33 → y.regs i = x.regs i) :
    EntryLevelConstants y :=
  ⟨(h 27 (by decide) (by decide)).trans hc.hOne, (h 28 (by decide) (by decide)).trans hc.hZero,
    (h 29 (by decide) (by decide)).trans hc.hTwo, (h 30 (by decide) (by decide)).trans hc.hFour,
    (h 31 (by decide) (by decide)).trans hc.hFive, (h 32 (by decide) (by decide)).trans hc.hSix,
    (h 33 (by decide) (by decide)).trans hc.hSeven⟩

private theorem childDescriptorBank_const (i : Fin 50) (hlo : 27 ≤ i.val) (hhi : i.val ≤ 33) :
    childDescriptorBank i = descriptorBank i := by
  have hn (j : Fin 50) (hj : j.val < 27) : i ≠ j := by rintro rfl; omega
  simp [childDescriptorBank, hn 1 (by decide), hn 2 (by decide), hn 4 (by decide)]

private theorem descriptorRootReg_preserved :
    ∀ i : Fin 64, stableDescriptorReg i → (rootLevelsCode.rename descriptorBank).Preserves i := by decide

private theorem descriptorChooseReg_preserved :
    ∀ i : Fin 64, stableDescriptorReg i → (rootChooseChild.rename descriptorBank).Preserves i := by decide

private theorem childDescriptorReg_frame (i : Fin 64) (hi : stableDescriptorReg i) :
    (∀ j, childDescriptorBank j ≠ i) ∨
      ∃ j : Fin 50, childDescriptorBank j = i ∧ stableDescriptorReg j := by
  unfold stableDescriptorReg at hi
  have hi50 : i.val < 50 := by omega
  let k : Fin 50 := ⟨i.val, hi50⟩
  by_cases h : k = 1 ∨ k = 2 ∨ k = 4
  · left
    intro j hj
    simp only [childDescriptorBank] at hj
    split at hj
    · have := congrArg Fin.val hj
      omega
    split at hj
    · have := congrArg Fin.val hj
      omega
    split at hj
    · have := congrArg Fin.val hj
      omega
    have hjk : j = k := Fin.ext (congrArg (fun r : Fin 64 => r.val) hj)
    subst j
    tauto
  · right
    push Not at h
    exact ⟨k, by simp [childDescriptorBank, h.1, h.2.1, h.2.2, k, descriptorBank], hi⟩

theorem directEntryLevelWords_eq (b d : ℕ) :
    directEntryLevelWords b d = directEntryDescriptorWords b (d + 1) := rfl

set_option maxHeartbeats 1000000 in
/-- The builder emits the selected child's legacy descriptors and the root's split
descriptors at their respective strides. -/
theorem direct_entry_levels_execBounded {W L b d : ℕ} {row : DecodedNode}
    {left right : DecodedPath} {ν : Fin (2 ^ (d + 1))} {x : Data 64}
    (call : DirectEntryLevelsCall W L b d row left right ν x) :
    let branch := splitTerminalIndex d ν
    let child := if branch.1 then right else left
    let childEnd := x.regs 6 + directEntryChildWords b d
    let levelEnd := x.regs 6 + directEntryLevelWords b d
    ∃ y, ExecBounded W L directEntryLevelsCode x y (directEntryLevelsTime b d) ∧
      y.regs 55 = childEnd ∧ y.regs 10 = levelEnd ∧
      Block.HoldsList (x.regs 6) ((entryBranchLevels b d child branch.2).flatMap EntryLevel.words) y.mem ∧
      Block.HoldsList childEnd (directEntryRootLevels W (b + d) row branch.1) y.mem ∧
      FrameWords x y (x.regs 6) (directEntryLevelWords b d) ∧
      (∀ i : Fin 64, i.val < 10 ∨ (27 ≤ i.val ∧ i.val ≤ 34) → y.regs i = x.regs i) := by
  let branch := splitTerminalIndex d ν
  let child := if branch.1 then right else left
  let tree := x.regs 4
  let modBase := x.regs 5
  let dest := x.regs 6
  let childEnd := dest + directEntryChildWords b d
  let levelEnd := dest + directEntryLevelWords b d
  let sourceWords := nodeWorkspaceWords b (d + 1) + rootMaskSuffixSize b (d + 1)
  have hTreeFit : Fits W (tree + nodeWorkspaceWords b (d + 1)) := call.source_fit.of_le (by omega)
  have hTreeBound : tree + nodeWorkspaceWords b (d + 1) ≤ L := by
    have h := call.source_bound
    dsimp only [tree] at *
    omega
  have hpivotFit : Fits W row.pivot := call.numeric.geometry.of_le <|
    call.shape.2.1.le.trans ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨_, hLeft, hRight⟩ := root_point_cells call.source call.leftPoint_fit call.rightPoint_fit hpivotFit
  obtain ⟨a, ha, ⟨haStage, haNode, haOrdinal, haMem⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) (Fin.castAdd_injective 50 14)
      (rootChooseChild_bounded (x.comap descriptorBank) row ν call.constants
        call.bottom_reg call.top_reg rfl call.ordinal_reg call.numeric hLeft hRight hTreeFit hTreeBound)
  have haStage : a.regs 36 = b + d := haStage
  have haNode : a.regs 37 = directEntryChildBase tree b d branch.1 := haNode
  have haOrdinal : a.regs 40 = branch.2.val := haOrdinal
  have haMem : a.mem = x.mem := haMem
  let p := ((a.set 50 (a.regs 36)).set 51 (a.regs 40)).set 52 (a.regs 37)
  have hp : ExecBounded W L prepareChildBank a p 3 :=
    ExecBounded.copy.seq (ExecBounded.copy.seq ExecBounded.copy)
  have hpReg (i : Fin 64) (hi : stableDescriptorReg i) : p.regs i = x.regs i :=
    (hp.regs_eq ((by decide : ∀ k : Fin 64, stableDescriptorReg k → prepareChildBank.Preserves k) i hi)).trans
      (ha.regs_eq (descriptorChooseReg_preserved i hi))
  have hpMem : p.mem = x.mem := haMem
  have hpConst : EntryLevelConstants (p.comap childDescriptorBank) := by
    apply descriptorConstants_transfer call.constants
    intro i hLo hHi
    change p.regs (childDescriptorBank i) = x.regs (descriptorBank i)
    rw [childDescriptorBank_const i hLo hHi]
    exact hpReg _ (show stableDescriptorReg (descriptorBank i) from Or.inr ⟨hLo, hHi.trans (by decide)⟩)
  have hpTop : (p.comap childDescriptorBank).regs 1 = b + d := by
    change p.regs 50 = _
    simp (disch := decide) [p, haStage]
  have hpOrdinal : (p.comap childDescriptorBank).regs 2 = branch.2.val := by
    change p.regs 51 = _
    simp (disch := decide) [p, haOrdinal]
  have hpTree : (p.comap childDescriptorBank).regs 4 = directEntryChildBase tree b d branch.1 := by
    change p.regs 52 = _
    simp (disch := decide) [p, haNode]
  have hpBottom := (hpReg 0 (by decide)).trans call.bottom_reg
  have hpMod := hpReg 5 (by decide)
  have hpDest := hpReg 6 (by decide)
  have hNumChild : EntryLevelsFit W (b + d) := EntryLevelsFit.mono call.numeric (Nat.le_succ _)
  have hChildFit : Fits W childEnd := call.output_fit.of_le (by
    dsimp only [childEnd, dest, directEntryLevelWords]
    omega)
  have hChildBound : childEnd ≤ L := by
    have h := call.output_bound
    dsimp only [childEnd, dest, directEntryLevelWords] at *
    omega
  have hChildSepTree : DisjointWords dest (directEntryChildWords b d) tree
      (nodeWorkspaceWords b (d + 1)) := by
    have h := call.source_sep
    unfold DisjointWords at h ⊢
    unfold directEntryLevelWords at h
    dsimp only [tree, dest]
    omega
  have hChildSepMod : DisjointWords dest (directEntryChildWords b d) modBase (b + d + 1) := by
    have h := call.moduli_sep
    unfold DisjointWords at h ⊢
    unfold directEntryLevelWords at h
    dsimp only [modBase, dest]
    omega
  have hModChild : EntryModuliAt modBase (b + d) (p.comap childDescriptorBank).mem :=
    fun j hj => hpMem.symm ▸ call.moduli j (hj.trans (Nat.le_succ _))
  have hpSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right))
      (p.comap childDescriptorBank).mem := hpMem.symm ▸ call.source
  obtain ⟨c, hChildRun, ⟨hcEnd, _, hcWords, hcFrame, hcKeep⟩, hcFrameBank⟩ :=
    TreeMain.execBounded_rename_post childDescriptorBank_injective
      (direct_entry_child_levels_execBounded (L := L) (p.comap childDescriptorBank)
        ν call.shape hpSource hNumChild hpConst hpBottom hpTop hpMod hpDest hModChild
        (call.moduli_fit.of_le (by omega)) hChildFit hTreeFit
        (by have h := call.moduli_bound; change x.regs 5 + b + d + 1 ≤ L; omega) hChildBound hTreeBound
        hChildSepTree hChildSepMod hpOrdinal hpTree call.child_fit)
  have hcEnd : c.regs 10 = childEnd := hcEnd
  have hcWords : Block.HoldsList dest ((entryBranchLevels b d child branch.2).flatMap EntryLevel.words)
      c.mem := hcWords
  have hcFrame : FrameWords p c dest (directEntryChildWords b d) := hcFrame
  have hcReg (i : Fin 64) (hi : stableDescriptorReg i) : c.regs i = x.regs i := by
    apply Eq.trans _ (hpReg i hi)
    rcases childDescriptorReg_frame i hi with h | ⟨k, hk, h⟩
    · exact hcFrameBank _ h
    · rw [← hk]
      exact hcKeep _ h
  have hcSource : Block.HoldsList tree (wideRootWorkspaceWords W (.node row left right)) c.mem := by
    apply holds_list_of_disjoint_frame (hpMem.symm ▸ call.source) hcFrame
    rw [wideRootWorkspaceWords_length call.geometry]
    have h := call.source_sep
    unfold DisjointWords at h ⊢
    unfold directEntryLevelWords at h
    dsimp only [dest, tree]
    omega
  have hcMod : EntryModuliAt modBase (b + d + 1) c.mem := by
    intro j hj
    rw [hcFrame _ (outside_words_of_disjoint (lb := b + d + 2) ?_ (by omega)), hpMem, call.moduli j hj]
    have h := call.moduli_sep
    unfold DisjointWords at h ⊢
    unfold directEntryLevelWords at h
    dsimp only [dest, modBase]
    omega
  let q := (c.set 55 (c.regs 10)).set 12 (c.regs 10)
  have hq : ExecBounded W L prepareRootLevel c q 2 :=
    ExecBounded.copy.seq ExecBounded.copy
  have hqReg (i : Fin 64) (hi : stableDescriptorReg i) : q.regs i = x.regs i :=
    (hq.regs_eq ((by decide : ∀ k : Fin 64, stableDescriptorReg k → prepareRootLevel.Preserves k) i hi)).trans
      (hcReg i hi)
  have hq55 : q.regs 55 = childEnd := by simp [q, hcEnd]
  have hq12 : q.regs 12 = childEnd := by simp [q, hcEnd]
  have hqConst : EntryLevelConstants (q.comap descriptorBank) := by
    apply descriptorConstants_transfer call.constants
    intro i hLo hHi
    exact hqReg _ (show stableDescriptorReg (descriptorBank i) from Or.inr ⟨hLo, hHi.trans (by decide)⟩)
  have hEnd : childEnd + directEntryRootWords b d = levelEnd := by
    simp only [childEnd, levelEnd, directEntryLevelWords, Nat.add_assoc]
  have hRootSepTree : DisjointWords childEnd (directEntryRootWords b d) tree sourceWords := by
    have h := call.source_sep
    unfold DisjointWords at h ⊢
    rw [hEnd]
    change levelEnd ≤ tree ∨ tree + sourceWords ≤ dest at h
    dsimp only [childEnd]
    omega
  have hRootSepMod : DisjointWords childEnd (directEntryRootWords b d) modBase (b + d + 2) := by
    have h := call.moduli_sep
    unfold DisjointWords at h ⊢
    rw [hEnd]
    change levelEnd ≤ modBase ∨ modBase + (b + d + 2) ≤ dest at h
    dsimp only [childEnd]
    omega
  obtain ⟨z, hRootRun, ⟨hzEnd, hzWords, hzFrame⟩, hzBankFrame⟩ :=
    TreeMain.execBounded_rename_post (x := q) (Fin.castAdd_injective 50 14)
      (rootLevels_bounded (x := q.comap descriptorBank) (L := L) ν call.shape call.geometry hqConst
        ((hqReg 0 (by decide)).trans call.bottom_reg) ((hqReg 1 (by decide)).trans call.top_reg)
        (hqReg 4 (by decide)) ((hqReg 2 (by decide)).trans call.ordinal_reg)
        (hqReg 5 (by decide)) hq12 call.numeric hcSource hcMod call.leftPoint_fit call.rightPoint_fit
        call.loweringPoint_fit call.source_fit call.moduli_fit (hEnd.symm ▸ call.output_fit)
        call.source_bound call.moduli_bound (hEnd.symm ▸ call.output_bound) hRootSepTree hRootSepMod)
  have hzEnd : z.regs 12 = levelEnd := (show z.regs 12 = _ from hzEnd).trans hEnd
  have hz55 : z.regs 55 = childEnd := (hzBankFrame 55 (by decide)).trans hq55
  have hzFrame : FrameWords q z childEnd (directEntryRootWords b d) := hzFrame
  have hzChild : Block.HoldsList dest ((entryBranchLevels b d child branch.2).flatMap EntryLevel.words)
      z.mem := by
    apply holds_list_of_disjoint_frame (show Block.HoldsList dest _ q.mem from hcWords) hzFrame
    refine Or.inr ?_
    rw [entry_levels_words_length, entry_branch_levels_length]
    · rfl
    · dsimp only [child]
      split
      · exact call.shape.2.2.2
      · exact call.shape.2.2.1
  let y := z.set 10 (z.regs 12)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 10 12)) z y 1 := ExecBounded.copy
  have hRun : ExecBounded W L directEntryLevelsCode x y
      ((8 * d + 21) + (3 + (entryLevelsCost b d + (2 + ((8 * (d + 1) + 47 * (b + d) + 64) + 1))))) :=
    ha.seq (hp.seq (hChildRun.seq (hq.seq (hRootRun.seq hy))))
  refine ⟨y, hRun.mono (by unfold directEntryLevelsTime; omega),
    (hy.regs_eq (by decide)).trans hz55, (Data.set_regs_self ..).trans hzEnd,
    hzChild, hzWords, ?_, ?_⟩
  · intro addr hout
    have hChild : OutsideWords dest (directEntryChildWords b d) addr := by
      unfold OutsideWords at hout ⊢
      unfold directEntryLevelWords at hout
      dsimp only [dest]
      omega
    have hRoot : OutsideWords childEnd (directEntryRootWords b d) addr := by
      unfold OutsideWords at hout ⊢
      rw [hEnd]
      change addr < dest ∨ levelEnd ≤ addr at hout
      dsimp only [childEnd]
      omega
    exact (hzFrame addr hRoot).trans ((hcFrame addr hChild).trans (congrFun hpMem addr))
  · intro i hi
    have hi' : stableDescriptorReg i := hi
    have hFinal := (by decide : ∀ k : Fin 64, stableDescriptorReg k →
      (Code.op (.copy 10 12) : Code Basis.standard 64).Preserves k)
    exact (hy.regs_eq (hFinal i hi')).trans
      ((hRootRun.regs_eq (descriptorRootReg_preserved i hi')).trans (hqReg i hi'))

end DesignPIR.Lib.RTwoTime
