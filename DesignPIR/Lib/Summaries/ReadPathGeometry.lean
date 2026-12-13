import DesignPIR.Lib.Summaries.ReadPath
import DesignPIR.Lib.SummariesAlt.EmitPathGeometry
import DesignPIR.Lib.SummariesAlt.TraceDecodeAgreement
import DesignPIR.Lib.SummariesAlt.TraceGeometryAgreement

/-! Packed path validation followed by the arithmetic and geometry workspace writer. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.WordRAM RamKit

private theorem decodeNodePrefix_geometry {W base j start : ℕ} {mem : ℕ → ℕ} {row : DecodedNodePrefix}
    (h : decodeNodePrefix (fun p c => readField W base p c mem) j start = some row) :
    row.pivot < lagrangeWidth (j + 1) ∧ row.liftedAnswer < 2 ^ lagrangeWidth (j + 1) ∧
      row.leftAnswer < 2 ^ lagrangeWidth j ∧ row.rightAnswer < 2 ^ lagrangeWidth j := by
  have hlift := decodeNodePrefix_lifted_lt h
  rw [decodeNodePrefix_readChildState] at h
  split at h
  · rename_i hpass
    cases h
    exact ⟨hpass.1, hlift, readChildState_mask_lt .., readChildState_mask_lt ..⟩
  · contradiction

private theorem decodeNode_geometry {W base j start : ℕ} {mem : ℕ → ℕ} {row : DecodedNode}
    (h : decodeNode (fun p c => readField W base p c mem) j start = some row) :
    row.precedingStage = j ∧ row.lowerings.length = j ∧ row.pivot < lagrangeWidth (j + 1) ∧
      row.liftedAnswer < 2 ^ lagrangeWidth (j + 1) ∧
      row.leftAnswer < 2 ^ lagrangeWidth j ∧ row.rightAnswer < 2 ^ lagrangeWidth j := by
  let read := fun p c => readField W base p c mem
  change decodeNode read j start = some row at h
  rw [decodeNode_eq_parts] at h
  cases hf : decodeNodePrefix read j start with
  | none => simp [hf] at h
  | some front =>
    obtain ⟨hp, hLift, hlMask, hrMask⟩ := decodeNodePrefix_geometry hf
    cases hl : decodeLoweringRows read j (start + nodePrefixBits j) 0 j front.liftedAnswer with
    | none => simp [hf, hl] at h
    | some result =>
      obtain ⟨rows, answer⟩ := result
      cases ht : decodeNodeSuffix read j (start + nodePrefixBits j + nodeLoweringBits j) with
      | none => simp [hf, ht] at h
      | some tail =>
        simp [hf, hl, ht] at h
        subst row
        exact ⟨rfl, length_decodeLoweringRows hl, hp, hLift, hlMask, hrMask⟩

/-- The logical packed parser establishes the field bounds and child links used
by the geometry writer. -/
theorem decodePath_geometryWorkspace {W base jStar depth start : ℕ} {mem : ℕ → ℕ}
    {expected : Option ℕ} {path : DecodedPath}
    (hfit : expected.getD 0 < 2 ^ lagrangeWidth (jStar + depth))
    (h : decodePath (fun p c => readField W base p c mem) jStar depth start expected = some path) :
    GeometryWorkspace jStar depth path ∧ ∀ m, expected = some m → path.answerMask = m := by
  let read := fun p c => readField W base p c mem
  change decodePath read jStar depth start expected = some path at h
  induction depth generalizing start expected path with
  | zero =>
    change some (.terminal (expected.getD 0)) = some path at h
    cases h
    exact ⟨hfit, fun m hm => by rw [hm]; rfl⟩
  | succ depth ih =>
    let lStart := start + stageCodeLength (jStar + depth + 1)
    let rStart := lStart + traceCodeLength jStar depth
    change (decodeNode read (jStar + depth) start).bind (fun row =>
      if expected.all (· == row.finalAnswer) then
        (decodePath read jStar depth lStart (some row.leftAnswer)).bind (fun l =>
        (decodePath read jStar depth rStart (some row.rightAnswer)).bind (fun r =>
          some (.node row l r))) else none) = some path at h
    cases hn : decodeNode read (jStar + depth) start with
    | none => simp [hn] at h
    | some row =>
      rw [hn, Option.bind_some] at h
      split at h
      · rename_i hmatch
        obtain ⟨hj, hcount, hp, hLift, hlFit, hrFit⟩ := decodeNode_geometry hn
        cases hl : decodePath read jStar depth lStart (some row.leftAnswer) with
        | none => simp [hl] at h
        | some left =>
          rw [hl, Option.bind_some] at h
          cases hr : decodePath read jStar depth rStart (some row.rightAnswer) with
          | none => simp [hr] at h
          | some right =>
            rw [hr, Option.bind_some] at h
            cases h
            obtain ⟨hlShape, hlMask⟩ := ih (expected := some row.leftAnswer) hlFit hl
            obtain ⟨hrShape, hrMask⟩ := ih (expected := some row.rightAnswer) hrFit hr
            refine ⟨⟨hj, hcount, hp, hLift, (hlMask _ rfl).symm, (hrMask _ rfl).symm,
              hlShape, hrShape⟩, ?_⟩
            intro m hm
            rw [hm] at hmatch
            simpa [DecodedPath.answerMask] using (beq_iff_eq.mp hmatch).symm
      · contradiction

/-- Register inclusion for the parser in the combined caller. -/
def readPathGeometryPathBank : Fin 95 → Fin 99 := Fin.castLE (by decide)
private def readPathGeometryEmitBank : Fin 32 → Fin 99 := Fin.castLE (by decide)

private theorem readPathGeometryPathBank_inj : readPathGeometryPathBank.Injective := by decide
private theorem readPathGeometryEmitBank_inj : readPathGeometryEmitBank.Injective := by decide

private def readPathGeometrySave : Code Basis.standard 99 :=
  .seq (.op (.copy 95 91)) (.op (.const 98 1))

private def readPathGeometryPrep : Code Basis.standard 99 :=
  .seq (.op (.copy 0 95)) <|
  .seq (.op (.copy 1 96)) <|
  .seq (.op (.copy 2 97)) <|
  .seq (.op (.copy 3 87)) <|
  .seq (.op (.copy 4 88)) <|
  .op (.bin .sub 7 91 95)

/-- Validate a packed path and write its arithmetic and geometric data on success.
The path input registers are 86–91. Geometry and ancestry bases are
96 and 97. Register 94 is the validity flag. On success registers
5 and 6 give the root answer and shared position masks, and 90 and 91
give the advanced bit and workspace cursors. -/
def readPathGeometryCode : Code Basis.standard 99 :=
  .seq readPathGeometrySave <|
  .seq (readPathCode.rename readPathGeometryPathBank) <|
  .branch (.eq 94 98)
    (.seq readPathGeometryPrep (emitPathGeometryCode.rename readPathGeometryEmitBank))
    (.op (.copy 94 94))

/-- Select separate storage for the arithmetic, geometry, and ancestry blocks.
The ancestry allocation may reuse the parser's stack after parsing. -/
structure ReadPathGeometryInput (W L jStar depth : ℕ) (x : Data 99) : Prop where
  parser : ReadPathInput W L jStar depth (x.comap readPathGeometryPathBank)
  depth_pos : 0 < depth
  geometry_fits : Fits W (x.regs 96 + emitPathGeometryWords jStar depth)
  ancestry_fits : Fits W (x.regs 97 + 2 * depth)
  geometry_bound : x.regs 96 + emitPathGeometryWords jStar depth ≤ L
  ancestry_bound : x.regs 97 + 2 * depth ≤ L
  workspace_geometry : x.regs 91 + nodeWorkspaceWords jStar depth ≤ x.regs 96 ∨
    x.regs 96 + emitPathGeometryWords jStar depth ≤ x.regs 91
  workspace_ancestry : x.regs 91 + nodeWorkspaceWords jStar depth ≤ x.regs 97 ∨
    x.regs 97 + 2 * depth ≤ x.regs 91
  geometry_ancestry : x.regs 96 + emitPathGeometryWords jStar depth ≤ x.regs 97 ∨
    x.regs 97 + 2 * depth ≤ x.regs 96

/-- The packed reader used throughout validation and geometry emission. -/
def pathGeometryReader (W : ℕ) (x : Data 99) : TraceFieldReader :=
  fun p c => readField W (x.regs 89) p c x.mem

/-- A successful call stores both exact regions and outputs the two masks. -/
structure ReadPathGeometryResult (W jStar depth : ℕ) (x y : Data 99) : Prop where
  valid : y.regs 94 = (decodePath (pathGeometryReader W x) jStar depth (x.regs 90) none).isSome.toNat
  decoded : ∀ path, decodePath (pathGeometryReader W x) jStar depth (x.regs 90) none = some path →
    y.regs 5 = path.answerMask ∧ y.regs 6 = path.sharedMask ∧
    y.regs 90 = x.regs 90 + traceCodeLength jStar depth ∧
    y.regs 91 = x.regs 91 + nodeWorkspaceWords jStar depth ∧
    Block.HoldsList (x.regs 91) path.workspaceWords y.mem ∧
    Block.HoldsList (x.regs 96) (path.geometryWords jStar) y.mem
  outside : ∀ a, (a < x.regs 91 ∨ x.regs 91 + nodeWorkspaceWords jStar depth ≤ a) →
    (a < x.regs 86 ∨ x.regs 86 + 3 * pathDecodeTaskCount depth ≤ a) →
    (a < x.regs 96 ∨ x.regs 96 + emitPathGeometryWords jStar depth ≤ a) →
    (a < x.regs 97 ∨ x.regs 97 + 2 * depth ≤ a) → y.mem a = x.mem a

/-- Combined time including the branch and six register assignments for emission. -/
def readPathGeometryBudget (jStar depth : ℕ) : ℕ :=
  readPathBudget jStar depth + emitPathGeometryBudget jStar depth + 9

private theorem readPathGeometryPrep_exec {W L count : ℕ} (x : Data 99)
    (hcount : x.regs 91 = x.regs 95 + count) (hfit : Fits W count) :
    ∃ y, ExecBounded W L readPathGeometryPrep x y 6 ∧
      y.regs 0 = x.regs 95 ∧ y.regs 1 = x.regs 96 ∧ y.regs 2 = x.regs 97 ∧
      y.regs 3 = x.regs 87 ∧ y.regs 4 = x.regs 88 ∧ y.regs 7 = count ∧ y.mem = x.mem := by
  have hsub : x.regs 91 - x.regs 95 = count := by omega
  obtain ⟨y, hy, hrest⟩ :
      ∃ y, Exec W readPathGeometryPrep x y 6 ∧
        y.regs 0 = x.regs 95 ∧ y.regs 1 = x.regs 96 ∧ y.regs 2 = x.regs 97 ∧
        y.regs 3 = x.regs 87 ∧ y.regs 4 = x.regs 88 ∧ y.regs 7 = count ∧ y.mem = x.mem := by
    unfold readPathGeometryPrep
    wram_exec [hsub, hfit]
    wram_simp
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hrest⟩

/-- Validate and decode one packed path, then emit its geometry on acceptance. The code
preserves memory outside its arithmetic workspace, stack, geometry and ancestry regions. -/
theorem readPathGeometryCode_execBounded {W L jStar depth : ℕ} (x : Data 99)
    (call : ReadPathGeometryInput W L jStar depth x) :
    ∃ y, ExecBounded W L readPathGeometryCode x y (readPathGeometryBudget jStar depth) ∧
      ReadPathGeometryResult W jStar depth x y := by
  let a := (x.set 95 (x.regs 91)).set 98 1
  have hW : 0 < W := by have := call.parser.field_width; omega
  have ha : ExecBounded W L readPathGeometrySave x a 2 :=
    ExecBounded.copy.seq (ExecBounded.const (fits_one hW.ne'))
  have haBank : a.comap readPathGeometryPathBank = x.comap readPathGeometryPathBank := by
    apply Data.ext
    · funext i
      have h95 : readPathGeometryPathBank i ≠ 95 := by
        intro h
        have hh := congrArg Fin.val h
        change i.val = 95 at hh
        omega
      have h98 : readPathGeometryPathBank i ≠ 98 := by
        intro h
        have hh := congrArg Fin.val h
        change i.val = 98 at hh
        omega
      simp [Data.comap, a, h95, h98]
    · rfl
  have hParser : ∃ v,
      ExecBounded W L readPathCode (a.comap readPathGeometryPathBank) v (readPathBudget jStar depth) ∧
      ReadPathResult W jStar depth (a.comap readPathGeometryPathBank) v ∧
      v.regs 87 = jStar ∧ v.regs 88 = depth := by
    obtain ⟨v, hv, hr⟩ := readPathCode_execBounded (a.comap readPathGeometryPathBank) (haBank.symm ▸ call.parser)
    exact ⟨v, hv, hr,
      (hv.regs_eq (by decide)).trans (show a.regs 87 = jStar from call.parser.stage),
      (hv.regs_eq (by decide)).trans (show a.regs 88 = depth from call.parser.depth_eq)⟩
  obtain ⟨b, hb, ⟨hbResult, hbStage, hbDepth⟩, hbOutside⟩ :=
    TreeMain.execBounded_rename_post readPathGeometryPathBank_inj hParser
  rw [haBank] at hbResult
  let parsed := decodePath (pathGeometryReader W x) jStar depth (x.regs 90) none
  have hbValid : b.regs 94 = parsed.isSome.toNat := hbResult.valid
  have hbMem : ∀ p, (p < x.regs 91 ∨ x.regs 91 + nodeWorkspaceWords jStar depth ≤ p) →
      (p < x.regs 86 ∨ x.regs 86 + 3 * pathDecodeTaskCount depth ≤ p) → b.mem p = x.mem p :=
    hbResult.outside
  have hb95 : b.regs 95 = x.regs 91 := (hbOutside 95 (by decide)).trans rfl
  have hb96 : b.regs 96 = x.regs 96 := (hbOutside 96 (by decide)).trans rfl
  have hb97 : b.regs 97 = x.regs 97 := (hbOutside 97 (by decide)).trans rfl
  have hb98 : b.regs 98 = 1 := (hbOutside 98 (by decide)).trans rfl
  cases he : parsed with
  | none =>
    have hn : ¬(Cond.eq (94 : Fin 99) 98).Holds b := by simp [hbValid, hb98, he]
    let y := b.set 94 (b.regs 94)
    have ht : ExecBounded (B := Basis.standard) W L (.op (.copy 94 94)) b y 1 := ExecBounded.copy
    refine ⟨y, (ha.seq (hb.seq (ht.branch_neg hn))).mono (by unfold readPathGeometryBudget; omega),
      ⟨?_, ?_, fun p hw hs _ _ => hbMem p hw hs⟩⟩
    · exact hbValid
    · intro path hp
      change parsed = some path at hp
      rw [he] at hp
      contradiction
  | some path =>
    have hp : (Cond.eq (94 : Fin 99) 98).Holds b := by simp [hbValid, hb98, he]
    obtain ⟨hbBit, hbCursor, hbWords⟩ := hbResult.decoded path he
    change b.regs 91 = x.regs 91 + nodeWorkspaceWords jStar depth at hbCursor
    change Block.HoldsList (x.regs 91) path.workspaceWords b.mem at hbWords
    have hcount : b.regs 91 = b.regs 95 + nodeWorkspaceWords jStar depth := by rwa [hb95]
    have hwordFit : Fits W (x.regs 91 + nodeWorkspaceWords jStar depth) := call.parser.workspace_end_fit
    have hcountFit := hwordFit.of_le (Nat.le_add_left (nodeWorkspaceWords jStar depth) (x.regs 91))
    obtain ⟨c, hc, hc0, hc1, hc2, hc3, hc4, hc7, hcm⟩ :=
      readPathGeometryPrep_exec (L := L) b hcount hcountFit
    have hc0' := hc0.trans hb95
    have hc1' := hc1.trans hb96
    have hc2' := hc2.trans hb97
    have hc3' : c.regs 3 = jStar := hc3.trans hbStage
    have hc4' : c.regs 4 = depth := hc4.trans hbDepth
    have hshape : GeometryWorkspace jStar depth path :=
      (decodePath_geometryWorkspace (expected := none) (Nat.two_pow_pos _) he).1
    have hEmit : EmitPathGeometryCall W L jStar depth path (c.comap readPathGeometryEmitBank) := by
      refine ⟨hc3', hc4', hc7, call.depth_pos, hshape, ?_, call.parser.position_width,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change Block.HoldsList (c.regs 0) path.workspaceWords c.mem
        rwa [hc0', hcm]
      · change Fits W (c.regs 0 + nodeWorkspaceWords jStar depth)
        rwa [hc0']
      · change Fits W (c.regs 1 + emitPathGeometryWords jStar depth)
        rw [hc1']
        exact call.geometry_fits
      · change Fits W (c.regs 2 + 2 * depth)
        rw [hc2']
        exact call.ancestry_fits
      · change c.regs 0 + nodeWorkspaceWords jStar depth ≤ L
        rw [hc0']
        exact call.parser.workspace_end_bound
      · change c.regs 1 + emitPathGeometryWords jStar depth ≤ L
        rw [hc1']
        exact call.geometry_bound
      · change c.regs 2 + 2 * depth ≤ L
        rw [hc2']
        exact call.ancestry_bound
      · change c.regs 0 + nodeWorkspaceWords jStar depth ≤ c.regs 2 ∨
          c.regs 2 + 2 * depth ≤ c.regs 0
        rw [hc0', hc2']
        exact call.workspace_ancestry
      · change c.regs 0 + nodeWorkspaceWords jStar depth ≤ c.regs 1 ∨
          c.regs 1 + emitPathGeometryWords jStar depth ≤ c.regs 0
        rw [hc0', hc1']
        exact call.workspace_geometry
      · change c.regs 1 + emitPathGeometryWords jStar depth ≤ c.regs 2 ∨ c.regs 2 + 2 * depth ≤ c.regs 1
        rw [hc1', hc2']
        exact call.geometry_ancestry
    obtain ⟨y, hy, ⟨hy5, hy6, hyWords, hyMem⟩, hyr⟩ :=
      TreeMain.execBounded_rename_post readPathGeometryEmitBank_inj (emitPathGeometryCode_execBounded hEmit)
    change Block.HoldsList (c.regs 1) (path.geometryWords jStar) y.mem at hyWords
    rw [hc1'] at hyWords
    have hyMem' : ∀ p, (p < x.regs 96 ∨ x.regs 96 + emitPathGeometryWords jStar depth ≤ p) →
        (p < x.regs 97 ∨ x.regs 97 + 2 * depth ≤ p) → y.mem p = c.mem p := by
      intro p hg ha
      apply hyMem p
      · change p < c.regs 1 ∨ c.regs 1 + emitPathGeometryWords jStar depth ≤ p
        rwa [hc1']
      · change p < c.regs 2 ∨ c.regs 2 + 2 * depth ≤ p
        rwa [hc2']
    have hyWorkspace : Block.HoldsList (x.regs 91) path.workspaceWords y.mem := by
      refine hbWords.frame fun p hlo hhi => ?_
      rw [hshape.length_words] at hhi
      have hG := call.workspace_geometry
      have hA := call.workspace_ancestry
      rw [hyMem' p (by omega) (by omega), hcm]
    refine ⟨y, (ha.seq (hb.seq ((hc.seq hy).branch_pos hp))).mono (by unfold readPathGeometryBudget; omega),
      ⟨(hyr 94 (by decide)).trans ((hc.regs_eq (by decide)).trans hbValid), ?_, ?_⟩⟩
    · intro other ho
      change parsed = some other at ho
      rw [he, Option.some.injEq] at ho
      subst other
      exact ⟨hy5, hy6, (hyr 90 (by decide)).trans ((hc.regs_eq (by decide)).trans hbBit),
        (hyr 91 (by decide)).trans ((hc.regs_eq (by decide)).trans hbCursor), hyWorkspace, hyWords⟩
    · intro p hw hs hg har
      rw [hyMem' p hg har, hcm, hbMem p hw hs]

/-- For a packed fixed-length slice, the output flag identifies canonical labels
and the accepted data follows the frozen label's answer, share, and geometry. -/
theorem ReadPathGeometryResult.packedCandidate {W j jStar : ℕ} {x y : Data 99}
    {labels : TruncationLabels j jStar} (result : ReadPathGeometryResult W jStar (j - jStar) x y)
    (construction : TruncationConstruction labels) (hvalid : construction.Valid)
    (hnodes : construction.UsesNodes canonicalNodeChoice) (hj : jStar < j)
    (hW : 0 < W) (prev code rest : List Bool) (hstart : x.regs 90 = prev.length)
    (hlen : code.length = pathCodeLength j jStar)
    (hpack : Block.HoldsList (x.regs 89) (pack W (bitsOfList (prev ++ code ++ rest))) x.mem) :
    (y.regs 94 = 1 ↔ ∃ η : Fin labels.count, code = pathCode construction η) ∧
      ∀ η : Fin labels.count, code = pathCode construction η →
        y.regs 5 = finsetPositionMask (labels.path η).answerSet ∧
        y.regs 6 = finsetPositionMask (labels.path η).sharedPositions ∧
        Block.HoldsList (x.regs 91) (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords y.mem ∧
        Block.HoldsList (x.regs 96)
          ((List.ofFn fun ν => finsetPositionMask ((labels.path η).terminalAnswerSet ν)) ++
            (List.ofFn fun ν => List.ofFn fun u => ((labels.path η).terminalEmbedding ν u).val).flatten) y.mem := by
  have hchar (path : DecodedPath) :
      decodePath (pathGeometryReader W x) jStar (j - jStar) (x.regs 90) none = some path ↔
        ∃ η : Fin labels.count, code = pathCode construction η ∧
          path = decodedPathOfTrace (j - jStar) (construction.label η).val := by
    change decodePath (fun p c => readField W (x.regs 89) p c x.mem) jStar (j - jStar)
      (x.regs 90) none = some path ↔ _
    rw [hstart]
    exact decodePath_packed_candidate construction hvalid hnodes hj hW prev code rest hlen hpack path
  have hparse (η : Fin labels.count) (h : code = pathCode construction η) :
      decodePath (pathGeometryReader W x) jStar (j - jStar) (x.regs 90) none =
        some (decodedPathOfTrace (j - jStar) (construction.label η).val) :=
    (hchar _).2 ⟨η, h, rfl⟩
  refine ⟨?_, ?_⟩
  · constructor
    · intro hflag
      have h := result.valid
      rw [hflag] at h
      cases hp : decodePath (pathGeometryReader W x) jStar (j - jStar) (x.regs 90) none with
      | none => simp [hp] at h
      | some path =>
        obtain ⟨η, h, _⟩ := (hchar path).1 hp
        exact ⟨η, h⟩
    · rintro ⟨η, h⟩
      rw [result.valid, hparse η h]
      rfl
  · intro η h
    obtain ⟨hr, hs, _, _, hw, hg⟩ := result.decoded _ (hparse η h)
    obtain ⟨hr', hs', hg'⟩ := decodedPathOfLabel_geometry construction hvalid η
    exact ⟨hr.trans hr', hs.trans hs', hw, hg' ▸ hg⟩

end DesignPIR.Lib.Summaries
