import DesignPIR.Lib.TreeServers.ComponentDecode
import DesignPIR.Lib.TreeServers.DescriptorNormalize
import DesignPIR.Lib.TreeServers.PathRecords
import DesignPIR.Lib.Summaries.ReadPathGeometry
import DesignPIR.Lib.TreeMain.CanonicalLeaf

/-! Normalize the decoded component rows into the descriptor stream read by the tree server. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

private abbrev decodeBank : Fin 13 → Fin 15 := Fin.castAdd 2

private def normalizeBank (i : Fin 6) : Fin 15 := ⟨3 + i.val, by omega⟩

private theorem normalizeBank_injective : Function.Injective normalizeBank := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp only [normalizeBank] at h'
  omega

private def setPathRowBases (index : ℕ) : Code Basis.standard 15 :=
  .seq (.op (.const 3 (6 * index))) <|
  .seq (.op (.bin .add 5 14 3)) <|
  .seq (.op (.bin .add 3 2 3)) <|
  .seq (.op (.const 4 (5 * index))) (.op (.bin .add 4 13 4))

private def normalizePathRow (index : ℕ) : Code Basis.standard 15 :=
  .seq (setPathRowBases index) (descriptorNormalizeCode.rename normalizeBank)

/-- Read component rows at register 2 and geometry headers at register 13. Write the
consecutive six-word descriptors at register 14 in the same root-to-leaf order. -/
def normalizeComponentPathsCode : ℕ → Code Basis.standard 15
  | 0 => .op (.copy 2 2)
  | count + 1 => .seq (normalizePathRow count) (normalizeComponentPathsCode count)

/-- Decode the slot in register 1, then normalize each decoded pair. -/
def componentPathsCode (jStar count : ℕ) : Code Basis.standard 15 :=
  .seq ((componentDecodeCode jStar count).rename decodeBank) (normalizeComponentPathsCode count)

def normalizeComponentPathsTime (count : ℕ) : ℕ := 45 * count + 1

def componentPathsTime (count : ℕ) : ℕ :=
  componentDecodeTime count + normalizeComponentPathsTime count

private structure PathBases (x : Data 15) (component geometry output : ℕ) : Prop where
  componentReg : x.regs 2 = component
  geometryReg : x.regs 13 = geometry
  outputReg : x.regs 14 = output

private theorem setPathRowBases_exec {W L index : ℕ} {x : Data 15}
    (hc : Fits W (x.regs 2 + 6 * index)) (hg : Fits W (x.regs 13 + 5 * index))
    (ho : Fits W (x.regs 14 + 6 * index)) :
    ∃ y, ExecBounded W L (setPathRowBases index) x y 5 ∧
      PathBases y (x.regs 2) (x.regs 13) (x.regs 14) ∧
      y.regs 3 = x.regs 2 + 6 * index ∧ y.regs 4 = x.regs 13 + 5 * index ∧
      y.regs 5 = x.regs 14 + 6 * index ∧ y.mem = x.mem := by
  have hc0 := hc.of_le (Nat.le_add_left (6 * index) (x.regs 2))
  have hg0 := hg.of_le (Nat.le_add_left (5 * index) (x.regs 13))
  obtain ⟨y, hy, hpost⟩ : ∃ y, ExecWithin W (setPathRowBases index) x y 5 ∧
      PathBases y (x.regs 2) (x.regs 13) (x.regs 14) ∧
      y.regs 3 = x.regs 2 + 6 * index ∧ y.regs 4 = x.regs 13 + 5 * index ∧
      y.regs 5 = x.regs 14 + 6 * index ∧ y.mem = x.mem := by
    unfold setPathRowBases
    wram_exec []
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by simp [setPathRowBases, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy, hpost⟩

/-- The three contiguous buffers for the component rows, geometry headers and descriptors.
The position rows can be anywhere outside the two written buffers. -/
structure ComponentPathBuffers (W L count component geometry output : ℕ) : Prop where
  componentFits : Fits W (component + 6 * count)
  geometryFits : Fits W (geometry + 5 * count)
  outputFits : Fits W (output + 6 * count)
  componentBound : component + 6 * count ≤ L
  geometryBound : geometry + 5 * count ≤ L
  outputBound : output + 6 * count ≤ L
  componentGeometry : component + 6 * count ≤ geometry ∨ geometry + 5 * count ≤ component
  componentOutput : component + 6 * count ≤ output ∨ output + 6 * count ≤ component
  geometryOutput : geometry + 5 * count ≤ output ∨ output + 6 * count ≤ geometry

private theorem ComponentPathBuffers.of_succ {W L count c g o : ℕ}
    (h : ComponentPathBuffers W L (count + 1) c g o) :
    ComponentPathBuffers W L count c g o :=
  ⟨h.componentFits.of_le (by omega), h.geometryFits.of_le (by omega), h.outputFits.of_le (by omega),
   by have := h.componentBound; omega, by have := h.geometryBound; omega,
   by have := h.outputBound; omega, h.componentGeometry.imp (by omega) (by omega),
   h.componentOutput.imp (by omega) (by omega), h.geometryOutput.imp (by omega) (by omega)⟩

private theorem normalizePathRow_exec {W L index c g o : ℕ} {x : Data 15}
    {component : Fin 6 → ℕ} {geometry : DescriptorGeometry}
    (hbase : PathBases x c g o) (hbuf : ComponentPathBuffers W L (index + 1) c g o)
    (hcomponent : ∀ i : Fin 6, x.mem (c + 6 * index + i.val) = component i)
    (hgeometry : Block.HoldsList (g + 5 * index) geometry.words x.mem)
    (hvalid : geometry.valid = 1) :
    ∃ y, ExecBounded W L (normalizePathRow index) x y 45 ∧ PathBases y c g o ∧
      Block.HoldsList (o + 6 * index) (descriptorWords component geometry) y.mem ∧
      ∀ a, a < o + 6 * index ∨ o + 6 * (index + 1) ≤ a → y.mem a = x.mem a := by
  obtain ⟨a, ha, haBase, ha3, ha4, ha5, haMem⟩ := setPathRowBases_exec (L := L) (index := index)
    (by rw [hbase.componentReg]; exact hbuf.componentFits.of_le (by omega))
    (by rw [hbase.geometryReg]; exact hbuf.geometryFits.of_le (by omega))
    (by rw [hbase.outputReg]; exact hbuf.outputFits.of_le (by omega))
  have hc : (a.comap normalizeBank).regs 0 = c + 6 * index := ha3.trans (by rw [hbase.componentReg])
  have hg : (a.comap normalizeBank).regs 1 = g + 5 * index := ha4.trans (by rw [hbase.geometryReg])
  have ho : (a.comap normalizeBank).regs 2 = o + 6 * index := ha5.trans (by rw [hbase.outputReg])
  have hm : (a.comap normalizeBank).mem = x.mem := haMem
  have hcall : DescriptorNormalizeCall W L component geometry (a.comap normalizeBank) := {
    componentRow := by simpa only [hc, hm] using hcomponent
    geometryRow := by simpa only [hg, hm] using hgeometry
    componentBound := by rw [hc]; have := hbuf.componentBound; omega
    geometryBound := by rw [hg]; have := hbuf.geometryBound; omega
    outputBound := by rw [ho]; have := hbuf.outputBound; omega
    componentFits := by rw [hc]; exact hbuf.componentFits.of_le (by omega)
    geometryFits := by rw [hg]; exact hbuf.geometryFits.of_le (by omega)
    outputFits := by rw [ho]; exact hbuf.outputFits.of_le (by omega)
    componentSeparate := by rw [hc, ho]; exact hbuf.componentOutput.imp (by omega) (by omega)
    geometrySeparate := by rw [hg, ho]; exact hbuf.geometryOutput.imp (by omega) (by omega) }
  obtain ⟨y, hy, ⟨_, _, _, _, hyOut, _, hyMem⟩, hyRegs⟩ :=
    TreeMain.execBounded_rename_post normalizeBank_injective (descriptor_normalize_code_execBounded hcall)
  refine ⟨y, ha.seq hy, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hyRegs 2 (by decide)).trans (haBase.componentReg.trans hbase.componentReg)
  · exact (hyRegs 13 (by decide)).trans (haBase.geometryReg.trans hbase.geometryReg)
  · exact (hyRegs 14 (by decide)).trans (haBase.outputReg.trans hbase.outputReg)
  · simpa only [ho, Data.comap_mem] using hyOut hvalid
  · intro p hp
    rw [← hm]
    apply hyMem
    rw [ho]
    exact hp.imp id (by omega)

/-- Normalize a contiguous collection of valid decoded pairs. Only the destination rows
are written. The inputs and all other memory stay available for later calls. -/
theorem normalize_component_paths_execBounded {W L count : ℕ} {x : Data 15}
    (components : Fin count → Fin 6 → ℕ) (geometries : Fin count → DescriptorGeometry)
    (hbuf : ComponentPathBuffers W L count (x.regs 2) (x.regs 13) (x.regs 14))
    (hc : ∀ (i : Fin count) (tag : Fin 6), x.mem (x.regs 2 + 6 * i.val + tag.val) = components i tag)
    (hg : ∀ i : Fin count, Block.HoldsList (x.regs 13 + 5 * i.val) (geometries i).words x.mem)
    (hv : ∀ i, (geometries i).valid = 1) :
    ∃ y, ExecBounded W L (normalizeComponentPathsCode count) x y (normalizeComponentPathsTime count) ∧
      y.regs 2 = x.regs 2 ∧ y.regs 13 = x.regs 13 ∧ y.regs 14 = x.regs 14 ∧
      (∀ i : Fin count, Block.HoldsList (x.regs 14 + 6 * i.val)
        (descriptorWords (components i) (geometries i)) y.mem) ∧
      ∀ a, a < x.regs 14 ∨ x.regs 14 + 6 * count ≤ a → y.mem a = x.mem a := by
  induction count generalizing x with
  | zero =>
    refine ⟨x, ?_, rfl, rfl, rfl, (fun i => i.elim0), fun _ _ => rfl⟩
    simpa only [normalizeComponentPathsCode, normalizeComponentPathsTime, Nat.mul_zero, Nat.zero_add,
      Data.set, Function.update_eq_self] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 2) (s := 2))
  | succ count ih =>
    let i := Fin.last count
    obtain ⟨a, ha, hab, haRow, haMem⟩ := normalizePathRow_exec (index := count)
      ⟨rfl, rfl, rfl⟩ hbuf (hc i) (hg i) (hv i)
    have hac (j : Fin count) (tag : Fin 6) :
        a.mem (a.regs 2 + 6 * j.val + tag.val) = components j.castSucc tag := by
      rw [hab.componentReg, haMem]
      · exact hc j.castSucc tag
      · have hj := j.isLt
        have ht := tag.isLt
        exact hbuf.componentOutput.imp (by omega) (by omega)
    have hag (j : Fin count) :
        Block.HoldsList (a.regs 13 + 5 * j.val) (geometries j.castSucc).words a.mem := by
      intro k
      have hk : k.val < 5 := k.isLt
      change a.mem (a.regs 13 + 5 * j.val + k.val) = _
      rw [hab.geometryReg, haMem]
      · exact hg j.castSucc k
      · have hj := j.isLt
        exact hbuf.geometryOutput.imp (by omega) (by omega)
    have habuf : ComponentPathBuffers W L count (a.regs 2) (a.regs 13) (a.regs 14) := by
      rw [hab.componentReg, hab.geometryReg, hab.outputReg]
      exact hbuf.of_succ
    obtain ⟨y, hy, hyc, hyg, hyo, hyRows, hyMem⟩ := ih
      (fun j => components j.castSucc) (fun j => geometries j.castSucc) habuf hac hag
      (fun j => hv j.castSucc)
    refine ⟨y, (ha.seq hy).mono (by simp [normalizeComponentPathsTime]; omega),
      hyc.trans hab.componentReg, hyg.trans hab.geometryReg, hyo.trans hab.outputReg, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro k
        change y.mem (x.regs 14 + 6 * count + k.val) = _
        rw [hyMem]
        · exact haRow k
        · rw [hab.outputReg]
          exact Or.inr (Nat.le_add_right ..)
      · rw [← hab.outputReg]
        exact hyRows k
    · intro p hp
      refine (hyMem p ?_).trans (haMem p ?_)
      · rw [hab.outputReg]
        exact hp.imp id (by omega)
      · exact hp.imp (by omega) id

/-- Execute the component decoder and descriptor normalizer. The geometry headers
must describe valid path labels for the decoded slot. The two written buffers
are disjoint from the headers. -/
theorem component_paths_code_execBounded {W L J jStar count : ℕ} {x : Data 15}
    (geometries : Fin count → DescriptorGeometry)
    (hJ : x.regs 0 = J) (hStage : count * jStar ≤ J) (hFitJ : Fits W J)
    (hSlot : x.regs 1 < 2 ^ componentBits J jStar count)
    (hFit : Fits W (2 ^ componentBits J jStar count))
    (hbuf : ComponentPathBuffers W L count (x.regs 2) (x.regs 13) (x.regs 14))
    (hg : ∀ i : Fin count, Block.HoldsList (x.regs 13 + 5 * i.val) (geometries i).words x.mem)
    (hv : ∀ i, (geometries i).valid = 1) :
    ∃ y, ExecBounded W L (componentPathsCode jStar count) x y (componentPathsTime count) ∧
      y.regs 2 = x.regs 2 ∧ y.regs 13 = x.regs 13 ∧ y.regs 14 = x.regs 14 ∧
      (∀ i : Fin count, Block.HoldsList (x.regs 14 + 6 * i.val)
        (descriptorWords (componentRow J jStar i.val
          (componentPairDigit J jStar count (x.regs 1) i)) (geometries i)) y.mem) ∧
      ∀ a, (a < x.regs 2 ∨ x.regs 2 + 6 * count ≤ a) →
        (a < x.regs 14 ∨ x.regs 14 + 6 * count ≤ a) → y.mem a = x.mem a := by
  let components (i : Fin count) :=
    componentRow J jStar i.val (componentPairDigit J jStar count (x.regs 1) i)
  obtain ⟨a, ha, ⟨_, _, hac, hacRows, haMem⟩, haRegs⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 13 2)
      (componentDecodeCode_execBounded (x := x.comap decodeBank)
        hJ hStage hFitJ hSlot hFit hbuf.componentBound hbuf.componentFits)
  have hag := haRegs 13 (by decide)
  have hao := haRegs 14 (by decide)
  change a.regs 2 = x.regs 2 at hac
  change ∀ a₀, a₀ < x.regs 2 ∨ x.regs 2 + 6 * count ≤ a₀ → a.mem a₀ = x.mem a₀ at haMem
  have hah : ∀ i : Fin count, Block.HoldsList (a.regs 13 + 5 * i.val) (geometries i).words a.mem := by
    intro i
    rw [hag]
    apply (hg i).frame
    intro p hlo hhi
    have hlen : (geometries i).words.length = 5 := rfl
    rw [hlen] at hhi
    have hi := i.isLt
    exact haMem p (hbuf.componentGeometry.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
  have habuf : ComponentPathBuffers W L count (a.regs 2) (a.regs 13) (a.regs 14) := by
    rwa [hac, hag, hao]
  obtain ⟨y, hy, hyc, hyg, hyo, hyRows, hyMem⟩ := normalize_component_paths_execBounded
    components geometries habuf (fun i tag => by rw [hac]; exact hacRows i tag) hah hv
  refine ⟨y, ha.seq hy, hyc.trans hac, hyg.trans hag, hyo.trans hao, ?_, ?_⟩
  · rw [← hao]
    exact hyRows
  · intro p hpc hpo
    exact (hyMem p (hao.symm ▸ hpo)).trans (haMem p hpc)

/-- Interpret consecutive normalized descriptors as the direct record reader's
stream. A fitted position row may be shared by several descriptors. -/
theorem forward_record_stream_of_component_rows {W L base : ℕ} {mem : ℕ → ℕ}
    (steps : List ForwardRecordStep) (components : Fin steps.length → Fin 6 → ℕ)
    (geometries : Fin steps.length → DescriptorGeometry)
    (hfit : Fits W (base + 6 * steps.length)) (hbound : base + 6 * steps.length ≤ L)
    (hrows : ∀ i : Fin steps.length, Block.HoldsList (base + 6 * i.val)
      (descriptorWords (components i) (geometries i)) mem)
    (hwords : ∀ i : Fin steps.length,
      descriptorWords (components i) (geometries i) = steps[i.val].descriptor.words)
    (hgeometry : ∀ i : Fin steps.length,
      FittedRecordDescriptor W L steps[i.val].descriptor steps[i.val].positions mem) :
    ForwardRecordStream W L base mem steps := by
  intro i
  have hi := i.isLt
  exact ⟨hwords i ▸ hrows i, hfit.of_le (by omega), by omega, hgeometry i⟩

/-- Exact stream output with the fitted position rows framed across the two writes. -/
theorem component_paths_forward_stream_execBounded {W L J jStar : ℕ} {x : Data 15}
    (steps : List ForwardRecordStep) (geometries : Fin steps.length → DescriptorGeometry)
    (hJ : x.regs 0 = J) (hStage : steps.length * jStar ≤ J) (hFitJ : Fits W J)
    (hSlot : x.regs 1 < 2 ^ componentBits J jStar steps.length)
    (hFit : Fits W (2 ^ componentBits J jStar steps.length))
    (hbuf : ComponentPathBuffers W L steps.length (x.regs 2) (x.regs 13) (x.regs 14))
    (hg : ∀ i : Fin steps.length, Block.HoldsList (x.regs 13 + 5 * i.val) (geometries i).words x.mem)
    (hv : ∀ i, (geometries i).valid = 1)
    (hwords : ∀ i : Fin steps.length,
      descriptorWords (componentRow J jStar i.val
        (componentPairDigit J jStar steps.length (x.regs 1) i)) (geometries i) =
        steps[i.val].descriptor.words)
    (hgeometry : ∀ i : Fin steps.length,
      FittedRecordDescriptor W L steps[i.val].descriptor steps[i.val].positions x.mem)
    (hpositionFrame : ∀ (i : Fin steps.length) (k : ℕ), k < steps[i.val].descriptor.positionCount →
      let a := steps[i.val].descriptor.geometry + k
      (a < x.regs 2 ∨ x.regs 2 + 6 * steps.length ≤ a) ∧
        (a < x.regs 14 ∨ x.regs 14 + 6 * steps.length ≤ a)) :
    ∃ y, ExecBounded W L (componentPathsCode jStar steps.length) x y
      (componentPathsTime steps.length) ∧ y.regs 14 = x.regs 14 ∧
      ForwardRecordStream W L (x.regs 14) y.mem steps ∧
      ∀ a, (a < x.regs 2 ∨ x.regs 2 + 6 * steps.length ≤ a) →
        (a < x.regs 14 ∨ x.regs 14 + 6 * steps.length ≤ a) → y.mem a = x.mem a := by
  obtain ⟨y, hy, _, _, hyo, hyRows, hyMem⟩ :=
    component_paths_code_execBounded geometries hJ hStage hFitJ hSlot hFit hbuf hg hv
  refine ⟨y, hy, hyo, forward_record_stream_of_component_rows steps _ _ hbuf.outputFits
    hbuf.outputBound hyRows hwords ?_, hyMem⟩
  intro i
  refine { hgeometry i with geometry_mem := ?_ }
  intro k hk
  obtain ⟨hc, ho⟩ := hpositionFrame i k hk
  rw [hyMem _ hc ho]
  exact (hgeometry i).geometry_mem k hk

/-- A decoded canonical pair has precisely the two component fields used by the
normalized descriptor. The path field is consumed by the geometry decoder. -/
theorem descriptor_words_canonical_pair {n J jStar level j : ℕ} (u : TreeBuild.TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((TreeBuild.configuration tower trunc hStar).stage j hj).labels)
    (base : ℕ) :
    let cfg := TreeBuild.configuration tower trunc hStar
    let desc := normalizedRecordDescriptor u.letterCoord p base
    descriptorWords (componentRow J jStar level (cfg.pairCoord hj u.letterCoord p).val)
      ⟨1, desc.sharedMask, desc.recordWidth, base, desc.positionCount⟩ = desc.words := by
  dsimp only
  have hShared := (canonicalComponentPair_split u tower trunc hStar hj p).2
  have hm := alphabet_bits_eq J jStar level
  rw [shared_word_code_eq_digits,
    TwoBuild.listCode_binaryDigits_of_lt (packedSharedCode u.letterCoord _ p.2).isLt] at hShared
  simp [descriptorWords, componentRow, normalizedRecordDescriptor, RecordDescriptor.words, ← hm, hShared]

open Summaries

private abbrev pathGeometryBank : Fin 99 → Fin 104 := Fin.castAdd 5

private def setGeometryHeader : Code Basis.standard 104 :=
  .seq (.op (.const 100 1)) <|
  .seq (.op (.bin .add 101 87 88)) <|
  .seq (.op (.bin .add 101 101 100)) <|
  .seq (.op (.bin .shiftLeft 101 100 101)) <|
  .seq (.op (.bin .sub 101 101 100)) <|
  .seq (.op (.bin .shiftLeft 102 100 88)) <|
  .seq (.op (.bin .add 102 96 102)) <|
  .seq (.op (.bin .add 103 87 100)) <|
  .seq (.op (.bin .shiftLeft 103 100 103)) <|
  .seq (.op (.bin .sub 103 103 100)) (.op (.bin .shiftLeft 103 103 88))

private def geometryHeaderSources : List (Fin 104) := [100, 6, 101, 102, 103]

private def storeGeometryHeader : Code Basis.standard 104 :=
  storeRegistersCode 99 100 geometryHeaderSources

/-- Decode and emit geometry with the native guarded reader, then write a normalized
geometry header at the address in slot 99. The validity flag is 94. Path inputs are
in slots 86–91, with geometry and ancestry bases in slots 96 and 97. -/
def readComponentGeometryCode : Code Basis.standard 104 :=
  .seq (readPathGeometryCode.rename pathGeometryBank) <|
    .seq (.op (.const 100 0)) <|
      .branch (.eq 94 100) (.op (.store 99 100)) (.seq setGeometryHeader storeGeometryHeader)

def readComponentGeometryTime (jStar depth : ℕ) : ℕ :=
  readPathGeometryBudget jStar depth + (1 + ((11 + 11) + 2))

def componentGeometryHeader (jStar depth base sharedMask : ℕ) : DescriptorGeometry :=
  ⟨1, sharedMask, lagrangeWidth (jStar + depth), base + 2 ^ depth,
    2 ^ depth * lagrangeWidth jStar⟩

/-- The header is separate from the emitted preorder and geometry, which remain
available for the terminal functional and the packed-record reader. -/
structure ReadComponentGeometrySpace (W L jStar depth : ℕ) (x : Data 104) : Prop where
  reader : ReadPathGeometryInput W L jStar depth (x.comap pathGeometryBank)
  headerFits : Fits W (x.regs 99 + 5)
  headerBound : x.regs 99 + 5 ≤ L
  headerGeometry : x.regs 99 + 5 ≤ x.regs 96 ∨
    x.regs 96 + emitPathGeometryWords jStar depth ≤ x.regs 99
  headerWorkspace : x.regs 99 + 5 ≤ x.regs 91 ∨
    x.regs 91 + nodeWorkspaceWords jStar depth ≤ x.regs 99

/-- The exact result of the guarded path and header write. The success data includes the
preorder, which can be reused for later contractions. -/
structure ReadComponentGeometryResult (W jStar depth : ℕ) (x y : Data 104) : Prop where
  valid : y.regs 94 = (decodePath (pathGeometryReader W (x.comap pathGeometryBank))
    jStar depth (x.regs 90) none).isSome.toNat
  headerFlag : y.mem (x.regs 99) = y.regs 94
  decoded : ∀ path, decodePath (pathGeometryReader W (x.comap pathGeometryBank))
    jStar depth (x.regs 90) none = some path →
    y.regs 5 = path.answerMask ∧ y.regs 6 = path.sharedMask ∧
    y.regs 90 = x.regs 90 + traceCodeLength jStar depth ∧
    y.regs 91 = x.regs 91 + nodeWorkspaceWords jStar depth ∧
    Block.HoldsList (x.regs 91) path.workspaceWords y.mem ∧
    Block.HoldsList (x.regs 96) (path.geometryWords jStar) y.mem ∧
    Block.HoldsList (x.regs 99) (componentGeometryHeader jStar depth (x.regs 96) path.sharedMask).words y.mem
  outside : ∀ p, (p < x.regs 91 ∨ x.regs 91 + nodeWorkspaceWords jStar depth ≤ p) →
    (p < x.regs 86 ∨ x.regs 86 + 3 * pathDecodeTaskCount depth ≤ p) →
    (p < x.regs 96 ∨ x.regs 96 + emitPathGeometryWords jStar depth ≤ p) →
    (p < x.regs 97 ∨ x.regs 97 + 2 * depth ≤ p) →
    (p < x.regs 99 ∨ x.regs 99 + 5 ≤ p) → y.mem p = x.mem p

private theorem setGeometryHeader_exec {W L jStar depth : ℕ} {x : Data 104}
    (hStage : x.regs 87 = jStar) (hDepth : x.regs 88 = depth)
    (hwidth : lagrangeWidth (jStar + depth) < W)
    (hfits : Fits W (x.regs 96 + emitPathGeometryWords jStar depth))
    (hheader : Fits W (x.regs 99 + 5)) :
    ∃ y, ExecBounded W L setGeometryHeader x y 11 ∧
      y.regs 100 = 1 ∧ y.regs 99 = x.regs 99 ∧
      geometryHeaderSources.map y.regs =
        (componentGeometryHeader jStar depth (x.regs 96) (x.regs 6)).words ∧ y.mem = x.mem := by
  have h1 := hheader.of_le (show 1 ≤ x.regs 99 + 5 by omega)
  have hroot : Fits W (2 ^ (jStar + depth + 1)) := by
    have he : 2 ^ (jStar + depth + 1) = lagrangeWidth (jStar + depth) + 1 := by
      unfold lagrangeWidth
      exact (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    rw [he]
    exact (Nat.succ_le_of_lt hwidth).trans_lt Nat.lt_two_pow_self
  have hrootIndex := hroot.of_le (Nat.lt_two_pow_self (n := jStar + depth + 1)).le
  have hstage := hrootIndex.of_le (Nat.le_succ _)
  have hcutoffIndex := hrootIndex.of_le (show jStar + 1 ≤ jStar + depth + 1 by omega)
  have hcutoff := hroot.of_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show jStar + 1 ≤ jStar + depth + 1 by omega))
  have hrWidth := hroot.of_le (Nat.sub_le _ 1)
  have htWidth := hcutoff.of_le (Nat.sub_le _ 1)
  have hb : Fits W (x.regs 96 + 2 ^ depth) := hfits.of_le (by unfold emitPathGeometryWords; omega)
  have hd := hb.of_le (Nat.le_add_left _ _)
  have hc : Fits W (2 ^ depth * (2 ^ (jStar + 1) - 1)) := by
    change Fits W (2 ^ depth * lagrangeWidth jStar)
    unfold emitPathGeometryWords at hfits
    exact hfits.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  obtain ⟨y, hy, hpost⟩ : ∃ y, ExecWithin W setGeometryHeader x y 11 ∧
      y.regs 100 = 1 ∧ y.regs 99 = x.regs 99 ∧
      geometryHeaderSources.map y.regs =
        (componentGeometryHeader jStar depth (x.regs 96) (x.regs 6)).words ∧ y.mem = x.mem := by
    unfold setGeometryHeader
    wram_exec [hStage, hDepth, Nat.shiftLeft_eq, one_mul,
      Nat.mul_comm (2 ^ (jStar + 1) - 1) (2 ^ depth)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hpost⟩

private theorem storeGeometryHeader_exec {W L : ℕ} {x : Data 104}
    (hOne : x.regs 100 = 1) (hfits : Fits W (x.regs 99 + 5)) (hbound : x.regs 99 + 5 ≤ L) :
    ∃ y, ExecBounded W L storeGeometryHeader x y 11 ∧
      Block.HoldsList (x.regs 99) (geometryHeaderSources.map x.regs) y.mem ∧
      (∀ r, r ≠ 99 → y.regs r = x.regs r) ∧
      ∀ p, p < x.regs 99 ∨ x.regs 99 + 5 ≤ p → y.mem p = x.mem p := by
  obtain ⟨a, ha, _, har, haList, haFrame⟩ := storeRegistersCode_exec
    99 100 geometryHeaderSources x (by decide) hOne (by decide) hfits
  obtain ⟨b, hb⟩ := storeRegistersCode_execBounded
    99 100 geometryHeaderSources x (by decide) hOne hfits hbound
  have he := ha.unique hb.toExec
  exact ⟨a, he.1 ▸ hb.within, haList, har, haFrame⟩

/-- The header's first word returns the verified native acceptance flag, and
an accepted path supplies all the words needed to normalize its component row. -/
theorem read_component_geometry_code_execBounded {W L jStar depth : ℕ} {x : Data 104}
    (call : ReadComponentGeometrySpace W L jStar depth x) :
    ∃ y, ExecBounded W L readComponentGeometryCode x y (readComponentGeometryTime jStar depth) ∧
      ReadComponentGeometryResult W jStar depth x y := by
  obtain ⟨a, ha, haI, haRegs⟩ := TreeMain.execBounded_rename_post (Fin.castAdd_injective 99 5)
    (readPathGeometryCode_execBounded _ call.reader)
  let b := a.set 100 0
  have hb : ExecBounded W L (.op (.const 100 0) : Code Basis.standard 104) a b 1 :=
    ExecBounded.const (fits_zero W)
  have hHeader : b.regs 99 = x.regs 99 :=
    (show b.regs 99 = a.regs 99 by simp [b]).trans (haRegs _ (by decide))
  let parsed := decodePath (pathGeometryReader W (x.comap pathGeometryBank)) jStar depth (x.regs 90) none
  have haValid : a.regs 94 = parsed.isSome.toNat := haI.valid
  have hbValid : b.regs 94 = parsed.isSome.toNat := haValid
  cases hp : parsed with
  | none =>
    have hzero : b.regs 94 = 0 := by rw [hbValid, hp]; rfl
    have hcond : (Cond.eq (94 : Fin 104) 100).Holds b := by
      rw [Cond.holds_eq, hzero, Data.set_regs_self]
    let y := b.write (x.regs 99) 0
    have hy : ExecBounded W L (.op (.store 99 100) : Code Basis.standard 104) b y 1 := by
      have haddr : b.regs 99 < L := by rw [hHeader]; have := call.headerBound; omega
      simpa only [hHeader, b, Data.set_regs_self, y] using
        (ExecBounded.store (B := Basis.standard) (w := W) (x := b) (L := L) (a := 99) (s := 100) haddr)
    refine ⟨y, ha.seq (hb.seq ((hy.branch_pos hcond).mono (by omega))), ⟨hbValid, ?_, ?_, ?_⟩⟩
    · simp only [y, Data.write_mem, Function.update_self, Data.write_regs, hzero]
    · intro path hpath
      change parsed = some path at hpath
      rw [hp] at hpath
      contradiction
    · intro p hw hs hg ht hh
      have hp' : p ≠ x.regs 99 := by omega
      change Function.update b.mem (x.regs 99) 0 p = x.mem p
      rw [Function.update_of_ne hp']
      exact haI.outside p hw hs hg ht
  | some path =>
    have haPath := haI.decoded path hp
    change a.regs 5 = path.answerMask ∧ a.regs 6 = path.sharedMask ∧
      a.regs 90 = x.regs 90 + traceCodeLength jStar depth ∧
      a.regs 91 = x.regs 91 + nodeWorkspaceWords jStar depth ∧
      Block.HoldsList (x.regs 91) path.workspaceWords a.mem ∧
      Block.HoldsList (x.regs 96) (path.geometryWords jStar) a.mem at haPath
    obtain ⟨haA, haS, haBit, haCursor, haWorkspace, haGeometry⟩ := haPath
    have hone : b.regs 94 = 1 := by rw [hbValid, hp]; rfl
    have hcond : ¬ (Cond.eq (94 : Fin 104) 100).Holds b := by
      rw [Cond.holds_eq, hone, Data.set_regs_self]
      decide
    have handStage : b.regs 87 = jStar := by
      change a.regs 87 = jStar
      exact (ha.regs_eq (Code.preserves_rename (Fin.castAdd_injective 99 5)
        (show readPathGeometryCode.Preserves 87 by decide))).trans call.reader.parser.stage
    have handDepth : b.regs 88 = depth := by
      change a.regs 88 = depth
      exact (ha.regs_eq (Code.preserves_rename (Fin.castAdd_injective 99 5)
        (show readPathGeometryCode.Preserves 88 by decide))).trans call.reader.parser.depth_eq
    have hGeometry : b.regs 96 = x.regs 96 := by
      change a.regs 96 = x.regs 96
      exact ha.regs_eq (Code.preserves_rename (Fin.castAdd_injective 99 5)
        (show readPathGeometryCode.Preserves 96 by decide))
    obtain ⟨c, hc, hcOne, hcHeader, hcList, hcMem⟩ := setGeometryHeader_exec (L := L)
      handStage handDepth call.reader.parser.position_width (hGeometry.symm ▸ call.reader.geometry_fits)
      (hHeader.symm ▸ call.headerFits)
    obtain ⟨y, hy, hyHeader, hyRegs, hyMem⟩ := storeGeometryHeader_exec hcOne
      (hcHeader.symm ▸ hHeader.symm ▸ call.headerFits) (hcHeader.symm ▸ hHeader.symm ▸ call.headerBound)
    have hRegs (i : Fin 104) (h : i.val < 99) : y.regs i = a.regs i := by
      refine (hyRegs i (fun e => by rw [e] at h; exact (Nat.lt_irrefl 99) h)).trans ?_
      refine (hc.regs_eq ?_).trans ?_
      · have hn (k : Fin 104) (hk : 100 ≤ k.val) : k ≠ i := by rintro rfl; omega
        simp [setGeometryHeader, Code.Preserves, Op.bin, Op.dest, hn 100 (by decide),
          hn 101 (by decide), hn 102 (by decide), hn 103 (by decide)]
      · have hne : i ≠ 100 := by rintro rfl; omega
        simp [b, hne]
    have hMem (p : ℕ) (h : p < x.regs 99 ∨ x.regs 99 + 5 ≤ p) : y.mem p = a.mem p :=
      (hyMem p (by simpa only [hcHeader, hHeader] using h)).trans (congrFun hcMem p)
    have hWords : Block.HoldsList (x.regs 99)
        (componentGeometryHeader jStar depth (x.regs 96) path.sharedMask).words y.mem := by
      simpa only [hcHeader, hHeader, hcList, hGeometry, show b.regs 6 = a.regs 6 from rfl, haS] using hyHeader
    have hShape : GeometryWorkspace jStar depth path :=
      (decodePath_geometryWorkspace (expected := none) (Nat.two_pow_pos _) hp).1
    have hgLen := hShape.geometry_length
    have hwLen := hShape.length_words
    refine ⟨y, ha.seq (hb.seq ((hc.seq hy).branch_neg hcond)), ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (hRegs 94 (by decide)).trans haValid
    · rw [hRegs 94 (by decide), haValid, hp]
      change y.mem (x.regs 99) = 1
      exact hWords.get 0 (by simp [componentGeometryHeader, DescriptorGeometry.words])
    · intro path' hpath'
      change parsed = some path' at hpath'
      rw [hp, Option.some.injEq] at hpath'
      subst path'
      refine ⟨(hRegs 5 (by decide)).trans haA, (hRegs 6 (by decide)).trans haS,
        (hRegs 90 (by decide)).trans haBit, (hRegs 91 (by decide)).trans haCursor, ?_, ?_, hWords⟩
      · apply haWorkspace.frame
        intro p hlo hhi
        rw [hwLen] at hhi
        exact hMem p (call.headerWorkspace.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      · apply haGeometry.frame
        intro p hlo hhi
        rw [hgLen] at hhi
        exact hMem p (call.headerGeometry.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    · intro p hw hs hg ht hh
      exact (hMem p hh).trans (haI.outside p hw hs hg ht)

open RamKit DesignPIR.WordRAM


private theorem booleanWord_eq_listCode (code : List Bool) : booleanWord code = TwoBuild.listCode code := by
  have hc : List.ofFn (fun i : Fin code.length => code[i.val]) = code := List.ofFn_getElem
  nth_rw 2 [← hc]
  rw [TwoBuild.listCode_ofFn, TwoBuild.bitCode_val]
  apply congrArg wordOfBits
  funext i
  cases h : code[i.val] <;> simp [bitsOfList, h]

private theorem pack_code_word {W : ℕ} (code : List Bool)
    (hpos : 0 < code.length) (hsize : code.length ≤ W) :
    pack W (bitsOfList code) = [TwoBuild.listCode code] := by
  have hW : 0 < W := hpos.trans_le hsize
  have hlen : (pack W (bitsOfList code)).length = 1 := by
    rw [length_pack hW, packed_word_count_eq hW]
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hW]
      omega
    · rw [Nat.le_div_iff_mul_le hW]
      omega
  have hhead := get_elem_pack (W := W) (bitsOfList code) 0 (by rw [hlen]; decide)
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi _
    have hi0 : i = 0 := by omega
    subst i
    rw [hhead, ← booleanWord_eq_listCode]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [test_bit_eq_decide_word_bit, test_bit_eq_decide_word_bit, word_bit_word_of_bits]
    change decide ((if hk : k < W then (chunkBits W (bitsOfList code) 0 ⟨k, hk⟩).val else 0) = 1)
      = decide (wordBit (wordOfBits (bitsOfList code)) k = 1)
    rw [word_bit_word_of_bits]
    by_cases hk : k < W
    · by_cases hc : k < code.length <;> simp [hk, chunkBits, hc]
    · simp [hk, show ¬ k < code.length by omega]

private theorem path_code_length_pos {j jStar : ℕ} (h : jStar < j) : 0 < pathCodeLength j jStar := by
  unfold pathCodeLength
  generalize hDepth : j - jStar = depth
  cases depth with
  | zero => omega
  | succ depth =>
    have hMul : jStar + depth + 1 ≤ (jStar + depth + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (by omega)
    simp only [traceCodeLength, stageCodeLength]
    omega

/-- The high field of a canonical padded pair is a complete packed path code at
bit offset zero, provided the path code occupies at most one machine word. -/
theorem decode_component_path_word {W base n J jStar level j : ℕ} {mem : ℕ → ℕ}
    (u : TreeBuild.TaskAt n J jStar level j) (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((TreeBuild.configuration tower trunc hStar).stage j hj).labels)
    (hSize : pathCodeLength j jStar ≤ W)
    (hWord : mem base = componentRow J jStar level
      (((TreeBuild.configuration tower trunc hStar).pairCoord hj u.letterCoord p).val) 4) :
    let stage := TreeBuild.certifiedStage trunc hStar hj
    decodePath (fun offset width => readField W base offset width mem) jStar (j - jStar) 0 none =
      some (decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val) := by
  let stage := TreeBuild.certifiedStage trunc hStar hj
  let code := pathCode stage.trace p.1
  have hlen : code.length = pathCodeLength j jStar := length_pathCode stage.trace p.1
  have hpos : 0 < code.length := hlen ▸ path_code_length_pos hj
  have hs : code.length ≤ W := hlen ▸ hSize
  have hcode : mem base = TwoBuild.listCode code :=
    hWord.trans (canonicalComponentPair_split u tower trunc hStar hj p).1
  have hpack : Block.HoldsList base (pack W (bitsOfList code)) mem := by
    rw [pack_code_word code hpos hs]
    exact Block.holdsList_cons_iff.mpr ⟨hcode, Block.holdsList_nil _ _⟩
  exact (decodePath_packed_candidate stage.trace stage.trace_valid stage.trace_nodes hj
    (hpos.trans_le hs) [] code [] hlen (by rw [List.nil_append, List.append_nil]; exact hpack) _).mpr ⟨p.1, rfl, rfl⟩

private theorem terminal_position_count_le {j jStar : ℕ} (hj : jStar ≤ j) :
    truncationBlocks j jStar * lagrangeWidth jStar ≤ lagrangeWidth j := by
  have hd : 0 < 2 ^ (j - jStar) := Nat.two_pow_pos _
  have hJ : j - jStar + (jStar + 1) = j + 1 := by omega
  have hp : 2 ^ (j - jStar) * 2 ^ (jStar + 1) = 2 ^ (j + 1) := by
    rw [← pow_add, hJ]
  unfold truncationBlocks lagrangeWidth
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, hp]
  omega

/-- The emitted block supplies the terminal position stream expected by the
direct record reader. The packed-record width bounds all of its shifts. -/
theorem fitted_record_descriptor_of_decoded_geometry {W L j jStar m base : ℕ}
    {Alphabet : Type} {labels : TruncationLabels j jStar} {mem : ℕ → ℕ}
    (construction : TruncationConstruction labels) (hvalid : construction.Valid)
    (p : TabulationPair Alphabet labels) (letter : Alphabet ≃ Fin (2 ^ m))
    (hj : jStar ≤ j) (hm : 0 < m) (hwidth : m * lagrangeWidth j ≤ W)
    (hdigit : Fits W (2 ^ m))
    (hgeomFit : Fits W (base + emitPathGeometryWords jStar (j - jStar)))
    (hgeomBound : base + emitPathGeometryWords jStar (j - jStar) ≤ L)
    (hgeom : Block.HoldsList base
      ((decodedPathOfTrace (j - jStar) (construction.label p.1).val).geometryWords jStar) mem) :
    FittedRecordDescriptor W L (normalizedRecordDescriptor letter p (base + truncationBlocks j jStar))
      (flatTerminalPositions p.1) mem := by
  obtain ⟨_, _, hpos⟩ := TreeMain.inverse_decoded_geometry_layout construction hvalid p.1 mem hgeom
  let width := lagrangeWidth j
  let count := truncationBlocks j jStar * lagrangeWidth jStar
  have hwidthW : width ≤ W := (Nat.le_mul_of_pos_left _ hm).trans hwidth
  have hcount : count ≤ width := terminal_position_count_le hj
  have hshared : m * (labels.path p.1).sharedPositions.card ≤ W := by
    have hs : (labels.path p.1).sharedPositions.card ≤ width := by
      simpa [width] using Finset.card_le_univ (labels.path p.1).sharedPositions
    exact (Nat.mul_le_mul_left m hs).trans hwidth
  have he : base + truncationBlocks j jStar + count =
      base + emitPathGeometryWords jStar (j - jStar) := by simp [count, truncationBlocks,
        emitPathGeometryWords, Nat.add_assoc]
  have hfit (k : ℕ) (hk : k ≤ W) : Fits W k := hk.trans_lt (Nat.lt_two_pow_self)
  refine ⟨(word_of_bits_lt _).trans_le (Nat.pow_le_pow_right two_pos hwidthW),
    (packedSharedCode letter _ p.2).isLt.trans_le (Nat.pow_le_pow_right two_pos hshared),
    hfit _ hwidthW, hdigit, hwidth, hfit _ (hcount.trans hwidthW),
    he.symm ▸ hgeomFit, he.symm ▸ hgeomBound, ?_, ?_, (Nat.mul_le_mul_left m hcount).trans hwidth⟩
  · intro k hk
    let i : Fin count := ⟨k, hk⟩
    let q := finProdFinEquiv.symm i
    have hq : q.1.val * lagrangeWidth jStar + q.2.val = k := by
      have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
      change q.2.val + lagrangeWidth jStar * q.1.val = k at h
      rw [Nat.add_comm, Nat.mul_comm] at h
      exact h
    have ht := hpos q.1 q.2
    change mem (base + truncationBlocks j jStar + k) = flatTerminalPositions p.1 k
    rw [← hq, flat_terminal_positions_apply]
    simpa only [hq] using ht
  · intro k hk
    unfold flatTerminalPositions
    split
    · exact hfit _ ((Nat.mul_le_mul_left m (Nat.le_of_lt (Fin.isLt _))).trans hwidth)
    · simp only [Nat.mul_zero]
      exact hfit _ (Nat.zero_le _)

/-- The header written by the geometry emitter and the decoded pair fields agree
with the six descriptor words read by the direct server. -/
theorem component_geometry_header_canonical {n J jStar level j : ℕ}
    (u : TreeBuild.TaskAt n J jStar level j) (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((TreeBuild.configuration tower trunc hStar).stage j hj).labels)
    (base : ℕ) :
    let cfg := TreeBuild.configuration tower trunc hStar
    let stage := TreeBuild.certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    descriptorWords (componentRow J jStar level (cfg.pairCoord hj u.letterCoord p).val)
      (componentGeometryHeader jStar (j - jStar) base path.sharedMask) =
      (normalizedRecordDescriptor u.letterCoord p (base + truncationBlocks j jStar)).words := by
  dsimp only
  let stage := TreeBuild.certifiedStage trunc hStar hj
  have hm := (decodedPathOfLabel_geometry stage.trace stage.trace_valid p.1).2.1
  rw [hm, TreeMain.finset_position_mask_eq_record_position_mask, componentGeometryHeader,
      show jStar + (j - jStar) = j by omega]
  exact descriptor_words_canonical_pair u tower trunc hStar hj p _

/-- A source word from an occupied padded pair yields that pair's preorder, descriptor
header and fitted terminal positions. The caller can retain the preorder for contracting
the terminal functional. -/
theorem ReadComponentGeometryResult.canonical_pair {W L n J jStar level j : ℕ}
    {x y : Data 104} (result : ReadComponentGeometryResult W jStar (j - jStar) x y)
    (u : TreeBuild.TaskAt n J jStar level j) (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((TreeBuild.configuration tower trunc hStar).stage j hj).labels)
    (space : ReadComponentGeometrySpace W L jStar (j - jStar) x)
    (hSize : pathCodeLength j jStar ≤ W) (hCursor : x.regs 90 = 0)
    (hWord : x.mem (x.regs 89) = componentRow J jStar level
      (((TreeBuild.configuration tower trunc hStar).pairCoord hj u.letterCoord p).val) 4)
    (hM : 0 < (depirLevelBounds J jStar level).alphabetLog)
    (hRecord : (depirLevelBounds J jStar level).alphabetLog * lagrangeWidth j ≤ W)
    (hDigit : Fits W (2 ^ (depirLevelBounds J jStar level).alphabetLog)) :
    let stage := TreeBuild.certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    let header := componentGeometryHeader jStar (j - jStar) (x.regs 96) path.sharedMask
    let component := componentRow J jStar level
      (((TreeBuild.configuration tower trunc hStar).pairCoord hj u.letterCoord p).val)
    let descriptor := normalizedRecordDescriptor u.letterCoord p (x.regs 96 + truncationBlocks j jStar)
    y.regs 94 = 1 ∧
      Block.HoldsList (x.regs 91) path.workspaceWords y.mem ∧
      Block.HoldsList (x.regs 99) header.words y.mem ∧
      descriptorWords component header = descriptor.words ∧
      FittedRecordDescriptor W L descriptor (flatTerminalPositions p.1) y.mem := by
  let stage := TreeBuild.certifiedStage trunc hStar hj
  let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
  have hPath : decodePath (pathGeometryReader W (x.comap pathGeometryBank))
      jStar (j - jStar) (x.regs 90) none = some path := by
    change decodePath (fun o w => readField W (x.regs 89) o w x.mem) jStar (j - jStar)
      (x.regs 90) none = some path
    rw [hCursor]
    exact decode_component_path_word u tower trunc hStar hj p hSize hWord
  obtain ⟨_, _, _, _, hPreorder, hGeometry, hHeader⟩ := result.decoded path hPath
  refine ⟨result.valid.trans (by rw [hPath]; rfl), hPreorder, hHeader, ?_, ?_⟩
  · exact component_geometry_header_canonical u tower trunc hStar hj p (x.regs 96)
  · exact fitted_record_descriptor_of_decoded_geometry stage.trace stage.trace_valid p u.letterCoord
      hj.le hM hRecord hDigit space.reader.geometry_fits space.reader.geometry_bound hGeometry

open TreeBuild Summaries

/-- A radix digit has an exact path code and no padding bits above the letters
actually shared by that path. -/
def ComponentDigitAccepted (J jStar level digit : ℕ) (trunc : Legacy.Statements.prop_truncation)
    (hStar : 1 ≤ jStar) : Prop :=
  ∃ h : jStar < J - level * jStar,
    let stage := certifiedStage trunc hStar h
    ∃ η : Fin stage.truncation.labels.count,
      digit / componentSharedRadix J jStar level = TwoBuild.listCode (pathCode stage.trace η) ∧
      digit % componentSharedRadix J jStar level <
        2 ^ (alphabetBits jStar level * (stage.truncation.labels.path η).sharedPositions.card)

private theorem component_digit_accepted_iff {n J jStar level j digit : ℕ} (u : TaskAt n J jStar level j)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hj : jStar < j) (hDigit : digit < componentPairRadix J jStar level) :
    ComponentDigitAccepted J jStar level digit trunc hStar ↔
      ∃ p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels,
        ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val = digit := by
  have he := u.stage_eq
  subst j
  let cfg := configuration tower trunc hStar
  let word : Fin (tabulationPairBound (J - level * jStar) jStar
      (2 ^ (depirLevelBounds J jStar level).alphabetLog)) :=
    ⟨digit, by simpa only [componentPairRadix_eq, alphabet_bits_eq] using hDigit⟩
  have hwords := canonicalComponentPair_mem_range_iff u tower trunc hStar hj word
  constructor
  · rintro ⟨h', η, hcode, hshared⟩
    have hr := hwords.mpr ⟨η, hcode, by
      change digit % componentSharedRadix J jStar level < _
      rw [alphabet_bits_eq, ← pow_mul]
      exact hshared⟩
    obtain ⟨p, hp⟩ := hr
    exact ⟨p, congrArg Fin.val hp⟩
  · rintro ⟨p, hp⟩
    have hr := hwords.mp ⟨p, Fin.ext hp⟩
    obtain ⟨η, hcode, hshared⟩ := hr
    refine ⟨hj, η, hcode, ?_⟩
    change digit % componentSharedRadix J jStar level < _ at hshared
    rw [alphabet_bits_eq, ← pow_mul] at hshared
    exact hshared

/-- A padded component slot is occupied precisely when every decoded pair is
accepted. The final digit is the current pair and earlier digits are inherited
from the parent. -/
theorem canonical_component_slot_accepted_iff {n J jStar level j : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {u : TaskAt n J jStar level j}
    (hu : TreeMain.CanonicalTaskAncestry (configuration tower trunc hStar) u) (slot : ℕ) :
    (∃ κ : u.I, (u.componentCoord κ).val = slot) ↔
      slot < 2 ^ componentBits J jStar level ∧
        ∀ i : Fin level, ComponentDigitAccepted J jStar i.val
          (componentPairDigit J jStar level slot i) trunc hStar := by
  let cfg := configuration tower trunc hStar
  induction hu generalizing slot with
  | root =>
    constructor
    · rintro ⟨κ, rfl⟩
      exact ⟨(root n jStar).componentCoord κ |>.isLt, fun i => i.elim0⟩
    · rintro ⟨hs, _⟩
      have hκ : ((root n jStar).componentCoord ()).val < 1 :=
        ((root n jStar).componentCoord ()).isLt
      exact ⟨(), by have h : slot < 1 := hs; omega⟩
  | @child J level j u hj hu ih =>
    have hr : 0 < componentPairRadix J jStar level := Nat.two_pow_pos _
    constructor
    · rintro ⟨κp, rfl⟩
      let κ : u.I := κp.1
      let p : TabulationPair u.Alphabet (cfg.stage j hj).labels := κp.2
      have hSplit := childComponentCoord_split u cfg hj κ p
      have hParent := (ih (u.componentCoord κ).val).mp ⟨κ, rfl⟩
      have hslot : (u.childComponentCoord cfg hj (κ, p)).val < 2 ^ componentBits J jStar (level + 1) := by
        rw [← component_count_eq_two_pow]
        exact (u.childComponentCoord cfg hj (κ, p)).isLt
      refine ⟨hslot, fun i => Fin.lastCases ?_ (fun k => ?_) i⟩
      · change ComponentDigitAccepted J jStar level
          (componentPairDigit J jStar (level + 1) (u.childComponentCoord cfg hj (κ, p)).val (Fin.last level))
          trunc hStar
        rw [componentPairDigit_last]
        exact (component_digit_accepted_iff u tower trunc hStar hj (Nat.mod_lt _ hr)).mpr ⟨p, hSplit.2.symm⟩
      · change ComponentDigitAccepted J jStar k.val
          (componentPairDigit J jStar (level + 1) (u.childComponentCoord cfg hj (κ, p)).val k.castSucc)
          trunc hStar
        rw [componentPairDigit_used_parent u cfg hj κ p k]
        exact hParent.2 k
    · rintro ⟨hs, hd⟩
      have hParentBound : slot / componentPairRadix J jStar level < 2 ^ componentBits J jStar level := by
        rw [Nat.div_lt_iff_lt_mul hr, ← component_pow_succ]
        exact hs
      have hParent :
          ∀ i : Fin level, ComponentDigitAccepted J jStar i.val
            (componentPairDigit J jStar level (slot / componentPairRadix J jStar level) i) trunc hStar := by
        intro i
        rw [← componentPairDigit_castSucc]
        exact hd i.castSucc
      obtain ⟨κ, hκ⟩ := (ih _).mpr ⟨hParentBound, hParent⟩
      have hLast := hd (Fin.last level)
      rw [componentPairDigit_last] at hLast
      obtain ⟨p, hp⟩ :=
        (component_digit_accepted_iff u tower trunc hStar hj (Nat.mod_lt slot hr)).mp hLast
      refine ⟨(κ, p), ?_⟩
      change (u.childComponentCoord cfg hj (κ, p)).val = slot
      rw [childComponentCoord_val, hκ, hp, Nat.mod_add_div]

private theorem listCode_injective_of_length {a b : List Bool} (hl : a.length = b.length)
    (he : TwoBuild.listCode a = TwoBuild.listCode b) : a = b := by
  have hDigits (xs : List Bool) : ∀ v ∈ xs.map Bool.toNat, v < 2 := by
    intro v hv
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hv
    cases bit <;> decide
  have hi : Function.Injective Bool.toNat := by
    intro x y
    cases x <;> cases y <;> simp
  exact List.map_injective_iff.mpr hi
    (Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
      (by simpa only [List.length_map] using hl) (hDigits a) (hDigits b) he)

/-- After the high-field width check, the native path flag and the shared-word
padding test accept exactly the occupied canonical pair digits. -/
theorem ReadComponentGeometryResult.digit_accepted_iff {W J jStar level digit : ℕ} {x y : Data 104}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hj : jStar < J - level * jStar)
    (result : ReadComponentGeometryResult W jStar (J - level * jStar - jStar) x y)
    (hSize : pathCodeLength (J - level * jStar) jStar ≤ W) (hCursor : x.regs 90 = 0)
    (hWord : x.mem (x.regs 89) = digit / componentSharedRadix J jStar level)
    (hPathFit : digit / componentSharedRadix J jStar level <
      2 ^ pathCodeLength (J - level * jStar) jStar) :
    (y.regs 94 = 1 ∧ digit % componentSharedRadix J jStar level <
      2 ^ (alphabetBits jStar level * sharedRank (y.regs 6) (lagrangeWidth (J - level * jStar)))) ↔
      ComponentDigitAccepted J jStar level digit trunc hStar := by
  let j := J - level * jStar
  let stage := certifiedStage trunc hStar hj
  let word := digit / componentSharedRadix J jStar level
  let code := binaryDigits (pathCodeLength j jStar) word
  let parsed := decodePath (pathGeometryReader W (x.comap pathGeometryBank)) jStar (j - jStar) (x.regs 90) none
  have hLen : code.length = pathCodeLength j jStar := length_binaryDigits ..
  have hPos := path_code_length_pos hj
  have hPack : Block.HoldsList (x.regs 89) (pack W (bitsOfList code)) x.mem := by
    rw [pack_code_word code (hLen.symm ▸ hPos) (hLen.symm ▸ hSize)]
    refine Block.holdsList_cons_iff.mpr ⟨?_, Block.holdsList_nil _ _⟩
    exact hWord.trans (TwoBuild.listCode_binaryDigits_of_lt hPathFit).symm
  have hExact (path : DecodedPath) :
      parsed = some path ↔
        ∃ η : Fin stage.truncation.labels.count,
          word = TwoBuild.listCode (pathCode stage.trace η) ∧
          path = decodedPathOfTrace (j - jStar) (stage.trace.label η).val := by
    have hCode :
        parsed = some path ↔ ∃ η : Fin stage.truncation.labels.count,
          code = pathCode stage.trace η ∧ path = decodedPathOfTrace (j - jStar) (stage.trace.label η).val := by
      change decodePath (fun o w => readField W (x.regs 89) o w x.mem) jStar (j - jStar)
        (x.regs 90) none = some path ↔ _
      rw [hCursor]
      exact decodePath_packed_candidate stage.trace stage.trace_valid stage.trace_nodes hj
        (hPos.trans_le hSize) [] code [] hLen (by rw [List.nil_append, List.append_nil]; exact hPack) path
    constructor
    · intro h
      obtain ⟨η, he, hr⟩ := hCode.mp h
      exact ⟨η, (TwoBuild.listCode_binaryDigits_of_lt hPathFit).symm.trans
        (congrArg TwoBuild.listCode he), hr⟩
    · rintro ⟨η, he, hr⟩
      refine hCode.mpr ⟨η, ?_, hr⟩
      exact listCode_injective_of_length (hLen.trans (length_pathCode stage.trace η).symm)
        ((TwoBuild.listCode_binaryDigits_of_lt hPathFit).trans he)
  have hShared (η : Fin stage.truncation.labels.count)
      (hp : parsed = some (decodedPathOfTrace (j - jStar) (stage.trace.label η).val)) :
      sharedRank (y.regs 6) (lagrangeWidth j) = (stage.truncation.labels.path η).sharedPositions.card := by
    have hm := (result.decoded _ hp).2.1
    rw [hm, (decodedPathOfLabel_geometry stage.trace stage.trace_valid η).2.1,
      TreeMain.finset_position_mask_eq_record_position_mask]
    exact shared_rank_eq_card _ (record_position_mask_testBit _)
  have hValid : y.regs 94 = parsed.isSome.toNat := result.valid
  constructor
  · rintro ⟨hv, hs⟩
    cases hp : parsed with
    | none => rw [hValid, hp] at hv; contradiction
    | some path =>
      obtain ⟨η, hWordCode, rfl⟩ := (hExact path).mp hp
      exact ⟨hj, η, hWordCode, hShared η hp ▸ hs⟩
  · rintro ⟨h', η, hWordCode, hs⟩
    have hp := (hExact _).mpr ⟨η, hWordCode, rfl⟩
    refine ⟨hValid.trans (by rw [hp]; rfl), ?_⟩
    rw [hShared η hp]
    exact hs

end DesignPIR.Lib.TreeServers
