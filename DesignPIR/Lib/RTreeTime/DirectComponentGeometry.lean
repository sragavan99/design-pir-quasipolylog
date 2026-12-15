import DesignPIR.Lib.RAddr.WidePathGeometry
import DesignPIR.Lib.RAddr.WideSharedCode
import DesignPIR.Lib.RAddr.WideDirectRoot
import DesignPIR.Lib.TreeServers.LeafPreparationPrefix
import DesignPIR.Lib.TreeServers.DirectLeafScalar

/-! Retain split root geometry and the original descendant rows for the direct tree leaf. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr Summaries SummariesAlt
open Tables TreeBuild TreeMain TreeServers TwoServers

/-- The root's legacy ancestry interval stores the high word of the shared mask,
the two answer mask words, and the two expanded shared words. -/
def directRootMaskBase (H J jStar count : ℕ) : ℕ :=
  prepComponentAncestryBase H J jStar count 0

/-- The emitter can use the scalar scratch before the direct leaf computes scalars. -/
def directRootGeometryWorkBase (H J jStar count : ℕ) : ℕ :=
  prepComponentScalarBase H J jStar count

/-- The root retains the geometry header used by descendants, with its shared mask split. -/
def directRootHeaderWords (W jStar depth geom : ℕ) (path : DecodedPath) : List ℕ :=
  (componentGeometryHeader jStar depth geom (path.sharedMask % 2 ^ W)).words

/-- The words stored at the root ancestry address. -/
def directRootMaskWords (W top compact : ℕ) (path : DecodedPath) : List ℕ :=
  let expanded := expandedSharedWord path.sharedMask compact (lagrangeWidth top)
  [path.sharedMask / 2 ^ W, path.answerMask % 2 ^ W, path.answerMask / 2 ^ W,
    expanded % 2 ^ W, expanded / 2 ^ W]

/-- Retained root geometry for a canonical pair. -/
structure DirectRootGeometryAt (W H J jStar count compact : ℕ)
    (path : DecodedPath) (mem : ℕ → ℕ) : Prop where
  preorder : Block.HoldsList (prepComponentCandidateBase H J jStar count 0 + 1)
    (wideRootWorkspaceWords W path) mem
  geometry : Block.HoldsList (prepComponentGeometryBase H J jStar count 0) (path.geometryWords jStar) mem
  header : Block.HoldsList (prepComponentHeaderBase H count)
    (directRootHeaderWords W jStar (J - jStar) (prepComponentGeometryBase H J jStar count 0) path) mem
  masks : Block.HoldsList (directRootMaskBase H J jStar count) (directRootMaskWords W J compact path) mem

/-- The accepted first component row, keeping the exact pair selected by its digit. -/
structure DirectRootComponentAt (W H J jStar count slot : ℕ) (hCount : 0 < count)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (mem : ℕ → ℕ) : Prop where
  header : mem (prepComponentHeaderBase H count) = 1
  occupied : ∀ {n j : ℕ} (u : TaskAt n J jStar 0 j)
    (tower : Legacy.Statements.lem_tower) (hj : jStar < j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels),
    ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val =
      componentPairDigit J jStar count slot ⟨0, hCount⟩ →
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (j - jStar) (stage.trace.label p.1).val
    DirectRootGeometryAt W H J jStar count
      (componentPairDigit J jStar count slot ⟨0, hCount⟩ % componentSharedRadix J jStar 0) path mem

/-- The guarded sweep retains a wide first row and the original descendant rows. -/
structure DirectComponentAncestorsResult (W H J jStar count slot done : ℕ) (hCount : 0 < count)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (origin x : Data 144) : Prop where
  layout : PrepComponentLayoutRegisters H J jStar count slot x
  valid : x.regs 94 = 1 ↔ ∀ i : Fin count, i.val < done →
    ComponentDigitAccepted J jStar i.val (componentPairDigit J jStar count slot i) trunc hStar
  root : 0 < done → x.regs 94 = 1 → DirectRootComponentAt W H J jStar count slot hCount trunc hStar x.mem
  rows : ∀ i : Fin count, 0 < i.val → i.val < done → x.regs 94 = 1 →
    PrepComponentRowAt H J jStar count slot i trunc hStar x.mem
  component : ∀ (i : Fin count) (field : Fin 6), x.mem (H + 6 * i.val + field.val) =
    componentRow J jStar i.val (componentPairDigit J jStar count slot i) field
  preservedPrefix : ∀ a < H, x.mem a = origin.mem a

/-- The direct leaf's geometry and modulus tables after preparing the component slot. -/
structure DirectLeafPreparedComponent {r : ℕ} (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r)
    (W H J jStar level slot span : ℕ) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (origin x : Data r) : Prop where
  ancestors : DirectComponentAncestorsResult W H J jStar (level + 1) slot (level + 1)
    (Nat.succ_pos _) trunc hStar (origin.comap decoder) (x.comap decoder)
  headerAt : LeafPreparationHeaderAt header J jStar H span x
  modulus : x.regs (decoder 94) = 1 → x.regs (header 1) = stageModulus jStar ∧
    DegreeModuliAt (prepComponentModuliBase H J jStar (level + 1)) (stageFieldDegree J) x.mem ∧
    EntryModuliAt (H + span) J x.mem

/-- The runtime flag distinguishes occupied components from padded slots. -/
theorem DirectLeafPreparedComponent.occupied_iff {r W n jStar level j H span : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {u : TaskAt n (firstTreeStage n) jStar level j} (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (slot : Fin (answerLeafComponents n jStar level))
    (h : DirectLeafPreparedComponent decoder header W H (firstTreeStage n) jStar level slot.val span trunc hStar origin x) :
    let cfg := configuration tower trunc hStar
    x.regs (decoder 94) = 1 ↔ directLeafSlot slot ∈ Set.range (u.leafLayout cfg hj).componentCoord := by
  dsimp only
  let cfg := configuration tower trunc hStar
  have hs := canonical_component_slot_accepted_iff tower trunc hStar (hu.child hj) slot.val
  constructor
  · intro hv
    obtain ⟨⟨κ, p⟩, he⟩ := hs.mpr ⟨slot.isLt, fun k => h.ancestors.valid.mp hv k k.isLt⟩
    exact ⟨(κ, p), Fin.ext he⟩
  · rintro ⟨⟨κ, p⟩, he⟩
    exact h.ancestors.valid.mpr fun k hk => (hs.mp ⟨(κ, p), congrArg Fin.val he⟩).2 ⟨k, hk⟩

private theorem direct_nodeWorkspaceWords_closed (jStar depth : ℕ) :
    nodeWorkspaceWords jStar depth + 5 * depth = (14 + 5 * jStar) * (2 ^ depth - 1) := by
  induction depth with
  | zero => rfl
  | succ d ih =>
    have hp : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
      rw [pow_succ]
      have := Nat.two_pow_pos d
      omega
    calc
      _ = (14 + 5 * jStar) + 2 * (nodeWorkspaceWords jStar d + 5 * d) := by
        rw [nodeWorkspaceWords]
        omega
      _ = _ := by rw [ih, hp]; ring

/-- The original root preorder reserve accommodates the narrow list and the root suffix. -/
theorem directComponentWidePreorder_le_stack {H J jStar count : ℕ} (hj : jStar < J) :
    prepComponentCandidateBase H J jStar count 0 + 1 + nodeWorkspaceWords jStar (J - jStar) +
      rootMaskSuffixSize jStar (J - jStar) ≤ prepComponentStackBase H J jStar count 0 := by
  let d := J - jStar
  have hd : 0 < d := Nat.sub_pos_of_lt hj
  have hJ : jStar + d = J := Nat.add_sub_of_le hj.le
  have hS : rootMaskSuffixSize jStar d ≤ (14 + 5 * jStar) + 5 * d := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [he, rootMaskSuffixSize]
    omega
  have hPow : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hWords := direct_nodeWorkspaceWords_closed jStar d
  have hPoly : (14 + 5 * jStar) * (2 ^ d - 1) + (14 + 5 * jStar) =
      (14 + 5 * jStar) * 2 ^ d := by
    rw [← Nat.mul_succ]
    exact congrArg ((14 + 5 * jStar) * ·) hPow
  have hBound := Nat.mul_le_mul_right (2 ^ d) (show 14 + 5 * jStar ≤ 14 + 5 * J by omega)
  change _ + _ + nodeWorkspaceWords jStar d + rootMaskSuffixSize jStar d ≤
    prepComponentCandidateBase H J jStar count 0 + 1 + (14 + 5 * J) * 2 ^ d
  omega

/-- The five split-mask words fit into the root's legacy ancestry space. -/
theorem directComponentRootMasks_le_next {H J jStar count : ℕ} (hJ : 3 ≤ J) :
    directRootMaskBase H J jStar count + 5 ≤ prepComponentCandidateBase H J jStar count 1 := by
  simp only [directRootMaskBase, prepComponentAncestryBase, prepComponentGeometryBase,
    prepComponentStackBase, prepComponentCandidateBase, Nat.zero_mul, Nat.add_zero, Nat.one_mul,
    prepComponentPathStride]
  omega

/-- The temporary geometry work fits in the original scalar workspace. -/
theorem directComponentGeometryWork_le_end {H J jStar count : ℕ} (hj : jStar < J) :
    directRootGeometryWorkBase H J jStar count + widePathGeometryWorkWords jStar (J - jStar) ≤
      prepComponentWorkspaceEnd H J jStar count := by
  have hd : jStar + (J - jStar - 1) = J - 1 := by omega
  have hEmit : emitPathGeometryWords jStar (J - jStar - 1) ≤ 2 ^ J := by
    rw [emitPathGeometryWords_eq, hd, lagrangeWidth, Nat.sub_add_cancel Nat.one_le_two_pow,
      Nat.sub_add_cancel (by omega : 1 ≤ J)]
  have hPow : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hCap : 4 * (J + 1) * (1 : ℕ) ≤ terminalArithmeticCapacity J :=
    Nat.mul_le_mul_left _ hPow
  have hCap' : 2 ^ J ≤ terminalArithmeticCapacity J :=
    Nat.le_mul_of_pos_left _ (by omega)
  change _ + (emitPathGeometryWords jStar (J - jStar - 1) + 2 * (J - jStar - 1)) ≤
    _ + truncationBlocks J jStar + 3 * terminalArithmeticCapacity J + 2
  unfold directRootGeometryWorkBase
  omega

/-- Writes outside the root's path and header intervals preserve its retained geometry. -/
theorem DirectRootGeometryAt.frame {W H J jStar count compact : ℕ} {path : DecodedPath}
    {m m' : ℕ → ℕ}
    (h : DirectRootGeometryAt W H J jStar count compact path m)
    (hShape : GeometryWorkspace jStar (J - jStar) path) (hj : jStar < J) (hJ : 3 ≤ J)
    (hPath : ∀ a, prepComponentCandidateBase H J jStar count 0 ≤ a →
      a < prepComponentCandidateBase H J jStar count 1 → m' a = m a)
    (hHeader : ∀ a, prepComponentHeaderBase H count ≤ a →
      a < prepComponentHeaderBase H count + 5 → m' a = m a) :
    DirectRootGeometryAt W H J jStar count compact path m' := by
  have hBounds := prep_component_path_bounds H J jStar count 0 J le_rfl hj.le
  have hPre := directComponentWidePreorder_le_stack (H := H) (count := count) hj
  have hSide := directComponentRootMasks_le_next (H := H) (jStar := jStar) (count := count) hJ
  have hStack : prepComponentStackBase H J jStar count 0 ≤ prepComponentGeometryBase H J jStar count 0 :=
    Nat.le_add_right ..
  have hGeom : prepComponentGeometryBase H J jStar count 0 ≤ directRootMaskBase H J jStar count :=
    Nat.le_add_right ..
  refine ⟨h.preorder.frame ?_, h.geometry.frame ?_, h.header.frame ?_, h.masks.frame ?_⟩
  · intro a ha hb
    rw [wideRootWorkspaceWords_length hShape, ← Nat.add_assoc] at hb
    exact hPath a (by omega) (by omega)
  · intro a ha hb
    rw [hShape.geometry_length] at hb
    have hg := hBounds.geometry
    change prepComponentGeometryBase H J jStar count 0 + emitPathGeometryWords jStar (J - jStar) ≤
      directRootMaskBase H J jStar count at hg
    exact hPath a (by omega) (by omega)
  · intro a ha hb
    exact hHeader a ha hb
  · intro a ha hb
    exact hPath a (by omega) (by change a < directRootMaskBase H J jStar count + 5 at hb; omega)

private theorem DirectRootComponentAt.frame {W H J jStar count slot : ℕ} {hCount : 0 < count}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {m m' : ℕ → ℕ}
    (h : DirectRootComponentAt W H J jStar count slot hCount trunc hStar m) (hj : jStar < J) (hJ : 3 ≤ J)
    (hPath : ∀ a, prepComponentCandidateBase H J jStar count 0 ≤ a →
      a < prepComponentCandidateBase H J jStar count 1 → m' a = m a)
    (hHeader : ∀ a, prepComponentHeaderBase H count ≤ a →
      a < prepComponentHeaderBase H count + 5 → m' a = m a) :
    DirectRootComponentAt W H J jStar count slot hCount trunc hStar m' := by
  refine ⟨(hHeader _ le_rfl (by omega)).trans h.header, ?_⟩
  intro n j u tower hj' p hp
  have hEq : j = J := by simpa using u.stage_eq
  subst j
  let stage := certifiedStage trunc hStar hj'
  have hShape := geometryWorkspace_decodedPathOfTrace stage.trace_valid.1 (stage.trace.label p.1).val
    (stage.trace.label p.1).property
  exact (h.occupied u tower hj' p hp).frame hShape hj hJ hPath hHeader

private def directRootReadBank : Fin 95 → Fin 144 := Fin.castAdd 49
private def directRootEmitBank : Fin 64 → Fin 144 := Fin.castAdd 80
private def directRootRowBank : Fin 128 → Fin 144 := Fin.castAdd 16
private def directRootSharedBank : Fin 21 → Fin 144 :=
  ![114, 56, 57, 54, 55, 113, 121, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73]

private def directRootParserArgs (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (.op (.copy 118 91)) <|
  .seq (.op (.copy 119 88)) <|
  .seq (.op (.bin .shiftLeft 120 115 119)) <|
  .seq (.op (.bin .sub 110 120 115)) <|
  .seq (.op (.const 116 (14 + 5 * jStar))) <|
  .seq (.op (.bin .mul 110 116 110)) <|
  .seq (.op (.const 116 5)) <|
  .seq (.op (.bin .mul 116 116 119)) <|
  .seq (.op (.bin .sub 110 110 116)) <|
  .seq (.op (.bin .add 92 118 110)) (.op (.const 121 0))

private def directRootGeometryArgs (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (.op (.copy 48 118)) <|
  .seq (.op (.copy 49 96)) <|
  .seq (.op (.copy 50 141)) <|
  .seq (.op (.const 51 jStar)) <|
  .seq (.op (.copy 52 119)) (.op (.copy 53 110))

private def directRootStoreArgs (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (.op (.bin .add 124 96 120)) <|
  .seq (.op (.const 125 (lagrangeWidth jStar))) (.op (.bin .mul 125 125 120))

private def directRootHeaderRegs : List (Fin 144) := [115, 56, 114, 124, 125]
private def directRootMaskRegs : List (Fin 144) := [57, 54, 55, 60, 61]

private def directRootStoreCode (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (directRootStoreArgs jStar) <|
  .seq (storeRegistersCode 99 115 directRootHeaderRegs) (storeRegistersCode 97 115 directRootMaskRegs)

private def directRootReject : Code Basis.standard 144 := .op (.const 94 0)

private def directRootCheckShared (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (wideSharedCode.rename directRootSharedBank) <|
  .seq (.op (.bin .shiftRight 122 113 64)) <|
  .branch (.eq 122 121) (directRootStoreCode jStar) directRootReject

private def directRootEmitAndCheck (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (directRootGeometryArgs jStar) <|
  .seq (emitWidePathGeometryCode.rename directRootEmitBank) (directRootCheckShared jStar)

private def directRootCheckPath (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (.op (.bin .shiftRight 122 117 90)) <|
  .branch (.eq 122 121)
    (directRootEmitAndCheck jStar)
    directRootReject

/-- Read the split root, validate the path and shared digit, and retain its geometry. -/
def directRootComponentCode (jStar : ℕ) : Code Basis.standard 144 :=
  .seq (prepComponentSelectRowCode 0) <|
  .seq ((prepComponentRowSetupCode jStar).rename directRootRowBank) <|
  .seq (directRootParserArgs jStar) <|
  .seq (readWidePathCode.rename directRootReadBank) <|
  .branch (.eq 94 115) (directRootCheckPath jStar) directRootReject

/-- Fixed allowance for decoding and retaining one root. -/
def directRootComponentTime (J jStar : ℕ) : ℕ :=
  120 + wideReadPathTime jStar (J - jStar) + widePathGeometryTime jStar (J - jStar) +
    35 * lagrangeWidth J

open private prep_row_op_execBoundedExact from DesignPIR.Lib.TreeServers.PrepRegionSource

set_option maxHeartbeats 1600000 in
/-- Copy the upper path digit to its packed slot and calculate its logical dimensions. -/
private theorem direct_root_row_setup_execBoundedExact {W L jStar j letterBits path shared : ℕ} {x : Data 128}
    (hStage : x.mem (x.regs 104) = j)
    (hLetter : x.mem (x.regs 104 + 1) = letterBits)
    (hPath : x.mem (x.regs 104 + 4) = path)
    (hShared : x.mem (x.regs 104 + 5) = shared)
    (hj : jStar ≤ j) (hField : 2 * j + 2 < W)
    (hBuffers : Fits W (x.regs 104 + 5)) (hPre : Fits W (x.regs 105 + 1))
    (hRowBelow : x.regs 104 + 5 < L) (hCandidateBelow : x.regs 105 < L) :
    ∃ y, ExecBoundedExact W L (prepComponentRowSetupCode jStar) x y 22 ∧
      PrepComponentRowSetup jStar j letterBits path shared x y ∧
      y.mem = Function.update x.mem (x.regs 105) path := by
  have hW : 0 < W := by omega
  have hOne := fits_one hW.ne'
  have hPowFit : Fits W (2 ^ (j + 1)) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hWidthFit : Fits W (lagrangeWidth j) := hPowFit.of_le (Nat.sub_le ..)
  have hStageFit : Fits W (j + 1) := hPowFit.of_le Nat.lt_two_pow_self.le
  have hJF := hStageFit.of_le (Nat.le_add_right j 1)
  have hCut := hJF.of_le hj
  have hDepth := hJF.of_le (Nat.sub_le j jStar)
  have hFour : Fits W 4 := hBuffers.of_le (by omega)
  have hAddr1 : Fits W (x.regs 104 + 1) := hBuffers.of_le (by omega)
  have hAddr4 : Fits W (x.regs 104 + 4) := hBuffers.of_le (by omega)
  have hAddr5 : Fits W (x.regs 104 + 4 + 1) := hBuffers
  have hWidth' : Fits W (2 ^ (j + 1) - 1) := hWidthFit
  have hEq : x.regs 104 + 4 + 1 = x.regs 104 + 5 := by omega
  unfold prepComponentRowSetupCode
  refine ⟨?_, ?run, ?post⟩
  case run =>
    refine (ExecBoundedExact.seq (y := ?mid1) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid2) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid3) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid4) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid5) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid6) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid7) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid8) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid9) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid10) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid11) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid12) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid13) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid14) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid15) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid16) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid17) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid18) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid19) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid20) (prep_row_op_execBoundedExact ?_ ?_)
      (ExecBoundedExact.seq (y := ?mid21) (prep_row_op_execBoundedExact ?_ ?_)
      (prep_row_op_execBoundedExact ?_ ?_))))))))))))))))))))))
    all_goals try exact True.intro
    all_goals try
      wram_exec (disch := assumption) [hStage, hLetter, hPath, hShared, Nat.shiftLeft_eq, Nat.one_mul, hEq]
      rfl
    all_goals
      simp only [Op.BoundedAccess]
      try wram_simp [hEq]
      omega
  case post =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem directRootParserArgs_exec {W L J jStar : ℕ} {x : Data 144}
    (hj : jStar < J) (hDepth : x.regs 88 = J - jStar) (hOne : x.regs 115 = 1)
    (hEnd : Fits W (x.regs 91 + prepComponentPreorderWords J jStar)) :
    ∃ y, ExecBounded W L (directRootParserArgs jStar) x y 11 ∧
      y.regs 118 = x.regs 91 ∧ y.regs 119 = J - jStar ∧ y.regs 120 = truncationBlocks J jStar ∧
      y.regs 110 = nodeWorkspaceWords jStar (J - jStar) ∧
      y.regs 92 = x.regs 91 + nodeWorkspaceWords jStar (J - jStar) ∧ y.regs 121 = 0 ∧
      y.mem = x.mem := by
  let d := J - jStar
  let D := 2 ^ d
  let q := 14 + 5 * jStar
  have hD : 1 ≤ D := Nat.one_le_two_pow
  have hQ : q ≤ 14 + 5 * J := by dsimp only [q]; omega
  have hR : q * (2 ^ d - 1) ≤ prepComponentPreorderWords J jStar :=
    Nat.mul_le_mul hQ (Nat.sub_le ..)
  have hSmall : q ≤ prepComponentPreorderWords J jStar :=
    hQ.trans (Nat.le_mul_of_pos_right _ hD)
  have hPre : D ≤ prepComponentPreorderWords J jStar :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hCount := direct_nodeWorkspaceWords_closed jStar d
  change nodeWorkspaceWords jStar d + 5 * d = q * (2 ^ d - 1) at hCount
  have hD5 : 5 * d ≤ prepComponentPreorderWords J jStar := by omega
  have hSub : q * (2 ^ d - 1) - 5 * d = nodeWorkspaceWords jStar d := by omega
  have hFitSmall (v : ℕ) (hv : v ≤ prepComponentPreorderWords J jStar) : Fits W v :=
    hEnd.of_le (hv.trans (Nat.le_add_left ..))
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (directRootParserArgs jStar) x y 11 ∧
      y.regs 118 = x.regs 91 ∧ y.regs 119 = J - jStar ∧ y.regs 120 = truncationBlocks J jStar ∧
      y.regs 110 = nodeWorkspaceWords jStar (J - jStar) ∧
      y.regs 92 = x.regs 91 + nodeWorkspaceWords jStar (J - jStar) ∧ y.regs 121 = 0 ∧
      y.mem = x.mem := by
    unfold directRootParserArgs
    wram_exec (disch := first | exact fits_zero _ | apply hFitSmall; omega | apply hEnd.of_le; omega)
      [hDepth, hOne, Nat.shiftLeft_eq, Nat.one_mul, show (2 : ℕ) ^ (J - jStar) = D from rfl,
        show 14 + 5 * jStar = q from rfl, show J - jStar = d from rfl, hSub]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨y, ExecBounded.of_execWithin_regOnly
    (by simp [directRootParserArgs, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy.within, hPost⟩

private theorem directRootGeometryArgs_exec {W L jStar : ℕ} {x : Data 144}
    (hCutoff : Fits W jStar) :
    ∃ y, ExecBounded W L (directRootGeometryArgs jStar) x y 6 ∧
      y.regs 48 = x.regs 118 ∧ y.regs 49 = x.regs 96 ∧ y.regs 50 = x.regs 141 ∧
      y.regs 51 = jStar ∧ y.regs 52 = x.regs 119 ∧ y.regs 53 = x.regs 110 ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (directRootGeometryArgs jStar) x y 6 ∧
      y.regs 48 = x.regs 118 ∧ y.regs 49 = x.regs 96 ∧ y.regs 50 = x.regs 141 ∧
      y.regs 51 = jStar ∧ y.regs 52 = x.regs 119 ∧ y.regs 53 = x.regs 110 ∧ y.mem = x.mem := by
    unfold directRootGeometryArgs
    wram_exec [hCutoff]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨y, ExecBounded.of_execWithin_regOnly
    (by simp [directRootGeometryArgs, IsRegOnlyCode, IsRegOnlyOp]) hy.within, hPost⟩

private theorem directRootStoreArgs_exec {W L jStar : ℕ} {x : Data 144}
    (hPosition : Fits W (x.regs 96 + x.regs 120))
    (hWidth : Fits W (lagrangeWidth jStar)) (hCount : Fits W (lagrangeWidth jStar * x.regs 120)) :
    ∃ y, ExecBounded W L (directRootStoreArgs jStar) x y 3 ∧
      y.regs 124 = x.regs 96 + x.regs 120 ∧ y.regs 125 = lagrangeWidth jStar * x.regs 120 ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hPost⟩ : ∃ y, Exec W (directRootStoreArgs jStar) x y 3 ∧
      y.regs 124 = x.regs 96 + x.regs 120 ∧ y.regs 125 = lagrangeWidth jStar * x.regs 120 ∧ y.mem = x.mem := by
    unfold directRootStoreArgs
    wram_exec [hPosition, hWidth, hCount]
    exact ⟨rfl, rfl, rfl⟩
  exact ⟨y, ExecBounded.of_execWithin_regOnly
    (by simp [directRootStoreArgs, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy.within, hPost⟩

private theorem directRootReject_exec {W L : ℕ} (x : Data 144) :
    ∃ y, ExecBounded W L directRootReject x y 1 ∧ y.regs 94 = 0 ∧ y.mem = x.mem := by
  exact ⟨x.set 94 0, ExecBounded.const (fits_zero W), rfl, rfl⟩

private theorem directRootShift_exec {W L : ℕ} {x : Data 144} {src shift : Fin 144}
    (hZero : x.regs 121 = 0) (hSrc : Fits W (x.regs src)) :
    ∃ y, ExecBounded W L (.op (.bin .shiftRight 122 src shift)) x y 1 ∧
      ((Cond.eq (122 : Fin 144) 121).Holds y ↔ x.regs src < 2 ^ x.regs shift) ∧ y.mem = x.mem := by
  let shifted := x.regs src >>> x.regs shift
  have hFit : Fits W shifted := hSrc.of_le (by dsimp only [shifted]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..)
  refine ⟨x.set 122 shifted, ?_, ?_, rfl⟩
  · exact ExecBounded.bin (by simpa only [BinOp.eval] using hFit)
  · rw [Cond.holds_eq, Data.set_regs_self, Data.set_regs_of_ne (by decide : (121 : Fin 144) ≠ 122), hZero]
    dsimp only [shifted]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

private theorem directRootStores_exec {W L J jStar : ℕ} {x : Data 144}
    {path : DecodedPath} {compact : ℕ}
    (hOne : x.regs 115 = 1) (hWidth : x.regs 114 = lagrangeWidth J)
    (hD : x.regs 120 = truncationBlocks J jStar)
    (hShared : x.regs 56 = path.sharedMask % 2 ^ W)
    (hSharedHigh : x.regs 57 = path.sharedMask / 2 ^ W)
    (hAnswer : x.regs 54 = path.answerMask % 2 ^ W)
    (hAnswerHigh : x.regs 55 = path.answerMask / 2 ^ W)
    (hExpanded : x.regs 60 = expandedSharedWord path.sharedMask compact (lagrangeWidth J) % 2 ^ W)
    (hExpandedHigh : x.regs 61 = expandedSharedWord path.sharedMask compact (lagrangeWidth J) / 2 ^ W)
    (hj : jStar ≤ J)
    (hGeometryFit : Fits W (x.regs 96 + emitPathGeometryWords jStar (J - jStar)))
    (hHeaderEnd : x.regs 99 + 5 ≤ L) (hMaskEnd : x.regs 97 + 5 ≤ L) (hFit : Fits W L)
    (hSeparate : x.regs 99 + 5 ≤ x.regs 97) :
    ∃ y, ExecBounded W L (directRootStoreCode jStar) x y 25 ∧
      Block.HoldsList (x.regs 99) (directRootHeaderWords W jStar (J - jStar) (x.regs 96) path) y.mem ∧
      Block.HoldsList (x.regs 97) (directRootMaskWords W J compact path) y.mem ∧
      (∀ a, (a < x.regs 99 ∨ x.regs 99 + 5 ≤ a) → (a < x.regs 97 ∨ x.regs 97 + 5 ≤ a) →
        y.mem a = x.mem a) := by
  have hGeom : emitPathGeometryWords jStar (J - jStar) = truncationBlocks J jStar +
      lagrangeWidth jStar * truncationBlocks J jStar := by
    unfold emitPathGeometryWords truncationBlocks
    ring
  have hDpos : 0 < truncationBlocks J jStar := Nat.two_pow_pos _
  have hWidthFit : Fits W (lagrangeWidth jStar) := hGeometryFit.of_le (by
    have hh := Nat.le_mul_of_pos_right (lagrangeWidth jStar) hDpos
    omega)
  obtain ⟨a, ha, haPos, haCount, haMem⟩ := directRootStoreArgs_exec (W := W) (L := L)
    (by rw [hD]; exact hGeometryFit.of_le (by omega)) hWidthFit
    (by rw [hD]; exact hGeometryFit.of_le (by omega))
  have haReg (r : Fin 144) (hr : (directRootStoreArgs jStar).Preserves r) :
      a.regs r = x.regs r := ha.regs_eq hr
  have haOne := (haReg 115 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin])).trans hOne
  have ha99 := haReg 99 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin])
  have ha97 := haReg 97 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin])
  have hHFit : Fits W (a.regs 99 + directRootHeaderRegs.length) :=
    hFit.of_le (by rw [ha99]; exact hHeaderEnd)
  obtain ⟨b, hb, _, hbKeep, hbHeader, hbOutside⟩ := storeRegistersCode_exec 99 115 directRootHeaderRegs a
    (by decide) haOne (by decide) hHFit
  obtain ⟨b', hb'⟩ := storeRegistersCode_execBounded (L := L) 99 115 directRootHeaderRegs a (by decide)
    haOne hHFit (by rw [ha99]; exact hHeaderEnd)
  obtain ⟨rfl, _⟩ := hb.unique hb'.toExec
  -- The two stores use disjoint addresses and only advance their own cursors.
  have hbOne := (hbKeep 115 (by decide)).trans haOne
  have hb97 := (hbKeep 97 (by decide)).trans ha97
  have hMFit : Fits W (b.regs 97 + directRootMaskRegs.length) := hFit.of_le (by rw [hb97]; exact hMaskEnd)
  obtain ⟨y, hy, _, _, hyMasks, hyOutside⟩ := storeRegistersCode_exec 97 115 directRootMaskRegs b
    (by decide) hbOne (by decide) hMFit
  obtain ⟨y', hy'⟩ := storeRegistersCode_execBounded (L := L) 97 115 directRootMaskRegs b
    (by decide) hbOne hMFit (by rw [hb97]; exact hMaskEnd)
  obtain ⟨rfl, _⟩ := hy.unique hy'.toExec
  have hHead := hbHeader.frame (fun q _ hq' => hyOutside q (Or.inl (by
    rw [hb97]
    rw [ha99] at hq'
    change q < x.regs 99 + 5 at hq'
    omega)))
  have hHeadWords : directRootHeaderRegs.map a.regs =
      directRootHeaderWords W jStar (J - jStar) (x.regs 96) path := by
    have haShared := (haReg 56 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin])).trans hShared
    have haW := (haReg 114 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin])).trans hWidth
    have hStage := Nat.add_sub_of_le hj
    simp [directRootHeaderRegs, directRootHeaderWords, componentGeometryHeader,
      DescriptorGeometry.words, haOne, haShared, haW, haPos, haCount, hD, hStage, truncationBlocks, Nat.mul_comm]
  have hMaskWords : directRootMaskRegs.map b.regs = directRootMaskWords W J compact path := by
    have eq57 := ((hbKeep 57 (by decide)).trans (haReg 57 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin]))).trans hSharedHigh
    have eq54 := ((hbKeep 54 (by decide)).trans (haReg 54 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin]))).trans hAnswer
    have eq55 := ((hbKeep 55 (by decide)).trans (haReg 55 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin]))).trans hAnswerHigh
    have eq60 := ((hbKeep 60 (by decide)).trans (haReg 60 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin]))).trans hExpanded
    have eq61 := ((hbKeep 61 (by decide)).trans (haReg 61 (by simp [directRootStoreArgs, Code.Preserves, Op.dest, Op.bin]))).trans hExpandedHigh
    simp [directRootMaskRegs, directRootMaskWords, eq57, eq54, eq55, eq60, eq61]
  refine ⟨y, ha.seq (hb'.within.seq hy'.within), ?_, ?_, ?_⟩
  · rwa [ha99, hHeadWords] at hHead
  · rwa [hb97, hMaskWords] at hyMasks
  · intro addr hHead hMasks
    exact (hyOutside addr (by rw [hb97]; exact hMasks)).trans
      ((hbOutside addr (by rw [ha99]; exact hHead)).trans (congrFun haMem addr))

private structure DirectRootSharedInput (W L J jStar compact : ℕ) (path : DecodedPath) (x : Data 144) : Prop where
  valid : x.regs 94 = 1
  one : x.regs 115 = 1
  zero : x.regs 121 = 0
  width : x.regs 114 = lagrangeWidth J
  groups : x.regs 120 = truncationBlocks J jStar
  compact_eq : x.regs 113 = compact
  shared : x.regs 56 = path.sharedMask % 2 ^ W
  sharedHigh : x.regs 57 = path.sharedMask / 2 ^ W
  answer : x.regs 54 = path.answerMask % 2 ^ W
  answerHigh : x.regs 55 = path.answerMask / 2 ^ W
  wordPos : 0 < W
  wide : lagrangeWidth J ≤ 2 * W
  widthFit : Fits W (lagrangeWidth J)
  compactFit : Fits W compact
  sharedHighFit : Fits W (path.sharedMask / 2 ^ W)
  answerHighFit : Fits W (path.answerMask / 2 ^ W)
  cutoff : jStar ≤ J
  geometryFit : Fits W (x.regs 96 + emitPathGeometryWords jStar (J - jStar))
  headerEnd : x.regs 99 + 5 ≤ L
  masksEnd : x.regs 97 + 5 ≤ L
  fit : Fits W L
  separate : x.regs 99 + 5 ≤ x.regs 97

set_option maxHeartbeats 950000 in
private theorem directRootCheckShared_exec {W L J jStar compact : ℕ} {path : DecodedPath} {x : Data 144}
    (call : DirectRootSharedInput W L J jStar compact path x) :
    ∃ y, ExecBounded W L (directRootCheckShared jStar) x y (35 * lagrangeWidth J + 40) ∧
      (y.regs 94 = 1 ↔ compact < 2 ^ sharedPrefixCount path.sharedMask (lagrangeWidth J)) ∧
      (y.regs 94 = 1 →
        Block.HoldsList (x.regs 99) (directRootHeaderWords W jStar (J - jStar) (x.regs 96) path) y.mem ∧
        Block.HoldsList (x.regs 97) (directRootMaskWords W J compact path) y.mem) ∧
      (∀ a, (a < x.regs 99 ∨ x.regs 99 + 5 ≤ a) → (a < x.regs 97 ∨ x.regs 97 + 5 ≤ a) →
        y.mem a = x.mem a) := by
  let a₀ := x.comap directRootSharedBank
  have hWidth : a₀.regs 0 = lagrangeWidth J := call.width
  have hInput (k : Fin 21) (hk : k.val < 7) : Fits W (a₀.regs k) := by
    fin_cases k
    · exact call.width ▸ call.widthFit
    · exact call.shared ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact call.sharedHigh ▸ call.sharedHighFit
    · exact call.answer ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact call.answerHigh ▸ call.answerHighFit
    · exact call.compact_eq ▸ call.compactFit
    · exact call.zero ▸ fits_zero _
    all_goals contradiction
  have hShared : twoWordValue W (a₀.regs 1) (a₀.regs 2) = path.sharedMask := by
    change twoWordValue W (x.regs 56) (x.regs 57) = _
    rw [call.shared, call.sharedHigh, twoWordValue_split]
  have hAnswer : twoWordValue W (a₀.regs 3) (a₀.regs 4) = path.answerMask := by
    change twoWordValue W (x.regs 54) (x.regs 55) = _
    rw [call.answer, call.answerHigh, twoWordValue_split]
  have hCompact : twoWordValue W (a₀.regs 5) (a₀.regs 6) = compact := by
    change twoWordValue W (x.regs 113) (x.regs 121) = _
    rw [call.compact_eq, call.zero, twoWordValue_eq_add call.compactFit, Nat.zero_mul, Nat.add_zero]
  have hCall := wideSharedCode_exec a₀ call.wordPos (hWidth.symm ▸ call.wide) hInput
  dsimp only at hCall
  rw [hShared, hAnswer, hCompact, hWidth] at hCall
  obtain ⟨a, ha, ⟨haExpanded, haCount, haFits, haInput, haMem⟩, haOut⟩ :=
    ExecWithin.rename_post (x := x) (by decide : directRootSharedBank.Injective)
      (Q := fun u =>
        twoWordValue W (u.regs 7) (u.regs 8) = expandedSharedWord path.sharedMask compact (lagrangeWidth J) ∧
        u.regs 11 = sharedPrefixCount path.sharedMask (lagrangeWidth J) ∧
        Fits W (u.regs 7) ∧ (∀ r : Fin 21, r.val < 7 → u.regs r = a₀.regs r) ∧ u.mem = x.mem)
      (by
        obtain ⟨a, ha, hExpanded, _, hCount, _, hFits, _, _, _, hInput, hMem⟩ := hCall
        exact ⟨a, ha, hExpanded, hCount, hFits, hInput, hMem⟩)
  have haCount' : a.regs 64 = sharedPrefixCount path.sharedMask (lagrangeWidth J) := haCount
  have haExpanded' : a.regs 60 = expandedSharedWord path.sharedMask compact (lagrangeWidth J) % 2 ^ W :=
    (twoWordValue_low haFits).symm.trans (congrArg (· % 2 ^ W) haExpanded)
  have haExpandedHigh : a.regs 61 = expandedSharedWord path.sharedMask compact (lagrangeWidth J) / 2 ^ W :=
    (twoWordValue_high haFits).symm.trans (congrArg (· / 2 ^ W) haExpanded)
  have haCompact : a.regs 113 = compact := (haInput 5 (by decide)).trans call.compact_eq
  have haZero : a.regs 121 = 0 := (haInput 6 (by decide)).trans call.zero
  have ha' : ExecBounded W L (wideSharedCode.rename directRootSharedBank) x a
      (35 * lagrangeWidth J + 11) := ExecBounded.of_execWithin_regOnly (by decide) ha
  obtain ⟨b, hb, hbPad, hbMem⟩ :=
    directRootShift_exec (L := L) (shift := 64) haZero (haCompact ▸ call.compactFit)
  have hbPad' : (Cond.eq (122 : Fin 144) 121).Holds b ↔
      compact < 2 ^ sharedPrefixCount path.sharedMask (lagrangeWidth J) := by
    rwa [haCompact, haCount'] at hbPad
  by_cases hp : compact < 2 ^ sharedPrefixCount path.sharedMask (lagrangeWidth J)
  · have hbKeep (r : Fin 144) (hr : r ≠ 122) : b.regs r = a.regs r := hb.regs_eq (by simpa [Code.Preserves, Op.dest, Op.bin] using hr.symm)
    have hbr (r : Fin 144) (hr : r ≠ 122) (hr' : ∀ k, directRootSharedBank k ≠ r) :
        b.regs r = x.regs r := (hbKeep r hr).trans (haOut r hr')
    have hb96 := hbr 96 (by decide) (by decide)
    have hb97 := hbr 97 (by decide) (by decide)
    have hb99 := hbr 99 (by decide) (by decide)
    obtain ⟨y, hy, hyHeader, hyMask, hyMem⟩ := directRootStores_exec
      ((hbr 115 (by decide) (by decide)).trans call.one)
      ((hbKeep 114 (by decide)).trans ((haInput 0 (by decide)).trans call.width))
      ((hbr 120 (by decide) (by decide)).trans call.groups)
      ((hbKeep 56 (by decide)).trans ((haInput 1 (by decide)).trans call.shared))
      ((hbKeep 57 (by decide)).trans ((haInput 2 (by decide)).trans call.sharedHigh))
      ((hbKeep 54 (by decide)).trans ((haInput 3 (by decide)).trans call.answer))
      ((hbKeep 55 (by decide)).trans ((haInput 4 (by decide)).trans call.answerHigh))
      ((hbKeep 60 (by decide)).trans haExpanded') ((hbKeep 61 (by decide)).trans haExpandedHigh)
      call.cutoff (hb96.symm ▸ call.geometryFit) (hb99.symm ▸ call.headerEnd)
      (hb97.symm ▸ call.masksEnd) call.fit (hb99.symm ▸ hb97.symm ▸ call.separate)
    have hyFlag : y.regs 94 = 1 := (hy.regs_eq (by
      simp [directRootStoreCode, directRootStoreArgs, directRootHeaderRegs, directRootMaskRegs,
        storeRegistersCode, Code.Preserves, Op.dest, Op.bin])).trans
      ((hbr 94 (by decide) (by decide)).trans call.valid)
    refine ⟨y, (ha'.seq (hb.seq (hy.branch_pos (neg := directRootReject) (hbPad'.mpr hp)))).mono (by omega),
      iff_of_true hyFlag hp, fun _ => ⟨?_, ?_⟩, ?_⟩
    · rwa [hb99, hb96] at hyHeader
    · rwa [hb97] at hyMask
    · intro addr hHead hMask
      exact (hyMem addr (hb99.symm ▸ hHead) (hb97.symm ▸ hMask)).trans
        ((congrFun hbMem addr).trans (congrFun haMem addr))
  · obtain ⟨y, hy, hyFlag, hyMem⟩ := directRootReject_exec (W := W) (L := L) b
    have hyInvalid : y.regs 94 ≠ 1 := by rw [hyFlag]; decide
    exact ⟨y, (ha'.seq (hb.seq (hy.branch_neg (pos := directRootStoreCode jStar) (hp ∘ hbPad'.mp)))).mono (by omega),
      iff_of_false hyInvalid hp, fun h => (hyInvalid h).elim,
      fun p _ _ => congrFun (hyMem.trans (hbMem.trans haMem)) p⟩

private structure DirectRootEmitInput (W L J jStar compact : ℕ) (path : DecodedPath)
    (x : Data 144) : Prop where
  cutoff : jStar < J
  valid : x.regs 94 = 1
  one : x.regs 115 = 1
  zero : x.regs 121 = 0
  width : x.regs 114 = lagrangeWidth J
  groups : x.regs 120 = truncationBlocks J jStar
  compact_eq : x.regs 113 = compact
  depth : x.regs 119 = J - jStar
  sourceCount : x.regs 110 = nodeWorkspaceWords jStar (J - jStar)
  widthFit : Fits W (lagrangeWidth J)
  wide : lagrangeWidth J ≤ 2 * W
  compactFit : Fits W compact
  maskFits : path.sharedMask < 2 ^ lagrangeWidth J ∧ path.answerMask < 2 ^ lagrangeWidth J
  space : WidePathGeometryCall W L jStar (J - jStar) path
    ((((((x.set 48 (x.regs 118)).set 49 (x.regs 96)).set 50 (x.regs 141)).set 51 jStar).set 52 (x.regs 119)).set
      53 (x.regs 110) |>.comap directRootEmitBank)
  headerEnd : x.regs 99 + 5 ≤ x.regs 118
  sourceBeforeGeometry : x.regs 118 + nodeWorkspaceWords jStar (J - jStar) +
    rootMaskSuffixSize jStar (J - jStar) ≤ x.regs 96
  geometryBeforeMasks : x.regs 96 + emitPathGeometryWords jStar (J - jStar) ≤ x.regs 97
  masksBeforeWork : x.regs 97 + 5 ≤ x.regs 141
  fit : Fits W L

set_option maxHeartbeats 1100000 in
private theorem directRootEmitAndCheck_exec {W L J jStar compact : ℕ} {path : DecodedPath} {x : Data 144}
    (call : DirectRootEmitInput W L J jStar compact path x) :
    ∃ y, ExecBounded W L (directRootEmitAndCheck jStar) x y
      (widePathGeometryTime jStar (J - jStar) + 35 * lagrangeWidth J + 46) ∧
      (y.regs 94 = 1 ↔ compact < 2 ^ sharedPrefixCount path.sharedMask (lagrangeWidth J)) ∧
      (y.regs 94 = 1 →
        Block.HoldsList (x.regs 118) (wideRootWorkspaceWords W path) y.mem ∧
        Block.HoldsList (x.regs 96) (path.geometryWords jStar) y.mem ∧
        Block.HoldsList (x.regs 99) (directRootHeaderWords W jStar (J - jStar) (x.regs 96) path) y.mem ∧
        Block.HoldsList (x.regs 97) (directRootMaskWords W J compact path) y.mem) ∧
      (∀ a, (a < x.regs 96 ∨ x.regs 96 + emitPathGeometryWords jStar (J - jStar) ≤ a) →
        (a < x.regs 141 ∨ x.regs 141 + widePathGeometryWorkWords jStar (J - jStar) ≤ a) →
        (a < x.regs 99 ∨ x.regs 99 + 5 ≤ a) → (a < x.regs 97 ∨ x.regs 97 + 5 ≤ a) → y.mem a = x.mem a) := by
  have hCutoff : Fits W jStar := call.widthFit.of_le (by
    have h := Nat.lt_two_pow_self (n := J + 1)
    have hc := call.cutoff
    unfold lagrangeWidth
    omega)
  obtain ⟨a, ha, ha48, ha49, ha50, ha51, ha52, ha53, haMem⟩ := directRootGeometryArgs_exec (L := L) hCutoff
  have hac : WidePathGeometryCall W L jStar (J - jStar) path (a.comap directRootEmitBank) := by
    refine ⟨ha51, ha52.trans call.depth, ha53.trans call.sourceCount, call.space.depth_pos,
      call.space.shape, call.space.child_words, call.space.root_pivot, ?_, call.space.word_width,
      call.space.child_width, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | change Block.HoldsList (a.regs 48) _ a.mem; rw [ha48, haMem]; exact call.space.source
      | exact ha48.symm ▸ call.space.source_fit
      | exact ha49.symm ▸ call.space.geometry_fit
      | exact ha50.symm ▸ call.space.work_fit
      | exact ha48.symm ▸ call.space.source_bound
      | exact ha49.symm ▸ call.space.geometry_bound
      | exact ha50.symm ▸ call.space.work_bound
      | exact ha48.symm ▸ ha49.symm ▸ call.space.source_geometry
      | exact ha48.symm ▸ ha50.symm ▸ call.space.source_work
      | exact ha49.symm ▸ ha50.symm ▸ call.space.geometry_work
  obtain ⟨b, hb, hbResult, hbRegs⟩ := TreeMain.execBounded_rename_post
    (by decide : directRootEmitBank.Injective) (emitWidePathGeometryCode_bounded (a.comap directRootEmitBank) hac)
  have hbKeep (r : Fin 144) (hr : 64 ≤ r.val) : b.regs r = x.regs r := by
    apply (hbRegs r ?_).trans (ha.regs_eq ?_)
    · intro k hk
      exact (Nat.not_lt_of_ge hr) ((congrArg Fin.val hk) ▸ k.isLt)
    · have hne (i : Fin 144) (hi : i.val < 64) : r ≠ i :=
        fun he => (Nat.not_lt_of_ge hr) (he.symm ▸ hi)
      simp [directRootGeometryArgs, Code.Preserves, Op.dest,
        Ne.symm (hne 48 (by decide)), Ne.symm (hne 49 (by decide)), Ne.symm (hne 50 (by decide)),
        Ne.symm (hne 51 (by decide)), Ne.symm (hne 52 (by decide)), Ne.symm (hne 53 (by decide))]
  have hHighFit (v : ℕ) (hv : v < 2 ^ lagrangeWidth J) : Fits W (v / 2 ^ W) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add]
    exact hv.trans_le (Nat.pow_le_pow_right two_pos (by have := call.wide; omega))
  have hWorkEnd : x.regs 141 + widePathGeometryWorkWords jStar (J - jStar) ≤ L := call.space.work_bound
  have hHeader := call.headerEnd
  have hSrc := call.sourceBeforeGeometry
  have hGeom := call.geometryBeforeMasks
  have hMasks := call.masksBeforeWork
  have hbSharedInput : DirectRootSharedInput W L J jStar compact path b :=
    ⟨(hbKeep 94 (by decide)).trans call.valid, (hbKeep 115 (by decide)).trans call.one,
      (hbKeep 121 (by decide)).trans call.zero, (hbKeep 114 (by decide)).trans call.width,
      (hbKeep 120 (by decide)).trans call.groups, (hbKeep 113 (by decide)).trans call.compact_eq,
      hbResult.shared_low, hbResult.shared_high, hbResult.answer_low, hbResult.answer_high,
      by have := call.space.word_width; omega, call.wide, call.widthFit, call.compactFit,
      hHighFit _ call.maskFits.1, hHighFit _ call.maskFits.2, call.cutoff.le,
      (hbKeep 96 (by decide)).symm ▸ call.space.geometry_fit,
      by rw [hbKeep 99 (by decide)]; omega,
      by rw [hbKeep 97 (by decide)]; omega, call.fit,
      by rw [hbKeep 99 (by decide), hbKeep 97 (by decide)]; omega⟩
  obtain ⟨y, hy, hyValid, hyWords, hyOutside⟩ := directRootCheckShared_exec hbSharedInput
  have hyFrame (p : ℕ) (hp₁ : p < x.regs 99 ∨ x.regs 99 + 5 ≤ p)
      (hp₂ : p < x.regs 97 ∨ x.regs 97 + 5 ≤ p) : y.mem p = b.mem p :=
    hyOutside p ((hbKeep 99 (by decide)).symm ▸ hp₁) ((hbKeep 97 (by decide)).symm ▸ hp₂)
  have hbFrame (p : ℕ) (hp₁ : p < x.regs 96 ∨ x.regs 96 + emitPathGeometryWords jStar (J - jStar) ≤ p)
      (hp₂ : p < x.regs 141 ∨ x.regs 141 + widePathGeometryWorkWords jStar (J - jStar) ≤ p) :
      b.mem p = x.mem p :=
    (hbResult.outside p (ha49.symm ▸ hp₁) (ha50.symm ▸ hp₂)).trans (congrFun haMem p)
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hyValid, ?_,
    fun p hpGeo hpWork hpHead hpMasks => (hyFrame p hpHead hpMasks).trans (hbFrame p hpGeo hpWork)⟩
  intro hv
  obtain ⟨hyHeader, hyMasks⟩ := hyWords hv
  have hSource : Block.HoldsList (x.regs 118) (wideRootWorkspaceWords W path) x.mem := call.space.source
  have hGeometry : Block.HoldsList (x.regs 96) (path.geometryWords jStar) b.mem := ha49 ▸ hbResult.words
  refine ⟨hSource.frame ?_, hGeometry.frame ?_, ?_, ?_⟩
  · intro p hlo hhi
    rw [wideRootWorkspaceWords_length call.space.shape, ← Nat.add_assoc] at hhi
    exact (hyFrame p (Or.inr (by omega)) (Or.inl (by omega))).trans
      (hbFrame p (Or.inl (by omega)) (Or.inl (by omega)))
  · intro p hlo hhi
    rw [call.space.shape.geometry_length] at hhi
    exact hyFrame p (Or.inr (by omega)) (Or.inl (by omega))
  · rwa [hbKeep 99 (by decide), hbKeep 96 (by decide)] at hyHeader
  · rwa [hbKeep 97 (by decide)] at hyMasks

private structure DirectRootSpace (H J jStar count : ℕ) : Prop where
  header : prepComponentHeaderBase H count + 5 ≤ prepComponentCandidateBase H J jStar count 0
  preorder : prepComponentCandidateBase H J jStar count 0 + 1 + nodeWorkspaceWords jStar (J - jStar) +
      rootMaskSuffixSize jStar (J - jStar) ≤ prepComponentStackBase H J jStar count 0
  stack : prepComponentStackBase H J jStar count 0 + 3 * pathDecodeTaskCount (J - jStar) ≤
    prepComponentGeometryBase H J jStar count 0
  geometry : prepComponentGeometryBase H J jStar count 0 + emitPathGeometryWords jStar (J - jStar) ≤
    directRootMaskBase H J jStar count
  masks : directRootMaskBase H J jStar count + 5 ≤ prepComponentCandidateBase H J jStar count 1
  next : prepComponentCandidateBase H J jStar count 1 ≤ prepComponentModuliBase H J jStar count
  work : directRootGeometryWorkBase H J jStar count + widePathGeometryWorkWords jStar (J - jStar) ≤
    prepComponentWorkspaceEnd H J jStar count

private theorem directRootSpace {H J jStar count : ℕ} (hCount : 0 < count)
    (hj : jStar < J) (hJ : 3 ≤ J) : DirectRootSpace H J jStar count := by
  have h := prep_component_path_bounds H J jStar count 0 J le_rfl hj.le
  refine ⟨?_, directComponentWidePreorder_le_stack hj, h.stack, h.geometry,
    directComponentRootMasks_le_next hJ, ?_, directComponentGeometryWork_le_end hj⟩
  · simp only [prepComponentHeaderBase, prepComponentCandidateBase, prepComponentPathBase,
      Nat.zero_mul, Nat.add_zero]
    omega
  · unfold prepComponentModuliBase prepComponentCandidateBase
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hCount) _

open private listCode_injective_of_length from DesignPIR.Lib.TreeServers.ComponentPaths
open private path_digit_fits_of_accepted from DesignPIR.Lib.TreeServers.PrepRegionSource
open private sharedPrefixCount_eq_sharedRank from DesignPIR.Lib.RAddr.WideDirectRoot

/-- The parser can run on a padded candidate. After checking the high bits,
its exact result identifies a trace of the certified stage. -/
private theorem directRootParsedExact {W J jStar word : ℕ} {z b : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < J)
    (hW : 0 < W) (hSize : pathCodeLength J jStar ≤ W)
    (hCursor : z.regs 90 = 0) (hPacked : z.mem (z.regs 89) = word)
    (hPadding : word < 2 ^ pathCodeLength J jStar)
    (hr : WideReadPathResult W jStar (J - jStar) (z.comap directRootReadBank) (b.comap directRootReadBank)) :
    let stage := certifiedStage trunc hStar hj
    let parse := decodePath (pathReader W (z.comap directRootReadBank)) jStar (J - jStar) 0 none
    (b.regs 94 = 1 ↔ ∃ η : Fin stage.truncation.labels.count,
      word = TwoBuild.listCode (pathCode stage.trace η)) ∧
    ∀ path, parse = some path ↔ ∃ η : Fin stage.truncation.labels.count,
      word = TwoBuild.listCode (pathCode stage.trace η) ∧
      path = decodedPathOfTrace (J - jStar) (stage.trace.label η).val := by
  dsimp only
  let stage := certifiedStage trunc hStar hj
  let code := binaryDigits (pathCodeLength J jStar) word
  have hCodeLen : code.length = pathCodeLength J jStar := length_binaryDigits ..
  have hPack : Block.HoldsList (z.regs 89) (pack W (bitsOfList code)) z.mem :=
    holds_packedPathWord hj hSize hPadding hPacked
  have hExact (η : Fin stage.truncation.labels.count) :
      code = pathCode stage.trace η ↔ word = TwoBuild.listCode (pathCode stage.trace η) := by
    have hWord : TwoBuild.listCode code = word := TwoBuild.listCode_binaryDigits_of_lt hPadding
    exact ⟨fun he => hWord.symm.trans (congrArg TwoBuild.listCode he), fun he =>
      listCode_injective_of_length (hCodeLen.trans (length_pathCode stage.trace η).symm) (hWord.trans he)⟩
  have hCur : (z.comap directRootReadBank).regs 90 = ([] : List Bool).length := hCursor
  have hPack' : Block.HoldsList ((z.comap directRootReadBank).regs 89)
      (pack W (bitsOfList ([] ++ code ++ []))) (z.comap directRootReadBank).mem := by
    change Block.HoldsList (z.regs 89) (pack W (bitsOfList (code ++ []))) z.mem
    rwa [List.append_nil]
  refine ⟨(hr.packedCandidate stage.trace stage.trace_valid stage.trace_nodes hj hW [] code []
    hCur hCodeLen hPack').1.trans (exists_congr hExact), ?_⟩
  intro path
  change decodePath (fun o w => readField W (z.regs 89) o w z.mem) jStar (J - jStar) 0 none = some path ↔ _
  exact (decodePath_packed_candidate stage.trace stage.trace_valid stage.trace_nodes hj hW [] code []
    hCodeLen hPack' path).trans (exists_congr (fun η => and_congr_left' (hExact η)))

private theorem directRootReadInput {W L H J jStar count word : ℕ} {z : Data 144}
    (hSpace : DirectRootSpace H J jStar count) (hj : jStar < J)
    (hField : 2 * J + 2 < W) (hChild : lagrangeWidth (J - 1) < W)
    (hSize : pathCodeLength J jStar ≤ W) (hWord : Fits W word) (hFit : Fits W L)
    (hModuli : prepComponentModuliBase H J jStar count ≤ L)
    (hStage : z.regs 87 = jStar) (hDepth : z.regs 88 = J - jStar)
    (hStack : z.regs 86 = prepComponentStackBase H J jStar count 0)
    (hPacked : z.regs 89 = prepComponentCandidateBase H J jStar count 0)
    (hCursor : z.regs 90 = 0) (hSource : z.regs 91 = z.regs 89 + 1)
    (hSuffix : z.regs 92 = z.regs 91 + nodeWorkspaceWords jStar (J - jStar))
    (hCell : z.mem (z.regs 89) = word) :
    WideReadPathInput W L jStar (J - jStar) (z.comap directRootReadBank) := by
  let a := z.comap directRootReadBank
  have hWorkEnd : wideReadPathWorkspaceEnd jStar (J - jStar) a ≤ z.regs 86 := by
    unfold wideReadPathWorkspaceEnd readPathWorkspaceEnd
    change z.regs 91 + nodeWorkspaceWords jStar (J - jStar) + rootMaskSuffixSize jStar (J - jStar) ≤ _
    rw [hSource, hPacked, hStack]
    exact hSpace.preorder
  have hStackEnd : readPathStackEnd (J - jStar) a ≤ L := by
    change z.regs 86 + 3 * pathDecodeTaskCount (J - jStar) ≤ L
    rw [hStack]
    exact hSpace.stack.trans ((Nat.le_add_right ..).trans
      (hSpace.geometry.trans ((Nat.le_add_right ..).trans (hSpace.masks.trans (hSpace.next.trans hModuli)))))
  have hWorkL : wideReadPathWorkspaceEnd jStar (J - jStar) a ≤ L :=
    hWorkEnd.trans ((Nat.le_add_right ..).trans hStackEnd)
  have hPackedLt : z.regs 89 < L := by
    have hw : z.regs 91 ≤ wideReadPathWorkspaceEnd jStar (J - jStar) a :=
      (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    omega
  have hBitEnd : Fits W (z.regs 90 + traceCodeLength jStar (J - jStar)) := by
    rw [hCursor, Nat.zero_add]
    exact hSize.trans_lt Nat.lt_two_pow_self
  have hPackedIx (i : ℕ) (hi : i < traceCodeLength jStar (J - jStar)) :
      z.regs 89 + (z.regs 90 + i) / W = z.regs 89 := by
    rw [hCursor, Nat.zero_add, Nat.div_eq_of_lt (hi.trans_le hSize), Nat.add_zero]
  refine ⟨hStage, hDepth, ?_, ?_, hSuffix, hBitEnd, hFit.of_le hWorkL, hFit.of_le hStackEnd,
    hWorkL, hStackEnd, Or.inl hWorkEnd, ?_, ?_, ?_⟩
  · rwa [Nat.add_sub_of_le hj.le]
  · intro d hd
    rw [show jStar + d = J - 1 by omega]
    exact hChild
  · intro i hi
    change Fits W (z.regs 89 + (z.regs 90 + i) / W) ∧
      Fits W (z.mem (z.regs 89 + (z.regs 90 + i) / W)) ∧ z.regs 89 + (z.regs 90 + i) / W < L
    rw [hPackedIx i hi, hCell]
    exact ⟨hFit.of_le hPackedLt.le, hWord, hPackedLt⟩
  · intro i hi
    left
    change z.regs 89 + (z.regs 90 + i) / W < z.regs 91
    rw [hPackedIx i hi, hSource]
    exact Nat.lt_succ_self _
  · intro i hi
    left
    change z.regs 89 + (z.regs 90 + i) / W < z.regs 86
    rw [hPackedIx i hi]
    have hw : z.regs 91 ≤ wideReadPathWorkspaceEnd jStar (J - jStar) a :=
      (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    omega

private theorem directRootComponent_preserves (jStar : ℕ) (r : Fin 144) (hr : 128 ≤ r.val) :
    (directRootComponentCode jStar).Preserves r := by
  have hLow (k : Fin 144) (hk : k.val < 128) : k ≠ r :=
    fun he => (Nat.not_lt_of_ge hr) (he ▸ hk)
  have hRootRow (k : Fin 128) : directRootRowBank k ≠ r :=
    hLow _ k.isLt
  have hRootRead (k : Fin 95) : directRootReadBank k ≠ r :=
    hLow _ (k.isLt.trans (by decide))
  have hEmit (k : Fin 64) : directRootEmitBank k ≠ r :=
    hLow _ (k.isLt.trans (by decide))
  have hShared (k : Fin 21) : directRootSharedBank k ≠ r :=
    hLow _ ((by decide : ∀ k : Fin 21, (directRootSharedBank k).val < 128) k)
  unfold directRootComponentCode directRootCheckPath directRootEmitAndCheck directRootCheckShared
    directRootStoreCode directRootParserArgs directRootGeometryArgs directRootStoreArgs directRootReject
  simp only [Code.Preserves]
  repeat' apply And.intro
  all_goals try solve
    | exact Code.preserves_rename_of_forall_ne _ _ _ hRootRow
    | exact Code.preserves_rename_of_forall_ne _ _ _ hRootRead
    | exact Code.preserves_rename_of_forall_ne _ _ _ hEmit
    | exact Code.preserves_rename_of_forall_ne _ _ _ hShared
  all_goals simp only [storeRegistersCode, Code.Preserves, Op.dest, Op.bin, ne_eq,
    Option.some.injEq]
  all_goals first | (apply hLow; decide) | (intro h; cases h)

private theorem directRootParsedPath_nonempty {W J jStar : ℕ} {a b : Data 144}
    (hr : WideReadPathResult W jStar (J - jStar) (a.comap directRootReadBank) (b.comap directRootReadBank))
    (hCursor : a.regs 90 = 0) (hv : b.regs 94 = 1) :
    ∃ path, decodePath (pathReader W (a.comap directRootReadBank)) jStar (J - jStar) 0 none = some path := by
  have h := hr.valid
  change b.regs 94 = (decodePath (pathReader W (a.comap directRootReadBank)) jStar (J - jStar)
    (a.regs 90) none).isSome.toNat at h
  rw [hCursor, hv] at h
  cases hh : decodePath (pathReader W (a.comap directRootReadBank)) jStar (J - jStar) 0 none with
  | none => simp [hh] at h
  | some path => exact ⟨path, rfl⟩

private theorem directRootPathValidity {W J jStar digit : ℕ} {a b : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < J)
    (hW : 0 < W) (hSize : pathCodeLength J jStar ≤ W) (hCursor : a.regs 90 = 0)
    (hMem : a.mem (a.regs 89) = digit / componentSharedRadix J jStar 0)
    (hr : WideReadPathResult W jStar (J - jStar) (a.comap directRootReadBank) (b.comap directRootReadBank)) :
    ComponentDigitAccepted J jStar 0 digit trunc hStar →
      b.regs 94 = 1 ∧ digit / componentSharedRadix J jStar 0 < 2 ^ pathCodeLength J jStar := by
  intro h
  have hp := path_digit_fits_of_accepted trunc hStar h
  simp only [Nat.zero_mul, Nat.sub_zero] at hp
  refine ⟨(directRootParsedExact trunc hStar hj hW hSize hCursor hMem hp hr).1.mpr ?_, hp⟩
  unfold ComponentDigitAccepted at h
  generalize hTop : J - 0 * jStar = top at h
  rw [Nat.zero_mul, Nat.sub_zero] at hTop
  subst top
  obtain ⟨hh, η, he, _⟩ := h
  exact ⟨η, he⟩

private theorem directRootPathSharedCount {J jStar : ℕ} {trunc : Legacy.Statements.prop_truncation}
    {hStar : 1 ≤ jStar} {hj : jStar < J}
    (η : Fin (certifiedStage trunc hStar hj).truncation.labels.count) :
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (J - jStar) (stage.trace.label η).val
    sharedPrefixCount path.sharedMask (lagrangeWidth J) =
      (stage.truncation.labels.path η).sharedPositions.card := by
  dsimp only
  let stage := certifiedStage trunc hStar hj
  rw [sharedPrefixCount_eq_sharedRank, (decodedPathOfLabel_geometry stage.trace stage.trace_valid η).2.1,
    finset_position_mask_eq_record_position_mask]
  exact shared_rank_eq_card _ (record_position_mask_testBit _)

private theorem directRootMaskFit {J jStar : ℕ} {trunc : Legacy.Statements.prop_truncation}
    {hStar : 1 ≤ jStar} {hj : jStar < J}
    (η : Fin (certifiedStage trunc hStar hj).truncation.labels.count) :
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (J - jStar) (stage.trace.label η).val
    path.sharedMask < 2 ^ lagrangeWidth J ∧ path.answerMask < 2 ^ lagrangeWidth J := by
  dsimp only
  let stage := certifiedStage trunc hStar hj
  rw [(decodedPathOfLabel_geometry stage.trace stage.trace_valid η).2.1,
    (decodedPathOfLabel_geometry stage.trace stage.trace_valid η).1]
  exact ⟨finsetPositionMask_fits _, finsetPositionMask_fits _⟩

set_option maxHeartbeats 1500000 in
private theorem directRootCanonicalShape {W J jStar : ℕ} {trunc : Legacy.Statements.prop_truncation}
    {hStar : 1 ≤ jStar} {hj : jStar < J}
    (η : Fin (certifiedStage trunc hStar hj).truncation.labels.count)
    (hChild : lagrangeWidth (J - 1) < W) (hField : stageFieldDegree J < W) :
    let stage := certifiedStage trunc hStar hj
    let path := decodedPathOfTrace (J - jStar) (stage.trace.label η).val
    (match path with
      | .terminal _ => False
      | .node _ left right => ∀ v ∈ left.workspaceWords ++ right.workspaceWords, Fits W v) ∧
    (match path with
      | .terminal _ => False
      | .node row _ _ => row.liftedAnswer.testBit row.pivot = true) := by
  let stage := certifiedStage trunc hStar hj
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj)
  have hEq : jStar + d = J - 1 := by omega
  have hWidth' : lagrangeWidth (jStar + d) ≤ W := hEq.symm ▸ hChild.le
  have hField' : stageFieldDegree (jStar + d) ≤ W := by
    unfold stageFieldDegree at *
    omega
  have general {D : ℕ} (h : D = d + 1) {stages : TruncationStages jStar D}
      (hValid : TruncationStages.Valid D stages) (trace : TruncationTrace jStar D stages) :
      (match decodedPathOfTrace D trace with
        | .terminal _ => False
        | .node _ left right => ∀ v ∈ left.workspaceWords ++ right.workspaceWords, Fits W v) ∧
      (match decodedPathOfTrace D trace with
        | .terminal _ => False
        | .node row _ _ => row.liftedAnswer.testBit row.pivot = true) := by
    subst D
    exact widePathGeometryTraceRoot hValid trace hWidth' hField'
  exact general hd stage.trace_valid.1 (stage.trace.label η).val

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
/-- The wide root has the same component digit predicate as the original
single-word driver. It preserves the other component rows and the fold prefix. -/
theorem direct_root_component_execBounded {W L H J jStar count slot : ℕ} {x : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hCount : 0 < count)
    (hj : jStar < J) (hJ : 3 ≤ J) (hChild : lagrangeWidth (J - 1) < W)
    (hWidth : lagrangeWidth J ≤ 2 * W) (hField : stageFieldDegree J < W)
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x)
    (hComponent : Fits W (2 ^ componentBits J jStar count)) (hFit : Fits W L)
    (hEnd : prepComponentWorkspaceEnd H J jStar count ≤ L)
    (hRows : ∀ f : Fin 6, x.mem (H + f.val) =
      componentRow J jStar 0 (componentPairDigit J jStar count slot ⟨0, hCount⟩) f) :
    ∃ y, ExecBounded W L (directRootComponentCode jStar) x y (directRootComponentTime J jStar) ∧
      (∀ r : Fin 144, 128 ≤ r.val → y.regs r = x.regs r) ∧
      (y.regs 94 = 1 ↔ ComponentDigitAccepted J jStar 0
        (componentPairDigit J jStar count slot ⟨0, hCount⟩) trunc hStar) ∧
      (y.regs 94 = 1 → DirectRootComponentAt W H J jStar count slot hCount trunc hStar y.mem) ∧
      ∀ a, (a < prepComponentCandidateBase H J jStar count 0 ∨
        prepComponentCandidateBase H J jStar count 1 ≤ a) →
        (a < prepComponentHeaderBase H count ∨ prepComponentHeaderBase H count + 5 ≤ a) →
        (a < directRootGeometryWorkBase H J jStar count ∨
          directRootGeometryWorkBase H J jStar count + widePathGeometryWorkWords jStar (J - jStar) ≤ a) →
        y.mem a = x.mem a := by
  let i : Fin count := ⟨0, hCount⟩
  let digit := componentPairDigit J jStar count slot i
  let word := digit / componentSharedRadix J jStar 0
  let compact := digit % componentSharedRadix J jStar 0
  let C := prepComponentCandidateBase H J jStar count 0
  let N := prepComponentCandidateBase H J jStar count 1
  let S := prepComponentStackBase H J jStar count 0
  let G := prepComponentGeometryBase H J jStar count 0
  let M := directRootMaskBase H J jStar count
  let A := prepComponentHeaderBase H count
  let F := directRootGeometryWorkBase H J jStar count
  let d := J - jStar
  let work := widePathGeometryWorkWords jStar d
  let geom := emitPathGeometryWords jStar d
  let pre := nodeWorkspaceWords jStar d
  let suffix := rootMaskSuffixSize jStar d
  let stage := certifiedStage trunc hStar hj
  have space := directRootSpace (H := H) hCount hj hJ
  have hAH : H + 6 * count = A := rfl
  have hAC : A + 5 ≤ C := space.header
  have hCS : C + 1 + pre + suffix ≤ S := space.preorder
  have hSG : S + 3 * pathDecodeTaskCount d ≤ G := space.stack
  have hGM : G + geom ≤ M := space.geometry
  have hMN : M + 5 ≤ N := space.masks
  have hNF : N ≤ F := space.next.trans (Nat.le_add_right ..)
  have hFL : F + work ≤ L := space.work.trans hEnd
  have hModuli : prepComponentModuliBase H J jStar count ≤ L := (Nat.le_add_right ..).trans
    (show F ≤ L by omega)
  have hW : 0 < W := by omega
  have hField' : 2 * J + 2 < W := by unfold stageFieldDegree at hField; omega
  have hWidthFit : Fits W (lagrangeWidth J) :=
    (Nat.sub_le (2 ^ (J + 1)) 1).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : J + 1 < W))
  have hSize : pathCodeLength J jStar ≤ W := by
    have he := prep_component_path_width i rfl hStar hComponent
    simpa only [i, Nat.zero_mul, Nat.sub_zero] using he.le
  have hDigit : Fits W digit := hComponent.of_le
    ((component_pair_digit_lt J jStar count slot i).le.trans (component_pair_radix_le J jStar count i))
  have hWord : Fits W word := hDigit.of_le (Nat.div_le_self ..)
  have hCompact : Fits W compact := hDigit.of_le (Nat.mod_le ..)
  obtain ⟨a, ha₀, haRegs, haMem⟩ := prep_component_select_row_code_execWithin hLayout hCount (hFit.of_le hModuli)
  have ha : ExecBounded W L (prepComponentSelectRowCode 0) x a 11 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha₀
  have haC : a.regs 105 = C := haRegs.candidate
  have haS : a.regs 106 = S := haRegs.stack
  have haG : a.regs 107 = G := haRegs.geometry
  have haM : a.regs 108 = M := haRegs.ancestry
  have haA : a.regs 109 = A := by simpa using haRegs.header
  have haF : a.regs 141 = F :=
    (ha.regs_eq (by decide : (prepComponentSelectRowCode 0).Preserves 141)).trans hLayout.scalarBase
  have haRows (f : Fin 6) : (a.comap directRootRowBank).mem ((a.comap directRootRowBank).regs 104 + f.val) =
      componentRow J jStar 0 digit f := by
    change a.mem (a.regs 104 + f.val) = _
    simpa [haRegs.component, haMem] using hRows f
  have haEnd : a.regs 104 + 5 < L := by simp [haRegs.component]; omega
  have haRow0 : (a.comap directRootRowBank).mem ((a.comap directRootRowBank).regs 104) = J := by
    simpa [componentRow] using haRows 0
  have haPreFit : Fits W ((a.comap directRootRowBank).regs 105 + 1) :=
    hFit.of_le (by change a.regs 105 + 1 ≤ L; rw [haC]; omega)
  have haBound : a.regs 105 < L := haC.symm ▸ (show C < L by omega)
  obtain ⟨s, hs₀, ⟨hsSetup, hsMem⟩, hsOut⟩ := TreeMain.execBoundedExact_rename_post
    (by decide : directRootRowBank.Injective)
    (direct_root_row_setup_execBoundedExact (L := L) haRow0
      (haRows 1) (show _ = word from haRows 4) (show _ = compact from haRows 5)
      hj.le hField' (hFit.of_le haEnd.le) haPreFit haEnd haBound)
  have hs := hs₀.within
  have hsF : s.regs 141 = F := (hsOut 141 (by decide)).trans haF
  have hsS : s.regs 86 = S := hsSetup.stack.trans haS
  have hsC : s.regs 89 = C := hsSetup.packed.trans haC
  have hsPre : s.regs 91 = C + 1 := hsSetup.preorder.trans (congrArg (· + 1) haC)
  have hsG : s.regs 96 = G := hsSetup.geometry.trans haG
  have hsM : s.regs 97 = M := hsSetup.ancestry.trans haM
  have hsA : s.regs 99 = A := hsSetup.header.trans haA
  have hsPacked : s.mem = Function.update x.mem C word := by
    change s.mem = Function.update a.mem (a.regs 105) word at hsMem
    simpa only [haMem, haC] using hsMem
  obtain ⟨z, hz, hzPre, hzDepth, hzGroups, hzCount, hzSuffix, hzZero, hzMem⟩ :=
    directRootParserArgs_exec (L := L) hj hsSetup.depth hsSetup.one (by
      rw [hsPre]
      exact hFit.of_le ((show C + 1 + prepComponentPreorderWords J jStar = S from rfl).trans_le (by omega)))
  have hzSave (r : Fin 144) (hr : (directRootParserArgs jStar).Preserves r) : z.regs r = s.regs r :=
    hz.regs_eq hr
  have hz86 := (hzSave 86 (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsS
  have hz87 := (hzSave 87 (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsSetup.cutoff
  have hz88 := (hzSave 88 (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsSetup.depth
  have hz89 := (hzSave 89 (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsC
  have hz90 := (hzSave 90 (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsSetup.cursor
  have hz91 := (hzSave 91 (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsPre
  have hzWord : z.mem (z.regs 89) = word := by rw [hzMem, hz89, hsPacked, Function.update_self]
  have hzInput := directRootReadInput space hj hField' hChild hSize hWord hFit hModuli
    hz87 hz88 hz86 hz89 hz90 (hz89.symm ▸ hz91)
    (by rw [hzSuffix, hz91, hsPre]) hzWord
  obtain ⟨b, hb, hbResult, hbOut⟩ := TreeMain.execBounded_rename_post
    (by decide : directRootReadBank.Injective) (readWidePathCode_bounded (z.comap directRootReadBank) hzInput)
  have hbSaved (r : Fin 144) (hr : 95 ≤ r.val) (hReg : (directRootParserArgs jStar).Preserves r) :
      b.regs r = s.regs r :=
    (hbOut r (fun k he => (Nat.not_lt_of_ge hr) ((congrArg Fin.val he) ▸ k.isLt))).trans (hzSave r hReg)
  have hb96 := (hbSaved 96 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsG
  have hb97 := (hbSaved 97 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsM
  have hb99 := (hbSaved 99 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsA
  have hb113 := (hbSaved 113 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans
    hsSetup.sharedWord
  have hb114 := (hbSaved 114 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans
    hsSetup.recordWidth
  have hb115 := (hbSaved 115 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans
    hsSetup.one
  have hb117 := (hbSaved 117 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans
    hsSetup.pathWord
  have hb118 := (hbOut 118 (by decide)).trans (hzPre.trans hsPre)
  have hb119 := (hbOut 119 (by decide)).trans hzDepth
  have hb120 := (hbOut 120 (by decide)).trans hzGroups
  have hb110 := (hbOut 110 (by decide)).trans hzCount
  have hb121 := (hbOut 121 (by decide)).trans hzZero
  have hb141 := (hbSaved 141 (by decide) (by simp [directRootParserArgs, Code.Preserves, Op.dest, Op.bin])).trans hsF
  have hbBefore (p : ℕ) (hp : p < C ∨ N ≤ p) : b.mem p = x.mem p := by
    have hP : p < z.regs 91 ∨ wideReadPathWorkspaceEnd jStar d (z.comap directRootReadBank) ≤ p := by
      change p < z.regs 91 ∨ z.regs 91 + pre + suffix ≤ p
      rw [hz91]
      exact hp.imp (fun h => by omega) (fun h => by omega)
    have hS' : p < z.regs 86 ∨ readPathStackEnd d (z.comap directRootReadBank) ≤ p := by
      change p < z.regs 86 ∨ z.regs 86 + 3 * pathDecodeTaskCount d ≤ p
      rw [hz86]
      exact hp.imp (fun h => by omega) (fun h => by omega)
    have hNe : p ≠ C := by rcases hp <;> omega
    exact (hbResult.outside p hP hS').trans (by change z.mem p = x.mem p; rw [hzMem, hsPacked, Function.update_of_ne hNe])
  have hGuard : (Cond.eq (94 : Fin 144) 115).Holds b ↔ b.regs 94 = 1 := by rw [Cond.holds_eq, hb115]
  have hAccept := directRootPathValidity trunc hStar hj hW hSize hz90 hzWord hbResult
  let t := wideReadPathTime jStar d
  have finish {y : Data 144} {u : ℕ}
      (hy : ExecBounded W L (.branch (.eq 94 115) (directRootCheckPath jStar) directRootReject) b y u)
      (ht : u ≤ widePathGeometryTime jStar d + 35 * lagrangeWidth J + 75) :
      ExecBounded W L (directRootComponentCode jStar) x y (directRootComponentTime J jStar) := by
    have he := ha.seq (hs.seq (hz.seq (hb.seq hy)))
    exact he.mono (by unfold directRootComponentTime; dsimp only [d] at ht; omega)
  have reject {y : Data 144} (hy : ExecBounded W L (directRootComponentCode jStar) x y
      (directRootComponentTime J jStar)) (hFlag : y.regs 94 = 0) (hMem : y.mem = b.mem)
      (hNo : ¬ ComponentDigitAccepted J jStar 0 digit trunc hStar) :
      (∀ r : Fin 144, 128 ≤ r.val → y.regs r = x.regs r) ∧
      (y.regs 94 = 1 ↔ ComponentDigitAccepted J jStar 0 digit trunc hStar) ∧
      (y.regs 94 = 1 → DirectRootComponentAt W H J jStar count slot hCount trunc hStar y.mem) ∧
      ∀ p, (p < C ∨ N ≤ p) → (p < A ∨ A + 5 ≤ p) →
        (p < F ∨ F + work ≤ p) → y.mem p = x.mem p := by
    have hNoFlag : y.regs 94 ≠ 1 := by rw [hFlag]; decide
    exact ⟨fun r hr => hy.regs_eq (directRootComponent_preserves _ r hr),
      iff_of_false hNoFlag hNo, fun h => (hNoFlag h).elim, fun p hp _ _ =>
      (congrFun hMem p).trans (hbBefore p hp)⟩
  by_cases hParsed : b.regs 94 = 1
  · obtain ⟨path, hPath⟩ := directRootParsedPath_nonempty hbResult hz90 hParsed
    have hParsedAt : decodePath (pathReader W (z.comap directRootReadBank)) jStar d
        ((z.comap directRootReadBank).regs 90) none = some path := by
      rw [show (z.comap directRootReadBank).regs 90 = 0 from hz90]
      exact hPath
    have hbCursor : b.regs 90 = pathCodeLength J jStar := by
      have hh := (hbResult.decoded path hParsedAt).1
      change b.regs 90 = z.regs 90 + traceCodeLength jStar d at hh
      simpa only [hz90, Nat.zero_add, pathCodeLength, d] using hh
    obtain ⟨c, hc, hcP, hcMem⟩ :=
      directRootShift_exec (L := L) (shift := 90) hb121 (hb117 ▸ hWord)
    have hcPad : (Cond.eq (122 : Fin 144) 121).Holds c ↔ word < 2 ^ pathCodeLength J jStar := by
      rwa [hbCursor, hb117] at hcP
    by_cases hPad : word < 2 ^ pathCodeLength J jStar
    · have hExact := (directRootParsedExact trunc hStar hj hW hSize hz90 hzWord hPad hbResult).2
      obtain ⟨η, hCode, hCanonical⟩ := (hExact path).mp hPath
      have hGeometry := geometryWorkspace_decodedPathOfTrace stage.trace_valid.1 (stage.trace.label η).val
        (stage.trace.label η).property
      have hShape : GeometryWorkspace jStar d path := hCanonical.symm ▸ hGeometry
      have hTrace := directRootCanonicalShape η hChild hField
      have hBounds := directRootMaskFit η
      dsimp only at hTrace hBounds
      rw [← hCanonical] at hTrace hBounds
      have hRank : sharedPrefixCount path.sharedMask (lagrangeWidth J) =
          (stage.truncation.labels.path η).sharedPositions.card := hCanonical.symm ▸ directRootPathSharedCount η
      have hbPreorder : Block.HoldsList (C + 1) (wideRootWorkspaceWords W path) b.mem := by
        have hh := (hbResult.decoded path hParsedAt).2.2
        change Block.HoldsList (z.regs 91) _ b.mem at hh
        rwa [hz91] at hh
      have hcKeep (r : Fin 144) (hr : r ≠ 122) : c.regs r = b.regs r :=
        hc.regs_eq (by simpa [Code.Preserves, Op.dest, Op.bin] using hr.symm)
      have h96 := (hcKeep 96 (by decide)).trans hb96
      have h97 := (hcKeep 97 (by decide)).trans hb97
      have h99 := (hcKeep 99 (by decide)).trans hb99
      have h118 := (hcKeep 118 (by decide)).trans hb118
      have h141 := (hcKeep 141 (by decide)).trans hb141
      have h119 := (hcKeep 119 (by decide)).trans hb119
      have h110 := (hcKeep 110 (by decide)).trans hb110
      have hcInput : DirectRootEmitInput W L J jStar compact path c := by
        refine ⟨hj, (hcKeep 94 (by decide)).trans hParsed, (hcKeep 115 (by decide)).trans hb115,
          (hcKeep 121 (by decide)).trans hb121, (hcKeep 114 (by decide)).trans hb114,
          (hcKeep 120 (by decide)).trans hb120, (hcKeep 113 (by decide)).trans hb113, h119, h110,
          hWidthFit, hWidth, hCompact, hBounds, ?_, ?_, ?_, ?_, ?_, hFit⟩
        · refine {
            stage := rfl
            depth_eq := h119
            source_count := h110
            depth_pos := Nat.sub_pos_of_lt hj
            shape := hShape
            child_words := by cases path <;> exact hTrace.1
            root_pivot := by cases path <;> exact hTrace.2
            source := ?_
            word_width := ?_
            child_width := ?_
            source_fit := ?_
            geometry_fit := ?_
            work_fit := ?_
            source_bound := ?_
            geometry_bound := ?_
            work_bound := ?_
            source_geometry := ?_
            source_work := ?_
            geometry_work := ?_ }
          · change Block.HoldsList (c.regs 118) _ c.mem
            rwa [h118, hcMem]
          · omega
          · change lagrangeWidth (jStar + (d - 1)) < W
            rwa [show jStar + (d - 1) = J - 1 by dsimp only [d]; omega]
          · apply hFit.of_le
            change c.regs 118 + pre + suffix ≤ L
            rw [h118]
            omega
          · apply hFit.of_le
            change c.regs 96 + geom ≤ L
            rw [h96]
            omega
          · apply hFit.of_le
            change c.regs 141 + work ≤ L
            rwa [h141]
          · change c.regs 118 + pre + suffix ≤ L
            rw [h118]
            omega
          · change c.regs 96 + geom ≤ L
            rw [h96]
            omega
          · change c.regs 141 + work ≤ L
            rwa [h141]
          · left
            change c.regs 118 + pre + suffix ≤ c.regs 96
            rw [h118, h96]
            omega
          · left
            change c.regs 118 + pre + suffix ≤ c.regs 141
            rw [h118, h141]
            omega
          · left
            change c.regs 96 + geom ≤ c.regs 141
            rw [h96, h141]
            omega
        · rw [h99, h118]
          omega
        · change c.regs 118 + pre + suffix ≤ c.regs 96
          rw [h118, h96]
          omega
        · rwa [h96, h97]
        · rw [h97, h141]
          omega
      obtain ⟨y, hy, hyValid, hyWords, hyOutside⟩ := directRootEmitAndCheck_exec hcInput
      have hRun := finish ((hc.seq (hy.branch_pos (neg := directRootReject) (hcPad.mpr hPad))).branch_pos
        (neg := directRootReject) (hGuard.mpr hParsed)) (by dsimp only [d]; omega)
      refine ⟨y, hRun, fun r hr => hRun.regs_eq (directRootComponent_preserves _ r hr), ?_, ?_, ?_⟩
      · rw [hyValid, hRank]
        constructor
        · intro h
          unfold ComponentDigitAccepted
          generalize hTop : J - 0 * jStar = top
          rw [Nat.zero_mul, Nat.sub_zero] at hTop
          subst top
          exact ⟨hj, η, hCode, by simpa [alphabetBits] using h⟩
        · intro h
          unfold ComponentDigitAccepted at h
          generalize hTop : J - 0 * jStar = top at h
          rw [Nat.zero_mul, Nat.sub_zero] at hTop
          subst top
          obtain ⟨hj', η', hCode', hCompact'⟩ := h
          have hPath' := (hExact _).mpr ⟨η', hCode', rfl⟩
          have hEq := Option.some.inj (hPath.symm.trans hPath')
          have he := directRootPathSharedCount (hj := hj) η'
          dsimp only at he
          rw [← hEq, hRank] at he
          simpa [alphabetBits, he] using hCompact'
      · intro hv
        obtain ⟨hPre, hGeo, hHeader, hMasks⟩ := hyWords hv
        have hpHead := hHeader.get 0 (show 0 < 5 by decide)
        change y.mem (c.regs 99 + 0) = 1 at hpHead
        refine ⟨by rwa [h99, Nat.add_zero] at hpHead, ?_⟩
        intro n j u tower hj' p hp
        have he : j = J := by simpa using u.stage_eq
        subst j
        have hDec := decode_component_path_word u tower trunc hStar hj p hSize
          (show z.mem (z.regs 89) = componentRow J jStar 0
            (((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val) 4 from hp.symm ▸ hzWord)
        have he := Option.some.inj (hPath.symm.trans hDec)
        change DirectRootGeometryAt W H J jStar count compact
          (decodedPathOfTrace (J - jStar) (stage.trace.label p.1).val) y.mem
        rw [← he]
        rw [h118] at hPre
        rw [h96] at hGeo
        rw [h99, h96] at hHeader
        rw [h97] at hMasks
        exact ⟨hPre, hGeo, hHeader, hMasks⟩
      · intro p hp hpHead hpWork
        have hGeom : p < c.regs 96 ∨ c.regs 96 + geom ≤ p := by
          rw [h96]
          exact hp.imp (fun h => by omega) (fun h => by omega)
        have hMask : p < c.regs 97 ∨ c.regs 97 + 5 ≤ p := by
          rw [h97]
          exact hp.imp (fun h => by omega) (fun h => by omega)
        exact (hyOutside p hGeom (h141.symm ▸ hpWork) (h99.symm ▸ hpHead) hMask).trans
          ((congrFun hcMem p).trans (hbBefore p hp))
    · obtain ⟨y, hy, hyFlag, hyMem⟩ := directRootReject_exec (W := W) (L := L) c
      have hRun := finish ((hc.seq (hy.branch_neg (pos := directRootEmitAndCheck jStar)
        (hPad ∘ hcPad.mp))).branch_pos (neg := directRootReject) (hGuard.mpr hParsed)) (by omega)
      exact ⟨y, hRun, reject hRun hyFlag (hyMem.trans hcMem) (fun h => hPad (hAccept h).2)⟩
  · obtain ⟨y, hy, hyFlag, hyMem⟩ := directRootReject_exec (W := W) (L := L) b
    have hRun := finish (hy.branch_neg (pos := directRootCheckPath jStar) (hParsed ∘ hGuard.mp)) (by omega)
    exact ⟨y, hRun, reject hRun hyFlag hyMem (fun h => hParsed (hAccept h).1)⟩

private def directComponentStepCode (jStar : ℕ) (i : ℕ) : Code Basis.standard 144 :=
  match i with
  | 0 => directRootComponentCode jStar
  | k + 1 => .seq (prepComponentSelectRowCode (k + 1))
      ((prepComponentDriverCode jStar).rename directRootRowBank)

/-- A rejected row prevents subsequent ancestor calls. -/
def directComponentAncestorsCode (jStar : ℕ) : ℕ → Code Basis.standard 144
  | 0 => .op (.copy 94 94)
  | i + 1 => .seq (directComponentAncestorsCode jStar i) <|
    .branch (.eq 94 131) (directComponentStepCode jStar i) (.op (.copy 94 94))

private theorem direct_component_ancestors_code_execBounded {W L jStar done T : ℕ}
    (P : ℕ → Data 144 → Prop) {x : Data 144} (hInitial : P 0 x)
    (hOne : ∀ i a, P i a → a.regs 131 = 1)
    (hStep : ∀ i < done, ∀ a, P i a → a.regs 94 = 1 →
      ∃ y, ExecBounded W L (directComponentStepCode jStar i) a y T ∧ P (i + 1) y)
    (hSkip : ∀ i < done, ∀ a, P i a → a.regs 94 ≠ 1 → P (i + 1) a) :
    ∃ y, ExecBounded W L (directComponentAncestorsCode jStar done) x y ((T + 3) * done + 1) ∧
      P done y := by
  induction done with
  | zero =>
    refine ⟨x, ?_, hInitial⟩
    simpa only [directComponentAncestorsCode, Nat.mul_zero, Nat.zero_add, Data.set, Function.update_eq_self] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := x) (d := 94) (s := 94))
  | succ done ih =>
    obtain ⟨a, ha, haP⟩ := ih (fun i hi => hStep i (hi.trans (Nat.lt_succ_self _)))
      (fun i hi => hSkip i (hi.trans (Nat.lt_succ_self _)))
    have hCond : (Cond.eq (94 : Fin 144) 131).Holds a ↔ a.regs 94 = 1 := by rw [Cond.holds_eq, hOne done a haP]
    by_cases hv : a.regs 94 = 1
    · obtain ⟨y, hy, hyP⟩ := hStep done (Nat.lt_succ_self _) a haP hv
      refine ⟨y, (ha.seq (hy.branch_pos (neg := .op (.copy 94 94)) (hCond.mpr hv))).mono ?_, hyP⟩
      rw [Nat.mul_succ]
      omega
    · have hd : ExecBounded W L (.op (.copy 94 94) : Code Basis.standard 144) a a 1 := by
        simpa only [Data.set, Function.update_eq_self] using
          (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := a) (d := 94) (s := 94))
      refine ⟨a, (ha.seq (hd.branch_neg (pos := directComponentStepCode jStar done) (hv ∘ hCond.mp))).mono ?_,
        hSkip done (Nat.lt_succ_self _) a haP hv⟩
      rw [Nat.mul_succ]
      omega

open private prep_component_candidate_mono PrepComponentLayoutRegisters.frame PrepComponentRowAt.frame
  from DesignPIR.Lib.TreeServers.PrepRegionSource

set_option maxHeartbeats 1700000 in
/-- Execute the guarded sweep with a single wide root and narrow descendants. -/
theorem direct_component_ancestors_execBounded {W L H J jStar count slot T : ℕ} {x : Data 144}
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hCount : 0 < count)
    (hLayout : PrepComponentLayoutRegisters H J jStar count slot x) (hValid : x.regs 94 = 1)
    (hStage : count * jStar < J) (hJ : 3 ≤ J) (hWidth : lagrangeWidth J ≤ 2 * W)
    (hChild : lagrangeWidth (J - 1) < W) (hField : stageFieldDegree J < W)
    (hShift : ∀ i : Fin count, 0 < i.val → Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hComp : Fits W (2 ^ componentBits J jStar count))
    (hFit : Fits W L) (hEnd : prepComponentWorkspaceEnd H J jStar count ≤ L)
    (hRows : ∀ (i : Fin count) (field : Fin 6), x.mem (H + 6 * i.val + field.val) =
      componentRow J jStar i.val (componentPairDigit J jStar count slot i) field)
    (hRootTime : directRootComponentTime J jStar ≤ T)
    (hTime : ∀ i : Fin count, 0 < i.val →
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
        (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T) :
    ∃ y, ExecBounded W L (directComponentAncestorsCode jStar count) x y ((T + 3) * count + 1) ∧
      DirectComponentAncestorsResult W H J jStar count slot count hCount trunc hStar x y := by
  let P := fun done => DirectComponentAncestorsResult W H J jStar count slot done hCount trunc hStar x
  have hj : jStar < J := (Nat.le_mul_of_pos_left _ hCount).trans_lt hStage
  have hBound : prepComponentModuliBase H J jStar count ≤ L :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans hEnd)))
  refine direct_component_ancestors_code_execBounded P
    ⟨hLayout, ?_, ?_, ?_, hRows, fun _ _ => rfl⟩ (fun _ _ h => h.layout.one) ?_ ?_
  · simp only [hValid, true_iff]
    exact fun i hi => (Nat.not_lt_zero _ hi).elim
  · exact fun hi => (Nat.not_lt_zero _ hi).elim
  · exact fun i _ hi => (Nat.not_lt_zero _ hi).elim
  · intro k hk a hA haFlag
    cases k with
    | zero =>
      obtain ⟨y, hy, hyr, hyv, hyRoot, hyOutside⟩ := direct_root_component_execBounded trunc hStar
        hCount hj hJ hChild hWidth hField hA.layout hComp hFit hEnd
        (fun f => by simpa using hA.component ⟨0, hCount⟩ f)
      have hOld (p : ℕ) (hp : p < H + 6 * count) : y.mem p = a.mem p := by
        have hPath : p < prepComponentCandidateBase H J jStar count 0 := by
          simp [prepComponentCandidateBase, prepComponentPathBase]
          omega
        have hWork : p < directRootGeometryWorkBase H J jStar count := by
          simp only [directRootGeometryWorkBase, prepComponentScalarBase, prepComponentModuliBase,
            prepComponentCandidateBase, prepComponentPathBase]
          omega
        exact hyOutside p (Or.inl hPath) (Or.inl hp) (Or.inl hWork)
      refine ⟨y, hy.mono hRootTime, PrepComponentLayoutRegisters.frame hA.layout hyr, ?_, fun _ => hyRoot, ?_, ?_, ?_⟩
      · refine hyv.trans ⟨?_, fun hh => hh ⟨0, hCount⟩ (Nat.zero_lt_succ _)⟩
        intro h i hi
        obtain rfl : i = ⟨0, hCount⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
        exact h
      · intro i hi hi' _
        omega
      · intro i field
        rw [hOld]
        · exact hA.component i field
        · have := i.isLt
          have := field.isLt
          omega
      · intro p hp
        exact (hOld p (by omega)).trans (hA.preservedPrefix p hp)
    | succ k =>
      let i : Fin count := ⟨k + 1, hk⟩
      have hi : 0 < i.val := Nat.succ_pos _
      have hTop : jStar < J - i.val * jStar := by
        have hm : (i.val + 1) * jStar ≤ count * jStar := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
      have hDesc : J - i.val * jStar ≤ J - 1 := by
        have hh : jStar ≤ i.val * jStar := Nat.le_mul_of_pos_left _ hi
        omega
      have hTopWidth : lagrangeWidth (J - i.val * jStar) < W :=
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hDesc 1)) 1).trans_lt hChild
      have hField' : 2 * (J - i.val * jStar) + 2 < W := by
        unfold stageFieldDegree at hField
        have := Nat.sub_le J (i.val * jStar)
        omega
      obtain ⟨y, hy, hyReg, hyValid, hyHeader, hyUsed, hyFrame⟩ := prep_component_step_execBounded i trunc hStar
        hA.layout hTop hTopWidth hField' (hShift i hi) hComp hFit hBound (hA.component i)
      have hAll := hA.valid.mp haFlag
      have hOld (p : ℕ) (hp : p < H + 6 * count) : y.mem p = a.mem p := by
        apply hyFrame
        · left
          change p < H + 17 * count + i.val * prepComponentPathStride J jStar
          omega
        · left
          change p < H + 6 * count + 5 * i.val
          omega
      refine ⟨y, hy.mono (hTime i hi), PrepComponentLayoutRegisters.frame hA.layout hyReg, ?_, ?_, ?_, ?_, ?_⟩
      · refine hyValid.trans ⟨?_, fun h => h i (Nat.lt_succ_self _)⟩
        intro h j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
        · exact hAll j hj'
        · obtain rfl : j = i := Fin.ext hj'
          exact h
      · intro _ _
        refine (hA.root hi haFlag).frame hj hJ ?_ ?_
        · intro p hlo hp
          apply hyFrame p (Or.inl (hp.trans_le (prep_component_candidate_mono H J jStar count hi)))
          right
          have hl : H + 17 * count ≤ p := (Nat.le_add_right ..).trans hlo
          change H + 6 * count + 5 * (i.val + 1) ≤ p
          have := i.isLt
          omega
        · intro p _ hp
          apply hyFrame p
          · left
            change p < H + 17 * count + i.val * prepComponentPathStride J jStar
            unfold prepComponentHeaderBase at hp
            omega
          · left
            change p < H + 6 * count + 5 * i.val
            unfold prepComponentHeaderBase at hp
            omega
      · intro j hjPos hj hyFlag
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
        · refine PrepComponentRowAt.frame (hA.rows j hjPos hj' haFlag) ?_ ?_
          · intro p hlo hp
            apply hyFrame p (Or.inl (hp.trans_le (prep_component_candidate_mono H J jStar count hj')))
            right
            have hl : H + 17 * count ≤ p := (Nat.le_add_right ..).trans hlo
            change H + 6 * count + 5 * (i.val + 1) ≤ p
            have := i.isLt
            omega
          · intro p _ hp
            apply hyFrame p
            · left
              change p < H + 17 * count + i.val * prepComponentPathStride J jStar
              unfold prepComponentHeaderBase at hp
              have := j.isLt
              omega
            · left
              change p < H + 6 * count + 5 * i.val
              change p < H + 6 * count + 5 * (j.val + 1) at hp
              change j.val < i.val at hj'
              omega
        · obtain rfl : j = i := Fin.ext hj'
          exact ⟨hyHeader hyFlag, hyUsed⟩
      · intro j field
        rw [hOld]
        · exact hA.component j field
        · have := j.isLt
          have := field.isLt
          omega
      · intro p hp
        exact (hOld p (by omega)).trans (hA.preservedPrefix p hp)
  · intro k hk a hA hv
    refine ⟨hA.layout, ⟨fun h => (hv h).elim, ?_⟩, fun _ h => (hv h).elim,
      fun _ _ _ h => (hv h).elim, hA.component, hA.preservedPrefix⟩
    intro h
    exact hA.valid.mpr fun i hi => h i (hi.trans (Nat.lt_succ_self _))

open private prefixDecoder prefixHeader LeafPreparationSeeds leafPreparationInputCode
  leafPreparationInitCode leafPreparationModuliCode leaf_preparation_input_execBounded
  leaf_preparation_init_execBounded leaf_preparation_moduli_execBounded LeafPreparationHeaderAt.frame
  from DesignPIR.Lib.TreeServers.LeafPreparationPrefix

private theorem DirectComponentAncestorsResult.frame_before_moduli {W H J jStar count slot done : ℕ}
    {hCount : 0 < count} {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {origin x y : Data 144}
    (h : DirectComponentAncestorsResult W H J jStar count slot done hCount trunc hStar origin x)
    (hj : jStar < J) (hJ : 3 ≤ J)
    (hRegs : ∀ i, y.regs i = x.regs i)
    (hMem : ∀ p < prepComponentModuliBase H J jStar count, y.mem p = x.mem p) :
    DirectComponentAncestorsResult W H J jStar count slot done hCount trunc hStar origin y := by
  have hBase : H + 6 * count ≤ prepComponentModuliBase H J jStar count := by
    unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  refine ⟨PrepComponentLayoutRegisters.frame h.layout (fun i _ => hRegs i), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRegs 94]
    exact h.valid
  · intro hDone hFlag
    refine (h.root hDone ((hRegs 94).symm.trans hFlag)).frame hj hJ ?_ ?_
    · intro p _ hp
      exact hMem p (hp.trans_le (prep_component_candidate_mono H J jStar count hCount))
    · intro p _ hp
      have hh := Nat.mul_le_mul_left 5 hCount
      apply hMem p
      unfold prepComponentHeaderBase at hp
      unfold prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
      omega
  · intro i hi hi' hv
    exact (h.rows i hi hi' ((hRegs 94).symm.trans hv)).frame_before_moduli hMem
  · intro i f
    have hi := Nat.mul_le_mul_left 6 (Nat.succ_le_of_lt i.isLt)
    have hf := f.isLt
    exact (hMem _ ((by omega : H + 6 * i.val + f.val < H + 6 * count).trans_le hBase)).trans (h.component i f)
  · intro a ha
    exact (hMem a (ha.trans_le ((Nat.le_add_right ..).trans hBase))).trans (h.preservedPrefix a ha)

private def directLeafPreparationCoreCode (jStar count maxDepth : ℕ) : Code Basis.standard 166 :=
  .seq (leafPreparationInitCode jStar maxDepth) <|
  .seq ((prepComponentRowsCode jStar count).rename prefixDecoder) <|
  .seq ((directComponentAncestorsCode jStar count).rename prefixDecoder) <|
  .branch (.eq (prefixDecoder 94) (prefixDecoder 131)) (leafPreparationModuliCode jStar)
    (.op (.copy (prefixDecoder 94) (prefixDecoder 94)))

/-- Prepare the split component while preserving the fold's input registers. -/
def directLeafPreparationPrefixCode {r : ℕ} (banks : LeafPreparationBanks r) (jStar count maxDepth : ℕ) :
    Code Basis.standard r :=
  .seq (leafPreparationInputCode banks) ((directLeafPreparationCoreCode jStar count maxDepth).rename banks.work)

set_option maxHeartbeats 900000 in
private theorem direct_leaf_preparation_core_execBounded {W L J jStar level maxDepth slot n header words T : ℕ}
    {x : Data 166} (hx : LeafPreparationSeeds J slot n header words x)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (hStage : (level + 1) * jStar < J) (hJ : 3 ≤ J)
    (hJFit : Fits W J) (hSlot : slot < 2 ^ componentBits J jStar (level + 1))
    (hComponent : Fits W (2 ^ componentBits J jStar (level + 1)))
    (hWidth : lagrangeWidth J ≤ 2 * W) (hChild : lagrangeWidth (J - 1) < W)
    (hField : stageFieldDegree J < W)
    (hShift : ∀ i : Fin (level + 1), 0 < i.val →
      Fits W (alphabetBits jStar i.val * lagrangeWidth (J - i.val * jStar)))
    (hRootTime : directRootComponentTime J jStar ≤ T)
    (hTime : ∀ i : Fin (level + 1), 0 < i.val →
      11 + (22 + readComponentGeometryTime jStar (J - i.val * jStar - jStar) +
      (6 * lagrangeWidth (J - i.val * jStar) + 24)) ≤ T)
    (hSize : answerScratchSliceCount maxDepth ≤ n) (hFit : Fits W L) :
    let count := level + 1
    let H := header + 1 + words
    let span := n / answerScratchSliceCount maxDepth
    H + n ≤ L → prepComponentWorkspaceEnd H J jStar count ≤ H + span → J + 1 ≤ span →
    ∃ y, ExecBounded W L (directLeafPreparationCoreCode jStar count maxDepth) x y
        (57 + componentDecodeTime count + ((T + 3) * count + 1) +
          modulusTableTime (stageFieldDegree J) + stageModulusTableTime (J + 1)) ∧
      DirectLeafPreparedComponent prefixDecoder prefixHeader W H J jStar level slot span trunc hStar x y := by
  dsimp only
  let count := level + 1
  have hCount : 0 < count := Nat.succ_pos _
  let H := header + 1 + words
  let M := answerScratchSliceCount maxDepth
  let span := n / M
  let src := prepComponentModuliBase H J jStar count
  let dst := H + span
  intro hEnd hWorkspace hStageRoom
  change H + n ≤ L at hEnd
  change prepComponentWorkspaceEnd H J jStar count ≤ dst at hWorkspace
  change J + 1 ≤ span at hStageRoom
  have hCutoff : jStar ≤ J := (Nat.le_mul_of_pos_left _ hCount).trans hStage.le
  have hDegreeFit : Fits W (stageFieldDegree jStar) :=
    (show stageFieldDegree jStar ≤ stageFieldDegree J by unfold stageFieldDegree; omega).trans_lt
      (hField.trans Nat.lt_two_pow_self)
  have hSpan : span ≤ n := Nat.div_le_self ..
  have hDst : dst ≤ L := (Nat.add_le_add_left hSpan H).trans hEnd
  have hModuliEnd : src + stageFieldDegree J < dst := by
    have hScalar : prepComponentScalarBase H J jStar count ≤ prepComponentWorkspaceEnd H J jStar count := by
      unfold prepComponentWorkspaceEnd
      omega
    have hd : prepComponentScalarBase H J jStar count = src + (stageFieldDegree J + 1) := rfl
    exact (show src + stageFieldDegree J < prepComponentScalarBase H J jStar count by rw [hd]; omega).trans_le
      (hScalar.trans hWorkspace)
  have hRowsEnd : H + 6 * count ≤ src := by
    unfold src prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  have hSrcBelow : src ≤ L := (Nat.le_add_right ..).trans (hModuliEnd.le.trans hDst)
  have hM : 2 ≤ M := by unfold M answerScratchSliceCount; omega
  have hSpanDouble : 2 * span ≤ n := (Nat.mul_le_mul_right span hM).trans (answer_scratch_slices_words_le n M)
  have hDstEnd : dst + (J + 1) ≤ L := by
    dsimp only [dst]
    omega
  obtain ⟨a, ha, haReady, haMem⟩ := leaf_preparation_init_execBounded (maxDepth := maxDepth)
    hx hSize (hFit.of_le hEnd) hDegreeFit
  obtain ⟨haBase, haStage, haSlot, haOne, haHeaderStage, haDegree, haScratch, haSpan, haHeaderBase,
    haModulusBase⟩ := haReady
  have hDecoder : Function.Injective prefixDecoder := Fin.castAdd_injective 144 22
  obtain ⟨b, hb, ⟨hbLayout, hbValid, hbRows, hbMem⟩, hbRegs⟩ := TreeMain.execBounded_rename_post hDecoder
    (prep_component_rows_code_execBounded hStage.le hCount haBase haStage haSlot haOne
      hJFit hSlot hComponent (hFit.of_le (hWorkspace.trans hDst)) hFit (hRowsEnd.trans hSrcBelow))
  obtain ⟨c, hc, hcRows, hcRegs⟩ := TreeMain.execBounded_rename_post hDecoder
    (direct_component_ancestors_execBounded trunc hStar hCount hbLayout hbValid hStage hJ hWidth hChild
      hField hShift hComponent hFit (hWorkspace.trans hDst) hbRows hRootTime hTime)
  have hHeaderKeep (i : Fin 7) (k : Fin 144) : prefixDecoder k ≠ prefixHeader i := by
    intro h
    have he := congrArg Fin.val h
    change k.val = 144 + i.val at he
    have := k.isLt
    omega
  have hcHeader (i : Fin 7) : c.regs (prefixHeader i) = a.regs (prefixHeader i) :=
    (hcRegs _ (hHeaderKeep i)).trans (hbRegs _ (hHeaderKeep i))
  have haHeader : LeafPreparationHeaderAt prefixHeader J jStar H span a :=
    ⟨haHeaderStage, haDegree, haScratch, haSpan, haHeaderBase, haModulusBase⟩
  have hcHeaderAt := LeafPreparationHeaderAt.frame haHeader (fun i _ => hcHeader i)
  have hcAncestors : DirectComponentAncestorsResult W H J jStar count slot count hCount trunc hStar
      (x.comap prefixDecoder) (c.comap prefixDecoder) :=
    ⟨hcRows.layout, hcRows.valid, hcRows.root, hcRows.rows, hcRows.component, fun p hp =>
      (hcRows.preservedPrefix p hp).trans ((hbMem p (Or.inl hp)).trans (congrFun haMem p))⟩
  have hCond : (Cond.eq (prefixDecoder 94) (prefixDecoder 131)).Holds c ↔ c.regs (prefixDecoder 94) = 1 := by
    have he : c.regs (prefixDecoder 131) = 1 := hcRows.layout.one
    rw [Cond.holds_eq, he]
  by_cases hv : c.regs (prefixDecoder 94) = 1
  · obtain ⟨y, hy, hyCutoff, hyDegree, hyModuli, hyRegs, hyMem⟩ := leaf_preparation_moduli_execBounded
      hcHeaderAt.initialStage hcRows.layout.one hcRows.layout.moduliBase hcHeaderAt.stageModuliBase
      hCutoff hField hFit hModuliEnd hDstEnd
    have hKeep (k : Fin 144) : (y.comap prefixDecoder).regs k = (c.comap prefixDecoder).regs k := by
      have hk : (prefixDecoder k).val < 151 := k.isLt.trans (by decide)
      exact hyRegs _ hk (hHeaderKeep 1 k)
    have hHeader (i : Fin 7) (hi : i ≠ 1) : y.regs (prefixHeader i) = c.regs (prefixHeader i) := by
      have hVal : (prefixHeader i).val < 151 := Nat.add_lt_add_left i.isLt _
      apply hyRegs _ hVal
      intro he
      exact hi (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
    have hRun := ha.seq (hb.seq (hc.seq (hy.branch_pos
      (neg := .op (.copy (prefixDecoder 94) (prefixDecoder 94))) (hCond.mpr hv))))
    refine ⟨y, hRun.mono ?_,
      ⟨hcAncestors.frame_before_moduli ((Nat.le_mul_of_pos_left jStar hCount).trans_lt hStage) hJ hKeep hyMem,
        LeafPreparationHeaderAt.frame hcHeaderAt hHeader, fun _ => ⟨hyCutoff, hyDegree, hyModuli⟩⟩⟩
    dsimp only [count]
    omega
  · have hIdle : ExecBounded W L (.op (.copy (prefixDecoder 94) (prefixDecoder 94)) : Code Basis.standard 166) c c 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := c) (d := prefixDecoder 94) (s := prefixDecoder 94))
    have hRun := ha.seq (hb.seq (hc.seq (hIdle.branch_neg (pos := leafPreparationModuliCode jStar) (hv ∘ hCond.mp))))
    exact ⟨c, hRun.mono (by dsimp only [count]; omega), hcAncestors, hcHeaderAt, fun he => (hv he).elim⟩

set_option maxHeartbeats 950000 in
/-- Prepare the component geometry from a split direct fold, keeping the registers
and packed accumulator available to the occupied and padded continuations. -/
theorem direct_leaf_preparation_prefix_execBounded {r W L n jStar level maxDepth T : ℕ}
    (banks : LeafPreparationBanks r) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hStageReg : x.regs (banks.fold 10) = firstTreeStage n)
    (hSlot : x.regs banks.component = i.divNat.val) (hOne : x.regs (banks.fold 5) = 1)
    (hN : x.regs (banks.fold 26) = n)
    (hHeader : x.regs (banks.fold 30) = answerLeafHeader .direct W n jStar level)
    (hWords : x.regs (banks.fold 31) = packedWordCount W (answerLeafLength n jStar level)) :
    let J := firstTreeStage n
    let H := answerLeafScratchBase .direct W n jStar level
    let count := level + 1
    let span := n / answerScratchSliceCount maxDepth
    count * jStar < J → 3 ≤ J → Fits W J → Fits W (answerLeafComponents n jStar level) →
    lagrangeWidth J ≤ 2 * W → lagrangeWidth (J - 1) < W → stageFieldDegree J < W →
    (∀ k : Fin count, 0 < k.val → Fits W (alphabetBits jStar k.val * lagrangeWidth (J - k.val * jStar))) →
    directRootComponentTime J jStar ≤ T →
    (∀ k : Fin count, 0 < k.val →
      11 + (22 + readComponentGeometryTime jStar (J - k.val * jStar - jStar) +
        (6 * lagrangeWidth (J - k.val * jStar) + 24)) ≤ T) →
    answerScratchSliceCount maxDepth ≤ n → Fits W L → H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar count ≤ H + span → J + 1 ≤ span →
    ∃ y, ExecBounded W L (directLeafPreparationPrefixCode banks jStar count maxDepth) x y
        (leafPreparationPrefixTime J count T) ∧
      (∀ k : Fin 64, y.regs (banks.fold k) = x.regs (banks.fold k)) ∧
      y.regs banks.component = i.divNat.val ∧
      DirectLeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        W H J jStar level i.divNat.val span trunc hStar x y := by
  dsimp only
  intro hStage hJ hJFit hComp hWidth hChild hField hShift hRootTime hTime hSize hFit hEnd hWork hStageRoom
  let J := firstTreeStage n
  let H := answerLeafScratchBase .direct W n jStar level
  let span := n / answerScratchSliceCount maxDepth
  let count := level + 1
  obtain ⟨a, ha, haSeeds, haMem, haRegs⟩ := leaf_preparation_input_execBounded (W := W) (L := L) banks
    hStageReg hSlot hOne hN hHeader hWords
  obtain ⟨y, hy, hyReady, hyRegs⟩ := TreeMain.execBounded_rename_post banks.workInjective
    (direct_leaf_preparation_core_execBounded haSeeds trunc hStar hStage hJ hJFit i.divNat.isLt
      hComp hWidth hChild hField hShift hRootTime hTime hSize hFit hEnd hWork hStageRoom)
  have hyHeader : LeafPreparationHeaderAt (leafPreparationHeaderBank banks) J jStar H span y :=
    ⟨hyReady.headerAt.initialStage, hyReady.headerAt.degree, hyReady.headerAt.scratchBase,
      hyReady.headerAt.sliceWidth, hyReady.headerAt.componentBase, hyReady.headerAt.stageModuliBase⟩
  have hAnc := hyReady.ancestors
  have hyPrepared : DirectLeafPreparedComponent (leafPreparationDecoderBank banks)
      (leafPreparationHeaderBank banks) W H J jStar level i.divNat.val span trunc hStar x y :=
    ⟨⟨hAnc.layout, hAnc.valid, hAnc.root, hAnc.rows, hAnc.component, fun p hp =>
      (hAnc.preservedPrefix p hp).trans (congrFun haMem p)⟩, hyHeader, hyReady.modulus⟩
  have hyOut (k : Fin r) (hk : ∀ j, banks.work j ≠ k) : y.regs k = x.regs k := (hyRegs k hk).trans (haRegs k hk)
  refine ⟨y, (ha.seq hy).mono ?_,
    fun k => hyOut _ (fun j => (banks.foldSeparate k j).symm),
    (hyOut _ (fun k => (banks.componentSeparate k).symm)).trans hSlot, hyPrepared⟩
  unfold leafPreparationPrefixTime
  omega

end DesignPIR.Lib.RTreeTime
