import DesignPIR.Lib.RAddr.WidePathGeometry
import DesignPIR.Lib.RAddr.WideSharedCode
import DesignPIR.Lib.RAddr.WideAnswerCoordinate
import DesignPIR.Lib.TwoServers.WidePairRank

open private twoPathBank_ne_low from DesignPIR.Lib.TwoServers.WidePathDecode
open private fits_from_table_bound weighted_choose_le from DesignPIR.Lib.RAddr.WideAnswerCoordinate

/-! The pair decoder for narrow words uses a split preorder and two-word root masks. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RAddr Summaries TwoServers

/-- Shift the old geometry base above the enlarged parser workspace. -/
def directPairGeometryBase (H J jStar : ℕ) : ℕ :=
  twoPrepGeometryBase H J jStar + rootMaskSuffixSize jStar (J - jStar)

private def directPairWorkBase (H J jStar : ℕ) : ℕ :=
  directPairGeometryBase H J jStar + emitPathGeometryWords jStar (J - jStar)

/-- Exclusive end of the parser, retained geometry, and geometry scratch. -/
def directPairDecodeEnd (H J jStar : ℕ) : ℕ :=
  directPairWorkBase H J jStar + widePathGeometryWorkWords jStar (J - jStar)

def directPairDecodeSteps (J jStar : ℕ) : ℕ :=
  100 + wideReadPathTime jStar (J - jStar) + widePathGeometryTime jStar (J - jStar) +
    35 * lagrangeWidth J + wideAnswerCoordinateSteps (lagrangeWidth J) J

/-- The retained pair uses the original low registers and slots 58–60 for the
high shared mask, expanded shared word, and answer mask. -/
structure DirectRankedPairData {J jStar : ℕ} (W H : ℕ) (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels) (x : Data 160) : Prop where
  coordinate : x.regs 3 = (TwoBuild.answerCoord J (tabulationCoordinate T.dataValid.labels_valid p)).val
  path : x.regs 30 = twoPathRoot H
  pathSpan : x.regs 31 = nodeWorkspaceWords jStar (J - jStar)
  preorder : Block.HoldsList (twoPathRoot H)
    (wideRootWorkspaceWords W (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val)) x.mem
  geometry : x.regs 23 = directPairGeometryBase H J jStar
  positions : x.regs 24 = directPairGeometryBase H J jStar + truncationBlocks J jStar
  geometryWords : Block.HoldsList (directPairGeometryBase H J jStar)
    ((decodedPathOfTrace (J - jStar) (T.construction.label p.1).val).geometryWords jStar) x.mem
  sharedMask : twoWordValue W (x.regs 26) (x.regs 58) =
    finsetPositionMask (T.labels.path p.1).sharedPositions
  sharedWord : twoWordValue W (x.regs 27) (x.regs 59) =
    expandedSharedWord (twoWordValue W (x.regs 26) (x.regs 58))
      (TwoBuild.wordCode TwoBuild.binaryLetter (T.labels.path p.1).sharedPositions p.2).val
      (lagrangeWidth J)
  answerMask : twoWordValue W (x.regs 28) (x.regs 60) =
    finsetPositionMask (T.labels.path p.1).answerSet
  sharedMaskLowFits : Fits W (x.regs 26)
  sharedMaskHighFits : Fits W (x.regs 58)
  sharedWordLowFits : Fits W (x.regs 27)
  sharedWordHighFits : Fits W (x.regs 59)
  answerMaskLowFits : Fits W (x.regs 28)
  answerMaskHighFits : Fits W (x.regs 60)

private def directPairStack (H J jStar : ℕ) : ℕ :=
  twoPathStack H J jStar + rootMaskSuffixSize jStar (J - jStar)

private def directPairSizeCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.const 66 (14 + 5 * jStar))) <|
  .seq (.op (.bin .sub 67 14 5)) <|
  .seq (.op (.bin .mul 31 66 67)) <|
  .seq (.op (.const 68 5)) <|
  .seq (.op (.bin .mul 68 68 152)) <|
  .seq (.op (.bin .sub 31 31 68)) <|
  .seq (.op (.copy 30 155)) (.op (.bin .add 156 155 31))

private def directPairLayoutCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.const 66 3)) <|
  .seq (.op (.bin .sub 67 11 5)) <|
  .seq (.op (.bin .mul 67 67 66)) <|
  .seq (.op (.const 68 2)) <|
  .seq (.op (.bin .add 67 67 68)) <|
  .seq (.op (.bin .add 150 150 67)) <|
  .seq (.op (.bin .add 68 14 14)) <|
  .seq (.op (.bin .sub 68 68 5)) <|
  .seq (.op (.bin .mul 68 68 66)) <|
  .seq (.op (.bin .add 23 150 68)) <|
  .seq (.op (.bin .add 24 23 14)) <|
  .seq (.op (.const 69 (lagrangeWidth jStar + 1))) <|
  .seq (.op (.bin .mul 69 69 14)) <|
  .seq (.op (.bin .add 32 23 69)) <|
  .seq (.op (.bin .add 69 11 5)) <|
  .seq (.op (.bin .shiftLeft 69 5 69)) <|
  .seq (.op (.bin .sub 33 69 5)) (.op (.copy 34 152))

private def directPairParseCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (packedPairInputCode.rename twoServerBank) <|
  .seq (twoPathArgsCode jStar) <|
  .seq (directPairSizeCode jStar) <|
  .seq (directPairLayoutCode jStar) (readWidePathCode.rename twoPathBank)

private def directPairGeometryBank : Fin 64 → Fin 160 :=
  fun i => ⟨64 + i.val, by have := i.isLt; omega⟩

private def directPairGeometryArgs (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (.op (.copy 112 30)) <|
  .seq (.op (.copy 113 23)) <|
  .seq (.op (.copy 114 32)) <|
  .seq (.op (.const 115 jStar)) <|
  .seq (.op (.copy 116 34)) (.op (.copy 117 31))

private def directPairGeometryOutputs : Code Basis.standard 160 :=
  .seq (.op (.copy 28 118)) <|
  .seq (.op (.copy 60 119)) <|
  .seq (.op (.copy 26 120)) (.op (.copy 58 121))

private def directPairGeometryCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (directPairGeometryArgs jStar) <|
  .seq (emitWidePathGeometryCode.rename directPairGeometryBank) directPairGeometryOutputs

private def directPairSharedBank : Fin 21 → Fin 160 :=
  ![33, 26, 58, 28, 60, 27, 37, 39, 40, 41, 42, 43, 44, 64, 65, 66, 67, 68, 69, 70, 71]

private def directPairRankBank : Fin 24 → Fin 160 :=
  ![33, 11, 28, 41, 3, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 82, 79, 80, 81]

private def directPairRankInput : Code Basis.standard 160 := .op (.copy 82 60)

private def directPairReject : Code Basis.standard 160 :=
  .seq (.op (.const 4 0)) (.op (.const 3 0))

private def directPairRankOutputs : Code Basis.standard 160 :=
  .seq (.op (.copy 27 39)) <|
  .seq (.op (.copy 59 40)) (.op (.const 4 1))

private def directPairSharedRankCode : Code Basis.standard 160 :=
  .seq (.op (.const 37 0)) <|
  .seq (wideSharedCode.rename directPairSharedBank) <|
  .seq (.op (.bin .shiftRight 45 27 43)) <|
  .branch (.eq 45 37)
    (.seq directPairRankInput (.seq (wideAnswerCoordinateCode.rename directPairRankBank) directPairRankOutputs))
    directPairReject

/-- Read the numerical candidate's preorder and rank its answer coordinate,
or return the fixed fallback coordinate if the candidate is invalid. -/
def directPairDecodeCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (directPairParseCode jStar) <|
  .branch (.eq (twoPathBank 94) 5)
    (.seq (directPairGeometryCode jStar) directPairSharedRankCode) directPairReject

/-- Bounded pair decoder contract used by the direct callbacks. -/
def DirectPairDecodeReady (W L : ℕ) : Prop :=
  ∀ {H J jStar : ℕ} {x : Data 160}
    (hjStar : 1 ≤ jStar) (hj : jStar < J) (T : TwoBuild.Truncation J jStar)
    (k : Fin (scannedPairs J jStar))
    (_hfield : 2 * J + 2 < W) (_hchild : lagrangeWidth (J - 1) < W)
    (_hposition : lagrangeWidth J ≤ 2 * W) (_hscan : Fits W (scannedPairs J jStar))
    (_hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J))
    (_hEnd : Fits W (directPairDecodeEnd H J jStar)) (_hL : directPairDecodeEnd H J jStar ≤ L)
    (_hi : x.regs 0 = k.val) (_hH : x.regs 20 = H) (_hJ : x.regs 11 = J)
    (_hOne : x.regs 5 = 1) (_hD : x.regs 14 = truncationBlocks J jStar)
    (_hShared : x.regs 16 = (2 * jStar + 3) * truncationBlocks J jStar),
    ∃ y, ExecBounded W L (directPairDecodeCode jStar) x y (directPairDecodeSteps J jStar) ∧
      (∀ a < H, y.mem a = x.mem a) ∧
      (∀ r : Fin 160, r.val ≤ 22 → r ≠ 3 → r ≠ 4 → y.regs r = x.regs r) ∧
      match pairAt (canonicalPairIndex hjStar hj T) k with
      | none => y.regs 4 = 0 ∧ y.regs 3 = (emptyAnswerCoord J).val
      | some p => y.regs 4 = 1 ∧ DirectRankedPairData W H T p y

private theorem nodeWorkspaceWords_closed (jStar depth : ℕ) :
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

private theorem pair_geometry_base_eq (H J jStar : ℕ) :
    directPairGeometryBase H J jStar =
      directPairStack H J jStar + 3 * (2 * truncationBlocks J jStar - 1) := by
  unfold directPairGeometryBase directPairStack twoPrepGeometryBase twoPathEnd
  rw [pathDecodeTaskCount_eq, pow_succ, truncationBlocks, Nat.mul_comm (2 ^ (J - jStar)) 2]
  omega

private theorem pair_geometry_work_eq (H J jStar : ℕ) :
    directPairWorkBase H J jStar =
      directPairGeometryBase H J jStar + (lagrangeWidth jStar + 1) * truncationBlocks J jStar := by
  unfold directPairWorkBase emitPathGeometryWords truncationBlocks
  ring

private theorem pair_suffix_size {J jStar : ℕ} (hj : jStar < J) :
    rootMaskSuffixSize jStar (J - jStar) = 2 + 3 * (J - 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj)
  rw [hd, rootMaskSuffixSize]
  omega

private theorem pair_preorder_end_le_stack {H J jStar : ℕ} (hj : jStar < J) :
    twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) + rootMaskSuffixSize jStar (J - jStar) ≤
      directPairStack H J jStar :=
  Nat.add_le_add_right (twoPathRoot_workspace_le_stack hj.le) _

private theorem pair_stack_le_geom (H J jStar : ℕ) :
    directPairStack H J jStar ≤ directPairGeometryBase H J jStar := by
  rw [pair_geometry_base_eq]
  exact Nat.le_add_right _ _

private theorem pair_geom_le_end (H J jStar : ℕ) :
    directPairGeometryBase H J jStar ≤ directPairDecodeEnd H J jStar :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private theorem pair_root_le_geom {H J jStar : ℕ} (hj : jStar < J) :
    twoPathRoot H ≤ directPairGeometryBase H J jStar :=
  ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    ((pair_preorder_end_le_stack hj).trans (pair_stack_le_geom H J jStar))

set_option maxHeartbeats 750000 in
private theorem directPairSizeCode_exec {W H J jStar : ℕ} {x : Data 160}
    (hj : jStar < J) (hEnd : Fits W (directPairDecodeEnd H J jStar))
    (hD : x.regs 14 = truncationBlocks J jStar) (hOne : x.regs 5 = 1)
    (h152 : x.regs 152 = J - jStar) (h155 : x.regs 155 = twoPathRoot H) :
    ∃ y, ExecWithin W (directPairSizeCode jStar) x y 8 ∧
      y.regs 30 = twoPathRoot H ∧ y.regs 31 = nodeWorkspaceWords jStar (J - jStar) ∧
      y.regs 156 = twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ∧ y.mem = x.mem := by
  let d := truncationBlocks J jStar
  let depth := J - jStar
  let P := (14 + 5 * jStar) * (d - 1)
  let N := nodeWorkspaceWords jStar depth
  have hDpos : 1 ≤ d := Nat.one_le_two_pow
  have hstack := hEnd.of_le ((pair_stack_le_geom H J jStar).trans (pair_geom_le_end H J jStar))
  have hRows : (9 + 5 * J) * d ≤ directPairStack H J jStar :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hCoeff : Fits W (14 + 5 * jStar) := hstack.of_le <|
    (show 14 + 5 * jStar ≤ 9 + 5 * J by omega).trans
      ((Nat.le_mul_of_pos_right _ hDpos).trans hRows)
  have h5 : Fits W 5 := hCoeff.of_le (by omega)
  have hd : Fits W (d - 1) := hstack.of_le <| (Nat.sub_le _ _).trans <|
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 9 + 5 * J)).trans hRows
  have hP : Fits W P := hstack.of_le <| (Nat.mul_le_mul (by omega) (Nat.sub_le _ _)).trans hRows
  have hEq : P = N + 5 * depth := (nodeWorkspaceWords_closed _ _).symm
  have hProd : Fits W (5 * depth) := hP.of_le (hEq ▸ Nat.le_add_left _ _)
  have hN : Fits W N := hP.of_le (hEq ▸ Nat.le_add_right _ _)
  have hMix : P - 5 * depth = N := by omega
  have hSuffix := hstack.of_le ((Nat.le_add_right (twoPathRoot H + N) _).trans
    (pair_preorder_end_le_stack hj))
  have hSub : Fits W (P - 5 * depth) := hMix.symm ▸ hN
  have hAddr : Fits W (twoPathRoot H + (P - 5 * depth)) :=
    (congrArg (twoPathRoot H + ·) hMix).symm ▸ hSuffix
  unfold directPairSizeCode
  wram_exec [hD, hOne, h152, h155, hCoeff, h5, hd, hP, hProd, hN, hMix, hSub, hAddr]
  exact ⟨rfl, hMix, congrArg (twoPathRoot H + ·) hMix, rfl⟩

set_option maxHeartbeats 900000 in
private theorem directPairLayoutCode_exec {W H J jStar : ℕ} {x : Data 160}
    (hj : jStar < J) (hEnd : Fits W (directPairDecodeEnd H J jStar))
    (hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J))
    (hD : x.regs 14 = truncationBlocks J jStar) (hOne : x.regs 5 = 1)
    (hJ : x.regs 11 = J) (h150 : x.regs 150 = twoPathStack H J jStar)
    (h152 : x.regs 152 = J - jStar) :
    ∃ y, ExecWithin W (directPairLayoutCode jStar) x y 18 ∧
      y.regs 150 = directPairStack H J jStar ∧
      y.regs 23 = directPairGeometryBase H J jStar ∧
      y.regs 24 = directPairGeometryBase H J jStar + truncationBlocks J jStar ∧
      y.regs 32 = directPairWorkBase H J jStar ∧ y.regs 33 = lagrangeWidth J ∧
      y.regs 34 = J - jStar ∧ y.mem = x.mem := by
  let d := truncationBlocks J jStar
  let g := directPairGeometryBase H J jStar
  let s := directPairStack H J jStar
  let work := directPairWorkBase H J jStar
  let c := lagrangeWidth jStar + 1
  let suffix := 2 + 3 * (J - 1)
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hg := pair_geometry_base_eq H J jStar
  have hw := pair_geometry_work_eq H J jStar
  have hS : twoPathStack H J jStar + suffix = s := by simp [s, directPairStack, pair_suffix_size hj, suffix]
  have hgFit : Fits W g := hEnd.of_le (pair_geom_le_end H J jStar)
  have hsFit : Fits W s := hgFit.of_le (pair_stack_le_geom H J jStar)
  have hwork : Fits W work := hEnd.of_le (Nat.le_add_right _ _)
  have hSuffix : Fits W suffix := hsFit.of_le (hS ▸ Nat.le_add_left _ _)
  have hPrev : Fits W (J - 1) := hSuffix.of_le (by dsimp [suffix]; omega)
  have hScaled : Fits W ((J - 1) * 3) := hSuffix.of_le (by dsimp [suffix]; omega)
  have hTwo : Fits W 2 := hSuffix.of_le (by dsimp [suffix]; omega)
  have hTwice : Fits W (d + d) := hgFit.of_le (by change d + d ≤ directPairGeometryBase H J jStar; rw [hg]; omega)
  have hPred : Fits W (d + d - 1) := hTwice.of_le (Nat.sub_le _ _)
  have hStackWords : Fits W ((d + d - 1) * 3) := hgFit.of_le (by change _ ≤ directPairGeometryBase H J jStar; rw [hg]; omega)
  have hThree : Fits W 3 := hgFit.of_le (by change _ ≤ directPairGeometryBase H J jStar; rw [hg]; omega)
  have hg' : s + (d + d - 1) * 3 = g := by
    change _ = directPairGeometryBase H J jStar
    rw [hg]
    omega
  have hwork' : g + c * d = work := hw.symm
  have hWords : Fits W (c * d) := hwork.of_le (hwork' ▸ Nat.le_add_left _ _)
  have hc : Fits W c := hWords.of_le (Nat.le_mul_of_pos_right _ hd)
  have hPos : Fits W (g + d) := hwork.of_le (hwork' ▸ Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by dsimp [c]; omega)) _)
  have hwBig := (fits_from_table_bound hCoord).2
  have hwPlus : Fits W (2 ^ (J + 1)) := hwBig.of_le (by
    unfold lagrangeWidth
    have := Nat.two_pow_pos (J + 1)
    omega)
  have hJSucc : Fits W (J + 1) := hwPlus.of_le Nat.lt_two_pow_self.le
  have hwFit : Fits W (lagrangeWidth J) := hwPlus.of_le (Nat.sub_le _ _)
  have hroot : 1 <<< (J + 1) = 2 ^ (J + 1) := by simp [Nat.shiftLeft_eq]
  have hroot' : 2 ^ (J + 1) - 1 = lagrangeWidth J := rfl
  have hSuffix' : (J - 1) * 3 + 2 = suffix := by dsimp [suffix]; omega
  unfold directPairLayoutCode
  wram_exec [hD, hOne, hJ, h150, h152, hPrev, hScaled, hTwo, hThree, hSuffix', hSuffix, hS, hsFit,
    hTwice, hPred, hStackWords, hg', hgFit, hPos, hc, hWords, hwork', hwork, hJSucc,
    hroot, hroot', hwPlus, hwFit]
  exact ⟨rfl, hg', congrArg (· + d) hg', (congrArg (· + c * d) hg').trans hwork', rfl, rfl, rfl⟩

private structure DirectPairAddresses (H J jStar : ℕ) (x : Data 160) : Prop where
  preorder : x.regs 30 = twoPathRoot H
  span : x.regs 31 = nodeWorkspaceWords jStar (J - jStar)
  geometry : x.regs 23 = directPairGeometryBase H J jStar
  positions : x.regs 24 = directPairGeometryBase H J jStar + truncationBlocks J jStar
  work : x.regs 32 = directPairWorkBase H J jStar
  width : x.regs 33 = lagrangeWidth J
  depth : x.regs 34 = J - jStar

set_option maxHeartbeats 1500000 in
private theorem directPairParseCode_exec {W L H J jStar : ℕ} {x : Data 160}
    (hj : jStar < J) (hfield : 2 * J + 2 < W) (hchild : lagrangeWidth (J - 1) < W)
    (hscan : Fits W (scannedPairs J jStar))
    (hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J))
    (hEnd : Fits W (directPairDecodeEnd H J jStar)) (hL : directPairDecodeEnd H J jStar ≤ L)
    (hi : x.regs 0 < scannedPairs J jStar) (hH : x.regs 20 = H) (hJ : x.regs 11 = J)
    (hOne : x.regs 5 = 1) (hD : x.regs 14 = truncationBlocks J jStar)
    (hShared : x.regs 16 = (2 * jStar + 3) * truncationBlocks J jStar) :
    let word := x.regs 0 / 2 ^ x.regs 16
    let gamma := x.regs 0 % 2 ^ x.regs 16
    ∃ (y : Data 160) (packedMem : ℕ → ℕ),
      ExecBounded W L (directPairParseCode jStar) x y (42 + wideReadPathTime jStar (J - jStar)) ∧
      y.regs 27 = gamma ∧ word < 2 ^ pathCodeLength J jStar ∧ pathCodeLength J jStar ≤ W ∧
      packedMem H = word ∧
      y.regs (twoPathBank 94) = (decodePath (fun p c => readField W H p c packedMem)
        jStar (J - jStar) 0 none).isSome.toNat ∧
      (∀ path, decodePath (fun p c => readField W H p c packedMem) jStar (J - jStar) 0 none =
        some path → Block.HoldsList (twoPathRoot H) (wideRootWorkspaceWords W path) y.mem) ∧
      DirectPairAddresses H J jStar y ∧
      (∀ a < H, y.mem a = x.mem a) ∧ (∀ r : Fin 160, r.val ≤ 22 → y.regs r = x.regs r) := by
  dsimp only
  let depth := J - jStar
  let word := x.regs 0 / 2 ^ x.regs 16
  have hW : 0 < W := by omega
  have hGeomEnd := pair_geom_le_end H J jStar
  have hRootG := pair_root_le_geom (H := H) hj
  have hHlt : H < L := (Nat.lt_succ_self H).trans_le (hRootG.trans (hGeomEnd.trans hL))
  have hOldEnd : twoPathEnd H J jStar ≤ directPairDecodeEnd H J jStar :=
    (Nat.le_add_right _ _).trans hGeomEnd
  have hPre := pair_preorder_end_le_stack (H := H) hj
  have hStackG := pair_stack_le_geom H J jStar
  have hGFit := hEnd.of_le hGeomEnd
  have hGL := hGeomEnd.trans hL
  obtain ⟨a, ha, ⟨haGamma, _, hWord, hWidth, haMem, haOther, haLow⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) twoServerBank_inj
      (packedPairInputCode_execBounded (x := x.comap twoServerBank) hi hscan
        (hH.symm ▸ hHlt) hOne hShared)
  change a.mem (x.regs 20) = word at haMem
  rw [hH] at haMem
  have haFrame (r : Fin 160) (hr : r.val ≤ 26) : a.regs r = x.regs r :=
    haLow ⟨r.val, by omega⟩ hr
  obtain ⟨b, hb, hb150, hb151, hb152, hb153, hb154, hb155, hbm, hbLow⟩ :=
    twoPathArgsCode_exec hj.le (hEnd.of_le hOldEnd) ((haFrame 20 (by decide)).trans hH)
      ((haFrame 11 (by decide)).trans hJ) ((haFrame 5 (by decide)).trans hOne)
      ((haFrame 14 (by decide)).trans hD)
  have hbFrame (r : Fin 160) (hr : r.val ≤ 26) : b.regs r = x.regs r :=
    (hbLow r (by omega)).trans (haFrame r hr)
  obtain ⟨c, hc, hc30, hc31, hc156, hcm⟩ := directPairSizeCode_exec hj hEnd
    ((hbFrame 14 (by decide)).trans hD) ((hbFrame 5 (by decide)).trans hOne) hb152 hb155
  obtain ⟨s, hs, hs150, hs23, hs24, hs32, hs33, hs34, hsm⟩ := directPairLayoutCode_exec
    hj hEnd hCoord
      ((hc.regs_eq (i := 14) (by simp [directPairSizeCode, Code.Preserves, Op.dest, Op.bin])).trans ((hbFrame 14 (by decide)).trans hD))
      ((hc.regs_eq (i := 5) (by simp [directPairSizeCode, Code.Preserves, Op.dest, Op.bin])).trans ((hbFrame 5 (by decide)).trans hOne))
      ((hc.regs_eq (i := 11) (by simp [directPairSizeCode, Code.Preserves, Op.dest, Op.bin])).trans ((hbFrame 11 (by decide)).trans hJ))
      ((hc.regs_eq (i := 150) (by simp [directPairSizeCode, Code.Preserves, Op.dest, Op.bin])).trans hb150) ((hc.regs_eq (i := 152) (by simp [directPairSizeCode, Code.Preserves, Op.dest, Op.bin])).trans hb152)
  have hcs := hc.seq hs
  have hs151 : s.regs 151 = jStar :=
    (hcs.regs_eq (i := 151) (by simp [directPairSizeCode, directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hb151
  have hs152 : s.regs 152 = J - jStar :=
    (hcs.regs_eq (i := 152) (by simp [directPairSizeCode, directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hb152
  have hs153 : s.regs 153 = H :=
    (hcs.regs_eq (i := 153) (by simp [directPairSizeCode, directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hb153
  have hs154 : s.regs 154 = 0 :=
    (hcs.regs_eq (i := 154) (by simp [directPairSizeCode, directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hb154
  have hs155 : s.regs 155 = twoPathRoot H :=
    (hcs.regs_eq (i := 155) (by simp [directPairSizeCode, directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hb155
  have hs156 := (hs.regs_eq (i := 156) (by simp [directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hc156
  have hsmem := hsm.trans (hcm.trans hbm)
  have hsmH := (congrFun hsmem H).trans haMem
  let bank := s.comap twoPathBank
  have hworkEnd : wideReadPathWorkspaceEnd jStar depth bank =
      twoPathRoot H + nodeWorkspaceWords jStar depth + rootMaskSuffixSize jStar depth := by
    change s.regs 155 + _ + _ = _
    rw [hs155]
  have hstackEnd : readPathStackEnd depth bank = directPairGeometryBase H J jStar := by
    change s.regs 150 + 3 * pathDecodeTaskCount depth = _
    rw [hs150, pair_geometry_base_eq, pathDecodeTaskCount_eq, pow_succ]
    simp only [depth, truncationBlocks, Nat.mul_comm (2 ^ (J - jStar)) 2]
  have hRead (i : ℕ) (hi : i < traceCodeLength jStar depth) :
      bank.regs 89 + (bank.regs 90 + i) / W = H := by
    change s.regs 153 + (s.regs 154 + i) / W = H
    rw [hs153, hs154, zero_add, Nat.div_eq_of_lt (hi.trans_le hWidth), Nat.add_zero]
  have hCall : WideReadPathInput W L jStar depth bank := by
    refine ⟨hs151, hs152, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [depth, Nat.add_sub_of_le hj.le] using hfield
    · intro d hd
      have hEq : jStar + d = J - 1 := by dsimp [depth] at hd; omega
      rwa [hEq]
    · change s.regs 156 = s.regs 155 + nodeWorkspaceWords jStar depth
      rw [hs156, hs155]
    · change Fits W (s.regs 154 + traceCodeLength jStar depth)
      rw [hs154, zero_add]
      exact hWidth.trans_lt Nat.lt_two_pow_self
    · rw [hworkEnd]
      exact hGFit.of_le (hPre.trans hStackG)
    · rwa [hstackEnd]
    · rw [hworkEnd]
      exact hPre.trans (hStackG.trans hGL)
    · rwa [hstackEnd]
    · left
      change wideReadPathWorkspaceEnd jStar depth bank ≤ s.regs 150
      rwa [hworkEnd, hs150]
    · intro i hi
      rw [hRead i hi]
      exact ⟨hGFit.of_le ((Nat.le_succ H).trans hRootG), hsmH.symm ▸
        hWord.trans_le (Nat.pow_le_pow_right two_pos hWidth), hHlt⟩
    · intro i hi
      left
      change bank.regs 89 + (bank.regs 90 + i) / W < s.regs 155
      rw [hRead i hi, hs155]
      exact Nat.lt_succ_self H
    · intro i hi
      left
      change bank.regs 89 + (bank.regs 90 + i) / W < s.regs 150
      rw [hRead i hi, hs150]
      exact (Nat.lt_succ_self H).trans_le <|
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hPre
  obtain ⟨y, hy, hResult, hyFrame⟩ := TreeMain.execBounded_rename_post
    (x := s) twoPathBank_inj (readWidePathCode_bounded bank hCall)
  have hyLow (r : Fin 160) (hr : r.val < 64) : y.regs r = s.regs r :=
    hyFrame r (fun i => twoPathBank_ne_low i r hr)
  have hDecode : decodePath (pathReader W bank) jStar depth (bank.regs 90) none =
      decodePath (fun p c => readField W H p c s.mem) jStar depth 0 none := by
    change decodePath (fun p c => readField W (s.regs 153) p c s.mem) jStar depth (s.regs 154) none = _
    rw [hs153, hs154]
  have hExec := ha.seq ((ExecBounded.of_execWithin_regOnly
    (show IsRegOnlyCode (twoPathArgsCode jStar) by
      simp [twoPathArgsCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hb.within).seq
    ((ExecBounded.of_execWithin_regOnly (by unfold directPairSizeCode; trivial) hc).seq
      ((ExecBounded.of_execWithin_regOnly (by unfold directPairLayoutCode; trivial) hs).seq hy)))
  refine ⟨y, s.mem, (by simpa only [directPairParseCode, depth, ← Nat.add_assoc] using hExec), ?_, hWord, hWidth, hsmH, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hyLow 27 (by decide)).trans
      ((hcs.regs_eq (by simp [directPairSizeCode, directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans ((hbLow 27 (by decide)).trans haGamma))
  · exact hDecode ▸ hResult.valid
  · intro path hp
    rw [← hDecode] at hp
    have h := (hResult.decoded path hp).2.2
    change Block.HoldsList (s.regs 155) (wideRootWorkspaceWords W path) y.mem at h
    rwa [hs155] at h
  · exact ⟨(hyLow 30 (by decide)).trans ((hs.regs_eq (i := 30) (by simp [directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hc30),
      (hyLow 31 (by decide)).trans ((hs.regs_eq (i := 31) (by simp [directPairLayoutCode, Code.Preserves, Op.dest, Op.bin])).trans hc31),
      (hyLow 23 (by decide)).trans hs23, (hyLow 24 (by decide)).trans hs24,
      (hyLow 32 (by decide)).trans hs32, (hyLow 33 (by decide)).trans hs33, (hyLow 34 (by decide)).trans hs34⟩
  · intro a ha'
    have hRoot : H < twoPathRoot H := Nat.lt_succ_self H
    have hStack : twoPathRoot H ≤ directPairStack H J jStar :=
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hPre
    refine (hResult.outside a (Or.inl ?_) (Or.inl ?_)).trans
      ((congrFun hsmem a).trans (haOther a (hH.symm ▸ ha'.ne)))
    · exact (ha'.trans hRoot).trans_eq hs155.symm
    · exact ((ha'.trans hRoot).trans_le hStack).trans_eq hs150.symm
  · intro r hr
    have hn (q : Fin 160) (hq : 23 ≤ q.val) : q ≠ r := by rintro rfl; omega
    have hPres : ((directPairSizeCode jStar).seq (directPairLayoutCode jStar)).Preserves r := by
      simp [directPairSizeCode, directPairLayoutCode, Code.Preserves, Op.dest, Op.bin,
        hn 66 (by decide), hn 67 (by decide), hn 68 (by decide), hn 31 (by decide),
        hn 30 (by decide), hn 156 (by decide), hn 150 (by decide), hn 23 (by decide),
        hn 24 (by decide), hn 69 (by decide), hn 32 (by decide), hn 33 (by decide), hn 34 (by decide)]
    exact (hyLow r (by omega)).trans ((hcs.regs_eq hPres).trans (hbFrame r (by omega)))

private def DirectPairChildWords (W : ℕ) : DecodedPath → Prop
  | .terminal _ => False
  | .node _ l r => ∀ v ∈ l.workspaceWords ++ r.workspaceWords, Fits W v

private def DirectPairPivot : DecodedPath → Prop
  | .terminal _ => False
  | .node row _ _ => row.liftedAnswer.testBit row.pivot = true

private theorem directPairTraceRoot {W jStar depth : ℕ} {stages : TruncationStages jStar depth}
    (hvalid : TruncationStages.Valid depth stages) (trace : TruncationTrace jStar depth stages)
    (hdepth : 0 < depth) (hwidth : lagrangeWidth (jStar + (depth - 1)) ≤ W)
    (hfield : stageFieldDegree (jStar + (depth - 1)) ≤ W) :
    DirectPairChildWords W (decodedPathOfTrace depth trace) ∧
      DirectPairPivot (decodedPathOfTrace depth trace) := by
  cases depth with
  | zero => omega
  | succ d =>
    have h := widePathGeometryTraceRoot hvalid trace hwidth hfield
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, l, r⟩
    exact h

private theorem directPairGeometryArgs_exec {W jStar : ℕ} (x : Data 160) (hFit : Fits W jStar) :
    ∃ y, ExecWithin W (directPairGeometryArgs jStar) x y 6 ∧ y.mem = x.mem ∧
      y.regs 112 = x.regs 30 ∧ y.regs 113 = x.regs 23 ∧ y.regs 114 = x.regs 32 ∧
      y.regs 115 = jStar ∧ y.regs 116 = x.regs 34 ∧ y.regs 117 = x.regs 31 := by
  unfold directPairGeometryArgs
  wram_exec [hFit]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem directPairGeometryOutputs_exec {W : ℕ} (x : Data 160) :
    ∃ y, ExecWithin W directPairGeometryOutputs x y 4 ∧ y.mem = x.mem ∧
      y.regs 28 = x.regs 118 ∧ y.regs 60 = x.regs 119 ∧ y.regs 26 = x.regs 120 ∧
      y.regs 58 = x.regs 121 := by
  unfold directPairGeometryOutputs
  wram_exec
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private structure DirectPairGeometryData (W H J jStar : ℕ) (path : DecodedPath) (x : Data 160) : Prop where
  addresses : DirectPairAddresses H J jStar x
  words : Block.HoldsList (directPairGeometryBase H J jStar) (path.geometryWords jStar) x.mem
  sharedMask : twoWordValue W (x.regs 26) (x.regs 58) = path.sharedMask
  answerMask : twoWordValue W (x.regs 28) (x.regs 60) = path.answerMask
  sharedLow : Fits W (x.regs 26)
  sharedHigh : Fits W (x.regs 58)
  answerLow : Fits W (x.regs 28)
  answerHigh : Fits W (x.regs 60)

set_option maxHeartbeats 950000 in
private theorem directPairGeometryCode_exec {W L H J jStar : ℕ} {x : Data 160} {path : DecodedPath}
    (ready : WidePathGeometryReady W L) (hj : jStar < J) (hfield : 2 * J + 2 < W)
    (hchild : lagrangeWidth (J - 1) < W)
    (hEnd : Fits W (directPairDecodeEnd H J jStar)) (hL : directPairDecodeEnd H J jStar ≤ L)
    (hx : DirectPairAddresses H J jStar x)
    (hShape : GeometryWorkspace jStar (J - jStar) path)
    (hWords : Block.HoldsList (twoPathRoot H) (wideRootWorkspaceWords W path) x.mem)
    (hChildWords : DirectPairChildWords W path) (hPivot : DirectPairPivot path)
    (hShared : path.sharedMask < 2 ^ (2 * W)) (hAnswer : path.answerMask < 2 ^ (2 * W)) :
    ∃ y, ExecBounded W L (directPairGeometryCode jStar) x y (10 + widePathGeometryTime jStar (J - jStar)) ∧
      DirectPairGeometryData W H J jStar path y ∧
      (∀ a < directPairGeometryBase H J jStar, y.mem a = x.mem a) ∧
      (∀ r : Fin 160, r.val ≤ 22 ∨ r = 27 → y.regs r = x.regs r) := by
  let d := J - jStar
  let g := directPairGeometryBase H J jStar
  let work := directPairWorkBase H J jStar
  have hFit : Fits W jStar := (fits_self W).of_le (by omega)
  obtain ⟨a, ha, ham, ha112, ha113, ha114, ha115, ha116, ha117⟩ := directPairGeometryArgs_exec x hFit
  have haSource : a.regs 112 = twoPathRoot H := ha112.trans hx.preorder
  have haGeometry : a.regs 113 = g := ha113.trans hx.geometry
  have haWork : a.regs 114 = work := ha114.trans hx.work
  have hSourceLe : twoPathRoot H + nodeWorkspaceWords jStar d + rootMaskSuffixSize jStar d ≤ g :=
    (pair_preorder_end_le_stack hj).trans (pair_stack_le_geom H J jStar)
  have hGeomLe : g ≤ work := Nat.le_add_right _ _
  have hWorkLe : work ≤ directPairDecodeEnd H J jStar := Nat.le_add_right _ _
  let bank := a.comap directPairGeometryBank
  have hSrc : bank.regs 48 + nodeWorkspaceWords jStar d + rootMaskSuffixSize jStar d ≤ g := by
    change a.regs 112 + _ + _ ≤ _
    rwa [haSource]
  have hGeomEnd : bank.regs 49 + emitPathGeometryWords jStar d = work := by
    change a.regs 113 + _ = _
    rw [haGeometry]
    rfl
  have hWorkEnd : bank.regs 50 + widePathGeometryWorkWords jStar d = directPairDecodeEnd H J jStar := by
    change a.regs 114 + _ = _
    rw [haWork]
    rfl
  have hRegion : WidePathGeometryCall W L jStar d path bank := by
    refine ⟨ha115, ha116.trans hx.depth, ha117.trans hx.span, by dsimp [d]; omega, hShape,
      (by cases path <;> exact hChildWords), (by cases path <;> exact hPivot),
      ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Block.HoldsList (a.regs 112) _ a.mem
      rwa [haSource, ham]
    · have hStage : jStar + (d - 1) = J - 1 := by dsimp [d]; omega
      rwa [hStage]
    · exact hEnd.of_le (hSrc.trans (hGeomLe.trans hWorkLe))
    · rw [hGeomEnd]; exact hEnd.of_le hWorkLe
    · rwa [hWorkEnd]
    · exact hSrc.trans (hGeomLe.trans (hWorkLe.trans hL))
    · rw [hGeomEnd]; exact hWorkLe.trans hL
    · rwa [hWorkEnd]
    · left
      change _ ≤ a.regs 113
      rwa [haGeometry]
    · left
      change _ ≤ a.regs 114
      rw [haWork]
      exact hSrc.trans hGeomLe
    · left
      change _ ≤ a.regs 114
      rw [haWork, hGeomEnd]
  obtain ⟨b, hb, hResult, hbOutside⟩ := TreeMain.execBounded_rename_post (x := a)
    (by decide : Function.Injective directPairGeometryBank) (ready jStar d path bank hRegion)
  obtain ⟨y, hy, hym, hy28, hy60, hy26, hy58⟩ := directPairGeometryOutputs_exec (W := W) b
  have hbLow (r : Fin 160) (hr : r.val < 64) : b.regs r = a.regs r := by
    apply hbOutside
    intro i he
    have hv := congrArg Fin.val he
    change 64 + i.val = r.val at hv
    omega
  have hLow (r : Fin 160) (hr : r.val < 64)
      (haP : (directPairGeometryArgs jStar).Preserves r) (hyP : directPairGeometryOutputs.Preserves r) :
      y.regs r = x.regs r := (hy.regs_eq hyP).trans ((hbLow r hr).trans (ha.regs_eq haP))
  have hArg (r : Fin 160) (hr : r.val < 64) : (directPairGeometryArgs jStar).Preserves r := by
    have hn (q : Fin 160) (hq : 64 ≤ q.val) : q ≠ r := by rintro rfl; omega
    simp [directPairGeometryArgs, Code.Preserves, Op.dest, hn 112 (by decide), hn 113 (by decide),
      hn 114 (by decide), hn 115 (by decide), hn 116 (by decide), hn 117 (by decide)]
  have hlow (r : Fin 160) (hr : r.val < 64) (hP : directPairGeometryOutputs.Preserves r) :
      y.regs r = x.regs r := hLow r hr (hArg r hr) hP
  have hyData : DirectPairAddresses H J jStar y :=
    ⟨(hlow 30 (by decide) (by decide)).trans hx.preorder, (hlow 31 (by decide) (by decide)).trans hx.span,
      (hlow 23 (by decide) (by decide)).trans hx.geometry, (hlow 24 (by decide) (by decide)).trans hx.positions,
      (hlow 32 (by decide) (by decide)).trans hx.work, (hlow 33 (by decide) (by decide)).trans hx.width,
      (hlow 34 (by decide) (by decide)).trans hx.depth⟩
  have hyWords : Block.HoldsList g (path.geometryWords jStar) y.mem := by
    have h := hResult.words
    change Block.HoldsList (a.regs 113) _ b.mem at h
    rw [hym, ← haGeometry]
    exact h
  have hSlo : y.regs 26 = path.sharedMask % 2 ^ W := hy26.trans hResult.shared_low
  have hShi : y.regs 58 = path.sharedMask / 2 ^ W := hy58.trans hResult.shared_high
  have hAlo : y.regs 28 = path.answerMask % 2 ^ W := hy28.trans hResult.answer_low
  have hAhi : y.regs 60 = path.answerMask / 2 ^ W := hy60.trans hResult.answer_high
  have hDiv {v : ℕ} (hv : v < 2 ^ (2 * W)) : Fits W (v / 2 ^ W) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rwa [← pow_add, ← two_mul]
  have haB := ExecBounded.of_execWithin_regOnly (L := L)
    (show IsRegOnlyCode (directPairGeometryArgs jStar) by unfold directPairGeometryArgs; trivial) ha
  have hyB := ExecBounded.of_execWithin_regOnly (L := L) (by decide) hy
  refine ⟨y, (haB.seq (hb.seq hyB)).mono (by dsimp [d]; omega),
    ⟨hyData, hyWords, ?_, ?_, hSlo.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _),
      hShi.symm ▸ hDiv hShared, hAlo.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _), hAhi.symm ▸ hDiv hAnswer⟩,
    ?_, ?_⟩
  · rw [hSlo, hShi, twoWordValue_split]
  · rw [hAlo, hAhi, twoWordValue_split]
  · intro m hm
    rw [hym, ← ham]
    apply hResult.outside
    · exact Or.inl (hm.trans_eq haGeometry.symm)
    · exact Or.inl ((hm.trans_le hGeomLe).trans_eq haWork.symm)
  · intro r hr
    have hn (q : Fin 160) (hq : 23 ≤ q.val) (hneq : q ≠ 27) : q ≠ r := by
      rintro rfl
      exact hr.elim (fun hr => by omega) hneq
    exact hlow r (hr.elim (fun h => by omega) (fun h => h ▸ (by decide))) (by
      simp [directPairGeometryOutputs, Code.Preserves, Op.dest, hn 28 (by decide) (by decide),
        hn 60 (by decide) (by decide), hn 26 (by decide) (by decide), hn 58 (by decide) (by decide)])

private theorem directPairReject_exec {W L : ℕ} (x : Data 160) :
    ExecBounded W L directPairReject x ((x.set 4 0).set 3 0) 2 :=
  (ExecBounded.const (fits_zero W)).seq (ExecBounded.const (fits_zero W))

set_option maxHeartbeats 1400000 in
private theorem directPairSharedRankCode_exec {W L H J jStar : ℕ} {x : Data 160}
    (hjStar : 1 ≤ jStar) (hj : jStar < J) (T : TwoBuild.Truncation J jStar)
    (k : Fin (scannedPairs J jStar)) (η : Fin T.labels.count)
    (hPath : k.val / 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) =
      TwoBuild.listCode (pathCode T.construction η))
    (hGamma : x.regs 27 = k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar))
    (hW : 0 < W) (hposition : lagrangeWidth J ≤ 2 * W) (hJ : x.regs 11 = J)
    (hJFit : Fits W J) (hGammaFit : Fits W (x.regs 27))
    (hCoord : Fits W (2 * (lagrangeWidth J + 1) * TwoClient.tableLength (lagrangeWidth J) J))
    (hData : DirectPairGeometryData W H J jStar
      (decodedPathOfTrace (J - jStar) (T.construction.label η).val) x)
    (hPre : Block.HoldsList (twoPathRoot H)
      (wideRootWorkspaceWords W (decodedPathOfTrace (J - jStar) (T.construction.label η).val)) x.mem) :
    ∃ y, ExecBounded W L directPairSharedRankCode x y
        (35 * lagrangeWidth J + wideAnswerCoordinateSteps (lagrangeWidth J) J + 20) ∧
      y.mem = x.mem ∧ (∀ r : Fin 160, r.val ≤ 22 → r ≠ 3 → r ≠ 4 → y.regs r = x.regs r) ∧
      match pairAt (canonicalPairIndex hjStar hj T) k with
      | none => y.regs 4 = 0 ∧ y.regs 3 = (emptyAnswerCoord J).val
      | some p => y.regs 4 = 1 ∧ DirectRankedPairData W H T p y := by
  let w := lagrangeWidth J
  let γ := x.regs 27
  let S := twoWordValue W (x.regs 26) (x.regs 58)
  let A := twoWordValue W (x.regs 28) (x.regs 60)
  let a := x.set 37 0
  have ha : ExecBounded W L (.op (.const 37 0) : Code Basis.standard 160) x a 1 :=
    ExecBounded.const (fits_zero W)
  have hwFit : Fits W w := (fits_from_table_bound hCoord).2.of_le (by omega)
  have hInputs : ∀ r : Fin 21, r.val < 7 → Fits W ((a.comap directPairSharedBank).regs r) := by
    intro r hr
    fin_cases r
    · exact hData.addresses.width.symm ▸ hwFit
    · exact hData.sharedLow
    · exact hData.sharedHigh
    · exact hData.answerLow
    · exact hData.answerHigh
    · exact hGammaFit
    · exact fits_zero W
    all_goals contradiction
  obtain ⟨b, hb', ⟨hbExpand, hbProject, hbCount, _, hbELo, hbEHi, hbPLo, _, _, hbm⟩, hbOutside⟩ :=
    ExecWithin.rename_post (x := a) (by decide : Function.Injective directPairSharedBank)
      (wideSharedCode_exec (a.comap directPairSharedBank) hW
        (show a.regs 33 ≤ 2 * W from hData.addresses.width.symm ▸ hposition) hInputs)
  have hb : ExecBounded W L (wideSharedCode.rename directPairSharedBank) a b (35 * w + 11) := by
    apply ExecBounded.of_execWithin_regOnly (by decide)
    change ExecWithin W (wideSharedCode.rename directPairSharedBank) a b (35 * x.regs 33 + 11) at hb'
    rwa [hData.addresses.width] at hb'
  have hbExpand' : twoWordValue W (b.regs 39) (b.regs 40) = expandedSharedWord S γ w := by
    change twoWordValue W (b.regs 39) (b.regs 40) =
      expandedSharedWord S (twoWordValue W γ 0) (x.regs 33) at hbExpand
    simpa only [hData.addresses.width, twoWordValue, Nat.zero_shiftLeft, Nat.or_zero] using hbExpand
  have hbProject' : twoWordValue W (b.regs 41) (b.regs 42) = projectedSharedWord S A γ w := by
    change twoWordValue W (b.regs 41) (b.regs 42) =
      projectedSharedWord S A (twoWordValue W γ 0) (x.regs 33) at hbProject
    simpa only [hData.addresses.width, twoWordValue, Nat.zero_shiftLeft, Nat.or_zero] using hbProject
  obtain ⟨hA, hS, _⟩ := canonicalCandidateGeometry T η
  obtain ⟨hAv, hSv, _⟩ := decodedPathOfLabel_geometry T.construction T.valid η
  have hMaskA : IsPositionMask A (T.labels.path η).answerSet := by
    change IsPositionMask (twoWordValue W (x.regs 28) (x.regs 60)) _
    rw [hData.answerMask]
    exact hA
  have hMaskS : IsPositionMask S (T.labels.path η).sharedPositions := by
    change IsPositionMask (twoWordValue W (x.regs 26) (x.regs 58)) _
    rw [hData.sharedMask]
    exact hS
  have hb43 : b.regs 43 = (T.labels.path η).sharedPositions.card := by
    change b.regs 43 = sharedPrefixCount S (x.regs 33) at hbCount
    rw [hbCount, hData.addresses.width]
    exact shared_prefix_count_eq_card_of_mask hMaskS
  have hbm' : b.mem = x.mem := hbm
  have hb27 : b.regs 27 = γ := hb.regs_eq (by decide)
  have hb37 : b.regs 37 = 0 := hb.regs_eq (by decide)
  let count := (T.labels.path η).sharedPositions.card
  let tail := γ >>> count
  let c := b.set 45 tail
  have htFit : Fits W tail := hGammaFit.of_le (Nat.shiftRight_le ..)
  have hc : ExecBounded W L (.op (.bin .shiftRight 45 27 43) : Code Basis.standard 160) b c 1 := by
    simpa only [c, BinOp.eval, hb27, hb43] using
      (ExecBounded.bin (f := .shiftRight) (x := b) (d := 45) (i := 27) (j := 43)
        (by simpa only [BinOp.eval, hb27, hb43] using htFit))
  have hTest : (Cond.eq (45 : Fin 160) 37).Holds c ↔ γ < 2 ^ count := by
    rw [Cond.holds_eq]
    change tail = b.regs 37 ↔ _
    rw [hb37, show tail = γ / 2 ^ count from Nat.shiftRight_eq_div_pow _ _]
    exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
  have hcLow (r : Fin 160) (hr : r.val ≤ 22) : c.regs r = x.regs r := by
    have hm : ∀ i : Fin 21, 23 ≤ (directPairSharedBank i).val := by decide
    have hbReg := hbOutside r (fun i e => by have := hm i; rw [e] at this; omega)
    exact (Data.set_regs_of_ne (by rintro rfl; omega) _).trans
      (hbReg.trans (Data.set_regs_of_ne (by rintro rfl; omega) _))
  by_cases hFit : γ < 2 ^ count
  · have hFit' : k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) < 2 ^ count := by
      change x.regs 27 < 2 ^ count at hFit
      rwa [hGamma] at hFit
    obtain ⟨p, hp, hη, hWord⟩ := canonicalPairAt_of_path_word hjStar hj T k η hPath hFit'
    let coord := tabulationCoordinate T.dataValid.labels_valid p
    have hΓ : γ = (TwoBuild.wordCode TwoBuild.binaryLetter (T.labels.path p.1).sharedPositions p.2).val := by
      rw [← shared_pair_word_eq]
      exact hGamma.trans hWord
    have hBProject : twoWordValue W (b.regs 41) (b.regs 42) =
        (TwoBuild.wordCode TwoBuild.binaryLetter coord.1.val coord.2).val := by
      rw [hbProject', hΓ]
      have hS' : IsPositionMask S (T.labels.path p.1).sharedPositions := hη.symm ▸ hMaskS
      have hA' : IsPositionMask A (T.labels.path p.1).answerSet := hη.symm ▸ hMaskA
      exact projected_shared_word_of_word_code hS' hA'
        (T.dataValid.labels_valid.path_valid p.1).answer_subset p.2
    have hCard : coord.1.val.card ≤ J := (Finset.mem_filter.mp coord.1.property).2
    have hCardW : coord.1.val.card ≤ w := by simpa using Finset.card_le_univ coord.1.val
    have hScale : 2 ^ coord.1.val.card ≤ TwoClient.tableLength w J :=
      (Nat.le_mul_of_pos_left _ (Nat.choose_pos hCardW)).trans (weighted_choose_le w J _ hCard)
    have hProjFits : Fits W (TwoBuild.wordCode TwoBuild.binaryLetter coord.1.val coord.2).val :=
      (fits_from_table_bound hCoord).1.of_le ((Fin.isLt _).le.trans hScale)
    have hc41 : c.regs 41 = (TwoBuild.wordCode TwoBuild.binaryLetter coord.1.val coord.2).val := by
      have he := congrArg (· % 2 ^ W) hBProject
      change Fits W (b.regs 41) at hbPLo
      rw [twoWordValue_low hbPLo, Nat.mod_eq_of_lt hProjFits] at he
      exact he
    have hc33 : c.regs 33 = w := (hc.regs_eq (by decide)).trans
      ((hb.regs_eq (by decide)).trans hData.addresses.width)
    have hc28 : c.regs 28 = x.regs 28 := (hc.regs_eq (by decide)).trans (hb.regs_eq (by decide))
    have hc60 : c.regs 60 = x.regs 60 := (hc.regs_eq (by decide)).trans (hb.regs_eq (by decide))
    have hcBits : IsPositionMask (twoWordValue W (c.regs 28) (c.regs 60)) coord.1.val := by
      rw [hc28, hc60]
      change IsPositionMask A (T.labels.path p.1).answerSet
      rwa [hη]
    let t := c.set 82 (c.regs 60)
    have ht : ExecBounded W L directPairRankInput c t 1 := ExecBounded.copy
    obtain ⟨e, he', ⟨he3, hem, _, he11, _, _⟩, heFrame⟩ :=
      ExecWithin.rename_post (x := t) (by decide : Function.Injective directPairRankBank)
        (wide_answer_coordinate_code_exec (t.comap directPairRankBank) coord hc33
          ((hcLow 11 (by decide)).trans hJ) hc41 hcBits hJFit
          (hc28.symm ▸ hData.answerLow) (hc60.symm ▸ hData.answerHigh) hCoord hW)
    have he := ExecBounded.of_execWithin_regOnly (L := L) (by decide) he'
    let y := (((e.set 27 (e.regs 39)).set 59 (e.regs 40)).set 4 1)
    have hy' : ExecWithin W directPairRankOutputs e y 3 := by
      unfold directPairRankOutputs
      wram_exec [fits_one hW.ne']
    have hy := ExecBounded.of_execWithin_regOnly (L := L) (by decide) hy'
    have hRun : ExecBounded W L directPairSharedRankCode x y
        (35 * w + wideAnswerCoordinateSteps w J + 20) :=
      (ha.seq (hb.seq (hc.seq (ExecBounded.branch_pos (hTest.mpr hFit) (ht.seq (he.seq hy)))))).mono
        (by dsimp only [w]; omega)
    have hMem : y.mem = x.mem := hem.trans hbm'
    have hLow (r : Fin 160) (hr : r.val ≤ 22) (h3 : r ≠ 3) (h4 : r ≠ 4) : y.regs r = x.regs r := by
      have hne (q : Fin 160) (hq : 23 ≤ q.val) : q ≠ r := by rintro rfl; omega
      have hyReg := hy.regs_eq (reg := r) (by
        simp [directPairRankOutputs, Code.Preserves, Op.dest, hne 27 (by decide), hne 59 (by decide), h4.symm])
      by_cases h11 : r = 11
      · subst r
        exact hyReg.trans (he11.trans hJ.symm)
      · have hUsed : ∀ i : Fin 24, 23 ≤ (directPairRankBank i).val ∨
            directPairRankBank i = 3 ∨ directPairRankBank i = 11 := by decide
        refine hyReg.trans ((heFrame r ?_).trans
          ((Data.set_regs_of_ne (by rintro rfl; omega) _).trans (hcLow r hr)))
        intro i h
        rcases hUsed i with hHigh | hThree | hEleven
        · rw [h] at hHigh; omega
        · exact h3 (h.symm.trans hThree)
        · exact h11 (h.symm.trans hEleven)
    have hKeep (r : Fin 160)
        (hp : ((wideSharedCode.rename directPairSharedBank).seq
          ((.op (.bin .shiftRight 45 27 43) : Code Basis.standard 160).seq
            (directPairRankInput.seq ((wideAnswerCoordinateCode.rename directPairRankBank).seq
              directPairRankOutputs)))).Preserves r) :
        y.regs r = a.regs r := (hb.seq (hc.seq (ht.seq (he.seq hy)))).regs_eq hp
    have hy26 : y.regs 26 = x.regs 26 := hKeep 26 (by decide)
    have hy58 : y.regs 58 = x.regs 58 := hKeep 58 (by decide)
    have hy28 : y.regs 28 = x.regs 28 := hKeep 28 (by decide)
    have hy60 : y.regs 60 = x.regs 60 := hKeep 60 (by decide)
    have hy27 : y.regs 27 = b.regs 39 := (hc.seq (ht.seq he)).regs_eq (reg := 39) (by decide)
    have hy59 : y.regs 59 = b.regs 40 := (hc.seq (ht.seq he)).regs_eq (reg := 40) (by decide)
    refine ⟨y, hRun, hMem, hLow, ?_⟩
    rw [hp]
    refine ⟨rfl, ⟨he3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact (hKeep 30 (by decide)).trans hData.addresses.preorder
    · exact (hKeep 31 (by decide)).trans hData.addresses.span
    · rwa [hη, hMem]
    · exact (hKeep 23 (by decide)).trans hData.addresses.geometry
    · exact (hKeep 24 (by decide)).trans hData.addresses.positions
    · rw [hη, hMem]; exact hData.words
    · rw [hy26, hy58, hη, hData.sharedMask]; exact hSv
    · rwa [hy27, hy59, hy26, hy58, ← hΓ]
    · rw [hy28, hy60, hη, hData.answerMask]; exact hAv
    · exact hy26.symm ▸ hData.sharedLow
    · exact hy58.symm ▸ hData.sharedHigh
    · exact hy27.symm ▸ hbELo
    · exact hy59.symm ▸ hbEHi
    · exact hy28.symm ▸ hData.answerLow
    · exact hy60.symm ▸ hData.answerHigh
  · have hFit' : ¬ (k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) < 2 ^ count) := by
      change ¬ (x.regs 27 < 2 ^ count) at hFit
      rwa [hGamma] at hFit
    have hNone := canonicalPairAt_none_of_word hjStar hj T k η hPath hFit'
    let y := ((c.set 4 0).set 3 0)
    have hy := directPairReject_exec (W := W) (L := L) c
    have hRun : ExecBounded W L directPairSharedRankCode x y
        (35 * w + wideAnswerCoordinateSteps w J + 20) :=
      (ha.seq (hb.seq (hc.seq (ExecBounded.branch_neg (fun h => hFit (hTest.mp h)) hy)))).mono (by omega)
    refine ⟨y, hRun, hbm', ?_, ?_⟩
    · intro r hr h3 h4
      exact (Data.set_regs_of_ne h3 _).trans ((Data.set_regs_of_ne h4 _).trans (hcLow r hr))
    · rw [hNone]
      exact ⟨rfl, (emptyAnswerCoord_val J).symm⟩

set_option maxHeartbeats 1200000 in
/-- Compose the split preorder parser and register-only ranker with bounded geometry. -/
theorem directPairDecodeCode_execBounded_of_geometry {W L : ℕ}
    (geometryReady : WidePathGeometryReady W L) : DirectPairDecodeReady W L := by
  intro H J jStar x hjStar hj T k hfield hchild hposition hscan hCoord hEnd hL hi hH hJ hOne hD hShared
  let d := J - jStar
  let gamma := k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar)
  have hW : 0 < W := by omega
  have hJFit : Fits W J := (fits_self W).of_le (by omega)
  have hGamma : Fits W gamma := hscan.of_le ((Nat.mod_le ..).trans k.isLt.le)
  obtain ⟨a, packedMem, ha, ha27, hWord, hWidth, hm, hFlag, hRows, hAddr, haMem, haReg⟩ :=
    directPairParseCode_exec hj hfield hchild hscan hCoord hEnd hL (hi.symm ▸ k.isLt) hH hJ hOne hD hShared
  rw [hi, hShared] at ha27 hWord hm
  have haOne := (haReg 5 (by decide)).trans hOne
  let parsed := decodePath (fun p c => readField W H p c packedMem) jStar d 0 none
  change a.regs (twoPathBank 94) = parsed.isSome.toNat at hFlag
  have hDec (path : DecodedPath) := canonicalPathCandidate T hj hW hWidth hWord hm path
  cases hp : parsed with
  | none =>
    rw [hp] at hFlag
    have hInvalid : ¬ (Cond.eq (twoPathBank 94) 5).Holds a := by
      rw [Cond.holds_eq, hFlag, haOne]
      decide
    have hNone : pairAt (canonicalPairIndex hjStar hj T) k = none := by
      cases hPair : pairAt (canonicalPairIndex hjStar hj T) k with
      | none => rfl
      | some p =>
        exfalso
        have has : (pairAt (canonicalPairIndex hjStar hj T) k).isSome := by simp [hPair]
        obtain ⟨η, hPath, _⟩ := (canonicalPairAt_isSome_iff hjStar hj T k).mp has
        have hc := (hDec (decodedPathOfTrace d (T.construction.label η).val)).2 ⟨η, hPath, rfl⟩
        change parsed = _ at hc
        rw [hp] at hc
        contradiction
    let y := (a.set 4 0).set 3 0
    refine ⟨y, (ha.seq (ExecBounded.branch_neg hInvalid (directPairReject_exec a))).mono ?_,
      haMem, ?_, ?_⟩
    · unfold directPairDecodeSteps
      omega
    · intro r hr h3 h4
      exact (Data.set_regs_of_ne h3 _).trans ((Data.set_regs_of_ne h4 _).trans (haReg r hr))
    · rw [hNone]
      exact ⟨rfl, (emptyAnswerCoord_val J).symm⟩
  | some path =>
    rw [hp] at hFlag
    have hValid : (Cond.eq (twoPathBank 94) 5).Holds a := by
      rw [Cond.holds_eq, hFlag, haOne]
      rfl
    obtain ⟨η, hPath, hParsed⟩ := (hDec path).1 hp
    subst path
    let path := decodedPathOfTrace d (T.construction.label η).val
    have hShape : GeometryWorkspace jStar d path :=
      geometryWorkspace_decodedPathOfTrace T.valid.1 _ (T.construction.label η).property
    have hStage : jStar + (d - 1) = J - 1 := by dsimp [d]; omega
    have hd : 0 < d := by dsimp [d]; omega
    have hRootField : stageFieldDegree (jStar + (d - 1)) ≤ W := by
      have hPathGe : stageCodeLength J ≤ pathCodeLength J jStar := by
        obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj)
        rw [pathCodeLength, hp, traceCodeLength, show jStar + p + 1 = J by omega]
        exact Nat.le_add_right _ _
      have hJ2 : J ≤ J ^ 2 := by
        rw [pow_two]
        exact Nat.le_mul_self J
      have hScale := Nat.mul_le_mul_left 8 hJ2
      apply le_trans _ (hPathGe.trans hWidth)
      rw [hStage]
      unfold stageFieldDegree stageCodeLength
      omega
    obtain ⟨hChildWords, hPivot⟩ := directPairTraceRoot T.valid.1 (T.construction.label η).val hd
      (by rw [hStage]; exact hchild.le) hRootField
    obtain ⟨hA, hS, _⟩ := decodedPathOfLabel_geometry T.construction T.valid η
    have hSH : path.sharedMask < 2 ^ (2 * W) :=
      (show path.sharedMask < 2 ^ lagrangeWidth J by
        change (decodedPathOfTrace d (T.construction.label η).val).sharedMask < _
        rw [hS]
        exact finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hposition)
    have hAH : path.answerMask < 2 ^ (2 * W) :=
      (show path.answerMask < 2 ^ lagrangeWidth J by
        change (decodedPathOfTrace d (T.construction.label η).val).answerMask < _
        rw [hA]
        exact finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hposition)
    have haPre := hRows path hp
    obtain ⟨b, hb, hbData, hbMem, hbReg⟩ :=
      directPairGeometryCode_exec geometryReady hj hfield hchild hEnd hL hAddr hShape haPre
        hChildWords hPivot hSH hAH
    have hbPre : Block.HoldsList (twoPathRoot H) (wideRootWorkspaceWords W path) b.mem := by
      intro i
      have hG : twoPathRoot H + nodeWorkspaceWords jStar d + rootMaskSuffixSize jStar d ≤
          directPairGeometryBase H J jStar :=
        (pair_preorder_end_le_stack hj).trans (pair_stack_le_geom H J jStar)
      have hi' : i.val < nodeWorkspaceWords jStar d + rootMaskSuffixSize jStar d :=
        i.isLt.trans_le (le_of_eq (wideRootWorkspaceWords_length hShape))
      change b.mem (twoPathRoot H + i.val) = _
      rw [hbMem _ (by omega)]
      exact haPre i
    have hbGamma : b.regs 27 = gamma := (hbReg 27 (Or.inr rfl)).trans ha27
    obtain ⟨y, hy, hyMem, hyReg, hyData⟩ :=
      directPairSharedRankCode_exec hjStar hj T k η hPath hbGamma hW hposition
        ((hbReg 11 (Or.inl (by decide))).trans ((haReg 11 (by decide)).trans hJ))
        hJFit (hbGamma.symm ▸ hGamma) hCoord hbData hbPre
    refine ⟨y, (ha.seq (ExecBounded.branch_pos hValid (hb.seq hy))).mono ?_, ?_, ?_, hyData⟩
    · unfold directPairDecodeSteps
      omega
    · intro m hm
      rw [hyMem, hbMem _ (hm.trans_le ((Nat.le_succ H).trans (pair_root_le_geom hj)))]
      exact haMem m hm
    · intro r hr h3 h4
      exact (hyReg r hr h3 h4).trans ((hbReg r (Or.inl hr)).trans (haReg r hr))

/-- The concrete two-word pair decoder satisfies the direct callbacks' execution contract. -/
theorem directPairDecodeCode_execBounded (W L : ℕ) : DirectPairDecodeReady W L :=
  directPairDecodeCode_execBounded_of_geometry (widePathGeometryReady W L)

end DesignPIR.Lib.RTwoTime
