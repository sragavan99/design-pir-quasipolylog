import DesignPIR.Lib.TwoServers.WidePathDecode
import DesignPIR.Lib.TwoServers.WidePathGeometry
import DesignPIR.Lib.TwoServers.CanonicalPathCandidate
import DesignPIR.Lib.TwoServers.PairCoordinate

/-! # Check the complete numerical pair candidate -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

/-- Decode preorder, emit geometry for an accepted path, then check its compact shared word. -/
def widePairDecodeCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (widePathDecodeCode jStar) <|
    .branch (.eq (twoPathBank 94) 5)
      (.seq (widePathGeometryCode jStar) (pairSharedCheckCode.rename twoServerBank))
      (.op (.const 4 0))

def widePairDecodeSteps (J jStar : ℕ) : ℕ :=
  widePathDecodeSteps J jStar + widePathGeometrySteps J jStar + pairSharedCheckSteps J + 3

/-- The accepted pair retains the checked preorder and geometry, compact word, and
the two masks for the later coordinate, summary and terminal operations. -/
structure WidePairData {J jStar : ℕ} (W H : ℕ) (T : TwoBuild.Truncation J jStar)
    (p : TabulationPair F2 T.labels) (x : Data 160) : Prop where
  path : x.regs 30 = twoPathRoot H
  pathSpan : x.regs 31 = nodeWorkspaceWords jStar (J - jStar)
  preorder : Block.HoldsList (twoPathRoot H)
    (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val).workspaceWords x.mem
  geometry : x.regs 23 = twoPrepGeometryBase H J jStar
  positions : x.regs 24 = twoPrepGeometryBase H J jStar + truncationBlocks J jStar
  geometryWords : Block.HoldsList (twoPrepGeometryBase H J jStar)
    ((decodedPathOfTrace (J - jStar) (T.construction.label p.1).val).geometryWords jStar) x.mem
  sharedMask : x.regs 26 = finsetPositionMask (T.labels.path p.1).sharedPositions
  sharedWord : x.regs 27 = TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter p)
  sharedFits : Fits W (x.regs 27)
  answerMask : x.regs 28 = finsetPositionMask (T.labels.path p.1).answerSet

set_option maxHeartbeats 1800000 in
theorem widePairDecodeCode_execBounded {W L H J jStar : ℕ} {x : Data 160}
    (hjStar : 1 ≤ jStar) (hj : jStar < J) (T : TwoBuild.Truncation J jStar)
    (k : Fin (scannedPairs J jStar))
    (hfield : 2 * J + 2 < W) (hposition : lagrangeWidth J < W)
    (hscan : Fits W (scannedPairs J jStar))
    (hEnd : Fits W (twoPrepGeometryEnd H J jStar)) (hL : twoPrepGeometryEnd H J jStar ≤ L)
    (hi : x.regs 0 = k.val) (hH : x.regs 20 = H)
    (hJ : x.regs 11 = J) (hOne : x.regs 5 = 1) (hD : x.regs 14 = truncationBlocks J jStar)
    (hShared : x.regs 16 = (2 * jStar + 3) * truncationBlocks J jStar) :
    ∃ y, ExecBounded W L (widePairDecodeCode jStar) x y (widePairDecodeSteps J jStar) ∧
      (∀ a < H, y.mem a = x.mem a) ∧
      (∀ r : Fin 160, r.val ≤ 22 → r ≠ 4 → y.regs r = x.regs r) ∧
      match pairAt (canonicalPairIndex hjStar hj T) k with
      | none => y.regs 4 = 0
      | some p => y.regs 4 = 1 ∧ WidePairData W H T p y := by
  let g := twoPrepGeometryBase H J jStar
  let e := twoPrepGeometryEnd H J jStar
  let radix := 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar)
  let word := k.val / radix
  let gamma := k.val % radix
  have hGEnd : g ≤ e := (Nat.le_add_right g _).trans (Nat.le_add_right _ _)
  have hHG : H < g := (Nat.lt_succ_self H).trans_le
    ((Nat.le_add_right (twoPathRoot H) _).trans (Nat.le_add_right _ _))
  have hRadix : radix ≤ scannedPairs J jStar := by
    unfold radix scannedPairs
    exact Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
  have hGamma := hscan.of_le ((Nat.mod_lt k.val (Nat.two_pow_pos _)).le.trans hRadix)
  have hW : 0 < W := by omega
  obtain ⟨a, mem, ha, ha27, hWord, hwidth, hm, _, hFlag, hRows, haMem, haReg⟩ :=
    widePathDecodeCode_execBounded hj hfield hposition hscan (hEnd.of_le hGEnd) (hGEnd.trans hL)
      (hi.symm ▸ k.isLt) hH hJ hOne hD hShared
  rw [hi, hShared] at ha27 hWord hm
  have haLow (r : Fin 160) (hr : r.val ≤ 26) : a.regs r = x.regs r :=
    haReg ⟨r.val, by omega⟩ hr
  have haOne : a.regs 5 = 1 := (haLow 5 (by decide)).trans hOne
  let parsed := decodePath (fun p c => readField W H p c mem) jStar (J - jStar) 0 none
  change a.regs (twoPathBank 94) = parsed.isSome.toNat at hFlag
  have hDec (p : DecodedPath) := (canonicalPathCandidate T hj hW hwidth hWord hm p)
  cases hParse : parsed with
  | none =>
    rw [hParse] at hFlag
    have hInvalid : ¬ (Cond.eq (twoPathBank 94) 5).Holds a := by
      rw [Cond.holds_eq, hFlag, haOne]
      decide
    let y := a.set 4 0
    have hzero : ExecBounded W L (.op (.const 4 0) : Code Basis.standard 160) a y 1 :=
      ExecBounded.const (Nat.two_pow_pos _)
    have hNone : pairAt (canonicalPairIndex hjStar hj T) k = none := by
      cases hPair : pairAt (canonicalPairIndex hjStar hj T) k with
      | none => rfl
      | some p =>
        exfalso
        have has : (pairAt (canonicalPairIndex hjStar hj T) k).isSome := by simp [hPair]
        obtain ⟨η, hPath, _⟩ := (canonicalPairAt_isSome_iff hjStar hj T k).mp has
        have hc := (hDec (decodedPathOfTrace (J - jStar) (T.construction.label η).val)).2
          ⟨η, hPath, rfl⟩
        change parsed = _ at hc
        rw [hParse] at hc
        contradiction
    refine ⟨y, (ha.seq (ExecBounded.branch_neg hInvalid hzero)).mono ?_,
      fun m hm => haMem m (Or.inl hm),
      fun r hr h4 => (Data.set_regs_of_ne h4 _).trans (haLow r (by omega)), ?_⟩
    · exact (show widePathDecodeSteps J jStar + (1 + 2) ≤ widePairDecodeSteps J jStar by
        unfold widePairDecodeSteps
        omega)
    · rw [hNone]
      rfl
  | some path =>
    rw [hParse] at hFlag
    have hValid : (Cond.eq (twoPathBank 94) 5).Holds a := by
      rw [Cond.holds_eq, hFlag, haOne]
      rfl
    have hPathEq := (hDec path).1 hParse
    obtain ⟨η, hPath, hParsed⟩ := hPathEq
    have hShape : GeometryWorkspace jStar (J - jStar) path := by
      rw [hParsed]
      exact geometryWorkspace_decodedPathOfTrace T.valid.1
        (T.construction.label η).val (T.construction.label η).property
    obtain ⟨haEnd, haWords⟩ := hRows path hParse
    obtain ⟨b, hb, hb23, hb24, hb26, hb28, hb30, hb31, hbWords, hbMem, hbReg⟩ :=
      widePathGeometryCode_execBounded hj hposition hEnd hL ((haLow 20 (by decide)).trans hH)
        ((haLow 11 (by decide)).trans hJ) haOne ((haLow 14 (by decide)).trans hD) haEnd haWords hShape
    obtain ⟨hA, hS, _⟩ := decodedPathOfLabel_geometry T.construction T.valid η
    have hbShared : b.regs 26 = finsetPositionMask (T.labels.path η).sharedPositions :=
      hb26.trans (hParsed ▸ hS)
    have hbAnswer : b.regs 28 = finsetPositionMask (T.labels.path η).answerSet :=
      hb28.trans (hParsed ▸ hA)
    have hbGamma : b.regs 27 = gamma := (hbReg 27 (Or.inr rfl)).trans ha27
    have hSharedFit : Fits W (b.regs 26) := by
      rw [hbShared]
      exact (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hposition.le)
    have hAnswerFit : Fits W (b.regs 28) := by
      rw [hbAnswer]
      exact (finsetPositionMask_fits _).trans_le (Nat.pow_le_pow_right two_pos hposition.le)
    obtain ⟨y, hy, ⟨hyFlag, hyMem, hyReg⟩, _⟩ := ExecWithin.rename_post (x := b) twoServerBank_inj
      (pairSharedCheckCode_exec (x := b.comap twoServerBank)
        (by omega : 1 ≤ J) ((hbReg 11 (by decide)).trans ((haLow 11 (by decide)).trans hJ))
        ((hbReg 5 (by decide)).trans haOne) hposition.le hSharedFit hAnswerFit (hbGamma.symm ▸ hGamma))
    change y.mem = b.mem at hyMem
    have hOnly : IsRegOnlyCode (pairSharedCheckCode.rename twoServerBank) := by
      decide
    have hyLow (r : Fin 160) (hr : r.val < 32) (h4 : r ≠ 4) : y.regs r = b.regs r :=
      hyReg ⟨r.val, by omega⟩ hr (by rintro h; exact h4 (Fin.ext (congrArg (fun a : Fin 64 => a.val) h)))
    have hcount : sharedPrefixCount (b.regs 26) (lagrangeWidth J) = (T.labels.path η).sharedPositions.card := by
      rw [hbShared]
      apply shared_prefix_count_eq_card_of_mask
      intro r
      by_cases hm : r ∈ (T.labels.path η).sharedPositions
      · rw [ite_eq_left hm]
        exact (finsetPositionMask_bit _ _).mpr hm
      · rw [ite_eq_right hm]
        have hne : RamKit.wordBit (finsetPositionMask (T.labels.path η).sharedPositions) r.val ≠ 1 :=
          fun h => hm ((finsetPositionMask_bit _ _).mp h)
        have hlt := RamKit.word_bit_lt (finsetPositionMask (T.labels.path η).sharedPositions) r.val
        change RamKit.wordBit (finsetPositionMask (T.labels.path η).sharedPositions) r.val = 0
        omega
    change y.regs 4 = (if b.regs 27 < 2 ^ sharedPrefixCount (b.regs 26) (lagrangeWidth J) then 1 else 0) at hyFlag
    rw [hbGamma, hcount] at hyFlag
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · apply (ha.seq (ExecBounded.branch_pos hValid (hb.seq (ExecBounded.of_execWithin_regOnly hOnly hy)))).mono
      unfold widePairDecodeSteps
      omega
    · intro m hm
      exact (congrFun hyMem m).trans ((hbMem m (Or.inl (hm.trans hHG))).trans (haMem m (Or.inl hm)))
    · intro r hr h4
      exact (hyLow r (by omega) h4).trans ((hbReg r (Or.inl hr)).trans (haLow r (by omega)))
    · by_cases hFit : gamma < 2 ^ (T.labels.path η).sharedPositions.card
      · obtain ⟨p, hp, hη, hword⟩ := canonicalPairAt_of_path_word hjStar hj T k η hPath hFit
        rw [hp]
        refine ⟨by simpa only [ite_eq_left hFit] using hyFlag, ?_⟩
        refine ⟨(hyLow 30 (by decide) (by decide)).trans hb30,
          (hyLow 31 (by decide) (by decide)).trans hb31, ?_,
          (hyLow 23 (by decide) (by decide)).trans hb23,
          (hyLow 24 (by decide) (by decide)).trans hb24, ?_, ?_, ?_, ?_, ?_⟩
        · have hPathP : path = decodedPathOfTrace (J - jStar) (T.construction.label p.1).val := by
            rw [hη]
            exact hParsed
          have hAwords := hPathP ▸ haWords
          have hlen : (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val).workspaceWords.length =
              nodeWorkspaceWords jStar (J - jStar) := hPathP ▸ hShape.length_words
          intro i
          have hi : twoPathRoot H + i.val < g := by
            have ht := twoPathRoot_workspace_le_stack (H := H) hj.le
            have hh : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ g :=
              ht.trans (Nat.le_add_right _ _)
            have hlt : i.val < (decodedPathOfTrace (J - jStar) (T.construction.label p.1).val).workspaceWords.length :=
              i.isLt
            exact (Nat.add_lt_add_left (hlt.trans_le (le_of_eq hlen)) _).trans_le hh
          change y.mem (twoPathRoot H + i.val) = _
          rw [hyMem, hbMem _ (Or.inl hi)]
          exact hAwords i
        · rw [hyMem, hη, ← hParsed]
          exact hbWords
        · rw [hη, hyLow 26 (by decide) (by decide)]
          exact hbShared
        · exact (hyLow 27 (by decide) (by decide)).trans (hbGamma.trans hword)
        · rw [hyLow 27 (by decide) (by decide), hbGamma]
          exact hGamma
        · rw [hη, hyLow 28 (by decide) (by decide)]
          exact hbAnswer
      · rw [canonicalPairAt_none_of_word hjStar hj T k η hPath hFit]
        simpa only [ite_eq_right hFit] using hyFlag

end DesignPIR.Lib.TwoServers
