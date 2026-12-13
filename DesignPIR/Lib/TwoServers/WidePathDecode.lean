import DesignPIR.Lib.TwoServers.WidePathInput
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! # Read the path of a two-server candidate pair -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

/-- Split the scan index, set up the preorder and worklist, and run the bounded path reader.
The decoder writes its acceptance flag in the wide parser bank. -/
def widePathDecodeCode (jStar : ℕ) : Code Basis.standard 160 :=
  .seq (packedPairInputCode.rename twoServerBank) <|
    .seq (twoPathArgsCode jStar) (readPathCode.rename twoPathBank)

def widePathDecodeSteps (J jStar : ℕ) : ℕ := 16 + readPathBudget jStar (J - jStar)

private theorem twoPathBank_ne_low (i : Fin 95) (r : Fin 160) (hr : r.val < 64) :
    twoPathBank i ≠ r := by
  intro h
  have h' := congrArg Fin.val h
  change 64 + i.val = r.val at h'
  omega

set_option maxHeartbeats 1200000 in
/-- Parsing preserves the outer metadata and the memory underneath its scratch allocation.
For an accepted candidate the preorder workspace holds the exact decoded rows. -/
theorem widePathDecodeCode_execBounded {W L H J jStar : ℕ} {x : Data 160}
    (hj : jStar < J) (hfield : 2 * J + 2 < W) (hposition : lagrangeWidth J < W)
    (hscan : Fits W (scannedPairs J jStar))
    (hEnd : Fits W (twoPathEnd H J jStar)) (hL : twoPathEnd H J jStar ≤ L)
    (hi : x.regs 0 < scannedPairs J jStar) (hH : x.regs 20 = H)
    (hJ : x.regs 11 = J) (hOne : x.regs 5 = 1) (hD : x.regs 14 = truncationBlocks J jStar)
    (hShared : x.regs 16 = (2 * jStar + 3) * truncationBlocks J jStar) :
    let word := x.regs 0 / 2 ^ x.regs 16
    let gamma := x.regs 0 % 2 ^ x.regs 16
    ∃ (y : Data 160) (packedMem : ℕ → ℕ), ExecBounded W L (widePathDecodeCode jStar) x y (widePathDecodeSteps J jStar) ∧
      y.regs 27 = gamma ∧ word < 2 ^ pathCodeLength J jStar ∧ pathCodeLength J jStar ≤ W ∧
      packedMem H = word ∧ y.mem H = word ∧
      y.regs (twoPathBank 94) = (decodePath (fun p c => readField W H p c packedMem) jStar
        (J - jStar) 0 none).isSome.toNat ∧
      (∀ path, decodePath (fun p c => readField W H p c packedMem) jStar (J - jStar) 0 none =
        some path → y.regs (twoPathBank 91) = twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ∧
          Block.HoldsList (twoPathRoot H) path.workspaceWords y.mem) ∧
      (∀ a, a < H ∨ twoPathEnd H J jStar ≤ a → y.mem a = x.mem a) ∧
      (∀ r : Fin 64, r.val ≤ 26 → y.regs (twoServerBank r) = x.regs (twoServerBank r)) := by
  dsimp only
  have hRoot := twoPathRoot_workspace_le_stack (H := H) hj.le
  have hRootEnd : twoPathRoot H + nodeWorkspaceWords jStar (J - jStar) ≤ twoPathEnd H J jStar :=
    hRoot.trans (Nat.le_add_right (twoPathStack H J jStar) _)
  have hBefore : H < twoPathRoot H := Nat.lt_succ_self _
  have hRootLeEnd : twoPathRoot H ≤ twoPathEnd H J jStar := (Nat.le_add_right (twoPathRoot H) _).trans hRootEnd
  have hHt : H < twoPathEnd H J jStar := hBefore.trans_le hRootLeEnd
  let word := x.regs 0 / 2 ^ x.regs 16
  let gamma := x.regs 0 % 2 ^ x.regs 16
  obtain ⟨a, ha, ⟨haGamma, haPath, hWord, hWidth, haMem, haOther, haLow⟩, _⟩ :=
    TreeMain.execBounded_rename_post (x := x) twoServerBank_inj
      (packedPairInputCode_execBounded (x := x.comap twoServerBank)
        hi hscan (hH.symm ▸ hHt.trans_le hL) hOne hShared)
  change a.regs 27 = gamma at haGamma
  change word < 2 ^ pathCodeLength J jStar at hWord
  change a.mem (x.regs 20) = word at haMem
  rw [hH] at haMem
  have hLow (r : Fin 64) (hr : r.val ≤ 26) : a.regs (twoServerBank r) = x.regs (twoServerBank r) :=
    haLow r hr
  obtain ⟨b, hb, hb86, hb87, hb88, hb89, hb90, hb91, hbm, hbLow⟩ :=
    twoPathArgsCode_exec hj.le hEnd
      ((hLow 20 (by decide)).trans hH) ((hLow 11 (by decide)).trans hJ)
      ((hLow 5 (by decide)).trans hOne) ((hLow 14 (by decide)).trans hD)
  have hArgsOnly : IsRegOnlyCode (twoPathArgsCode jStar) := by
    simp [twoPathArgsCode, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
  have hW : 0 < W := by omega
  have hLengthFit : Fits W (pathCodeLength J jStar) := hWidth.trans_lt Nat.lt_two_pow_self
  have hWordFit : Fits W word := hWord.trans_le (Nat.pow_le_pow_right two_pos hWidth)
  have hCall := twoPathInput_of_args hj.le hfield hposition hEnd hL hWidth hLengthFit
    hWordFit (hbm.symm ▸ haMem) hb86 hb87 hb88 hb89 hb90 hb91
  obtain ⟨y, hy, hyResult, hyLow⟩ := TreeMain.execBounded_rename_post (x := b) twoPathBank_inj
    (readPathCode_execBounded (b.comap twoPathBank) hCall)
  have hParserFrame (p : ℕ) (hp : p < twoPathRoot H ∨ twoPathEnd H J jStar ≤ p) :
      y.mem p = b.mem p := by
    apply hyResult.outside
    · change p < b.regs (twoPathBank 91) ∨
        b.regs (twoPathBank 91) + nodeWorkspaceWords jStar (J - jStar) ≤ p
      rw [hb91]
      exact hp.imp id (hRootEnd.trans ·)
    · change p < b.regs (twoPathBank 86) ∨
        b.regs (twoPathBank 86) + 3 * pathDecodeTaskCount (J - jStar) ≤ p
      rw [hb86]
      exact hp.imp (fun h => h.trans_le ((Nat.le_add_right _ _).trans hRoot)) id
  have hWordAfter := (hParserFrame H (Or.inl hBefore)).trans ((congrFun hbm H).trans haMem)
  have hDecoder : decodePath (pathReader W (b.comap twoPathBank)) jStar (J - jStar)
      (b.regs (twoPathBank 90)) none =
      decodePath (fun p c => readField W H p c b.mem) jStar (J - jStar) 0 none := by
    rw [hb90]
    unfold pathReader
    change decodePath (fun p c => readField W (b.regs (twoPathBank 89)) p c b.mem)
      jStar (J - jStar) 0 none = _
    rw [hb89]
  have hf (r : Fin 160) (hr : r.val < 64) : y.regs r = b.regs r :=
    hyLow r (fun i => twoPathBank_ne_low i r hr)
  refine ⟨y, b.mem, ?_, (hf 27 (by decide)).trans ((hbLow 27 (by decide)).trans haGamma),
    hWord, hWidth, (congrFun hbm H).trans haMem, hWordAfter, ?_, ?_, ?_, ?_⟩
  · simpa only [widePathDecodeCode, widePathDecodeSteps, ← Nat.add_assoc] using
      ha.seq ((ExecBounded.of_execWithin_regOnly hArgsOnly hb.within).seq hy)
  · have hv := hyResult.valid
    change y.regs (twoPathBank 94) = _ at hv
    rw [← hDecoder]
    exact hv
  · intro path hp
    rw [← hDecoder] at hp
    obtain ⟨_, hend, hr⟩ := hyResult.decoded path hp
    change y.regs (twoPathBank 91) = b.regs (twoPathBank 91) + nodeWorkspaceWords jStar (J - jStar) at hend
    change Block.HoldsList (b.regs (twoPathBank 91)) path.workspaceWords y.mem at hr
    rw [hb91] at hend hr
    exact ⟨hend, hr⟩
  · intro p hp
    have hne : p ≠ x.regs 20 := by
      rw [hH]
      exact hp.elim Nat.ne_of_lt (fun h => (hHt.trans_le h).ne')
    exact (hParserFrame p (hp.imp (·.trans hBefore) id)).trans
      ((congrFun hbm p).trans (haOther p hne))
  · intro r hr
    exact (hf _ (by change r.val < 64; omega)).trans
      ((hbLow _ (by change r.val < 64; omega)).trans (hLow r hr))

end DesignPIR.Lib.TwoServers
