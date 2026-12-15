import DesignPIR.Lib.RTreeTime.OnlineLayout
import DesignPIR.Lib.RTreeTime.OnlinePrepared
import DesignPIR.Lib.TreeServers.OnlineLeafScalar

/-! Evaluate the prepared contribution by probing the common string directly. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTimingFacts TreeBuild TreeServers TwoServers

/-- Read a prepared bit and place it in the fold's scalar result register. -/
def commonOnlineScalarCode {r : ℕ} (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r)
    (saved : Fin r) : Code Basis.standard (r + 3) :=
  .seq (commonOnlineProbeAfterGapCode native (saved.castAdd 3))
    (.op (.copy ((bank 4).castAdd 3) ((native 4).castAdd 3)))

set_option maxHeartbeats 700000 in
open Classical in
/-- The prepared arguments determine the same weighted coefficient in the high-first
common input and the original leaf circuit. -/
theorem common_online_scalar_execBounded {n t jStar j W L gap r : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) (b : Fin (t + 1))
    (u : TaskAt n (firstTreeStage n) jStar (treeParentLevel b) j) (hj : jStar < j)
    (hServer : serverAt (treeLegacy n t jStar hn ht hStar hJ) b = u.leaf (treeConfiguration hStar) hj)
    (db : Bits n) (query : Bits (targetLength (firstTreeStage n) jStar (treeParentLevel b + 1)))
    (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r) (saved : Fin r)
    (hBank : bank.Injective) (hNative : native.Injective)
    (hSep : ∀ i k, native k ≠ bank i) (hSavedNative : ∀ k, native k ≠ saved)
    (hSavedBank : ∀ i, saved ≠ bank i)
    (input : List ℕ) (hW : 0 < W) (hFit : Fits W (L + gap))
    (hTotal : Fits W (TREE n t jStar hn ht hStar hJ).dlen)
    (hStorage : Fits W (u.leaf (treeConfiguration hStar) hj).storedLength)
    {x : Data r} {y : Data (r + 3)} :
    let level := treeParentLevel b
    let cfg := treeConfiguration hStar
    let stored := (u.leaf cfg hj).prep db
    let common := (TREE n t jStar hn ht hStar hJ).prep db
    let base := serverPayloadBase .online W (targetLength (firstTreeStage n) jStar (level + 1))
    let H := answerLeafHeader .online W n jStar level
    ∀ (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)),
      LeafScalarFrame (W := W) bank .online input (onlineLeafFlattenedContribution u cfg hj stored query) i x →
      OnlineLeafOccupied (W := W) (L := L) u cfg hj bank native query i x → H ≤ x.regs (native 11) →
      MemoryGapMatches H gap L x y →
      x.regs saved = leafOffset (treeLayout n t jStar hn ht hStar hJ) b →
      base + packedWordCount W (TREE n t jStar hn ht hStar hJ).dlen ≤ L + gap →
      Block.HoldsList base (pack W common) y.mem →
      ∃ a z, ExecBounded W (L + gap) (commonOnlineScalarCode bank native saved) y z
          (9 * truncationBlocks j jStar + 22) ∧ MemoryGapMatches H gap L a z ∧
        LeafScalarFrame (W := W) bank .online input (onlineLeafFlattenedContribution u cfg hj stored query) i a ∧
        a.regs (bank 4) = (onlineLeafComponentContribution u cfg hj stored query i.divNat i.modNat).val ∧
        z.mem = y.mem ∧ a.regs saved = x.regs saved := by
  dsimp only
  intro i hx hOccupied hScratch hMatch hOffset hBelow hMem
  let cfg := treeConfiguration hStar
  let layout := u.leafLayout cfg hj
  let o := (layout.answerCoord.symm i.modNat).1
  let s := (layout.answerCoord.symm i.modNat).2
  have hAns : layout.answerCoord.symm i.modNat = (o, s) := rfl
  have hCoord : layout.answerCoord (o, s) = i.modNat :=
    (congrArg layout.answerCoord hAns).symm.trans (layout.answerCoord.apply_symm_apply i.modNat)
  unfold OnlineLeafOccupied at hOccupied
  change (let (o, s) := layout.answerCoord.symm i.modNat; _) at hOccupied
  rw [hAns] at hOccupied
  obtain ⟨κ, p, hSlot, hBase, hReady⟩ := hOccupied
  obtain ⟨hIndex, hBit⟩ := online_common_probe_eq_task hn ht hStar hJ b u hj hServer query κ p db
  let w := u.task.decodingCoefficient u.arity_le u.diamond o κ
    (tabulationCoordinate (cfg.stage j hj).valid.labels_valid p) s.val
  have hRegion : Fits W (2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card u.Alphabet))) := by
    apply hStorage.of_le
    change _ ≤ (depirLevelBounds (firstTreeStage n) jStar (treeParentLevel b + 1)).componentCount * _
    rw [component_count_eq_two_pow]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  obtain ⟨z, hz, hzBit, hzMem, hzFrame⟩ := common_online_probe_after_gap_execBounded native hNative
    (saved.castAdd 3) hMatch (layout.componentCoord (κ, p)) (onlineLeafTerminalSummaries u cfg hj query κ p)
    ((TREE n t jStar hn ht hStar hJ).prep db) w hIndex hW (Nat.two_pow_pos _) hFit le_rfl hScratch
    hReady.summary_below ((hMatch.regs saved).trans hOffset)
    (hBase.trans hx.input_frame.registers.payloadBase) hReady.slot hReady.region_size hReady.weight rfl
    hReady.summary_count hReady.summary_width hTotal hRegion (hFit.of_le hBelow) hBelow hMem hReady.summary_mem
  let v := z.set ((bank 4).castAdd 3) (z.regs ((native 4).castAdd 3))
  let a : Data r := { x with regs := fun k => v.regs (k.castAdd 3) }
  have hv : ExecBounded (B := Basis.standard) W (L + gap)
      (.op (.copy ((bank 4).castAdd 3) ((native 4).castAdd 3))) z v 1 := ExecBounded.copy
  have hInject := Fin.castAdd_injective r 3
  have hvSave (k : Fin r) (hk₄ : k ≠ bank 4) (hk : ∀ j, native j ≠ k) : a.regs k = x.regs k :=
    (Data.set_regs_of_ne (fun he => hk₄ (hInject he)) _).trans
      ((hzFrame _ (fun j he => hk j (hInject he))).trans (hMatch.regs k))
  have haFrame : LeafScalarFrame (W := W) bank .online input
      (onlineLeafFlattenedContribution u cfg hj ((u.leaf cfg hj).prep db) query) i a :=
    hx.of_above_answer hW (fun j hj => hvSave (bank j) (by
      intro h
      have he := hBank h
      subst j
      norm_num at hj) (hSep j)) (fun _ _ => rfl)
  refine ⟨a, v, hz.seq hv, ⟨fun _ => rfl, fun k hk => (congrFun hzMem _).trans (hMatch.mem k hk),
    ?_, ?_⟩, haFrame, ?_, hzMem, hvSave saved (hSavedBank 4) hSavedNative⟩
  · exact (Data.set_regs_of_ne (fun he => by
      have e : r + 1 = (bank 4).val := congrArg Fin.val he
      have h := (bank 4).isLt
      omega) _).trans ((hzFrame _ (fun j he => by
        have e : (native j).val = r + 1 := congrArg Fin.val he
        have h := (native j).isLt
        omega)).trans hMatch.start_eq)
  · exact (Data.set_regs_of_ne (fun he => (Nat.ne_of_gt (bank 4).isLt) (congrArg Fin.val he)) _).trans
      ((hzFrame _ (fun j he => by
      have e : (native j).val = r := congrArg Fin.val he
      exact (Nat.ne_of_lt (native j).isLt) e)).trans hMatch.size_eq)
  · change v.regs ((bank 4).castAdd 3) = _
    rw [show v.regs ((bank 4).castAdd 3) = z.regs ((native 4).castAdd 3) from Data.set_regs_self ..,
      hzBit, hBit]
    unfold onlineLeafComponentContribution
    rw [hSlot, ← hCoord, component_contribution_apply]

end DesignPIR.Lib.RTreeTime
