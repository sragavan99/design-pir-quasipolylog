import DesignPIR.Lib.RTreeTime.ClientAnswerTraversal
import DesignPIR.Lib.TreeClient.QueryExecution
import DesignPIR.Lib.TreeClient.ReconstructExecution

/-! Complete address-bounded client execution after initialization. -/

open private startQueryOutput finishQueryOutput startQueryOutput_execWithin finishQueryOutput_execWithin
  from DesignPIR.Lib.TreeClient.QueryExecution
open private finishReconstructOutput finishReconstructOutput_execWithin
  from DesignPIR.Lib.TreeClient.ReconstructExecution
open private packed_bin_state from DesignPIR.Lib.RTreeTime.ClientPack

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeClient

private theorem finish_query_bound {W L m : ℕ} {x y : Data 36}
    (h : Exec W finishQueryOutput x y m) (hAddr : x.regs 29 < L) :
    ExecBoundedExact W L finishQueryOutput x y m := by
  unfold finishQueryOutput writeListHeaderCode at h ⊢
  cases h with
  | seq hLength h =>
    cases h with
    | seq hOne h =>
      cases h with
      | seq hDec hStore =>
        have hAddr' := hAddr
        rw [← hLength.regs_eq (by decide), ← hOne.regs_eq (by decide),
          ← hDec.regs_eq (by decide)] at hAddr'
        cases hStore with
        | op hStore =>
          exact .seq (.of_exec_regOnly trivial hLength)
            (.seq (.of_exec_regOnly trivial hOne) (.seq (.of_exec_regOnly trivial hDec) (.op hAddr' hStore)))

private theorem finish_reconstruct_bound {W L m floor : ℕ} {x y : Data 36} {a : Bits 1}
    (h : Exec W finishReconstructOutput x y m)
    (hPtr : TargetAt (x.regs 31) floor (x.regs 29) x.mem a)
    (hDesc : x.regs 31 < L) (hEnd : x.regs 29 + 1 < L) :
    ExecBoundedExact W L finishReconstructOutput x y m := by
  obtain ⟨base, hBase, _, hBaseEnd, _⟩ := hPtr
  unfold finishReconstructOutput writeListHeaderCode at h ⊢
  cases h with
  | @seq _ _ _ afterPointer _ _ _ hLoadPtr h =>
    cases h with
    | seq hLoadBit h =>
      cases h with
      | seq hOne h =>
        cases h with
        | @seq _ _ _ beforeStore _ _ _ hAdd h =>
          cases h with
          | @seq _ _ _ beforeHeader _ _ _ hStore hHeader =>
            have hBitAddr : x.mem (x.regs 31) < L := by rw [hBase]; omega
            have hReg0 := (hLoadPtr.unique Exec.load).1
            have one_state {u v : Data 36} {steps : ℕ}
                (h : Exec W (.op (.const (B := Basis.standard) 2 1)) u v steps) : v = u.set 2 1 := by
              cases h with
              | op h => exact (Data.put_eq_some.mp h).2.symm
            have hOneState := one_state hOne
            have hStoreAddr : beforeStore.regs 3 < L := by
              rw [packed_bin_state hAdd, BinOp.eval, hOne.regs_eq (by decide),
                hLoadBit.regs_eq (by decide), hLoadPtr.regs_eq (by decide), hOneState,
                Data.set_regs_self]
              exact hEnd
            have hHeaderAddr : beforeHeader.regs 29 < L := by
              rw [hStore.regs_eq (by decide), hAdd.regs_eq (by decide), hOne.regs_eq (by decide),
                hLoadBit.regs_eq (by decide), hLoadPtr.regs_eq (by decide)]
              omega
            have hReg0Bound : afterPointer.regs 0 < L := by
              rwa [hReg0, Data.set_regs_self]
            have bound_load {u v : Data 36} {steps : ℕ} {out addr : Fin 36}
                (h : Exec W (.op (.load (B := Basis.standard) out addr)) u v steps)
                (ha : u.regs addr < L) : ExecBoundedExact (B := Basis.standard) W L (.op (.load out addr)) u v steps := by
              cases h with
              | op h => exact .op ha h
            have hLoadBitBound := bound_load hLoadBit hReg0Bound
            cases hLoadPtr with
            | op hLoadPtr =>
              cases hStore with
              | op hStore =>
                cases hHeader with
                | op hHeader =>
                  exact .seq (.op hDesc hLoadPtr) <| .seq hLoadBitBound <|
                    .seq (.of_exec_regOnly trivial hOne) <|
                    .seq (.of_exec_regOnly trivial hAdd) <|
                    .seq (.op hStoreAddr hStore) (.op hHeaderAddr hHeader)

theorem query_initialized_execBounded {W L J jStar floor : ℕ} {T : ServerTree}
    (target : Bits (targetLength J jStar 0)) (seed : Bits (seedLength J jStar T 0))
    (x : Data 36) (hW : 0 < W) (hTree : T ≠ .nil)
    (hL : 2 ≤ L) (hLW : L ≤ 2 ^ W)
    (hDesc : x.regs 27 + descriptorCount T ≤ floor)
    (hTable : x.regs 26 + 7 * T.height ≤ x.regs 27)
    (hLevels : ClientLevelsAt J jStar 0 T.height (x.regs 26) x.mem)
    (hTarget : TargetAt (x.regs 27) floor (x.regs 29) x.mem target)
    (hSeedLo : floor ≤ x.regs 28) (hSeedHi : x.regs 28 + seedLength J jStar T 0 ≤ x.regs 29)
    (hSeed : BitsAt (x.regs 28) x.mem seed)
    (hSlack : 2 * (x.regs 29 + traverseTargetsSpace J jStar T 0 + 1 +
      (packedTreeQuery W J jStar T 0 target seed).length) ≤ L) :
    ∃ y, ExecBounded W L (queryInitializedCode T) x y (queryInitializedTime J jStar T) ∧
      y.mem (y.regs 29) = (packedTreeQuery W J jStar T 0 target seed).length ∧
      Block.HoldsList (y.regs 29 + 1) (packedTreeQuery W J jStar T 0 target seed) y.mem ∧
      y.regs 29 + (packedTreeQuery W J jStar T 0 target seed).length < L := by
  let words := packedTreeQuery W J jStar T 0 target seed
  let space := traverseTargetsSpace J jStar T 0
  change 2 * (x.regs 29 + space + 1 + words.length) ≤ L at hSlack
  have hFit : Fits W (x.regs 29 + space + 1 + words.length) := by unfold Fits; omega
  obtain ⟨u, hu, hu26, hu27, _, hu29, huTree, huMem, _⟩ :=
    traverse_targets_execBounded (level := 0) (offset := 0) T target seed x hL hLW
      (by simpa only [Nat.zero_add] using hDesc) (by simpa only [Nat.zero_add] using hTable)
      (by simpa only [Nat.zero_add] using hLevels) (by simpa only [Nat.add_zero] using hTarget)
      hSeedLo hSeedHi hSeed (by change 2 * (x.regs 29 + space) ≤ L; omega)
  change u.regs 29 = x.regs 29 + space at hu29
  have huLevels : ClientLevelsAt J jStar 0 T.height (u.regs 26) u.mem := by
    rw [hu26]
    exact hLevels.of_frame le_rfl le_rfl (fun a ha => huMem a (by omega) (Or.inl (by omega)))
  obtain ⟨v, hv, hv26, hv27, hv29, hv30, hvMem⟩ :=
    startQueryOutput_execWithin (x := u) (hFit.of_le (by omega))
  have hvLevels : LeafTargetLengthsAt J jStar T 0 (v.regs 26) (v.regs 29) v.mem := by
    rw [hv26, hv29, hvMem]
    exact LeafTargetLengthsAt.of_levels huLevels (by omega) (Or.inr ⟨rfl, hTree⟩) (by simp)
  obtain ⟨w, hw, _, _, hw29, hw30, hwWords, _⟩ :=
    pack_tree_query_execBounded (level := 0) (offset := 0) T target seed v hW
      (by rw [Nat.zero_add]; omega) (by omega) hvLevels
      (by rw [hv27, hv29, hvMem, hu27]; exact huTree)
      (by change Fits W (v.regs 30 + words.length); rwa [hv30, hu29])
      (by change v.regs 30 + words.length ≤ L; rw [hv30, hu29]; omega)
  change w.regs 30 = v.regs 30 + words.length at hw30
  have hwOut : w.regs 30 = w.regs 29 + 1 + words.length := by omega
  have hwFit : Fits W (w.regs 30) := by rwa [hw30, hv30, hu29]
  obtain ⟨y, hy, hy29, hyHeader, hyWords⟩ :=
    finishQueryOutput_execWithin hwOut hwFit (by rw [hw29, hv29, ← hv30]; exact hwWords)
  have hvBound : ExecBounded W L startQueryOutput u v 2 :=
    ExecBounded.of_execWithin_regOnly (by decide) hv
  have hyBound : ExecBounded W L finishQueryOutput w y 4 := by
    obtain ⟨m, hm, he⟩ := hy
    exact ⟨m, hm, finish_query_bound he (by omega)⟩
  have hyFit : y.regs 29 + words.length < L := by omega
  exact ⟨y, (hu.seq (hvBound.seq (hw.seq hyBound))).mono (by simp only [queryInitializedTime]; omega),
    hyHeader, hyWords, hyFit⟩

theorem reconstruct_initialized_execBounded {W L J jStar floor : ℕ} {T : ServerTree}
    (target : Bits (targetLength J jStar 0)) (seed : Bits (seedLength J jStar T 0))
    (answers : Fin T.numLeaves → List F2) (x : Data 36) (hW : 0 < W) (hTree : T ≠ .nil)
    (hL : 2 ≤ L) (hLW : L ≤ 2 ^ W)
    (hTargetDesc : x.regs 27 + descriptorCount T ≤ x.regs 31)
    (hAnswerDesc : x.regs 31 + descriptorCount T ≤ floor)
    (hTable : x.regs 26 + 7 * T.height ≤ x.regs 27)
    (hLevels : ClientLevelsAt J jStar 0 T.height (x.regs 26) x.mem)
    (hTarget : TargetAt (x.regs 27) floor (x.regs 29) x.mem target)
    (hSeedLo : floor ≤ x.regs 28) (hSeedHi : x.regs 28 + seedLength J jStar T 0 ≤ x.regs 29)
    (hSeed : BitsAt (x.regs 28) x.mem seed)
    (hSized : AnswerListsSized J jStar T 0 answers)
    (hInputEnd : x.regs 30 + (packedAnswerLists W answers).length ≤ x.regs 26)
    (hInput : Block.HoldsList (x.regs 30) (packedAnswerLists W answers) x.mem)
    (hSlack : 2 * (x.regs 29 + traverseTargetsSpace J jStar T 0 + traverseAnswersSpace J jStar T 0 + 1) ≤ L) :
    let answer := subtreeAnswer J jStar T 0 target seed answers
    ∃ y, ExecBounded W L (reconstructInitializedCode T) x y (reconstructInitializedTime J jStar T) ∧
      y.mem (y.regs 29) = 1 ∧ Block.HoldsList (y.regs 29 + 1) [(answer (0 : Fin 1)).val] y.mem ∧
      y.regs 29 + 1 < L := by
  let ST := traverseTargetsSpace J jStar T 0
  let SA := traverseAnswersSpace J jStar T 0
  change 2 * (x.regs 29 + ST + SA + 1) ≤ L at hSlack
  have hFit : Fits W (x.regs 29 + ST + SA + 1) := by unfold Fits; omega
  obtain ⟨u, hu, hu26, hu27, _, hu29, huTree, huMem, huFrame⟩ :=
    traverse_targets_execBounded (level := 0) (offset := 0) T target seed x hL hLW
      (by simp only [Nat.zero_add]; omega) (by simpa only [Nat.zero_add] using hTable)
      (by simpa only [Nat.zero_add] using hLevels) (by simpa only [Nat.add_zero] using hTarget)
      hSeedLo hSeedHi hSeed (by change 2 * (x.regs 29 + ST) ≤ L; omega)
  change u.regs 29 = x.regs 29 + ST at hu29
  have hu30 := huFrame 30 (by decide)
  have hu31 := huFrame 31 (by decide)
  have huLevels : ClientLevelsAt J jStar 0 T.height (u.regs 26) u.mem := by
    rw [hu26]
    exact hLevels.of_frame le_rfl le_rfl (fun a ha => huMem a (by omega) (Or.inl (by omega)))
  have huLeaf := LeafAnswerLengthsAt.of_levels (T := T) huLevels
    (show u.regs 26 + 7 * T.height ≤ u.regs 27 by omega) (Or.inr ⟨rfl, hTree⟩) (by simp)
  have huInput : Block.HoldsList (u.regs 30) (packedAnswerLists W answers) u.mem := by
    rw [hu30]
    exact hInput.frame (fun a _ ha => huMem a (by omega) (Or.inl (by omega)))
  obtain ⟨v, hv, _, _, hv31, hv29, _, hvAnswer, _⟩ :=
    traverse_answers_execBounded (level := 0) (offset := 0) (floor := floor) T target seed answers u hW hL hLW
      (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
      (by simp only [Nat.zero_add]; omega) (by omega)
      (by simpa only [Nat.zero_add] using huLevels) huLeaf
      (by rw [hu27]; exact huTree) hSized (by rwa [hu30, hu26]) huInput
      (by change 2 * (u.regs 29 + SA) ≤ L; omega)
  change v.regs 29 = u.regs 29 + SA at hv29
  have hAnswer : TargetAt (v.regs 31) floor (v.regs 29) v.mem
      (subtreeAnswer J jStar T 0 target seed answers) := by
    rw [hv31]
    rw [Nat.add_zero] at hvAnswer
    exact hvAnswer
  obtain ⟨y, hy, hyHeader, hyWords, _⟩ := finishReconstructOutput_execWithin (x := v) (floor := floor)
    (subtreeAnswer J jStar T 0 target seed answers) (hFit.of_le (by omega)) hAnswer
  have hy29 : y.regs 29 = v.regs 29 := hy.regs_eq (by decide)
  have hyBound : ExecBounded W L finishReconstructOutput v y 6 := by
    obtain ⟨m, hm, he⟩ := hy
    exact ⟨m, hm, finish_reconstruct_bound he hAnswer (by omega) (by omega)⟩
  exact ⟨y, (hu.seq (hv.seq hyBound)).mono (by simp only [reconstructInitializedTime]; omega),
    hyHeader, hyWords, by omega⟩

end DesignPIR.Lib.RTreeTime
