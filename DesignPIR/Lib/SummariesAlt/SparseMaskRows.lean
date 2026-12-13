import DesignPIR.Lib.SummariesAlt.UnionRankGrid
import DesignPIR.Lib.SummariesAlt.BoundedArrayCopy
import DesignPIR.Lib.SummariesAlt.BoundedColex
import CslibFrontier.Computability.WordRAM.Copy

/-! Emit each capped mask coordinate as a length-first sparse dictionary row. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Tables DesignPIR.Lib.TreeClient

private abbrev scratch : Fin 21 := 0
private abbrev size : Fin 21 := 1
private abbrev ambient : Fin 21 := 2
private abbrev dictBase : Fin 21 := 10
private abbrev stride : Fin 21 := 11
private abbrev dictLen : Fin 21 := 12
private abbrev cursor : Fin 21 := 13
private abbrev one : Fin 21 := 14
private abbrev rowAddr : Fin 21 := 15
private abbrev payloadAddr : Fin 21 := 16

private def sparseCopyBank : Fin 7 → Fin 21 := ![0, 16, 1, 17, 18, 19, 20]
private def sparseColexBank : Fin 10 → Fin 21 := Fin.castLE (by decide)

private def writeSparseHeader : Code Basis.standard 21 :=
  ram[*rowAddr ← size; payloadAddr ← rowAddr + one]

private def writeSparseRow : Code Basis.standard 21 :=
  .seq writeSparseHeader (ArrayCopy.program.rename sparseCopyBank)

private def advanceSparseRow : Code Basis.standard 21 :=
  ram[cursor ← cursor + one; rowAddr ← rowAddr + stride]

private def continueSparseMask : Code Basis.standard 21 :=
  .branch (.lt cursor dictLen) (nextColexCode.rename sparseColexBank) (.op (.copy size size))

private def sparseMaskStep : Code Basis.standard 21 :=
  .seq writeSparseRow (.seq advanceSparseRow continueSparseMask)

private def sparseMaskInit : Code Basis.standard 21 :=
  ram[size ← #0; cursor ← #0; one ← #1; rowAddr ← dictBase; *scratch ← ambient]

/-- Generate the size-then-colex dictionary of masks with the UnionRankGrid sparse layout.
Registers 0 and 2 hold the scratch base and ambient size. Registers 10–12 hold the dictionary
base, stride `cap + 1` and length `maskLength N cap`. -/
def sparseMaskRowsCode : Code Basis.standard 21 :=
  .seq sparseMaskInit (.loop (.lt cursor dictLen) sparseMaskStep)

/-- Dictionary output words, including one length word in each row. -/
def sparseMaskRowsSpace (N cap : ℕ) : ℕ := maskLength N cap * (cap + 1)

/-- Enumeration scratch words, including the sentinel and the successor's spare cell. -/
def sparseMaskRowsScratch (N cap : ℕ) : ℕ := min N cap + 2

/-- Instruction allowance for emitting every row and advancing the colex position array. -/
def sparseMaskRowsTime (N cap : ℕ) : ℕ := (23 * min N cap + 27) * maskLength N cap + 7

private def SparseRowAt {N : ℕ} (base : ℕ) (s : Finset (Fin N)) (mem : ℕ → ℕ) : Prop :=
  mem base = s.card ∧ ∀ j < s.card, mem (base + (j + 1)) = sortedMaskArray s j

private theorem sparseRowAt_frame {N base : ℕ} {s : Finset (Fin N)} {mem mem' : ℕ → ℕ}
    (h : SparseRowAt base s mem) (hf : ∀ j < s.card + 1, mem' (base + j) = mem (base + j)) :
    SparseRowAt base s mem' := by
  have h0 := hf 0 (Nat.succ_pos _)
  rw [Nat.add_zero] at h0
  exact ⟨h0.trans h.1, fun j hj => (hf (j + 1) (Nat.succ_lt_succ hj)).trans (h.2 j hj)⟩

private theorem mask_card_le_min {N cap : ℕ} (S : MaskCoordinate (Fin N) 1 cap) :
    S.val.card ≤ min N cap :=
  le_min (by simpa using Finset.card_le_univ S.val) (by simpa only [one_mul] using S.property)

private theorem advanceSparseRow_execWithin {W i address width : ℕ} (x : Data 21)
    (hI : x.regs cursor = i) (hAddr : x.regs rowAddr = address)
    (hOne : x.regs one = 1) (hStride : x.regs stride = width)
    (hNext : Fits W (i + 1)) (hEnd : Fits W (address + width)) :
    ∃ y, ExecWithin W advanceSparseRow x y 2 ∧ y.regs cursor = i + 1 ∧
      y.regs rowAddr = address + width ∧ y.mem = x.mem := by
  apply WP.exists_execWithin
  unfold advanceSparseRow
  wram_exec [hI, hAddr, hOne, hStride, hNext, hEnd]
  wram_simp

private theorem sparseMaskDictionary_at_rank {N cap : ℕ} (S : MaskCoordinate (Fin N) 1 cap)
    (i : Fin (maskLength N cap)) (h : (maskCoord N 1 cap S).val = i.val) :
    sparseMaskDictionary N cap i = S.val := by
  have hi : Fin.cast (by rw [one_mul]) i = maskCoord N 1 cap S := Fin.ext h.symm
  change ((maskCoord N 1 cap).symm (Fin.cast (by rw [one_mul]) i)).val = _
  rw [hi, Equiv.symm_apply_apply]

private theorem sparse_row_address_lt {out i off A d : ℕ} (hi : i < A) (hoff : off < d) :
    out + i * d + off < out + A * d := by
  calc
    _ < out + i * d + d := Nat.add_lt_add_left hoff _
    _ = out + (i + 1) * d := by rw [Nat.succ_mul, Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)) _

private theorem writeSparseHeader_execBounded {W L : ℕ} (x : Data 21)
    (hOne : x.regs one = 1) (hAddr : Fits W (x.regs rowAddr + 1)) (hBelow : x.regs rowAddr < L) :
    ∃ y, ExecBounded W L writeSparseHeader x y 2 ∧
      y.regs payloadAddr = x.regs rowAddr + 1 ∧
      y.mem = (x.write (x.regs rowAddr) (x.regs size)).mem := by
  unfold writeSparseHeader
  refine ⟨?next, ?execute, ?post⟩
  case execute =>
    refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
        (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_))).mono (by decide)
    all_goals try first
      | (wram_exec [hOne, hAddr, hBelow]; rfl)
      | exact True.intro
      | (simp only [Op.BoundedAccess]; assumption)
  case post => wram_simp [Data.write_mem]

private theorem writeSparseRow_execBounded {W L N cap : ℕ} (x : Data 21) (S : MaskCoordinate (Fin N) 1 cap)
    (hOneFit : Fits W 1) (hOne : x.regs one = 1)
    (hSrcFit : Fits W (x.regs scratch + x.regs size))
    (hRowFit : Fits W (x.regs rowAddr + (x.regs size + 1)))
    (hSep : DisjointWords (x.regs rowAddr) (x.regs size + 1) (x.regs scratch) (x.regs size))
    (hArray : MaskInArray (x.regs scratch) (x.regs size) x.mem S)
    (hSrcBelow : x.regs scratch + x.regs size ≤ L)
    (hRowBelow : x.regs rowAddr + (x.regs size + 1) ≤ L) :
    ∃ y, ExecBounded W L writeSparseRow x y (7 * x.regs size + 6) ∧
      SparseRowAt (x.regs rowAddr) S.val y.mem ∧
      FrameWords x y (x.regs rowAddr) (x.regs size + 1) := by
  have hPayloadFit : Fits W (x.regs rowAddr + 1) := hRowFit.of_le (by omega)
  obtain ⟨u, hu, huDst, huMem⟩ := writeSparseHeader_execBounded (L := L) x hOne hPayloadFit (by omega)
  have huSrc : u.regs scratch = x.regs scratch := hu.regs_eq (by decide)
  have huLen : u.regs size = x.regs size := hu.regs_eq (by decide)
  have hDstEnd : x.regs rowAddr + 1 + x.regs size = x.regs rowAddr + (x.regs size + 1) := by omega
  have hCopySep : x.regs scratch + x.regs size ≤ x.regs rowAddr + 1 ∨
      x.regs rowAddr + 1 + x.regs size ≤ x.regs scratch ∨ x.regs scratch = x.regs rowAddr + 1 := by
    rcases hSep with h | h
    · exact Or.inr (Or.inl (hDstEnd.symm ▸ h))
    · exact Or.inl (h.trans (Nat.le_succ _))
  obtain ⟨y, he, ⟨hyMem, _, _, _⟩, _⟩ :=
    TreeMain.execBounded_rename_post (show sparseCopyBank.Injective by decide)
      (ArrayCopy.exec_of_separated_or_eq_bounded (u.comap sparseCopyBank) hOneFit
        (by change Fits W (u.regs scratch + u.regs size); rwa [huSrc, huLen])
        (by change Fits W (u.regs payloadAddr + u.regs size); rwa [huDst, huLen, hDstEnd])
        (by change u.regs scratch + u.regs size ≤ u.regs payloadAddr ∨
              u.regs payloadAddr + u.regs size ≤ u.regs scratch ∨ u.regs scratch = u.regs payloadAddr
            rwa [huSrc, huLen, huDst])
        (by change u.regs scratch + u.regs size ≤ L; rwa [huSrc, huLen])
        (by change u.regs payloadAddr + u.regs size ≤ L; rwa [huDst, huLen, hDstEnd]))
  change y.mem = ArrayCopy.copyPrefix u.mem (u.regs scratch) (u.regs payloadAddr) (u.regs size) at hyMem
  change ExecBounded W L (ArrayCopy.program.rename sparseCopyBank) u y (7 * u.regs size + 4) at he
  rw [huSrc, huLen, huDst] at hyMem
  rw [huLen] at he
  refine ⟨y, (hu.seq he).mono (by omega), ⟨?_, ?_⟩, ?_⟩
  · rw [hyMem, ArrayCopy.copyPrefix_outside (by omega), huMem, Data.write_mem_self, hArray.1]
  · intro j hj
    have hj' : j < x.regs size := hArray.1.symm ▸ hj
    have hSub : x.regs rowAddr + (j + 1) = x.regs rowAddr + 1 + j := by omega
    have hOutside := outside_words_of_disjoint hSep hj'
    unfold OutsideWords at hOutside
    rw [hSub, hyMem, ArrayCopy.copyPrefix_read hj', huMem, Data.write_mem_of_ne (by omega)]
    exact hArray.2 j hj'.le
  · intro a ha
    unfold OutsideWords at ha
    rw [hyMem, ArrayCopy.copyPrefix_outside (by omega), huMem, Data.write_mem_of_ne (by omega)]

private theorem continueSparseMask_execBounded {W L N cap i base : ℕ}
    (x : Data 21) (S : MaskCoordinate (Fin N) 1 cap)
    (hOne : Fits W 1) (hN : Fits W N)
    (hScratch : x.regs scratch = base) (hAmbient : x.regs ambient = N)
    (hFit : Fits W (base + sparseMaskRowsScratch N cap))
    (hArray : MaskInArray base (x.regs size) x.mem S)
    (hCursor : x.regs cursor = i) (hLength : x.regs dictLen = maskLength N cap)
    (hRank : (maskCoord N 1 cap S).val + 1 = i)
    (hBelow : base + sparseMaskRowsScratch N cap ≤ L) :
    ∃ y, ExecBounded W L continueSparseMask x y (16 * min N cap + 17) ∧
      (i < maskLength N cap → ∃ T : MaskCoordinate (Fin N) 1 cap,
        (maskCoord N 1 cap T).val = i ∧ MaskInArray base (y.regs size) y.mem T) ∧
      FrameWords x y base (sparseMaskRowsScratch N cap) := by
  by_cases hGo : i < maskLength N cap
  · have hCond : (Cond.lt cursor dictLen).Holds x := by
      change x.regs cursor < x.regs dictLen
      rwa [hCursor, hLength]
    have hSize : x.regs size ≤ min N cap := hArray.1.trans_le (mask_card_le_min S)
    have hNext : (maskCoord N 1 cap S).val + 1 < maskLength N (1 * cap) := by
      rw [hRank]
      simpa only [one_mul] using hGo
    obtain ⟨y, he, ⟨T, hT, hTArray, hFrame⟩, _⟩ :=
      TreeMain.execBounded_rename_post (show sparseColexBank.Injective from Fin.castLE_injective _)
        (x := x) (Q := fun y => ∃ T : MaskCoordinate (Fin N) 1 cap,
          (maskCoord N 1 cap T).val = i ∧ MaskInArray base (y.regs 1) y.mem T ∧
          ∀ a, ¬ (base ≤ a ∧ a ≤ base + x.regs size + 1) → y.mem a = x.mem a) (by
        obtain ⟨z, T, hz, hT, hz0, _, hArrayT, hFrame⟩ :=
          nextColexCode_execBounded_mask (x.comap sparseColexBank) S hOne
            (by change Fits W (x.regs scratch + x.regs size + 1)
                rw [hScratch]; exact hFit.of_le (by unfold sparseMaskRowsScratch; omega))
            hN hAmbient (by change MaskInArray (x.regs scratch) (x.regs size) x.mem S; rwa [hScratch])
            hNext (by change x.regs scratch + x.regs size + 1 < L
                      rw [hScratch]; unfold sparseMaskRowsScratch at hBelow; omega)
        have hz0' : z.regs 0 = base := hz0.trans hScratch
        rw [hz0'] at hArrayT
        exact ⟨z, hz, T, hT.trans hRank, hArrayT, fun a ha => hFrame a (by
          change ¬ (x.regs scratch ≤ a ∧ a ≤ x.regs scratch + x.regs size + 1)
          rwa [hScratch])⟩)
    change ExecBounded W L (nextColexCode.rename sparseColexBank) x y (16 * x.regs size + 15) at he
    change MaskInArray base (y.regs size) y.mem T at hTArray
    change ∀ a, ¬ (base ≤ a ∧ a ≤ base + x.regs size + 1) → y.mem a = x.mem a at hFrame
    have hTime := Nat.mul_le_mul_left 16 hSize
    refine ⟨y, (he.branch_pos hCond).mono (by omega), fun _ => ⟨T, hT, hTArray⟩, ?_⟩
    intro a ha
    apply hFrame
    unfold OutsideWords sparseMaskRowsScratch at ha
    omega
  · have hCond : ¬ (Cond.lt cursor dictLen).Holds x := by rwa [Cond.holds_lt, hCursor, hLength]
    refine ⟨x.set size (x.regs size), (ExecBounded.branch_neg hCond ExecBounded.copy).mono ?_,
      fun h => (hGo h).elim, fun _ _ => rfl⟩
    omega

private theorem sparseMaskInit_execBounded {W L : ℕ} (x : Data 21) (hOne : Fits W 1)
    (hBelow : x.regs scratch < L) :
    ∃ y, ExecBounded W L sparseMaskInit x y 5 ∧ y.regs size = 0 ∧ y.regs cursor = 0 ∧
      y.regs one = 1 ∧ y.regs rowAddr = x.regs dictBase ∧
      y.mem = (x.write (x.regs scratch) (x.regs ambient)).mem := by
  unfold sparseMaskInit
  refine ⟨?next, ?execute, ?post⟩
  case execute =>
    refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step2)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step3)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step4)
        (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_)))))).mono (by decide)
    all_goals try first
      | (wram_exec [hOne, hBelow]; rfl)
      | exact True.intro
      | (simp only [Op.BoundedAccess]; assumption)
  case post => wram_simp [Data.write_mem]

/-- Generate the sparse dictionary with all accesses below the supplied frontier. -/
theorem sparseMaskRowsCode_execBounded {W L N cap scratchBase out : ℕ}
    (x : Data 21)
    (hScratch : x.regs 0 = scratchBase) (hN : x.regs 2 = N) (hOut : x.regs 10 = out)
    (hStride : x.regs 11 = cap + 1) (hLength : x.regs 12 = maskLength N cap)
    (hNFit : Fits W N) (hScratchFit : Fits W (scratchBase + sparseMaskRowsScratch N cap))
    (hOutFit : Fits W (out + sparseMaskRowsSpace N cap))
    (hSep : DisjointWords out (sparseMaskRowsSpace N cap) scratchBase (sparseMaskRowsScratch N cap))
    (hScratchBelow : scratchBase + sparseMaskRowsScratch N cap ≤ L)
    (hOutBelow : out + sparseMaskRowsSpace N cap ≤ L) :
    ∃ y, ExecBounded W L sparseMaskRowsCode x y (sparseMaskRowsTime N cap) ∧
      SparseDictionaryAt cap out (sparseMaskDictionary N cap) y.mem ∧
      (∀ a, OutsideWords scratchBase (sparseMaskRowsScratch N cap) a →
        OutsideWords out (sparseMaskRowsSpace N cap) a → y.mem a = x.mem a) ∧
      y.regs 0 = scratchBase ∧ y.regs 2 = N ∧ y.regs 10 = out ∧
        y.regs 11 = cap + 1 ∧ y.regs 12 = maskLength N cap := by
  let A := maskLength N cap
  let d := cap + 1
  let k := min N cap
  let sLen := sparseMaskRowsScratch N cap
  let oLen := sparseMaskRowsSpace N cap
  have hOneFit : Fits W 1 := hScratchFit.of_le (by dsimp [sLen, sparseMaskRowsScratch]; omega)
  let D := sparseMaskDictionary N cap
  let P (i : ℕ) (s : Data 21) :=
    s.regs scratch = scratchBase ∧ s.regs ambient = N ∧ s.regs stride = d ∧
    s.regs dictLen = A ∧ s.regs one = 1 ∧ s.regs rowAddr = out + i * d ∧
    (i < A → ∃ S : MaskCoordinate (Fin N) 1 cap,
      (maskCoord N 1 cap S).val = i ∧ MaskInArray scratchBase (s.regs size) s.mem S) ∧
    (∀ j : Fin A, j.val < i → SparseRowAt (out + j.val * d) (D j) s.mem) ∧
    ∀ a, OutsideWords scratchBase sLen a → OutsideWords out oLen a → s.mem a = x.mem a
  obtain ⟨u, hu, huSize, huCursor, huOne, huRow, huMem⟩ := sparseMaskInit_execBounded (W := W) (L := L) x hOneFit
    (by rw [hScratch]; unfold sparseMaskRowsScratch at hScratchBelow; omega)
  rw [hScratch, hN] at huMem
  have hStart : P (u.regs cursor) u := by
    refine ⟨(hu.regs_eq (by decide)).trans hScratch, (hu.regs_eq (by decide)).trans hN,
      (hu.regs_eq (by decide)).trans hStride, (hu.regs_eq (by decide)).trans hLength, huOne,
      ?_, ?_, ?_, ?_⟩
    · rw [huRow, hOut, huCursor, Nat.zero_mul, Nat.add_zero]
    · intro _
      have hSentinel : u.mem scratchBase = N := by rw [huMem, Data.write_mem_self]
      exact ⟨⟨∅, by simp⟩, maskCoord_empty.trans huCursor.symm,
        by rw [huSize]; exact emptyMaskInArray hSentinel⟩
    · intro j hj
      rw [huCursor] at hj
      exact (Nat.not_lt_zero _ hj).elim
    · intro addr ha _
      rw [huMem]
      have h := frame_words_of_write (x := x) (base := scratchBase) (off := 0) (val := N)
        (len := sLen) (show 0 < sLen from Nat.zero_lt_succ _)
      simpa only [Nat.add_zero] using h addr ha
  obtain ⟨y, he, hy, _⟩ := TreeMain.execBounded_loop_count (W := W) (L := L) (index := cursor) (limit := dictLen)
    (body := sparseMaskStep) (N := A) (T := 23 * k + 25) P (fun _ hs => hs.2.2.2.1) (by
      intro s hs hi
      obtain ⟨hS, hAmbient, hD, hA, hOne, hRow, hMask, hPrefix, hFrame⟩ := hs
      let i := s.regs cursor
      let row := out + i * d
      obtain ⟨S, hRank, hArray⟩ := hMask hi
      have hSize : s.regs size ≤ k := hArray.1.trans_le (mask_card_le_min S)
      have hWidth : s.regs size + 1 ≤ d := Nat.succ_le_succ (hSize.trans (min_le_right ..))
      have hRowStart : out ≤ row := Nat.le_add_right ..
      have hRowEnd : row + d ≤ out + oLen := by
        change out + i * d + d ≤ out + A * d
        rw [Nat.add_assoc, ← Nat.succ_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)) _
      have hActualEnd : row + (s.regs size + 1) ≤ out + oLen :=
        (Nat.add_le_add_left hWidth _).trans hRowEnd
      have hScratchEnd : scratchBase + s.regs size ≤ scratchBase + sLen :=
        Nat.add_le_add_left (hSize.trans (Nat.le_add_right k 2)) _
      have hLocalSep : DisjointWords (s.regs rowAddr) (s.regs size + 1) (s.regs scratch) (s.regs size) := by
        rw [hRow, hS]
        rcases hSep with h | h
        · exact Or.inl (hActualEnd.trans h)
        · exact Or.inr (hScratchEnd.trans (h.trans hRowStart))
      obtain ⟨r, hr, hrData, hrFrame⟩ := writeSparseRow_execBounded (L := L) s S hOneFit hOne
        (by rw [hS]; exact hScratchFit.of_le hScratchEnd)
        (by rw [hRow]; exact hOutFit.of_le hActualEnd)
        hLocalSep (by rwa [hS]) (by rw [hS]; exact hScratchEnd.trans hScratchBelow)
        (by rw [hRow]; exact hActualEnd.trans hOutBelow)
      rw [hRow] at hrData hrFrame
      have hiFit : Fits W (i + 1) := hOutFit.of_le
        ((Nat.succ_le_of_lt hi).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos cap)).trans
          (Nat.le_add_left ..)))
      obtain ⟨v, hv, hvCursor, hvRow, hvMem⟩ := advanceSparseRow_execWithin r
        (hr.regs_eq (by decide)) ((hr.regs_eq (by decide)).trans hRow)
        ((hr.regs_eq (by decide)).trans hOne) ((hr.regs_eq (by decide)).trans hD)
        hiFit (hOutFit.of_le hRowEnd)
      have hvBounded : ExecBounded W L advanceSparseRow r v 2 :=
        ExecBounded.of_execWithin_regOnly (by decide) hv
      have hvFrameRow : FrameWords s v row (s.regs size + 1) :=
        fun addr ha => (congrFun hvMem addr).trans (hrFrame addr ha)
      have hvFrameOut : FrameWords s v out oLen :=
        frame_words_of_subrange hvFrameRow hRowStart hActualEnd
      have hvSize : v.regs size = s.regs size := (hr.seq hvBounded).regs_eq (by decide)
      have hvArray : MaskInArray scratchBase (v.regs size) v.mem S := by
        refine ⟨hvSize.trans hArray.1, fun j hj => ?_⟩
        have hj' : j ≤ s.regs size := hvSize ▸ hj
        have hjLt : j < sLen := (hj'.trans hSize).trans_lt (Nat.lt_add_of_pos_right (by decide))
        exact (hvFrameOut _ (outside_words_of_disjoint hSep hjLt)).trans (hArray.2 j hj')
      obtain ⟨t, ht, htMask, htFrame⟩ := continueSparseMask_execBounded v S hOneFit hNFit
        (((hr.seq hvBounded).regs_eq (by decide)).trans hS)
        (((hr.seq hvBounded).regs_eq (by decide)).trans hAmbient)
        hScratchFit hvArray hvCursor (((hr.seq hvBounded).regs_eq (by decide)).trans hA) (by rw [hRank]) hScratchBelow
      have htRow : t.regs rowAddr = out + (i + 1) * d := by
        rw [ht.regs_eq (by decide), hvRow, Nat.succ_mul, Nat.add_assoc]
      have hTime := Nat.mul_le_mul_left 7 hSize
      have hExec : ExecBounded W L sparseMaskStep s t (23 * k + 25) := by
        apply (hr.seq (hvBounded.seq ht)).mono
        change 7 * s.regs size + 6 + (2 + (16 * k + 17)) ≤ 23 * k + 25
        omega
      refine ⟨t, hExec, ⟨(hExec.regs_eq (by decide)).trans hS, (hExec.regs_eq (by decide)).trans hAmbient,
        (hExec.regs_eq (by decide)).trans hD, (hExec.regs_eq (by decide)).trans hA,
        (hExec.regs_eq (by decide)).trans hOne, htRow, htMask, ?_, ?_⟩,
        (ht.regs_eq (by decide)).trans hvCursor⟩
      · intro j hj
        have hjCard := sparseMaskDictionary_card_le N cap j
        apply sparseRowAt_frame (mem := v.mem)
        · by_cases hEq : j.val = i
          · have hDict := sparseMaskDictionary_at_rank S j (hRank.trans hEq.symm)
            rw [show D j = S.val from hDict, hEq, hvMem]
            exact hrData
          · apply sparseRowAt_frame (hPrefix j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hEq))
            intro off hOff
            apply hvFrameRow
            exact Or.inl (sparse_row_address_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hEq)
              (hOff.trans_le (Nat.succ_le_succ hjCard)))
        · intro off hOff
          have hJoff : j.val * d + off < oLen := by
            have hRaw := sparse_row_address_lt (out := 0) (d := d) j.isLt
              (hOff.trans_le (Nat.succ_le_succ hjCard))
            simp only [Nat.zero_add] at hRaw
            exact hRaw
          rw [Nat.add_assoc]
          exact htFrame _ (outside_words_of_disjoint hSep.symm hJoff)
      · intro addr hOutS hOutO
        exact (htFrame addr hOutS).trans ((hvFrameOut addr hOutO).trans (hFrame addr hOutS hOutO)))
    (by rw [huCursor]; exact Nat.zero_le _) hStart
  have hExec : ExecBounded W L sparseMaskRowsCode x y (sparseMaskRowsTime N cap) := by
    apply (hu.seq he).mono
    rw [huCursor, Nat.sub_zero]
    change 5 + (A * (23 * k + 25 + 2) + 2) ≤ (23 * k + 27) * A + 7
    rw [Nat.mul_comm A, show 23 * k + 25 + 2 = 23 * k + 27 by rfl]
    omega
  obtain ⟨_, _, _, _, _, _, _, hPrefix, hFrame⟩ := hy
  refine ⟨y, hExec, ?_, hFrame, (hExec.regs_eq (by decide)).trans hScratch,
    (hExec.regs_eq (by decide)).trans hN, (hExec.regs_eq (by decide)).trans hOut,
    (hExec.regs_eq (by decide)).trans hStride, (hExec.regs_eq (by decide)).trans hLength⟩
  intro i
  exact ⟨sparseMaskDictionary_card_le N cap i, hPrefix i i.isLt⟩

/-- Write the `SparseDictionaryAt` input for union-rank generation. The init and successor
share one scratch array. Both regions may be placed at any disjoint fitted addresses. -/
theorem sparseMaskRowsCode_execWithin {W N cap scratchBase out : ℕ} (x : Data 21)
    (hScratch : x.regs 0 = scratchBase) (hN : x.regs 2 = N) (hOut : x.regs 10 = out)
    (hStride : x.regs 11 = cap + 1) (hLength : x.regs 12 = maskLength N cap)
    (hNFit : Fits W N) (hScratchFit : Fits W (scratchBase + sparseMaskRowsScratch N cap))
    (hOutFit : Fits W (out + sparseMaskRowsSpace N cap))
    (hSep : DisjointWords out (sparseMaskRowsSpace N cap) scratchBase (sparseMaskRowsScratch N cap)) :
    ∃ y, ExecWithin W sparseMaskRowsCode x y (sparseMaskRowsTime N cap) ∧
      SparseDictionaryAt cap out (sparseMaskDictionary N cap) y.mem ∧
      (∀ a, OutsideWords scratchBase (sparseMaskRowsScratch N cap) a →
        OutsideWords out (sparseMaskRowsSpace N cap) a → y.mem a = x.mem a) ∧
      y.regs 0 = scratchBase ∧ y.regs 2 = N ∧ y.regs 10 = out ∧
        y.regs 11 = cap + 1 ∧ y.regs 12 = maskLength N cap := by
  obtain ⟨y, hy, hPost⟩ := sparseMaskRowsCode_execBounded x hScratch hN hOut hStride hLength
    hNFit hScratchFit hOutFit hSep hScratchFit.le hOutFit.le
  exact ⟨y, hy.toExecWithin, hPost⟩

end DesignPIR.Lib.SummariesAlt
