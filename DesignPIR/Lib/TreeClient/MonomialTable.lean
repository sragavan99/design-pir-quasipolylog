import DesignPIR.Lib.TreeClient.Monomial
import CslibFrontier.Computability.WordRAM.Call

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM Finset

/-- All capped squarefree monomials in the dictionary's size-then-colex order. -/
noncomputable def monomialTable {N : ℕ} (e cap : ℕ) (target : Bits N) :
    Bits (maskLength N (e * cap)) :=
  fun i => cubeMono ((maskCoord N e cap).symm i).val target

@[simp]
theorem monomialTable_maskCoord {N e cap : ℕ} (target : Bits N)
    (s : MaskCoordinate (Fin N) e cap) :
    monomialTable e cap target (maskCoord N e cap s) = cubeMono s.val target := by
  simp [monomialTable]

/-- A word address is outside a contiguous interval. -/
def Outside (base length addr : ℕ) : Prop := addr < base ∨ base + length ≤ addr

private def monomialBank : Fin 8 → Fin 17 := ![0, 1, 2, 8, 10, 11, 12, 13]
private def successorBank : Fin 10 → Fin 17 := ![0, 1, 3, 10, 11, 12, 13, 14, 15, 16]

private theorem monomialBank_injective : Function.Injective monomialBank := by decide
private theorem successorBank_injective : Function.Injective successorBank := by decide

private def storeMonomialCode : Code Basis.standard 17 :=
  .seq (.op (.bin .add 9 4 6)) <|
    .seq (.op (.store 9 8)) <|
    .op (.bin .add 6 6 7)

private def advanceMonomialCode : Code Basis.standard 17 :=
  .branch (.lt 6 5) (nextColexCode.rename successorBank) (.op (.copy 8 8))

private def monomialTableBody : Code Basis.standard 17 :=
  .seq (monomialCode.rename monomialBank) <|
    .seq storeMonomialCode advanceMonomialCode

private def monomialTableLoop : Code Basis.standard 17 :=
  .loop (.lt 6 5) monomialTableBody

/-- Hold monomial coefficients as one bit per word. Registers 0, 2, 3, 4 and 5 are the scratch
base, target base, target length, destination base and dictionary length. The scratch interval
needs at most `min N (e * cap) + 2` words, including a sentinel and one spare word. -/
def monomialTableCode : Code Basis.standard 17 :=
  .seq (.op (.const 1 0)) <|
    .seq (.op (.const 6 0)) <|
    .seq (.op (.const 7 1)) <|
    .seq (.op (.store 0 3)) monomialTableLoop

private theorem storeMonomialCode_execWithin {w : ℕ} (x : Data 17) (hOne : x.regs 7 = 1)
    (hAddr : Fits w (x.regs 4 + x.regs 6)) (hNext : Fits w (x.regs 6 + 1)) :
    ∃ y, ExecWithin w storeMonomialCode x y 3 ∧ y.regs 6 = x.regs 6 + 1 ∧
      y.mem = Function.update x.mem (x.regs 4 + x.regs 6) (x.regs 8) ∧
      ∀ r, r ≠ 6 → r ≠ 9 → y.regs r = x.regs r := by
  apply WP.exists_execWithin
  unfold storeMonomialCode
  wram_exec [hOne, hAddr, hNext]
  wram_simp
  intro r h6 h9
  wram_simp [h6, h9]

private theorem advanceMonomialCode_execWithin {N e cap w : ℕ} (x : Data 17)
    (S : MaskCoordinate (Fin N) e cap)
    (hOne : Fits w 1) (ha : Fits w (x.regs 0 + x.regs 1 + 1)) (hn : Fits w N)
    (hDim : x.regs 3 = N) (hArray : MaskInArray (x.regs 0) (x.regs 1) x.mem S)
    (hLength : x.regs 5 = maskLength N (e * cap))
    (hRank : (maskCoord N e cap S).val + 1 = x.regs 6) :
    ∃ y, ExecWithin w advanceMonomialCode x y (16 * x.regs 1 + 17) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = N ∧
      y.regs 4 = x.regs 4 ∧ y.regs 5 = x.regs 5 ∧ y.regs 6 = x.regs 6 ∧ y.regs 7 = x.regs 7 ∧
      (y.regs 6 < y.regs 5 → ∃ T : MaskCoordinate (Fin N) e cap,
        (maskCoord N e cap T).val = y.regs 6 ∧ MaskInArray (y.regs 0) (y.regs 1) y.mem T) ∧
      ∀ addr, Outside (x.regs 0) (x.regs 1 + 2) addr → y.mem addr = x.mem addr := by
  by_cases hGo : (Cond.lt 6 5).Holds x
  · have hiNext : (maskCoord N e cap S).val + 1 < maskLength N (e * cap) := by
      simpa only [Cond.holds_lt, hRank, ← hLength] using hGo
    obtain ⟨z, hz, hT, hFrame⟩ := ExecWithin.rename_post successorBank_injective
      (x := x) (Q := fun z => ∃ T : MaskCoordinate (Fin N) e cap,
        (maskCoord N e cap T).val = (maskCoord N e cap S).val + 1 ∧
        z.regs 0 = x.regs 0 ∧ z.regs 2 = N ∧ MaskInArray (z.regs 0) (z.regs 1) z.mem T ∧
        ∀ addr, ¬ (x.regs 0 ≤ addr ∧ addr ≤ x.regs 0 + x.regs 1 + 1) → z.mem addr = x.mem addr)
      (by
        obtain ⟨z, T, hz, hRank', h0, h2, hEnc, hFrame'⟩ :=
          nextColexCode_exec_mask (x.comap successorBank) S hOne ha hn hDim hArray hiNext
        exact ⟨z, hz, T, hRank', h0, h2, hEnc, hFrame'⟩)
    change ExecWithin w (nextColexCode.rename successorBank) x z (16 * x.regs 1 + 15) at hz
    obtain ⟨T, hRank', h0, h3, hEnc, hMem⟩ := hT
    have h2 := hFrame 2 (by decide)
    have h4 := hFrame 4 (by decide)
    have h5 := hFrame 5 (by decide)
    have h6 := hFrame 6 (by decide)
    have h7 := hFrame 7 (by decide)
    refine ⟨z, (hz.branch_pos hGo).mono (by omega), h0, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
    · intro _
      exact ⟨T, hRank'.trans (hRank.trans h6.symm), hEnc⟩
    · intro addr hAddr
      apply hMem
      unfold Outside at hAddr
      omega
  · have hStop : ¬x.regs 6 < x.regs 5 := hGo
    apply WP.exists_execWithin
    unfold advanceMonomialCode
    wram_exec [hStop]
    wram_simp [hDim]
    exact ⟨fun h => (hStop h).elim, fun _ _ => trivial⟩

private def TableInvariant {N : ℕ} (e cap : ℕ) (target : Bits N) (x : Data 17)
    (i : ℕ) (y : Data 17) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = N ∧ y.regs 4 = x.regs 4 ∧
  y.regs 5 = maskLength N (e * cap) ∧ y.regs 6 = i ∧ y.regs 7 = 1 ∧
  (i < maskLength N (e * cap) → ∃ S : MaskCoordinate (Fin N) e cap,
    (maskCoord N e cap S).val = i ∧ MaskInArray (y.regs 0) (y.regs 1) y.mem S) ∧
  (∀ j : Fin (maskLength N (e * cap)), j.val < i →
    y.mem (x.regs 4 + j.val) = (monomialTable e cap target j).val) ∧
  (∀ addr, Outside (x.regs 0) (min N (e * cap) + 2) addr → Outside (x.regs 4) i addr →
    y.mem addr = x.mem addr)

private theorem monomialTableLoop_execWithin {N e cap w : ℕ} (target : Bits N) (x : Data 17)
    (hOne : Fits w 1) (hN : Fits w N) (ha : Fits w (x.regs 0 + min N (e * cap) + 2))
    (hout : Fits w (x.regs 4 + maskLength N (e * cap)))
    (hTargetFirst : x.regs 2 + N ≤ x.regs 0)
    (hScratchFirst : x.regs 0 + min N (e * cap) + 2 ≤ x.regs 4)
    (hTarget : BitsAt (x.regs 2) x.mem target) {z : Data 17}
    (hInit : TableInvariant e cap target x 0 z) :
    ∃ y, ExecWithin w monomialTableLoop z y
        ((24 * min N (e * cap) + 27) * maskLength N (e * cap) + 2) ∧
      TableInvariant e cap target x (maskLength N (e * cap)) y := by
  have hZero := hInit.2.2.2.2.2.1
  obtain ⟨y, hLoop, hPost, _⟩ := ExecWithin.loop_count (body := monomialTableBody)
    (index := 6) (limit := 5) (T := 24 * min N (e * cap) + 25)
    (TableInvariant e cap target x) (fun _ h => h.2.2.2.2.1) (by
    intro s hInv hi
    rcases hInv with ⟨h0, h2, h3, h4, h5, _, h7, hMask, hPrefix, hMem⟩
    obtain ⟨S, hRank, hArray⟩ := hMask hi
    have hSize := hArray.1
    have hCard : S.val.card ≤ min N (e * cap) := by
      apply le_min _ S.property
      simpa using Finset.card_le_univ S.val
    have hScratchFits : Fits w (s.regs 0 + S.val.card) := ha.of_le (by omega)
    have hTargetFits : Fits w (s.regs 2 + N) := ha.of_le (by omega)
    have hTarget' : BitsAt (s.regs 2) s.mem target := by
      intro j
      rw [h2, hMem _ (Or.inl (by have := j.isLt; omega)) (Or.inl (by have := j.isLt; omega))]
      exact hTarget j
    obtain ⟨u, hu, hMon, hFR⟩ := ExecWithin.rename_post monomialBank_injective
      (x := s) (Q := fun u => u.regs 0 = s.regs 0 ∧ u.regs 1 = s.regs 1 ∧
        u.regs 2 = s.regs 2 ∧ u.regs 3 = (cubeMono S.val target).val ∧ u.mem = s.mem)
      (monomialCode_execWithin S.val target (s.comap monomialBank) hOne hScratchFits hTargetFits
        hSize (fun j hj => hArray.2 j (by omega)) hTarget')
    obtain ⟨hu0, hu1, hu2, hu8, huMem⟩ := hMon
    have hu3 := hFR 3 (by decide)
    have hu4 := hFR 4 (by decide)
    have hu5 := hFR 5 (by decide)
    have hu6 := hFR 6 (by decide)
    have hu7 := hFR 7 (by decide)
    change u.regs 0 = s.regs 0 at hu0
    change u.regs 1 = s.regs 1 at hu1
    change u.regs 2 = s.regs 2 at hu2
    change u.regs 8 = (cubeMono S.val target).val at hu8
    change u.mem = s.mem at huMem
    have hAddrFits : Fits w (u.regs 4 + u.regs 6) := hout.of_le (by omega)
    have hIncFits : Fits w (u.regs 6 + 1) := hout.of_le (by omega)
    obtain ⟨v, hv, hv6, hvMem, hvFrame⟩ :=
      storeMonomialCode_execWithin u (hu7.trans h7) hAddrFits hIncFits
    have hv0 := (hvFrame 0 (by decide) (by decide)).trans (hu0.trans h0)
    have hv1 := (hvFrame 1 (by decide) (by decide)).trans hu1
    have hv2 := (hvFrame 2 (by decide) (by decide)).trans (hu2.trans h2)
    have hv3 := (hvFrame 3 (by decide) (by decide)).trans (hu3.trans h3)
    have hv4 := (hvFrame 4 (by decide) (by decide)).trans (hu4.trans h4)
    have hv5 := (hvFrame 5 (by decide) (by decide)).trans (hu5.trans h5)
    have hv7 := (hvFrame 7 (by decide) (by decide)).trans (hu7.trans h7)
    rw [hu6] at hv6
    rw [huMem, hu4, h4, hu6, hu8] at hvMem
    have hvArray : MaskInArray (v.regs 0) (v.regs 1) v.mem S := by
      refine ⟨hv1.trans hSize, ?_⟩
      intro i hi'
      rw [hv0, hvMem, Function.update_of_ne (by omega), ← h0]
      exact hArray.2 i (by omega)
    obtain ⟨v', hv', hv'0, hv'2, hv'3, hv'4, hv'5, hv'6, hv'7, hvMask, hv'Mem⟩ :=
      advanceMonomialCode_execWithin v S hOne (ha.of_le (by omega)) hN hv3 hvArray hv5 (by omega)
    refine ⟨v', (hu.seq (hv.seq hv')).mono (by omega), ?_, hv'6.trans hv6⟩
    refine ⟨hv'0.trans hv0, hv'2.trans hv2, hv'3, hv'4.trans hv4, hv'5.trans hv5,
      hv'6.trans hv6, hv'7.trans hv7, ?_, ?_, ?_⟩
    · intro hi'
      have hEntry : v'.regs 6 < v'.regs 5 := by rw [hv'6, hv6, hv'5, hv5]; exact hi'
      obtain ⟨T, hT, hA⟩ := hvMask hEntry
      exact ⟨T, hT.trans (hv'6.trans hv6), hA⟩
    · intro j hj
      rw [hv'Mem _ (Or.inr (by have := j.isLt; omega)), hvMem]
      by_cases hEq : j.val = s.regs 6
      · have he : j = maskCoord N e cap S := Fin.ext (hEq.trans hRank.symm)
        rw [hEq, Function.update_self, he, monomialTable_maskCoord]
      · rw [Function.update_of_ne (by omega)]
        exact hPrefix j (by omega)
    · intro addr hOutS hOutP
      have hv'Addr : Outside (v.regs 0) (v.regs 1 + 2) addr := by
        unfold Outside at *
        omega
      rw [hv'Mem addr hv'Addr, hvMem, Function.update_of_ne (by unfold Outside at hOutP; omega)]
      exact hMem addr hOutS (by unfold Outside at *; omega)) (by omega) (hZero.symm ▸ hInit)
  exact ⟨y, by simpa [monomialTableLoop, hZero, Nat.mul_comm] using hLoop, hPost⟩

theorem monomialTableCode_execWithin {N e cap w : ℕ} (target : Bits N) (x : Data 17)
    (hOne : Fits w 1) (hN : Fits w N) (ha : Fits w (x.regs 0 + min N (e * cap) + 2))
    (hout : Fits w (x.regs 4 + maskLength N (e * cap))) (hDim : x.regs 3 = N)
    (hLength : x.regs 5 = maskLength N (e * cap))
    (hTargetFirst : x.regs 2 + N ≤ x.regs 0)
    (hScratchFirst : x.regs 0 + min N (e * cap) + 2 ≤ x.regs 4)
    (hTarget : BitsAt (x.regs 2) x.mem target) :
    ∃ y, ExecWithin w monomialTableCode x y
        ((24 * min N (e * cap) + 27) * maskLength N (e * cap) + 6) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = N ∧ y.regs 4 = x.regs 4 ∧
      y.regs 5 = maskLength N (e * cap) ∧ BitsAt (x.regs 4) y.mem (monomialTable e cap target) ∧
      (∀ addr, Outside (x.regs 0) (min N (e * cap) + 2) addr →
        Outside (x.regs 4) (maskLength N (e * cap)) addr → y.mem addr = x.mem addr) := by
  apply WP.exists_execWithin
  unfold monomialTableCode
  wram_exec [hOne, hDim]
  apply WP.name
  intro z hz
  have hInit : TableInvariant e cap target x 0 z := by
    subst z
    wram_simp [TableInvariant, hDim, hLength]
    refine ⟨?_, fun _ hj => hj.elim, ?_⟩
    · intro _
      let S : MaskCoordinate (Fin N) e cap := ⟨∅, by simp⟩
      refine ⟨S, maskCoord_empty, emptyMaskInArray ?_⟩
      exact Function.update_self _ _ _
    · intro addr hScratch _
      unfold Outside at hScratch
      exact Function.update_of_ne (by omega) _ _
  obtain ⟨y, he, hy⟩ :=
    monomialTableLoop_execWithin target x hOne hN ha hout hTargetFirst hScratchFirst hTarget hInit
  obtain ⟨h0, h2, h3, h4, h5, _, _, _, hData, hMem⟩ := hy
  exact WP.of_execWithin he ⟨by omega, h0, h2, h3, h4, h5, fun j => hData j j.isLt, hMem⟩

end DesignPIR.Lib.TreeClient
