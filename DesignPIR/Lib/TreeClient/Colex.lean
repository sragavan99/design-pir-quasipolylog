import DesignPIR.Lib.TreeClient.Coordinates
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM

/-- A gap before the next entry of an increasing array (the last entry uses a sentinel). -/
def hasColexGap (base : ℕ) (mem : ℕ → ℕ) (i : ℕ) : Prop :=
  mem (base + i) + 1 < mem (base + (i + 1))

private def scanPivotBody : Code Basis.standard 10 :=
  .seq (.op (.bin .sub 4 4 3)) <|
    .seq (.op (.bin .add 6 0 4)) <|
    .seq (.op (.bin .add 8 6 3)) <|
    .seq (.op (.load 9 8)) <|
    .seq (.op (.load 8 6)) <|
    .seq (.op (.bin .add 8 8 3)) <|
    .branch (.lt 8 9) (.op (.copy 5 4)) (.op (.copy 5 5))

private def scanPivotLoop : Code Basis.standard 10 :=
  .loop (.lt 7 4) scanPivotBody

/-- Scan an increasing array backwards and put the least gap index in register 5, or the length
if the array has no gap. Register 0 is the base, 1 is the length, and the array ends with a
sentinel. -/
def scanColexPivotCode : Code Basis.standard 10 :=
  .seq (.op (.const 3 1)) <|
    .seq (.op (.copy 4 1)) <|
    .seq (.op (.copy 5 1)) <|
    .seq (.op (.const 7 0)) <|
    .loop (.lt 7 4) scanPivotBody

private def PivotInvariant (base size dimension : ℕ) (mem : ℕ → ℕ) (x : Data 10) : Prop :=
  x.regs 0 = base ∧ x.regs 1 = size ∧ x.regs 2 = dimension ∧ x.regs 3 = 1 ∧
  x.regs 7 = 0 ∧ x.regs 4 ≤ x.regs 5 ∧ x.regs 5 ≤ size ∧
  (∀ i, x.regs 4 ≤ i → i < x.regs 5 → ¬hasColexGap base mem i) ∧
  (x.regs 5 < size → hasColexGap base mem (x.regs 5)) ∧ x.mem = mem

private theorem scanPivotLoop_execWithin {w base size dimension : ℕ} {mem : ℕ → ℕ} {x : Data 10}
    (hx : PivotInvariant base size dimension mem x)
    (ha : Fits w (base + size)) (hn : Fits w dimension)
    (hmem : ∀ i < size, mem (base + i) < dimension) :
    ∃ y, ExecWithin w scanPivotLoop x y (11 * x.regs 4 + 2) ∧
      PivotInvariant base size dimension mem y ∧ y.regs 4 = 0 := by
  unfold scanPivotLoop
  obtain ⟨y, hy, hI, hExit⟩ := ExecWithin.loop_invariant
    (PivotInvariant base size dimension mem) (fun x => x.regs 4) (cond := .lt 7 4) (body := scanPivotBody) (T := 9) (by
    intro z hI hz
    rcases hI with ⟨h0, h1, h2, h3, h7, h45, h5, hno, hp, hm⟩
    have hi : 0 < z.regs 4 := by simpa [Cond.holds_lt, h7] using hz
    have hCursorLe : z.regs 4 ≤ size := h45.trans h5
    have hslot : z.regs 4 - 1 < size := by omega
    have hac : Fits w (base + (z.regs 4 - 1) + 1) := Nat.lt_of_le_of_lt (by omega) ha
    have hCursorFit : Fits w (z.regs 4 - 1) := Nat.lt_of_le_of_lt (by omega) ha
    have hAddrFit : Fits w (base + (z.regs 4 - 1)) := Nat.lt_of_le_of_lt (by omega) ha
    have hv : Fits w (mem (base + (z.regs 4 - 1)) + 1) :=
      Nat.lt_of_le_of_lt (hmem _ hslot) hn
    have hGap : hasColexGap base mem (z.regs 4 - 1) ↔
        mem (base + (z.regs 4 - 1)) + 1 < mem (base + (z.regs 4 - 1) + 1) := by
      rw [hasColexGap, Nat.add_assoc]
    apply WP.exists_execWithin
    unfold scanPivotBody
    wram_exec [h0, h1, h2, h3, h7, hm, hac, hv]
    · constructor
      · wram_simp [PivotInvariant, h0, h1, h2, h3, h7, hm]
        exact ⟨le_rfl, by omega, fun _ _ _ => by omega, fun _ => hGap.mpr hc⟩
      · wram_simp
        omega
    · constructor
      · wram_simp [PivotInvariant, h0, h1, h2, h3, h7, hm, h5, hp]
        refine ⟨by omega, ?_, hp⟩
        intro i hi₁ hi₂
        by_cases he : i = z.regs 4 - 1
        · rw [he, hGap]
          exact hc
        · exact hno i (by omega) hi₂
      · wram_simp
        omega) hx
  rw [Nat.mul_comm] at hy
  refine ⟨y, hy, hI, ?_⟩
  have he : ¬0 < y.regs 4 := by simpa [Cond.holds_lt, hI.2.2.2.2.1] using hExit
  omega

theorem scanColexPivotCode_execWithin {w : ℕ} (x : Data 10)
    (h1 : Fits w 1) (ha : Fits w (x.regs 0 + x.regs 1)) (hn : Fits w (x.regs 2))
    (hmem : ∀ i < x.regs 1, x.mem (x.regs 0 + i) < x.regs 2) :
    ∃ y, ExecWithin w scanColexPivotCode x y (11 * x.regs 1 + 6) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
      y.regs 3 = 1 ∧ y.regs 4 = 0 ∧ y.regs 5 ≤ x.regs 1 ∧
      (∀ i < y.regs 5, ¬hasColexGap (x.regs 0) x.mem i) ∧
      (y.regs 5 < x.regs 1 → hasColexGap (x.regs 0) x.mem (y.regs 5)) ∧
      y.mem = x.mem := by
  have hs : Fits w (x.regs 1) := Nat.lt_of_le_of_lt (Nat.le_add_left ..) ha
  apply WP.exists_execWithin
  unfold scanColexPivotCode
  wram_exec [h1]
  apply WP.name
  intro z hz
  have hInit : PivotInvariant (x.regs 0) (x.regs 1) (x.regs 2) x.mem z := by
    subst z
    wram_simp [PivotInvariant]
    exact ⟨le_rfl, le_rfl, fun _ _ _ => by omega, False.elim⟩
  obtain ⟨y, hy, hI, hZero⟩ := scanPivotLoop_execWithin hInit ha hn hmem
  have hsize : z.regs 4 = x.regs 1 := by
    subst z
    wram_simp
  apply WP.of_execWithin hy
  rcases hI with ⟨h0', h1', h2', h3', _, _, h5, hno, hp, hm⟩
  exact ⟨by rw [hsize], h0', h1', h2', h3', hZero, h5,
    fun i hi => hno i (by omega) hi, hp, hm⟩

/-- Reset the first `count` entries to the least increasing list of that length. -/
def resetColexPrefix (base count : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  fun addr => if base ≤ addr ∧ addr < base + count then addr - base else mem addr

private def resetPrefixBody : Code Basis.standard 10 :=
  .seq (.op (.bin .add 6 0 4)) <|
    .seq (.op (.store 6 4)) <|
    .op (.bin .add 4 4 3)

private def resetPrefixCode : Code Basis.standard 10 :=
  .loop (.lt 4 5) resetPrefixBody

private def ResetInvariant (x : Data 10) (i : ℕ) (y : Data 10) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧
  y.regs 3 = 1 ∧ y.regs 4 = i ∧ y.regs 5 = x.regs 5 ∧
  y.mem = resetColexPrefix (x.regs 0) i x.mem

private theorem resetColexPrefix_succ (base i : ℕ) (mem : ℕ → ℕ) :
    Function.update (resetColexPrefix base i mem) (base + i) i =
      resetColexPrefix base (i + 1) mem := by
  funext addr
  by_cases h : addr = base + i
  · subst addr
    simp only [Function.update_self, resetColexPrefix]
    rw [ite_eq_left (by omega)]
    omega
  · rw [Function.update_of_ne h]
    unfold resetColexPrefix
    simp only [show (base ≤ addr ∧ addr < base + (i + 1)) ↔
      (base ≤ addr ∧ addr < base + i) by omega]

private theorem resetPrefixCode_execWithin {w : ℕ} {x : Data 10}
    (hOne : x.regs 3 = 1) (hZero : x.regs 4 = 0) (hAddr : Fits w (x.regs 0 + x.regs 5)) :
    ∃ y, ExecWithin w resetPrefixCode x y (5 * x.regs 5 + 2) ∧
      ResetInvariant x (x.regs 5) y := by
  have hInit : ResetInvariant x (x.regs 4) x := by
    refine ⟨rfl, rfl, rfl, hOne, rfl, rfl, ?_⟩
    funext addr
    simp [resetColexPrefix, hZero]
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := resetPrefixBody)
    (index := 4) (limit := 5) (T := 3) (ResetInvariant x) (fun _ h => h.2.2.2.2.2.1) (by
      intro z hz hi
      rcases hz with ⟨h0,h1,h2,h3,_,h5,hm⟩
      have ha : Fits w (x.regs 0 + z.regs 4) := Nat.lt_of_le_of_lt (by omega) hAddr
      have hNext : Fits w (z.regs 4 + 1) := Nat.lt_of_le_of_lt (by omega) hAddr
      apply WP.exists_execWithin
      unfold resetPrefixBody
      wram_exec [h0, h1, h2, h3, h5, ha, hNext]
      wram_simp [ResetInvariant, h0, h1, h2, h3, h5, hm]
      rw [resetColexPrefix_succ]) (by omega) hInit
  exact ⟨y, by simpa [resetPrefixCode, hZero, Nat.mul_comm] using he, hy⟩

private def advancePivotCode : Code Basis.standard 10 :=
  .seq (.op (.bin .add 6 0 5)) <|
    .seq (.op (.load 8 6)) <|
    .seq (.op (.bin .add 8 8 3)) <|
    .op (.store 6 8)

private def appendPositionCode : Code Basis.standard 10 :=
  .seq (.op (.bin .add 6 0 1)) <|
    .seq (.op (.store 6 1)) <|
    .seq (.op (.bin .add 1 1 3)) <|
    .seq (.op (.bin .add 6 6 3)) <|
    .op (.store 6 2)

/-- Advance the subset stored as an increasing array with a sentinel. Registers `0`, `1`
and `2` are the base, array length and ground-set size. The caller supplies room for the
successor's sentinel. If all `s` positions are blocked, the routine produces the first
array of length `s+1`. -/
def nextColexCode : Code Basis.standard 10 :=
  .seq scanColexPivotCode <|
    .seq resetPrefixCode <|
    .branch (.lt 5 1) advancePivotCode appendPositionCode

theorem nextColexCode_execWithin {w : ℕ} (x : Data 10)
    (hOne : Fits w 1) (ha : Fits w (x.regs 0 + x.regs 1 + 1)) (hn : Fits w (x.regs 2))
    (hmem : ∀ i < x.regs 1, x.mem (x.regs 0 + i) < x.regs 2) :
    ∃ y p, ExecWithin w nextColexCode x y (16 * x.regs 1 + 15) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 2 = x.regs 2 ∧ p ≤ x.regs 1 ∧
      (∀ i < p, ¬hasColexGap (x.regs 0) x.mem i) ∧
      (p < x.regs 1 → hasColexGap (x.regs 0) x.mem p) ∧
      (if p < x.regs 1 then
        y.regs 1 = x.regs 1 ∧ y.mem =
          Function.update (resetColexPrefix (x.regs 0) p x.mem)
            (x.regs 0 + p) (x.mem (x.regs 0 + p) + 1)
      else
        y.regs 1 = x.regs 1 + 1 ∧ y.mem =
          Function.update (resetColexPrefix (x.regs 0) (x.regs 1 + 1) x.mem)
            (x.regs 0 + x.regs 1 + 1) (x.regs 2)) := by
  have ha' : Fits w (x.regs 0 + x.regs 1) := Nat.lt_of_le_of_lt (by omega) ha
  obtain ⟨u, hu, hu0, hu1, hu2, hu3, hu4, hu5, huNo, huGap, huMem⟩ :=
    scanColexPivotCode_execWithin x hOne ha' hn hmem
  have hResetAddr : Fits w (u.regs 0 + u.regs 5) := Nat.lt_of_le_of_lt (by omega) ha
  obtain ⟨v, hv, hv0, hv1, hv2, hv3, _, hv5, hvMem⟩ :=
    resetPrefixCode_execWithin hu3 hu4 hResetAddr
  rw [hu0] at hv0 hvMem
  rw [hu1] at hv1
  rw [hu2] at hv2
  rw [huMem] at hvMem
  suffices hFinish :
      WP w (.branch (.lt 5 1) advancePivotCode appendPositionCode) v (fun y c =>
        c ≤ 7 ∧ y.regs 0 = x.regs 0 ∧ y.regs 2 = x.regs 2 ∧
        (if u.regs 5 < x.regs 1 then
          y.regs 1 = x.regs 1 ∧ y.mem =
            Function.update (resetColexPrefix (x.regs 0) (u.regs 5) x.mem)
              (x.regs 0 + u.regs 5) (x.mem (x.regs 0 + u.regs 5) + 1)
        else
          y.regs 1 = x.regs 1 + 1 ∧ y.mem =
            Function.update (resetColexPrefix (x.regs 0) (x.regs 1 + 1) x.mem)
              (x.regs 0 + x.regs 1 + 1) (x.regs 2))) by
    obtain ⟨y, hLast, hy0, hy2, hState⟩ := WP.exists_execWithin hFinish
    refine ⟨y, u.regs 5, (hu.seq (hv.seq hLast)).mono (by omega),
      hy0, hy2, hu5, huNo, huGap, hState⟩
  apply WP.branch_lt hv5 hv1
  · intro hp
    have hslot : v.mem (x.regs 0 + u.regs 5) = x.mem (x.regs 0 + u.regs 5) := by
      rw [hvMem, resetColexPrefix, ite_eq_right (by omega)]
    have hNext : Fits w (x.mem (x.regs 0 + u.regs 5) + 1) :=
      Nat.lt_of_le_of_lt (hmem _ hp) hn
    unfold advancePivotCode
    wram_exec [hv0, hv1, hv2, hv3, hv5, hResetAddr, hu0, hslot, hNext]
    wram_simp [hv0, hv1, hv2, hp, hvMem]
  · intro hp
    have he : u.regs 5 = x.regs 1 := by omega
    have hSize : Fits w (x.regs 1 + 1) := Nat.lt_of_le_of_lt (by omega) ha
    unfold appendPositionCode
    wram_exec [hv0, hv1, hv2, hv3, ha, ha', hSize]
    wram_simp [hv0, hv2, hp, hvMem, he]
    rw [resetColexPrefix_succ]

end DesignPIR.Lib.TreeClient
