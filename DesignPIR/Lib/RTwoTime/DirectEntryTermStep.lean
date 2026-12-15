import DesignPIR.Lib.RTwoTime.DirectEntryGenerator
import DesignPIR.Lib.RTwoTime.DirectEntryTermBits

/-! Bounded execution of the highest-bit term entry in the direct generator. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM Summaries SummariesAlt RamKit Tables
open EntryGeneratorRegs

open private entryHighestBit entry_highest_bit_exec entry_highest_bit_preserves
  from DesignPIR.Lib.SummariesAlt.EntryInterpreter

set_option autoImplicit false

/-- The bit selected in the active physical pending word. -/
def directTermBit (high : Bool) (x : Data 64) : ℕ :=
  1 <<< (x.regs (if high then 51 else 16)).log2

/-- The parent resumes in phase three with that pending bit cleared and its subset value saved. -/
def directTermParentWords (high : Bool) (x : Data 64) : Fin 8 → ℕ :=
  let bit := directTermBit high x
  ![x.regs 12, x.regs 13, x.regs 14, 3,
    if high then x.regs 16 else x.regs 16 ^^^ bit,
    (x.regs (if high then 53 else 20) &&& bit) / bit, x.regs 50,
    if high then x.regs 51 ^^^ bit else x.regs 51]

/-- The child starts the next descriptor with the selected position added to its query. -/
def directTermChildWords (high : Bool) (x : Data 64) : Fin 8 → ℕ :=
  let bit := directTermBit high x
  ![directNextLevel x, if high then x.regs 13 else x.regs 13 ||| bit, x.regs 14 + 2,
    0, 0, 0, if high then x.regs 50 ||| bit else x.regs 50, 0]

private theorem directTerm_registerWords (x : Data 64) :
    directFrameRegisterWords x =
      ![x.regs 12, x.regs 13, x.regs 14, x.regs 15, x.regs 16, x.regs 17, x.regs 50, x.regs 51] := by
  funext i
  fin_cases i <;> rfl

private theorem directTerm_bin {W L : ℕ} {x : Data 64} {op : BinOp}
    {d a b : Fin 64} {v : ℕ}
    (he : op.eval (x.regs a) (x.regs b) = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin op d a b)) x (x.set d v) 1 := by
  have h := ExecBounded.bin (L := L) (d := d) (f := op) (i := a) (j := b) (he.symm ▸ hf)
  rw [he] at h
  exact h

private theorem direct_term_highest_exec {W L : ℕ} (high : Bool) {x : Data 64}
    (hone : x.regs 27 = 1) (hzero : x.regs 28 = 0) (htwo : x.regs 29 = 2)
    (hwidth : x.regs 1 + 1 < W)
    (hpos : 0 < x.regs (if high then 51 else 16))
    (hPendingFit : Fits W (x.regs (if high then 51 else 16)))
    (hbound : x.regs (if high then 51 else 16) < 2 ^ (2 ^ (x.regs 1 + 1))) :
    ∃ y, ExecBounded W L (entryHighestBit.rename (directHighestBitBank high)) x y
        (8 * (x.regs 1 + 1) + 7) ∧
      y.regs 26 = directTermBit high x ∧ y.mem = x.mem ∧
      (∀ i, i ∉ ([25, 26, 41, 42] : List (Fin 64)) → y.regs i = x.regs i) := by
  let bank := directHighestBitBank high
  have hb : bank.Injective := by cases high <;> decide
  let P (y : Data 50) := y.regs argC = directTermBit high x ∧ y.mem = x.mem
  have hRun : ∃ y, ExecBounded W L entryHighestBit (x.comap bank) y (8 * (x.regs 1 + 1) + 7) ∧ P y := by
    have hTop : (x.comap bank).regs top = x.regs 1 := by cases high <;> rfl
    have hPending : (x.comap bank).regs pending = x.regs (if high then 51 else 16) := by
      cases high <;> rfl
    have hOne : (x.comap bank).regs one = 1 := by cases high <;> exact hone
    have hTwo : (x.comap bank).regs two = 2 := by cases high <;> exact htwo
    have hZero : (x.comap bank).regs zero = 0 := by cases high <;> exact hzero
    obtain ⟨y, hy, hv, hm⟩ := entry_highest_bit_exec hTop hPending hOne hTwo hZero
      hwidth hpos hPendingFit hbound
    exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy, hv, hm⟩
  obtain ⟨y, hy, hyPost, _⟩ := TreeMain.execBounded_rename_post hb hRun
  have hArg : bank argC = 26 := by cases high <;> rfl
  refine ⟨y, hy, ?_, hyPost.2, ?_⟩
  · have h := hyPost.1
    change y.regs (bank argC) = _ at h
    simpa only [hArg] using h
  · intro i hi
    apply hy.toExecWithin.regs_eq
    apply Code.preserves_rename_of_forall
    intro r hr
    apply entry_highest_bit_preserves
    all_goals
      intro he
      subst r
      exact hi (hr ▸ (by cases high <;> decide))

set_option maxHeartbeats 1200000 in
/-- Store the updated parent and its child in two adjacent frames, leaving all remaining memory intact. -/
theorem direct_enter_term_exec {W L : ℕ} (high : Bool) {x : Data 64}
    (hone : x.regs 27 = 1) (hzero : x.regs 28 = 0) (htwo : x.regs 29 = 2)
    (hsix : x.regs 32 = 6) (height : x.regs 34 = 8) (hwidth : x.regs 1 + 1 < W)
    (hpos : 0 < x.regs (if high then 51 else 16))
    (hbound : x.regs (if high then 51 else 16) < 2 ^ (2 ^ (x.regs 1 + 1)))
    (hPendingFit : Fits W (x.regs (if high then 51 else 16)))
    (hMaskFit : Fits W (x.regs (if high then 50 else 13)))
    (hdst : Fits W (x.regs 14 + 2)) (hnext : Fits W (directNextLevel x))
    (hfit : Fits W (x.regs 11 + 16)) (hbelow : x.regs 11 + 16 ≤ L) :
    ∃ y, ExecBounded W L (directEnterTermCode high) x y (8 * (x.regs 1 + 1) + 80) ∧
      y.regs 11 = x.regs 11 + 8 ∧
      directFieldsAt y.mem (x.regs 11) (directTermParentWords high x) ∧
      directFieldsAt y.mem (x.regs 11 + 8) (directTermChildWords high x) ∧
      FrameWords x y (x.regs 11) 16 ∧
      (∀ i, i ∈ ([1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55] : List (Fin 64)) →
        y.regs i = x.regs i) := by
  let p : Fin 64 := if high then 51 else 16
  let s : Fin 64 := if high then 53 else 20
  let q : Fin 64 := if high then 50 else 13
  let bit := directTermBit high x
  let bits := x.regs s &&& bit
  obtain ⟨a, ha, haBit, haMem, haKeep⟩ :=
    direct_term_highest_exec (L := L) high hone hzero htwo hwidth hpos hPendingFit hbound
  have hBitFit : Fits W bit := directTermBitFits hpos.ne' hPendingFit
  have hBitsFit : Fits W bits := Nat.and_lt_two_pow _ hBitFit
  have hSelectedFit : Fits W (bits / bit) := hBitsFit.of_le (Nat.div_le_self ..)
  have hClearedFit : Fits W (x.regs p ^^^ bit) := Nat.xor_lt_two_pow hPendingFit hBitFit
  have hThreeFit : Fits W 3 := (show 3 < 2 ^ 2 by decide).trans_le
    (Nat.pow_le_pow_right two_pos (by omega))
  have haSubset : a.regs s = x.regs s := haKeep s (by cases high <;> decide)
  have haPending : a.regs p = x.regs p := haKeep p (by cases high <;> decide)
  have hp17 : p ≠ 17 := by
    change (if high then (51 : Fin 64) else 16) ≠ 17
    cases high <;> decide
  let b₁ := a.set 17 bits
  let b₂ := b₁.set 17 (bits / bit)
  let b₃ := b₂.set p (x.regs p ^^^ bit)
  let b := b₃.set 15 3
  have hb₁ : ExecBounded W L (.op (.bin .and 17 s 26) : Code Basis.standard 64) a b₁ 1 :=
    directTerm_bin (by change a.regs s &&& a.regs 26 = bits; rw [haSubset, haBit]) hBitsFit
  have hb₂ : ExecBounded W L (.op (.bin .div 17 17 26) : Code Basis.standard 64) b₁ b₂ 1 :=
    directTerm_bin (by
      change (a.set 17 bits).regs 17 / (a.set 17 bits).regs 26 = bits / bit
      rw [Data.set_regs_self, Data.set_regs_of_ne (by decide), haBit]) hSelectedFit
  have hb₃ : ExecBounded W L (.op (.bin .xor p p 26) : Code Basis.standard 64) b₂ b₃ 1 :=
    directTerm_bin (by
      change ((a.set 17 bits).set 17 (bits / bit)).regs p ^^^
        ((a.set 17 bits).set 17 (bits / bit)).regs 26 = x.regs p ^^^ bit
      simp only [Data.set_regs_of_ne hp17, Data.set_regs_of_ne (by decide : (26 : Fin 64) ≠ 17),
        haPending, haBit]
      rfl) hClearedFit
  have hb : ExecBounded W L (.op (.const 15 3) : Code Basis.standard 64) b₃ b 1 := ExecBounded.const hThreeFit
  have hbKeep (i : Fin 64) (hi : i ∉ ([15, 16, 17, 51] : List (Fin 64))) : b.regs i = a.regs i := by
    have hp : i ≠ p := fun h => hi (h.symm ▸ (by cases high <;> decide : p ∈ [15, 16, 17, 51]))
    have h15 : i ≠ 15 := fun h => hi (h.symm ▸ (by decide : (15 : Fin 64) ∈ [15, 16, 17, 51]))
    have h17 : i ≠ 17 := fun h => hi (h.symm ▸ (by decide : (17 : Fin 64) ∈ [15, 16, 17, 51]))
    simp only [b, b₃, b₂, b₁, Data.set_regs_of_ne h15, Data.set_regs_of_ne hp, Data.set_regs_of_ne h17]
  have hbFrame : b.regs 11 = x.regs 11 := (hbKeep 11 (by decide)).trans (haKeep 11 (by decide))
  have hbOne : b.regs 27 = 1 := (hbKeep 27 (by decide)).trans ((haKeep 27 (by decide)).trans hone)
  have hbWords : directFrameRegisterWords b = directTermParentWords high x := by
    rw [directTerm_registerWords]
    cases high <;>
      simp (disch := decide) only [directTermParentWords, b, b₃, b₂, b₁, p, s, bits, bit,
        Bool.false_eq_true, ite_false, ite_true, Data.set_regs_self, Data.set_regs_of_ne,
        haKeep, directTermBit]
  obtain ⟨c, hc, hcWords, hcFrame, hcKeep⟩ := direct_write_frame_exec (W := W) (L := L) hbOne
    (by change Fits W (b.regs 11 + 8); rw [hbFrame]; exact hfit.of_le (by omega))
    (by change b.regs 11 + 8 ≤ L; rw [hbFrame]; omega)
  change directFieldsAt c.mem (b.regs 11) (directFrameRegisterWords b) at hcWords
  change FrameWords b c (b.regs 11) 8 at hcFrame
  change ∀ i : Fin 64, i ≠ 24 → c.regs i = b.regs i at hcKeep
  have hcBit : c.regs 26 = bit := (hcKeep 26 (by decide)).trans ((hbKeep 26 (by decide)).trans haBit)
  have hcMask : c.regs q = x.regs q := (hcKeep q (by cases high <;> decide)).trans
    ((hbKeep q (by cases high <;> decide)).trans (haKeep q (by cases high <;> decide)))
  have hcDst : c.regs 14 = x.regs 14 := (hcKeep 14 (by decide)).trans
    ((hbKeep 14 (by decide)).trans (haKeep 14 (by decide)))
  have hcTwo : c.regs 29 = 2 := (hcKeep 29 (by decide)).trans
    ((hbKeep 29 (by decide)).trans ((haKeep 29 (by decide)).trans htwo))
  let d₁ := c.set q (x.regs q ||| bit)
  let d := d₁.set 14 (x.regs 14 + 2)
  have hd₁ : ExecBounded W L (.op (.bin .or q q 26) : Code Basis.standard 64) c d₁ 1 :=
    directTerm_bin (by change c.regs q ||| c.regs 26 = x.regs q ||| bit; rw [hcMask, hcBit])
      (Nat.or_lt_two_pow hMaskFit hBitFit)
  have hd : ExecBounded W L (.op (.bin .add 14 14 29) : Code Basis.standard 64) d₁ d 1 :=
    directTerm_bin (by
      change (c.set q (x.regs q ||| bit)).regs 14 + (c.set q (x.regs q ||| bit)).regs 29 = x.regs 14 + 2
      have h14 : (14 : Fin 64) ≠ q := by cases high <;> decide
      have h29 : (29 : Fin 64) ≠ q := by cases high <;> decide
      rw [Data.set_regs_of_ne h14, Data.set_regs_of_ne h29, hcDst, hcTwo]) hdst
  have hdKeep (i : Fin 64) (hi : i ∉ ([13, 14, 24, 50] : List (Fin 64))) : d.regs i = b.regs i := by
    have hq : i ≠ q := fun h => hi (h.symm ▸ (by cases high <;> decide : q ∈ [13, 14, 24, 50]))
    have h14 : i ≠ 14 := fun h => hi (h.symm ▸ (by decide : (14 : Fin 64) ∈ [13, 14, 24, 50]))
    have h24 : i ≠ 24 := fun h => hi (h.symm ▸ (by decide : (24 : Fin 64) ∈ [13, 14, 24, 50]))
    simp only [d, d₁, Data.set_regs_of_ne h14, Data.set_regs_of_ne hq, hcKeep _ h24]
  have hKeep (i : Fin 64) (hi : i ∉ ([13, 14, 15, 16, 17, 24, 25, 26, 41, 42, 50, 51] : List (Fin 64))) :
      d.regs i = x.regs i :=
    (hdKeep i (by simp_all)).trans ((hbKeep i (by simp_all)).trans (haKeep i (by simp_all)))
  have hdFrame : d.regs 11 = x.regs 11 := hKeep 11 (by decide)
  have hdNext : directNextLevel d = directNextLevel x := by
    unfold directNextLevel
    rw [hKeep 12 (by decide), hKeep 55 (by decide)]
  obtain ⟨y, hy, hyPtr, hyWords, hyFrame, hyKeep⟩ := direct_push_frame_exec (x := d) (W := W) (L := L)
    ((hKeep 27 (by decide)).trans hone) ((hKeep 28 (by decide)).trans hzero)
    ((hKeep 32 (by decide)).trans hsix) ((hKeep 34 (by decide)).trans height)
    (by rwa [hdNext]) (by rwa [hdFrame]) (by rwa [hdFrame])
  have hdWords :
      (![directNextLevel d, d.regs 13, d.regs 14, 0, 0, 0, d.regs 50, 0] : Fin 8 → ℕ) =
        directTermChildWords high x := by
    rw [hdNext]
    cases high <;>
      simp (disch := decide) only [directTermChildWords, d, d₁, q, bit, Bool.false_eq_true,
        ite_false, ite_true, Data.set_regs_self, Data.set_regs_of_ne, hcKeep, hbKeep, haKeep]
  rw [hdFrame] at hyPtr hyWords hyFrame
  rw [hbFrame, hbWords] at hcWords
  rw [hbFrame] at hcFrame
  refine ⟨y, ?_, hyPtr, ?_, hdWords ▸ hyWords, ?_, ?_⟩
  · exact (ha.seq (hb₁.seq (hb₂.seq (hb₃.seq (hb.seq (hc.seq (hd₁.seq (hd.seq hy)))))))).mono (by omega)
  · intro i
    have hOut : OutsideWords (x.regs 11 + 8) 8 (x.regs 11 + i.val) :=
      Or.inl (Nat.add_lt_add_left i.isLt _)
    exact (hyFrame _ hOut).trans (hcWords i)
  · intro r hr
    have hParent : OutsideWords (x.regs 11) 8 r := by unfold OutsideWords at *; omega
    have hChild : OutsideWords (x.regs 11 + 8) 8 r := by unfold OutsideWords at *; omega
    exact (hyFrame r hChild).trans ((hcFrame r hParent).trans (congrFun haMem r))
  · intro i hi
    exact (hyKeep i ((by decide : ∀ j, j ∈ ([1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55] :
      List (Fin 64)) → j ∉ ([11, 12, 15, 16, 17, 24, 51] : List (Fin 64))) i hi)).trans
      (hKeep i ((by decide : ∀ j, j ∈ ([1, 6, 7, 8, 9, 10, 27, 28, 29, 30, 32, 34, 35, 55] :
        List (Fin 64)) → j ∉ ([13, 14, 15, 16, 17, 24, 25, 26, 41, 42, 50, 51] : List (Fin 64))) i hi))

end DesignPIR.Lib.RTwoTime
