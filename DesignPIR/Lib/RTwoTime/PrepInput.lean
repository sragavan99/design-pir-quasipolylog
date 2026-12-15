import DesignPIR.Lib.RAddr.Core

/-! Insert the fixed server field required by the legacy preprocessing routine. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM

private def shiftPrepInputBody : Code Basis.standard 160 :=
  .seq (.op (.load 3 0)) <|
  .seq (.op (.bin .add 2 0 1)) <|
  .seq (.op (.store 2 3)) (.op (.bin .sub 0 0 1))

private def finishPrepInputCode : Code Basis.standard 160 :=
  .seq (.op (.const 2 2)) <|
  .seq (.op (.const 3 0)) <|
  .seq (.op (.store 2 3)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.load 3 2)) <|
  .seq (.op (.bin .add 3 3 1)) (.op (.store 2 3))

/-- Shift the packed payload one cell to the right, starting at its end, and insert the fixed
zero server field. The enclosing caller still takes the common input with only a size header. -/
def normalizePrepInputCode : Code Basis.standard 160 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.load 0 0)) <|
  .seq (.op (.const 1 1)) <|
  .seq (.loop (.lt 1 0) shiftPrepInputBody) finishPrepInputCode

private theorem insertInput_mem_shift (n : ℕ) (words : List ℕ) (a : ℕ) :
    (Data.init (n :: 0 :: words) : Data 160).mem (a + 3) =
      (Data.init (n :: words) : Data 160).mem (a + 2) := by
  rw [show a + 3 = (a + 2) + 1 by omega, show a + 2 = (a + 1) + 1 by omega,
    Data.init_mem_succ, Data.init_mem_succ, List.getD_cons_succ, List.getD_cons_succ,
    List.getD_cons_succ]

private theorem normalization_finish {W L m : ℕ} {x : Data 160}
    (hFit : Fits W (m + 2)) (hL : 2 < L) (hone : x.regs 1 = 1) (hHeader : x.mem 0 = m + 1) :
    ∃ y, ExecBounded W L finishPrepInputCode x y 7 ∧
      y.mem = Function.update (Function.update x.mem 2 0) 0 (m + 2) := by
  let s₁ := x.set 2 2
  let s₂ := s₁.set 3 0
  let s₃ := s₂.write 2 0
  let s₄ := s₃.set 2 0
  let s₅ := s₄.set 3 (m + 1)
  let s₆ := s₅.set 3 (m + 2)
  let y := s₆.write 0 (m + 2)
  have h₁ : ExecBounded (B := Basis.standard) W L (.op (.const 2 2)) x s₁ 1 :=
    ExecBounded.const (hFit.of_le (by omega))
  have h₂ : ExecBounded (B := Basis.standard) W L (.op (.const 3 0)) s₁ s₂ 1 :=
    ExecBounded.const (Nat.two_pow_pos _)
  have h₂a : s₂.regs 2 = 2 := by simp [s₂, s₁, Data.set]
  have h₂v : s₂.regs 3 = 0 := by simp [s₂, Data.set]
  have h₃ : ExecBounded (B := Basis.standard) W L (.op (.store 2 3)) s₂ s₃ 1 := by
    simpa only [s₃, h₂a, h₂v] using
      (ExecBounded.store (w := W) (x := s₂) (s := 3) (show s₂.regs 2 < L by rwa [h₂a]))
  have h₄ : ExecBounded (B := Basis.standard) W L (.op (.const 2 0)) s₃ s₄ 1 :=
    ExecBounded.const (Nat.two_pow_pos _)
  have h₄a : s₄.regs 2 = 0 := by simp [s₄, Data.set]
  have h₄mem : s₄.mem 0 = m + 1 := by
    simp [s₄, s₃, s₂, s₁, Data.set, Data.write, Function.update, hHeader]
  have h₅ : ExecBounded (B := Basis.standard) W L (.op (.load 3 2)) s₄ s₅ 1 := by
    simpa only [s₅, h₄a, h₄mem] using
      (ExecBounded.load (w := W) (x := s₄) (d := 3) (show s₄.regs 2 < L by rw [h₄a]; omega))
  have hsum : BinOp.add.eval (s₅.regs 3) (s₅.regs 1) = m + 2 := by
    simp [s₅, s₄, s₃, s₂, s₁, Data.set, Data.write, hone, BinOp.eval, Nat.add_assoc]
  have h₆ : ExecBounded (B := Basis.standard) W L (.op (.bin .add 3 3 1)) s₅ s₆ 1 := by
    simpa only [hsum, s₆] using
      (ExecBounded.bin (w := W) (x := s₅) (d := 3) (i := 3) (j := 1) (f := .add) (hsum ▸ hFit))
  have h₆a : s₆.regs 2 = 0 := by simp [s₆, s₅, s₄, Data.set]
  have h₆v : s₆.regs 3 = m + 2 := by simp [s₆, Data.set]
  have h₇ : ExecBounded (B := Basis.standard) W L (.op (.store 2 3)) s₆ y 1 := by
    simpa only [y, h₆a, h₆v] using
      (ExecBounded.store (w := W) (x := s₆) (s := 3) (show s₆.regs 2 < L by rw [h₆a]; omega))
  exact ⟨y, h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq h₇))))), rfl⟩

set_option maxHeartbeats 700000 in
/-- The input adjustment touches only cells of the new header and payload, using at most
six steps per packed input word. No knowledge of the initial registers is needed. -/
theorem normalizePrepInputCode_exec {W L n : ℕ} {words : List ℕ} {x : Data 160}
    (hMem : x.mem = (Data.init (n :: words) : Data 160).mem)
    (hL : words.length + 2 < L) (hFit : Fits W (words.length + 2)) :
    ∃ y, ExecBounded W L normalizePrepInputCode x y (6 * words.length + 12) ∧
      y.mem = (Data.init (n :: 0 :: words) : Data 160).mem := by
  let old := (Data.init (n :: words) : Data 160).mem
  let target := (Data.init (n :: 0 :: words) : Data 160).mem
  let m := words.length
  let I (k : ℕ) (_ : Unit) (z : Data 160) : Prop :=
    z.regs 0 = k + 1 ∧ z.regs 1 = 1 ∧
      ∀ a, z.mem a = if k + 2 < a then target a else old a
  have hf (a : ℕ) (ha : a ≤ m + 2) : Fits W a := hFit.of_le ha
  have hAddr (a : ℕ) (ha : a ≤ m + 2) : a < L := ha.trans_lt hL
  let s₁ := x.set 0 0
  let s₂ := s₁.set 0 (m + 1)
  let s := s₂.set 1 1
  have h₁ : ExecBounded (B := Basis.standard) W L (.op (.const 0 0)) x s₁ 1 :=
    ExecBounded.const (hf 0 (by omega))
  have h₁a : s₁.regs 0 = 0 := by simp [s₁, Data.set]
  have h₁v : s₁.mem 0 = m + 1 := by rw [show s₁.mem = x.mem by rfl, hMem]; simp [m]
  have h₂ : ExecBounded (B := Basis.standard) W L (.op (.load 0 0)) s₁ s₂ 1 := by
    simpa only [s₂, h₁a, h₁v] using
      (ExecBounded.load (w := W) (x := s₁) (d := 0) (show s₁.regs 0 < L by rw [h₁a]; omega))
  have h₃ : ExecBounded (B := Basis.standard) W L (.op (.const 1 1)) s₂ s 1 :=
    ExecBounded.const (hf 1 (by omega))
  have hinit : I m () s := by
    refine ⟨by simp [s, s₂, Data.set], by simp [s, Data.set], fun a => ?_⟩
    rw [show s.mem = x.mem by rfl, hMem]
    by_cases ha : m + 2 < a
    · rw [ite_eq_left ha]
      have ha' : a = (a - 3) + 3 := by omega
      rw [ha', show target ((a - 3) + 3) = old ((a - 3) + 2) from insertInput_mem_shift _ _ _]
      change old ((a - 3) + 3) = old ((a - 3) + 2)
      dsimp only [old]
      rw [show (a - 3) + 3 = ((a - 3) + 2) + 1 by omega,
        show (a - 3) + 2 = ((a - 3) + 1) + 1 by omega,
        Data.init_mem_succ, Data.init_mem_succ]
      rw [List.getD_eq_default, List.getD_eq_default] <;> simp [m] at * <;> omega
    · rw [ite_eq_right ha]
  let I' (k : ℕ) (_ : Unit) (z : Data 160) : Prop := k ≤ m ∧ I k () z
  have hBody (k : ℕ) (u : Unit) (z : Data 160) (hz : I' (k + 1) u z) :
      (Cond.lt (1 : Fin 160) 0).Holds z ∧
      ∃ y, ExecBounded W L shiftPrepInputBody z y 4 ∧ I' k u y := by
    obtain ⟨hk, hz0, hz1, hzMem⟩ := hz
    let z₁ := z.set 3 (z.mem (k + 2))
    let z₂ := z₁.set 2 (k + 3)
    let z₃ := z₂.write (k + 3) (z.mem (k + 2))
    let y := z₃.set 0 (k + 1)
    have hZ0 : z.regs 0 = k + 2 := hz0
    have hA : z.regs 0 < L := by rw [hZ0]; exact hAddr _ (by omega)
    have he₁ : ExecBounded (B := Basis.standard) W L (.op (.load 3 0)) z z₁ 1 := by
      simpa only [hZ0, z₁] using (ExecBounded.load (w := W) (x := z) (d := 3) hA)
    have hAdd : BinOp.add.eval (z₁.regs 0) (z₁.regs 1) = k + 3 := by
      simp [z₁, Data.set, hZ0, hz1, BinOp.eval, Nat.add_assoc]
    have he₂ : ExecBounded (B := Basis.standard) W L (.op (.bin .add 2 0 1)) z₁ z₂ 1 := by
      simpa only [hAdd, z₂] using
        (ExecBounded.bin (w := W) (x := z₁) (d := 2) (i := 0) (j := 1) (f := .add)
          (hAdd ▸ hf _ (by omega) : Fits W (BinOp.add.eval (z₁.regs 0) (z₁.regs 1))))
    have hZA : z₂.regs 2 = k + 3 := by simp [z₂, Data.set]
    have hZWord : z₂.regs 3 = z.mem (k + 2) := by simp [z₂, z₁, Data.set]
    have he₃ : ExecBounded (B := Basis.standard) W L (.op (.store 2 3)) z₂ z₃ 1 := by
      simpa only [hZA, hZWord, z₃] using
        (ExecBounded.store (w := W) (x := z₂) (s := 3) (show z₂.regs 2 < L by rw [hZA]; exact hAddr _ (by omega)))
    have hSub : BinOp.sub.eval (z₃.regs 0) (z₃.regs 1) = k + 1 := by
      simp [z₃, z₂, z₁, Data.set, Data.write, hZ0, hz1, BinOp.eval]
    have he₄ : ExecBounded (B := Basis.standard) W L (.op (.bin .sub 0 0 1)) z₃ y 1 := by
      simpa only [hSub, y] using
        (ExecBounded.bin (w := W) (x := z₃) (d := 0) (i := 0) (j := 1) (f := .sub)
          (hSub ▸ hf _ (by omega) : Fits W (BinOp.sub.eval (z₃.regs 0) (z₃.regs 1))))
    refine ⟨by simp [Cond.holds_lt, hZ0, hz1], y, he₁.seq (he₂.seq (he₃.seq he₄)),
      by omega, by simp [y, Data.set], by simp [y, z₃, z₂, z₁, Data.set, Data.write, hz1], ?_⟩
    intro a
    change Function.update z.mem (k + 3) (z.mem (k + 2)) a = _
    by_cases ha : a = k + 3
    · subst a
      rw [Function.update_self, hzMem (k + 2), ite_eq_right (by omega), ite_eq_left (by omega)]
      exact (insertInput_mem_shift n words k).symm
    · rw [Function.update_of_ne ha, hzMem]
      have heq : k + 1 + 2 < a ↔ k + 2 < a := by omega
      exact if_congr heq rfl rfl
  have hExit (u : Unit) (z : Data 160) (hz : I' 0 u z) :
      ¬(Cond.lt (1 : Fin 160) 0).Holds z := by
    simp [Cond.holds_lt, hz.2.1, hz.2.2.1]
  obtain ⟨t, ht, htI⟩ := ExecBounded.loop_invariant_state_additive (w := W) (L := L)
    (cond := .lt 1 0) (code := shiftPrepInputBody) (C := 0) (D := 4) I' id (fun _ => 0)
    hExit (by simpa using hBody) (x := s) (n := m) (s := ()) ⟨le_rfl, hinit⟩
  have htheader : t.mem 0 = m + 1 := by
    rw [htI.2.2.2 0]
    simp [old, m]
  obtain ⟨y, hy, hymem⟩ := normalization_finish (L := L) (m := m) hFit (by omega) htI.2.2.1 htheader
  refine ⟨y, (h₁.seq (h₂.seq (h₃.seq (ht.seq hy)))).mono (by simp [m]; omega), ?_⟩
  rw [hymem]
  change Function.update (Function.update t.mem 2 0) 0 (m + 2) = target
  funext a
  by_cases ha : a = 0
  · subst a
    simp [target, m]
  · rw [Function.update_of_ne ha]
    by_cases ha' : a = 2
    · subst a
      simp [target, show (2 : ℕ) = 1 + 1 by decide]
    · rw [Function.update_of_ne ha', htI.2.2.2 a]
      by_cases ha'' : 2 < a
      · simp only [zero_add, ite_eq_left ha'']
      · have heq : a = 1 := by omega
        subst a
        rfl

end DesignPIR.Lib.RTwoTime
