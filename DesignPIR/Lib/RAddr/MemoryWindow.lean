import CslibFrontier.Computability.WordRAM.BoundedExec

/-! Rebase a frontier-bounded routine into a memory window at the same word width. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM

variable {r : ℕ}

/-- The runtime address of the first word in the window. -/
def windowBase : Fin (r + 2) := ⟨r, by omega⟩

/-- Scratch register for the absolute address of one access. -/
def windowAddress : Fin (r + 2) := Fin.last (r + 1)

private theorem castAdd_ne_base (i : Fin r) : i.castAdd 2 ≠ windowBase := by
  intro h
  exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)

private theorem castAdd_ne_address (i : Fin r) : i.castAdd 2 ≠ windowAddress := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = r + 1 at hv
  omega

private theorem base_ne_address : (windowBase : Fin (r + 2)) ≠ windowAddress := by
  intro he
  have hv := congrArg Fin.val he
  change r = r + 1 at hv
  omega

private def rebaseOp : Op Basis.standard r → Code Basis.standard (r + 2)
  | .load d a =>
      .seq (.op (.bin .add windowAddress windowBase (a.castAdd 2)))
        (.op (.load (d.castAdd 2) windowAddress))
  | .store a s =>
      .seq (.op (.bin .add windowAddress windowBase (a.castAdd 2)))
        (.op (.store windowAddress (s.castAdd 2)))
  | o => .op (o.rename (Fin.castAdd 2))

/-- Rebase each load and store by the runtime base. The original register bank and all
word-width operations use the physical word width. -/
def rebaseCode : Code Basis.standard r → Code Basis.standard (r + 2)
  | .op o => rebaseOp o
  | .seq a b => .seq (rebaseCode a) (rebaseCode b)
  | .branch c a b => .branch (c.rename (Fin.castAdd 2)) (rebaseCode a) (rebaseCode b)
  | .loop c a => .loop (c.rename (Fin.castAdd 2)) (rebaseCode a)
  | .rand d s => .rand (d.castAdd 2) (s.castAdd 2)

/-- The embedded registers and memory window represent the original data. -/
structure WindowMatches (base L : ℕ) (x : Data r) (y : Data (r + 2)) : Prop where
  regs : ∀ i : Fin r, y.regs (i.castAdd 2) = x.regs i
  mem : ∀ a < L, y.mem (base + a) = x.mem a
  base_eq : y.regs windowBase = base

namespace WindowMatches

variable {base L : ℕ} {x : Data r} {y : Data (r + 2)}

private theorem set (h : WindowMatches base L x y) (i : Fin r) (v : ℕ) :
    WindowMatches base L (x.set i v) (y.set (i.castAdd 2) v) := by
  refine ⟨?_, h.mem, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simp [Data.set]
    · have hc : j.castAdd 2 ≠ i.castAdd 2 := fun he => hji (Fin.ext (congrArg (fun a : Fin (r + 2) => a.val) he))
      simpa [Data.set, hji, hc] using h.regs j
  · simpa [Data.set, (castAdd_ne_base i).symm] using h.base_eq

private theorem temp (h : WindowMatches base L x y) (v : ℕ) :
    WindowMatches base L x (y.set windowAddress v) := by
  exact ⟨fun i => by simpa [Data.set, castAdd_ne_address] using h.regs i,
    h.mem, by simpa [Data.set, base_ne_address] using h.base_eq⟩

private theorem write (h : WindowMatches base L x y) (a v : ℕ) :
    WindowMatches base L (x.write a v) (y.write (base + a) v) := by
  refine ⟨h.regs, ?_, h.base_eq⟩
  intro j hj
  by_cases he : j = a
  · subst j
    simp [Data.write]
  · have hh : base + j ≠ base + a := by omega
    simpa [Data.write, he, hh] using h.mem j hj

private theorem holds (h : WindowMatches base L x y) (c : Cond r) :
    (c.rename (Fin.castAdd 2)).Holds y ↔ c.Holds x := by
  cases c <;> simp only [Cond.rename, Cond.Holds, h.regs]

end WindowMatches

private theorem execBounded_rebaseOp {W base L : ℕ} {o : Op Basis.standard r}
    {x x' : Data r} {y : Data (r + 2)}
    (hb : o.BoundedAccess L x) (he : o.eval W x = some x')
    (hfit : base + L ≤ 2 ^ W) (hxy : WindowMatches base L x y) :
    ∃ y', ExecBounded W (base + L) (rebaseOp o) y y' 2 ∧ WindowMatches base L x' y' ∧
      ∀ a, a < base ∨ base + L ≤ a → y'.mem a = y.mem a := by
  have addressStep (a : Fin r) (ha : x.regs a < L) :
      ExecBounded W (base + L) (.op (.bin .add windowAddress windowBase (a.castAdd 2)))
        y (y.set windowAddress (base + x.regs a)) 1 := by
    have hAddr : Fits W (base + x.regs a) := (Nat.add_lt_add_left ha _).trans_le hfit
    simpa only [BinOp.eval, hxy.regs, hxy.base_eq] using
      (ExecBounded.bin (f := .add) (x := y) (d := windowAddress) (i := windowBase)
        (j := a.castAdd 2) (by simpa only [BinOp.eval, hxy.regs, hxy.base_eq] using hAddr))
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.1 he
    exact ⟨_, (ExecBounded.const hv).mono (by decide), hxy.set d v, fun _ _ => rfl⟩
  | copy d s =>
    simp only [Op.eval, Option.some.injEq] at he
    subst x'
    refine ⟨_, ?_, hxy.set d (x.regs s), fun _ _ => rfl⟩
    simpa only [rebaseOp, Op.rename, hxy.regs s] using
      (ExecBounded.copy (w := W) (L := base + L) (B := Basis.standard) (d := d.castAdd 2)
        (s := s.castAdd 2) (x := y)).mono (by decide : 1 ≤ 2)
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.1 he
    have hargs : y.regs ∘ (Fin.castAdd 2 ∘ args) = x.regs ∘ args := by
      funext i
      exact hxy.regs (args i)
    exact ⟨_, (ExecBounded.alu (by rw [hargs]; exact hf) hv).mono (by decide),
      hxy.set d v, fun _ _ => rfl⟩
  | load d a =>
    simp only [Op.eval, Option.some.injEq] at he
    subst x'
    have ha : x.regs a < L := hb
    let z := y.set windowAddress (base + x.regs a)
    have hz : WindowMatches base L x z := hxy.temp _
    have hzAddr : z.regs windowAddress = base + x.regs a := by simp [z, Data.set]
    have hload : ExecBounded (B := Basis.standard) W (base + L) (.op (.load (d.castAdd 2) windowAddress))
        z (z.set (d.castAdd 2) (x.mem (x.regs a))) 1 := by
      simpa only [hzAddr, hz.mem _ ha] using
        (ExecBounded.load (w := W) (B := Basis.standard) (d := d.castAdd 2) (x := z)
          (show z.regs windowAddress < base + L by rw [hzAddr]; omega))
    exact ⟨_, (addressStep a ha).seq hload, hz.set d _, fun _ _ => rfl⟩
  | store a s =>
    simp only [Op.eval, Option.some.injEq] at he
    subst x'
    have ha : x.regs a < L := hb
    let z := y.set windowAddress (base + x.regs a)
    have hz : WindowMatches base L x z := hxy.temp _
    have hzAddr : z.regs windowAddress = base + x.regs a := by simp [z, Data.set]
    have hstore : ExecBounded (B := Basis.standard) W (base + L) (.op (.store windowAddress (s.castAdd 2)))
        z (z.write (base + x.regs a) (x.regs s)) 1 := by
      simpa only [hzAddr, hz.regs s] using
        (ExecBounded.store (w := W) (B := Basis.standard) (s := s.castAdd 2) (x := z)
          (show z.regs windowAddress < base + L by rw [hzAddr]; omega))
    refine ⟨_, (addressStep a ha).seq hstore, hz.write _ _, ?_⟩
    intro j hj
    have hne : j ≠ base + x.regs a := by omega
    exact Function.update_of_ne hne _ _

private theorem execBoundedExact_rebase {W base L steps : ℕ} {c : Code Basis.standard r}
    {x x' : Data r} (he : ExecBoundedExact W L c x x' steps)
    (hfit : base + L ≤ 2 ^ W) {y : Data (r + 2)} (hxy : WindowMatches base L x y) :
    ∃ y', ExecBounded W (base + L) (rebaseCode c) y y' (2 * steps) ∧
      WindowMatches base L x' y' ∧
      ∀ a, a < base ∨ base + L ≤ a → y'.mem a = y.mem a := by
  induction he generalizing y with
  | op hb ho => exact execBounded_rebaseOp hb ho hfit hxy
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih₁ hxy
    obtain ⟨z', hz', hz'm, hz'f⟩ := ih₂ hzm
    exact ⟨z', (hz.seq hz').mono (by omega), hz'm, fun a ha => (hz'f a ha).trans (hzf a ha)⟩
  | branch_pos hp _ ih =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih hxy
    exact ⟨z, (ExecBounded.branch_pos ((hxy.holds _).2 hp) hz).mono (by omega), hzm, hzf⟩
  | branch_neg hp _ ih =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih hxy
    exact ⟨z, (ExecBounded.branch_neg (fun h => hp ((hxy.holds _).1 h)) hz).mono (by omega),
      hzm, hzf⟩
  | loop_exit hp =>
    exact ⟨y, (ExecBounded.loop_exit (fun h => hp ((hxy.holds _).1 h))).mono (by omega),
      hxy, fun _ _ => rfl⟩
  | loop_iter hp _ _ ih₁ ih₂ =>
    obtain ⟨z, hz, hzm, hzf⟩ := ih₁ hxy
    obtain ⟨z', hz', hz'm, hz'f⟩ := ih₂ hzm
    exact ⟨z', (ExecBounded.loop_iter ((hxy.holds _).2 hp) hz hz').mono (by omega),
      hz'm, fun a ha => (hz'f a ha).trans (hzf a ha)⟩

/-- Run a bounded routine in the window `[base, base + L)`, preserving caller memory
outside it. Each access costs one extra address addition. -/
theorem execBounded_rebase {W base L T : ℕ} {c : Code Basis.standard r} {x x' : Data r}
    (he : ExecBounded W L c x x' T) (hfit : base + L ≤ 2 ^ W)
    {y : Data (r + 2)} (hxy : WindowMatches base L x y) :
    ∃ y', ExecBounded W (base + L) (rebaseCode c) y y' (2 * T) ∧
      WindowMatches base L x' y' ∧
      ∀ a, a < base ∨ base + L ≤ a → y'.mem a = y.mem a := by
  obtain ⟨steps, hsteps, hex⟩ := he
  obtain ⟨y', hy', hm, hframe⟩ := execBoundedExact_rebase hex hfit hxy
  exact ⟨y', hy'.mono (Nat.mul_le_mul_left 2 hsteps), hm, hframe⟩

end DesignPIR.Lib.RAddr
