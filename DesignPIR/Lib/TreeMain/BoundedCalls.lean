import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.Call

/-! Register-bank calls and counting loops with an address frontier. -/

namespace DesignPIR.Lib.TreeMain

open Cslib.WordRAM

/-- A register renaming preserves all accessed addresses as well as the step count. -/
theorem execBoundedExact_rename {B : Basis} {r s W L m : ℕ} {f : Fin r → Fin s}
    (hf : f.Injective) {c : Code B r} {x : Data s} {y : Data r}
    (h : ExecBoundedExact W L c (x.comap f) y m) :
    ExecBoundedExact W L (c.rename f) x (y.extend f x) m := by
  generalize hx : x.comap f = x₀ at h
  induction h generalizing x with
  | op hb ho =>
    subst hx
    exact .op (by cases ‹Op B r› <;> exact hb) (by rw [Op.eval_rename hf, ho]; rfl)
  | seq _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hx
    have h₂ := ih₂ (Data.comap_extend hf _ x)
    rw [Data.extend_extend hf] at h₂
    exact .seq h₁ h₂
  | branch_pos hc _ ih =>
    subst hx
    exact .branch_pos ((Cond.holds_rename _ _).2 hc) (ih rfl)
  | branch_neg hc _ ih =>
    subst hx
    exact .branch_neg (fun h => hc ((Cond.holds_rename _ _).1 h)) (ih rfl)
  | loop_exit hc =>
    subst hx
    rw [Data.extend_comap hf]
    exact .loop_exit (fun h => hc ((Cond.holds_rename _ _).1 h))
  | loop_iter hc _ _ ihb ihl =>
    subst hx
    have h₁ := ihb rfl
    have h₂ := ihl (Data.comap_extend hf _ x)
    rw [Data.extend_extend hf] at h₂
    exact .loop_iter ((Cond.holds_rename _ _).2 hc) h₁ h₂

/-- Run an exact frontier-bounded routine in a register bank, retaining its postcondition
and all registers outside the bank. -/
theorem execBoundedExact_rename_post {B : Basis} {r s W L m : ℕ} {f : Fin r → Fin s}
    (hf : f.Injective) {c : Code B r} {x : Data s} {Q : Data r → Prop}
    (h : ∃ y, ExecBoundedExact W L c (x.comap f) y m ∧ Q y) :
    ∃ y, ExecBoundedExact W L (c.rename f) x y m ∧ Q (y.comap f) ∧
      ∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, hQ⟩ := h
  refine ⟨y.extend f x, execBoundedExact_rename hf hy, (Data.comap_extend hf y x).symm ▸ hQ, ?_⟩
  exact fun i hi => Function.extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact hi j hj)

/-- Run a frontier-bounded routine with a step allowance in a register bank. -/
theorem execBounded_rename_post {B : Basis} {r s W L T : ℕ} {f : Fin r → Fin s}
    (hf : f.Injective) {c : Code B r} {x : Data s} {Q : Data r → Prop}
    (h : ∃ y, ExecBounded W L c (x.comap f) y T ∧ Q y) :
    ∃ y, ExecBounded W L (c.rename f) x y T ∧ Q (y.comap f) ∧
      ∀ i, (∀ j, f j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, ⟨m, hm, hy⟩, hQ⟩ := h
  obtain ⟨z, hz, hpost, hframe⟩ := execBoundedExact_rename_post hf ⟨y, hy, hQ⟩
  exact ⟨z, hz.within.mono hm, hpost, hframe⟩

/-- Count upwards to a fixed limit, maintaining the same address frontier throughout.
The allowance includes the loop control and final test. -/
theorem execBounded_loop_count {B : Basis} {r W L N T : ℕ} {index limit : Fin r}
    {body : Code B r} (P : ℕ → Data r → Prop)
    (hlimit : ∀ y, P (y.regs index) y → y.regs limit = N)
    (hbody : ∀ y, P (y.regs index) y → y.regs index < N →
      ∃ z, ExecBounded W L body y z T ∧ P (y.regs index + 1) z ∧
        z.regs index = y.regs index + 1)
    {x : Data r} (hle : x.regs index ≤ N) (hx : P (x.regs index) x) :
    ∃ y, ExecBounded W L (.loop (.lt index limit) body) x y
      ((N - x.regs index) * (T + 2) + 2) ∧ P N y ∧ y.regs index = N := by
  generalize heq : N - x.regs index = m
  induction m generalizing x with
  | zero =>
    have he : x.regs index = N := by omega
    have hstop : ¬ (Cond.lt index limit).Holds x := by rw [Cond.holds_lt, hlimit x hx, he]; exact lt_irrefl N
    refine ⟨x, ?_, he ▸ hx, he⟩
    simpa only [zero_mul, zero_add] using
      (ExecBounded.loop_exit (w := W) (L := L) (body := body) hstop)
  | succ m ih =>
    have hlt : x.regs index < N := by omega
    have hc : (Cond.lt index limit).Holds x := by rwa [Cond.holds_lt, hlimit x hx]
    obtain ⟨z, hz, hp, hi⟩ := hbody x hx hlt
    obtain ⟨y, hy, hyP, hyi⟩ := ih (x := z) (by omega) (by rwa [hi]) (by omega)
    exact ⟨y, (ExecBounded.loop_iter hc hz hy).mono (by rw [Nat.succ_mul]; omega), hyP, hyi⟩

end DesignPIR.Lib.TreeMain
