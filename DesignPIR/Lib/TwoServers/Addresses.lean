import CslibFrontier.Computability.WordRAM.BoundedExec
import DesignPIR.Defs.WordRAM

/-! # Address bounds under structured-code compilation -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM

private def SafeInstruction {B : Basis} {r : ℕ} (p : Program B r) (L : ℕ) (s : State r) : Prop :=
  ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data

private def SafeNext {B : Basis} {r : ℕ} (W L : ℕ) (p : Program B r) (s t : State r) : Prop :=
  Next W p s t ∧ SafeInstruction p L s

private theorem safe_of_jump {B : Basis} {r W L : ℕ} {p : Program B r} {s : State r}
    {pc : ℕ} (h : p[s.pc]? = some (.jump pc)) : SafeNext W L p s ⟨pc, s.data⟩ :=
  ⟨step_jump h, by simp [SafeInstruction, h]⟩

private theorem safe_of_branch_pos {B : Basis} {r W L : ℕ} {p : Program B r} {s : State r}
    {cond : Cond r} {pc : ℕ} (h : p[s.pc]? = some (.branch cond pc)) (hc : cond.Holds s.data) :
    SafeNext W L p s ⟨pc, s.data⟩ :=
  ⟨by simpa [Next, hc] using step_branch (w := W) (s := s) h, by simp [SafeInstruction, h]⟩

private theorem safe_of_branch_neg {B : Basis} {r W L : ℕ} {p : Program B r} {s : State r}
    {cond : Cond r} {pc : ℕ} (h : p[s.pc]? = some (.branch cond pc)) (hc : ¬cond.Holds s.data) :
    SafeNext W L p s ⟨s.pc + 1, s.data⟩ :=
  ⟨by simpa [Next, hc] using step_branch (w := W) (s := s) h, by simp [SafeInstruction, h]⟩

private theorem safe_assembly {B : Basis} {r W L m : ℕ} {p : Program B r} {c : Code B r}
    {x y : Data r} (h : ExecBoundedExact W L c x y m) {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) :
    Relation.ReflTransGen (SafeNext W L p) ⟨pc, x⟩ ⟨pc + c.size, y⟩ := by
  induction h generalizing pc with
  | op ha ho =>
      apply Relation.ReflTransGen.single
      exact ⟨step_op hp.head ho, by simpa [SafeInstruction, hp.head] using ha⟩
  | @seq c₁ c₂ x y z m n _ _ ih₁ ih₂ =>
      have h₁ := ih₁ hp.append_left
      have h₂ := ih₂ (pc := pc + c₁.size) (by simpa using hp.append_right)
      simpa [Code.size, Nat.add_assoc] using h₁.trans h₂
  | @branch_pos c pos neg x y n hc _ ih =>
      have hb := safe_of_branch_pos (W := W) (L := L) (s := ⟨pc, x⟩) hp.head hc
      have hp' := (hp.cons_tail.append_right (q₁ := neg.assemble (pc + 1))).cons_tail
      rw [Code.length_assemble, show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega] at hp'
      have hpos := ih hp'
      simpa [Code.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpos.head hb
  | @branch_neg c pos neg x y n hc _ ih =>
      have hb := safe_of_branch_neg (W := W) (L := L) (s := ⟨pc, x⟩) hp.head hc
      have hneg := ih (pc := pc + 1) hp.cons_tail.append_left
      have hj : SafeNext W L p ⟨pc + 1 + neg.size, y⟩ ⟨pc + neg.size + pos.size + 2, y⟩ :=
        safe_of_jump (by simpa using (hp.cons_tail.append_right (q₁ := neg.assemble (pc + 1))).head)
      simpa [Code.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hneg.head hb).tail hj
  | @loop_exit c body x hc =>
      have hb := safe_of_branch_neg (W := W) (L := L) (s := ⟨pc, x⟩) hp.head hc
      have hj : SafeNext W L p ⟨pc + 1, x⟩ ⟨pc + body.size + 3, x⟩ :=
        safe_of_jump hp.cons_tail.head
      simpa [Code.size, Nat.add_assoc] using (Relation.ReflTransGen.single hb).tail hj
  | @loop_iter c body x y z m n hc _ _ ihb ihl =>
      have hb := safe_of_branch_pos (W := W) (L := L) (s := ⟨pc, x⟩) hp.head hc
      have hbody := ihb (pc := pc + 2) (by
        simpa [Nat.add_assoc] using hp.cons_tail.cons_tail.append_left)
      have hj : SafeNext W L p ⟨pc + 2 + body.size, y⟩ ⟨pc, y⟩ :=
        safe_of_jump (by simpa using hp.cons_tail.cons_tail.append_right.head)
      exact ((hbody.head hb).tail hj).trans (ihl hp)

private theorem safe_of_certified_run {B : Basis} {r W L : ℕ} {p : Program B r} {s t : State r}
    {out : Fin r} (h : Relation.ReflTransGen (SafeNext W L p) s t)
    (hhalt : p[t.pc]? = some (.halt out)) :
    ∀ u, Relation.ReflTransGen (Next W p) s u → SafeInstruction p L u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro u hu
      obtain rfl | ⟨v, hv, _⟩ := hu.cases_head
      · simp [SafeInstruction, hhalt]
      · rw [Next, step_halt hhalt] at hv
        cases hv
  | @head s v hstep _ ih =>
      intro u hu
      obtain rfl | ⟨v', hv', hrest⟩ := hu.cases_head
      · exact hstep.2
      · have heq : v' = v := Outcome.next.inj (hv'.symm.trans hstep.1)
        exact ih u (heq ▸ hrest)

/-- A bounded structured execution bounds every memory address reached by its compiled program.
The final halt itself does not read or write memory. -/
theorem addressesBelow_of_execBoundedExact {r W L m : ℕ} {c : Code Basis.standard r}
    {input : List ℕ} {y : Data r} (h : ExecBoundedExact W L c (.init input) y m) (out : Fin r) :
    WordRAM.AddressesBelow W (c.program out) input L := by
  have hrun := safe_assembly (pc := 0) (p := c.program out) h
    (Program.Contains.self _).append_left
  have hhalt : (c.program out)[(0 + c.size)]? = some (.halt out) := by simp [Code.program]
  intro t n hreach
  have hrel : Relation.ReflTransGen (Next W (c.program out)) (.init input) t := by
    induction hreach with
    | refl => exact .refl
    | tail _ _ _ _ hnext ih => exact ih.tail hnext
  have hs := safe_of_certified_run hrun hhalt t hrel
  exact ⟨fun d a ha => hs (.load d a) ha, fun a v ha => hs (.store a v) ha⟩

end DesignPIR.Lib.TwoServers
