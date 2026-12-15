import CslibFrontier.Computability.WordRAM.BoundedExec
import CslibFrontier.Computability.WordRAM.Subroutine

/-! # Address checks for straight-line tabulation fragments -/

namespace DesignPIR.Lib.RTables

set_option autoImplicit false

open Cslib.WordRAM

/-- The state after one standard operation, computed even if the word-size check would fault. -/
def stepData {r : ℕ} (W : ℕ) (x : Data r) : Op Basis.standard r → Data r
  | .const d v => x.set d v
  | .copy d s => x.set d (x.regs s)
  | .load d a => x.set d (x.mem (x.regs a))
  | .store a s => x.write (x.regs a) (x.regs s)
  | .alu (.bin f) d args => x.set d (f.eval (x.regs (args (0 : Fin 2))) (x.regs (args (1 : Fin 2))))
  | .alu .width d _ => x.set d W

theorem stepData_bin {r : ℕ} (W : ℕ) (x : Data r) (f : BinOp) (d a b : Fin r) :
    stepData W x (.bin f d a b) = x.set d (f.eval (x.regs a) (x.regs b)) := rfl

theorem stepData_width {r : ℕ} (W : ℕ) (x : Data r) (d : Fin r) :
    stepData W x (.width d) = x.set d W := rfl

theorem stepData_const {r : ℕ} (W : ℕ) (x : Data r) (d : Fin r) (v : ℕ) :
    stepData W x (.const d v) = x.set d v := rfl

theorem stepData_copy {r : ℕ} (W : ℕ) (x : Data r) (d s : Fin r) :
    stepData W x (.copy d s) = x.set d (x.regs s) := rfl

theorem stepData_load {r : ℕ} (W : ℕ) (x : Data r) (d a : Fin r) :
    stepData W x (.load d a) = x.set d (x.mem (x.regs a)) := rfl

theorem stepData_store {r : ℕ} (W : ℕ) (x : Data r) (a s : Fin r) :
    stepData W x (.store a s) = x.write (x.regs a) (x.regs s) := rfl

theorem boundedAccess_bin {r : ℕ} (L : ℕ) (x : Data r) (f : BinOp) (d a b : Fin r) :
    (Op.bin f d a b).BoundedAccess L x ↔ True := Iff.rfl

theorem boundedAccess_width {r : ℕ} (L : ℕ) (x : Data r) (d : Fin r) :
    (Op.width d).BoundedAccess L x ↔ True := Iff.rfl

theorem boundedAccess_const {r : ℕ} (L : ℕ) (x : Data r) (d : Fin r) (v : ℕ) :
    (Op.const (B := Basis.standard) d v).BoundedAccess L x ↔ True := Iff.rfl

theorem boundedAccess_copy {r : ℕ} (L : ℕ) (x : Data r) (d s : Fin r) :
    (Op.copy (B := Basis.standard) d s).BoundedAccess L x ↔ True := Iff.rfl

theorem boundedAccess_load {r : ℕ} (L : ℕ) (x : Data r) (d a : Fin r) :
    (Op.load (B := Basis.standard) d a).BoundedAccess L x ↔ x.regs a < L := Iff.rfl

theorem boundedAccess_store {r : ℕ} (L : ℕ) (x : Data r) (a s : Fin r) :
    (Op.store (B := Basis.standard) a s).BoundedAccess L x ↔ x.regs a < L := Iff.rfl

private theorem stepData_eq_of_eval {r W : ℕ} {x y : Data r} {o : Op Basis.standard r}
    (h : o.eval W x = some y) : stepData W x o = y := by
  cases o with
  | const => exact (Data.put_eq_some.mp h).2
  | copy => exact Option.some.inj h
  | load => exact Option.some.inj h
  | store => exact Option.some.inj h
  | alu f d args =>
    cases f with
    | bin f => exact (Data.put_eq_some.mp h).2
    | width =>
      simp only [Op.eval_alu] at h
      exact (Data.put_eq_some.mp h).2

/-- Compute the state at the end of an acyclic code fragment. Loops and randomized code have no
certificate from `segmentAddresses`. -/
def segmentData {r : ℕ} (W : ℕ) : Code Basis.standard r → Data r → Data r
  | .op o, x => stepData W x o
  | .seq c d, x => segmentData W d (segmentData W c x)
  | .branch cond c d, x => if cond.Holds x then segmentData W c x else segmentData W d x
  | .loop _ _, x | .rand _ _, x => x

theorem segment_regs_eq {r W : ℕ} {c : Code Basis.standard r} {x : Data r} {i : Fin r}
    (hp : c.Preserves i) : (segmentData W c x).regs i = x.regs i := by
  induction c generalizing x with
  | op o =>
    change o.dest ≠ some i at hp
    cases o with
    | const | copy | load =>
      apply Data.set_regs_of_ne
      intro h
      exact hp (congrArg some h.symm)
    | alu f _ _ =>
      cases f <;>
        (apply Data.set_regs_of_ne; intro h; exact hp (congrArg some h.symm))
    | store => rfl
  | seq _ _ ih₁ ih₂ =>
    exact (ih₂ hp.2).trans (ih₁ hp.1)
  | branch cond _ _ ih₁ ih₂ =>
    by_cases hc : cond.Holds x
    · simpa only [segmentData, ite_eq_left hc] using ih₁ (x := x) hp.1
    · simpa only [segmentData, ite_eq_right hc] using ih₂ (x := x) hp.2
  | loop | rand => rfl

/-- The addresses in an acyclic fragment, following the selected branch. -/
def segmentAddresses {r : ℕ} (W L : ℕ) : Code Basis.standard r → Data r → Prop
  | .op o, x => o.BoundedAccess L x
  | .seq c d, x => segmentAddresses W L c x ∧ segmentAddresses W L d (segmentData W c x)
  | .branch cond c d, x => if cond.Holds x then segmentAddresses W L c x else segmentAddresses W L d x
  | .loop _ _, _ | .rand _ _, _ => False

private theorem segment_exact {r W L m : ℕ} {c : Code Basis.standard r} {x y : Data r}
    (he : Exec W c x y m) (ha : segmentAddresses W L c x) :
    ExecBoundedExact W L c x y m ∧ segmentData W c x = y := by
  induction he with
  | op he => exact ⟨.op ha he, stepData_eq_of_eval he⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨he₁, h₁⟩ := ih₁ ha.1
    obtain ⟨he₂, h₂⟩ := ih₂ (h₁ ▸ ha.2)
    exact ⟨.seq he₁ he₂, by simp only [segmentData, h₁, h₂]⟩
  | branch_pos hc _ ih =>
    obtain ⟨he, h⟩ := ih (by simpa only [segmentAddresses, ite_eq_left hc] using ha)
    exact ⟨.branch_pos hc he, by simpa only [segmentData, ite_eq_left hc] using h⟩
  | branch_neg hc _ ih =>
    obtain ⟨he, h⟩ := ih (by simpa only [segmentAddresses, ite_eq_right hc] using ha)
    exact ⟨.branch_neg hc he, by simpa only [segmentData, ite_eq_right hc] using h⟩
  | loop_exit _ | loop_iter _ _ _ _ _ => exact ha.elim

/-- Any completed run used by the correctness proof has bounded addresses and satisfies the
given data postcondition. -/
def Checks {r : ℕ} (W L : ℕ) (c : Code Basis.standard r) (x : Data r)
    (Q : Data r → Prop) : Prop :=
  ∀ y m, Exec W c x y m → ExecBoundedExact W L c x y m ∧ Q y

namespace Checks

variable {r W L T : ℕ} {c d : Code Basis.standard r} {x y : Data r}
  {P Q : Data r → Prop}

theorem segment (ha : segmentAddresses W L c x) (hQ : Q (segmentData W c x)) :
    Checks W L c x Q := by
  intro y m he
  obtain ⟨hb, rfl⟩ := segment_exact he ha
  exact ⟨hb, hQ⟩

theorem segment_state (ha : segmentAddresses W L c x) :
    Checks W L c x (fun z => z = segmentData W c x) :=
  segment ha rfl

theorem of_bounded (he : ExecBounded W L c x y T) (hy : Q y) :
    Checks W L c x Q := by
  obtain ⟨m, -, h⟩ := he
  intro z n hz
  obtain ⟨rfl, rfl⟩ := hz.unique h.toExec
  exact ⟨h, hy⟩

theorem seq (hc : Checks W L c x P) (hd : ∀ y, P y → Checks W L d y Q) :
    Checks W L (.seq c d) x Q := by
  intro z m he
  cases he with
  | seq h₁ h₂ =>
    have ⟨he₁, hP⟩ := hc _ _ h₁
    have ⟨he₂, hQ⟩ := hd _ hP _ _ h₂
    exact ⟨he₁.seq he₂, hQ⟩

theorem mono (hc : Checks W L c x P) (hPQ : ∀ z, P z → Q z) :
    Checks W L c x Q := by
  intro z m he
  obtain ⟨hb, hz⟩ := hc z m he
  exact ⟨hb, hPQ z hz⟩

theorem frame (hc : Checks W L c x P) :
    Checks W L c x (fun z => P z ∧ ∀ i, c.Preserves i → z.regs i = x.regs i) := by
  intro z m he
  obtain ⟨hb, hz⟩ := hc z m he
  exact ⟨hb, hz, fun _ hi => he.regs_eq hi⟩

theorem at_execWithin (hc : Checks W L c x P) (he : ExecWithin W c x y T) :
    ExecBounded W L c x y T := by
  obtain ⟨m, hm, he⟩ := he
  exact ⟨m, hm, (hc y m he).1⟩

private theorem exec_split {m : ℕ} (he : Exec W (appendCode c d) x y m) :
    ∃ z n k, Exec W c x z n ∧ Exec W d z y k ∧ m = n + k := by
  induction c generalizing x m with
  | seq a b _ ih =>
    cases he with
    | seq ha hb =>
      obtain ⟨z, n, k, hb', hd, hsum⟩ := ih hb
      exact ⟨z, _, k, ha.seq hb', hd, by rw [hsum, Nat.add_assoc]⟩
  | op _ | branch _ _ _ _ _ | loop _ _ _ | rand _ _ =>
    cases he with
    | seq hc hd => exact ⟨_, _, _, hc, hd, rfl⟩

private theorem append_exact {z : Data r} {n k : ℕ}
    (hc : ExecBoundedExact W L c x y n) (hd : ExecBoundedExact W L d y z k) :
    ExecBoundedExact W L (appendCode c d) x z (n + k) := by
  induction c generalizing x n with
  | seq a b _ ih =>
    cases hc with
    | seq ha hb =>
      simpa only [appendCode, Nat.add_assoc] using ha.seq (ih hb)
  | op _ | branch _ _ _ _ _ | loop _ _ _ | rand _ _ => exact hc.seq hd

theorem append (hc : Checks W L c x P) (hd : ∀ y, P y → Checks W L d y Q) :
    Checks W L (appendCode c d) x Q := by
  intro z m he
  obtain ⟨y, n, k, he₁, he₂, rfl⟩ := exec_split he
  obtain ⟨hb₁, hP⟩ := hc y n he₁
  obtain ⟨hb₂, hQ⟩ := hd y hP z k he₂
  exact ⟨append_exact hb₁ hb₂, hQ⟩

theorem loop {cond : Cond r} {body : Code Basis.standard r}
    (hbody : ∀ x, P x → cond.Holds x → Checks W L body x P) (hx : P x) :
    Checks W L (.loop cond body) x P := by
  intro y m he
  generalize hcode : Code.loop cond body = c at he
  induction he with
  | loop_exit hc => cases hcode; exact ⟨.loop_exit hc, hx⟩
  | @loop_iter cond' body' x y z m n hc heb hel _ ih =>
    cases hcode
    have ⟨hb, hP⟩ := hbody x hx hc y m heb
    have ⟨hl, hf⟩ := ih hP rfl
    exact ⟨.loop_iter hc hb hl, hf⟩
  | op | seq | branch_pos | branch_neg => cases hcode

end Checks

end DesignPIR.Lib.RTables
