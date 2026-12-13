import CslibFrontier.Computability.WordRAM.BoundedExec
import DesignPIR.Defs.WordRAM

/-! Select one of the fixed tree's leaf computations from the packed input header. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

private def leafCases {r : ℕ} (index scratch : Fin r) :
    ℕ → List (Code Basis.standard r) → Code Basis.standard r
  | _, [] => .op (.copy index index)
  | first, body :: rest =>
    .seq (.op (.const scratch first))
      (.branch (.eq index scratch) body (leafCases index scratch (first + 1) rest))

/-- Read server number from the frozen header and execute its fixed leaf computation. -/
def dispatchLeafCode {r s : ℕ} (index scratch : Fin r)
    (body : Fin s → Code Basis.standard r) : Code Basis.standard r :=
  .seq (.op (.const scratch 2)) <|
  .seq (.op (.load index scratch)) <|
       leafCases index scratch 0 (List.ofFn body)

private theorem leafCases_execBounded {W L r : ℕ} (index scratch : Fin r) (hne : index ≠ scratch)
    (bodies : List (Code Basis.standard r)) {b first i T : ℕ} (hi : i < bodies.length)
    (hb : b = first + i) (hfit : Fits W b) {x : Data r}
    (hidx : x.regs index = b) (Q : Data r → Prop)
    (hbody : ∀ a : Data r, a.mem = x.mem → a.regs index = b → a.regs scratch = b →
      (∀ j, j ≠ index → j ≠ scratch → a.regs j = x.regs j) →
      ∃ y, ExecBounded W L bodies[i] a y T ∧ Q y) :
    ∃ y, ExecBounded W L (leafCases index scratch first bodies) x y (3 * i + 2 + T) ∧ Q y := by
  induction bodies generalizing first i x with
  | nil => simp at hi
  | cons head tail ih =>
    let a := x.set scratch first
    have ha : ExecBounded W L (.op (.const scratch first) : Code Basis.standard r) x a 1 :=
      ExecBounded.const (hfit.of_le (by omega))
    have hai : a.regs index = b := by simp [a, Data.set, hne, hidx]
    have has : a.regs scratch = first := by simp [a, Data.set]
    have haf (j : Fin r) (hj : j ≠ scratch) : a.regs j = x.regs j := by simp [a, Data.set, hj]
    cases i with
    | zero =>
      have heq : first = b := by omega
      obtain ⟨y, hy, hQ⟩ := hbody a rfl hai (has.trans heq) (fun j _ hj => haf j hj)
      have hc : (Cond.eq index scratch).Holds a := by simpa [Cond.Holds, hai, has] using heq.symm
      change ExecBounded W L head a y T at hy
      exact ⟨y, (ha.seq (hy.branch_pos hc)).mono (by omega), hQ⟩
    | succ i =>
      have hi' : i < tail.length := by simpa using hi
      have hb' : b = first + 1 + i := by omega
      have hc : ¬(Cond.eq index scratch).Holds a := by simp [Cond.Holds, hai, has]; omega
      obtain ⟨y, hy, hQ⟩ := ih hi' hb' hai (fun z hm h₁ h₂ hf =>
        hbody z hm h₁ h₂ (fun j hj hj' => (hf j hj hj').trans (haf j hj')))
      exact ⟨y, (ha.seq (hy.branch_neg hc)).mono (by omega), hQ⟩

/-- Dispatch costs at most three instructions per earlier leaf, plus four for its
own branch and the input header. Both dispatch registers hold the server number when
the selected computation starts, with the other registers still zero. -/
theorem dispatch_leaf_code_execBounded {W L r s T n : ℕ} (index scratch : Fin r)
    (hne : index ≠ scratch) (body : Fin s → Code Basis.standard r) (b : Fin s) (input : List ℕ)
    (hfit : Fits W (max 2 b.val)) (hL : 2 < L) (Q : Data r → Prop)
    (hbody : ∀ a : Data r, a.mem = (Data.init (n :: b.val :: input) : Data r).mem →
      a.regs index = b.val → a.regs scratch = b.val →
      (∀ j, j ≠ index → j ≠ scratch → a.regs j = 0) →
      ∃ y, ExecBounded W L (body b) a y T ∧ Q y) :
    ∃ y, ExecBounded W L (dispatchLeafCode index scratch body)
        (.init (n :: b.val :: input)) y (3 * b.val + 4 + T) ∧ Q y := by
  let x : Data r := .init (n :: b.val :: input)
  let a := x.set scratch 2
  let c := a.set index b.val
  have ha : ExecBounded W L (.op (.const scratch 2) : Code Basis.standard r) x a 1 :=
    ExecBounded.const (hfit.of_le (le_max_left ..))
  have has : a.regs scratch = 2 := by simp [a, Data.set]
  have hc : ExecBounded W L (.op (.load index scratch) : Code Basis.standard r) a c 1 := by
    simpa [x, a, c, Data.set, Data.init] using
      (ExecBounded.load (B := Basis.standard) (w := W) (d := index) (x := a) (a := scratch)
        (by rwa [has]))
  have hidx : c.regs index = b.val := by simp [c, Data.set]
  have hi : b.val < (List.ofFn body).length := by simp
  obtain ⟨y, hy, hQ⟩ := leafCases_execBounded index scratch hne (List.ofFn body)
    (first := 0) hi (Nat.zero_add _).symm (hfit.of_le (le_max_right ..)) hidx Q
    (fun z hm h₁ h₂ hf => by
      have hz : ∀ i, i ≠ index → i ≠ scratch → z.regs i = 0 := by
        intro i hi hs
        rw [hf i hi hs]
        simp [c, a, x, Data.set, hi, hs]
      simpa using hbody z hm h₁ h₂ hz)
  exact ⟨y, (ha.seq (hc.seq hy)).mono (by omega), hQ⟩

private def resetDispatchCode {r : ℕ} (index scratch : Fin r) : Code Basis.standard r :=
  .seq (.op (.const index 0)) (.op (.const scratch 0))

/-- Dispatch to a body that expects the unmodified initial state. -/
def dispatchLeafFromInitCode {r s : ℕ} (index scratch : Fin r) (body : Fin s → Code Basis.standard r) :
    Code Basis.standard r :=
  dispatchLeafCode index scratch (fun b => (resetDispatchCode index scratch).seq (body b))

/-- Clear the two dispatch registers before invoking the selected verified leaf body. -/
theorem dispatch_leaf_from_init_execBounded {W L r s T n : ℕ} (index scratch : Fin r)
    (hne : index ≠ scratch) (body : Fin s → Code Basis.standard r) (b : Fin s) (input : List ℕ)
    (hfit : Fits W (max 2 b.val)) (hL : 2 < L) (Q : Data r → Prop)
    (hbody : ∃ y, ExecBounded W L (body b) (.init (n :: b.val :: input)) y T ∧ Q y) :
    ∃ y, ExecBounded W L (dispatchLeafFromInitCode index scratch body)
        (.init (n :: b.val :: input)) y (3 * b.val + 6 + T) ∧ Q y := by
  let start : Data r := .init (n :: b.val :: input)
  obtain ⟨y, hy, hQ⟩ := hbody
  obtain ⟨z, hz, hzQ⟩ := dispatch_leaf_code_execBounded index scratch hne
    (fun k => (resetDispatchCode index scratch).seq (body k)) b input hfit hL Q
    (T := 2 + T) (fun a hmem _ _ hreg => by
      let p := a.set index 0
      let q := p.set scratch 0
      have hp : ExecBounded W L (.op (.const index 0) : Code Basis.standard r) a p 1 :=
        ExecBounded.const (fits_zero W)
      have hq : ExecBounded W L (.op (.const scratch 0) : Code Basis.standard r) p q 1 :=
        ExecBounded.const (fits_zero W)
      have he : q = start := by
        apply Data.ext
        · funext i
          by_cases hi : i = index
          · subst i
            simp [q, p, start, Data.set, hne]
          by_cases hs : i = scratch
          · subst i
            simp [q, start, Data.set]
          simp [q, p, start, Data.set, hi, hs, hreg i hi hs]
        · exact hmem
      rw [he] at hq
      exact ⟨y, (hp.seq hq).seq hy, hQ⟩)
  exact ⟨z, hz.mono (by omega), hzQ⟩

private theorem exec_exists_address_bound {W r T : ℕ} {code : Code Basis.standard r}
    {x y : Data r} (he : Exec W code x y T) : ∃ L, ExecBoundedExact W L code x y T := by
  induction he with
  | @op o x y he =>
    cases o with
    | load d a | store a d => exact ⟨x.regs a + 1, .op (Nat.lt_succ_self _) he⟩
    | _ => exact ⟨0, .op trivial he⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨L₁, h₁⟩ := ih₁
    obtain ⟨L₂, h₂⟩ := ih₂
    exact ⟨max L₁ L₂, .seq (h₁.mono_bound (le_max_left ..)) (h₂.mono_bound (le_max_right ..))⟩
  | branch_pos hc _ ih =>
    obtain ⟨L, h⟩ := ih
    exact ⟨L, .branch_pos hc h⟩
  | branch_neg hc _ ih =>
    obtain ⟨L, h⟩ := ih
    exact ⟨L, .branch_neg hc h⟩
  | loop_exit hc => exact ⟨0, .loop_exit hc⟩
  | loop_iter hc _ _ ih₁ ih₂ =>
    obtain ⟨L₁, h₁⟩ := ih₁
    obtain ⟨L₂, h₂⟩ := ih₂
    exact ⟨max L₁ L₂, .loop_iter hc (h₁.mono_bound (le_max_left ..)) (h₂.mono_bound (le_max_right ..))⟩

/-- The same leaf dispatcher also composes with an execution specified only by its time. -/
theorem dispatch_leaf_from_init_execWithin {W r s T n : ℕ} (index scratch : Fin r)
    (hne : index ≠ scratch) (body : Fin s → Code Basis.standard r) (b : Fin s) (input : List ℕ)
    (hfit : Fits W (max 2 b.val)) (Q : Data r → Prop)
    (hbody : ∃ y, ExecWithin W (body b) (.init (n :: b.val :: input)) y T ∧ Q y) :
    ∃ y, ExecWithin W (dispatchLeafFromInitCode index scratch body)
        (.init (n :: b.val :: input)) y (3 * b.val + 6 + T) ∧ Q y := by
  obtain ⟨y, ⟨steps, hsteps, he⟩, hy⟩ := hbody
  obtain ⟨L, hL⟩ := exec_exists_address_bound he
  obtain ⟨z, hz, hzQ⟩ := dispatch_leaf_from_init_execBounded index scratch hne body b input hfit
    ((show 2 < 3 by decide).trans_le (le_max_right L 3)) Q
    ⟨y, (hL.mono_bound (le_max_left L 3)).within.mono hsteps, hy⟩
  exact ⟨z, hz.toExecWithin, hzQ⟩

end DesignPIR.Lib.TreeServers
