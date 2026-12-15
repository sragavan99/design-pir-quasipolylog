import DesignPIR.Lib.RTreeTime.LeafAddress
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Install the leaf tables in order in the single packed output. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts TreeServers

/-- The exact logical contents after installing the first `done` leaf tables. -/
def leafTablePrefix {n s : ℕ} (L : LeafTableLayout n s) (db : Bits n) (done : ℕ) :
    Bits L.storageLength := fun i =>
  let pos := finSigmaFinEquiv.symm i
  if pos.1.val < done then L.table pos.1 db pos.2 else 0

theorem leafTablePrefix_at_address {n s done : ℕ} (L : LeafTableLayout n s) (db : Bits n)
    (b : Fin s) (i : Fin (L.length b)) :
    leafTablePrefix L db done (L.address b i) =
      if b.val < done then L.table b db i else 0 := by
  unfold leafTablePrefix LeafTableLayout.address
  rw [Equiv.symm_apply_apply]

theorem leafTablePrefix_zero {n s : ℕ} (L : LeafTableLayout n s) (db : Bits n) :
    leafTablePrefix L db 0 = fun _ => 0 := by
  funext i
  simp [leafTablePrefix]

theorem leafTablePrefix_all {n s : ℕ} (L : LeafTableLayout n s) (db : Bits n) :
    leafTablePrefix L db s = L.concatenate db := by
  funext i
  simp [leafTablePrefix, LeafTableLayout.concatenate]

theorem leafTablePrefix_append {n s : ℕ} (L : LeafTableLayout n s) (db : Bits n) (b : Fin s) :
    overwritePackedRegion (leafTablePrefix L db b.val) (leafOffset L b) (L.table b db) =
      leafTablePrefix L db (b.val + 1) := by
  funext a
  obtain ⟨⟨v, i⟩, rfl⟩ := finSigmaFinEquiv.surjective a
  change overwritePackedRegion (leafTablePrefix L db b.val) (leafOffset L b) (L.table b db)
    (L.address v i) = leafTablePrefix L db (b.val + 1) (L.address v i)
  by_cases hv : v = b
  · subst v
    rw [copy_leaf_into_concatenation, concatenate_at_address, leafTablePrefix_at_address,
      ite_eq_left (Nat.lt_succ_self _)]
  · have hOutside : ¬ (leafOffset L b ≤ (L.address v i).val ∧
        (L.address v i).val < leafOffset L b + L.length b) := by
      rintro ⟨hlo, hhi⟩
      let j : Fin (L.length b) := ⟨(L.address v i).val - leafOffset L b, by omega⟩
      have he : L.address v i = L.address b j := by
        apply Fin.ext
        calc
          _ = leafOffset L b + j.val := by dsimp [j]; omega
          _ = _ := (leaf_address_val L b j).symm
      exact hv (congrArg Sigma.fst (finSigmaFinEquiv.injective he))
    unfold overwritePackedRegion
    rw [dite_eq_right hOutside, leafTablePrefix_at_address, leafTablePrefix_at_address]
    have h : v.val < b.val ↔ v.val < b.val + 1 := by
      have hne : v.val ≠ b.val := fun h => hv (Fin.ext h)
      omega
    simp only [h]

/-- Statically sequence the code for the leaves, in server order. -/
def leafSequence {r : ℕ} (scratch : Fin r) :
    (s : ℕ) → (Fin s → Code Basis.standard r) → Code Basis.standard r
  | 0, _ => .op (.copy scratch scratch)
  | s + 1, code => .seq (code 0) (leafSequence scratch s (fun b => code b.succ))

/-- Execute the statically ordered leaf code under one numerical memory bound. -/
theorem leafSequence_execBounded {r W B s : ℕ} (scratch : Fin r)
    (code : Fin s → Code Basis.standard r) (cost : Fin s → ℕ) (Q : ℕ → Data r → Prop)
    {x : Data r} (hx : Q 0 x)
    (h : ∀ b : Fin s, ∀ u, Q b.val u →
      ∃ v, ExecBounded W B (code b) u v (cost b) ∧ Q (b.val + 1) v) :
    ∃ y, ExecBounded W B (leafSequence scratch s code) x y ((∑ b, cost b) + 1) ∧ Q s y := by
  induction s generalizing Q x with
  | zero =>
    have hSame : x.set scratch (x.regs scratch) = x := by
      apply Data.ext
      · exact Function.update_eq_self _ _
      · rfl
    refine ⟨x, ?_, hx⟩
    simpa only [leafSequence, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add, hSame] using
      (ExecBounded.copy (B := Basis.standard) (w := W) (L := B) (x := x) (d := scratch) (s := scratch))
  | succ s ih =>
    obtain ⟨y, hy, hQ⟩ := h 0 x hx
    obtain ⟨z, hz, hEnd⟩ := ih (fun b => code b.succ) (fun b => cost b.succ)
      (fun i a => Q (i + 1) a) hQ (fun b a ha => h b.succ a ha)
    refine ⟨z, ?_, hEnd⟩
    simpa only [leafSequence, Fin.sum_univ_succ, Nat.add_assoc] using hy.seq hz

/-- A finished leaf call installs the next table, preserving any caller invariant. The
packed memory is then the concatenation when all calls have returned. -/
theorem prep_leaf_sequence_execBounded {r W B n s base : ℕ} (scratch : Fin r)
    (L : LeafTableLayout n s) (db : Bits n)
    (code : Fin s → Code Basis.standard r) (cost : Fin s → ℕ) (Q : ℕ → Data r → Prop)
    {x : Data r} (hx : Q 0 x) (hZero : Block.HoldsList base (pack W (fun _ : Fin L.storageLength => 0)) x.mem)
    (h : ∀ b : Fin s, ∀ u, Q b.val u →
      Block.HoldsList base (pack W (leafTablePrefix L db b.val)) u.mem →
      ∃ v, ExecBounded W B (code b) u v (cost b) ∧ Q (b.val + 1) v ∧
        Block.HoldsList base
          (pack W (overwritePackedRegion (leafTablePrefix L db b.val) (leafOffset L b) (L.table b db)))
          v.mem) :
    ∃ y, ExecBounded W B (leafSequence scratch s code) x y ((∑ b, cost b) + 1) ∧
      Q s y ∧ Block.HoldsList base (pack W (L.concatenate db)) y.mem := by
  let Inv (k : ℕ) (u : Data r) := Q k u ∧ Block.HoldsList base (pack W (leafTablePrefix L db k)) u.mem
  have hInit : Inv 0 x := ⟨hx, by rwa [leafTablePrefix_zero]⟩
  obtain ⟨y, hy, hQ, hDone⟩ := leafSequence_execBounded scratch code cost Inv hInit
    (fun b u hu => by
      obtain ⟨v, hv, hQ, hCopy⟩ := h b u hu.1 hu.2
      exact ⟨v, hv, hQ, by rwa [leafTablePrefix_append] at hCopy⟩)
  exact ⟨y, hy, hQ, by rwa [leafTablePrefix_all] at hDone⟩

end DesignPIR.Lib.RTreeTime
