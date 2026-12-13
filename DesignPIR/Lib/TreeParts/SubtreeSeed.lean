import DesignPIR.Lib.TreeScheme.Subtree

/-! The seed length of a subtree with an arbitrary starting component count. -/

namespace DesignPIR.Lib.TreeParts

open TreeScheme

private theorem componentCount_dvd {r : ℕ} (L : LevelData r) (i : Fin r) (j : ℕ)
    (hij : i.val ≤ j) (hj : j ≤ r) :
    L.componentCount i.val i.isLt.le ∣ L.componentCount j hj := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hij ih =>
    have hcounts : L.componentCount (j + 1) hj =
        L.componentCount j (Nat.le_of_succ_le hj) * L.answerCount ⟨j, hj⟩ := by
      unfold LevelData.componentCount
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hcounts]
    exact dvd_mul_of_dvd_left (ih (Nat.le_of_succ_le hj)) _

/-- Scaling the component count at each node scales the total number of seed bits
by the same ratio. Each node's component count is divisible by the starting count. -/
theorem subtreeSeedBits_eq {r : ℕ} (L : LevelData r) (i : Fin r) (m : ℕ)
    (T : ServerTree) (j : ℕ) (hij : i.val ≤ j) :
    subtreeSeedBits L (subtreeComponentCount L i m) T j =
      m * (L.treeSeedBits T j / L.componentCount i.val i.isLt.le) := by
  let base := L.componentCount i.val i.isLt.le
  have hNode (k : ℕ) (hik : i.val ≤ k) :
      base ∣ (if h : k < r then L.componentCount k h.le * L.queryCount ⟨k, h⟩ else 0) ∧
      (if h : k < r then subtreeComponentCount L i m ⟨k, h⟩ * L.queryCount ⟨k, h⟩ else 0) =
        m * ((if h : k < r then L.componentCount k h.le * L.queryCount ⟨k, h⟩ else 0) / base) := by
    by_cases hk : k < r
    · have hdiv := componentCount_dvd L i k hik hk.le
      simp only [dite_eq_left hk, subtreeComponentCount]
      refine ⟨dvd_mul_of_dvd_left hdiv _, ?_⟩
      rw [mul_comm (L.componentCount k hk.le), Nat.mul_div_assoc _ hdiv]
      ac_rfl
    · simp [hk]
  have hTree : base ∣ L.treeSeedBits T j ∧
      subtreeSeedBits L (subtreeComponentCount L i m) T j = m * (L.treeSeedBits T j / base) := by
    induction T generalizing j with
    | nil => simp [LevelData.treeSeedBits, subtreeSeedBits]
    | node _ left right ihLeft ihRight =>
      obtain ⟨hNodeDvd, hNodeEq⟩ := hNode j hij
      obtain ⟨hLeftDvd, hLeftEq⟩ := ihLeft (j + 1) (by omega)
      obtain ⟨hRightDvd, hRightEq⟩ := ihRight (j + 1) (by omega)
      simp only [LevelData.treeSeedBits, subtreeSeedBits]
      refine ⟨dvd_add (dvd_add hNodeDvd hLeftDvd) hRightDvd, ?_⟩
      rw [hNodeEq, hLeftEq, hRightEq, Nat.add_div_of_dvd_left hRightDvd,
        Nat.add_div_of_dvd_left hLeftDvd, mul_add, mul_add]
  exact hTree.2

end DesignPIR.Lib.TreeParts
