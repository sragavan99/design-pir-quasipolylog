import DesignPIR.Defs.TPrivate
import DesignPIR.Lib.Tasks.Shift

/-! The product-task specialization to PIR and the seed bound for the three-leaf tree. -/

namespace DesignPIR.Lib.TPrivate

open Finset

/-- Extend a database by zero from the embedded records to all words. -/
def extendDatabase {Alphabet : Type} [DecidableEq Alphabet] {n w : ℕ}
    (e : Fin n ↪ (Fin w → Alphabet)) : Bits n →ₗ[F2] ((Fin w → Alphabet) → F2) where
  toFun x z := ∑ i, if e i = z then x i else 0
  map_add' x y := by
    funext z
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by by_cases h : e i = z <;> simp [h])
  map_smul' a x := by
    funext z
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by by_cases h : e i = z <;> simp [h])

theorem product_task_extendDatabase {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {n w : ℕ} (hw : 1 ≤ w) (e : Fin n ↪ (Fin w → Alphabet)) (db : Bits n) (i : Fin n) :
    productTask Alphabet w Unit hw (fun _ => extendDatabase e) db
      (fun _ => pointSelectors (e i)) () = pirTask n db i := by
  simp only [productTask, Lib.Tasks.prod_pointSelectors, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∑ j, if e j = e i then db j else 0) = db i
  simp [e.injective.eq_iff]

theorem linear_answers_of_leaf_answers {r w n s : ℕ} {Tgt Val : Type} (L : LevelData r)
    (P : Scheme (Bits n) Tgt Val s) (ξ : Bits n →ₗ[F2] ((Fin w → L.RootAlphabet) → F2))
    (hLeaves : ∀ b, ∃ ℓ, L.LeafAnswers ξ P b ℓ) : P.LinearAnswers := by
  intro b q
  obtain ⟨ℓ, _, _, _, ae, arrays, hA⟩ := hLeaves b
  constructor
  · intro x y
    funext j
    obtain ⟨⟨κ, c⟩, rfl⟩ := ae.surjective j
    simp only [Pi.add_apply, hA, map_add, designAnswer, add_mul, Finset.sum_add_distrib]
  · intro a x
    funext j
    obtain ⟨⟨κ, c⟩, rfl⟩ := ae.surjective j
    simp only [Pi.smul_apply, hA, map_smul, designAnswer, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The left leaf and the two leaves of the right child, in that order. -/
abbrev threeLeafTree : ServerTree :=
  .node () .nil (.node () .nil .nil)

theorem three_leaf_seed_le {r w : ℕ} {DB Tgt Val : Type} (L : LevelData r) (hr : 2 ≤ r)
    (ξ : DB → (Fin w → L.RootAlphabet) → F2)
    (P : Scheme DB Tgt Val 3)
    (hLeaves : ∀ b : Fin 3, ∃ ℓ, threeLeafTree.leafDepth b = ℓ.val + 1 ∧ L.LeafAnswers ξ P b ℓ) :
    L.treeSeedBits threeLeafTree 0 ≤ ∑ b, P.qlen b := by
  have h0 : 0 < r := by omega
  have h1 : 1 < r := hr
  have query_eq (b : Fin 3) (ℓ : Fin r) (hd : threeLeafTree.leafDepth b = ℓ.val + 1) :
      P.qlen b = L.componentCount ℓ (Nat.le_of_lt ℓ.isLt) * L.queryCount ℓ := by
    obtain ⟨j, hj, ha⟩ := hLeaves b
    have heq : j = ℓ := Fin.ext (by omega)
    subst j
    exact ha.1
  have hLeft := query_eq 0 ⟨0, h0⟩ rfl
  have hRight := query_eq 1 ⟨1, h1⟩ rfl
  change _ ≤ ∑ b : Fin 3, P.qlen b
  rw [Fin.sum_univ_three]
  calc
    _ = P.qlen 0 + P.qlen 1 := by simp [hLeft, hRight, LevelData.treeSeedBits, h0, h1]
    _ ≤ _ := by omega

end DesignPIR.Lib.TPrivate
