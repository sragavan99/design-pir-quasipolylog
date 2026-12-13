import DesignPIR.Lib.TwoClient.Selectors

/-! The partial results after visiting an initial segment of query or answer tables. -/

namespace DesignPIR.Lib.TwoClient

open Finset

/-- Seed translated only on the tables strictly before a colex rank. -/
noncomputable def queryPrefix {n : ℕ} (i : Fin n)
    (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (r : ℕ) : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))) := fun k =>
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let cap := lagrangeQueryCap j
  let c := (TwoBuild.queryCoord j).symm k
  seed k + if (setRank w cap (dictionaryMaskEquiv w cap c.1)).val < r ∧
    c.2 = fun p => TwoBuild.record n i p.val then 1 else 0

theorem query_prefix_zero {n : ℕ} (i : Fin n)
    (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) :
    queryPrefix i seed 0 = seed := by
  funext k
  simp [queryPrefix]

theorem query_prefix_full {n : ℕ} (i : Fin n)
    (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) :
    queryPrefix i seed (TreeClient.maskLength (lagrangeWidth (firstTreeStage n))
      (1 * lagrangeQueryCap (firstTreeStage n))) = TwoBuild.clientQuery i seed 1 := by
  funext k
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  simp only [queryPrefix, Fin.isLt, true_and, TwoBuild.clientQuery,
    ite_eq_right h1, selector_vector_point]

theorem query_prefix_succ {n : ℕ} (i : Fin n)
    (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (u : CappedPositions (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n))) :
    let r := (setRank (lagrangeWidth (firstTreeStage n)) (lagrangeQueryCap (firstTreeStage n)) u).val
    let k := selectedIndex i u
    queryPrefix i seed (r + 1) =
      Function.update (queryPrefix i seed r) k (queryPrefix i seed r k + 1) := by
  classical
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let cap := lagrangeQueryCap j
  let e : (lagrangeQueryDictionary j) ≃ CappedPositions w cap := dictionaryMaskEquiv w cap
  let r := (setRank w cap u).val
  let selected : Fin (Fintype.card (TwoBuild.QueryCoord j)) := selectedIndex i u
  change queryPrefix i seed (r + 1) = Function.update (queryPrefix i seed r)
    selected (queryPrefix i seed r selected + 1)
  let c₀ : TwoBuild.QueryCoord j := ⟨e.symm u, fun p => TwoBuild.record n i p.val⟩
  have hDecode : (TwoBuild.queryCoord j).symm selected = c₀ :=
    (TwoBuild.queryCoord j).symm_apply_apply c₀
  funext k
  by_cases hk : k = selected
  · subst k
    rw [Function.update_self]
    have hR : (setRank w cap (e c₀.1)).val = r := by simp only [r, c₀, Equiv.apply_symm_apply]
    change seed selected + (if
        (setRank w cap (e ((TwoBuild.queryCoord j).symm selected).1)).val < r + 1 ∧
          ((TwoBuild.queryCoord j).symm selected).2 = fun p => TwoBuild.record n i p.val
        then 1 else 0) =
      seed selected + (if
        (setRank w cap (e ((TwoBuild.queryCoord j).symm selected).1)).val < r ∧
          ((TwoBuild.queryCoord j).symm selected).2 = fun p => TwoBuild.record n i p.val
        then 1 else 0) + 1
    rw [hDecode]
    have hWord : c₀.2 = (fun p => TwoBuild.record n i p.val) := rfl
    simp [hR, hWord]
  · rw [Function.update_of_ne hk]
    let c := (TwoBuild.queryCoord j).symm k
    change seed k + (if (setRank w cap (e c.1)).val < r + 1 ∧
      c.2 = (fun p => TwoBuild.record n i p.val) then 1 else 0) =
      seed k + (if (setRank w cap (e c.1)).val < r ∧
        c.2 = (fun p => TwoBuild.record n i p.val) then 1 else 0)
    have hEquiv : ((setRank w cap (e c.1)).val < r + 1 ∧
        c.2 = (fun p => TwoBuild.record n i p.val)) ↔
        ((setRank w cap (e c.1)).val < r ∧
          c.2 = (fun p => TwoBuild.record n i p.val)) := by
      constructor
      · intro ⟨hr, hw⟩
        refine ⟨?_, hw⟩
        by_contra! hnr
        have hrEq : (setRank w cap (e c.1)).val = r := by omega
        have hSet : c.1 = e.symm u := e.injective (by
          rw [Equiv.apply_symm_apply]
          exact (setRank w cap).injective (Fin.ext hrEq))
        have hc : c = c₀ := by
          rcases c with ⟨a, b⟩
          change a = e.symm u at hSet
          dsimp only at hw
          cases hSet
          exact congrArg (fun z => (⟨e.symm u, z⟩ : TwoBuild.QueryCoord j)) hw
        apply hk
        exact ((TwoBuild.queryCoord j).apply_symm_apply k).symm.trans
          (congrArg (TwoBuild.queryCoord j) hc)
      · exact fun h => ⟨h.1.trans (Nat.lt_succ_self _), h.2⟩
    simp only [hEquiv]

/-- XOR of the selected entries from the answer tables strictly before a colex rank. -/
noncomputable def reconstructPrefix {n : ℕ} (i : Fin n)
    (x : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))))
    (r : ℕ) : F2 :=
  let j := firstTreeStage n
  let w := lagrangeWidth j
  ∑ u : CappedPositions w j, if (setRank w j u).val < r then
    x 0 (selectedIndex i u) + x 1 (selectedIndex i u) else 0

theorem reconstruct_prefix_zero {n : ℕ} (i : Fin n)
    (x : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))) :
    reconstructPrefix i x 0 = 0 := by
  simp [reconstructPrefix]

theorem reconstruct_prefix_full {n : ℕ} (i : Fin n)
    (x : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))) :
    reconstructPrefix i x (TreeClient.maskLength (lagrangeWidth (firstTreeStage n))
      (1 * firstTreeStage n)) = TwoBuild.clientReconstruct i x := by
  unfold reconstructPrefix
  simp only [Fin.isLt, ite_true]
  exact (client_reconstruct_eq_selected_sum i x).symm

theorem reconstruct_prefix_succ {n : ℕ} (i : Fin n)
    (x : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))))
    (u : CappedPositions (lagrangeWidth (firstTreeStage n)) (firstTreeStage n)) :
    let r := (setRank (lagrangeWidth (firstTreeStage n)) (firstTreeStage n) u).val
    let k := selectedIndex i u
    reconstructPrefix i x (r + 1) = reconstructPrefix i x r + (x 0 k + x 1 k) := by
  classical
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let r := (setRank w j u).val
  let weight (v : CappedPositions w j) := x 0 (selectedIndex i v) + x 1 (selectedIndex i v)
  change (∑ v, if (setRank w j v).val < r + 1 then weight v else 0) =
    (∑ v, if (setRank w j v).val < r then weight v else 0) + weight u
  have hs : (∑ v, if v = u then weight v else 0) = weight u := by simp
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v = u
  · subst v
    simp [r]
  · have hne : (setRank w j v).val ≠ r := fun he => h ((setRank w j).injective (Fin.ext he))
    have hlt : (setRank w j v).val < r + 1 ↔ (setRank w j v).val < r := by omega
    simp only [ite_eq_right h, add_zero, hlt]

/-- Adding bits in the binary field is XOR on their numerical values. -/
theorem f2_add_val_eq_xor (a b : F2) : (a + b).val = a.val ^^^ b.val := by
  rw [ZMod.val_add]
  have ha := a.val_lt
  have hb := b.val_lt
  interval_cases a.val <;> interval_cases b.val <;> decide

end DesignPIR.Lib.TwoClient
