import DesignPIR.Lib.TwoClient.Projection
import DesignPIR.Lib.TwoClient.TableOrder
import DesignPIR.Lib.TreeClient.ColexOrder

/-! The client uses just the one word induced by the target in each table. -/

namespace DesignPIR.Lib.TwoClient

open Finset

theorem selector_vector_point {Alphabet X : Type} [DecidableEq Alphabet] [DecidableEq X]
    {D : Finset (Finset X)} (target : X → Alphabet) (c : TableCoordinate Alphabet D) :
    selectorVector (pointSelectors target) c =
      if c.2 = fun p => target p.val then 1 else 0 := by
  classical
  unfold selectorVector pointSelectors
  split_ifs with h
  · simp only [h, ite_true, Finset.prod_const_one]
  · have hp : ∃ p, c.2 p ≠ target p.val := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨p, hp⟩ := hp
    apply Finset.prod_eq_zero (Finset.mem_univ p)
    exact ite_eq_right hp

/-- The coordinate selected by a target in a given table. -/
noncomputable def selectedIndex {n cap : ℕ} (i : Fin n)
    (u : CappedPositions (lagrangeWidth (firstTreeStage n)) cap) :
    Fin (Fintype.card (TableCoordinate F2 (cappedDictionary (X := Fin (lagrangeWidth (firstTreeStage n))) cap))) :=
  let w := lagrangeWidth (firstTreeStage n)
  TwoBuild.tableCoord (cappedDictionary (X := Fin w) cap) TwoBuild.binaryLetter
    ⟨(dictionaryMaskEquiv w cap).symm u, fun p => TwoBuild.record n i p.val⟩

/-- On an encoded set, projection of the target gives the word part of the selected offset. -/
theorem selected_index_val {n cap base size : ℕ} {mem : ℕ → ℕ} (i : Fin n)
    (u : CappedPositions (lagrangeWidth (firstTreeStage n)) cap)
    (hu : TreeClient.MaskInArray base size mem u) :
    (selectedIndex i u).val =
      tableBoundary (lagrangeWidth (firstTreeStage n)) cap
        (setRank (lagrangeWidth (firstTreeStage n)) cap u).val +
      recordProjection i.val base mem size := by
  have hm (k : Fin u.val.card) :
      mem (base + k.val) = (u.val.orderIsoOfFin rfl k).val.val := by
    rw [hu.2 _ (hu.1.symm ▸ k.isLt.le)]
    simp only [TreeClient.sortedMaskArray, dite_eq_left k.isLt]
    rfl
  rw [hu.1, record_projection_eq_word_code i u.val hm]
  unfold selectedIndex
  rw [table_coord_val, Equiv.apply_symm_apply]
  rfl

/-- The first query is exactly the input seed. -/
theorem client_query_zero {n : ℕ} (i : Fin n) (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) :
    TwoBuild.clientQuery i seed 0 = seed := by
  funext k
  simp [TwoBuild.clientQuery]

/-- For each table the reconstruction selects one coordinate, the word induced by the target. -/
theorem client_reconstruct_eq_selected_sum {n : ℕ} (i : Fin n)
    (x : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))) :
    TwoBuild.clientReconstruct i x =
      ∑ u : CappedPositions (lagrangeWidth (firstTreeStage n)) (firstTreeStage n),
        (x 0 (selectedIndex i u) + x 1 (selectedIndex i u)) := by
  classical
  let j := firstTreeStage n
  let D := lagrangeAnswerDictionary j
  let e := dictionaryMaskEquiv (lagrangeWidth j) j
  have h (b : Fin 2) :
      (∑ c : TwoBuild.AnswerCoord j,
        x b (TwoBuild.answerCoord j c) * selectorVector (pointSelectors (TwoBuild.record n i)) c) =
      ∑ u : CappedPositions (lagrangeWidth j) j, x b (selectedIndex i u) := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ u : D, x b (TwoBuild.answerCoord j ⟨u, fun p => TwoBuild.record n i p.val⟩) := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [selector_vector_point, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rfl
      _ = _ := (e.symm.sum_comp fun u : D =>
        x b (TwoBuild.answerCoord j ⟨u, fun p => TwoBuild.record n i p.val⟩)).symm
  unfold TwoBuild.clientReconstruct
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  exact congrArg₂ HAdd.hAdd (h 0) (h 1)

end DesignPIR.Lib.TwoClient
