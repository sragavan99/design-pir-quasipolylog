import DesignPIR.Statements.Tower
import DesignPIR.Defs.Truncation
import DesignPIR.Lib.BooleanCube.Designs
import DesignPIR.Lib.Pass.FiniteSum

/-! Support and difference bounds for a prefix of the Lagrange lowering schedule. -/

namespace DesignPIR.Lib.RTower

open Finset

private noncomputable def loweringSummand {w : ℕ} (choices : LagrangeFieldChoices) (ℓ : ℕ)
    (m : Finset (Fin w) × Finset (Finset (Fin w))) : MLPoly (Fin w) :=
  if h : m.1.card = ℓ ∧ 0 < ℓ then
    gapOneLoweringWith m.1 (h.1 ▸ h.2) (choices.lowering m.1.card) m.2
  else monomial m.1 m.2

private theorem lowering_step_eq_sum {w : ℕ}
    (choices : LagrangeFieldChoices) (ℓ : ℕ) (F : MLPoly (Fin w)) :
    lagrangeLoweringStepWith choices ℓ F =
      fun l y => ∑ m ∈ F.terms, loweringSummand choices ℓ m l y := by
  funext l y
  unfold lagrangeLoweringStepWith
  apply sum_congr rfl
  intro m _
  by_cases h : m.1.card = ℓ ∧ 0 < ℓ
  · rw [loweringSummand, dite_eq_left h, dite_eq_left h]
  · rw [loweringSummand, dite_eq_right h, dite_eq_right h]

private theorem gap_one_at_step (hGap : Statements.lem_gap_one)
    (choices : LagrangeFieldChoices) {w j ℓ : ℕ}
    {m : Finset (Fin w) × Finset (Finset (Fin w))}
    (h : m.1.card = ℓ ∧ 0 < ℓ) (hj : j < ℓ)
    (hcard : m.2.card = 2 ^ j) (hi : HasIsolatedPositions m.1 m.2) :
    let G := gapOneLoweringWith m.1 (h.1 ▸ h.2) (choices.lowering m.1.card) m.2
    diff G = diff (monomial m.1 m.2) ∧
    ∀ n ∈ G.terms, n.1 ⊂ m.1 ∧ n.2.card = m.2.card ∧
      ∃ v : m.2 → Finset (Fin w),
        univ.image v = n.2 ∧
        (∀ u : m.2, v u = u.1 ∨ ∃ p ∈ m.1, v u = insert p u.1) ∧
        ∀ (u : m.2) p,
          IsIsolatedPosition m.1 m.2 u.1 p → IsIsolatedPosition n.1 n.2 (v u) p := by
  have hg := hGap w m.1 m.2 (h.1 ▸ h.2) (choices.lowering m.1.card)
    (by rw [hcard]; exact Nat.one_le_pow _ _ (by decide))
    (by
      rw [hcard, h.1]
      have hp := Nat.pow_lt_pow_right (a := 2) (by decide) hj
      omega)
    hi
  exact ⟨hg.1, hg.2.2⟩

private theorem has_isolated_positions_of_gap_one {w : ℕ}
    {a b : Finset (Fin w)} {S T : Finset (Finset (Fin w))}
    (h : HasIsolatedPositions a S) (v : S → Finset (Fin w))
    (hv : univ.image v = T)
    (hp : ∀ (u : S) p, IsIsolatedPosition a S u.1 p → IsIsolatedPosition b T (v u) p) :
    HasIsolatedPositions b T := by
  intro u hu
  rw [← hv] at hu
  obtain ⟨s, _, rfl⟩ := mem_image.mp hu
  obtain ⟨p, hp'⟩ := h s s.property
  exact ⟨p, hp s p hp'⟩

/-- One simultaneous lowering preserves the design and term shape, decreases the answer cap
at the size being lowered, and increases the query cap by at most one. -/
theorem properties_lowering_step (hGap : Statements.lem_gap_one)
    (choices : LagrangeFieldChoices) {w j ℓ k : ℕ}
    (F : MLPoly (Fin w)) (hF : IsDesign F) (hq : F.HasQueryCap k)
    (ha : F.HasAnswerCap ℓ) (hj : j < ℓ)
    (hm : ∀ m ∈ F.terms, m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2) :
    let G := lagrangeLoweringStepWith choices ℓ F
    IsDesign G ∧ G.HasQueryCap (k + 1) ∧ G.HasAnswerCap (ℓ - 1) ∧
      ∀ m ∈ G.terms, m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2 := by
  intro G
  have hsum : G = fun l y => ∑ m ∈ F.terms, loweringSummand choices ℓ m l y :=
    lowering_step_eq_sum choices ℓ F
  have hdiff : diff G = diff F := by
    rw [hsum, Pass.diff_sum]
    calc
      _ = fun l y => ∑ m ∈ F.terms, diff (monomial m.1 m.2) l y := by
        funext l y
        apply sum_congr rfl
        intro m hm'
        by_cases h : m.1.card = ℓ ∧ 0 < ℓ
        · rw [loweringSummand, dite_eq_left h, (gap_one_at_step hGap choices h hj
            (hm m hm').1 (hm m hm').2).1]
        · rw [loweringSummand, dite_eq_right h]
      _ = diff F := by
        rw [← Pass.diff_sum]
        exact congrArg diff (BooleanCube.eq_sum_terms F).symm
  have hterms (m : Finset (Fin w) × Finset (Finset (Fin w))) (hm' : m ∈ G.terms) :
      (∀ u ∈ m.2, u.card ≤ k + 1) ∧ m.1.card ≤ ℓ - 1 ∧
        m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2 := by
    rw [hsum] at hm'
    obtain ⟨n, hn, hmn⟩ := Pass.mem_terms_of_sum F.terms (loweringSummand choices ℓ) hm'
    by_cases h : n.1.card = ℓ ∧ 0 < ℓ
    · rw [loweringSummand, dite_eq_left h] at hmn
      obtain ⟨hba, hcard, v, hv, hrows, hi⟩ :=
        (gap_one_at_step hGap choices h hj (hm n hn).1 (hm n hn).2).2 m hmn
      have hlt := card_lt_card hba
      refine ⟨?_, by omega, hcard.trans (hm n hn).1,
        has_isolated_positions_of_gap_one (hm n hn).2 v hv hi⟩
      intro u hu
      rw [← hv] at hu
      obtain ⟨s, _, rfl⟩ := mem_image.mp hu
      have hs := hq s (mem_biUnion.mpr ⟨n, hn, s.property⟩)
      rcases hrows s with hs' | ⟨p, _, hs'⟩
      · rw [hs']
        omega
      · rw [hs']
        exact (card_insert_le _ _).trans (Nat.add_le_add_right hs 1)
    · rw [loweringSummand, dite_eq_right h] at hmn
      have heq : m = n := by
        have hc := (mem_filter.mp hmn).2
        change (monomial n.1 n.2).coeff m.1 m.2 ≠ 0 at hc
        rw [BooleanCube.coeff_monomial] at hc
        by_contra hne
        exact hc (ite_eq_right hne)
      subst n
      have hac := ha m.1 (mem_image_of_mem Prod.fst hn)
      exact ⟨fun u hu => (hq u (mem_biUnion.mpr ⟨m, hn, hu⟩)).trans (Nat.le_succ _),
        by omega, hm m hn⟩
  refine ⟨hdiff.trans hF, ?_, ?_, fun m hm' => (hterms m hm').2.2⟩
  · intro u hu
    obtain ⟨m, hm', hmu⟩ := mem_biUnion.mp hu
    exact (hterms m hm').1 u hmu
  · intro a h
    obtain ⟨m, hm', rfl⟩ := mem_image.mp h
    exact (hterms m hm').2.1

/-- A prefix extended by one step lowers terms of the next scheduled answer size. -/
theorem apply_lagrange_lowerings_succ {w j steps : ℕ}
    (choices : LagrangeFieldChoices) (F : MLPoly (Fin w)) (hsteps : steps < j) :
    applyLagrangeLoweringsWith choices (j + 1) (steps + 1) F =
      lagrangeLoweringStepWith choices (2 * j + 1 - steps)
        (applyLagrangeLoweringsWith choices (j + 1) steps F) := by
  unfold applyLagrangeLoweringsWith
  rw [Nat.add_sub_cancel]
  have hlen : steps < (List.range' (j + 1 + 1) j).reverse.length := by
    simpa only [List.length_reverse, List.length_range'] using hsteps
  rw [List.take_succ_eq_append_getElem hlen, List.foldl_append,
    List.getElem_reverse, List.getElem_range'_1]
  simp only [List.length_range', List.foldl_cons, List.foldl_nil]
  congr 1
  omega

/-- The caps and term shape after every prefix of the scheduled lowerings. -/
theorem properties_apply_lagrange_lowerings (hGap : Statements.lem_gap_one)
    (choices : LagrangeFieldChoices) {w j k : ℕ}
    (F : MLPoly (Fin w)) (hF : IsDesign F)
    (hq : F.HasQueryCap k) (ha : F.HasAnswerCap (2 * j + 1))
    (hm : ∀ m ∈ F.terms, m.2.card = 2 ^ (j + 1) ∧ HasIsolatedPositions m.1 m.2)
    (steps : ℕ) (hsteps : steps ≤ j) :
    let G := applyLagrangeLoweringsWith choices (j + 1) steps F
    IsDesign G ∧ G.HasQueryCap (k + steps) ∧ G.HasAnswerCap (2 * j + 1 - steps) ∧
      ∀ m ∈ G.terms, m.2.card = 2 ^ (j + 1) ∧ HasIsolatedPositions m.1 m.2 := by
  induction steps with
  | zero =>
    simpa only [applyLagrangeLoweringsWith, List.take_zero, List.foldl_nil, Nat.add_zero,
      Nat.sub_zero] using And.intro hF (And.intro hq (And.intro ha hm))
  | succ steps ih =>
    dsimp only
    rw [apply_lagrange_lowerings_succ choices F (by omega : steps < j)]
    obtain ⟨hd, hq', ha', hm'⟩ := ih (Nat.le_of_succ_le hsteps)
    have h := properties_lowering_step hGap choices _ hd hq' ha'
      (show j + 1 < 2 * j + 1 - steps by omega) hm'
    simpa only [Nat.add_assoc, Nat.sub_sub] using h

/-- The step after this prefix lowers terms of the specified answer-set size. -/
theorem lagrangeStagePolynomial_loweringPrefix_succ {j ℓ : ℕ}
    (choices : LagrangeFieldChoices) (hlo : j + 1 ≤ ℓ) (hhi : ℓ ≤ 2 * j - 1) :
    lagrangeStagePolynomialWith choices j (loweringPrefix j ℓ + 1) =
      lagrangeLoweringStepWith choices ℓ
        (lagrangeStagePolynomialWith choices j (loweringPrefix j ℓ)) := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [lagrangeStagePolynomialWith]
    rw [apply_lagrange_lowerings_succ choices _ (by unfold loweringPrefix; omega)]
    congr 1
    unfold loweringPrefix
    omega

end DesignPIR.Lib.RTower
