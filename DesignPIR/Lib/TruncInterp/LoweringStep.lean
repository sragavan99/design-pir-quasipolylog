import DesignPIR.Lib.TruncInterp.LoweringTerm
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower

/-! Summing the individual terms of a lowering step. -/

namespace DesignPIR.Lib.TruncInterp

open Finset

noncomputable section

private theorem evalAnswerCoefficient_gap_of_not_ssubset {w : ℕ} {E : Type} [Field E]
    (a b : Finset (Fin w)) (ha : 0 < a.card) (S : Finset (Finset (Fin w)))
    (y : EntryVector E (Fin w)) (hb : ¬ b ⊂ a)
    (hterms : ∀ m ∈ (gapOneLowering a ha S).terms, m.1 ⊂ a) :
    (gapOneLowering a ha S).evalAnswerCoefficient b y = 0 := by
  apply sum_eq_zero
  intro m hm
  obtain ⟨ht, hmb⟩ := mem_filter.mp hm
  exact (hb (hmb ▸ hterms m ht)).elim

private theorem evalAnswerCoefficient_loweringStep (hGap : Legacy.Statements.lem_gap_one)
    (j ℓ : ℕ) (hlo : j + 1 ≤ ℓ) (nodes : Finset (StageField j))
    (hnodes : nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1))
    (F : MLPoly (Fin (lagrangeWidth j)))
    (hF : ∀ m ∈ F.terms, m.2.card = 2 ^ j ∧ HasIsolatedPositions m.1 m.2)
    (b : Finset (Fin (lagrangeWidth j))) (hb : b.card < ℓ) (y : StageEntries j) :
    let data := loweringData nodes
    (lagrangeLoweringStep ℓ F).evalAnswerCoefficient b y = F.evalAnswerCoefficient b y +
      ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * F.evalAnswerCoefficient a (data.entryMap a s x y) := by
  classical
  intro data
  let A := univ.filter (fun a : Finset (Fin (lagrangeWidth j)) => b ⊂ a ∧ a.card = ℓ)
  let contribution (a : Finset (Fin (lagrangeWidth j))) (S : Finset (Finset (Fin (lagrangeWidth j)))) :=
    ∑ s ∈ b.powerset, ∑ x : data.nodes, data.weight a s x * ∏ u ∈ S, data.entryMap a s x y u
  have hℓ : 0 < ℓ := by omega
  have hcontrib (m : Finset (Fin (lagrangeWidth j)) × Finset (Finset (Fin (lagrangeWidth j))))
      (hm : m ∈ F.terms) :
      (if h : m.1.card = ℓ ∧ 0 < ℓ then gapOneLowering m.1 (h.1 ▸ h.2) m.2
        else monomial m.1 m.2).evalAnswerCoefficient b y =
        (if m.1 = b then ∏ u ∈ m.2, y u else 0) +
          ∑ a ∈ A, if m.1 = a then contribution a m.2 else 0 := by
    by_cases hmℓ : m.1.card = ℓ
    · have ha : 0 < m.1.card := hmℓ ▸ hℓ
      have hnotb : m.1 ≠ b := fun h => hb.ne (h ▸ hmℓ)
      have hcard := (hF m hm).1
      have hupper : m.2.card ≤ 2 ^ m.1.card - 1 := by
        rw [hcard, hmℓ]
        have hpow : 2 ^ j < (2 : ℕ) ^ ℓ := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      have hgap := hGap (lagrangeWidth j) m.1 m.2 ha
        (hcard ▸ Nat.one_le_two_pow) hupper (hF m hm).2
      have ht : m.1.card = ℓ ∧ 0 < ℓ := ⟨hmℓ, hℓ⟩
      simp only [dite_eq_left ht, ite_eq_right hnotb, zero_add]
      by_cases hsub : b ⊂ m.1
      · have hmA : m.1 ∈ A := mem_filter.mpr ⟨mem_univ _, hsub, hmℓ⟩
        rw [sum_eq_single_of_mem m.1 hmA (fun a _ ha => ite_eq_right (Ne.symm ha)), ite_eq_left rfl]
        exact evalAnswerCoefficient_gap_lowering m.1 b ha hsub m.2 hcard nodes
          (by rw [hcard, hmℓ, hnodes]; omega) y hgap.2.1
      · have hz : (∑ a ∈ A, if m.1 = a then contribution a m.2 else 0) = 0 := by
          apply sum_eq_zero
          intro a ham
          have hsa := (mem_filter.mp ham).2.1
          exact ite_eq_right (fun h => hsub (by rw [h]; exact hsa))
        rw [hz]
        exact evalAnswerCoefficient_gap_of_not_ssubset m.1 b ha m.2 y hsub
          (fun k hk => (hgap.2.2 k hk).1)
    · rw [dite_eq_right (fun h => hmℓ h.1), evalAnswerCoefficient_monomial]
      have hz : (∑ a ∈ A, if m.1 = a then contribution a m.2 else 0) = 0 := by
        apply sum_eq_zero
        intro a ham
        have hca := (mem_filter.mp ham).2.2
        exact ite_eq_right (fun h => hmℓ (by rw [h]; exact hca))
      rw [hz, add_zero]
  have hstep : lagrangeLoweringStep ℓ F = fun l z =>
      ∑ m ∈ F.terms, (if h : m.1.card = ℓ ∧ 0 < ℓ then gapOneLowering m.1 (h.1 ▸ h.2) m.2
        else monomial m.1 m.2) l z := by
    funext l z
    unfold lagrangeLoweringStep
    apply sum_congr rfl
    intro m _
    by_cases hm : m.1.card = ℓ ∧ 0 < ℓ
    · simp only [dite_eq_left hm]
    · simp only [dite_eq_right hm]
  rw [hstep]
  calc
    _ = ∑ m ∈ F.terms, ((if m.1 = b then ∏ u ∈ m.2, y u else 0) +
          (∑ a ∈ A, if m.1 = a then contribution a m.2 else 0)) := by
      rw [evalAnswerCoefficient_sum]
      exact sum_congr rfl hcontrib
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      · rw [MLPoly.evalAnswerCoefficient, sum_filter]
      · rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [← sum_filter]
        simp only [contribution, MLPoly.evalAnswerCoefficient, mul_sum]
        rw [sum_comm (s := F.terms.filter (fun m => m.1 = a))]
        apply sum_congr rfl
        intro s _
        rw [sum_comm]

theorem lowering_data_expansion (hGap : Legacy.Statements.lem_gap_one) (hTower : Legacy.Statements.lem_tower)
    (j ℓ : ℕ) (hlo : j + 1 ≤ ℓ) (hhi : ℓ ≤ 2 * j - 1)
    (nodes : Finset (StageField j)) (hnodes : nodes.card = 1 + (2 ^ j + 1) * (ℓ - 1))
    (b : Finset (Fin (lagrangeWidth j))) (hb : b.card < ℓ) (y : StageEntries j) :
    let data := loweringData nodes
    let steps := loweringPrefix j ℓ
    let before := lagrangeStagePolynomial j steps
    let after := lagrangeStagePolynomial j (steps + 1)
    after.evalAnswerCoefficient b y = before.evalAnswerCoefficient b y +
      ∑ a ∈ univ.filter (fun a => b ⊂ a ∧ a.card = ℓ),
        ∑ s ∈ b.powerset, ∑ x : data.nodes,
          data.weight a s x * before.evalAnswerCoefficient a (data.entryMap a s x y) := by
  dsimp only
  rw [lagrangeStagePolynomial_loweringPrefix_succ hlo hhi]
  have hj : 0 < j := by omega
  have hsteps : loweringPrefix j ℓ ≤ j - 1 := by unfold loweringPrefix; omega
  exact evalAnswerCoefficient_loweringStep hGap j ℓ hlo nodes hnodes _
    ((hTower j).2.2.2.2.1 hj _ hsteps) b hb y

end

end DesignPIR.Lib.TruncInterp
