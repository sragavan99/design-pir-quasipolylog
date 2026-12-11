import DesignPIR.Lib.Compilers.Common

/-! The three-server cyclic compiler. -/

namespace DesignPIR.Lib.Compilers

open Finset

private abbrev CyclicMask {n : ℕ} (P : PIRScheme n 3) := (b : Fin 3) → Bits (P.alen b)

private def cyclicLen {n : ℕ} (P : PIRScheme n 3) (b : Fin 3) : ℕ :=
  P.qlen b + P.qlen (b + 1) + P.alen b + P.alen (b + 1)

private def cyclicPacking {n : ℕ} (P : PIRScheme n 3) (b : Fin 3) :
    ((Bits (P.qlen b) × Bits (P.qlen (b + 1))) × Bits (P.alen b)) × Bits (P.alen (b + 1)) ≃
      Bits (cyclicLen P b) :=
  let first := (Fin.appendEquiv (P.qlen b) (P.qlen (b + 1))).prodCongr (Equiv.refl _)
  let second := first.trans (Fin.appendEquiv (P.qlen b + P.qlen (b + 1)) (P.alen b))
  (second.prodCongr (Equiv.refl _)).trans (Fin.appendEquiv
    (P.qlen b + P.qlen (b + 1) + P.alen b) (P.alen (b + 1)))

private def cyclicQuery {n : ℕ} (P : PIRScheme n 3) (c : P.State → CyclicMask P)
    (i : Fin n) (ω : P.Seed × CyclicMask P) (b : Fin 3) : Bits (cyclicLen P b) :=
  let qu := P.query i ω.1
  cyclicPacking P b (((qu.2 b, qu.2 (b + 1)), c qu.1 b + ω.2 b), ω.2 (b + 1))

private def cyclicAnswer {n : ℕ} (P : PIRScheme n 3) (b : Fin 3) (db : Bits n)
    (q : Bits (cyclicLen P b)) : F2 :=
  let u := (cyclicPacking P b).symm q
  dotProduct u.1.2 (P.answer b db u.1.1.1) +
    dotProduct u.2 (P.answer (b + 1) db u.1.1.2)

private noncomputable def cyclicScheme {n : ℕ} (P : PIRScheme n 3)
    (c : P.State → CyclicMask P) : PIRScheme n 3 :=
  bitScheme (P.Seed × CyclicMask P) (cyclicLen P) (cyclicQuery P c) (cyclicAnswer P)

private theorem cyclic_correct {n : ℕ} (P : PIRScheme n 3) (hP : P.Correct (pirTask n))
    (c : P.State → CyclicMask P)
    (hc : ∀ st x, P.reconstruct st x = ∑ b, ∑ j, c st b j * x b j) :
    (cyclicScheme P c).Correct (pirTask n) := by
  apply bitScheme_correct
  intro db i ω
  let q := P.query i ω.1
  let a := fun b => P.answer b db (q.2 b)
  let term := fun b => dotProduct (ω.2 b) (a b)
  have hsum : (∑ b : Fin 3, term (b + 1)) = ∑ b : Fin 3, term b :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) term
  change (∑ b, cyclicAnswer P b db (cyclicQuery P c i ω b)) = db i
  simp only [cyclicAnswer, cyclicQuery, Equiv.symm_apply_apply, add_dotProduct, sum_add_distrib]
  change (∑ b, dotProduct (c q.1 b) (a b)) + (∑ b, term b) + (∑ b, term (b + 1)) = _
  rw [hsum, add_assoc, ZModModule.add_self, add_zero]
  change (∑ b, ∑ j, c q.1 b j * a b j) = _
  rw [← hc]
  exact hP db i ω.1

private theorem cyclic_private {n : ℕ} (P : PIRScheme n 3) (hP : P.TPrivate 2)
    (c : P.State → CyclicMask P) : (cyclicScheme P c).TPrivate 1 := by
  classical
  apply tPrivate_one_of_seed_equiv
  intro b i i'
  have hnext : b + 1 ≠ b := by
    intro h
    have h' : b + 1 = b + 0 := h.trans (add_zero b).symm
    exact (by decide : (1 : Fin 3) ≠ 0) (add_left_cancel h')
  let K : Finset (Fin 3) := {b, b + 1}
  obtain ⟨e, he⟩ := exists_coalition_seed_equiv P hP K (by simp [K, hnext.symm]) i i'
  have hquery (ω : P.Seed) :
      (P.query i ω).2 b = (P.query i' (e ω)).2 b ∧
      (P.query i ω).2 (b + 1) = (P.query i' (e ω)).2 (b + 1) :=
    ⟨congrFun (congrFun he ω) (⟨b, by simp [K]⟩ : K),
      congrFun (congrFun he ω) (⟨b + 1, by simp [K]⟩ : K)⟩
  let delta (ω : P.Seed) := c (P.query i ω).1 b - c (P.query i' (e ω)).1 b
  let shift (ω : P.Seed) : CyclicMask P ≃ CyclicMask P :=
    Equiv.addRight (Pi.single b (delta ω))
  refine ⟨(Equiv.prodCongrRight shift).trans (e.prodCongr (Equiv.refl _)), ?_⟩
  intro ⟨ω, m⟩
  change cyclicQuery P c i (ω, m) b = cyclicQuery P c i' (e ω, shift ω m) b
  have hdelta : c (P.query i' (e ω)).1 b + (m b + delta ω) =
      c (P.query i ω).1 b + m b := by
    dsimp only [delta]
    abel
  simp only [cyclicQuery, (hquery ω).1, (hquery ω).2, shift, Equiv.coe_addRight,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hnext, add_zero, hdelta]

private theorem cyclic_linearAnswers {n : ℕ} (P : PIRScheme n 3) (hP : P.LinearAnswers)
    (c : P.State → CyclicMask P) : (cyclicScheme P c).LinearAnswers := by
  apply bitScheme_linearAnswers
  intro b q
  let u := (cyclicPacking P b).symm q
  exact (((isLinearMap_answer_dotProduct P hP b u.1.1.1 u.1.2).mk' _) +
    ((isLinearMap_answer_dotProduct P hP (b + 1) u.1.1.2 u.2).mk' _)).isLinear

/-- The cyclic compiler gives private one-bit replies from a two-private three-server scheme. -/
theorem cyclic_compile (n : ℕ) (P : PIRScheme n 3) (hP : P.Correct (pirTask n))
    (hpriv : P.TPrivate 2) (hrec : P.LinearReconstruction) :
    ∃ Q : PIRScheme n 3, Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
      Nonempty (Q.Seed ≃ P.Seed × ((b : Fin 3) → Bits (P.alen b))) ∧
      (P.LinearAnswers → Q.LinearAnswers) ∧
      ∀ b : Fin 3, Q.qlen b = P.qlen b + P.qlen (b + 1) + P.alen b + P.alen (b + 1) := by
  classical
  choose c hc using hrec
  exact ⟨cyclicScheme P c, cyclic_correct P hP c hc, cyclic_private P hpriv c,
    bitScheme_xorReconstruction _ _ _ _, ⟨Equiv.refl _⟩, fun h => cyclic_linearAnswers P h c,
    fun _ => rfl⟩

end DesignPIR.Lib.Compilers
