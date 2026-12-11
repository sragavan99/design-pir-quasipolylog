import DesignPIR.Defs.MultiServer

/-! Seed relabeling and one-bit answers for the PIR compilers. -/

namespace DesignPIR.Lib.Compilers

open Finset

/-- If a coalition is private, relabeling the seeds makes its queries at two targets agree. -/
theorem exists_coalition_seed_equiv {n s t : ℕ} (P : PIRScheme n s) (hP : P.TPrivate t)
    (K : Finset (Fin s)) (hK : K.card ≤ t) (i i' : Fin n) :
    ∃ e : P.Seed ≃ P.Seed, P.coalitionQuery K i = P.coalitionQuery K i' ∘ e := by
  classical
  let f := P.coalitionQuery K i
  let g := P.coalitionQuery K i'
  have hcard (v : (b : K) → Bits (P.qlen b)) :
      Fintype.card {ω // f ω = v} = Fintype.card {ω // g ω = v} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hP K hK i i' v
  let ef (v : (b : K) → Bits (P.qlen b)) : {ω // f ω = v} ≃ {ω // g ω = v} :=
    Fintype.equivOfCardEq (hcard v)
  exact ⟨Equiv.ofFiberEquiv ef, funext fun ω => (ef (f ω) ⟨ω, rfl⟩).2.symm⟩

/-- One-server privacy gives a seed relabeling that matches that server's queries. -/
theorem exists_query_seed_equiv {n s : ℕ} (P : PIRScheme n s) (hP : P.TPrivate 1)
    (b : Fin s) (i i' : Fin n) :
    ∃ e : P.Seed ≃ P.Seed, ∀ ω, (P.query i ω).2 b = (P.query i' (e ω)).2 b := by
  obtain ⟨e, he⟩ := exists_coalition_seed_equiv P hP {b} (by simp) i i'
  exact ⟨e, fun ω => congrFun (congrFun he ω) (⟨b, by simp⟩ : ({b} : Finset (Fin s)))⟩

/-- Matching each server's queries by a seed relabeling proves one-server privacy. -/
theorem tPrivate_one_of_seed_equiv {n s : ℕ} (P : PIRScheme n s)
    (h : ∀ (b : Fin s) (i i' : Fin n), ∃ e : P.Seed ≃ P.Seed,
      ∀ ω, (P.query i ω).2 b = (P.query i' (e ω)).2 b) : P.TPrivate 1 := by
  classical
  intro K hK i i' v
  by_cases hn : K.Nonempty
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hK (Finset.card_pos.mpr hn))
    obtain ⟨e, he⟩ := h b i i'
    have hcoal (ω : P.Seed) : P.coalitionQuery {b} i ω = P.coalitionQuery {b} i' (e ω) := by
      funext a
      have ha : a = ⟨b, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp a.2)
      rw [ha]
      exact he ω
    exact Finset.card_equiv e (by simp [hcoal])
  · have hcoal (j : Fin n) (ω : P.Seed) : P.coalitionQuery K j ω = v :=
      funext fun a => (hn ⟨a, a.2⟩).elim
    simp only [hcoal]

/-- A scheme with one-bit replies and reconstruction by summing them. -/
def bitScheme {n s : ℕ} (Seed : Type) [Fintype Seed] [Nonempty Seed]
    (qlen : Fin s → ℕ) (qu : Fin n → Seed → (b : Fin s) → Bits (qlen b))
    (ans : (b : Fin s) → Bits n → Bits (qlen b) → F2) : PIRScheme n s where
  Seed := Seed
  State := Unit
  qlen := qlen
  alen := fun _ => 1
  query i ω := ((), qu i ω)
  answer b db q := fun _ => ans b db q
  reconstruct _ a := ∑ b, ∑ j, a b j

theorem bitScheme_xorReconstruction {n s : ℕ} (Seed : Type) [Fintype Seed] [Nonempty Seed]
    (qlen : Fin s → ℕ) (qu : Fin n → Seed → (b : Fin s) → Bits (qlen b))
    (ans : (b : Fin s) → Bits n → Bits (qlen b) → F2) :
    (bitScheme Seed qlen qu ans).XorReconstruction :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem bitScheme_correct {n s : ℕ} (Seed : Type) [Fintype Seed] [Nonempty Seed]
    (qlen : Fin s → ℕ) (qu : Fin n → Seed → (b : Fin s) → Bits (qlen b))
    (ans : (b : Fin s) → Bits n → Bits (qlen b) → F2)
    (h : ∀ db i ω, ∑ b, ans b db (qu i ω b) = db i) :
    (bitScheme Seed qlen qu ans).Correct (pirTask n) := by
  intro db i ω
  simpa only [bitScheme, Fin.sum_univ_one, pirTask] using h db i ω

theorem bitScheme_linearAnswers {n s : ℕ} (Seed : Type) [Fintype Seed] [Nonempty Seed]
    (qlen : Fin s → ℕ) (qu : Fin n → Seed → (b : Fin s) → Bits (qlen b))
    (ans : (b : Fin s) → Bits n → Bits (qlen b) → F2)
    (h : ∀ b q, IsLinearMap F2 fun db => ans b db q) : (bitScheme Seed qlen qu ans).LinearAnswers := by
  intro b q
  exact LinearMap.isLinear (LinearMap.pi fun _ : Fin 1 => (h b q).mk' _)

/-- Taking a fixed dot product of a linear reply remains linear in the database. -/
theorem isLinearMap_answer_dotProduct {n s : ℕ} (P : PIRScheme n s)
    (hP : P.LinearAnswers) (b : Fin s) (q : Bits (P.qlen b)) (mask : Bits (P.alen b)) :
    IsLinearMap F2 (fun db => dotProduct mask (P.answer b db q)) := by
  exact ((dotProductBilin F2 F2 mask).comp ((hP b q).mk' _)).isLinear

end DesignPIR.Lib.Compilers
