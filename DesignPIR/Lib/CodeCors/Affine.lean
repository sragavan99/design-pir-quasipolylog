import DesignPIR.Statements.Codes
import DesignPIR.Lib.Legacy.Statements.Codes
import DesignPIR.Lib.CodeCors.DPF

/-! Affine-plane query tuples and their code and DPF compilations. -/

namespace DesignPIR.Lib.CodeCors

open Finset

/-- Apply each of the two shift coefficients to its designated block of coordinates. -/
def coordinateShift {M : ℕ} (block : Fin M → Fin 2) (shift : Bits M) : Bits 2 →ₗ[F2] Bits M where
  toFun a j := a (block j) * shift j
  map_add' a b := by
    funext j
    exact add_mul _ _ _
  map_smul' c a := by
    funext j
    exact mul_assoc _ _ _

theorem coordinateShift_injective {M : ℕ} (block : Fin M → Fin 2) (shift : Bits M)
    (h : ∀ r, ∃ j, block j = r ∧ shift j ≠ 0) :
    Function.Injective (coordinateShift block shift) := by
  intro a b hab
  funext r
  obtain ⟨j, hj, hne⟩ := h r
  have heq : a (block j) * shift j = b (block j) * shift j := congrFun hab j
  rw [hj] at heq
  exact mul_right_cancel₀ hne heq

theorem sum_answer_eq_bit {n s : ℕ} (P : PIRScheme n s) (h : ∀ b, P.alen b = 1)
    (b : Fin s) (db : Bits n) (q : Bits (P.qlen b)) :
    (∑ j, P.answer b db q j) = P.answer b db q (Fin.cast (h b).symm 0) := by
  rw [← Fin.sum_univ_one (f := fun j => P.answer b db q (Fin.cast (h b).symm j))]
  exact Fintype.sum_equiv (finCongr (h b)) _ _ fun _ => by simp

/-- The bit returned by the common answer map equals the answer on a cast query. -/
theorem query_answer_common {n s M : ℕ} (P : PIRScheme n s)
    (answer : Bits n → Bits M → F2)
    (h : P.HasCommonBitAnswer M answer) (hQ : ∀ b, P.qlen b = M)
    (hA : ∀ b, P.alen b = 1) (b : Fin s) (db : Bits n) (q : Bits (P.qlen b)) :
    P.answer b db q (Fin.cast (hA b).symm 0) = answer db (q ∘ Fin.cast (hQ b).symm) := by
  obtain ⟨hQ', hA', hAns⟩ := h
  have hc : (q ∘ Fin.cast (hQ b).symm) ∘ Fin.cast (hQ' b) = q := by
    funext j
    simp
  simpa only [hc] using hAns b db (q ∘ Fin.cast (hQ b).symm)

open Classical in
/-- A decoder that reads affine translates of an injective linear image of `Bits 2`
has supported query tuples spanning cosets of a two-dimensional subspace. -/
theorem exists_affine_code {n M : ℕ} (hn : 2 ≤ n) (P : PIRScheme n 4)
    (hc : P.Correct (pirTask n)) (hp : P.TPrivate 1) (hl : P.LinearAnswers)
    (hx : P.XorReconstruction) (answer : Bits n → Bits M → F2)
    (ha : P.HasCommonBitAnswer M answer) (hu : P.UniformQueries)
    (server : Fin 4 ≃ Bits 2) (offset : P.Seed → Bits M) (L : Fin n → Bits 2 →ₗ[F2] Bits M)
    (hi : ∀ i, Function.Injective (L i))
    (hQ : ∀ b, P.qlen b = M)
    (hq : ∀ i ω b, (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + L i (server b))
    (compiler : Statements.lem_smooth_code_compile) :
    ∃ (C : Bits n →ₗ[F2] (Bits M → F2)) (d : XorDecoder C 4 (by omega) (by decide) inferInstance),
      d.Exact ∧ d.PerfectlySmooth ∧
      ∀ i, ∃ V : Submodule F2 (Bits M), Module.finrank F2 V = 2 ∧
        ∀ ν ∈ (d.dist i).support, ∃ u : Bits M, Set.range ν = {v | v - u ∈ V} := by
  obtain ⟨hl', hq', d, hd, hs, hf⟩ :=
    (compiler n 4 P hn (by decide) hc hp hl hx).2 M answer ha hu
  refine ⟨hl'.mk' _, d, hd, hs, fun i => ⟨(L i).range, ?_, ?_⟩⟩
  · rw [← (LinearEquiv.ofInjective (L i) (hi i)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · intro ν hν
    have hν' : ∃ ω, (fun b => (P.query i ω).2 b ∘ Fin.cast (hq' b).symm) = ν := by
      by_contra! hh
      rw [PMF.mem_support_iff, hf] at hν
      have he : (univ.filter fun ω =>
          (fun b => (P.query i ω).2 b ∘ Fin.cast (hq' b).symm) = ν) = ∅ := by
        simp [hh]
      exact hν (by simp [he])
    obtain ⟨ω, hω⟩ := hν'
    have hForm (b : Fin 4) : ν b = offset ω + L i (server b) :=
      (congrFun hω b).symm.trans (hq i ω b)
    refine ⟨offset ω, ?_⟩
    ext v
    change (∃ b, ν b = v) ↔ v - offset ω ∈ (L i).range
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨server b, by simp [hForm]⟩
    · rintro ⟨a, ha⟩
      refine ⟨server.symm a, ?_⟩
      rw [hForm, Equiv.apply_symm_apply, ha, add_comm, sub_add_cancel]

/-- A common answer and translated uniformly seeded queries give one bit point keys. -/
theorem exists_affine_binary_dpf {n M : ℕ} (hn : 1 ≤ n) (P : PIRScheme n 4)
    (hc : P.Correct (pirTask n)) (hx : P.XorReconstruction) (answer : Bits n → Bits M → F2)
    (ha : P.HasCommonBitAnswer M answer)
    (server : Fin 4 ≃ Bits 2) (offset : P.Seed ≃ Bits M) (L : Fin n → Bits 2 →ₗ[F2] Bits M)
    (hQ : ∀ b, P.qlen b = M)
    (hq : ∀ i ω b, (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + L i (server b)) :
    ∃ D : DPF n 4 F2 hn (by decide), D.Correct ∧ D.PerfectlySecure ∧
      ∀ b i g ω, (D.gen i g ω b).val.length = M := by
  let query (i : Fin n) (g : F2) (Y : Bits M) (b : Fin 4) := Y + g • L i (server b)
  let eval (_ : Fin 4) (q : Bits M) (z : Fin n) := answer (Pi.single z 1) q
  refine ⟨dpfOfQueries hn (by decide) (fun _ : Fin 4 => M) query eval, ?_, ?_, ?_⟩
  · apply dpfOfQueries_correct
    intro i g Y z
    have hbit : ∀ x : F2, x = 0 ∨ x = 1 := by decide
    rcases hbit g with rfl | rfl
    · change (∑ b : Fin 4, answer (Pi.single z 1) (Y + (0 : F2) • L i (server b))) =
        pointFunction i 0 z
      simp only [zero_smul, add_zero, sum_const, card_univ, Fintype.card_fin]
      rw [show (4 : ℕ) = 2 + 2 by decide, add_nsmul, CharTwo.add_self_eq_zero]
      simp [pointFunction]
    · let ω := offset.symm Y
      have hY : offset ω = Y := offset.apply_symm_apply Y
      have heq (b : Fin 4) : query i 1 Y b = (P.query i ω).2 b ∘ Fin.cast (hQ b).symm := by
        rw [hq, hY]
        simp [query]
      change (∑ b : Fin 4, answer (Pi.single z 1) (query i 1 Y b)) = pointFunction i 1 z
      simp_rw [heq, ← query_answer_common P answer ha hQ hx.1]
      rw [xor_correct P hc hx]
      by_cases h : z = i
      · subst z
        simp [pointFunction]
      · simp [pointFunction, h, Ne.symm h]
  · apply dpfOfQueries_secure_of_seed_equiv
    intro b i i' g g'
    let e := (Equiv.addRight (g • L i (server b))).trans (Equiv.addRight (g' • L i' (server b))).symm
    exact ⟨e, fun Y => ((Equiv.addRight (g' • L i' (server b))).apply_symm_apply _).symm⟩
  · intro b i g ω
    exact dpfOfQueries_gen_length hn (by decide) (fun _ : Fin 4 => M) query eval i g ω b

end DesignPIR.Lib.CodeCors
