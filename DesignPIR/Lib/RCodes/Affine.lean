import DesignPIR.Lib.CodeCors.Affine

open private keyEquiv from DesignPIR.Lib.CodeCors.DPF

/-! Affine-plane query tuples and their code and DPF compilations. -/

namespace DesignPIR.Lib.RCodes

open CodeCors Finset

open Classical in
/-- Compile the common answer as the codeword, with the PIR query distribution as the
decoder distribution. An injective two-coordinate shift gives affine two-plane queries. -/
theorem exists_affine_code_maps {n M : ℕ} (hn : 2 ≤ n) (P : PIRScheme n 4)
    (hc : P.Correct (pirTask n)) (hp : P.TPrivate 1) (hl : P.LinearAnswers)
    (hx : P.XorReconstruction) (answer : Bits n → Bits M → F2)
    (ha : P.HasCommonBitAnswer M answer) (hu : P.UniformQueries)
    (server : Fin 4 ≃ Bits 2) (offset : P.Seed → Bits M) (L : Fin n → Bits 2 →ₗ[F2] Bits M)
    (hi : ∀ i, Function.Injective (L i))
    (hQ : ∀ b, P.qlen b = M)
    (hq : ∀ i ω b, (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + L i (server b))
    (compiler : Statements.lem_smooth_code_compile) :
    ∃ (C : Bits n →ₗ[F2] (Bits M → F2)) (d : XorDecoder C 4 (by omega) (by decide) inferInstance),
      (∀ db q, C db q = answer db q) ∧ d.Exact ∧ d.PerfectlySmooth ∧
      (∀ i ν, d.dist i ν = ((univ.filter fun ω =>
        (fun b => (P.query i ω).2 b ∘ Fin.cast (hQ b).symm) = ν).card : ENNReal) /
          Fintype.card P.Seed) ∧
      ∀ i, ∃ V : Submodule F2 (Bits M), Module.finrank F2 V = 2 ∧
        ∀ ν ∈ (d.dist i).support, ∃ u : Bits M, Set.range ν = {v | v - u ∈ V} := by
  obtain ⟨hl', hq', d, hd, hs, hf⟩ :=
    (compiler n 4 P hn (by decide) hc hp hl hx).2 M answer ha hu
  refine ⟨hl'.mk' _, d, fun _ _ => rfl, hd, hs, hf, fun i => ⟨(L i).range, ?_, ?_⟩⟩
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

/-- Compile a binary point function using scaled query shifts, with key encoding and
evaluation on unit databases exposed. -/
theorem exists_affine_binary_dpf_maps {n M : ℕ} (hn : 1 ≤ n) (P : PIRScheme n 4)
    (hc : P.Correct (pirTask n)) (hx : P.XorReconstruction) (answer : Bits n → Bits M → F2)
    (ha : P.HasCommonBitAnswer M answer)
    (server : Fin 4 ≃ Bits 2) (offset : P.Seed ≃ Bits M) (L : Fin n → Bits 2 →ₗ[F2] Bits M)
    (hQ : ∀ b, P.qlen b = M)
    (hq : ∀ i ω b, (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + L i (server b)) :
    ∃ (D : DPF n 4 F2 hn (by decide)) (seed : D.Seed ≃ Bits M)
      (key : (b : Fin 4) → D.keys b ≃ Bits M),
      D.Correct ∧ D.PerfectlySecure ∧
      (∀ b x, x.val = List.ofFn (key b x)) ∧
      (∀ i g ω b, key b (D.gen i g ω b) = seed ω + g • L i (server b)) ∧
      ∀ b x z, D.eval b x z = answer (Pi.single z 1) (key b x) := by
  let query (i : Fin n) (g : F2) (Y : Bits M) (b : Fin 4) := Y + g • L i (server b)
  let eval (_ : Fin 4) (q : Bits M) (z : Fin n) := answer (Pi.single z 1) q
  let D := dpfOfQueries hn (by decide) (fun _ : Fin 4 => M) query eval
  refine ⟨D, Equiv.refl _, fun _ => (keyEquiv M).symm, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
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
  · intro b x
    exact (congrArg Subtype.val ((keyEquiv M).apply_symm_apply x)).symm
  · intro i g ω b
    exact (keyEquiv M).symm_apply_apply (query i g ω b)

end DesignPIR.Lib.RCodes
