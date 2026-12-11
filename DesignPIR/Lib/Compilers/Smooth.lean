import DesignPIR.Lib.Compilers.Common
import DesignPIR.Defs.Codes

/-! Exact and perfectly smooth codes from one-bit PIR replies. -/

namespace DesignPIR.Lib.Compilers

open Finset

private noncomputable def uniformPMF (Ω : Type) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ => (Fintype.card Ω : ENNReal)⁻¹) (by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

open Classical in
private theorem uniformPMF_map_apply {Ω Pos : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Pos) (p : Pos) :
    (uniformPMF Ω).map f p =
      ((univ.filter fun ω => f ω = p).card : ENNReal) / Fintype.card Ω := by
  classical
  calc
    _ = ∑ ω, if f ω = p then (Fintype.card Ω : ENNReal)⁻¹ else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact sum_congr rfl fun ω _ => by simp only [uniformPMF, PMF.ofFintype_apply, eq_comm]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem uniformPMF_map_equiv {Ω Pos : Type} [Fintype Ω] [Nonempty Ω] [Fintype Pos]
    (e : Ω ≃ Pos) (p : Pos) :
    (uniformPMF Ω).map e p = (Fintype.card Pos : ENNReal)⁻¹ := by
  classical
  have hf : (univ.filter fun ω => e ω = p) = {e.symm p} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_singleton, e.eq_symm_apply]
  rw [uniformPMF_map_apply, hf, card_singleton, Nat.cast_one, one_div, Fintype.card_congr e]

private def replyBit {n s : ℕ} (P : PIRScheme n s)
    (b : Fin s) (db : Bits n) (q : Bits (P.qlen b)) : F2 :=
  ∑ j, P.answer b db q j

private theorem replyBit_linear {n s : ℕ} (P : PIRScheme n s)
    (hLin : P.LinearAnswers) (b : Fin s) (q : Bits (P.qlen b)) :
    IsLinearMap F2 (fun db => replyBit P b db q) := by
  let f := (hLin b q).mk' _
  let g : Bits n →ₗ[F2] F2 := (∑ j : Fin (P.alen b), LinearMap.proj j).comp f
  have hg : (fun db => replyBit P b db q) = (g : Bits n → F2) := by
    funext db
    simp only [g, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      replyBit, f, IsLinearMap.mk'_apply]
  rw [hg]
  exact g.isLinear

private theorem sum_replyBit_eq {n s : ℕ} (P : PIRScheme n s)
    (hP : P.Correct (pirTask n)) (hXor : P.XorReconstruction)
    (db : Bits n) (i : Fin n) (ω : P.Seed) :
    (∑ b, replyBit P b db ((P.query i ω).2 b)) = db i := by
  have hc := hP db i ω
  rw [hXor.2] at hc
  exact hc

/-- Store the replies to the queries at one reference target, with one copy for each seed.
A target's queries are matched to these copies by a seed permutation for each server. A
uniform cyclic shift of the query order makes each decoder coordinate uniform. -/
theorem smooth_code_of_private {n s : ℕ} (P : PIRScheme n s) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hP : P.Correct (pirTask n)) (hpriv : P.TPrivate 1)
    (hLin : P.LinearAnswers) (hXor : P.XorReconstruction) :
    ∃ (C : Bits n →ₗ[F2] Bits (s * Fintype.card P.Seed))
      (d : XorDecoder C s hn hs (Fin.pos_iff_nonempty.mp (Nat.mul_pos hs Fintype.card_pos))),
      d.Exact ∧ d.PerfectlySmooth := by
  classical
  let _ : NeZero s := ⟨Nat.ne_of_gt hs⟩
  let _ : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
  let i₀ : Fin n := ⟨0, hn⟩
  choose matchSeed hmatch using fun b i => exists_query_seed_equiv P hpriv b i i₀
  let pos : Fin s × P.Seed ≃ Fin (s * Fintype.card P.Seed) :=
    Fintype.equivOfCardEq (by simp)
  let C := LinearMap.pi fun p =>
    (replyBit_linear P hLin (pos.symm p).1 ((P.query i₀ (pos.symm p).2).2 (pos.symm p).1)).mk' _
  let tuple (i : Fin n) (z : Fin s × P.Seed) (b : Fin s) :=
    pos (b + z.1, matchSeed (b + z.1) i z.2)
  let d : XorDecoder C s hn hs (Fin.pos_iff_nonempty.mp (Nat.mul_pos hs Fintype.card_pos)) :=
    ⟨fun i => (uniformPMF _).map (tuple i)⟩
  have hcode (db : Bits n) (b : Fin s) (i : Fin n) (ω : P.Seed) :
      C db (pos (b, matchSeed b i ω)) = replyBit P b db ((P.query i ω).2 b) := by
    change replyBit P (pos.symm (pos (b, matchSeed b i ω))).1 db
      ((P.query i₀ (pos.symm (pos (b, matchSeed b i ω))).2).2
        (pos.symm (pos (b, matchSeed b i ω))).1) = _
    rw [pos.symm_apply_apply, ← hmatch b i ω]
  refine ⟨C, d, ?_, ?_⟩
  · intro db i ν hν
    change ν ∈ ((uniformPMF _).map (tuple i)).support at hν
    obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hν
    change (∑ b, C db (pos (b + z.1, matchSeed (b + z.1) i z.2))) = _
    simp only [hcode]
    let f := fun b => replyBit P b db ((P.query i z.2).2 b)
    exact (Equiv.sum_comp (Equiv.addRight z.1) f).trans (sum_replyBit_eq P hP hXor db i z.2)
  · intro i b p
    change (((uniformPMF _).map (tuple i)).map (fun ν => ν b)) p = _
    rw [PMF.map_comp]
    let e := ((Equiv.addLeft b).prodCongr (Equiv.refl P.Seed)).trans
      ((Equiv.prodCongrRight fun a => matchSeed a i).trans pos)
    exact uniformPMF_map_equiv e p

private theorem cast_query_back {k m : ℕ} (h : k = m) (q : Bits k) :
    (q ∘ Fin.cast h.symm) ∘ Fin.cast h = q := by
  subst m
  rfl

private theorem replyBit_eq_common {n s M : ℕ} (P : PIRScheme n s)
    (answer : Bits n → Bits M → F2) (hQ : ∀ b, P.qlen b = M) (hA : ∀ b, P.alen b = 1)
    (ha : ∀ b db q, P.answer b db (q ∘ Fin.cast (hQ b)) (Fin.cast (hA b).symm 0) = answer db q)
    (b : Fin s) (db : Bits n) (q : Bits (P.qlen b)) :
    replyBit P b db q = answer db (q ∘ Fin.cast (hQ b).symm) := by
  rw [replyBit, ← ((finCongr (hA b)).symm.sum_comp (P.answer b db q)), Fin.sum_univ_one]
  have h := ha b db (q ∘ Fin.cast (hQ b).symm)
  rwa [cast_query_back] at h

open Classical in
/-- When queries already have a uniform common format, the common reply is the code and the
decoder directly reads the compiler input's query tuple. -/
theorem smooth_code_of_uniform {n s M : ℕ} (P : PIRScheme n s) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hP : P.Correct (pirTask n)) (hLin : P.LinearAnswers) (hXor : P.XorReconstruction)
    (answer : Bits n → Bits M → F2) (hcommon : P.HasCommonBitAnswer M answer)
    (hUnif : P.UniformQueries) :
    IsLinearMap F2 answer ∧
      ∃ (hQ : ∀ b, P.qlen b = M) (d : XorDecoder answer s hn hs inferInstance),
        d.Exact ∧ d.PerfectlySmooth ∧
        ∀ (i : Fin n) (ν : Fin s → Bits M), d.dist i ν =
          ((univ.filter fun ω =>
            (fun b => (P.query i ω).2 b ∘ Fin.cast (hQ b).symm) = ν).card : ENNReal) /
            Fintype.card P.Seed := by
  classical
  obtain ⟨hQ, hA, ha⟩ := hcommon
  let tuple (i : Fin n) (ω : P.Seed) (b : Fin s) := (P.query i ω).2 b ∘ Fin.cast (hQ b).symm
  let d : XorDecoder answer s hn hs inferInstance := ⟨fun i => (uniformPMF _).map (tuple i)⟩
  have hreply := replyBit_eq_common P answer hQ hA ha
  refine ⟨?_, hQ, d, ?_, ?_, ?_⟩
  · let b : Fin s := ⟨0, hs⟩
    let f (q : Bits M) := (replyBit_linear P hLin b (q ∘ Fin.cast (hQ b))).mk' _
    have heq : answer = (LinearMap.pi f : Bits n →ₗ[F2] Bits M → F2) := by
      funext db q
      change answer db q = replyBit P b db (q ∘ Fin.cast (hQ b))
      rw [hreply, cast_query_back (hQ b).symm]
    rw [heq]
    exact (LinearMap.pi f).isLinear
  · intro db i ν hν
    change ν ∈ ((uniformPMF _).map (tuple i)).support at hν
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hν
    change (∑ b, answer db ((P.query i ω).2 b ∘ Fin.cast (hQ b).symm)) = db i
    simp_rw [← hreply]
    exact sum_replyBit_eq P hP hXor db i ω
  · intro i b p
    change (((uniformPMF _).map (tuple i)).map (fun ν => ν b)) p = _
    rw [PMF.map_comp, uniformPMF_map_apply]
    have hp (ω : P.Seed) :
        tuple i ω b = p ↔ (P.query i ω).2 b = p ∘ Fin.cast (hQ b) := by
      constructor
      · intro h
        have he := congrArg (fun q : Bits M => q ∘ Fin.cast (hQ b)) h
        change ((P.query i ω).2 b ∘ Fin.cast (hQ b).symm) ∘ Fin.cast (hQ b) = _ at he
        rwa [cast_query_back] at he
      · intro h
        change (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = _
        rw [h, cast_query_back (hQ b).symm]
    simp only [Function.comp_apply, hp]
    have hcard : Fintype.card (Bits (P.qlen b)) = Fintype.card (Bits M) :=
      congrArg (fun k => Fintype.card (Bits k)) (hQ b)
    have hfactor := hUnif b i (p ∘ Fin.cast (hQ b))
    rw [hcard] at hfactor
    have hfactor' : (Fintype.card (Bits M) : ENNReal) *
        ((univ.filter fun ω => (P.query i ω).2 b = p ∘ Fin.cast (hQ b)).card : ENNReal) =
        Fintype.card P.Seed := by exact_mod_cast hfactor
    have hseed : (Fintype.card P.Seed : ENNReal) ≠ 0 := by simp
    symm
    rw [ENNReal.eq_div_iff hseed (by simp), ← hfactor', mul_comm (Fintype.card (Bits M) : ENNReal),
      mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  · intro i ν
    change (uniformPMF P.Seed).map (tuple i) ν = _
    rw [uniformPMF_map_apply]
    congr 2
    apply congrArg Finset.card
    ext ω
    simp only [mem_filter, mem_univ, true_and, tuple]

end DesignPIR.Lib.Compilers
