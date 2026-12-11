import DesignPIR.Proofs.lem_unit_linearize
import DesignPIR.Proofs.lem_exchange
import DesignPIR.Lib.TranscendenceBound.FewTargets
import DesignPIR.Lib.TranscendenceBound.Probability

namespace DesignPIR

open Finset Lib.TranscendenceBound

private theorem alen_le_answerCap {F : Type} {n : ℕ} (P : LowerBoundScheme F n) (b : Fin 2) :
    P.alen b ≤ P.answerCap := by
  fin_cases b
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private noncomputable def answerParam {F K : Type} [Field F] [Field K] [Algebra F K] {n d : ℕ}
    (P : LowerBoundScheme F n) (ξ : Fin n → K) (b : Fin 2) (q : P.Query b)
    (j : Fin d) (s : Fin (P.alen b)) : K :=
  ∑ t, algebraMap F K (P.answerMatrix b q s t) * ξ t ^ (d + j.val)

private theorem linearPoint_answerParam_eq {F K : Type} [Field F] [Field K] [Algebra F K]
    {n d : ℕ} (P : LowerBoundScheme F n) (ξ : Fin n → K) (b : Fin 2) (q : P.Query b)
    (v : Fin (P.alen b) → F) (j : Fin d) :
    linearPoint (answerParam P ξ b q) (fun s => algebraMap F K (v s)) j =
      ∑ t, algebraMap F K ((P.answerMatrix b q).vecMul v t) * ξ t ^ (d + j.val) := by
  simp only [linearPoint, answerParam, Matrix.vecMul_apply_eq_sum, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  ac_rfl

private theorem linearPoint_answerParam_add {F K : Type} [Field F] [Field K] [Algebra F K]
    {n d : ℕ} (P : LowerBoundScheme F n) (ξ : Fin n → K) (i : Fin n)
    (q : (b : Fin 2) → P.Query b) (v : (b : Fin 2) → Fin (P.alen b) → F)
    (h : (∑ b, (P.answerMatrix b (q b)).vecMul (v b)) = Pi.single i 1)
    (b : Fin 2) (j : Fin d) :
    linearPoint (answerParam P ξ b (q b)) (fun s => algebraMap F K (v b s)) j +
      linearPoint (answerParam P ξ b.rev (q b.rev)) (fun s => algebraMap F K (v b.rev s)) j =
        ξ i ^ (d + j.val) := by
  classical
  have hsum (t : Fin n) :
      (P.answerMatrix b (q b)).vecMul (v b) t +
        (P.answerMatrix b.rev (q b.rev)).vecMul (v b.rev) t = (Pi.single i 1 : Fin n → F) t := by
    have ht := congrFun h t
    rw [Finset.sum_apply, Fin.sum_univ_two] at ht
    fin_cases b
    · exact ht
    · exact (add_comm _ _).trans ht
  simp_rw [linearPoint_answerParam_eq]
  rw [← sum_add_distrib]
  simp_rw [← add_mul, ← map_add, hsum]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro t _ ht
    simp [ht]

private def alternatingServer (b : Fin 2) : ℕ → Fin 2
  | 0 => b
  | r + 1 => (alternatingServer b r).rev

private theorem exists_crossing {k : ℕ} (good : Fin (k + 1) → Prop)
    (hfirst : ¬ good 0) (hlast : good (Fin.last k)) :
    ∃ r : Fin k, ¬ good r.castSucc ∧ good r.succ := by
  classical
  by_contra hn
  have hstep (r : Fin k) (hr : good r.succ) : good r.castSucc := by
    by_contra hbad
    exact hn ⟨r, hbad, hr⟩
  exact hfirst (Fin.reverseInduction hlast (fun r => hstep r) 0)

private theorem target_mass_bound (F : Type) [Field F] (n : ℕ) (P : LowerBoundScheme F n)
    (hn : 2 ≤ n) (priv : P.Private) (lin : P.LinearReconstruction)
    (b : Fin 2) (i₀ : Fin n) (H : Finset (P.Query b)) (k d : ℕ)
    (hdim : H.card * Nat.choose (P.answerCap + k) k < Nat.choose d k) :
    P.queryMass i₀ b H * n ≤ (k * (2 * d * k + 1) * Nat.choose (P.answerCap + k) k : ℕ) := by
  classical
  let K := FractionRing (MvPolynomial (Fin n) F)
  let ξ : Fin n → K := (IsScalarTower.toAlgHom F (MvPolynomial (Fin n) F) K) ∘ MvPolynomial.X
  have hξ : AlgebraicIndependent F ξ :=
    (MvPolynomial.algebraicIndependent_X (Fin n) F).map' (IsFractionRing.injective _ _)
  have hchoose (b' : Fin 2) : (P.alen b' + k).choose k ≤ (P.answerCap + k).choose k :=
    Nat.choose_le_choose k (Nat.add_le_add_right (alen_le_answerCap P b') k)
  have hdim' : Fintype.card H * (P.alen b + k).choose k < d.choose k := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ (hchoose b)).trans_lt hdim
  obtain ⟨p, hpnz, hp, hvanish⟩ :=
    exists_homogeneous_vanishing (fun q : H => (answerParam P ξ b q.val : Fin d → _)) hdim'
  obtain ⟨chain, ν, hfirst, hstep, hhom, hlast⟩ := exists_derivative_chain p hp hpnz
  let server (r : Fin (k + 1)) := alternatingServer b r.val
  have hserver0 : server 0 = b := rfl
  have hserver (r : Fin k) : server r.succ = (server r.castSucc).rev := rfl
  let eligible (r : Fin k) (u : P.Query (server r.succ)) (i : Fin n) : Prop :=
    ∃ v : Fin (P.alen (server r.succ)) → F,
      let z := linearPoint (answerParam P ξ (server r.succ) u) (fun t => algebraMap F K (v t))
      multilinearEval (RingHom.id K) (chain r.castSucc) (fun j => ξ i ^ (d + j.val) - z j) = 0 ∧
      multilinearEval (RingHom.id K) (multilinearDerivative (ν r) (chain r.castSucc)) z ≠ 0
  let targets (r : Fin k) (u : P.Query (server r.succ)) : Finset (Fin n) :=
    univ.filter (eligible r u)
  have htargets (r : Fin k) (u : P.Query (server r.succ)) :
      (targets r u).card ≤ (2 * d * k + 1) * (P.answerCap + k).choose k := by
    have hcount := few_targets lem_exchange ξ hξ _ (hhom r.castSucc) (Nat.sub_le k _) (ν r)
      (hstep r ▸ hhom r.succ) (answerParam P ξ (server r.succ) u) (targets r u)
      (fun i hi => (mem_filter.mp hi).2)
    exact hcount.trans (Nat.mul_le_mul_left _ (hchoose (server r.succ)))
  have hcover (i : Fin n) (q : (c : Fin 2) → P.Query c) (hq : q ∈ (P.law i).support)
      (hqu : q b ∈ H) : ∃ r : Fin k, i ∈ targets r (q (server r.succ)) := by
    obtain ⟨v, θ, hv⟩ := lin i q hq
    have hlin := lem_unit_linearize F n P hn i q v θ hq hv
    let z (c : Fin 2) : Fin d → K := linearPoint (answerParam P ξ c (q c))
      (fun s => algebraMap F K (v c s))
    let good (t : Fin (k + 1)) : Prop :=
      multilinearEval (RingHom.id K) (chain t) (z (server t)) ≠ 0
    have hzero : ¬ good 0 := by
      unfold good
      rw [hserver0, hfirst]
      exact not_not_intro (hvanish ⟨q b, hqu⟩ (fun s => algebraMap F K (v b s)))
    have hgoodlast : good (Fin.last k) := hlast _
    obtain ⟨r, hr, hr'⟩ := exists_crossing good hzero hgoodlast
    refine ⟨r, mem_filter.mpr ⟨mem_univ _, v (server r.succ), ?_, ?_⟩⟩
    · have he : (fun j : Fin d => ξ i ^ (d + j.val) - z (server r.succ) j) =
          z (server r.castSucc) := by
        funext j
        have hj := linearPoint_answerParam_add P ξ i q v hlin (server r.castSucc) j
        exact (eq_sub_of_add_eq (by simpa only [z, hserver r] using hj)).symm
      change multilinearEval (RingHom.id K) _ (fun j => ξ i ^ (d + j.val) - z (server r.succ) j) = 0
      rw [he]
      exact not_not.mp hr
    · exact hstep r ▸ hr'
  simpa only [Nat.mul_assoc] using
    queryMass_mul_le_of_cover P priv i₀ b H (fun r => server r.succ) targets _ htargets hcover

theorem lem_transcendence_bound : Statements.lem_transcendence_bound := by
  intro F _ n P hn priv lin
  constructor
  · intro b i H δ _ hδ k d _ _ hd
    exact (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)).trans
      (target_mass_bound F n P hn priv lin b i H k d hd)
  · intro b fin k d _ _ hd
    classical
    let : Fintype (P.Query b) := Fintype.ofFinite _
    let i : Fin n := ⟨0, by omega⟩
    let H : Finset (P.Query b) := univ
    have hcard : H.card = Nat.card (P.Query b) := by
      simp only [H, card_univ, Nat.card_eq_fintype_card]
    have hmass : P.queryMass i b H = 1 := by
      unfold LowerBoundScheme.queryMass
      dsimp only [H]
      rw [Finset.coe_univ]
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
      simp
    have h := target_mass_bound F n P hn priv lin b i H k d (hcard.symm ▸ hd)
    rw [hmass, one_mul] at h
    exact_mod_cast h

end DesignPIR
