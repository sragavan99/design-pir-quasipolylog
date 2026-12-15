import DesignPIR.Proofs.thm_main_design
import DesignPIR.Lib.Legacy.Proofs.lem_doubling_compile
import DesignPIR.Proofs.lem_smooth_code_compile
import DesignPIR.Lib.CodeCors.Affine
import DesignPIR.Lib.CodeCors.MainDesign

namespace DesignPIR

open Lib.CodeCors
open Lib.DesignToPir

private def pairBits : Fin 2 × F2 ≃ Bits 2 where
  toFun p j := if j = 0 then ZMod.finEquiv 2 p.1 else p.2
  invFun a := ((ZMod.finEquiv 2).symm (a 0), a 1)
  left_inv := by
    intro p
    simp [show (1 : Fin 2) ≠ 0 by decide]
  right_inv := by
    intro a
    funext j
    fin_cases j <;> simp

private theorem finEquiv_bit (b : Fin 2) : ZMod.finEquiv 2 b = if b = 0 then 0 else 1 := by
  fin_cases b <;> decide

private theorem norm_query_uniform {n s M : ℕ} (P : PIRScheme n s)
    (hQ : ∀ b, P.qlen b = M) (offset : P.Seed ≃ Bits M) (v : Fin n → Fin s → Bits M)
    (hquery : ∀ i ω b, (P.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + v i b) :
    P.UniformQueries := by
  classical
  intro b i q
  let e := (offset.trans (Equiv.addRight (v i b))).trans
    (Equiv.arrowCongr (finCongr (hQ b).symm) (Equiv.refl F2))
  have he (ω : P.Seed) : e ω = (P.query i ω).2 b := by
    funext j
    have h := congrFun (hquery i ω b) (Fin.cast (hQ b) j)
    simpa [e, Equiv.arrowCongr] using h.symm
  have hOne : (Finset.univ.filter fun ω => (P.query i ω).2 b = q).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨e.symm q, ?_⟩
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ← he]
    exact e.eq_symm_apply.symm
  rw [hOne, mul_one]
  exact (Fintype.card_congr e).symm

theorem cor_4ldc_doubling : Statements.cor_4ldc_doubling := by
  classical
  obtain ⟨K, n₀, hK, hDesign⟩ := exists_bounded_design thm_main_design
  refine ⟨K, n₀, hK, ?_⟩
  intro n hn
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨w, G, record, hG, hCost⟩ := hDesign n hn
  let U := cost 2 G.querySets
  let A := cost 2 G.answerSets
  let M := U + A
  let P := designScheme G record
  let c : P.State → Bits A := designSelect G record
  have hc : P.Correct (pirTask n) :=
    scheme_correct G hG _ _ (Finset.Subset.refl _) (Finset.Subset.refl _) record
  have hp : P.TPrivate 1 := scheme_tPrivate G _ _ record
  have hl : P.LinearAnswers := scheme_linearAnswers G _ _ record
  have hR (st : P.State) (x : (b : Fin 2) → Bits (P.alen b)) :
      P.reconstruct st x = ∑ b, ∑ j, c st (Fin.cast (rfl : P.alen b = A) j) * x b j :=
    design_reconstruct G record st x
  obtain ⟨Q, party, hQL, seed, hQc, hQp, hQx, hQl, hQueries, hAnswer⟩ :=
    (Legacy.lem_doubling_compile n P hn₂ hc hp).2 A (fun _ => rfl) c hR
  let answer (db : Bits n) (q : Bits M) : F2 :=
    let p := (Fin.appendEquiv U A).symm q
    dotProduct p.2 (designReply G record db p.1)
  let hQ (b : Fin 4) : Q.qlen b = M :=
    (congrArg Q.qlen (party.apply_symm_apply b)).symm.trans
      (hQL (party.symm b).1 (party.symm b).2)
  have hCommon : Q.HasCommonBitAnswer M answer := by
    refine ⟨hQ, hQx.1, ?_⟩
    intro b db q
    obtain ⟨⟨b, v⟩, rfl⟩ := party.surjective b
    obtain ⟨⟨qu, mask⟩, rfl⟩ := (Fin.appendEquiv U A).surjective q
    rw [← sum_answer_eq_bit Q hQx.1]
    exact (hAnswer b v db qu mask).trans (by
      simp only [answer, Equiv.symm_apply_apply, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      change mask j * (designScheme G record).answer b db qu j =
        mask j * designReply G record db qu j
      rw [design_reply])
  let server := party.symm.trans pairBits
  let offset : Q.Seed ≃ Bits M := seed.trans (Fin.appendEquiv U A)
  let block (j : Fin M) : Fin 2 := Fin.addCases (fun _ : Fin U => 0) (fun _ : Fin A => 1) j
  let δ (i : Fin n) : Bits M := Fin.append (designShift G record i) (designSelect G record i)
  let L (i : Fin n) := coordinateShift block (δ i)
  have hInj (i : Fin n) : Function.Injective (L i) := by
    apply coordinateShift_injective
    intro r
    have hs : ∃ j, designShift G record i j ≠ 0 := by
      by_contra! h
      exact design_shift_ne_zero G record hG i (funext h)
    have hc : ∃ j, designSelect G record i j ≠ 0 := by
      by_contra! h
      exact design_select_ne_zero G record hG i (funext h)
    fin_cases r
    · obtain ⟨j, hj⟩ := hs
      exact ⟨Fin.castAdd A j, by simp [block], by simpa [δ] using hj⟩
    · obtain ⟨j, hj⟩ := hc
      exact ⟨Fin.natAdd U j, by simp [block], by simpa [δ] using hj⟩
  have hFormula (i : Fin n) (ω : Q.Seed) (b : Fin 4) :
      (Q.query i ω).2 b ∘ Fin.cast (hQ b).symm = offset ω + L i (server b) := by
    obtain ⟨⟨b, v⟩, rfl⟩ := party.surjective b
    have h := hQueries i ω b v
    let Y : Bits U := (seed ω).1
    change (Q.query i ω).2 (party (b, v)) ∘ Fin.cast (hQ (party (b, v))).symm =
      Fin.append (if b = 0 then Y else Y + designShift G record i)
        ((seed ω).2 + v • designSelect G record i) at h
    rw [h]
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hServer : server (party (b, v)) 0 = ZMod.finEquiv 2 b := by
        simp [server, pairBits]
      have hOffset : offset ω (Fin.castAdd A j) = Y j := by
        change Fin.append Y (seed ω).2 (Fin.castAdd A j) = Y j
        exact Fin.append_left _ _ _
      simp [L, coordinateShift, block, δ, hServer, finEquiv_bit, hOffset]
      split <;> simp [*, Pi.add_apply]
    · have hServer : server (party (b, v)) 1 = v := by
        simp [server, pairBits, show (1 : Fin 2) ≠ 0 by decide]
      have hOffset : offset ω (Fin.natAdd U j) = (seed ω).2 j := by
        change Fin.append Y (seed ω).2 (Fin.natAdd U j) = (seed ω).2 j
        exact Fin.append_right _ _ _
      simp [L, coordinateShift, block, δ, hServer, hOffset, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hu := norm_query_uniform Q hQ offset (fun i b => L i (server b)) hFormula
  exact ⟨M, hCost, ⟨Q, answer, hQc, hQp, hQl hl, hQx, hCommon, hu⟩,
    exists_affine_code hn₂ Q hQc hQp (hQl hl) hQx answer hCommon hu server offset L hInj hQ hFormula
      lem_smooth_code_compile⟩

end DesignPIR
