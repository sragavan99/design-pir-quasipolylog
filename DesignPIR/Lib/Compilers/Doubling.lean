import DesignPIR.Lib.Compilers.Common

/-! Server doubling with independent masks or one shared mask. -/

namespace DesignPIR.Lib.Compilers

open Finset

private noncomputable def doublingParty : Fin 2 × F2 ≃ Fin 4 :=
  Fintype.equivOfCardEq (by simp [F2, ZMod.card])

private def doublingLen {n : ℕ} (P : PIRScheme n 2) (A : Fin 2 → ℕ) (be : Fin 2 × F2) : ℕ :=
  P.qlen be.1 + A be.1

private def alignedAnswer {n : ℕ} (P : PIRScheme n 2) (A : Fin 2 → ℕ)
    (hA : ∀ b, P.alen b = A b) (b : Fin 2) (db : Bits n) (q : Bits (P.qlen b)) : Bits (A b) :=
  P.answer b db q ∘ Fin.cast (hA b).symm

private def doublingQuery {n : ℕ} {Mask : Type} (P : PIRScheme n 2) (A : Fin 2 → ℕ)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b))
    (i : Fin n) (ω : P.Seed × Mask) (be : Fin 2 × F2) : Bits (doublingLen P A be) :=
  Fin.append ((P.query i ω.1).2 be.1) (maskAt ω.2 be.1 + be.2 • c (P.query i ω.1).1 be.1)

private def doublingAnswer {n : ℕ} (P : PIRScheme n 2) (A : Fin 2 → ℕ)
    (hA : ∀ b, P.alen b = A b) (be : Fin 2 × F2) (db : Bits n)
    (q : Bits (doublingLen P A be)) : F2 :=
  let qm := (Fin.appendEquiv (P.qlen be.1) (A be.1)).symm q
  dotProduct qm.2 (alignedAnswer P A hA be.1 db qm.1)

private noncomputable def doublingScheme {n : ℕ} {Mask : Type} [Fintype Mask] [Nonempty Mask]
    (P : PIRScheme n 2) (A : Fin 2 → ℕ) (hA : ∀ b, P.alen b = A b)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b)) :
    PIRScheme n 4 :=
  bitScheme (P.Seed × Mask) (doublingLen P A ∘ doublingParty.symm)
    (fun i ω a => doublingQuery P A c maskAt i ω (doublingParty.symm a))
    (fun a => doublingAnswer P A hA (doublingParty.symm a))

private theorem unpack_append {m k : ℕ} (q : Bits m) (v : Bits k) :
    (Fin.appendEquiv m k).symm (Fin.append q v) = (q, v) :=
  (Fin.appendEquiv m k).symm_apply_apply (q, v)

private theorem sum_f2 (f : F2 → F2) : (∑ e, f e) = f 0 + f 1 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]
  rfl

private theorem sum_doublingAnswer {n : ℕ} {Mask : Type} (P : PIRScheme n 2)
    (A : Fin 2 → ℕ) (hA : ∀ b, P.alen b = A b)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b))
    (db : Bits n) (i : Fin n) (ω : P.Seed × Mask) :
    (∑ be : Fin 2 × F2, doublingAnswer P A hA be db (doublingQuery P A c maskAt i ω be)) =
      ∑ b, ∑ j, c (P.query i ω.1).1 b (Fin.cast (hA b) j) * P.answer b db ((P.query i ω.1).2 b) j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_f2]
  simp only [doublingAnswer, doublingQuery, unpack_append,
    zero_smul, one_smul, add_zero, add_dotProduct]
  rw [← add_assoc, ZModModule.add_self, zero_add]
  exact ((finCongr (hA b)).sum_comp
    (fun j => c (P.query i ω.1).1 b j * alignedAnswer P A hA b db ((P.query i ω.1).2 b) j)).symm

private theorem doubling_correct {n : ℕ} {Mask : Type} [Fintype Mask] [Nonempty Mask]
    (P : PIRScheme n 2) (hP : P.Correct (pirTask n)) (A : Fin 2 → ℕ) (hA : ∀ b, P.alen b = A b)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b))
    (hc : ∀ st x, P.reconstruct st x = ∑ b, ∑ j, c st b (Fin.cast (hA b) j) * x b j) :
    (doublingScheme P A hA c maskAt).Correct (pirTask n) := by
  apply bitScheme_correct
  intro db i ω
  let f := fun be => doublingAnswer P A hA be db (doublingQuery P A c maskAt i ω be)
  change (∑ a : Fin 4, f (doublingParty.symm a)) = _
  rw [doublingParty.symm.sum_comp f, sum_doublingAnswer, ← hc]
  exact hP db i ω.1

private theorem doubling_private {n : ℕ} {Mask : Type} [Fintype Mask] [Nonempty Mask]
    (P : PIRScheme n 2) (hP : P.TPrivate 1) (A : Fin 2 → ℕ) (hA : ∀ b, P.alen b = A b)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b))
    (hMask : ∀ b (v : Bits (A b)), ∃ shift : Mask ≃ Mask,
      ∀ m, maskAt (shift m) b = maskAt m b + v) :
    (doublingScheme P A hA c maskAt).TPrivate 1 := by
  classical
  apply tPrivate_one_of_seed_equiv
  intro a i i'
  let be := doublingParty.symm a
  obtain ⟨e, he⟩ := exists_query_seed_equiv P hP be.1 i i'
  let delta (ω : P.Seed) := be.2 • c (P.query i ω).1 be.1 - be.2 • c (P.query i' (e ω)).1 be.1
  choose shift hshift using fun ω => hMask be.1 (delta ω)
  refine ⟨(Equiv.prodCongrRight shift).trans (e.prodCongr (Equiv.refl Mask)), ?_⟩
  intro ⟨ω, m⟩
  change doublingQuery P A c maskAt i (ω, m) be =
    doublingQuery P A c maskAt i' (e ω, shift ω m) be
  simp only [doublingQuery, he ω, hshift ω m]
  simp [delta, add_assoc]; rfl

private theorem doubling_linearAnswers {n : ℕ} {Mask : Type} [Fintype Mask] [Nonempty Mask]
    (P : PIRScheme n 2) (hP : P.LinearAnswers) (A : Fin 2 → ℕ) (hA : ∀ b, P.alen b = A b)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b)) :
    (doublingScheme P A hA c maskAt).LinearAnswers := by
  apply bitScheme_linearAnswers
  intro a q
  let be := doublingParty.symm a
  let qm := (Fin.appendEquiv (P.qlen be.1) (A be.1)).symm q
  let f := (hP be.1 qm.1).mk' _
  let g := LinearMap.pi fun j : Fin (A be.1) => (LinearMap.proj (Fin.cast (hA be.1).symm j)).comp f
  exact ((dotProductBilin F2 F2 qm.2).comp g).isLinear

private theorem align_query {ι : Type} (len : ι → ℕ) (q : (a : ι) → Bits (len a))
    {a a' : ι} (h : a' = a) (hlen : len a' = len a) :
    q a' ∘ Fin.cast hlen.symm = q a := by
  subst a'
  rfl

private theorem doublingParty_query {n : ℕ} {Mask : Type} [Fintype Mask] [Nonempty Mask]
    (P : PIRScheme n 2) (A : Fin 2 → ℕ) (hA : ∀ b, P.alen b = A b)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b))
    (i : Fin n) (ω : P.Seed × Mask) (be : Fin 2 × F2)
    (hQ : (doublingScheme P A hA c maskAt).qlen (doublingParty be) = doublingLen P A be) :
    ((doublingScheme P A hA c maskAt).query i ω).2 (doublingParty be) ∘ Fin.cast hQ.symm =
      doublingQuery P A c maskAt i ω be := by
  exact align_query (doublingLen P A) (doublingQuery P A c maskAt i ω)
    (doublingParty.symm_apply_apply be) hQ

private theorem doublingParty_answer {n : ℕ} {Mask : Type} [Fintype Mask] [Nonempty Mask]
    (P : PIRScheme n 2) (A : Fin 2 → ℕ) (hA : ∀ b, P.alen b = A b)
    (c : P.State → (b : Fin 2) → Bits (A b)) (maskAt : Mask → (b : Fin 2) → Bits (A b))
    (be : Fin 2 × F2) (db : Bits n) (q : Bits (doublingLen P A be))
    (hQ : (doublingScheme P A hA c maskAt).qlen (doublingParty be) = doublingLen P A be) :
    (∑ j, (doublingScheme P A hA c maskAt).answer (doublingParty be) db (q ∘ Fin.cast hQ) j) =
      doublingAnswer P A hA be db q := by
  change (∑ _ : Fin 1, doublingAnswer P A hA (doublingParty.symm (doublingParty be)) db
    (q ∘ Fin.cast hQ)) = _
  change doublingLen P A (doublingParty.symm (doublingParty be)) = doublingLen P A be at hQ
  generalize hx : doublingParty.symm (doublingParty be) = be' at hQ ⊢
  rw [doublingParty.symm_apply_apply] at hx
  subst be'
  simp

/-- The doubled scheme with independent masks for the two original servers. -/
theorem doubling_independent (n : ℕ) (P : PIRScheme n 2) (hP : P.Correct (pirTask n))
    (hpriv : P.TPrivate 1) (hrec : P.LinearReconstruction) :
    ∃ (Q : PIRScheme n 4) (party : Fin 2 × F2 ≃ Fin 4),
      Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
      (P.LinearAnswers → Q.LinearAnswers) ∧
      ∀ b e, Q.qlen (party (b, e)) = P.qlen b + P.alen b := by
  classical
  choose c hc using hrec
  let Q := doublingScheme P P.alen (fun _ => rfl) c (fun m => m)
  refine ⟨Q, doublingParty, doubling_correct P hP P.alen (fun _ => rfl) c (fun m => m) hc,
    doubling_private P hpriv P.alen (fun _ => rfl) c (fun m => m) ?_,
    bitScheme_xorReconstruction _ _ _ _, fun h => doubling_linearAnswers P h _ _ _ _, ?_⟩
  · intro b v
    exact ⟨Equiv.addRight (Pi.single b v), fun m => by simp⟩
  · intro b e
    change doublingLen P P.alen (doublingParty.symm (doublingParty (b, e))) = _
    rw [doublingParty.symm_apply_apply]
    rfl

/-- The doubled scheme with a shared mask when the two coefficient vectors coincide. -/
theorem doubling_shared (n : ℕ) (P : PIRScheme n 2) (hP : P.Correct (pirTask n))
    (hpriv : P.TPrivate 1) (A : ℕ) (hA : ∀ b, P.alen b = A) (c : P.State → Bits A)
    (hrec : ∀ st x, P.reconstruct st x = ∑ b, ∑ j, c st (Fin.cast (hA b) j) * x b j) :
    ∃ (Q : PIRScheme n 4) (party : Fin 2 × F2 ≃ Fin 4)
      (hQ : ∀ b e, Q.qlen (party (b, e)) = P.qlen b + A)
      (seed : Q.Seed ≃ P.Seed × Bits A),
      Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
      (P.LinearAnswers → Q.LinearAnswers) ∧
      (∀ i ω b e,
        let (st, q) := P.query i (seed ω).1
        (Q.query i ω).2 (party (b, e)) ∘ Fin.cast (hQ b e).symm =
          Fin.append (q b) ((seed ω).2 + e • c st)) ∧
      ∀ b e (db : Bits n) (qu : Bits (P.qlen b)) (mask : Bits A),
        (∑ j, Q.answer (party (b, e)) db (Fin.append qu mask ∘ Fin.cast (hQ b e)) j) =
          ∑ j : Fin A, mask j * P.answer b db qu (Fin.cast (hA b).symm j) := by
  let Q := doublingScheme P (fun _ => A) hA (fun st _ => c st) (fun m _ => m)
  have hQ (b : Fin 2) (e : F2) : Q.qlen (doublingParty (b, e)) = P.qlen b + A := by
    change doublingLen P (fun _ => A) (doublingParty.symm (doublingParty (b, e))) = _
    rw [doublingParty.symm_apply_apply]
    rfl
  refine ⟨Q, doublingParty, hQ, Equiv.refl _,
    doubling_correct P hP _ hA _ _ hrec, doubling_private P hpriv _ hA _ _ ?_,
    bitScheme_xorReconstruction _ _ _ _, fun h => doubling_linearAnswers P h _ _ _ _, ?_, ?_⟩
  · intro b v
    exact ⟨Equiv.addRight v, fun _ => rfl⟩
  · intro i ω b e
    change _ = Fin.append ((P.query i ω.1).2 b) (ω.2 + e • c (P.query i ω.1).1)
    exact doublingParty_query P _ hA _ _ i ω (b, e) (hQ b e)
  · intro b e db qu mask
    exact (doublingParty_answer P _ hA (fun st _ => c st) (fun m _ => m) (b, e) db
      (Fin.append qu mask) (hQ b e)).trans (by
        simp only [doublingAnswer, unpack_append, dotProduct, alignedAnswer, Function.comp_apply])

end DesignPIR.Lib.Compilers
