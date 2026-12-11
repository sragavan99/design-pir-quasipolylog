import DesignPIR.Defs.Codes
import DesignPIR.Lib.Compilers.Common

/-! Query keys and the zero-record construction for distributed point functions. -/

namespace DesignPIR.Lib.CodeCors

open Finset

noncomputable section

private def keyStrings (len : ℕ) : Finset (List F2) :=
  univ.image (List.ofFn : Bits len → List F2)

private def keyEquiv (len : ℕ) : Bits len ≃ keyStrings len := by
  let f (q : Bits len) : keyStrings len := ⟨List.ofFn q, mem_image_of_mem _ (mem_univ q)⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact List.ofFn_injective (congrArg Subtype.val h)
  · intro k
    obtain ⟨q, _, hq⟩ := mem_image.mp k.property
    exact ⟨q, Subtype.ext hq⟩

/-- Queries of a fixed bit length give a finite admissible key set of lists of that length. -/
def dpfOfQueries {n s : ℕ} {G Seed : Type} [AddCommGroup G] [Fintype G]
    [Fintype Seed] [Nonempty Seed] (hn : 1 ≤ n) (hs : 1 ≤ s) (len : Fin s → ℕ)
    (query : Fin n → G → Seed → (b : Fin s) → Bits (len b))
    (eval : (b : Fin s) → Bits (len b) → Fin n → G) : DPF n s G hn hs where
  Seed := Seed
  keys b := keyStrings (len b)
  gen i g ω b := keyEquiv (len b) (query i g ω b)
  eval b k := eval b ((keyEquiv (len b)).symm k)

theorem dpfOfQueries_gen_length {n s : ℕ} {G Seed : Type} [AddCommGroup G] [Fintype G]
    [Fintype Seed] [Nonempty Seed] (hn : 1 ≤ n) (hs : 1 ≤ s) (len : Fin s → ℕ)
    (query : Fin n → G → Seed → (b : Fin s) → Bits (len b))
    (eval : (b : Fin s) → Bits (len b) → Fin n → G) (i : Fin n) (g : G) (ω : Seed) (b : Fin s) :
    ((dpfOfQueries hn hs len query eval).gen i g ω b).val.length = len b := by
  change (List.ofFn (query i g ω b)).length = len b
  exact List.length_ofFn

theorem dpfOfQueries_correct {n s : ℕ} {G Seed : Type} [AddCommGroup G] [Fintype G]
    [Fintype Seed] [Nonempty Seed] (hn : 1 ≤ n) (hs : 1 ≤ s) (len : Fin s → ℕ)
    (query : Fin n → G → Seed → (b : Fin s) → Bits (len b))
    (eval : (b : Fin s) → Bits (len b) → Fin n → G)
    (h : ∀ i g ω z, (∑ b, eval b (query i g ω b) z) = pointFunction i g z) :
    (dpfOfQueries hn hs len query eval).Correct := by
  intro i g ω z
  change (∑ b, eval b ((keyEquiv (len b)).symm (keyEquiv (len b) (query i g ω b))) z) = _
  simpa only [Equiv.symm_apply_apply] using h i g ω z

theorem dpfOfQueries_secure {n s : ℕ} {G Seed : Type} [AddCommGroup G] [Fintype G]
    [Fintype Seed] [Nonempty Seed] (hn : 1 ≤ n) (hs : 1 ≤ s) (len : Fin s → ℕ)
    (query : Fin n → G → Seed → (b : Fin s) → Bits (len b))
    (eval : (b : Fin s) → Bits (len b) → Fin n → G)
    (h : ∀ b i i' g g' (q : Bits (len b)),
      (univ.filter fun ω => query i g ω b = q).card = (univ.filter fun ω => query i' g' ω b = q).card) :
    (dpfOfQueries hn hs len query eval).PerfectlySecure := by
  classical
  intro b i i' g g' k
  have hPred (j : Fin n) (x : G) (ω : Seed) :
      (dpfOfQueries hn hs len query eval).gen j x ω b = k ↔
        query j x ω b = (keyEquiv (len b)).symm k := by
    change keyEquiv (len b) (query j x ω b) = k ↔ _
    exact ((keyEquiv (len b)).eq_symm_apply).symm
  have hfilter (j : Fin n) (x : G) :
      (univ.filter fun ω => (dpfOfQueries hn hs len query eval).gen j x ω b = k) =
        (univ.filter fun ω => query j x ω b = (keyEquiv (len b)).symm k) :=
    Finset.filter_congr (fun ω _ => hPred j x ω)
  rw [hfilter, hfilter]
  exact h b i i' g g' ((keyEquiv (len b)).symm k)

theorem dpfOfQueries_secure_of_seed_equiv {n s : ℕ} {G Seed : Type} [AddCommGroup G] [Fintype G]
    [Fintype Seed] [Nonempty Seed] (hn : 1 ≤ n) (hs : 1 ≤ s) (len : Fin s → ℕ)
    (query : Fin n → G → Seed → (b : Fin s) → Bits (len b))
    (eval : (b : Fin s) → Bits (len b) → Fin n → G)
    (h : ∀ b i i' g g', ∃ e : Seed ≃ Seed, ∀ ω, query i g ω b = query i' g' (e ω) b) :
    (dpfOfQueries hn hs len query eval).PerfectlySecure := by
  classical
  apply dpfOfQueries_secure
  intro b i i' g g' q
  obtain ⟨e, he⟩ := h b i i' g g'
  exact Finset.card_equiv e (by simp [he])

theorem dpf_keySize_le {n s : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    {hn : 1 ≤ n} {hs : 1 ≤ s} (D : DPF n s G hn hs) (m : ℕ)
    (h : ∀ b i g ω, (D.gen i g ω b).val.length ≤ m) : D.keySize ≤ m := by
  apply Finset.sup_le
  intro ⟨i, g, ω⟩ _
  apply Finset.sup_le
  intro b _
  exact h b i g ω

theorem scheme_comm_pos {n s : ℕ} (P : PIRScheme n s) (hs : 1 ≤ s)
    (h : P.XorReconstruction) : 0 < P.comm := by
  let b : Fin s := ⟨0, hs⟩
  have hb : P.qlen b + P.alen b ≤ P.comm :=
    Finset.single_le_sum (f := fun b => P.qlen b + P.alen b) (fun _ _ => Nat.zero_le _) (mem_univ b)
  rw [h.1] at hb
  omega

theorem scheme_servers_pos {n s : ℕ} (P : PIRScheme n s) (hn : 1 ≤ n)
    (hP : P.Correct (pirTask n)) (hx : P.XorReconstruction) : 1 ≤ s := by
  by_contra! h
  have hs : s = 0 := by omega
  subst s
  let i : Fin n := ⟨0, hn⟩
  have h := hP (fun _ => 1) i (Classical.choice inferInstance)
  rw [hx.2] at h
  simp [pirTask] at h

theorem xor_correct {n s : ℕ} (P : PIRScheme n s) (hP : P.Correct (pirTask n))
    (hx : P.XorReconstruction) (db : Bits n) (i : Fin n) (ω : P.Seed) :
    (∑ b, P.answer b db ((P.query i ω).2 b) (Fin.cast (hx.1 b).symm 0)) = db i := by
  have h := hP db i ω
  rw [hx.2] at h
  trans ∑ b, ∑ j, P.answer b db ((P.query i ω).2 b) j
  · apply sum_congr rfl
    intro b _
    rw [← Fin.sum_univ_one (f := fun j => P.answer b db ((P.query i ω).2 b)
      (Fin.cast (hx.1 b).symm j))]
    exact Fintype.sum_equiv (finCongr (hx.1 b).symm) _ _ fun _ => rfl
  · exact h

private def zeroTarget {n : ℕ} (i : Fin n) (g : F2) : Fin (n + 1) :=
  if g = 0 then Fin.last n else i.castSucc

private theorem zeroTarget_basis {n : ℕ} (i z : Fin n) (g : F2) :
    (Pi.single z.castSucc 1 : Bits (n + 1)) (zeroTarget i g) = pointFunction i g z := by
  have hbit : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  rcases hbit g with rfl | rfl
  · have hne : Fin.last n ≠ z.castSucc := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [zeroTarget, pointFunction, hne]
  · by_cases h : z = i
    · subst z
      simp [zeroTarget, pointFunction]
    · simp [zeroTarget, pointFunction, h, Ne.symm h]

/-- A PIR scheme for one extra record yields fixed-length binary DPF keys. -/
theorem exists_binary_dpf {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (P : PIRScheme (n + 1) s)
    (hc : P.Correct (pirTask (n + 1))) (hp : P.TPrivate 1) (hx : P.XorReconstruction) :
    ∃ D : DPF n s F2 hn hs, D.Correct ∧ D.PerfectlySecure ∧
      ∀ b i g ω, (D.gen i g ω b).val.length = P.qlen b := by
  let query (i : Fin n) (g : F2) (ω : P.Seed) (b : Fin s) := (P.query (zeroTarget i g) ω).2 b
  let eval (b : Fin s) (q : Bits (P.qlen b)) (z : Fin n) :=
    P.answer b (Pi.single z.castSucc 1) q (Fin.cast (hx.1 b).symm 0)
  refine ⟨dpfOfQueries hn hs P.qlen query eval, ?_, ?_, ?_⟩
  · apply dpfOfQueries_correct
    intro i g ω z
    change (∑ b, P.answer b (Pi.single z.castSucc 1) ((P.query (zeroTarget i g) ω).2 b)
      (Fin.cast (hx.1 b).symm 0)) = pointFunction i g z
    rw [xor_correct P hc hx]
    exact zeroTarget_basis i z g
  · apply dpfOfQueries_secure_of_seed_equiv
    intro b i i' g g'
    exact Compilers.exists_query_seed_equiv P hp b (zeroTarget i g) (zeroTarget i' g')
  · intro b i g ω
    exact dpfOfQueries_gen_length hn hs P.qlen query eval i g ω b

/-- Independent runs for the output coordinates yield vector-valued DPF keys. -/
theorem exists_vector_dpf {n s : ℕ} (ℓ : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (P : PIRScheme (n + 1) s) (hc : P.Correct (pirTask (n + 1)))
    (hp : P.TPrivate 1) (hx : P.XorReconstruction) :
    ∃ D : DPF n s (Bits ℓ) hn hs, D.Correct ∧ D.PerfectlySecure ∧
      ∀ b i g ω, (D.gen i g ω b).val.length = ℓ * P.qlen b := by
  let len (b : Fin s) := ℓ * P.qlen b
  let query (i : Fin n) (g : Bits ℓ) (ω : Fin ℓ → P.Seed) (b : Fin s) : Bits (len b) :=
    fun t =>
      let (j, k) := finProdFinEquiv.symm t
      (P.query (zeroTarget i (g j)) (ω j)).2 b k
  let eval (b : Fin s) (q : Bits (len b)) (z : Fin n) : Bits ℓ :=
    fun j => P.answer b (Pi.single z.castSucc 1) (fun k => q (finProdFinEquiv (j, k)))
      (Fin.cast (hx.1 b).symm 0)
  refine ⟨dpfOfQueries hn hs len query eval, ?_, ?_, ?_⟩
  · apply dpfOfQueries_correct
    intro i g ω z
    funext j
    rw [Finset.sum_apply]
    have hQuery (b : Fin s) (k : Fin (P.qlen b)) :
        query i g ω b (finProdFinEquiv (j, k)) =
          (P.query (zeroTarget i (g j)) (ω j)).2 b k := by
      unfold query
      rw [Equiv.symm_apply_apply]
    simp only [eval, hQuery, xor_correct P hc hx, zeroTarget_basis]
    simp only [pointFunction]
    split <;> rfl
  · apply dpfOfQueries_secure_of_seed_equiv
    intro b i i' g g'
    have hE (j : Fin ℓ) := Compilers.exists_query_seed_equiv P hp b (zeroTarget i (g j))
      (zeroTarget i' (g' j))
    choose e he using hE
    refine ⟨Equiv.piCongrRight e, fun ω => ?_⟩
    funext k
    unfold query
    cases finProdFinEquiv.symm k with
    | mk j t => exact congrFun (he j (ω j)) t
  · intro b i g ω
    exact dpfOfQueries_gen_length hn hs len query eval i g ω b

end

end DesignPIR.Lib.CodeCors
