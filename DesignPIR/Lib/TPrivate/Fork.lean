import DesignPIR.Defs.TPrivate

/-! The fork of a root scheme and two child schemes, and the counting argument for privacy. -/

namespace DesignPIR.Lib.TPrivate

open Finset
open Classical

private def forkLength {m n : ℕ} (left : Fin m → ℕ) (right : Fin n → ℕ) : Fin (m+n) → ℕ :=
  Fin.addCases left right

private theorem forkLength_left {m n : ℕ} (left : Fin m → ℕ) (right : Fin n → ℕ) (b : Fin m) :
    forkLength left right (b.castAdd n) = left b :=
  Fin.addCases_left b

private theorem forkLength_right {m n : ℕ} (left : Fin m → ℕ) (right : Fin n → ℕ) (b : Fin n) :
    forkLength left right (b.natAdd m) = right b :=
  Fin.addCases_right b

private def forkBits {m n : ℕ} {left : Fin m → ℕ} {right : Fin n → ℕ}
    (u : ∀ b, Bits (left b)) (v : ∀ b, Bits (right b)) :
    ∀ b, Bits (forkLength left right b) :=
  Fin.addCases (motive := fun b => Bits (forkLength left right b))
    (fun b j => u b (Fin.cast (forkLength_left left right b) j))
    (fun b j => v b (Fin.cast (forkLength_right left right b) j))

private def extractLeft {m n : ℕ} {left : Fin m → ℕ} {right : Fin n → ℕ}
    (x : ∀ b, Bits (forkLength left right b)) (b : Fin m) : Bits (left b) :=
  fun j => x (b.castAdd n) (Fin.cast (forkLength_left left right b).symm j)

private def extractRight {m n : ℕ} {left : Fin m → ℕ} {right : Fin n → ℕ}
    (x : ∀ b, Bits (forkLength left right b)) (b : Fin n) : Bits (right b) :=
  fun j => x (b.natAdd m) (Fin.cast (forkLength_right left right b).symm j)

private def pairBits {len : Fin 2 → ℕ} (a₀ : Bits (len 0)) (a₁ : Bits (len 1)) :
    ∀ b, Bits (len b) :=
  Fin.cases a₀ (fun b => by
    obtain rfl : b = 0 := Fin.eq_zero b
    exact a₁)

/-- The root seed and the two child seeds are independent. The servers answer exactly as
in the child schemes, while the client reconstructs the two root answers first. -/
def forkScheme {DB Tgt Val : Type} {m n : ℕ}
    (P : Scheme DB Tgt Val 2)
    (L : Scheme DB (Bits (P.qlen 0)) (Bits (P.alen 0)) m)
    (R : Scheme DB (Bits (P.qlen 1)) (Bits (P.alen 1)) n) : Scheme DB Tgt Val (m+n) where
  Seed := P.Seed × L.Seed × R.Seed
  State := P.State × L.State × R.State
  qlen := forkLength L.qlen R.qlen
  alen := forkLength L.alen R.alen
  query i ω :=
    let p := P.query i ω.1
    let l := L.query (p.2 0) ω.2.1
    let r := R.query (p.2 1) ω.2.2
    ((p.1, l.1, r.1), forkBits l.2 r.2)
  answer := Fin.addCases
    (motive := fun b => DB → Bits (forkLength L.qlen R.qlen b) → Bits (forkLength L.alen R.alen b))
    (fun b db q j => L.answer b db (fun k => q (Fin.cast (forkLength_left L.qlen R.qlen b).symm k))
      (Fin.cast (forkLength_left L.alen R.alen b) j))
    (fun b db q j => R.answer b db (fun k => q (Fin.cast (forkLength_right L.qlen R.qlen b).symm k))
      (Fin.cast (forkLength_right L.alen R.alen b) j))
  reconstruct st ans :=
    P.reconstruct st.1
      (pairBits (L.reconstruct st.2.1 (extractLeft ans)) (R.reconstruct st.2.2 (extractRight ans)))

variable {DB Tgt Val : Type} {m n : ℕ}
    {P : Scheme DB Tgt Val 2}
    {L : Scheme DB (Bits (P.qlen 0)) (Bits (P.alen 0)) m}
    {R : Scheme DB (Bits (P.qlen 1)) (Bits (P.alen 1)) n}

theorem fork_inherits_left : (forkScheme P L R).InheritsAnswers L (Fin.castAddEmb n) := by
  intro b
  refine ⟨forkLength_left _ _ _, forkLength_left _ _ _, ?_⟩
  intro db q j
  simp [forkScheme]
  rfl

theorem fork_inherits_right : (forkScheme P L R).InheritsAnswers R (Fin.natAddEmb m) := by
  intro b
  refine ⟨forkLength_right _ _ _, forkLength_right _ _ _, ?_⟩
  intro db q j
  change (forkScheme P L R).answer (b.natAdd m) db _ _ = _
  simp [forkScheme]
  rfl

theorem fork_correct {f : DB → Tgt → Val} (hP : P.Correct f)
    (hL : L.Correct (P.answer 0)) (hR : R.Correct (P.answer 1)) :
    (forkScheme P L R).Correct f := by
  intro db i ω
  change P.Seed × L.Seed × R.Seed at ω
  have hleft :
      extractLeft (fun b => (forkScheme P L R).answer b db (((forkScheme P L R).query i ω).2 b)) =
        fun b => L.answer b db ((L.query ((P.query i ω.1).2 0) ω.2.1).2 b) := by
    funext b j
    simp [extractLeft, forkScheme, forkBits]
  have hright :
      extractRight (fun b => (forkScheme P L R).answer b db (((forkScheme P L R).query i ω).2 b)) =
        fun b => R.answer b db ((R.query ((P.query i ω.1).2 1) ω.2.2).2 b) := by
    funext b j
    simp [extractRight, forkScheme, forkBits]
  change P.reconstruct (P.query i ω.1).1
    (pairBits (L.reconstruct (L.query ((P.query i ω.1).2 0) ω.2.1).1 _)
      (R.reconstruct (R.query ((P.query i ω.1).2 1) ω.2.2).1 _)) = _
  rw [hleft, hright, hL, hR]
  convert hP db i ω.1 using 2
  funext b
  fin_cases b <;> rfl

private noncomputable def seedCount {Ω : Type} [Fintype Ω] (p : Ω → Prop) : ℕ :=
  Fintype.card {w // p w}

private theorem seedCount_eq_card_filter {Ω : Type} [Fintype Ω] (p : Ω → Prop)
    [dec : DecidablePred p] : seedCount p = (univ.filter p).card :=
  @Fintype.card_subtype Ω _ p
    (@Subtype.fintype Ω p (fun _ => Classical.propDecidable _) _) dec

private theorem seedCount_fork {Ω Ω₁ Ω₂ : Type} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]
    (p : Ω → Ω₁ → Prop) (q : Ω → Ω₂ → Prop) :
    seedCount (fun w : Ω × Ω₁ × Ω₂ => p w.1 w.2.1 ∧ q w.1 w.2.2) =
      ∑ w, seedCount (p w) * seedCount (q w) := by
  let e : {w : Ω × Ω₁ × Ω₂ // p w.1 w.2.1 ∧ q w.1 w.2.2} ≃
      (w : Ω) × ({x // p w x} × {y // q w y}) :=
    { toFun := fun w => ⟨w.1.1, ⟨w.1.2.1, w.2.1⟩, ⟨w.1.2.2, w.2.2⟩⟩
      invFun := fun w => ⟨(w.1, w.2.1.1, w.2.2.1), w.2.1.2, w.2.2.2⟩
      left_inv := by intro w; rfl
      right_inv := by intro w; rfl }
  let : DecidablePred (fun w : Ω × Ω₁ × Ω₂ => p w.1 w.2.1 ∧ q w.1 w.2.2) :=
    fun _ => Classical.propDecidable _
  simpa only [seedCount, Fintype.card_sigma, Fintype.card_prod]
    using Fintype.card_congr e

private theorem sum_comp_eq_of_seedCount {Ω A : Type} [Fintype Ω] [Fintype A]
    {g g' : Ω → A}
    (h : ∀ a, seedCount (fun w => g w = a) = seedCount (fun w => g' w = a)) (v : A → ℕ) :
    (∑ w, v (g w)) = ∑ w, v (g' w) := by
  have group (f : Ω → A) :
      (∑ w, v (f w)) = ∑ a, seedCount (fun w => f w = a) * v a := by
    calc
      _ = ∑ a : A, ∑ x ∈ univ.filter (fun w => f w = a), v (f x) :=
        (sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (by simp)
          (fun w => v (f w))).symm
      _ = ∑ a : A, ∑ _ ∈ univ.filter (fun w => f w = a), v a := by
        apply sum_congr rfl
        intro a _
        exact sum_congr rfl (fun x hx => congrArg v (mem_filter.mp hx).2)
      _ = _ := by simp only [seedCount_eq_card_filter, sum_const, Nat.nsmul_eq_mul]
  rw [group g, group g']
  exact sum_congr rfl (fun a _ => congrArg (· * v a) (h a))

private theorem one_server_seedCount (hP : P.TPrivate 1) (b : Fin 2) (i i' : Tgt)
    (v : Bits (P.qlen b)) :
    seedCount (fun w => (P.query i w).2 b = v) =
      seedCount (fun w => (P.query i' w).2 b = v) := by
  let obs (x : ({b} : Finset (Fin 2))) : Bits (P.qlen x) :=
    fun j => v (Fin.cast (congrArg P.qlen (mem_singleton.mp x.property)) j)
  have heq (a : Tgt) (w : P.Seed) :
      (P.query a w).2 b = v ↔ P.coalitionQuery {b} a w = obs := by
    constructor
    · intro h
      funext x
      obtain ⟨x, hx⟩ := x
      obtain rfl := mem_singleton.mp hx
      simpa [obs, Scheme.coalitionQuery] using h
    · intro h
      simpa [obs, Scheme.coalitionQuery] using congrFun h ⟨b, mem_singleton_self b⟩
  simp_rw [seedCount_eq_card_filter, heq]
  exact hP {b} (by simp) i i' obs

private theorem seedCount_congr {Ω : Type} [Fintype Ω] {p q : Ω → Prop} (h : ∀ w, p w ↔ q w) :
    seedCount p = seedCount q :=
  congrArg seedCount (funext fun w => propext (h w))

theorem fork_private (hm : 1 ≤ m) (hP : P.TPrivate 1) (hL : L.TPrivate (m - 1)) (hR : R.TPrivate (n - 1)) :
    (forkScheme P L R).TPrivate (m + n - 1) := by
  intro K hK i i' v
  let KL : Finset (Fin m) := K.preimage (Fin.castAddEmb n) (Fin.castAddEmb n).injective.injOn
  let KR : Finset (Fin n) := K.preimage (Fin.natAddEmb m) (Fin.natAddEmb m).injective.injOn
  let vL (b : KL) : Bits (L.qlen b) := fun j =>
    v ⟨b.val.castAdd n, mem_preimage.mp b.property⟩
      (Fin.cast (forkLength_left L.qlen R.qlen b.val).symm j)
  let vR (b : KR) : Bits (R.qlen b) := fun j =>
    v ⟨b.val.natAdd m, mem_preimage.mp b.property⟩
      (Fin.cast (forkLength_right L.qlen R.qlen b.val).symm j)
  have hsplit (a : Tgt) (ω : P.Seed × L.Seed × R.Seed) :
      (forkScheme P L R).coalitionQuery K a ω = v ↔
        L.coalitionQuery KL ((P.query a ω.1).2 0) ω.2.1 = vL ∧
        R.coalitionQuery KR ((P.query a ω.1).2 1) ω.2.2 = vR := by
    constructor
    · intro h
      constructor
      · funext b j
        have he := congrFun (congrFun h ⟨b.val.castAdd n, mem_preimage.mp b.property⟩)
          (Fin.cast (forkLength_left L.qlen R.qlen b.val).symm j)
        simpa [Scheme.coalitionQuery, forkScheme, forkBits, vL] using he
      · funext b j
        have he := congrFun (congrFun h ⟨b.val.natAdd m, mem_preimage.mp b.property⟩)
          (Fin.cast (forkLength_right L.qlen R.qlen b.val).symm j)
        simpa [Scheme.coalitionQuery, forkScheme, forkBits, vR] using he
    · rintro ⟨hl, hr⟩
      funext b
      obtain ⟨b, hb⟩ := b
      revert hb
      induction b using Fin.addCases with
      | left b =>
          intro hb
          funext j
          have he := congrFun (congrFun hl ⟨b, mem_preimage.mpr hb⟩)
            (Fin.cast (forkLength_left L.qlen R.qlen b) j)
          have hj : Fin.cast (forkLength_left L.qlen R.qlen b).symm
              (Fin.cast (forkLength_left L.qlen R.qlen b) j) = j := Fin.ext rfl
          simpa [Scheme.coalitionQuery, forkScheme, forkBits, vL, hj] using he
      | right b =>
          intro hb
          funext j
          have he := congrFun (congrFun hr ⟨b, mem_preimage.mpr hb⟩)
            (Fin.cast (forkLength_right L.qlen R.qlen b) j)
          have hj : Fin.cast (forkLength_right L.qlen R.qlen b).symm
              (Fin.cast (forkLength_right L.qlen R.qlen b) j) = j := Fin.ext rfl
          simpa [Scheme.coalitionQuery, forkScheme, forkBits, vR, hj] using he
  have hsmall : KL.card ≤ m - 1 ∨ KR.card ≤ n - 1 := by
    have hlt : K.card < (univ : Finset (Fin (m + n))).card := by
      simpa only [card_univ, Fintype.card_fin] using
        (show K.card < m + n by omega)
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hlt
    revert hb
    induction b using Fin.addCases with
    | left b =>
        intro hb
        have hltL := card_lt_univ_of_notMem (s := KL) (x := b)
          (fun hm => hb (mem_preimage.mp hm))
        rw [Fintype.card_fin] at hltL
        exact Or.inl (by omega)
    | right b =>
        intro hb
        have hltR := card_lt_univ_of_notMem (s := KR) (x := b)
          (fun hm => hb (mem_preimage.mp hm))
        rw [Fintype.card_fin] at hltR
        exact Or.inr (by omega)
  let countL (q : Bits (P.qlen 0)) := seedCount (fun w => L.coalitionQuery KL q w = vL)
  let countR (q : Bits (P.qlen 1)) := seedCount (fun w => R.coalitionQuery KR q w = vR)
  have count_query (a : Tgt) :
      seedCount (fun w => (forkScheme P L R).coalitionQuery K a w = v) =
        ∑ w : P.Seed, countL ((P.query a w).2 0) * countR ((P.query a w).2 1) :=
    (seedCount_congr (hsplit a)).trans
      (seedCount_fork (fun (w : P.Seed) (x : L.Seed) => L.coalitionQuery KL ((P.query a w).2 0) x = vL)
        (fun (w : P.Seed) (y : R.Seed) => R.coalitionQuery KR ((P.query a w).2 1) y = vR))
  refine (seedCount_eq_card_filter (dec := _) _).symm.trans
    ((count_query i).trans (Eq.trans ?_ ((count_query i').symm.trans
      (seedCount_eq_card_filter (dec := _) _))))
  rcases hsmall with hsmall | hsmall
  · have hc (q : Bits (P.qlen 0)) : countL q = countL 0 := by
      exact (seedCount_eq_card_filter (dec := _) _).trans
        ((hL KL hsmall q 0 vL).trans (seedCount_eq_card_filter (dec := _) _).symm)
    simp_rw [hc, ← mul_sum]
    exact congrArg (countL 0 * ·) (sum_comp_eq_of_seedCount (one_server_seedCount hP 1 i i') countR)
  · have hc (q : Bits (P.qlen 1)) : countR q = countR 0 := by
      exact (seedCount_eq_card_filter (dec := _) _).trans
        ((hR KR hsmall q 0 vR).trans (seedCount_eq_card_filter (dec := _) _).symm)
    simp_rw [hc, ← sum_mul]
    exact congrArg (· * countR 0) (sum_comp_eq_of_seedCount (one_server_seedCount hP 0 i i') countL)

end DesignPIR.Lib.TPrivate
