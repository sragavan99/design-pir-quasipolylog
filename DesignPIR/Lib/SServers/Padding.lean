import DesignPIR.Defs.MultiServer

/-! # Padding a scheme with servers whose messages are empty -/

namespace DesignPIR.Lib.SServers

open Finset

private def padLength {s : ℕ} (l : Fin s → ℕ) (t : ℕ) : Fin (s + t) → ℕ :=
  Fin.addCases l (fun _ => 0)

private theorem pad_length_left {s t : ℕ} (l : Fin s → ℕ) (b : Fin s) :
    padLength l t (b.castAdd t) = l b := by
  simp [padLength]

private def padMessages {s t : ℕ} {l : Fin s → ℕ} (msg : (b : Fin s) → Bits (l b)) :
    (b : Fin (s + t)) → Bits (padLength l t b) :=
  Fin.addCases (fun b j => msg b (Fin.cast (pad_length_left l b) j)) (fun _ _ => 0)

private theorem pad_messages_left {s t : ℕ} {l : Fin s → ℕ}
    (msg : (b : Fin s) → Bits (l b)) (b : Fin s) (j : Fin (padLength l t (b.castAdd t))) :
    padMessages msg (b.castAdd t) j = msg b (Fin.cast (pad_length_left l b) j) := by
  simp [padMessages, Fin.addCases_left]

private theorem pad_messages_right {s t : ℕ} {l : Fin s → ℕ}
    (msg : (b : Fin s) → Bits (l b)) (b : Fin t) (j : Fin (padLength l t (Fin.natAdd s b))) :
    padMessages msg (Fin.natAdd s b) j = 0 := by
  simp [padMessages, Fin.addCases_right]

private def restrictMessages {s t : ℕ} {l : Fin s → ℕ}
    (msg : (b : Fin (s + t)) → Bits (padLength l t b)) (b : Fin s) : Bits (l b) :=
  fun j => msg (b.castAdd t) (Fin.cast (pad_length_left l b).symm j)

/-- Add `t` servers that receive and return empty strings. -/
def padScheme {n s : ℕ} (P : PIRScheme n s) (t : ℕ) : PIRScheme n (s + t) where
  Seed := P.Seed
  State := P.State
  qlen := padLength P.qlen t
  alen := padLength P.alen t
  query := fun i ω => ((P.query i ω).1, padMessages (P.query i ω).2)
  answer := fun b db =>
    Fin.addCases (motive := fun b => Bits (padLength P.qlen t b) → Bits (padLength P.alen t b))
      (fun b q j => P.answer b db (q ∘ Fin.cast (pad_length_left P.qlen b).symm)
        (Fin.cast (pad_length_left P.alen b) j))
      (fun _ _ _ => 0) b
  reconstruct := fun st a => P.reconstruct st (restrictMessages a)

theorem pad_scheme_correct {n s : ℕ} (P : PIRScheme n s) (t : ℕ)
    (h : P.Correct (pirTask n)) : (padScheme P t).Correct (pirTask n) := by
  intro db i (ω : P.Seed)
  have hquery (b : Fin s) : padMessages (P.query i ω).2 (b.castAdd t) ∘
      Fin.cast (pad_length_left P.qlen b).symm = (P.query i ω).2 b := by
    funext u
    rw [Function.comp_apply, pad_messages_left, Fin.cast_cast, Fin.cast_eq_self]
  change P.reconstruct (P.query i ω).1
    (restrictMessages (fun b => (padScheme P t).answer b db (((padScheme P t).query i ω).2 b))) = _
  have ha : restrictMessages (l := P.alen)
      (fun b => (padScheme P t).answer b db (((padScheme P t).query i ω).2 b)) =
      fun b => P.answer b db ((P.query i ω).2 b) := by
    funext b j
    unfold restrictMessages
    simp only [padScheme, Fin.addCases_left, Fin.cast_cast, Fin.cast_eq_self]
    rw [hquery]
  rw [ha]
  exact h db i ω

theorem pad_scheme_linear_answers {n s : ℕ} (P : PIRScheme n s) (t : ℕ)
    (h : P.LinearAnswers) : (padScheme P t).LinearAnswers := by
  intro b
  refine Fin.addCases (motive := fun b => ∀ q, IsLinearMap F2
    (fun db : Bits n => (padScheme P t).answer b db q)) ?_ ?_ b
  · intro b q
    have hb := h b (q ∘ Fin.cast (pad_length_left P.qlen b).symm)
    constructor
    · intro x y
      funext j
      simp only [padScheme, Fin.addCases_left]
      exact congrFun (hb.map_add x y) (Fin.cast (pad_length_left P.alen b) j)
    · intro c x
      funext j
      simp only [padScheme, Fin.addCases_left]
      exact congrFun (hb.map_smul c x) (Fin.cast (pad_length_left P.alen b) j)
  · intro b q
    have hb : (padScheme P t).alen (Fin.natAdd s b) = 0 := by
      simp [padScheme, padLength, Fin.addCases_right]
    constructor
    · intro x y
      funext j
      exact Fin.elim0 (Fin.cast hb j)
    · intro c x
      funext j
      exact Fin.elim0 (Fin.cast hb j)

theorem pad_scheme_linear_reconstruction {n s : ℕ} (P : PIRScheme n s) (t : ℕ)
    (h : P.LinearReconstruction) : (padScheme P t).LinearReconstruction := by
  intro st
  obtain ⟨c, hc⟩ := h st
  refine ⟨padMessages c, ?_⟩
  intro a
  change P.reconstruct st (restrictMessages a) =
    ∑ b : Fin (s + t), ∑ j, padMessages c b j * a b j
  rw [hc, Fin.sum_univ_add]
  simp only [pad_messages_right, zero_mul, sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro b _
  apply Fintype.sum_equiv (finCongr (pad_length_left P.alen b).symm)
  intro j
  simp only [restrictMessages, pad_messages_left, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]

theorem pad_scheme_comm {n s : ℕ} (P : PIRScheme n s) (t : ℕ) :
    (padScheme P t).comm = P.comm := by
  unfold Scheme.comm
  simp only [Fin.sum_univ_add, padScheme, padLength, Fin.addCases_left, Fin.addCases_right,
    add_zero, sum_const_zero]

open Classical in
private theorem one_private_iff_query_counts {n s : ℕ} (P : PIRScheme n s) :
    P.TPrivate 1 ↔ ∀ (b : Fin s) (i i' : Fin n) (q : Bits (P.qlen b)),
      (univ.filter fun ω => (P.query i ω).2 b = q).card =
        (univ.filter fun ω => (P.query i' ω).2 b = q).card := by
  constructor
  · intro h b i i' q
    let c : ({b} : Finset (Fin s)) := ⟨b, mem_singleton_self b⟩
    let v (d : ({b} : Finset (Fin s))) : Bits (P.qlen d.val) :=
      q ∘ Fin.cast (congrArg P.qlen (Finset.mem_singleton.mp d.property))
    have hv (j : Fin n) (ω : P.Seed) :
        P.coalitionQuery {b} j ω = v ↔ (P.query j ω).2 b = q := by
      constructor
      · intro e
        have he := congrFun e c
        exact he
      · intro e
        funext d
        have hd : d = c := Subtype.ext (Finset.mem_singleton.mp d.property)
        subst d
        exact e
    have hh := h {b} (by simp) i i' v
    simpa only [hv] using hh
  · intro h K hK i i' v
    by_cases hE : K = ∅
    · subst K
      have he (i : Fin n) (ω : P.Seed) : P.coalitionQuery ∅ i ω = v :=
        funext fun c => (Finset.notMem_empty _ c.2).elim
      simp only [he]
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hKb : K = {b} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hb, fun c hc => by
          by_contra hne
          have hle : ({b, c} : Finset (Fin s)).card ≤ K.card :=
            Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩)
          rw [Finset.card_pair (fun e => hne e.symm)] at hle
          omega⟩
      subst K
      let c : ({b} : Finset (Fin s)) := ⟨b, mem_singleton_self b⟩
      have hg (j : Fin n) (ω : P.Seed) :
          P.coalitionQuery {b} j ω = v ↔ (P.query j ω).2 b = v c := by
        constructor
        · intro e
          exact congrFun e c
        · intro e
          funext d
          have hd : d = c := Subtype.ext (Finset.mem_singleton.mp d.property)
          subst d
          exact e
      simpa only [hg] using h b i i' (v c)

private theorem filter_eq_of_iff {A : Type} {S : Finset A} {p q : A → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ a, p a ↔ q a) :
    @Finset.filter A p dp S = @Finset.filter A q dq S :=
  @Finset.filter_congr A p q dp dq S (fun a _ => h a)

theorem pad_scheme_tPrivate {n s : ℕ} (P : PIRScheme n s) (t : ℕ)
    (h : P.TPrivate 1) : (padScheme P t).TPrivate 1 := by
  classical
  apply (one_private_iff_query_counts (padScheme P t)).mpr
  intro b
  refine Fin.addCases (motive := fun b => ∀ (i i' : Fin n) (q : Bits ((padScheme P t).qlen b)),
    (univ.filter fun ω => ((padScheme P t).query i ω).2 b = q).card =
      (univ.filter fun ω => ((padScheme P t).query i' ω).2 b = q).card) ?_ ?_ b
  · intro b i i' (q : Bits (padLength P.qlen t (b.castAdd t)))
    have he (j : Fin n) (ω : P.Seed) :
        ((padScheme P t).query j ω).2 (b.castAdd t) = q ↔
          (P.query j ω).2 b = q ∘ Fin.cast (pad_length_left P.qlen b).symm := by
      change padMessages (P.query j ω).2 (b.castAdd t) = q ↔ _
      constructor
      · intro e
        funext u
        have hh := congrFun e (Fin.cast (pad_length_left P.qlen b).symm u)
        change padMessages (P.query j ω).2 (b.castAdd t) _ = _ at hh
        rw [pad_messages_left, Fin.cast_cast, Fin.cast_eq_self] at hh
        exact hh
      · intro e
        funext u
        rw [pad_messages_left]
        have hh := congrFun e (Fin.cast (pad_length_left P.qlen b) u)
        simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using hh
    convert (one_private_iff_query_counts P).mp h b i i'
      (q ∘ Fin.cast (pad_length_left P.qlen b).symm) using 1 <;>
      apply congrArg Finset.card <;> refine filter_eq_of_iff ?_ ?_ ?_ <;>
      intro ω <;> exact he _ ω
  · intro b i i' q
    have he (j : Fin n) (ω : P.Seed) : ((padScheme P t).query j ω).2 (Fin.natAdd s b) = q := by
      funext u
      have hb : (padScheme P t).qlen (Fin.natAdd s b) = 0 := by
        simp [padScheme, padLength, Fin.addCases_right]
      exact Fin.elim0 (Fin.cast hb u)
    apply congrArg Finset.card
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun _ => he i' ω, fun _ => he i ω⟩

/-- Padding to any larger server count preserves correctness, privacy, linearity and communication. -/
theorem exists_padded_scheme {n s t : ℕ} (P : PIRScheme n s) (hst : s ≤ t)
    (hc : P.Correct (pirTask n)) (hp : P.TPrivate 1) (ha : P.LinearAnswers)
    (hr : P.LinearReconstruction) :
    ∃ Q : PIRScheme n t, Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.LinearAnswers ∧
      Q.LinearReconstruction ∧ Q.comm = P.comm := by
  have he := Nat.add_sub_of_le hst
  rw [← he]
  exact ⟨padScheme P (t - s), pad_scheme_correct P _ hc, pad_scheme_tPrivate P _ hp,
    pad_scheme_linear_answers P _ ha, pad_scheme_linear_reconstruction P _ hr, pad_scheme_comm P _⟩

end DesignPIR.Lib.SServers
