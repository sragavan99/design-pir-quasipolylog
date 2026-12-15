import DesignPIR.Statements.Truncation
import DesignPIR.Lib.Legacy.Statements.Truncation
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower

/-! Prefixes of a stage's lowering traces and their one-step decomposition. -/

namespace DesignPIR.Lib.TruncStages

open Finset

noncomputable section

abbrev StageAnswer (j : ℕ) := Finset (Fin (lagrangeWidth (j + 1)))

abbrev StageEntryMap (j : ℕ) := StageEntries (j + 1) →ₗ[StageField (j + 1)] StageEntries (j + 1)

/-- The answer cap immediately before lowering number `k` at stage `j+1`. -/
def loweringSize (j k : ℕ) : ℕ := 2 * (j + 1) - 1 - k

abbrev LoweringChoice {j : ℕ} (data : LoweringInterpolationData (j + 1)) :=
  Option (StageAnswer j × data.nodes)

def validLoweringChoice {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    (ℓ : ℕ) (a b : StageAnswer j) (choice : LoweringChoice data) : Prop :=
  match choice with
  | none => a.card < ℓ ∧ b = a
  | some (s, _) => a.card = ℓ ∧ b ⊂ a ∧ s ⊆ b

def loweringChoiceWeight {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    (a : StageAnswer j) (choice : LoweringChoice data) : StageField (j + 1) :=
  match choice with
  | none => 1
  | some (s, x) => data.weight a s x

def loweringChoiceMap {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    (a : StageAnswer j) (choice : LoweringChoice data) : StageEntryMap j :=
  match choice with
  | none => LinearMap.id
  | some (s, x) => data.entryMap a s x

/-- The first `n` entries of a lowering trace, including the answer set after those steps. -/
structure TracePrefix (j : ℕ) (lowerings : Fin j → LoweringInterpolationData (j + 1))
    {n : ℕ} (hn : n ≤ j) where
  pivot : Fin (lagrangeWidth (j + 1))
  childAnswerSet : Bool → Finset (Fin (lagrangeWidth j))
  current : Fin (n + 1) → StageAnswer j
  choice : (i : Fin n) → LoweringChoice (lowerings (i.castLE hn))

instance {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j} :
    Finite (TracePrefix j lowerings hn) := by
  let f (t : TracePrefix j lowerings hn) := (t.pivot, t.childAnswerSet, t.current, t.choice)
  refine Finite.of_injective f ?_
  intro t u h
  cases t
  cases u
  simpa only [f, Prod.mk.injEq, TracePrefix.mk.injEq] using h

/-- Whether the prefix obeys each of the scheduled keep or lowering rules. -/
def TracePrefix.Valid {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n ≤ j} (trace : TracePrefix j lowerings hn) : Prop :=
  (∀ c, (trace.childAnswerSet c).card ≤ j) ∧
  trace.current 0 = lagrangeLiftedAnswerSet j trace.pivot trace.childAnswerSet ∧
  ∀ i : Fin n, validLoweringChoice (loweringSize j i.val)
    (trace.current i.castSucc) (trace.current i.succ) (trace.choice i)

abbrev ValidPrefix (j : ℕ) (lowerings : Fin j → LoweringInterpolationData (j + 1))
    {n : ℕ} (hn : n ≤ j) := {trace : TracePrefix j lowerings hn // trace.Valid}

noncomputable instance {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j} :
    Fintype (ValidPrefix j lowerings hn) := Fintype.ofFinite _

def TracePrefix.answer {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n ≤ j} (trace : TracePrefix j lowerings hn) : StageAnswer j :=
  trace.current (Fin.last n)

def TracePrefix.liftedAnswer {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n ≤ j} (trace : TracePrefix j lowerings hn) : StageAnswer j :=
  lagrangeLiftedAnswerSet j trace.pivot trace.childAnswerSet

def TracePrefix.weight {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n ≤ j} (trace : TracePrefix j lowerings hn) : StageField (j + 1) :=
  ∏ i : Fin n, loweringChoiceWeight (trace.current i.castSucc) (trace.choice i)

def TracePrefix.entryMap {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n ≤ j} (trace : TracePrefix j lowerings hn) : StageEntryMap j :=
  (List.ofFn fun i : Fin n => loweringChoiceMap (trace.current i.castSucc) (trace.choice i)).foldl
    (fun acc M => acc.comp M) LinearMap.id

abbrev CappedAnswer (j : ℕ) : Type := (cappedDictionary (X := Fin (lagrangeWidth j)) j : Finset _)

abbrev TraceStart (j : ℕ) := Fin (lagrangeWidth (j + 1)) × (Bool → CappedAnswer j)

abbrev ValidLoweringStep {j : ℕ} (data : LoweringInterpolationData (j + 1))
    (ℓ : ℕ) (a : StageAnswer j) :=
  {v : StageAnswer j × LoweringChoice data // validLoweringChoice ℓ a v.1 v.2}

noncomputable instance {j : ℕ} {data : LoweringInterpolationData (j + 1)} {ℓ : ℕ} {a : StageAnswer j} :
    Fintype (ValidLoweringStep data ℓ a) := Fintype.ofFinite _

theorem cappedAnswer_card_le {j : ℕ} (a : CappedAnswer j) : a.1.card ≤ j :=
  (mem_filter.mp a.property).2

/-- A prefix with no lowering choices consists of a pivot and two capped answer sets. -/
noncomputable def prefixZeroEquiv {j : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1)) :
    ValidPrefix j lowerings (Nat.zero_le j) ≃ TraceStart j where
  toFun t := ⟨t.1.pivot, fun c => ⟨t.1.childAnswerSet c, mem_filter.mpr ⟨mem_univ _, t.2.1 c⟩⟩⟩
  invFun start :=
    ⟨⟨start.1, fun c => (start.2 c).1, fun _ => lagrangeLiftedAnswerSet j start.1
      (fun c => (start.2 c).1), (fun k => Fin.elim0 k)⟩, fun c => cappedAnswer_card_le (start.2 c), rfl, (fun k => Fin.elim0 k)⟩
  left_inv := by
    rintro ⟨⟨p, children, current, choice⟩, h⟩
    apply Subtype.ext
    have hc : (fun _ : Fin 1 => lagrangeLiftedAnswerSet j p children) = current := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact h.2.1.symm
    change TracePrefix.mk p children _ _ = TracePrefix.mk p children current choice
    rw [TracePrefix.mk.injEq]
    exact ⟨rfl, rfl, hc, funext (fun k => Fin.elim0 k)⟩
  right_inv start := by
    rcases start with ⟨p, children⟩
    rfl

def TracePrefix.init {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n + 1 ≤ j} (t : TracePrefix j lowerings hn) :
    TracePrefix j lowerings (Nat.le_of_succ_le hn) :=
  ⟨t.pivot, t.childAnswerSet, Fin.init t.current, Fin.init t.choice⟩

def TracePrefix.snoc {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n + 1 ≤ j} (t : TracePrefix j lowerings (Nat.le_of_succ_le hn)) (b : StageAnswer j)
    (choice : LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)) :
    TracePrefix j lowerings hn :=
  ⟨t.pivot, t.childAnswerSet, Fin.snoc t.current b, Fin.snoc t.choice choice⟩

theorem TracePrefix.Valid.init {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n + 1 ≤ j} {t : TracePrefix j lowerings hn} (ht : t.Valid) : t.init.Valid := by
  refine ⟨ht.1, ht.2.1, fun k => ?_⟩
  exact ht.2.2 k.castSucc

theorem TracePrefix.Valid.snoc {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n + 1 ≤ j} {t : TracePrefix j lowerings (Nat.le_of_succ_le hn)} (ht : t.Valid)
    (b : StageAnswer j) (choice : LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩))
    (hc : validLoweringChoice (loweringSize j n) t.answer b choice) : (t.snoc (hn := hn) b choice).Valid := by
  refine ⟨ht.1, ?_, Fin.lastCases ?_ (fun i => ?_)⟩
  · simpa only [TracePrefix.snoc, Fin.snoc_apply_zero] using ht.2.1
  · simpa only [TracePrefix.snoc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
      Fin.val_last, TracePrefix.answer] using hc
  · simpa only [TracePrefix.snoc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.val_castSucc] using ht.2.2 i

/-- Every longer prefix decomposes into a prefix and one choice at its last answer set. -/
noncomputable def prefixSuccEquiv {j n : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1))
    (hn : n + 1 ≤ j) : ValidPrefix j lowerings hn ≃
    Σ t : ValidPrefix j lowerings (Nat.le_of_succ_le hn),
      ValidLoweringStep (lowerings ⟨n, Nat.lt_of_succ_le hn⟩) (loweringSize j n) t.1.answer where
  toFun t :=
    ⟨⟨t.1.init, t.2.init⟩, ⟨(t.1.answer, t.1.choice (Fin.last n)), t.2.2.2 (Fin.last n)⟩⟩
  invFun t := ⟨t.1.1.snoc t.2.1.1 t.2.1.2, TracePrefix.Valid.snoc (hn := hn) t.1.2 _ _ t.2.2⟩
  left_inv t := by
    apply Subtype.ext
    cases t with
    | mk v h =>
      cases v
      simp only [TracePrefix.init, TracePrefix.snoc, TracePrefix.answer, Fin.snoc_init_self]
  right_inv t := by
    obtain ⟨⟨⟨p, children, current, choice⟩, ht⟩, ⟨⟨b, c⟩, hv⟩⟩ := t
    let C (i : Fin (n + 1)) := LoweringChoice (lowerings (i.castLE hn))
    have hc : Fin.init (α := fun _ => StageAnswer j) (Fin.snoc current b) = current :=
      Fin.init_snoc _ _
    have hd : Fin.init (α := C) (Fin.snoc choice c) = choice := Fin.init_snoc _ _
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext
      exact congrArg₂ (TracePrefix.mk p children) hc hd
    · have hp (x : StageAnswer j × LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)) :
          validLoweringChoice (loweringSize j n) (Fin.init (α := fun _ => StageAnswer j) (Fin.snoc current b) (Fin.last n)) x.1 x.2 ↔
          validLoweringChoice (loweringSize j n) (current (Fin.last n)) x.1 x.2 := by
        rw [hc]
      exact (Subtype.heq_iff_coe_eq hp).2
        (Prod.ext (Fin.snoc_last (α := fun _ => StageAnswer j) b current)
          (Fin.snoc_last (α := C) c choice))

theorem TracePrefix.answer_snoc {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n + 1 ≤ j} (t : TracePrefix j lowerings (Nat.le_of_succ_le hn)) (b : StageAnswer j)
    (choice : LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)) : (t.snoc (hn := hn) b choice).answer = b := by
  simp only [TracePrefix.answer, TracePrefix.snoc, Fin.snoc_last]

theorem TracePrefix.weight_snoc {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n + 1 ≤ j} (t : TracePrefix j lowerings (Nat.le_of_succ_le hn)) (b : StageAnswer j)
    (choice : LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)) :
    (t.snoc (hn := hn) b choice).weight = t.weight * loweringChoiceWeight t.answer choice := by
  rw [TracePrefix.weight, Fin.prod_univ_castSucc]
  simp only [TracePrefix.snoc, Fin.snoc_castSucc, Fin.snoc_last, TracePrefix.answer, TracePrefix.weight]

theorem TracePrefix.entryMap_snoc {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n + 1 ≤ j} (t : TracePrefix j lowerings (Nat.le_of_succ_le hn)) (b : StageAnswer j)
    (choice : LoweringChoice (lowerings ⟨n, Nat.lt_of_succ_le hn⟩)) :
    (t.snoc (hn := hn) b choice).entryMap = t.entryMap.comp (loweringChoiceMap t.answer choice) := by
  rw [TracePrefix.entryMap, List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
  simp only [TracePrefix.snoc, Fin.snoc_castSucc, Fin.snoc_last, TracePrefix.answer, TracePrefix.entryMap]

/-- A full prefix is the recorded trace in the frozen definition. -/
noncomputable def fullPrefixEquiv {j : ℕ} (lowerings : Fin j → LoweringInterpolationData (j + 1)) :
    ValidPrefix j lowerings (Nat.le_refl j) ≃
      {t : StageLoweringTrace j lowerings // t.Valid} where
  toFun t := ⟨⟨t.1.pivot, t.1.childAnswerSet, t.1.current, t.1.choice⟩, by
    refine ⟨t.2.1, t.2.2.1, fun k => ?_⟩
    have h := t.2.2.2 k
    cases hc : t.1.choice k with
    | none => simpa only [validLoweringChoice, loweringSize, hc] using h
    | some value =>
      obtain ⟨s, x⟩ := value
      simpa only [validLoweringChoice, loweringSize, hc] using h⟩
  invFun t := ⟨⟨t.1.pivot, t.1.childAnswerSet, t.1.current, t.1.choice⟩, by
    refine ⟨t.2.1, t.2.2.1, fun k => ?_⟩
    have h := t.2.2.2 k
    cases hc : t.1.choice k with
    | none => simpa only [validLoweringChoice, loweringSize, hc] using h
    | some value =>
      obtain ⟨s, x⟩ := value
      simpa only [validLoweringChoice, loweringSize, hc] using h⟩
  left_inv := by rintro ⟨⟨_, _, _, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _, _⟩, _⟩; rfl


private theorem validLoweringChoice_subset {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    {ℓ : ℕ} {a b : StageAnswer j} {choice : LoweringChoice data}
    (h : validLoweringChoice ℓ a b choice) : b ⊆ a := by
  rcases choice with _ | ⟨s, x⟩
  · exact h.2.le
  · exact h.2.1.le

private theorem validLoweringChoice_card_lt {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    {ℓ : ℕ} {a b : StageAnswer j} {choice : LoweringChoice data}
    (h : validLoweringChoice ℓ a b choice) : b.card < ℓ := by
  rcases choice with _ | ⟨s, x⟩
  · exact h.2.symm ▸ h.1
  · exact (card_lt_card h.2.1).trans_le h.1.le

theorem TracePrefix.current_subset_lifted {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j}
    {t : TracePrefix j lowerings hn} (ht : t.Valid) (k : Fin (n + 1)) :
    t.current k ⊆ t.liftedAnswer := by
  induction k using Fin.induction with
  | zero => rw [ht.2.1]; exact subset_rfl
  | succ i ih => exact (validLoweringChoice_subset (ht.2.2 i)).trans ih

theorem TracePrefix.liftedAnswer_card_le {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j}
    {t : TracePrefix j lowerings hn} (ht : t.Valid) :
    t.liftedAnswer.card ≤ 2 * j + 1 := by
  unfold TracePrefix.liftedAnswer lagrangeLiftedAnswerSet
  refine (card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
  exact (Nat.add_le_add
    (card_image_le.trans (ht.1 false)) (card_image_le.trans (ht.1 true))).trans (by omega)

theorem TracePrefix.answer_card_le {j n : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    {hn : n ≤ j} {t : TracePrefix j lowerings hn} (ht : t.Valid) :
    t.answer.card ≤ loweringSize j n := by
  cases n with
  | zero =>
    have h := t.liftedAnswer_card_le ht
    have ht0 : t.answer = t.liftedAnswer := ht.2.1
    rw [ht0]
    unfold loweringSize
    omega
  | succ n =>
    have h := validLoweringChoice_card_lt (ht.2.2 (Fin.last n))
    change t.answer.card < loweringSize j n at h
    unfold loweringSize at *
    omega

theorem mem_extendedEntryIndices {X : Type} [DecidableEq X] {u a v : Finset X} :
    v ∈ extendedEntryIndices u a ↔ ∃ s ⊆ a, u ∪ s = v := by
  simp only [extendedEntryIndices, mem_image, mem_powerset]

private theorem dependsOn_comp {R S T X : Type} [DecidableEq X]
    {M : EntryVector R X → EntryVector S X} {c : EntryVector S X → T} {u a : Finset X}
    (hM : ∀ v, EntryVector.DependsOn (fun y => M y v) (extendedEntryIndices v a))
    (hc : EntryVector.DependsOn c (extendedEntryIndices u a)) :
    EntryVector.DependsOn (c ∘ M) (extendedEntryIndices u a) := by
  intro y z h
  apply hc
  intro v hv
  obtain ⟨s, hs, rfl⟩ := mem_extendedEntryIndices.mp hv
  apply hM
  intro q hq
  obtain ⟨t, ht, rfl⟩ := mem_extendedEntryIndices.mp hq
  apply h
  exact mem_extendedEntryIndices.mpr ⟨s ∪ t, union_subset hs ht, (union_assoc u s t).symm⟩

private theorem loweringChoice_coordinate_support {j : ℕ} {data : LoweringInterpolationData (j + 1)}
    {ℓ : ℕ} {a b A : StageAnswer j} {choice : LoweringChoice data} (hd : data.Valid ℓ)
    (hs : a ⊆ A) (hc : validLoweringChoice ℓ a b choice) (u : StageAnswer j) :
    EntryVector.DependsOn (fun y => loweringChoiceMap a choice y u) (extendedEntryIndices u A) := by
  intro y z h
  rcases choice with _ | ⟨s, x⟩
  · apply h u
    exact mem_extendedEntryIndices.mpr ⟨∅, empty_subset _, union_empty _⟩
  · apply hd.coordinate_support a hc.1 b hc.2.1 s hc.2.2 x u y z
    intro v hv
    apply h v
    apply mem_extendedEntryIndices.mpr
    obtain rfl | ⟨p, hp, rfl⟩ := mem_insert.mp hv |>.imp id mem_image.mp
    · exact ⟨∅, empty_subset _, union_empty _⟩
    · exact ⟨{p}, singleton_subset_iff.mpr (hs hp), union_singleton p u⟩

theorem TracePrefix.coordinate_support {j n : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)} {hn : n ≤ j}
    (hl : ∀ i : Fin j, (lowerings i).Valid (loweringSize j i.val))
    (t : ValidPrefix j lowerings hn) (u : StageAnswer j) :
    EntryVector.DependsOn (fun y => t.1.entryMap y u)
      (extendedEntryIndices u t.1.liftedAnswer) := by
  induction n with
  | zero =>
    intro y z hyz
    apply hyz u
    exact mem_extendedEntryIndices.mpr ⟨∅, empty_subset _, union_empty _⟩
  | succ n ih =>
    let e := prefixSuccEquiv lowerings hn
    obtain ⟨⟨prev, q⟩, rfl⟩ := e.symm.surjective t
    change EntryVector.DependsOn
      (fun y => (prev.1.snoc (hn := hn) q.1.1 q.1.2).entryMap y u)
      (extendedEntryIndices u prev.1.liftedAnswer)
    rw [TracePrefix.entryMap_snoc]
    apply dependsOn_comp (c := fun y => prev.1.entryMap y u)
    · exact loweringChoice_coordinate_support (hl ⟨n, Nat.lt_of_succ_le hn⟩)
        (prev.1.current_subset_lifted prev.2 _) q.2
    · exact ih prev

theorem prefixZeroEquiv_symm_answer {j : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (start : TraceStart j) : ((prefixZeroEquiv lowerings).symm start).1.answer =
      lagrangeLiftedAnswerSet j start.1 (fun c => (start.2 c).1) := rfl

theorem prefixZeroEquiv_symm_weight {j : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (start : TraceStart j) : ((prefixZeroEquiv lowerings).symm start).1.weight = 1 :=
  Fin.prod_univ_zero _

theorem prefixZeroEquiv_symm_entryMap {j : ℕ} {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (start : TraceStart j) : ((prefixZeroEquiv lowerings).symm start).1.entryMap = LinearMap.id := rfl

end

end DesignPIR.Lib.TruncStages
