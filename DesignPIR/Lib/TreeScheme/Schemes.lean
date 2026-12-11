import DesignPIR.Defs.TPrivate
import DesignPIR.Lib.Tasks.Padding

/-! Scheme constructions and linearity tools for the server-tree induction. -/

namespace DesignPIR.Lib.TreeScheme

open Finset

open Classical in
/-- The design answer description at a leaf, for any number of components at its
parent level. -/
def SubtreeLeafAnswers {r s : ℕ} {DB Array Tgt Val : Type}
    [AddCommGroup Array] [Module F2 Array] (L : LevelData r) (components : ℕ)
    (encode : DB → Array) (P : Scheme DB Tgt Val s) (b : Fin s) (ℓ : Fin r) : Prop :=
  let I := Fin components
  let Alphabet := L.Alphabet ℓ.val ℓ.isLt.le
  let Query := TableCoordinate Alphabet (L.queryDictionary ℓ)
  let Answer := TableCoordinate Alphabet (L.answerDictionary ℓ)
  P.qlen b = components * L.queryCount ℓ ∧
  P.alen b = components * L.answerCount ℓ ∧
  ∃ (queryCoord : (I × Query) ≃ Fin (P.qlen b))
    (answerCoord : (I × Answer) ≃ Fin (P.alen b))
    (arrays : Array →ₗ[F2] ProductArrays Alphabet (L.width ℓ) I),
    ∀ db q κ a, P.answer b db q (answerCoord (κ, a)) =
      designAnswer (L.design ℓ) (arrays (encode db) κ) (fun u => q (queryCoord (κ, u))) a

section Scheme

variable {DB DB' Tgt Tgt' Val Val' : Type} {s s' : ℕ}

/-- Change the interfaces of a scheme through fixed maps on databases, targets and values. -/
def adaptScheme (P : Scheme DB Tgt Val s) (dbMap : DB' → DB) (targetMap : Tgt' → Tgt)
    (valueMap : Val → Val') : Scheme DB' Tgt' Val' s where
  Seed := P.Seed
  State := P.State
  qlen := P.qlen
  alen := P.alen
  query t := P.query (targetMap t)
  answer b db := P.answer b (dbMap db)
  reconstruct st ans := valueMap (P.reconstruct st ans)

theorem adaptScheme_correct (P : Scheme DB Tgt Val s)
    (dbMap : DB' → DB) (targetMap : Tgt' → Tgt) (valueMap : Val → Val')
    {f : DB → Tgt → Val} (hf : P.Correct f) :
    (adaptScheme P dbMap targetMap valueMap).Correct
      (fun db t => valueMap (f (dbMap db) (targetMap t))) :=
  fun db t ω => congrArg valueMap (hf (dbMap db) (targetMap t) ω)

theorem adaptScheme_tPrivate (P : Scheme DB Tgt Val s)
    (dbMap : DB' → DB) (targetMap : Tgt' → Tgt) (valueMap : Val → Val')
    {t : ℕ} (h : P.TPrivate t) : (adaptScheme P dbMap targetMap valueMap).TPrivate t :=
  fun K hK i i' v => h K hK (targetMap i) (targetMap i') v

theorem adaptScheme_leafAnswers {r m : ℕ} {Array : Type} [AddCommGroup Array] [Module F2 Array]
    (L : LevelData r) (ξ : DB → Array) (P : Scheme DB Tgt Val s)
    (dbMap : DB' → DB) (targetMap : Tgt' → Tgt) (valueMap : Val → Val')
    (b : Fin s) (ℓ : Fin r) (h : SubtreeLeafAnswers L m ξ P b ℓ) :
    SubtreeLeafAnswers L m (ξ ∘ dbMap) (adaptScheme P dbMap targetMap valueMap) b ℓ := by
  obtain ⟨hq, ha, qCoord, aCoord, arrays, h⟩ := h
  exact ⟨hq, ha, qCoord, aCoord, arrays, fun db => h (dbMap db)⟩

theorem inheritsAnswers_leafAnswers {r m : ℕ} {Array : Type}
    [AddCommGroup Array] [Module F2 Array] (L : LevelData r) (ξ : DB → Array)
    (P : Scheme DB Tgt Val s) (Q : Scheme DB Tgt' Val' s')
    (e : Fin s' ↪ Fin s) (h : P.InheritsAnswers Q e)
    (b : Fin s') (ℓ : Fin r) (hQ : SubtreeLeafAnswers L m ξ Q b ℓ) :
    SubtreeLeafAnswers L m ξ P (e b) ℓ := by
  obtain ⟨hq, ha, hAnswer⟩ := h b
  obtain ⟨hqQ, haQ, qCoord, aCoord, arrays, hQ⟩ := hQ
  refine ⟨hq.trans hqQ, ha.trans haQ, qCoord.trans (finCongr hq.symm),
    aCoord.trans (finCongr ha.symm), arrays, ?_⟩
  intro db q κ c
  let q' : Bits (Q.qlen b) := fun k => q (Fin.cast hq.symm k)
  calc
    _ = Q.answer b db q' (aCoord (κ, c)) := by
      simpa only [q', Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] using
        hAnswer db q' (aCoord (κ, c))
    _ = _ := hQ db q' κ c

/-- A leaf takes the parent query as its query and returns the parent answer directly. -/
def leafScheme (P : Scheme DB Tgt Val 2) (b : Fin 2) :
    Scheme DB (Bits (P.qlen b)) (Bits (P.alen b)) 1 where
  Seed := Unit
  State := Unit
  qlen := fun _ => P.qlen b
  alen := fun _ => P.alen b
  query q _ := ((), fun _ => q)
  answer _ := P.answer b
  reconstruct _ ans := ans 0

theorem leafScheme_correct (P : Scheme DB Tgt Val 2) (b : Fin 2) :
    (leafScheme P b).Correct (P.answer b) :=
  fun _ _ _ => rfl

theorem leafScheme_tPrivate (P : Scheme DB Tgt Val 2) (b : Fin 2) :
    (leafScheme P b).TPrivate 0 := by
  classical
  intro K hK i i' v
  have h (t : Bits (P.qlen b)) (ω : (leafScheme P b).Seed) :
      (leafScheme P b).coalitionQuery K t ω = v := by
    funext k
    exact False.elim (Finset.notMem_empty k.val
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hK) ▸ k.property))
  simp only [h]

theorem leafScheme_leafAnswers {r m : ℕ} {Array : Type} [AddCommGroup Array] [Module F2 Array]
    (L : LevelData r) (ξ : DB → Array) (P : Scheme DB Tgt Val 2)
    (b : Fin 2) (ℓ : Fin r) (h : SubtreeLeafAnswers L m ξ P b ℓ) (k : Fin 1) :
    SubtreeLeafAnswers L m ξ (leafScheme P b) k ℓ := h

end Scheme

section Linear

variable {DB Tgt Val : Type} {s : ℕ}

theorem linearAnswers_of_leafAnswers {r : ℕ} [AddCommGroup DB] [Module F2 DB] (L : LevelData r)
    (counts : Fin r → ℕ) (P : Scheme DB Tgt Val s)
    (h : ∀ b, ∃ ℓ : Fin r, SubtreeLeafAnswers L (counts ℓ) id P b ℓ) :
    P.LinearAnswers := by
  classical
  intro b q
  obtain ⟨ℓ, _, _, qCoord, aCoord, arrays, h⟩ := h b
  constructor
  · intro ξ ψ
    funext j
    obtain ⟨⟨κ, c⟩, rfl⟩ := aCoord.surjective j
    simp only [Pi.add_apply, h, id_eq, map_add, designAnswer, add_mul, sum_add_distrib]
  · intro a ξ
    funext j
    obtain ⟨⟨κ, c⟩, rfl⟩ := aCoord.surjective j
    simp only [Pi.smul_apply, h, id_eq, map_smul, designAnswer, smul_eq_mul, mul_sum, mul_assoc]

/-- The padding operation of the design scheme is linear in the unpadded arrays. -/
def padArrays {Alphabet I : Type} [DecidableEq Alphabet] {D w : ℕ}
    (hw : D ≤ w) (diamond : Alphabet) :
    ProductArrays Alphabet D I →ₗ[F2] ProductArrays Alphabet w I :=
  LinearMap.pi fun κ => (Tasks.padArrayLinear hw diamond).comp (LinearMap.proj κ)

variable [AddCommGroup DB] [Module F2 DB]

private theorem exists_linear_factor {W : Type} [AddCommGroup W] [Module F2 W]
    [AddCommGroup Val] [Module F2 Val]
    (A : DB →ₗ[F2] W) (f : DB →ₗ[F2] Val) (R : W → Val)
    (h : ∀ x, R (A x) = f x) :
    ∃ g : W →ₗ[F2] Val, ∀ x, g (A x) = f x := by
  have hker : LinearMap.ker A ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hzero := h 0
    rw [map_zero, map_zero] at hzero
    simpa only [hx, hzero] using (h x).symm
  let g₀ : LinearMap.range A →ₗ[F2] Val :=
    ((LinearMap.ker A).liftQ f hker).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := g₀.exists_extend
  refine ⟨g, fun x => ?_⟩
  have he := LinearMap.congr_fun hg (A.rangeRestrict x)
  change g (A x) = g₀ (A.rangeRestrict x) at he
  rw [he]
  simp only [g₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hx : A.quotKerEquivRange.symm (A.rangeRestrict x) = A.ker.mkQ x :=
    A.quotKerEquivRange_symm_apply_image x (A.rangeRestrict x).property
  rw [hx]
  rfl

private noncomputable def answerMap (P : Scheme DB Tgt Val s) (hLin : P.LinearAnswers)
    (t : Tgt) (ω : P.Seed) : DB →ₗ[F2] ((b : Fin s) → Bits (P.alen b)) :=
  LinearMap.pi fun b => IsLinearMap.mk' _ (hLin b ((P.query t ω).2 b))

/-- Use the target and seed as state to select a linear reconstruction. -/
def withLinearDecoder [AddCommGroup Val] [Module F2 Val] (P : Scheme DB Tgt Val s)
    (dec : (t : Tgt) → P.Seed → ((b : Fin s) → Bits (P.alen b)) →ₗ[F2] Val) :
    Scheme DB Tgt Val s where
  Seed := P.Seed
  State := Tgt × P.Seed
  qlen := P.qlen
  alen := P.alen
  query t ω := ((t, ω), (P.query t ω).2)
  answer := P.answer
  reconstruct st := dec st.1 st.2

omit [AddCommGroup DB] [Module F2 DB] in
/-- A scalar linear decoder is an inner product in the two nested coordinate bases. -/
theorem linearReconstruction_of_vector (P : Scheme DB Tgt F2 s)
    (hLinear : P.LinearReconstructionVector) : P.LinearReconstruction := by
  classical
  intro st
  let L := IsLinearMap.mk' _ (hLinear st)
  refine ⟨fun b j => L (Pi.single b (Pi.single j 1)), fun x => ?_⟩
  change L x = _
  have h (b : Fin s) :
      L (Pi.single b (x b)) = ∑ j, L (Pi.single b (Pi.single j 1)) * x b j := by
    let single := LinearMap.single F2 (fun b => Bits (P.alen b)) b
    change L (single (x b)) = _
    have hb : (∑ j, Pi.single j (x b j)) = x b :=
      funext fun j => by simpa only [Finset.sum_apply] using Fintype.sum_pi_single j (x b)
    conv_lhs => rw [← hb, map_sum single, map_sum L]
    apply sum_congr rfl
    intro j _
    change L (Pi.single b (Pi.single j (x b j))) = _
    calc
      L (Pi.single b (Pi.single j (x b j))) =
          L (x b j • Pi.single b (Pi.single j 1)) := by
        rw [← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      _ = _ := by rw [map_smul, smul_eq_mul, mul_comm]
  have hx : (∑ b, Pi.single b (x b)) = x :=
    funext fun b => by simpa only [Finset.sum_apply] using Fintype.sum_pi_single b x
  conv_lhs => rw [← hx, map_sum L]
  exact sum_congr rfl fun b _ => h b

omit [AddCommGroup DB] [Module F2 DB] in
theorem adaptScheme_linearReconstructionVector {Val' : Type} [AddCommGroup Val] [Module F2 Val]
    [AddCommGroup Val'] [Module F2 Val'] (P : Scheme DB Tgt Val s)
    {DB' Tgt' : Type} (dbMap : DB' → DB) (targetMap : Tgt' → Tgt) (valueMap : Val →ₗ[F2] Val')
    (h : P.LinearReconstructionVector) :
    (adaptScheme P dbMap targetMap valueMap).LinearReconstructionVector :=
  fun st => (valueMap.comp (IsLinearMap.mk' _ (h st))).isLinear

/-- A correct scheme for a linear task on a full vector space has a linear decoder when its
answers are linear. The state stores the target and seed while the original queries and
answers are used. -/
theorem exists_linear_decoder [AddCommGroup Val] [Module F2 Val] (P : Scheme DB Tgt Val s)
    (hLin : P.LinearAnswers) (f : Tgt → DB →ₗ[F2] Val)
    (hCorrect : P.Correct (fun db t => f t db)) :
    ∃ dec : (t : Tgt) → P.Seed → ((b : Fin s) → Bits (P.alen b)) →ₗ[F2] Val,
      (withLinearDecoder P dec).Correct (fun db t => f t db) ∧
      (withLinearDecoder P dec).LinearReconstructionVector := by
  classical
  have h (t : Tgt) (ω : P.Seed) :
      ∃ g : ((b : Fin s) → Bits (P.alen b)) →ₗ[F2] Val,
        ∀ x, g (answerMap P hLin t ω x) = f t x :=
    exists_linear_factor (answerMap P hLin t ω) (f t)
      (P.reconstruct (P.query t ω).1) (fun x => hCorrect x t ω)
  choose dec hdec using h
  exact ⟨dec, fun db t ω => hdec t ω db, fun st => (dec st.1 st.2).isLinear⟩

end Linear

end DesignPIR.Lib.TreeScheme
