import DesignPIR.Defs.Schemes

/-!
# Sanity checks for `def:pir` (`Defs/Schemes.lean`)

These are proved facts about the definitions, so that the reviewer can see that they mean what
the paper means. They are not used by any proof.

* `tPrivate_iff_lawOf`: the counting form of `t`-privacy is equality of the joint
  distributions of the coalition's queries under a uniform seed (as `Measure`s, `lawOf`).
* `download`: the one-server scheme that sends the whole database is correct, private, linear,
  and has communication `n`.
* `unitVector`: the one-server scheme that sends `e_i` is correct but **not** private when
  `n ≥ 2`, so privacy is not vacuous.
* `xorScheme`: the classical two-server scheme (`ω` and `ω + e_i`) is correct, private and
  linear, so privacy is satisfiable by a scheme whose queries depend on the target.
* `productScheme`: a scheme that reconstructs `ans₀ · ans₁` from constant answers `1` has neither
  linear reconstruction nor linear answers, so neither notion is vacuous.
-/

namespace DesignPIR.Sanity

open DesignPIR Finset

/-! ### Privacy is equality of distributions -/

section Privacy

variable {DB Tgt Val : Type} {s : ℕ}

open MeasureTheory

/-- The uniform distribution on a finite nonempty type, as a measure on its discrete σ-algebra. -/
noncomputable def uniformOn (Ω : Type) [Fintype Ω] : @Measure Ω ⊤ :=
  @Measure.uniformOfFinset Ω ⊤ Finset.univ

/-- The distribution of `f(ω)` for a uniform `ω ∈ Ω` (discrete σ-algebras on both sides). -/
noncomputable def lawOf {Ω β : Type} [Fintype Ω] (f : Ω → β) : @Measure β ⊤ :=
  @Measure.map Ω β ⊤ ⊤ f (uniformOn Ω)

/-- `Pr[f(ω) = v] = |{ω : f(ω) = v}| / |Ω|`. -/
theorem lawOf_singleton {Ω β : Type} [Fintype Ω] [DecidableEq β] (f : Ω → β) (v : β) :
    lawOf f {v} = ((univ.filter fun ω => f ω = v).card : ENNReal) / (univ : Finset Ω).card := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace β := ⊤
  rw [lawOf, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, uniformOn,
    Measure.uniformOfFinset_apply]
  congr 3
  ext ω
  simp

/-- The counting form of `t`-privacy (`Scheme.TPrivate`) is the paper's: for every coalition of
at most `t` servers, the joint distribution of its queries under a uniform seed is the same for
all targets. -/
theorem tPrivate_iff_lawOf (P : Scheme DB Tgt Val s) (t : ℕ) :
    P.TPrivate t ↔ ∀ K : Finset (Fin s), K.card ≤ t → ∀ i i' : Tgt,
      lawOf (P.coalitionQuery K i) = lawOf (P.coalitionQuery K i') := by
  have hc0 : ((univ : Finset P.Seed).card : ENNReal) ≠ 0 := by simp
  have hct : ((univ : Finset P.Seed).card : ENNReal) ≠ ⊤ := by simp
  constructor
  · intro h K hK i i'
    let _ : MeasurableSpace ((b : K) → Bits (P.qlen b)) := ⊤
    refine Measure.ext_of_singleton fun v => ?_
    rw [lawOf_singleton, lawOf_singleton]
    congr 2
    exact_mod_cast h K hK i i' v
  · intro h K hK i i' v
    have := congrArg (fun μ => μ {v}) (h K hK i i')
    simp only [lawOf_singleton] at this
    rw [ENNReal.div_eq_div_iff hc0 hct hc0 hct] at this
    have := (ENNReal.mul_right_inj hc0 hct).1 this
    exact_mod_cast this

end Privacy

/-! ### Download: a positive control -/

/-- The one-server scheme that sends the whole database. -/
abbrev download (n : ℕ) : PIRScheme n 1 where
  Seed := Unit
  State := Fin n
  qlen := fun _ => 0
  alen := fun _ => n
  query := fun i _ => (i, fun _ => Fin.elim0)
  answer := fun _ x _ => x
  reconstruct := fun i ans => ans 0 i

theorem download_correct (n : ℕ) : (download n).Correct (pirTask n) := by
  intro x i ω
  rfl

theorem download_private (n : ℕ) : (download n).TPrivate 1 := by
  intro K _ i i' v
  have : ∀ ω, (download n).coalitionQuery K i ω = (download n).coalitionQuery K i' ω :=
    fun ω => funext fun b => funext fun j => Fin.elim0 j
  simp only [this]

theorem download_linearAnswers (n : ℕ) : (download n).LinearAnswers :=
  fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem download_linearReconstruction (n : ℕ) : (download n).LinearReconstruction := by
  intro (st : Fin n)
  refine ⟨fun _ => (Pi.single st 1 : Bits n), fun (x : Fin 1 → Bits n) => ?_⟩
  show x 0 st = ∑ b : Fin 1, ∑ j : Fin n, (Pi.single st 1 : Bits n) j * x b j
  simp [Pi.single_apply]

theorem download_comm (n : ℕ) : (download n).comm = n := by
  simp [Scheme.comm, download]

/-! ### Sending `e_i`: a negative control for privacy -/

/-- The one-server scheme that sends the unit vector `e_i` and receives `⟨e_i, x⟩ = x_i`. -/
abbrev unitVector (n : ℕ) : PIRScheme n 1 where
  Seed := Unit
  State := Unit
  qlen := fun _ => n
  alen := fun _ => 1
  query := fun i _ => ((), fun _ => Pi.single i 1)
  answer := fun _ x q => fun _ => ∑ j, q j * x j
  reconstruct := fun _ ans => ans 0 0

theorem unitVector_correct (n : ℕ) : (unitVector n).Correct (pirTask n) := by
  intro x i ω
  simp [unitVector, pirTask, Pi.single_apply]

/-- Sending `e_i` is not private once there are two records. -/
theorem unitVector_not_private (n : ℕ) (hn : 2 ≤ n) : ¬ (unitVector n).TPrivate 1 := by
  classical
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have key := h {0} (by simp) i₀ i₁ ((unitVector n).coalitionQuery {0} i₀ ())
  have hne : (unitVector n).coalitionQuery {0} i₁ () ≠
      (unitVector n).coalitionQuery {0} i₀ () := by
    intro he
    have := congrFun (congrFun he ⟨0, by simp⟩) i₁
    simp [Scheme.coalitionQuery, unitVector, i₀, i₁, Pi.single_apply] at this
  have h0 : (univ.filter fun ω => (unitVector n).coalitionQuery {0} i₀ ω =
      (unitVector n).coalitionQuery {0} i₀ ()).card = 1 := by
    rw [Finset.filter_true_of_mem (fun ω _ => by cases ω; rfl)]
    rfl
  have h1 : (univ.filter fun ω => (unitVector n).coalitionQuery {0} i₁ ω =
      (unitVector n).coalitionQuery {0} i₀ ()).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ω _
    cases ω
    exact hne
  omega

/-! ### The two-server XOR scheme: privacy with target-dependent queries -/

theorem bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 :=
  funext fun k => CharTwo.add_self_eq_zero (x k)

/-- The classical two-server scheme: server `0` gets a uniform `ω ∈ 𝔽₂ⁿ`, server `1` gets
`ω + e_i`, each answers the inner product with the database, and the client adds the answers. -/
abbrev xorScheme (n : ℕ) : PIRScheme n 2 where
  Seed := Bits n
  State := Unit
  qlen := fun _ => n
  alen := fun _ => 1
  query := fun i ω => ((), fun b => if b = 0 then ω else ω + Pi.single i 1)
  answer := fun _ x q => fun _ => ∑ j, q j * x j
  reconstruct := fun _ ans => ans 0 0 + ans 1 0

theorem xorScheme_correct (n : ℕ) : (xorScheme n).Correct (pirTask n) := by
  intro x i (ω : Bits n)
  show (∑ j, ω j * x j) + (∑ j, (ω + Pi.single i 1 : Bits n) j * x j) = x i
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem xorScheme_linearAnswers (n : ℕ) : (xorScheme n).LinearAnswers := by
  intro b (q : Bits n)
  refine ⟨fun x y => funext fun _ => ?_, fun c x => funext fun _ => ?_⟩
  · show ∑ j, q j * (x j + y j) = (∑ j, q j * x j) + (∑ j, q j * y j)
    simp [mul_add, Finset.sum_add_distrib]
  · show ∑ j, q j * (c * x j) = c * ∑ j, q j * x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem xorScheme_linearReconstruction (n : ℕ) : (xorScheme n).LinearReconstruction := by
  intro st
  refine ⟨fun _ _ => 1, fun (x : Fin 2 → Bits 1) => ?_⟩
  show x 0 0 + x 1 0 = ∑ b : Fin 2, ∑ j : Fin 1, 1 * x b j
  simp [Fin.sum_univ_two]

theorem xorScheme_private (n : ℕ) : (xorScheme n).TPrivate 1 := by
  classical
  intro K hK i i' v
  obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.1 hK
  rcases Finset.subset_singleton_iff.1 hb with rfl | rfl
  · -- no server: the coalition sees nothing
    have : ∀ j ω, (xorScheme n).coalitionQuery ∅ j ω = v :=
      fun j ω => funext fun c => absurd c.2 (Finset.notMem_empty _)
    simp only [this]
  · -- one server `b`: for every target, every value has exactly one preimage
    have one : ∀ j : Fin n,
        (univ.filter fun ω => (xorScheme n).coalitionQuery {b} j ω = v).card = 1 := by
      intro j
      let c : ({b} : Finset (Fin 2)) := ⟨b, Finset.mem_singleton_self b⟩
      let z : Bits n := v c
      have key : ∀ ω : Bits n, (xorScheme n).coalitionQuery {b} j ω = v ↔
          (if b = 0 then ω else ω + Pi.single j 1) = z := by
        intro ω
        constructor
        · intro h
          exact congrFun h c
        · intro h
          funext c'
          have hc' : c' = c := Subtype.ext (Finset.mem_singleton.1 c'.2)
          subst hc'
          exact h
      rw [Finset.card_eq_one]
      refine ⟨if b = 0 then z else z + Pi.single j 1, ?_⟩
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, key]
      by_cases h0 : b = 0
      · simp [h0]
      · simp only [h0, ite_false]
        constructor
        · intro h
          rw [← h, add_assoc, bits_add_self, add_zero]
        · intro h
          rw [h, add_assoc, bits_add_self, add_zero]
    rw [one i, one i']

/-! ### Multiplying the answers: a negative control for linearity -/

/-- A two-server scheme that multiplies the answers, which are the constant `1`. -/
abbrev productScheme (n : ℕ) : PIRScheme n 2 where
  Seed := Unit
  State := Unit
  qlen := fun _ => 0
  alen := fun _ => 1
  query := fun _ _ => ((), fun _ => Fin.elim0)
  answer := fun _ _ _ => fun _ => 1
  reconstruct := fun _ ans => ans 0 0 * ans 1 0

/-- Reconstruction by `ans₀ · ans₁` is not `F_2`-linear. -/
theorem productScheme_not_linearReconstruction (n : ℕ) :
    ¬ (productScheme n).LinearReconstruction := by
  intro h
  obtain ⟨c, hc⟩ := h ()
  have e : ∀ a b : F2, a * b = c 0 0 * a + c 1 0 * b := by
    intro a b
    have := hc (fun k _ => if k = 0 then a else b)
    simpa [Fin.sum_univ_two] using this
  have h10 := e 1 0
  have h01 := e 0 1
  have h11 := e 1 1
  simp at h10 h01
  rw [← h10, ← h01] at h11
  simp at h11

/-- Constant answers `1` are not linear in the database. -/
theorem productScheme_not_linearAnswers (n : ℕ) : ¬ (productScheme n).LinearAnswers := by
  intro h
  have := congrFun ((h 0 Fin.elim0).map_add 0 0) 0
  simp at this

end DesignPIR.Sanity
