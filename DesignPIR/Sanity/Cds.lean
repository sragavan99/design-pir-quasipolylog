import DesignPIR.Defs.Cds
import DesignPIR.Defs.Designs
import DesignPIR.Sanity.Schemes

/-! # Sanity checks for conditional disclosure, private products and secret sharing -/

namespace DesignPIR.Sanity

open Finset MeasureTheory

/-- On a discrete countable range, equal normalized seed counts give equal laws. -/
theorem uniformFiberProb_eq_iff_lawOf_eq {Ω Ψ Out : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype Ψ] [Nonempty Ψ] [Countable Out] (f : Ω → Out) (g : Ψ → Out) :
    (∀ m, uniformFiberProb f m = uniformFiberProb g m) ↔ lawOf f = lawOf g := by
  classical
  let _ : MeasurableSpace Out := ⊤
  rw [Measure.ext_iff_singleton]
  simp only [lawOf_singleton, card_univ, uniformFiberProb]

/-- The privacy condition of `def:cds` is equality of the two transcript laws at inputs
on which the predicate is zero. -/
theorem cdsPrivate_iff_lawOf {Party : Type} [Fintype Party] {Input : Party → Type}
    (P : CDSProtocol Input) (f : ((j : Party) → Input j) → F2) :
    P.Private f ↔ ∀ x, f x = 0 → lawOf (P.transcript x 0) = lawOf (P.transcript x 1) :=
  ⟨fun h x hx => (uniformFiberProb_eq_iff_lawOf_eq _ _).mp (h x hx),
    fun h x hx => (uniformFiberProb_eq_iff_lawOf_eq _ _).mpr (h x hx)⟩

/-- Hiding in `def:ss` is equality of the two laws of the selected vertices' shares. -/
theorem forbiddenGraphHides_iff_lawOf {v : ℕ} (S : ForbiddenGraphSS v) (K : Finset (Fin v)) :
    S.Hides K ↔ lawOf (S.view K 0) = lawOf (S.view K 1) :=
  uniformFiberProb_eq_iff_lawOf_eq _ _

/-- Privacy in `def:private-product` is equivalent to a law for each output bit. Every such law
is realized by the protocol on a fixed input with that bit as output. -/
theorem privateProductPrivate_iff_lawOf {p : ℕ} (P : PrivateProductProtocol p) :
    P.Private ↔ ∃ sim : F2 → @Measure ((j : Fin p) → Bits (P.len j)) ⊤, ∀ x α μ,
      lawOf (P.transcript x α μ) = sim (PrivateProductProtocol.output x α μ) := by
  constructor
  · rintro ⟨sim, h⟩
    exact ⟨fun bit => lawOf (sim bit), fun x α μ =>
      (uniformFiberProb_eq_iff_lawOf_eq _ _).mp (h x α μ)⟩
  · rintro ⟨sim, h⟩
    refine ⟨fun bit => P.transcript 0 0 bit, fun x α μ =>
      (uniformFiberProb_eq_iff_lawOf_eq _ _).mpr ?_⟩
    rw [h x α μ, h 0 0]
    simp [PrivateProductProtocol.output]

/-- Relabeling the uniform seeds by a bijection preserves every point probability. -/
private theorem uniformFiberProb_comp_equiv {Ω Ψ Out : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype Ψ] [Nonempty Ψ] (e : Ω ≃ Ψ) (f : Ψ → Out) (v : Out) :
    uniformFiberProb (f ∘ e) v = uniformFiberProb f v := by
  classical
  have h : (univ.filter fun ρ : Ω => f (e ρ) = v).card =
      (univ.filter fun ρ : Ψ => f ρ = v).card :=
    Finset.card_equiv e (by simp)
  simp only [uniformFiberProb, Function.comp_apply, h, Fintype.card_congr e]

private theorem uniformFiberProb_const_self {Ω Out : Type} [Fintype Ω] [Nonempty Ω] (x : Out) :
    uniformFiberProb (fun _ : Ω => x) x = 1 := by
  simp [uniformFiberProb, ENNReal.div_self]

private theorem uniformFiberProb_const_ne {Ω Out : Type} [Fintype Ω] [Nonempty Ω] {x y : Out}
    (h : x ≠ y) : uniformFiberProb (fun _ : Ω => x) y = 0 := by
  simp [uniformFiberProb, h]

/-- A value has probability zero exactly when no seed produces it. -/
private theorem uniformFiberProb_eq_zero_iff {Ω Out : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Out) (v : Out) : uniformFiberProb f v = 0 ↔ ∀ ρ, f ρ ≠ v := by
  classical
  simp [uniformFiberProb, filter_eq_empty_iff]

example : uniformFiberProb (fun _ : F2 => (0 : F2)) 0 = 1 :=
  uniformFiberProb_const_self _

example : uniformFiberProb (fun _ : F2 => (0 : F2)) 1 = 0 :=
  uniformFiberProb_const_ne zero_ne_one

/-! ## Conditional disclosure -/

/-- On a one-record database Alice can multiply the secret by the record. -/
private abbrev singleIndex : IndexCDS 1 where
  Seed := Unit
  len := fun _ => 1
  send
    | none, db, σ, _ => fun _ => db 0 * σ
    | some _, _, _, _ => 0
  referee := fun _ m => m none 0

/-- A one-record input with the designated bit in the database and Bob's unique index. -/
private def singleIndexInput (bit : F2) : (j : Option (Fin 1)) → TwoPartyInputs (Bits 1) (Fin 1) j
  | none => fun _ => bit
  | some _ => 0

example : indexPredicate 1 (singleIndexInput 1) = 1 := rfl

example : indexPredicate 1 (singleIndexInput 0) ≠ 1 := zero_ne_one

example : singleIndex.Correct (indexPredicate 1) := by
  intro x hx σ ρ
  have hi : x (some 0) = 0 := Subsingleton.elim _ _
  change x none (x (some 0)) = 1 at hx
  rw [hi] at hx
  change x none 0 * σ = σ
  rw [hx, one_mul]

example : singleIndex.Private (indexPredicate 1) := by
  intro x hx m
  have hi : x (some 0) = 0 := Subsingleton.elim _ _
  change x none (x (some 0)) = 0 at hx
  rw [hi] at hx
  have h : singleIndex.transcript x 0 = singleIndex.transcript x 1 := by
    funext ρ j k
    cases j
    · change x none 0 * 0 = x none 0 * 1
      simp [hx]
    · rfl
  rw [h]

example : singleIndex.transcript (singleIndexInput 1) 1 () none 0 = 1 := rfl

example : singleIndex.transcript (singleIndexInput 0) 1 () none 0 ≠ 1 := zero_ne_one

example : singleIndex.comm = 2 := by decide

/-- Both senders disclose the secret directly, while the referee outputs zero. -/
private abbrev leakyIndex : IndexCDS 1 :=
  { singleIndex with
    send := fun _ _ σ _ _ => σ
    referee := fun _ _ => 0 }

example : ¬ leakyIndex.Correct (indexPredicate 1) := by
  intro h
  exact zero_ne_one (h (singleIndexInput 1) rfl 1 ())

example : ¬ leakyIndex.Private (indexPredicate 1) := by
  intro h
  have heq := h (singleIndexInput 0) rfl (fun _ _ => 0)
  change uniformFiberProb (fun _ : Unit => fun (_ : Option (Fin 1)) (_ : Fin 1) => (0 : F2))
      (fun _ _ => 0) = uniformFiberProb (fun _ : Unit => fun _ _ => 1) (fun _ _ => 0) at heq
  have hne : (fun (_ : Option (Fin 1)) (_ : Fin 1) => (1 : F2)) ≠ (fun _ _ => 0) :=
    fun h => one_ne_zero (congrFun (congrFun h none) 0)
  rw [uniformFiberProb_const_self, uniformFiberProb_const_ne hne] at heq
  exact one_ne_zero heq

/-- One position is assigned to holder zero, leaving holder one with no positions. -/
private def splitPart (_ : Fin 1) : Fin 2 := 0

/-- Alice's database reads the letter at its only position. -/
private def splitInput (bit : F2) :
    (j : Option (Fin 2)) → SplitIndexInputs F2 le_rfl (by decide) splitPart j
  | none => fun word => word 0
  | some _ => fun _ => bit

example : splitIndexPredicate le_rfl (by decide) splitPart (splitInput 1) = 1 := rfl

example : splitIndexPredicate le_rfl (by decide) splitPart (splitInput 0) ≠ 1 := zero_ne_one

/-! ### Index CDS on two records -/

/-- Alice sends `r + σ DB` and Bob sends `r_i`, for a uniform `r`; the referee adds the entry
of Alice's message at `i` to Bob's message. -/
private abbrev maskedIndex : IndexCDS 2 where
  Seed := Bits 2
  len
    | none => 2
    | some _ => 1
  send
    | none, db, σ, r => r + σ • db
    | some _, i, _, r => fun _ => r i
  referee := fun x m => m none (x (some 0)) + m (some 0) 0

/-- A two-record input with database `db` and index `i`. -/
private def indexInput (db : Bits 2) (i : Fin 2) :
    (j : Option (Fin 1)) → TwoPartyInputs (Bits 2) (Fin 2) j
  | none => db
  | some _ => i

/-- Checks that the predicate reads the record at Bob's index. Catches an `indexPredicate`
that reads a fixed record such as `x none 0`. -/
example : indexPredicate 2 (indexInput ![0, 1] 1) = 1 := rfl

/-- Companion of the previous check at the other index. -/
example : indexPredicate 2 (indexInput ![0, 1] 0) = 0 := rfl

/-- Checks correctness of the masked protocol on two records. Catches an `indexPredicate`
that ignores Bob's index, through the next check. -/
example : maskedIndex.Correct (indexPredicate 2) := by
  intro x hx σ r
  change x none (x (some 0)) = 1 at hx
  change r (x (some 0)) + σ * x none (x (some 0)) + r (x (some 0)) = σ
  rw [hx, mul_one, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- Checks that the masked protocol is not correct for the predicate `x none 0`, so the
previous check would fail if `indexPredicate` read record `0` whatever the index. -/
example : ¬ maskedIndex.Correct fun x => x none 0 := by
  intro h
  have h1 := h (indexInput ![1, 0] 1) rfl 1 0
  revert h1
  decide

/-- Checks privacy of the masked protocol: when `DB_i = 0` the shift `r ↦ r + DB` carries one
transcript law to the other. Catches a `Private` that compares transcripts seed by seed. -/
example : maskedIndex.Private (indexPredicate 2) := by
  intro x hx m
  change x none (x (some 0)) = 0 at hx
  have h : maskedIndex.transcript x 0 ∘ Equiv.addLeft (x none) = maskedIndex.transcript x 1 := by
    funext r j
    cases j with
    | none =>
      funext k
      change x none k + r k + 0 * x none k = r k + 1 * x none k
      ring
    | some j =>
      funext k
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      change x none (x (some 0)) + r (x (some 0)) = r (x (some 0))
      rw [hx, zero_add]
  rw [← h, uniformFiberProb_comp_equiv]

/-- Checks that at an input with predicate `0` the two transcripts differ at the seed `0`,
so the privacy above holds for the laws and not seed by seed. -/
example : maskedIndex.transcript (indexInput ![1, 0] 1) 0 ≠
    maskedIndex.transcript (indexInput ![1, 0] 1) 1 := by
  intro h
  have h1 := congrFun (congrFun (congrFun h 0) none) 0
  revert h1
  decide

/-- Checks that communication adds Alice's two bits and Bob's one bit. -/
example : maskedIndex.comm = 3 := by decide

open Classical in
/-- Checks the zero-padding identity behind `def_cds_claim`: on the padded input, the
one-holder split-index predicate equals the index predicate. Catches an `indexPredicate` that
ignores Bob's index, or a `splitIndexPredicate` that assembles the word wrongly. -/
example (Alphabet : Type) [Fintype Alphabet] (w n : ℕ) (hw : 1 ≤ w)
    (embed : Fin n ↪ (Fin w → Alphabet))
    (x : (j : Option (Fin 1)) → TwoPartyInputs (Bits n) (Fin n) j) :
    let part : Fin w → Fin 1 := fun _ => 0
    let paddedInput : (j : Option (Fin 1)) → SplitIndexInputs Alphabet hw le_rfl part j :=
      fun
      | none => fun word => ∑ i : Fin n, if embed i = word then x none i else 0
      | some j => fun k => embed (x (some j)) k.1
    splitIndexPredicate hw le_rfl part paddedInput = indexPredicate n x := by
  intro part paddedInput
  change (∑ i : Fin n, if embed i = fun k => embed (x (some 0)) k then x none i else 0) =
    x none (x (some 0))
  simp only [embed.injective.eq_iff]
  simp

/-! ### Designs -/

example : IsDesign (fun _ y => y univ : MLPoly (Fin 1)) := by
  funext l y
  change y univ + shift l univ + y univ = ∏ p, l p
  rw [add_comm (y univ) (shift l univ), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rfl

/-! ## Private products -/

example : IsEmpty (PrivateProductProtocol 0) :=
  ⟨fun P => Nat.not_succ_le_zero 0 P.parties_pos⟩

/-- A single sender knows all inputs and can send the output directly. -/
private abbrev singleProduct : PrivateProductProtocol 1 where
  parties_pos := le_rfl
  Seed := Unit
  len := fun _ => 1
  send := fun _ x α μ _ _ => μ + α * x
  referee := fun m => m 0 0

example : singleProduct.Correct := by
  intro x α μ ρ
  simp [PrivateProductProtocol.output, PrivateProductProtocol.transcript]

example : singleProduct.Private := by
  refine ⟨fun bit _ _ _ => bit, ?_⟩
  intro x α μ m
  have h : singleProduct.transcript x α μ =
      fun _ _ _ => PrivateProductProtocol.output x α μ := by
    funext ρ j k
    have hj : j = 0 := Subsingleton.elim _ _
    simp [PrivateProductProtocol.output, PrivateProductProtocol.transcript, hj]
  rw [h]

example : singleProduct.comm = 1 := by decide

example : ¬ ({ singleProduct with referee := fun _ => 0 }).Correct := by
  intro h
  have h01 : (0 : F2) = 1 := by simpa [PrivateProductProtocol.output] using h 0 0 1 ()
  exact zero_ne_one h01

/-- The first bit gives the product output and the second bit leaks α. -/
private abbrev leakyProduct : PrivateProductProtocol 1 where
  parties_pos := le_rfl
  Seed := Unit
  len := fun _ => 2
  send := fun _ x α μ _ k => if k = 0 then μ + α * x else α
  referee := fun m => m 0 0

example : leakyProduct.comm = 2 := by decide

example : ¬ leakyProduct.Private := by
  rintro ⟨sim, h⟩
  let m := leakyProduct.transcript 0 0 0 ()
  have h₀ := h 0 0 0 m
  have h₁ := h 0 1 0 m
  simp only [PrivateProductProtocol.output, Pi.zero_apply, Fin.prod_univ_one, mul_zero, add_zero]
    at h₀ h₁
  have heq := h₀.trans h₁.symm
  have hne : leakyProduct.transcript 0 1 0 () ≠ m :=
    fun h => one_ne_zero (congrFun (congrFun h 0) 1)
  change uniformFiberProb (fun _ : Unit => m) m =
    uniformFiberProb (fun _ : Unit => leakyProduct.transcript 0 1 0 ()) m at heq
  rw [uniformFiberProb_const_self, uniformFiberProb_const_ne hne] at heq
  exact one_ne_zero heq

/-- Party 0 holds `a = α x₀` and party 1 holds `x₁`. With a uniform seed `(r₀, r₁, s)`, party 0
sends `(a + r₀, a r₁ + s)`, party 1 sends `(x₁ + r₁, r₀ x₁ + r₀ r₁ + s + μ)`, and the referee
outputs `m₀₀ m₁₀ + m₀₁ + m₁₁`. -/
private abbrev pairProduct : PrivateProductProtocol 2 where
  parties_pos := by decide
  Seed := F2 × F2 × F2
  len := fun _ => 2
  send := fun j x α μ ρ =>
    if j = 0 then ![α * x + ρ.1, α * x * ρ.2.1 + ρ.2.2]
    else ![x + ρ.2.1, ρ.1 * x + ρ.1 * ρ.2.1 + ρ.2.2 + μ]
  referee := fun m => m 0 0 * m 1 0 + m 0 1 + m 1 1

/-- The simulator: a uniform `(a, c, u)` and the output bit give `((a, u), (c, bit + a c + u))`. -/
private def pairProductSim (bit : F2) (ρ : F2 × F2 × F2) :
    (j : Fin 2) → Bits (pairProduct.len j) :=
  fun j => if j = 0 then ![ρ.1, ρ.2.2] else ![ρ.2.1, bit + ρ.1 * ρ.2.1 + ρ.2.2]

/-- Simulator seeds to protocol seeds: `(a, c, u)` goes to `(a + a', c + b, u + a' (c + b))`. -/
private def pairProductShift (a' b : F2) : (F2 × F2 × F2) ≃ (F2 × F2 × F2) where
  toFun ρ := (ρ.1 + a', ρ.2.1 + b, ρ.2.2 + a' * (ρ.2.1 + b))
  invFun ρ := (ρ.1 + a', ρ.2.1 + b, ρ.2.2 + a' * ρ.2.1)
  left_inv ρ := by
    obtain ⟨r₀, r₁, s⟩ := ρ
    revert a' b r₀ r₁ s
    decide
  right_inv ρ := by
    obtain ⟨r₀, r₁, s⟩ := ρ
    revert a' b r₀ r₁ s
    decide

/-- Checks correctness of a two-party product protocol. Catches an `output` with the sum of the
inputs in place of their product, which `singleProduct` (one party) cannot distinguish. -/
example : pairProduct.Correct := by
  intro x α μ ρ
  obtain ⟨r₀, r₁, s⟩ := ρ
  simp only [PrivateProductProtocol.transcript, PrivateProductProtocol.output, Fin.prod_univ_two]
  generalize x 0 = x₀
  generalize x 1 = x₁
  revert x₀ x₁ α μ r₀ r₁ s
  decide

/-- Checks that the referee's output differs from `μ + α (x₀ + x₁)` at `x = (1, 0)`. -/
example : pairProduct.referee (pairProduct.transcript ![1, 0] 1 0 (0, 0, 0)) ≠
    0 + 1 * ∑ j, (![1, 0] : Bits 2) j := by decide

/-- Checks privacy where no party knows every input: a seed bijection carries the transcript
law to the simulator's law at the output. Catches a `Private` that asks for equality seed by
seed, since at a fixed seed the transcript depends on `x` beyond the output. -/
example : pairProduct.Private := by
  refine ⟨pairProductSim, fun x α μ m => ?_⟩
  obtain ⟨x₀, x₁, rfl⟩ : ∃ a b : F2, x = ![a, b] := ⟨x 0, x 1, by funext j; fin_cases j <;> rfl⟩
  have h : pairProduct.transcript ![x₀, x₁] α μ ∘ pairProductShift (α * x₀) x₁ =
      pairProductSim (PrivateProductProtocol.output ![x₀, x₁] α μ) := by
    funext ρ
    obtain ⟨a, c, u⟩ := ρ
    simp only [Function.comp_apply, PrivateProductProtocol.output, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    revert x₀ x₁ α μ a c u
    decide
  rw [← h, uniformFiberProb_comp_equiv]

/-- Checks that communication is four bits. -/
example : pairProduct.comm = 4 := by decide

/-- Party 0 sends `x₀ + r` and party 1 sends `r`: each message alone is uniform, but together
they reveal `x₀`. -/
private abbrev splitLeak : PrivateProductProtocol 2 where
  parties_pos := by decide
  Seed := F2
  len := fun _ => 1
  send := fun j x _ _ r => if j = 0 then fun _ => x + r else fun _ => r
  referee := fun _ => 0

/-- Checks that a joint leak is not private although every single message is uniform.
Catches a `Private` that simulates each party's message separately. -/
example : ¬ splitLeak.Private := by
  rintro ⟨sim, h⟩
  let m : (j : Fin 2) → Bits (splitLeak.len j) := fun _ _ => 0
  have hout (x : Bits 2) : PrivateProductProtocol.output x 0 0 = 0 := by
    simp [PrivateProductProtocol.output]
  have h₀ := h ![0, 0] 0 0 m
  have h₁ := h ![1, 0] 0 0 m
  rw [hout] at h₀ h₁
  have hzero : uniformFiberProb (splitLeak.transcript ![1, 0] 0 0) m = 0 :=
    (uniformFiberProb_eq_zero_iff _ _).2 (by decide)
  exact (uniformFiberProb_eq_zero_iff _ _).1 ((h₀.trans h₁.symm).trans hzero) 0 (by decide)

/-! ## Forbidden-graph sharing -/

/-- Two XOR shares. The first is the uniform seed and the second is the secret plus the seed. -/
private abbrev xorShares : ForbiddenGraphSS 2 where
  Seed := F2
  share := fun σ ρ x => if x = 0 then [ρ] else [σ + ρ]

private theorem xorShares_recovers : xorShares.Recovers univ := by
  refine ⟨fun m => (m ⟨0, mem_univ _⟩).headD 0 + (m ⟨1, mem_univ _⟩).headD 0, ?_⟩
  intro σ ρ
  change ρ + (σ + ρ) = σ
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

private theorem xorShares_hides (x : Fin 2) : xorShares.Hides {x} := by
  intro m
  let e := Equiv.addLeft (if x = 0 then (0 : F2) else 1)
  have h : (xorShares.view {x} 0) ∘ e = xorShares.view {x} 1 := by
    funext ρ y
    have hy : (y : Fin 2) = x := mem_singleton.mp y.property
    by_cases hx : x = 0 <;> simp [xorShares, ForbiddenGraphSS.view, e, hy, hx]
  rw [← h, uniformFiberProb_comp_equiv]

example : xorShares.Valid ⊥ := by
  refine ⟨by decide, ?_, ?_, xorShares_hides, by simp⟩
  · intro x y hxy _
    have hpair : ({x, y} : Finset (Fin 2)) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [card_pair hxy])
    rw [hpair]
    exact xorShares_recovers
  · intro K hK
    have h := card_le_univ K
    simp at h
    omega

example : xorShares.shareSize = 1 := by decide

/-- `xorShares` with only vertex 1's share padded by one ignored trailing zero: vertex 0 gets
the one bit `ρ` and vertex 1 the two bits `σ + ρ`, `0`. -/
private abbrev padShares : ForbiddenGraphSS 2 where
  Seed := F2
  share := fun σ ρ x => if x = 0 then [ρ] else [σ + ρ, 0]

/-- Helper: the two first bits sum to the secret; vertex 1's padding is never read. -/
private theorem padShares_recovers : padShares.Recovers univ := by
  refine ⟨fun m => (m ⟨0, mem_univ _⟩).headD 0 + (m ⟨1, mem_univ _⟩).headD 0, ?_⟩
  intro σ ρ
  change ρ + (σ + ρ) = σ
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

/-- Helper: each single share has the same law for both secrets. -/
private theorem padShares_hides (x : Fin 2) : padShares.Hides {x} := by
  intro m
  let e := Equiv.addLeft (if x = 0 then (0 : F2) else 1)
  have h : (padShares.view {x} 0) ∘ e = padShares.view {x} 1 := by
    funext ρ y
    have hy : (y : Fin 2) = x := mem_singleton.mp y.property
    by_cases hx : x = 0 <;> simp [padShares, ForbiddenGraphSS.view, e, hy, hx]
  rw [← h, uniformFiberProb_comp_equiv]

/-- Checks that the padded sharing is still valid for the edgeless graph on two vertices, so
that the size checks below concern a valid scheme. Catches a `Valid` that requires all
vertices' shares to have one common length. -/
example : padShares.Valid ⊥ := by
  refine ⟨by decide, ?_, ?_, padShares_hides, by simp⟩
  · intro x y hxy _
    have hpair : ({x, y} : Finset (Fin 2)) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [card_pair hxy])
    rw [hpair]
    exact padShares_recovers
  · intro K hK
    have h := card_le_univ K
    simp at h
    omega

/-- Checks that vertex 0's shares all have length one: the maximum in `shareSize` restricted to
vertex 0 is `1`. This is the value a `shareSize` reading only vertex 0 would give, so together
with the next check it shows that the two lengths differ. -/
example : (univ : Finset (F2 × F2)).sup (fun (σ, ρ) => (padShares.share σ ρ 0).length) = 1 := by
  decide

/-- Checks that share size is the maximum over all vertices: vertex 1's shares have length two.
Catches a `shareSize` that reads only vertex 0's shares, which gives `1` here. -/
example : padShares.shareSize = 2 := by decide

/-- The dealer sends an empty string to both vertices. -/
private abbrev emptyShares : ForbiddenGraphSS 2 where
  Seed := Unit
  share := fun _ _ _ => []

example : ¬ emptyShares.Recovers univ := by
  rintro ⟨recover, h⟩
  exact zero_ne_one ((h 0 ()).symm.trans (h 1 ()))

example : emptyShares.shareSize = 0 := by decide

/-- Both vertices receive an empty string or a one-bit string according to the secret. -/
private abbrev leakyShares : ForbiddenGraphSS 2 where
  Seed := Unit
  share := fun σ _ _ => if σ = 0 then [] else [σ]

example : leakyShares.shareSize = 1 := by decide

private theorem leakyShares_not_hides : ¬ leakyShares.Hides {0} := by
  intro h
  have heq := h (fun _ => [])
  change uniformFiberProb (fun (_ : Unit) (_ : ({0} : Finset (Fin 2))) => ([] : List F2))
      (fun _ => []) = uniformFiberProb (fun _ : Unit => fun _ => [1]) (fun _ => []) at heq
  have hne : (fun (_ : ({0} : Finset (Fin 2))) => [(1 : F2)]) ≠ fun _ => [] := by
    intro he
    have hhead := congrFun he ⟨0, mem_singleton_self 0⟩
    simp at hhead
  rw [uniformFiberProb_const_self, uniformFiberProb_const_ne hne] at heq
  exact one_ne_zero heq

example : ¬ leakyShares.Valid ⊥ :=
  fun h => leakyShares_not_hides (h.2.2.2.1 0)

example {v : ℕ} (hv : v < 2) (S : ForbiddenGraphSS v) (Γ : SimpleGraph (Fin v)) :
    ¬ S.Valid Γ :=
  fun h => (not_le_of_gt hv) h.1

/-! ### Sharing with edges and with three or more vertices -/

/-- Checks that two XOR shares are not valid for the edge `{0, 1}`: the edge recovers the
secret, so it cannot hide it. Catches a `Valid` without edge hiding, or with edges recovering. -/
example : ¬ xorShares.Valid ⊤ := by
  rintro ⟨-, -, -, -, hEdge⟩
  have hH := hEdge 0 1 (by decide)
  let m₀ : ({0, 1} : Finset (Fin 2)) → List F2 := fun _ => [0]
  have hne : ∀ ρ : F2, xorShares.view {0, 1} 1 ρ ≠ m₀ := by
    intro ρ h
    have ha := congrFun h ⟨0, by simp⟩
    have hb := congrFun h ⟨1, by simp⟩
    simp [ForbiddenGraphSS.view, m₀] at ha hb
    rw [ha] at hb
    exact absurd hb (by decide)
  have h0 : xorShares.view {0, 1} 0 0 = m₀ := by
    funext x
    have hx : (x : Fin 2) = 0 ∨ (x : Fin 2) = 1 := by
      rcases x with ⟨x, hx⟩; simpa using hx
    rcases hx with hx | hx <;> simp [ForbiddenGraphSS.view, m₀, hx]
  exact (uniformFiberProb_eq_zero_iff _ _).1 ((hH m₀).trans
    ((uniformFiberProb_eq_zero_iff _ _).2 hne)) 0 h0

/-- `(v + 1)`-out-of-`(v + 1)` XOR sharing: vertex `j < v` gets the seed bit `ρ j`, and the last
vertex gets the secret plus the sum of the seed bits. -/
private abbrev fullXorShares (v : ℕ) : ForbiddenGraphSS (v + 1) where
  Seed := Bits v
  share := fun σ ρ x => if h : (x : ℕ) < v then [ρ ⟨x, h⟩] else [σ + ∑ j, ρ j]

/-- Under full XOR sharing every set that misses a vertex hides the secret. -/
private theorem fullXorShares_hides (v : ℕ) (K : Finset (Fin (v + 1))) (z : Fin (v + 1))
    (hz : z ∉ K) : (fullXorShares v).Hides K := by
  classical
  intro m
  let c : Bits v := if h : (z : ℕ) < v then Pi.single ⟨z, h⟩ 1 else 0
  have h : (fullXorShares v).view K 0 ∘ Equiv.addLeft c = (fullXorShares v).view K 1 := by
    funext ρ y
    obtain ⟨y, hy⟩ := y
    have hyz : y ≠ z := fun h => hz (h ▸ hy)
    simp only [Function.comp_apply, ForbiddenGraphSS.view, Equiv.coe_addLeft]
    by_cases hyv : (y : ℕ) < v
    · have hc : c ⟨y, hyv⟩ = 0 := by
        by_cases hzv : (z : ℕ) < v
        · simp only [c, hzv, ↓reduceDIte]
          exact Pi.single_eq_of_ne (fun h => hyz (Fin.ext (by simpa using congrArg Fin.val h))) _
        · simp [c, hzv]
      simp [hyv, hc]
    · have hzv : (z : ℕ) < v := by
        by_contra hzv
        exact hyz (Fin.ext (by omega))
      simp [hyv, c, hzv, sum_add_distrib]
  rw [← h, uniformFiberProb_comp_equiv]

/-- Under full XOR sharing every set of at most `v` vertices hides the secret. -/
private theorem fullXorShares_hides_of_card (v : ℕ) (K : Finset (Fin (v + 1)))
    (hK : K.card ≤ v) : (fullXorShares v).Hides K := by
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card (s := K) (t := univ) (by simp; omega)
  exact fullXorShares_hides v K z hz

/-- The whole vertex set recovers the secret by summing all shares. -/
private theorem fullXorShares_recovers (v : ℕ) : (fullXorShares v).Recovers univ := by
  refine ⟨fun m => ∑ x : Fin (v + 1), (m ⟨x, mem_univ x⟩).headD 0, ?_⟩
  intro σ ρ
  simp only [ForbiddenGraphSS.view, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl, List.headD_cons,
    Fin.eta]
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

/-- Checks that three-out-of-three XOR shares are valid for the triangle: pairs hide and the
triple recovers. Catches a `Valid` that asks adjacent (or all) pairs to recover. -/
example : (fullXorShares 2).Valid ⊤ := by
  refine ⟨by decide, fun x y hxy hadj => absurd ((SimpleGraph.top_adj x y).2 hxy) hadj, ?_,
    fun x => fullXorShares_hides_of_card 2 _ (by simp),
    fun x y _ => fullXorShares_hides_of_card 2 _ card_le_two⟩
  intro K hK
  rw [eq_univ_of_card K (le_antisymm (card_le_univ K) (by simpa using hK))]
  exact fullXorShares_recovers 2

/-- Checks that four-out-of-four XOR shares are not valid for `K₄`: the triple `{0, 1, 2}`
sees only seed bits. Catches a `Valid` without the conjunct for sets of three or more vertices,
or with that conjunct for the whole vertex set only (see the next check). -/
example : ¬ (fullXorShares 3).Valid ⊤ := by
  rintro ⟨-, -, hTriple, -, -⟩
  obtain ⟨recover, h⟩ := hTriple {0, 1, 2} (by decide)
  have hsame : (fullXorShares 3).view {0, 1, 2} 0 0 = (fullXorShares 3).view {0, 1, 2} 1 0 := by
    funext ⟨y, hy⟩
    have hy3 : (y : ℕ) < 3 := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> decide
    simp [ForbiddenGraphSS.view, hy3]
  have h0 := h 0 0
  rw [hsame, h 1 0] at h0
  exact one_ne_zero h0

/-- Checks that four-out-of-four XOR shares meet every other requirement of `Valid ⊤`, with the
whole vertex set recovering, so the previous failure comes from the triples alone. -/
example : 2 ≤ 4 ∧
    (∀ x y : Fin 4, x ≠ y → ¬ (⊤ : SimpleGraph (Fin 4)).Adj x y →
      (fullXorShares 3).Recovers {x, y}) ∧
    (fullXorShares 3).Recovers univ ∧
    (∀ x, (fullXorShares 3).Hides {x}) ∧
    (∀ x y, (⊤ : SimpleGraph (Fin 4)).Adj x y → (fullXorShares 3).Hides {x, y}) :=
  ⟨by decide, fun x y hxy hadj => absurd ((SimpleGraph.top_adj x y).2 hxy) hadj,
    fullXorShares_recovers 3, fun x => fullXorShares_hides_of_card 3 _ (by simp),
    fun x y _ => fullXorShares_hides_of_card 3 _ (card_le_two.trans (by decide))⟩

end DesignPIR.Sanity
