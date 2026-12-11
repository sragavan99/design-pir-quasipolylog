import DesignPIR.Lib.PrivateProduct.Uniform

/-! Sharing a bit across one bipartition. -/

namespace DesignPIR.Lib.ForbiddenGraph

open Classical PrivateProduct

variable {v m : ℕ} {K : Type} [Field K] [Algebra F2 K]

private abbrev IndexInput (v : ℕ) :=
  (j : Option (Fin 1)) → TwoPartyInputs (Bits (v + 1)) (Fin (v + 1)) j

private def indexInput (D : Bits (v + 1)) (i : Fin (v + 1)) : IndexInput v
  | none => D
  | some _ => i

private noncomputable def cutDatabase (Γ : SimpleGraph (Fin v)) (side : Fin v → Bool)
    (x : Fin v) (j : Fin (v + 1)) : F2 :=
  if hj : j.val < v then
    if side ⟨j.val, hj⟩ = true ∧ ¬ Γ.Adj x ⟨j.val, hj⟩ then 1 else 0
  else 0

private theorem indexPredicate_cutDatabase_last (Γ : SimpleGraph (Fin v)) (side : Fin v → Bool)
    (x : Fin v) : indexPredicate (v + 1) (indexInput (cutDatabase Γ side x) (Fin.last v)) = 0 := by
  simp [indexPredicate, pirTask, indexInput, cutDatabase, Fin.last]

private theorem indexPredicate_cutDatabase_castSucc (Γ : SimpleGraph (Fin v))
    (side : Fin v → Bool) (x y : Fin v) :
    indexPredicate (v + 1) (indexInput (cutDatabase Γ side x) y.castSucc) =
      if side y = true ∧ ¬ Γ.Adj x y then 1 else 0 := by
  by_cases h : side y = true ∧ ¬ Γ.Adj x y <;>
    simp [indexPredicate, pirTask, indexInput, cutDatabase, y.isLt, h]

private def cutParty (side : Bool) : Option (Fin 1) := if side then some 0 else none

private def messageList (P : IndexCDS (v + 1)) (a : IndexInput v)
    (σ : F2) (ρ : P.Seed) (b : Bool) : List F2 :=
  List.ofFn (P.send (cutParty b) (a (cutParty b)) σ ρ)

private noncomputable def cutMessage (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (side : Fin v → Bool) (σ : F2) (ρ : P.Seed) (x : Fin v) : List F2 :=
  messageList P (indexInput (cutDatabase Γ side x) x.castSucc) σ ρ (side x)

/-- The randomness for a cut consists of a common CDS seed and one slope per side. -/
abbrev CutSeed (P : IndexCDS (v + 1)) (K : Type) := P.Seed × (Bool → K)

private def maskValue (π : Fin v ↪ {a : K // a ≠ 0}) (side : Fin v → Bool)
    (σ : F2) (c : Bool → K) (x : Fin v) : K :=
  algebraMap F2 K σ + c (side x) * (π x).val

/-- A cut share concatenates a CDS message and the encoded evaluation of the side's line. -/
noncomputable def cutShare (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (side : Fin v → Bool) (σ : F2) (ρ : CutSeed P K) (x : Fin v) : List F2 :=
  cutMessage P Γ side σ ρ.1 x ++ List.ofFn (enc (maskValue π side σ ρ.2 x))

private theorem cutShare_length (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (side : Fin v → Bool)
    (σ : F2) (ρ : CutSeed P K) (x : Fin v) :
    (cutShare P Γ π enc side σ ρ x).length = P.len (cutParty (side x)) + m := by
  simp [cutShare, cutMessage, messageList]

/-- The cut share length at a vertex is the same for every secret and seed. -/
theorem cutShare_length_eq (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (side : Fin v → Bool)
    (σ τ : F2) (ρ r : CutSeed P K) (x : Fin v) :
    (cutShare P Γ π enc side σ ρ x).length = (cutShare P Γ π enc side τ r x).length := by
  rw [cutShare_length, cutShare_length]

/-- A cut share uses at most one message and one encoded field element. -/
theorem cutShare_length_le (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (side : Fin v → Bool)
    (σ : F2) (ρ : CutSeed P K) (x : Fin v) {B : ℕ}
    (h₀ : P.len none ≤ B) (h₁ : P.len (some 0) ≤ B) :
    (cutShare P Γ π enc side σ ρ x).length ≤ B + m := by
  rw [cutShare_length]
  cases hx : side x
  · simpa [cutParty, hx] using Nat.add_le_add_right h₀ m
  · simpa [cutParty, hx] using Nat.add_le_add_right h₁ m

private theorem eq_cutShare_iff (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (side : Fin v → Bool)
    {σ τ : F2} {ρ r : CutSeed P K} (x : Fin v) :
    cutShare P Γ π enc side σ ρ x = cutShare P Γ π enc side τ r x ↔
      cutMessage P Γ side σ ρ.1 x = cutMessage P Γ side τ r.1 x ∧
      maskValue π side σ ρ.2 x = maskValue π side τ r.2 x := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [cutMessage, messageList])
    exact ⟨h₁, enc.injective (List.ofFn_injective h₂)⟩
  · rintro ⟨h₁, h₂⟩
    simp only [cutShare, h₁, h₂]

/-- Equal evaluations at two points on the same side determine the split secret. -/
theorem eq_secret_of_cutShare_eq_of_same_side (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m) (side : Fin v → Bool)
    {σ τ : F2} {ρ r : CutSeed P K} {x y : Fin v} (hxy : x ≠ y) (hside : side x = side y)
    (hx : cutShare P Γ π enc side σ ρ x = cutShare P Γ π enc side τ r x)
    (hy : cutShare P Γ π enc side σ ρ y = cutShare P Γ π enc side τ r y) : σ = τ := by
  have hx' := (eq_cutShare_iff P Γ π enc side x).mp hx |>.2
  have hy' := (eq_cutShare_iff P Γ π enc side y).mp hy |>.2
  simp only [maskValue, ← hside] at hx' hy'
  have hπ : (π x).val - (π y).val ≠ 0 := sub_ne_zero.mpr
    (fun h => hxy (π.injective (Subtype.ext h)))
  have hc : (ρ.2 (side x) - r.2 (side x)) * ((π x).val - (π y).val) = 0 := by
    linear_combination hx' - hy'
  have hslope := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hπ)
  rw [hslope] at hx'
  exact (algebraMap F2 K).injective (add_right_cancel hx')

private theorem eq_secret_of_cutShare_eq_of_split (P : IndexCDS (v + 1))
    (Γ : SimpleGraph (Fin v)) (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (side : Fin v → Bool) (hcorrect : P.Correct (indexPredicate (v + 1)))
    {σ τ : F2} {ρ r : CutSeed P K} {x y : Fin v}
    (hxside : side x = false) (hyside : side y = true) (hxy : ¬ Γ.Adj x y)
    (hx : cutShare P Γ π enc side σ ρ x = cutShare P Γ π enc side τ r x)
    (hy : cutShare P Γ π enc side σ ρ y = cutShare P Γ π enc side τ r y) : σ = τ := by
  let a := indexInput (cutDatabase Γ side x) y.castSucc
  have ha : indexPredicate (v + 1) a = 1 := by
    simp [a, indexPredicate_cutDatabase_castSucc, hyside, hxy]
  have htranscript : P.transcript a σ ρ.1 = P.transcript a τ r.1 := by
    funext j
    cases j with
    | none =>
      have h := (eq_cutShare_iff P Γ π enc side x).mp hx |>.1
      rw [cutMessage, cutMessage, hxside] at h
      exact List.ofFn_injective h
    | some j =>
      have h := (eq_cutShare_iff P Γ π enc side y).mp hy |>.1
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [cutMessage, cutMessage, hyside] at h
      exact List.ofFn_injective h
  exact (hcorrect a ha σ ρ.1).symm.trans
    ((congrArg (P.referee a) htranscript).trans (hcorrect a ha τ r.1))

/-- Two distinct nonadjacent vertices can determine the split secret on every cut. -/
theorem eq_secret_of_cutShare_eq_of_nonedge (P : IndexCDS (v + 1))
    (Γ : SimpleGraph (Fin v)) (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (side : Fin v → Bool) (hcorrect : P.Correct (indexPredicate (v + 1)))
    {σ τ : F2} {ρ r : CutSeed P K} {x y : Fin v} (hxy : x ≠ y) (hnonedge : ¬ Γ.Adj x y)
    (hx : cutShare P Γ π enc side σ ρ x = cutShare P Γ π enc side τ r x)
    (hy : cutShare P Γ π enc side σ ρ y = cutShare P Γ π enc side τ r y) : σ = τ := by
  by_cases hs : side x = side y
  · exact eq_secret_of_cutShare_eq_of_same_side P Γ π enc side hxy hs hx hy
  cases hxside : side x <;> cases hyside : side y
  · exact (hs (hxside.trans hyside.symm)).elim
  · exact eq_secret_of_cutShare_eq_of_split P Γ π enc side hcorrect hxside hyside hnonedge hx hy
  · exact eq_secret_of_cutShare_eq_of_split P Γ π enc side hcorrect hyside hxside
      (fun h => hnonedge h.symm) hy hx
  · exact (hs (hxside.trans hyside.symm)).elim

private theorem exists_cutShare_equiv_of_input (P : IndexCDS (v + 1))
    (Γ : SimpleGraph (Fin v)) (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (side : Fin v → Bool) (T : Finset (Fin v)) (hprivate : P.Private (indexPredicate (v + 1)))
    (hinj : Function.Injective (fun x : T => side x.val)) (a : IndexInput v)
    (hzero : indexPredicate (v + 1) a = 0)
    (hinput : ∀ (x : T) σ ρ, messageList P a σ ρ (side x.val) =
      cutMessage P Γ side σ ρ x) :
    ∃ e : CutSeed P K ≃ CutSeed P K, ∀ (ρ : CutSeed P K) (x : T),
      cutShare P Γ π enc side 1 (e ρ) x = cutShare P Γ π enc side 0 ρ x := by
  obtain ⟨e, he⟩ := exists_equiv_of_uniformFiberProb_eq (hprivate a hzero)
  let p (b : Bool) : K :=
    if h : ∃ x : T, side x.val = b then (π (Classical.choose h).val).val else 1
  have hp (x : T) : p (side x.val) = (π x.val).val := by
    have h : ∃ y : T, side y.val = side x.val := ⟨x, rfl⟩
    have hx : Classical.choose h = x := hinj (Classical.choose_spec h)
    dsimp only [p]
    rw [dite_eq_left h, hx]
  let eSlopes : (Bool → K) ≃ (Bool → K) :=
    Equiv.piCongrRight fun b => Equiv.addRight (-(p b)⁻¹)
  refine ⟨e.prodCongr eSlopes, fun ρ x => (eq_cutShare_iff P Γ π enc side x).mpr ⟨?_, ?_⟩⟩
  · change cutMessage P Γ side 1 (e ρ.1) x = _
    rw [← hinput x, ← hinput x]
    exact congrArg (fun t => List.ofFn (t (cutParty (side x.val)))) (he ρ.1).symm
  · change algebraMap F2 K 1 + (ρ.2 (side x.val) + -(p (side x.val))⁻¹) * (π x.val).val =
      algebraMap F2 K 0 + ρ.2 (side x.val) * (π x.val).val
    rw [hp x, map_one, map_zero, zero_add, add_mul, neg_mul, inv_mul_cancel₀ (π x.val).property]
    ring

/-- A single vertex's cut share has a seed reindexing between the two secrets. -/
theorem exists_cutShare_equiv_singleton (P : IndexCDS (v + 1)) (Γ : SimpleGraph (Fin v))
    (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (side : Fin v → Bool) (hprivate : P.Private (indexPredicate (v + 1))) (x : Fin v) :
    ∃ e : CutSeed P K ≃ CutSeed P K, ∀ (ρ : CutSeed P K) (z : ({x} : Finset (Fin v))),
      cutShare P Γ π enc side 1 (e ρ) z = cutShare P Γ π enc side 0 ρ z := by
  have hinj : Function.Injective (fun z : ({x} : Finset (Fin v)) => side z.val) := by
    intro y z _
    apply Subtype.ext
    exact (Finset.mem_singleton.mp y.property).trans (Finset.mem_singleton.mp z.property).symm
  cases hx : side x
  · refine exists_cutShare_equiv_of_input P Γ π enc side {x} hprivate hinj
      (indexInput (cutDatabase Γ side x) (Fin.last v))
      (indexPredicate_cutDatabase_last Γ side x) ?_
    rintro ⟨z, hz⟩ σ ρ
    have hz' := Finset.mem_singleton.mp hz
    subst z
    rw [cutMessage, hx]
    rfl
  · refine exists_cutShare_equiv_of_input P Γ π enc side {x} hprivate hinj
      (indexInput (fun _ => 0) x.castSucc) rfl ?_
    rintro ⟨z, hz⟩ σ ρ
    have hz' := Finset.mem_singleton.mp hz
    subst z
    rw [cutMessage, hx]
    rfl

private theorem exists_cutShare_equiv_of_adj_split (P : IndexCDS (v + 1))
    (Γ : SimpleGraph (Fin v)) (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (side : Fin v → Bool) (hprivate : P.Private (indexPredicate (v + 1))) {x y : Fin v}
    (hxy : Γ.Adj x y) (hx : side x = false) (hy : side y = true) :
    ∃ e : CutSeed P K ≃ CutSeed P K, ∀ (ρ : CutSeed P K) (z : ({x, y} : Finset (Fin v))),
      cutShare P Γ π enc side 1 (e ρ) z = cutShare P Γ π enc side 0 ρ z := by
  have hinj : Function.Injective (fun z : ({x, y} : Finset (Fin v)) => side z.val) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    apply Subtype.ext
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    change side a = side b at h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (Bool.noConfusion (hx.symm.trans (h.trans hy)))
    · exact (Bool.noConfusion (hx.symm.trans (h.symm.trans hy)))
    · rfl
  refine exists_cutShare_equiv_of_input P Γ π enc side {x, y} hprivate hinj
    (indexInput (cutDatabase Γ side x) y.castSucc) ?_ ?_
  · simp [indexPredicate_cutDatabase_castSucc, hxy]
  · rintro ⟨z, hz⟩ σ ρ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [cutMessage, hx]
      rfl
    · rw [cutMessage, hy]
      rfl

/-- An adjacent pair separated by a cut has a joint seed reindexing between the secrets. -/
theorem exists_cutShare_equiv_of_adj (P : IndexCDS (v + 1))
    (Γ : SimpleGraph (Fin v)) (π : Fin v ↪ {a : K // a ≠ 0}) (enc : K ≃ Bits m)
    (side : Fin v → Bool) (hprivate : P.Private (indexPredicate (v + 1))) {x y : Fin v}
    (hxy : Γ.Adj x y) (hs : side x ≠ side y) :
    ∃ e : CutSeed P K ≃ CutSeed P K, ∀ (ρ : CutSeed P K) (z : ({x, y} : Finset (Fin v))),
      cutShare P Γ π enc side 1 (e ρ) z = cutShare P Γ π enc side 0 ρ z := by
  cases hx : side x <;> cases hy : side y
  · exact (hs (hx.trans hy.symm)).elim
  · exact exists_cutShare_equiv_of_adj_split P Γ π enc side hprivate hxy hx hy
  · rw [Finset.pair_comm x y]
    exact exists_cutShare_equiv_of_adj_split P Γ π enc side hprivate hxy.symm hy hx
  · exact (hs (hx.trans hy.symm)).elim

end DesignPIR.Lib.ForbiddenGraph
