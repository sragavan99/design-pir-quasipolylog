import DesignPIR.Defs.CdsDesignMaps

/-! # Conditional disclosure with the referee fixed on all inputs -/

namespace DesignPIR.Sanity

open Finset

private abbrev cdsDesign : MLPoly (Fin 1) := fun _ y => y univ
private abbrev cdsQueryDictionary : Finset (Finset (Fin 1)) := {univ}
private abbrev cdsAnswerDictionary : Finset (Finset (Fin 1)) := {∅}
private abbrev Query := TableCoordinate F2 cdsQueryDictionary
private abbrev Answer := TableCoordinate F2 cdsAnswerDictionary
private abbrev Q := cost (Fintype.card F2) cdsQueryDictionary
private abbrev Partition := (fun _ : Fin 1 => (0 : Fin 1))
private abbrev ToyCDS := SplitIndexCDS F2 le_rfl le_rfl Partition

private noncomputable def toyQueryCoord : Query ≃ Fin Q :=
  Fintype.equivFinOfCardEq (by decide)

/-- The one-position protocol, with one mask for each query coordinate and one for each
answer coordinate. -/
private noncomputable def designCDS : ToyCDS where
  Seed := (Query → F2) × (Answer → F2)
  len
    | none => Fintype.card Answer
    | some _ => Q + 1
  send
    | none, db, _, (Y, r) => fun j =>
        designAnswer cdsDesign db Y ((Fintype.equivFin Answer).symm j) +
          r ((Fintype.equivFin Answer).symm j)
    | some j, word, σ, (Y, r) =>
        let τ := pointSelectors (fun k => word ⟨k, Subsingleton.elim 0 j⟩)
        Fin.snoc (fun k => Y (toyQueryCoord.symm k) + σ * selectorVector τ (toyQueryCoord.symm k))
          (dotProduct r (selectorVector τ))
  referee x m :=
    let τ := pointSelectors (fun k => x (some 0) ⟨k, rfl⟩)
    let v (c : Answer) := m none (Fintype.equivFin Answer c)
    let Y' (c : Query) := m (some 0) (toyQueryCoord c).castSucc
    dotProduct (v + designAnswer cdsDesign (x none) Y') (selectorVector τ) +
      m (some 0) (Fin.last Q)

example : IsDesignTwoPartyCDS le_rfl cdsDesign cdsQueryDictionary cdsAnswerDictionary designCDS := by
  refine ⟨Equiv.refl _, Fintype.equivFin Answer, toyQueryCoord, rfl, ?_, ?_, fun _ _ => rfl⟩
  · intro db σ ρ c
    change designAnswer cdsDesign db ρ.1 ((Fintype.equivFin Answer).symm (Fintype.equivFin Answer c)) +
      ρ.2 ((Fintype.equivFin Answer).symm (Fintype.equivFin Answer c)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro word σ ρ
    rfl

private abbrev toyPredicate := splitIndexPredicate (Alphabet := F2) le_rfl le_rfl Partition

/-- Retain all messages and make the referee return one on inputs where the index bit is zero. -/
private def falseInputReferee (P : ToyCDS) : ToyCDS :=
  { P with referee := fun x m => if toyPredicate x = 0 then 1 else P.referee x m }

private abbrev zeroCDSInput : (j : Option (Fin 1)) → SplitIndexInputs F2 le_rfl le_rfl Partition j
  | none => 0
  | some _ => 0

private theorem false_input_referee_fails_maps (P : ToyCDS) :
    ¬ IsDesignTwoPartyCDS le_rfl cdsDesign cdsQueryDictionary cdsAnswerDictionary
      (falseInputReferee P) := by
  rintro ⟨seed, alice, bob, hBob, hAlice, hSend, hReferee⟩
  let x := zeroCDSInput
  let m : (j : Option (Fin 1)) → Bits ((falseInputReferee P).len j) := fun _ => 0
  have h := hReferee x m
  have hZero : designAnswer (A := cdsAnswerDictionary) cdsDesign (x none)
      (fun c : Query => m (some 0) (Fin.cast hBob.symm (bob c).castSucc)) = 0 := by
    funext c
    simp [x, designAnswer]
  change (if toyPredicate x = 0 then 1 else P.referee x m) =
    dotProduct ((fun c : Answer => m none (alice c)) + _)
      (selectorVector (pointSelectors (fun k => x (some 0) ⟨k, rfl⟩))) +
      m (some 0) (Fin.cast hBob.symm (Fin.last Q)) at h
  rw [hZero] at h
  simp [show toyPredicate x = 0 from rfl, m] at h

/-- Equal message laws from a relabeling of the seeds that carries one transcript map to the
other. -/
private theorem uniformFiberProb_eq_of_equiv {S O : Type} [Fintype S] [Nonempty S]
    (T₀ T₁ : S → O) (φ : S ≃ S) (h : ∀ ρ, T₁ (φ ρ) = T₀ ρ) (m : O) :
    uniformFiberProb T₀ m = uniformFiberProb T₁ m := by
  classical
  unfold uniformFiberProb
  congr 2
  exact Finset.card_equiv φ (fun ρ => by simp [h])

/-- The index bit held by the second party. -/
private def indexBit (j : Fin 1) (word : SplitIndexInputs F2 le_rfl le_rfl Partition (some j)) :
    F2 :=
  word ⟨0, Subsingleton.elim _ _⟩

/-- A small protocol with the lengths of the design protocol: the seed is a mask `Y` on the
two words, Bob sends `Y` translated by `σ` at his word and a zero bit, and Alice sends the
inner product of her database with `Y`. -/
private def simpleCDS : ToyCDS where
  Seed := Bits 2
  len
    | none => 1
    | some _ => 3
  send
    | none, db, _, Y => fun _ => db ![0] * Y 0 + db ![1] * Y 1
    | some j, word, σ, Y =>
        ![Y 0 + σ * (if indexBit j word = 0 then 1 else 0),
          Y 1 + σ * (if indexBit j word = 1 then 1 else 0), 0]
  referee x m := m none 0 + x none ![0] * m (some 0) 0 + x none ![1] * m (some 0) 1

private theorem toyPredicate_eq (x : (j : Option (Fin 1)) →
    SplitIndexInputs F2 le_rfl le_rfl Partition j) :
    toyPredicate x = x none ![indexBit 0 (x (some 0))] := by
  change x none (fun k => x (some 0) ⟨k, rfl⟩) = _
  exact congrArg (x none) (funext fun k => by fin_cases k; rfl)

private theorem F2_cases : ∀ a : F2, a = 0 ∨ a = 1 := by
  decide

private theorem simpleCDS_correct : simpleCDS.Correct toyPredicate := by
  intro x hx σ Y
  rw [toyPredicate_eq] at hx
  change x none ![0] * Y 0 + x none ![1] * Y 1 +
      x none ![0] * (Y 0 + σ * (if indexBit 0 (x (some 0)) = 0 then 1 else 0)) +
      x none ![1] * (Y 1 + σ * (if indexBit 0 (x (some 0)) = 1 then 1 else 0)) = σ
  rcases F2_cases (indexBit 0 (x (some 0))) with ha | ha <;> rw [ha] at hx ⊢ <;> rw [hx] <;>
    generalize x none _ = d <;> generalize Y 0 = y₀ <;> generalize Y 1 = y₁ <;> revert d y₀ y₁ σ <;>
    decide

private theorem simpleCDS_private : simpleCDS.Private toyPredicate := by
  intro x hx m
  rw [toyPredicate_eq] at hx
  obtain ⟨a, ha⟩ : ∃ a, indexBit 0 (x (some 0)) = a := ⟨_, rfl⟩
  rw [ha] at hx
  let e : Bits 2 := ![if a = 0 then 1 else 0, if a = 1 then 1 else 0]
  refine uniformFiberProb_eq_of_equiv _ _ (Equiv.addRight e) (fun Y => ?_) m
  funext j
  rcases j with _ | j
  · funext k
    change x none ![0] * (Y 0 + (if a = 0 then 1 else 0)) +
        x none ![1] * (Y 1 + (if a = 1 then 1 else 0)) = x none ![0] * Y 0 + x none ![1] * Y 1
    rcases F2_cases a with rfl | rfl <;> rw [hx] <;>
      generalize x none _ = d <;> generalize Y 0 = y₀ <;> generalize Y 1 = y₁ <;> revert d y₀ y₁ <;>
      decide
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    funext k
    change ![Y 0 + (if a = 0 then 1 else 0) + 1 * (if indexBit 0 (x (some 0)) = 0 then 1 else 0),
      Y 1 + (if a = 1 then 1 else 0) + 1 * (if indexBit 0 (x (some 0)) = 1 then 1 else 0),
      (0 : F2)] k = ![Y 0 + 0 * (if indexBit 0 (x (some 0)) = 0 then 1 else 0),
        Y 1 + 0 * (if indexBit 0 (x (some 0)) = 1 then 1 else 0), 0] k
    rw [ha]
    rcases F2_cases a with rfl | rfl <;>
      generalize Y 0 = y₀ <;> generalize Y 1 = y₁ <;> revert k y₀ y₁ <;> decide

/-- The modified referee preserves correctness, privacy and both lengths, but violates
the pointwise formula on the zero database and zero received messages. -/
example : ∃ P : ToyCDS, P.Correct toyPredicate ∧ P.Private toyPredicate ∧
    P.len none = cost (Fintype.card F2) cdsAnswerDictionary ∧ P.len (some 0) = Q + 1 ∧
    ¬ IsDesignTwoPartyCDS le_rfl cdsDesign cdsQueryDictionary cdsAnswerDictionary P := by
  refine ⟨falseInputReferee simpleCDS, ?_, simpleCDS_private, by decide, by decide,
    false_input_referee_fails_maps simpleCDS⟩
  intro x hx σ ρ
  change (if toyPredicate x = 0 then 1 else simpleCDS.referee x (simpleCDS.transcript x σ ρ)) = σ
  rw [hx, ite_eq_right one_ne_zero]
  exact simpleCDS_correct x hx σ ρ

private abbrev oneHolderProduct : PrivateProductProtocol 1 where
  parties_pos := le_rfl
  Seed := Unit
  len := fun _ => 1
  send := fun _ x α μ _ _ => μ + α * x
  referee := fun m => m 0 0

example : oneHolderProduct.Correct := by
  intro x α μ ρ
  simp [PrivateProductProtocol.transcript, PrivateProductProtocol.output]

private abbrev Coord := Query ⊕ Answer
private abbrev SplitSeed :=
  (((Query → F2) × (Answer → F2)) × {η : Answer → F2 // ∑ c, η c = 0}) × (Coord → Unit)

private noncomputable def splitHolderCoord := Fintype.equivFin (Coord × Fin 1)

private def splitHolderSend (j : Fin 1)
    (word : SplitIndexInputs F2 le_rfl le_rfl Partition (some j))
    (σ : F2) (ρ : SplitSeed) (slot : Coord × Fin 1) : F2 :=
  match slot.1 with
  | .inl u => oneHolderProduct.send j (splitIndexShare Partition j word u) σ
      (ρ.1.1.1 u) (ρ.2 (.inl u)) slot.2
  | .inr a => oneHolderProduct.send j (splitIndexShare Partition j word a)
      (ρ.1.1.2 a) (ρ.1.2.val a) (ρ.2 (.inr a)) slot.2

/-- The split construction uses one private-product run at each coordinate, even with one
holder. The extra mask is chosen in the zero-sum subspace of the answer coordinates. -/
private noncomputable abbrev splitCDS : ToyCDS where
  Seed := SplitSeed
  seedFintype := Fintype.ofFinite _
  seedNonempty := ⟨(((0, 0), ⟨0, by simp⟩), fun _ => ())⟩
  len
    | none => Fintype.card Answer
    | some _ => Fintype.card (Coord × Fin 1)
  send
    | none, db, _, ρ => fun j =>
        let c := (Fintype.equivFin Answer).symm j
        designAnswer cdsDesign db ρ.1.1.1 c + ρ.1.1.2 c
    | some j, word, σ, ρ => fun k => splitHolderSend j word σ ρ (splitHolderCoord.symm k)
  referee x m :=
    let τ := pointSelectors (fun k => x (some 0) ⟨k, rfl⟩)
    let runs (c : Coord) := oneHolderProduct.referee (fun j h => m (some j) (splitHolderCoord (c, h)))
    let v (c : Answer) := m none (Fintype.equivFin Answer c)
    dotProduct (v + designAnswer cdsDesign (x none) (fun c : Query => runs (.inl c)))
      (selectorVector τ) + ∑ c : Answer, runs (.inr c)

example : IsDesignSplitIndexCDS oneHolderProduct le_rfl le_rfl Partition
    cdsDesign cdsQueryDictionary cdsAnswerDictionary splitCDS := by
  refine ⟨Equiv.refl _, Fintype.equivFin Answer, fun _ => splitHolderCoord, ?_, ?_, ?_,
    fun _ _ => rfl⟩
  · intro db σ ρ c
    exact congrArg (fun c => designAnswer cdsDesign db ρ.1.1.1 c + ρ.1.1.2 c)
      ((Fintype.equivFin Answer).symm_apply_apply c)
  · intro j word σ ρ c h
    exact congrArg (splitHolderSend j word σ ρ) (splitHolderCoord.symm_apply_apply (.inl c, h))
  · intro j word σ ρ c h
    exact congrArg (splitHolderSend j word σ ρ) (splitHolderCoord.symm_apply_apply (.inr c, h))

/-- With the one-holder product referee, zero messages decode to zero at every coordinate.
The referee that returns one on false inputs fails the split protocol's formula as well. -/
example : ¬ IsDesignSplitIndexCDS oneHolderProduct le_rfl le_rfl Partition cdsDesign
    cdsQueryDictionary cdsAnswerDictionary (falseInputReferee splitCDS) := by
  rintro ⟨seed, alice, holder, hAlice, hQuery, hAnswer, hReferee⟩
  have h := hReferee zeroCDSInput (fun _ => 0)
  have hAnswerZero : designAnswer (U := cdsQueryDictionary) (A := cdsAnswerDictionary)
      cdsDesign (zeroCDSInput none) 0 = 0 := by
    funext c
    simp [designAnswer]
  change (1 : F2) = dotProduct
    (0 + designAnswer (U := cdsQueryDictionary) cdsDesign (zeroCDSInput none) 0)
    (selectorVector (S := cdsAnswerDictionary)
      (pointSelectors (fun k => zeroCDSInput (some 0) ⟨k, rfl⟩))) + ∑ _ : Answer, (0 : F2) at h
  simp [hAnswerZero] at h

example : splitIndexShare (fun _ : Fin 1 => (0 : Fin 2)) 1 (fun _ => (1 : F2))
    (S := cdsQueryDictionary) ⟨⟨univ, mem_singleton_self _⟩, fun _ => 0⟩ = 1 := by
  decide

end DesignPIR.Sanity
