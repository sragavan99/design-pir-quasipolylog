import DesignPIR.Defs.Tasks
import DesignPIR.Sanity.Schemes

/-!
# Sanity checks for product tasks and the scheme of a design

From “Preliminaries” and “The scheme of a design” in the paper.
-/

namespace DesignPIR.Sanity

open Finset MeasureTheory

/-- Equal normalized fiber sizes give the uniform law of a function of a uniform seed. -/
theorem lawOf_eq_uniformOn_iff {Ω β : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype β] [Nonempty β] [DecidableEq β] (f : Ω → β) : lawOf f = uniformOn β ↔
      ∀ v : β, Fintype.card β * (univ.filter fun ω => f ω = v).card = Fintype.card Ω := by
  let _ : MeasurableSpace β := ⊤
  have hβ : (((univ : Finset β).card : ℕ) : ENNReal) ≠ 0 := by simp
  have hΩ : (((univ : Finset Ω).card : ℕ) : ENNReal) ≠ 0 := by simp
  have hβtop : (((univ : Finset β).card : ℕ) : ENNReal) ≠ ⊤ := by simp
  have hΩtop : (((univ : Finset Ω).card : ℕ) : ENNReal) ≠ ⊤ := by simp
  have hmass (v : β) : lawOf f {v} = uniformOn β {v} ↔
      Fintype.card β * (univ.filter fun ω => f ω = v).card = Fintype.card Ω := by
    rw [lawOf_singleton, uniformOn, Measure.uniformOfFinset_apply_singleton,
      ite_eq_left (mem_univ v), ← one_div, ENNReal.div_eq_div_iff hβ hβtop hΩ hΩtop]
    simp only [card_univ, mul_one]
    norm_cast
  exact ⟨fun h v => (hmass v).mp (congrArg (fun μ => μ {v}) h),
    fun h => Measure.ext_of_singleton fun v => (hmass v).mpr (h v)⟩

/-- Counting uniform queries is equivalent to each marginal query having the uniform law. -/
theorem uniformQueries_iff_lawOf {DB Tgt Val : Type} {s : ℕ} (P : Scheme DB Tgt Val s) :
    P.UniformQueries ↔ ∀ b i, lawOf (fun ω => (P.query i ω).2 b) = uniformOn (Bits (P.qlen b)) := by
  exact ⟨fun h b i => (lawOf_eq_uniformOn_iff _).mpr (h b i),
    fun h b i => (lawOf_eq_uniformOn_iff _).mp (h b i)⟩

/-! The one-word task includes its stored bit precisely when the selector accepts the word. -/

example : productTask Unit 1 Unit (by decide) (fun _ (x : F2) _ => x) 1 (fun _ _ _ => 1) () = 1 := by
  simp [productTask]

example : productTask Unit 1 Unit (by decide) (fun _ (x : F2) _ => x) 1 (fun _ _ _ => 0) () ≠ 1 := by
  simp [productTask]

example : pointSelectors (fun _ : Unit => true) () true = 1 := by decide

example : pointSelectors (fun _ : Unit => true) () false ≠ 1 := by decide

/-- An explicit embedding of three records into `Bool²`: the words `ff`, `tf` and `ft`. -/
private def recordWord : Fin 3 → Fin 2 → Bool :=
  ![![false, false], ![true, false], ![false, true]]

/-- The database extended by zeros to an array on `Bool²`, with one component. -/
private def zeroExtension (_ : Unit) (db : Bits 3) (z : Fin 2 → Bool) : F2 :=
  ∑ i, if recordWord i = z then db i else 0

/-- PIR as a product task (`def:product-task`, `Σ = Bool`, `D = 2`, `n = 3`): the point
selectors at the word of record `i` give `db_i`, for every database and every record. It fails
if a sum replaced the product over positions, or if a word were read in the wrong order. -/
example : ∀ (db : Bits 3) (i : Fin 3),
    productTask Bool 2 Unit (by decide) zeroExtension db (fun _ => pointSelectors (recordWord i)) ()
      = db i := by
  decide

/-- A non-point selector family: `τ_0 ≡ 1` and `τ_1 = 1[γ = false]` select the two words `ff`
and `tf`, so the value is `db_0 + db_1`. It fails if the task read only one selected word, or
if a sum replaced the product (which would select the words ending in `true`). -/
example : ∀ db : Bits 3,
    productTask Bool 2 Unit (by decide) zeroExtension db
      (fun _ => ![fun _ => 1, fun γ => if γ then 0 else 1]) () = db 0 + db 1 := by
  decide

example : padSelectors (D := 1) (w := 2) (by decide) false (fun _ _ => 1) 0 true = 1 := by
  decide

example : padSelectors (D := 1) (w := 2) (by decide) false (fun _ _ => 1) 1 true ≠ 1 := by
  decide

example : padArray (D := 1) (w := 2) (by decide) false (fun _ => 1) (fun _ => false) = 1 := by
  decide

example : padArray (D := 1) (w := 2) (by decide) false (fun _ => 1) (fun _ => true) = 0 := by
  decide

/-- Padding two original coordinates to three with the letter `false`, for the array
`ξ(z) = 1[z_0]` that reads only the first coordinate: the padded array is `0` at the word
`(false, true, false)`, `1` at `(true, false, false)`, and `0` at `(true, false, true)`, whose
new position holds `true`. It fails if the original coordinates were reversed (the first word
would give `1`), if the padding test read position `0` instead of position `2` (the second word
would give `0`), or if it read position `1` or were dropped (the third word would give `1`). -/
example :
    let ξ : (Fin 2 → Bool) → F2 := fun z => if z 0 then 1 else 0
    padArray (D := 2) (w := 3) (by decide) false ξ ![false, true, false] = 0 ∧
      padArray (D := 2) (w := 3) (by decide) false ξ ![true, false, false] = 1 ∧
      padArray (D := 2) (w := 3) (by decide) false ξ ![true, false, true] = 0 := by
  decide

/-- Padding the two different selectors `τ_0 = 1[γ = false]` and `τ_1 = 1[γ = true]` to three
positions with the letter `false`: positions `0` and `1` keep `τ_0` and `τ_1` in that order, and
the new position `2` carries the padding selector `1[γ = false]`. It fails if the original
selectors were reversed (positions `0` and `1` would swap their values), or if the new position
were placed first (position `1` would carry `τ_0`). -/
example :
    let τ : Fin 2 → Bool → F2 :=
      ![fun γ => if γ = false then 1 else 0, fun γ => if γ = true then 1 else 0]
    padSelectors (D := 2) (w := 3) (by decide) false τ 0 false = 1 ∧
      padSelectors (D := 2) (w := 3) (by decide) false τ 0 true = 0 ∧
      padSelectors (D := 2) (w := 3) (by decide) false τ 1 false = 0 ∧
      padSelectors (D := 2) (w := 3) (by decide) false τ 1 true = 1 ∧
      padSelectors (D := 2) (w := 3) (by decide) false τ 2 false = 1 ∧
      padSelectors (D := 2) (w := 3) (by decide) false τ 2 true = 0 := by
  decide

example : Nonempty (TableCoordinate Bool ({∅} : Finset (Finset Unit))) :=
  ⟨⟨⟨∅, by simp⟩, fun _ => false⟩⟩

example : IsEmpty (TableCoordinate Bool (∅ : Finset (Finset Unit))) :=
  ⟨fun c => notMem_empty c.1.val c.1.property⟩

example : selectorVector (fun (_ : Unit) (_ : Bool) => 1)
    (S := {∅}) ⟨⟨∅, by simp⟩, fun _ => false⟩ = 1 := by
  simp [selectorVector]

example : selectorVector (fun (_ : Unit) (_ : Bool) => 0)
    (S := {{()}}) ⟨⟨{()}, by simp⟩, fun _ => false⟩ ≠ 1 := by
  have h : Nonempty (↑({()} : Finset Unit)) := ⟨⟨(), by simp⟩⟩
  let _ := h
  simp [selectorVector]

/-- A fresh uniform query bit and an answer that echoes a one-bit array. -/
private abbrev echoArray : ProductScheme (Bits 1) Unit 1 Unit (by decide) 1 where
  Seed := Bits 1
  State := Unit
  qlen := fun _ => 1
  alen := fun _ => 1
  query := fun _ seed => ((), fun _ => seed)
  answer := fun _ db _ => db
  reconstruct := fun _ ans _ => ans 0 0

/-- A fixed query and constant nonzero answer and reconstruction. -/
private abbrev constantArray : ProductScheme (Bits 1) Unit 1 Unit (by decide) 1 :=
  { echoArray with
    query := fun _ _ => ((), fun _ => 0)
    answer := fun _ _ _ => 1
    reconstruct := fun _ _ _ => 1 }

example : echoArray.UniformQueries := by
  classical
  intro b i q
  change Fintype.card (Bits 1) * (univ.filter fun ω : Bits 1 => ω = q).card =
    Fintype.card (Bits 1)
  have hf : (univ.filter fun ω : Bits 1 => ω = q) = {q} := by
    ext ω
    simp
  rw [hf, card_singleton, mul_one]

example : ¬ constantArray.UniformQueries := by
  classical
  intro h
  have hq := h 0 (fun _ _ _ => 0) 1
  change Fintype.card (Bits 1) * (univ.filter fun _ : Bits 1 => (0 : Bits 1) = 1).card =
    Fintype.card (Bits 1) at hq
  have hne : (0 : Bits 1) ≠ 1 := fun h01 => zero_ne_one (congrFun h01 0)
  simp [hne] at hq

example : echoArray.AnswersLinearIn id := by
  intro b q
  exact ⟨LinearMap.id, fun _ => rfl⟩

example : ¬ constantArray.AnswersLinearIn id := by
  intro h
  obtain ⟨L, hL⟩ := h 0 0
  have h0 : (1 : Bits 1) = L 0 := hL 0
  simpa using congrFun h0 (0 : Fin 1)

example : echoArray.LinearReconstructionVector := by
  intro st
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

example : ¬ constantArray.LinearReconstructionVector := by
  intro h
  let L := IsLinearMap.mk' (constantArray.reconstruct ()) (h ())
  have h0 : (1 : F2) = 0 := congrFun L.map_zero ()
  exact one_ne_zero h0

example : ¬ constantArray.Correct
    (productTask Unit 1 Unit (by decide) (fun _ (db : Bits 1) _ => db 0)) := by
  intro h
  have hf := congrFun (h 0 (fun _ _ _ => 0) 0) ()
  change (1 : F2) = productTask Unit 1 Unit (by decide) (fun _ (db : Bits 1) _ => db 0)
    0 (fun _ _ _ => 0) () at hf
  simp [productTask] at hf

end DesignPIR.Sanity
