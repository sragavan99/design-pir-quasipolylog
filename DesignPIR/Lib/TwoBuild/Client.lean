import DesignPIR.Lib.TwoBuild.Encodings
import DesignPIR.Lib.TreeBuild.Parameters
import DesignPIR.Lib.DepirTwo.Scheme

/-! # The client and composed answer of the two-server construction -/

namespace DesignPIR.Lib.TwoBuild

/-- The query coordinate set uses the full capped query dictionary. -/
abbrev QueryCoord (j : ℕ) := TableCoordinate F2 (lagrangeQueryDictionary j)

/-- The answer coordinate set uses the full capped answer dictionary. -/
abbrev AnswerCoord (j : ℕ) := TableCoordinate F2 (lagrangeAnswerDictionary j)

/-- Index the bits of a query and the seed by the prescribed table order. -/
noncomputable def queryCoord (j : ℕ) : QueryCoord j ≃ Fin (Fintype.card (QueryCoord j)) :=
  tableCoord (lagrangeQueryDictionary j) binaryLetter

/-- Index the bits of an answer by the prescribed table order. -/
noncomputable def answerCoord (j : ℕ) : AnswerCoord j ≃ Fin (Fintype.card (AnswerCoord j)) :=
  tableCoord (lagrangeAnswerDictionary j) binaryLetter

/-- The binary encoding of a database index, with the first position least significant. -/
abbrev record (n : ℕ) : Fin n ↪ Bits (lagrangeWidth (firstTreeStage n)) := TreeBuild.record n

/-- The two-server query, using the seed for server zero and its translate for server one. -/
noncomputable def clientQuery {n : ℕ} (i : Fin n)
    (ω : Bits (Fintype.card (QueryCoord (firstTreeStage n)))) (b : Fin 2) :
    Bits (Fintype.card (QueryCoord (firstTreeStage n))) :=
  fun index => ω index + if b = 0 then 0 else
    selectorVector (pointSelectors (record n i)) ((queryCoord (firstTreeStage n)).symm index)

/-- The client adds, across both servers, the entries selected by the target record. -/
noncomputable def clientReconstruct {n : ℕ} (i : Fin n)
    (x : Fin 2 → Bits (Fintype.card (AnswerCoord (firstTreeStage n)))) : F2 :=
  let j := firstTreeStage n
  ∑ b : Fin 2, ∑ c : AnswerCoord j, x b (answerCoord j c) * selectorVector (pointSelectors (record n i)) c

/-- The answer on a database, before choosing which storage and server algorithm to use. -/
noncomputable def directAnswer {n : ℕ} (db : Bits n)
    (q : Bits (Fintype.card (QueryCoord (firstTreeStage n)))) :
    Bits (Fintype.card (AnswerCoord (firstTreeStage n))) :=
  let j := firstTreeStage n
  fun index => designAnswer (lagrangeTower j) (DepirTwo.extendDatabase (record n) db)
    (fun c => q (queryCoord j c)) ((answerCoord j).symm index)

/-- An identity-preprocessing implementation of the composite PIR scheme, independent of the
truncation cutoff. -/
noncomputable def directScheme (n : ℕ) : PreprocessedPIRScheme n 2 where
  slen := Fintype.card (QueryCoord (firstTreeStage n))
  dlen _ := n
  qlen _ := Fintype.card (QueryCoord (firstTreeStage n))
  alen _ := Fintype.card (AnswerCoord (firstTreeStage n))
  prep _ := id
  query := clientQuery
  answer _ := directAnswer
  reconstruct i _ := clientReconstruct i

/-- The direct scheme uses the Lagrange tower with the specified coordinate encodings. -/
theorem directScheme_isLagrange (n : ℕ) :
    IsLagrangePIRScheme (firstTreeStage n) (directScheme n).toPIRScheme := by
  dsimp only [IsLagrangePIRScheme, PreprocessedPIRScheme.toPIRScheme, directScheme]
  let j := firstTreeStage n
  refine ⟨record n, Equiv.arrowCongr (queryCoord j).symm (Equiv.refl F2),
    fun _ => queryCoord j, fun _ => answerCoord j, ?_, ?_, fun _ _ _ => rfl⟩
  · intro i ω b c
    change ω (queryCoord j c) + (if b = 0 then 0 else
      selectorVector (pointSelectors (record n i)) ((queryCoord j).symm (queryCoord j c))) =
      ω (queryCoord j c) + (if b = 0 then 0 else selectorVector (pointSelectors (record n i)) c)
    rw [Equiv.symm_apply_apply]
  · intro b db q c
    change designAnswer (lagrangeTower j) (DepirTwo.extendDatabase (record n) db)
      (fun u => q (queryCoord j u)) ((answerCoord j).symm (answerCoord j c)) = _
    rw [Equiv.symm_apply_apply]
    rfl

end DesignPIR.Lib.TwoBuild
