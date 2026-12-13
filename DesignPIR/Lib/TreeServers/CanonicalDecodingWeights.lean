import DesignPIR.Lib.TreeMain.CanonicalLeaf
import DesignPIR.Lib.TreeServers.AnswerCoordinateDecode
import DesignPIR.Lib.TreeServers.DecodingWeightRows
import DesignPIR.Lib.TreeServers.SelectorProduct

/-! Match the prepared coefficient rows to the canonical mixed-radix answer coordinate. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM TreeBuild TreeClient TreeMain SummariesAlt

/-- The last colex digit of the flattened answer is the local mask coordinate. -/
theorem answer_monomial_digit_last {n J jStar j level : ℕ} (u : TaskAt n J jStar level j)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) :
    answerMonomialDigit J jStar (level + 1) (u.answerCoord (o, s)).val (Fin.last level) =
      (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar level) j s).val := by
  simp only [answerMonomialDigit, Fin.lastCases_last]
  exact (task_answer_coord_split u o s).1

/-- All earlier colex digits are inherited through the parent's output coordinate. -/
theorem answer_monomial_digit_parent {n J jStar j level : ℕ} (u : TaskAt n J jStar level j)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j) (i : Fin level) :
    answerMonomialDigit J jStar (level + 1) (u.answerCoord (o, s)).val i.castSucc =
      answerMonomialDigit J jStar level (u.outputCoord o).val i := by
  simp only [answerMonomialDigit, Fin.lastCases_castSucc, (task_answer_coord_split u o s).2]

/-- The canonical root contributes an initial unit before any selector coefficient. -/
theorem canonical_ancestor_decoding_weights {n J jStar j level : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) (o : u.O) (κ : u.I) :
    ∃ weights : List F2, weights.length = level ∧ ancestorDecodingWeights u.path o κ = 1 :: weights := by
  classical
  induction hu with
  | root => exact ⟨[], rfl, rfl⟩
  | @child J level j u h hu ih =>
    obtain ⟨weights, hlen, hw⟩ := ih o.1 κ.1
    let c := bareDecodingWeight u.task u.arity_le u.diamond κ.1
      (tabulationCoordinate (cfg.stage j h).valid.labels_valid κ.2) o.2.val
    refine ⟨weights ++ [c], by simp [hlen], ?_⟩
    change ancestorDecodingWeights u.path o.1 κ.1 ++ [c] = _
    rw [hw]
    rfl

open Classical in
/-- The leaf has one nontrivial factor per decoded answer digit. -/
noncomputable def canonicalLeafDecodingWeights {n J jStar j level : ℕ} {cfg : Configuration jStar}
    (u : TaskAt n J jStar level j) (h : jStar < j) (o : u.O) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (s : Finset u.X) : List F2 :=
  (ancestorDecodingWeights u.path o κ).drop 1 ++
    [bareDecodingWeight u.task u.arity_le u.diamond κ
      (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s]

theorem canonical_leaf_decoding_weights_length {n J jStar j level : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) (h : jStar < j)
    (o : u.O) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (s : Finset u.X) :
    (canonicalLeafDecodingWeights u h o κ p s).length = level + 1 := by
  obtain ⟨weights, hlen, hw⟩ := canonical_ancestor_decoding_weights hu o κ
  simp [canonicalLeafDecodingWeights, hw, hlen]

open Classical in
theorem canonical_leaf_decoding_weights_prod {n J jStar j level : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) (h : jStar < j)
    (o : u.O) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (s : Finset u.X) :
    (canonicalLeafDecodingWeights u h o κ p s).prod =
      u.task.decodingCoefficient u.arity_le u.diamond o κ
        (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s := by
  obtain ⟨weights, _, hw⟩ := canonical_ancestor_decoding_weights hu o κ
  have hprod := ancestor_decoding_weights_prod u.path o κ
  rw [hw, List.prod_cons, one_mul] at hprod
  simp only [canonicalLeafDecodingWeights, hw, List.drop_succ_cons, List.drop_zero,
    List.prod_append, List.prod_singleton, hprod]
  exact (decoding_coefficient_eq_weight_mul u.task u.arity_le u.diamond o κ
    (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s).symm

open Classical in
/-- The bounded row reads return the exact multiplier for either canonical leaf probe. -/
theorem canonical_leaf_decoding_weight_execBounded {W L left right n J jStar j level : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar level j} {x : Data 7}
    (hu : CanonicalTaskAncestry cfg u) (h : jStar < j) (o : u.O) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (s : Finset u.X)
    (picks : List DecodingRowPick) (hpicks : picks.map DecodingRowPick.bit = canonicalLeafDecodingWeights u h o κ p s)
    (hW : 0 < W) (hleft : x.regs 0 = left) (hright : x.regs 1 = right)
    (hrows : DecodingRowsAt W L left right picks x.mem) :
    ∃ y, ExecBounded W L (gatherDecodingWeightCode (level + 1)) x y (7 * (level + 1) + 3) ∧
      y.regs 2 = (u.task.decodingCoefficient u.arity_le u.diamond o κ
        (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s).val ∧ y.mem = x.mem := by
  have hlen : picks.length = level + 1 :=
    (List.length_map _).symm.trans ((congrArg List.length hpicks).trans
      (canonical_leaf_decoding_weights_length hu h o κ p s))
  obtain ⟨y, hy, hyValue, hyMem⟩ := gather_decoding_weight_execBounded picks hW hleft hright hrows
  rw [hlen] at hy
  rw [hpicks, canonical_leaf_decoding_weights_prod hu h o κ p s] at hyValue
  exact ⟨y, hy, hyValue, hyMem⟩

private theorem stage_le_query_cap (j : ℕ) : j ≤ lagrangeQueryCap j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      unfold lagrangeQueryCap at ih ⊢
      rw [Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right]
      change j + 1 + 1 ≤ 1 + (j + 1 + (j + 1).choose 2)
      omega

/-- The answer's monomial appears in the larger packed-query dictionary with the same ordinal. -/
def answerMaskInQuery {X : Type} {e j : ℕ} (s : MaskCoordinate X e j) :
    MaskCoordinate X e (lagrangeQueryCap j) :=
  ⟨s.val, s.property.trans (Nat.mul_le_mul_left e (stage_le_query_cap j))⟩

/-- Colex rank of a fixed monomial is independent of the enclosing support cap. -/
theorem answer_mask_in_query_val {X : Type} {N e j : ℕ} (position : X ≃ Fin N)
    (s : MaskCoordinate X e j) :
    (TreeBuild.maskCoord position e (lagrangeQueryCap j) (answerMaskInQuery s)).val =
      (TreeBuild.maskCoord position e j s).val := by
  change (TreeClient.maskCoord N e (lagrangeQueryCap j)
      (TreeBuild.renameMask position e (lagrangeQueryCap j) (answerMaskInQuery s))).val =
    (TreeClient.maskCoord N e j (TreeBuild.renameMask position e j s)).val
  rw [maskCoord_val_eq_rankPositions, maskCoord_val_eq_rankPositions]
  rfl

/-- The answer table coordinate is one of the coordinates of the query table.
Its padded-selector product uses the same positions and letters. -/
def answerTableInQuery {Alphabet : Type} {j : ℕ} (c : TableCoordinate Alphabet (lagrangeAnswerDictionary j)) :
    TableCoordinate Alphabet (lagrangeQueryDictionary j) :=
  ⟨⟨c.1.val, by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp c.1.property).2).trans
      (stage_le_query_cap j)⟩⟩, c.2⟩

open Classical in
/-- Select the decoding coefficient directly from the row for the corresponding
query-table entry. The row holds the same coefficients used by the packed-query dot product. -/
theorem query_decoding_row_execBounded {W L n J j jStar level : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar level j} {x : Data 12}
    (h : jStar < j) (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    (hi : x.regs 5 = (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar level) j s).val)
    (hfit : Fits W (x.regs 1 + maskLength (targetLength J jStar level)
      (selectorDegree jStar level * lagrangeQueryCap j)))
    (hbound : x.regs 1 + maskLength (targetLength J jStar level)
      (selectorDegree jStar level * lagrangeQueryCap j) ≤ L)
    (hrow : BitsAt (x.regs 1) x.mem (maskedTableCoefficientRow u.task u.arity_le u.diamond κ
      (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar level) (lagrangeQueryCap j))
      (answerTableInQuery (tabulationCoordinate (cfg.stage j h).valid.labels_valid p)))) :
    ∃ y, ExecBounded W L maskedTableUnitCode x y 2 ∧
      y.regs 0 = (bareDecodingWeight u.task u.arity_le u.diamond κ
        (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s.val).val ∧ y.mem = x.mem := by
  rw [← answer_mask_in_query_val u.targetCoord s] at hi
  exact decoding_weight_row_execBounded u.task u.arity_le u.diamond κ
    (TreeBuild.maskCoord u.targetCoord (selectorDegree jStar level) (lagrangeQueryCap j))
    (answerTableInQuery (tabulationCoordinate (cfg.stage j h).valid.labels_valid p))
    (answerMaskInQuery s) hi hfit hbound hrow

end DesignPIR.Lib.TreeServers
