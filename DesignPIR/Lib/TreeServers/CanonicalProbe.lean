import DesignPIR.Lib.TreeMain.CanonicalLeaf
import DesignPIR.Lib.TreeServers.DirectOracle

/-! Use the same typed alphabet and root record in the canonical leaf and its direct probe. -/

namespace DesignPIR.Lib.TreeServers

open TreeBuild TreeMain RamKit

private theorem root_record_code_val {n : ℕ} (i : Fin n) :
    (recordCode rootLetterCoord (record n i)).val = i.val := by
  have hcode : (recordCode rootLetterCoord (record n i)).val = wordOfBits (record n i) := by
    rw [record_code_val, wordOfBits]
    simp only [one_mul]
    congr 1
  rw [hcode]
  apply Nat.eq_of_testBit_eq
  intro p
  rw [test_bit_eq_decide_word_bit, word_bit_word_of_bits]
  by_cases hp : p < lagrangeWidth (firstTreeStage n)
  · rw [dite_eq_left hp]
    rw [record_apply]
    cases hh : i.val.testBit p <;> rfl
  · rw [dite_eq_right hp]
    have hlen : n ≤ 2 ^ lagrangeWidth (firstTreeStage n) := by
      by_cases hn : 2 ≤ n
      · exact Lagrange.records_le_width hn
      · have hpos := Nat.two_pow_pos (lagrangeWidth (firstTreeStage n))
        omega
    have hfit := (i.isLt.trans_le hlen).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hp))
    rw [Nat.testBit_eq_false_of_lt hfit]
    rfl

/-- At every canonical task, the original database row number is its packed root record. -/
theorem canonical_path_root_record {n J jStar level j : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) (i : Fin n) :
    pathRootRecord u.path i = i.val := by
  induction hu with
  | root => exact root_record_code_val i
  | @child J level j u h hu ih =>
    change pathRootRecord u.path i = i.val
    exact ih

/-- The forward director's typed encoding uses the same width as the concrete leaf. -/
theorem canonical_path_letter_bits {n J jStar level j : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) :
    pathLetterBits u.path = (depirLevelBounds J jStar level).alphabetLog := by
  induction hu with
  | root => rfl
  | @child J level j u h hu ih =>
    change pathLetterBits u.path * lagrangeWidth jStar =
      (depirLevelBounds J jStar level).alphabetLog * lagrangeWidth jStar
    rw [ih]

/-- The numerical letter codes agree at each successive child alphabet. -/
theorem canonical_path_letter_code {n J jStar level j : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) (a : u.Alphabet) :
    (pathLetterCoord u.path a).val = (u.letterCoord a).val := by
  induction hu with
  | root => rfl
  | @child J level j u h hu ih =>
    let z : Fin (lagrangeWidth jStar) → u.Alphabet := a
    change (childLetterCoord (pathLetterCoord u.path) z).val = (childLetterCoord u.letterCoord z).val
    rw [childLetterCoord_val, childLetterCoord_val]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih, canonical_path_letter_bits hu]

/-- The forward runtime takes one descriptor per ancestor. -/
theorem canonical_forward_steps_length {n J jStar level j : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) (κ : u.I) (bases : ℕ → ℕ) :
    (canonicalForwardSteps u.path κ bases).length = level := by
  induction hu with
  | root => rfl
  | @child J level j u h hu ih =>
    change (canonicalForwardSteps u.path κ.1 bases ++ [_]).length = level + 1
    rw [List.length_append, ih]
    rfl

/-- The leaf descriptor made from the component decoder matches the direct oracle's encoding. -/
theorem canonical_leaf_descriptor {n J jStar level j base : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) (h : jStar < j)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) :
    normalizedRecordDescriptor (pathLetterCoord u.path) p base = normalizedRecordDescriptor u.letterCoord p base := by
  have hshared : (packedSharedCode (pathLetterCoord u.path) ((cfg.stage j h).labels.path p.1).sharedPositions p.2).val =
      (packedSharedCode u.letterCoord ((cfg.stage j h).labels.path p.1).sharedPositions p.2).val := by
    unfold packedSharedCode
    rw [record_code_val, record_code_val]
    apply Finset.sum_congr rfl
    intro i _
    rw [canonical_path_letter_code hu, canonical_path_letter_bits hu]
  unfold normalizedRecordDescriptor
  rw [hshared, canonical_path_letter_bits hu]

/-- The two typed summary layouts agree when the concrete task and forward path name
the same alphabet. -/
theorem canonical_path_letter_coord {n J jStar level j : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n J jStar level j} (hu : CanonicalTaskAncestry cfg u) :
    (pathLetterCoord u.path).trans
      (finCongr (congrArg (2 ^ ·) (canonical_path_letter_bits hu))) = u.letterCoord := by
  apply Equiv.ext
  intro a
  exact Fin.ext (canonical_path_letter_code hu a)

/-- The path encoding and the leaf encoding choose the same ordered summary layout. -/
theorem canonical_path_summary_layout {n J jStar level j : ℕ} {u : TaskAt n J jStar level j}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar)
    (hu : CanonicalTaskAncestry (configuration tower trunc hj) u) :
    (configuration tower trunc hj).summaryLayout (pathLetterCoord u.path) =
      (configuration tower trunc hj).summaryLayout u.letterCoord := by
  simp only [configuration]
  congr 1
  exact Equiv.ext fun a => Fin.ext (canonical_path_letter_code hu a)

private theorem directProbe_relabel_width {A B : Type} [Fintype A] [Fintype B] {j m k : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ j)
    (depth : ℕ) (a : A ≃ Fin (2 ^ m)) (b : B ≃ Fin (2 ^ k)) (hk : m = k) :
    directDatabaseProbeCode depth ((configuration tower trunc hj).summaryLayout a) a =
      directDatabaseProbeCode depth ((configuration tower trunc hj).summaryLayout b) b := by
  subst k
  exact directDatabaseProbeCode_relabel tower trunc hj depth a b

/-- The direct probe code can be fixed from the cutoff and a leaf depth before any
database, query, or decoded component is available. -/
noncomputable def canonicalDirectDatabaseProbeCode {jStar : ℕ} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar) (level : ℕ) :
    Cslib.WordRAM.Code Cslib.WordRAM.Basis.standard 68 :=
  let letter := Equiv.refl (Fin (2 ^ alphabetBits jStar level))
  directDatabaseProbeCode level ((configuration tower trunc hj).summaryLayout letter) letter

/-- The fixed program is the exact scanner at any used component of a canonical leaf. -/
theorem canonical_direct_database_probe_code_eq {n J jStar level j : ℕ}
    {u : TaskAt n J jStar level j} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hj : 1 ≤ jStar)
    (hu : CanonicalTaskAncestry (configuration tower trunc hj) u) (κ : u.I) (bases : ℕ → ℕ) :
    directDatabaseProbeCode (canonicalForwardSteps u.path κ bases).length
      ((configuration tower trunc hj).summaryLayout u.letterCoord) (pathLetterCoord u.path) =
      canonicalDirectDatabaseProbeCode tower trunc hj level := by
  rw [canonical_forward_steps_length hu κ bases, ← canonical_path_summary_layout tower trunc hj hu]
  exact directProbe_relabel_width tower trunc hj level (pathLetterCoord u.path)
    (Equiv.refl _) ((canonical_path_letter_bits hu).trans (alphabet_bits_eq J jStar level))

end DesignPIR.Lib.TreeServers
