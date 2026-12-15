import DesignPIR.Defs.DepirTree

/-! # Fields, ranks and server numbering in “Running times” -/

namespace DesignPIR

open Finset Classical

/-- The binary number of a bit string, with bit zero least significant. -/
def timingBitValue {w : ℕ} (x : Bits w) : ℕ :=
  ∑ i : Fin w, (x i).val * 2 ^ i.val

/-- The record of a zero-based database index in the conventions of “Running times”. -/
def timingRecord (w index : ℕ) : Bits w :=
  fun p => if index.testBit p.val then 1 else 0

/-- Compare sets by size and then by the greatest position at which they differ. -/
def timingSetBefore {w : ℕ} (u v : Finset (Fin w)) : Prop :=
  u.card < v.card ∨ (u.card = v.card ∧ toColex u < toColex v)

instance {w : ℕ} (u v : Finset (Fin w)) : Decidable (timingSetBefore u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-- The zero-based rank of a set in a capped dictionary of numbered positions. -/
noncomputable def timingSetRank {w : ℕ} (cap : ℕ) (u : Finset (Fin w)) : ℕ :=
  ((cappedDictionary cap).filter (fun v => timingSetBefore v u)).card

/-- The number of a word on increasing positions, with the first letter least significant. -/
noncomputable def timingWordValue {Alphabet : Type} {w : ℕ} (q : ℕ) (letter : Alphabet → ℕ)
    (u : Finset (Fin w)) (x : u → Alphabet) : ℕ :=
  ∑ i : Fin u.card, letter (x (u.orderIsoOfFin rfl i)) * q ^ i.val

/-- The zero-based rank in a table family or an answer vector. Each dictionary set
contributes all of its words consecutively. -/
noncomputable def timingTableRank {Alphabet : Type} {w : ℕ} {U : Finset (Finset (Fin w))}
    (q : ℕ) (letter : Alphabet → ℕ) (c : TableCoordinate Alphabet U) : ℕ :=
  (∑ u ∈ U.filter (fun u => timingSetBefore u c.1.val), q ^ u.card) +
    timingWordValue q letter c.1.val c.2

/-- The degree-bounded mask coordinates use the size/colex ranks of the numbered positions. -/
noncomputable def timingMaskRank {X : Type} {N e k : ℕ} (position : X ≃ Fin N)
    (s : MaskCoordinate X e k) : ℕ :=
  timingSetRank (e * k) (s.val.map position.toEmbedding)

/-- Read a stage-field coefficient vector in the ordered power basis of the least
primitive polynomial. The resulting number is also the index of an interpolation node
in an initial segment of that order. -/
noncomputable def timingFieldValue (j : ℕ) (x : StageField j) : ℕ :=
  timingBitValue (fun i => (stageFieldBasis j).coord i x)

/-- The first `count` elements in the coefficient-vector order of the stage field. -/
noncomputable def timingInitialNodes (j count : ℕ) : Finset (StageField j) :=
  (range (min count (2 ^ stageFieldDegree j))).image fun index =>
    (stageFieldBasis j).equivFun.symm (timingRecord (stageFieldDegree j) index)

/-- The two families of interpolation node sets fixed by the field conventions. -/
noncomputable def timingNodeChoice : NodeChoice where
  lowering j ℓ := timingInitialNodes j (1 + (2 ^ j + 1) * (ℓ - 1))
  child j := timingInitialNodes j (1 + 2 ^ j * (stageFieldDegree (j + 1) - 1))

/-- The left subtree receives the ceiling half and the right subtree the floor half. -/
def timingBalancedTree (s : ℕ) : ServerTree :=
  if 1 < s then .node () (timingBalancedTree ((s + 1) / 2)) (timingBalancedTree (s / 2))
  else .nil
termination_by s
decreasing_by all_goals omega

/-- The server number is its leaf's zero-based index in left-to-right order. -/
def timingLeafNumber {s : ℕ} (h : (timingBalancedTree s).numLeaves = s) :
    Fin s ≃ Fin (timingBalancedTree s).numLeaves :=
  finCongr h.symm

/-- The least admissible stage of `thm:depir-two` is taken in this set. -/
def twoTimingStages (ε : ℝ) : Set ℕ :=
  {j | 1 ≤ j ∧ (truncationConstant j : ℝ) + 2 * j + 3 ≤ ε * 2 ^ j}

/-- The least admissible stage of `thm:depir-t` for at least three servers is taken
in this set. -/
def treeTimingStages (t : ℕ) (ε : ℝ) : Set ℕ :=
  let r := Nat.clog 2 (t + 1)
  {j | 1 ≤ j ∧
    (r : ℝ) * ((truncationConstant j : ℝ) + 2 ^ r * (2 * j + 3)) ≤ min 1 ε / 8 * 2 ^ j}

/-- Conditions (i)–(iii) in the proof of `thm:depir-t`. The masked tree is the branch
used exactly when these conditions hold. -/
def depirTreeRange (t : ℕ) (ε : ℝ) (J jStar : ℕ) : Prop :=
  let r := Nat.clog 2 (t + 1)
  let c₀ := r + 1 + (r + 2) * 2 ^ ((jStar + 1) * r)
  r * jStar < J ∧
    (r : ℝ) * 2 ^ ((jStar + 1) * r) * (J : ℝ) ^ (2 * r) ≤ min 1 ε / 4 * (2 ^ J - 1) ∧
    c₀ * J ^ (2 * r + 1) ≤ J ^ (3 * r)

end DesignPIR
