import DesignPIR.Lib.TreeClient.AnswerLeaf
import DesignPIR.Lib.TreeClient.QueryPacking

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild

/-- Every terminal answer has the coordinate length at its depth. -/
def AnswerListsSized (J jStar : ℕ) (T : ServerTree) (level : ℕ)
    (answers : Fin T.numLeaves → List F2) : Prop :=
  ∀ b, (answers b).length = outputCount J jStar (level + T.leafDepth b)

theorem AnswerListsSized.left {J jStar level : ℕ} {left right : ServerTree}
    {answers : Fin (left.numLeaves + right.numLeaves) → List F2}
    (h : AnswerListsSized J jStar (.node () left right) level answers) :
    AnswerListsSized J jStar left (level + 1) (fun b => answers (Fin.castAdd right.numLeaves b)) := by
  intro b
  have hb : ServerTree.leafDepth (.node () left right) (Fin.castAdd right.numLeaves b) =
      left.leafDepth b + 1 := Fin.addCases_left b
  have he := h (Fin.castAdd right.numLeaves b)
  rw [hb, ← Nat.add_assoc, Nat.add_right_comm level] at he
  exact he

theorem AnswerListsSized.right {J jStar level : ℕ} {left right : ServerTree}
    {answers : Fin (left.numLeaves + right.numLeaves) → List F2}
    (h : AnswerListsSized J jStar (.node () left right) level answers) :
    AnswerListsSized J jStar right (level + 1) (fun b => answers (Fin.natAdd left.numLeaves b)) := by
  intro b
  have hb : ServerTree.leafDepth (.node () left right) (Fin.natAdd left.numLeaves b) =
      right.leafDepth b + 1 := Fin.addCases_right b
  have he := h (Fin.natAdd left.numLeaves b)
  rw [hb, ← Nat.add_assoc, Nat.add_right_comm level] at he
  exact he

/-- Reindex a finite bit list when its intended coordinate length is fixed. -/
def answerBits (N : ℕ) (xs : List F2) : Bits N :=
  fun i => xs[i.val]?.getD 0

theorem ofFn_answerBits {N : ℕ} {xs : List F2} (h : xs.length = N) :
    List.ofFn (answerBits N xs) = xs := by
  subst N
  apply List.ext_getElem?
  intro i
  by_cases hi : i < xs.length
  · simp [answerBits, hi]
  · simp [hi]

/-- Separately pack each of the answer lists and concatenate the resulting word arrays. -/
def packedAnswerLists {s : ℕ} (W : ℕ) (answers : Fin s → List F2) : List ℕ :=
  (List.ofFn fun b => packBitList W (answers b)).flatten

theorem packedAnswerLists_node {W m n : ℕ} (answers : Fin (m + n) → List F2) :
    packedAnswerLists W answers =
      packedAnswerLists W (fun b => answers (Fin.castAdd n b)) ++
        packedAnswerLists W (fun b => answers (Fin.natAdd m b)) := by
  unfold packedAnswerLists
  rw [← List.flatten_append, ← List.ofFn_fin_append]
  congr 1
  apply congrArg List.ofFn
  funext b
  induction b using Fin.addCases with
  | left b => rw [Fin.append_left]
  | right b => rw [Fin.append_right]

theorem packedAnswerLists_leaf {W N : ℕ} (answers : Fin 1 → List F2)
    (hLength : (answers (0 : Fin 1)).length = N) :
    packedAnswerLists W answers = pack W (answerBits N (answers (0 : Fin 1))) := by
  unfold packedAnswerLists
  rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [← packBitList_ofFn, ofFn_answerBits hLength]

/-- Compute the answer vector specified by the recursive client contraction. -/
noncomputable def subtreeAnswer (J jStar : ℕ) : (T : ServerTree) → (level : ℕ) →
    Bits (targetLength J jStar level) → Bits (seedLength J jStar T level) →
    (Fin T.numLeaves → List F2) → Bits (outputCount J jStar level)
  | .nil, level, _, _, answers => answerBits (outputCount J jStar level) (answers (0 : Fin 1))
  | .node () left right, level, target, seed, answers =>
    let split := splitTargetSeed left right seed
    let A := subtreeAnswer J jStar left (level + 1) split.1 split.2.1
      (fun b => answers (Fin.castAdd right.numLeaves b))
    let B := subtreeAnswer J jStar right (level + 1) (rightTarget target split.1) split.2.2
      (fun b => answers (Fin.natAdd left.numLeaves b))
    contractAnswers (monomialTable (selectorDegree jStar level) (J - level * jStar) target) A B

/-- At every subtree, the coordinate-array contraction agrees with the encoded client. -/
theorem subtreeAnswer_eq_encoded (J jStar : ℕ) (T : ServerTree) (level : ℕ)
    (target : Bits (targetLength J jStar level)) (seed : Bits (seedLength J jStar T level))
    (answers : Fin T.numLeaves → List F2) (hAnswers : AnswerListsSized J jStar T level answers) :
    List.ofFn (subtreeAnswer J jStar T level target seed answers) =
      encodedReconstruct J jStar T level (List.ofFn target) (List.ofFn seed) answers := by
  induction T generalizing level with
  | nil =>
    apply ofFn_answerBits
    simpa only [ServerTree.leafDepth, Nat.add_zero] using hAnswers (0 : Fin 1)
  | node label left right ihL ihR =>
    cases label
    let split := splitTargetSeed left right seed
    let inputs := childInputs J jStar level left (List.ofFn target) (List.ofFn seed)
    let aL (b : Fin left.numLeaves) := answers (Fin.castAdd right.numLeaves b)
    let aR (b : Fin right.numLeaves) := answers (Fin.natAdd left.numLeaves b)
    let A := subtreeAnswer J jStar left (level + 1) split.1 split.2.1 aL
    let B := subtreeAnswer J jStar right (level + 1) (rightTarget target split.1) split.2.2 aR
    obtain ⟨hL, hR, hSL, hSR⟩ := childInputs_ofFn J jStar level left right target seed
    change inputs.leftTarget = List.ofFn split.1 at hL
    change inputs.rightTarget = List.ofFn (rightTarget target split.1) at hR
    change inputs.leftSeed = List.ofFn split.2.1 at hSL
    change inputs.rightSeed = List.ofFn split.2.2 at hSR
    have hLA := ihL (level + 1) split.1 split.2.1 aL hAnswers.left
    have hRA := ihR (level + 1) (rightTarget target split.1) split.2.2 aR hAnswers.right
    change List.ofFn A = _ at hLA
    change List.ofFn B = _ at hRA
    change List.ofFn (contractAnswers (monomialTable (selectorDegree jStar level) (J - level * jStar)
      target) A B) =
      encodedContract J jStar level (List.ofFn target)
        (encodedReconstruct J jStar left (level + 1) inputs.leftTarget inputs.leftSeed aL)
        (encodedReconstruct J jStar right (level + 1) inputs.rightTarget inputs.rightSeed aR)
    rw [hL, hR, hSL, hSR, ← hLA, ← hRA, encodedContract_ofFn]
    rfl

/-- The recorded answer length and the address bound for each marked leaf. -/
def LeafAnswerLengthsAt (J jStar : ℕ) : ServerTree → ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop
  | .nil, level, table, limit, mem =>
    table + leafAnswerField level < limit ∧
      mem (table + leafAnswerField level) = outputCount J jStar level
  | .node _ left right, level, table, limit, mem =>
    LeafAnswerLengthsAt J jStar left (level + 1) table limit mem ∧
      LeafAnswerLengthsAt J jStar right (level + 1) table limit mem

theorem LeafAnswerLengthsAt.of_levels {J jStar first last level table limit : ℕ}
    {T : ServerTree} {mem : ℕ → ℕ}
    (hLevels : ClientLevelsAt J jStar first last table mem)
    (hTable : table + 7 * last ≤ limit) (hFirst : first < level ∨ first = level ∧ T ≠ .nil)
    (hLast : level + T.height ≤ last) :
    LeafAnswerLengthsAt J jStar T level table limit mem := by
  induction T generalizing level with
  | nil =>
    have h : first < level := by simpa using hFirst
    have hPrev : level - 1 + 1 = level := by omega
    have hRead := hLevels (level - 1) (by omega) (by omega) 4
    change mem (table + 7 * (level - 1) + 4) = outputCount J jStar (level - 1 + 1) at hRead
    rw [hPrev] at hRead
    exact ⟨by unfold leafAnswerField; omega, by simpa only [leafAnswerField, Nat.add_assoc] using hRead⟩
  | node label left right ihL ihR =>
    have hl := le_max_left left.height right.height
    have hr := le_max_right left.height right.height
    simp only [BinaryTree.height] at hLast
    exact ⟨ihL (Or.inl (by omega)) (by omega), ihR (Or.inl (by omega)) (by omega)⟩

theorem LeafAnswerLengthsAt.of_frame {J jStar level table limit : ℕ} {T : ServerTree}
    {mem mem' : ℕ → ℕ} (h : LeafAnswerLengthsAt J jStar T level table limit mem)
    (hFrame : ∀ a < limit, mem' a = mem a) : LeafAnswerLengthsAt J jStar T level table limit mem' := by
  induction T generalizing level with
  | nil => exact ⟨h.1, (hFrame _ h.1).trans h.2⟩
  | node label left right ihL ihR => exact ⟨ihL h.1, ihR h.2⟩

end DesignPIR.Lib.TreeClient
