import DesignPIR.Defs.BlockSummary
import DesignPIR.Lib.RamKit.Encoding

/-! The fixed-width codes of `lem:labels-time` and their shared-word extensions. -/

namespace DesignPIR.Lib.Summaries

open Finset

/-- The first `width` binary digits, least significant first. -/
def binaryDigits (width value : ℕ) : List Bool :=
  List.ofFn fun i : Fin width => value.testBit i.val

@[simp] theorem length_binaryDigits (width value : ℕ) : (binaryDigits width value).length = width :=
  List.length_ofFn

/-- The stage-field coordinate vector, viewed as a binary number. -/
noncomputable abbrev nodeIndex := RamKit.stageWord

/-- Each nonterminal path node has this many bits, at stage `j`. -/
def stageCodeLength (j : ℕ) : ℕ := 8 * j ^ 2 - 2 * j + 8

/-- The full binary trace uses preorder, from the root to the left and then right subtrees. -/
def traceCodeLength (jStar : ℕ) : ℕ → ℕ
  | 0 => 0
  | depth + 1 => stageCodeLength (jStar + depth + 1) + 2 * traceCodeLength jStar depth

/-- The path-code length, with no bits for terminals. -/
def pathCodeLength (j jStar : ℕ) : ℕ := traceCodeLength jStar (j - jStar)

/-- Encode up to `j` increasing positions of the preceding stage by their one-based numbers,
padding the list with zeroes. -/
def childSetCode (j : ℕ) (s : Finset (Fin (lagrangeWidth j))) : List Bool :=
  let positions := s.sort (· ≤ ·)
  (List.ofFn fun i : Fin j => binaryDigits (j + 1)
    (((positions[i.val]?).map fun p => p.val + 1).getD 0)).flatten

/-- The indicator for `s` in the increasing list of current positions, padded with zeroes. -/
def currentSetCode {n : ℕ} (width : ℕ) (a s : Finset (Fin n)) : List Bool :=
  let positions := a.sort (· ≤ ·)
  List.ofFn fun i : Fin width => (positions[i.val]?).any (fun p => decide (p ∈ s))

/-- A keep bit followed by the new set, the chosen subset, and the node index.
The fields after the keep bit are zero for a keep step. -/
noncomputable def loweringStepCode {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) : List Bool :=
  match trace.choice k with
  | none => true :: List.replicate (2 * (2 * j + 1) + (2 * j + 3)) false
  | some (s, x) => false ::
      (currentSetCode (2 * j + 1) (trace.current k.castSucc) (trace.current k.succ) ++
        currentSetCode (2 * j + 1) (trace.current k.castSucc) s ++
        binaryDigits (2 * j + 3) (nodeIndex (j + 1) x))

/-- The code of a child label with the pivot, child answer sets, lowering choices,
basis index and child interpolation nodes, in the paper's order. -/
noncomputable def stageCode {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) : List Bool :=
  let (β, i, leftNode, rightNode) := stage.childTrace.label ρ
  let trace := (stage.expansionTrace.label β).val
  binaryDigits (j + 2) trace.pivot.val ++
    childSetCode j (trace.childAnswerSet false) ++ childSetCode j (trace.childAnswerSet true) ++
    (List.ofFn (loweringStepCode trace)).flatten ++ binaryDigits (j + 4) i.val ++
    binaryDigits (2 * j + 4) (nodeIndex j leftNode) ++ binaryDigits (2 * j + 4) (nodeIndex j rightNode)

/-- Traversal order and the terminal convention for a path code. -/
noncomputable def traceCode {jStar : ℕ} : (depth : ℕ) → {stages : TruncationStages jStar depth} →
    TruncationTrace jStar depth stages → List Bool
  | 0, _, _ => []
  | depth + 1, (stage, _), (ρ, left, right) =>
    stageCode stage ρ ++ traceCode depth left ++ traceCode depth right

/-- The fixed-width code of a path label. -/
noncomputable def pathCode {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (η : Fin labels.count) : List Bool :=
  traceCode (j - jStar) (construction.label η).val

/-- Shared letters in increasing position order, each using `letterBits` low-first bits. -/
noncomputable def sharedWordCode {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (letterBits : ℕ) (encodeLetter : Alphabet → Fin (2 ^ letterBits))
    (p : TabulationPair Alphabet labels) : List Bool :=
  let shared := (labels.path p.1).sharedPositions
  (List.ofFn fun i : Fin shared.card =>
    binaryDigits letterBits (encodeLetter (p.2 (shared.orderIsoOfFin rfl i))).val).flatten

/-- The unpadded code of a pair. The path has fixed width, while the shared-word width
is determined by the path. -/
noncomputable def pairCode {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (letterBits : ℕ)
    (encodeLetter : Alphabet → Fin (2 ^ letterBits)) (p : TabulationPair Alphabet labels) :
    List Bool := pathCode construction p.1 ++ sharedWordCode letterBits encodeLetter p

/-- Low-bit truncation distinguishes values that fit in the declared field. -/
theorem binaryDigits_inj {width a b : ℕ} (ha : a < 2 ^ width) (hb : b < 2 ^ width)
    (h : binaryDigits width a = binaryDigits width b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · exact congrFun (List.ofFn_injective h) ⟨i, hi⟩
  · have hpow : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (hb.trans_le hpow)]

theorem length_flatten_ofFn {n width : ℕ} {f : Fin n → List Bool}
    (h : ∀ i, (f i).length = width) : (List.ofFn f).flatten.length = n * width := by
  have hmap : List.length ∘ f = fun _ => width := funext h
  rw [List.length_flatten, List.map_ofFn, hmap, List.ofFn_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]

theorem flattened_ofFn_inj {n width : ℕ} {f g : Fin n → List Bool}
    (hf : ∀ i, (f i).length = width) (hg : ∀ i, (g i).length = width)
    (h : (List.ofFn f).flatten = (List.ofFn g).flatten) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨head, tail⟩ := List.append_inj h ((hf 0).trans (hg 0).symm)
    have rest := ih (fun i => hf i.succ) (fun i => hg i.succ) tail
    funext i
    exact Fin.cases head (fun k => congrFun rest k) i

@[simp] theorem length_childSetCode (j : ℕ) (s : Finset (Fin (lagrangeWidth j))) :
    (childSetCode j s).length = j * (j + 1) := by
  exact length_flatten_ofFn (fun _ => length_binaryDigits _ _)

@[simp] theorem length_currentSetCode {n : ℕ} (width : ℕ) (a s : Finset (Fin n)) :
    (currentSetCode width a s).length = width := List.length_ofFn

@[simp] theorem length_loweringStepCode {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) :
    (loweringStepCode trace k).length = 6 * (j + 1) := by
  unfold loweringStepCode
  cases trace.choice k <;> simp <;> omega

@[simp] theorem length_stageCode {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) : (stageCode stage ρ).length = stageCodeLength (j + 1) := by
  unfold stageCode
  rcases stage.childTrace.label ρ with ⟨β, i, l, r⟩
  dsimp only
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_append, length_flatten_ofFn (length_loweringStepCode _)]
  simp only [length_binaryDigits, length_childSetCode, stageCodeLength]
  have h : 2 * (j + 1) ≤ 8 * (j + 1) ^ 2 := by nlinarith
  have hsub := Nat.sub_add_cancel h
  nlinarith

@[simp] theorem length_traceCode {jStar : ℕ} (depth : ℕ) {stages : TruncationStages jStar depth}
    (trace : TruncationTrace jStar depth stages) :
    (traceCode depth trace).length = traceCodeLength jStar depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    simp only [traceCode, traceCodeLength, List.length_append, length_stageCode, ih]
    omega

@[simp] theorem length_pathCode {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (η : Fin labels.count) :
    (pathCode construction η).length = pathCodeLength j jStar :=
  length_traceCode _ _

@[simp] theorem length_sharedWordCode {Alphabet : Type} {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (letterBits : ℕ)
    (encodeLetter : Alphabet → Fin (2 ^ letterBits)) (p : TabulationPair Alphabet labels) :
    (sharedWordCode letterBits encodeLetter p).length =
      (labels.path p.1).sharedPositions.card * letterBits :=
  length_flatten_ofFn (fun _ => length_binaryDigits _ _)

@[simp] theorem length_pairCode {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (letterBits : ℕ)
    (encodeLetter : Alphabet → Fin (2 ^ letterBits)) (p : TabulationPair Alphabet labels) :
    (pairCode construction letterBits encodeLetter p).length =
      pathCodeLength j jStar + (labels.path p.1).sharedPositions.card * letterBits := by
  simp [pairCode]

/-- Once the path label is fixed, the shared word is recovered from its ordered letters. -/
theorem sharedWordCode_inj {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    {letterBits : ℕ} {encodeLetter : Alphabet → Fin (2 ^ letterBits)}
    (hencode : Function.Injective encodeLetter) (η : Fin labels.count) :
    Function.Injective (fun word : (labels.path η).sharedPositions → Alphabet =>
      sharedWordCode letterBits encodeLetter (⟨η, word⟩ : TabulationPair Alphabet labels)) := by
  intro a b hab
  let shared := (labels.path η).sharedPositions
  have hfields := flattened_ofFn_inj (fun _ => length_binaryDigits _ _)
    (fun _ => length_binaryDigits _ _) hab
  funext p
  let i := (shared.orderIsoOfFin rfl).symm p
  have hi := congrFun hfields i
  change binaryDigits letterBits (encodeLetter (a ((shared.orderIsoOfFin rfl) i))).val =
    binaryDigits letterBits (encodeLetter (b ((shared.orderIsoOfFin rfl) i))).val at hi
  simp only [i, OrderIso.apply_symm_apply] at hi
  exact hencode (Fin.ext (binaryDigits_inj (encodeLetter (a p)).isLt (encodeLetter (b p)).isLt hi))

/-- The pair code is injective once the fixed-width path code is injective. -/
theorem pairCode_injective {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) {letterBits : ℕ}
    {encodeLetter : Alphabet → Fin (2 ^ letterBits)} (hencode : Function.Injective encodeLetter)
    (hpath : Function.Injective (pathCode construction)) :
    Function.Injective (pairCode construction letterBits encodeLetter) := by
  rintro ⟨η, a⟩ ⟨η', b⟩ hab
  obtain ⟨hη, hword⟩ := List.append_inj hab (by simp)
  have e : η = η' := hpath hη
  subst η'
  have e' := sharedWordCode_inj hencode η hword
  subst b
  rfl

end DesignPIR.Lib.Summaries
