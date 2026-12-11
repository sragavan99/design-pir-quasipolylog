import DesignPIR.Defs.DesignsMore
import DesignPIR.Defs.RowPoly

/-! # Server trees and their level data (“Privacy against t servers”) -/

namespace DesignPIR

/-- `def:tree-data`. A binary server tree is a leaf or a node with a left and a right subtree. -/
abbrev ServerTree := BinaryTree Unit

namespace ServerTree

/-- `def:tree-data`. The depth of a leaf, with the root at depth zero and the leaves
numbered from left to right. -/
def leafDepth : (T : ServerTree) → Fin T.numLeaves → ℕ
  | .nil, _ => 0
  | .node _ left right, b =>
      Fin.addCases (fun i => leafDepth left i + 1) (fun i => leafDepth right i + 1) b

end ServerTree

/-- `def:tree-data`. A root alphabet, and one polynomial, pair of dictionaries and table
degree bound at each level. The conditions on these data are `LevelData.Valid`. -/
structure LevelData (r : ℕ) where
  /-- The alphabet `Σ₀` at the root. -/
  RootAlphabet : Type
  [rootFintype : Fintype RootAlphabet]
  /-- The number of positions `w_(ℓ)` at level `ℓ`. -/
  width : Fin r → ℕ
  /-- The polynomial `F_ℓ` on `w_(ℓ)` positions. -/
  design : (ℓ : Fin r) → MLPoly (Fin (width ℓ))
  /-- The query dictionary `U_(ℓ)`. -/
  queryDictionary : (ℓ : Fin r) → Finset (Finset (Fin (width ℓ)))
  /-- The answer dictionary `A_(ℓ)`. -/
  answerDictionary : (ℓ : Fin r) → Finset (Finset (Fin (width ℓ)))
  /-- The table degree bound `d_(ℓ)`. -/
  degree : Fin r → ℕ

namespace LevelData

variable {r : ℕ}

/-- `def:tree-data`. The depth is positive, the root alphabet has at least two letters,
and each level has a design and dictionaries containing its query and answer sets. Every term
has an entry and the number of its entries is at most `d_(ℓ)`. The positive bound `d_(ℓ)`
is at most the width of the next level when there is one. -/
def Valid (L : LevelData r) : Prop :=
  1 ≤ r ∧ 2 ≤ @Fintype.card L.RootAlphabet L.rootFintype ∧
    ∀ ℓ : Fin r,
      IsDesign (L.design ℓ) ∧ (L.design ℓ).querySets ⊆ L.queryDictionary ℓ ∧
      (L.design ℓ).answerSets ⊆ L.answerDictionary ℓ ∧ 1 ≤ L.degree ℓ ∧
      (∀ m ∈ (L.design ℓ).terms, m.2.Nonempty) ∧ (L.design ℓ).HasTableDegree (L.degree ℓ) ∧
      ∀ h : ℓ.val + 1 < r, L.degree ℓ ≤ L.width ⟨ℓ.val + 1, h⟩

/-- `def:tree-data`. The alphabet `Σ_ℓ` consists of the root letters at level zero, and
at a successor level of pairs of a query set and a word on that set over the previous alphabet. -/
def Alphabet (L : LevelData r) : (ℓ : ℕ) → ℓ ≤ r → Type
  | 0, _ => L.RootAlphabet
  | ℓ + 1, h => TableCoordinate (L.Alphabet ℓ (Nat.le_of_succ_le h)) (L.queryDictionary ⟨ℓ, h⟩)

/-- `def:tree-data`. Each alphabet is finite, using the given enumeration at the root. -/
instance alphabetFintype (L : LevelData r) :
    (ℓ : ℕ) → (h : ℓ ≤ r) → Fintype (L.Alphabet ℓ h)
  | 0, _ => L.rootFintype
  | ℓ + 1, h =>
      letI := L.alphabetFintype ℓ (Nat.le_of_succ_le h)
      inferInstanceAs (Fintype
        (TableCoordinate (L.Alphabet ℓ (Nat.le_of_succ_le h)) (L.queryDictionary ⟨ℓ, h⟩)))

/-- `def:tree-data`. The number of letters `q_ℓ = |Σ_ℓ|`. -/
def alphabetSize (L : LevelData r) (ℓ : ℕ) (h : ℓ ≤ r) : ℕ :=
  Fintype.card (L.Alphabet ℓ h)

/-- `def:tree-data`. The query count `U_ℓ = cost_{q_ℓ}(U_(ℓ))`. -/
def queryCount (L : LevelData r) (ℓ : Fin r) : ℕ :=
  cost (L.alphabetSize ℓ (Nat.le_of_lt ℓ.isLt)) (L.queryDictionary ℓ)

/-- `def:tree-data`. The answer count `V_ℓ = cost_{q_ℓ}(A_(ℓ))`. -/
def answerCount (L : LevelData r) (ℓ : Fin r) : ℕ :=
  cost (L.alphabetSize ℓ (Nat.le_of_lt ℓ.isLt)) (L.answerDictionary ℓ)

/-- `def:tree-data`. The component count `M_ℓ` is the product of the answer counts
at levels with index less than `ℓ`, so `M₀ = 1`. -/
def componentCount (L : LevelData r) (ℓ : ℕ) (h : ℓ ≤ r) : ℕ :=
  ∏ j : Fin ℓ, L.answerCount ⟨j.val, j.isLt.trans_le h⟩

/-- The construction of `prop:tree-scheme` (`lem:subtree-scheme` and the proof of `prop:fork`):
the number of seed bits of the scheme on the subtree `T` placed at depth `ℓ`. An internal node
at depth `ℓ < r` runs the scheme of `F_ℓ` with `M_ℓ` components, whose seed is its table
families, `M_ℓ U_ℓ` bits; the seeds of the nodes are independent, and a leaf draws none. -/
def treeSeedBits (L : LevelData r) : ServerTree → ℕ → ℕ
  | .nil, _ => 0
  | .node _ left right, ℓ =>
      (if h : ℓ < r then L.componentCount ℓ h.le * L.queryCount ⟨ℓ, h⟩ else 0) +
        L.treeSeedBits left (ℓ + 1) + L.treeSeedBits right (ℓ + 1)

end LevelData

/-- `def:tree-data`. The selector of a table family takes the letter `(u, γ)` to
the table entry `Y_u(γ)`. The family is already indexed by those letters. -/
def tableSelector {Alphabet X : Type} {U : Finset (Finset X)}
    (Y : TableCoordinate Alphabet U → F2) : TableCoordinate Alphabet U → F2 :=
  fun c => Y c

/-- `lem:stage-level-data`. The first stage `J` whose width `2^(J+1) - 1` is at least
`log₂ n`. The two upper logarithms give the least exponent `J+1` with
`2^(J+1) ≥ ⌈log₂ n⌉ + 1` when `n ≥ 2`. -/
def firstTreeStage (n : ℕ) : ℕ :=
  Nat.clog 2 (Nat.clog 2 n + 1) - 1

/-- `lem:stage-level-data`. The stage-design conditions on `G_j` from `thm:stages`. -/
def IsStageDesign (j : ℕ) (G : MLPoly (Fin (2 ^ (j + 1) - 1))) : Prop :=
  IsDesign G ∧ G.HasQueryCap (1 + 64 * j) ∧ G.HasAnswerCap (64 * (j + 1)) ∧
    G.HasTableDegree (stageTableDegree j)

open Finset in
/-- `lem:stage-level-data`. Stage level data of depth `r` use the binary alphabet at the
root and stage `J + 10ℓ` at level `ℓ`. Terms with no entries are deleted. The dictionaries
contain every set of size at most the respective cap. -/
noncomputable def stageLevelData (J r : ℕ)
    (G : (ℓ : Fin r) → MLPoly (Fin (2 ^ (J + 10 * ℓ.val + 1) - 1))) : LevelData r where
  RootAlphabet := F2
  width ℓ := 2 ^ (J + 10 * ℓ.val + 1) - 1
  design ℓ := (G ℓ).sumTerms fun m => m.2.Nonempty
  queryDictionary ℓ := univ.filter fun s => s.card ≤ 1 + 64 * (J + 10 * ℓ.val)
  answerDictionary ℓ := univ.filter fun s => s.card ≤ 64 * (J + 10 * ℓ.val + 1)
  degree ℓ := stageTableDegree (J + 10 * ℓ.val)

namespace Scheme

/-- `prop:fork`. The servers indexed by `e` have the same query lengths, answer lengths
and answer algorithms as the child scheme. The length equalities identify bit positions. -/
def InheritsAnswers {DB Tgt Val ChildTgt ChildVal : Type} {s s' : ℕ}
    (Q : Scheme DB Tgt Val s) (P : Scheme DB ChildTgt ChildVal s') (e : Fin s' ↪ Fin s) : Prop :=
  ∀ b : Fin s', ∃ (hq : Q.qlen (e b) = P.qlen b) (ha : Q.alen (e b) = P.alen b),
    ∀ db (q : Bits (P.qlen b)) j,
      Q.answer (e b) db (fun k => q (Fin.cast hq k)) (Fin.cast ha.symm j) = P.answer b db q j

end Scheme

namespace LevelData

open Classical in
/-- `prop:tree-scheme`(1). The leaf at depth `ℓ+1` uses `M_ℓ` components. Numbering the
coordinates of its query and answer strings identifies its answer with the componentwise
design answer for `F_ℓ`. Its full-width component arrays are linear images of `ξ(DB)`. -/
def LeafAnswers {r D s : ℕ} {DB Tgt Val : Type} (L : LevelData r)
    (ξ : DB → (Fin D → L.RootAlphabet) → F2) (P : Scheme DB Tgt Val s) (b : Fin s)
    (ℓ : Fin r) : Prop :=
  let h := Nat.le_of_lt ℓ.isLt
  let I := Fin (L.componentCount ℓ h)
  let Alphabet := L.Alphabet ℓ h
  let Query := TableCoordinate Alphabet (L.queryDictionary ℓ)
  let Answer := TableCoordinate Alphabet (L.answerDictionary ℓ)
  P.qlen b = L.componentCount ℓ h * L.queryCount ℓ ∧
  P.alen b = L.componentCount ℓ h * L.answerCount ℓ ∧
  ∃ (queryCoord : (I × Query) ≃ Fin (P.qlen b)) (answerCoord : (I × Answer) ≃ Fin (P.alen b))
    (arrays : ((Fin D → L.RootAlphabet) → F2) →ₗ[F2]
      ProductArrays Alphabet (L.width ℓ) I),
    ∀ db q κ a, P.answer b db q (answerCoord (κ, a)) =
      designAnswer (L.design ℓ) (arrays (ξ db) κ) (fun u => q (queryCoord (κ, u))) a

end LevelData

end DesignPIR
