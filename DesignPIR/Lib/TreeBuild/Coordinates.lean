import DesignPIR.Lib.TreeClient.Coordinates

/-! Ordered coordinates of the client, and binary encodings of the tree alphabets. -/

namespace DesignPIR.Lib.TreeBuild

/-- The cap on the degree of selectors at a given depth. -/
def selectorDegree (jStar level : ℕ) : ℕ :=
  if level = 0 then 1 else 2 ^ jStar

theorem selectorDegree_pos (jStar level : ℕ) : 1 ≤ selectorDegree jStar level := by
  unfold selectorDegree
  split
  · rfl
  · exact Nat.one_le_two_pow

theorem selectorDegree_le (jStar level : ℕ) : selectorDegree jStar level ≤ 2 ^ jStar := by
  unfold selectorDegree
  split
  · exact Nat.one_le_two_pow
  · rfl

/-- The actual target-vector sizes when all capped subsets are used. -/
def targetLength (J jStar : ℕ) : ℕ → ℕ
  | 0 => lagrangeWidth J
  | level + 1 =>
    TreeClient.maskLength (targetLength J jStar level)
      (selectorDegree jStar level * lagrangeQueryCap (J - level * jStar))

/-- The actual output-vector sizes when all capped subsets are used. -/
def outputCount (J jStar : ℕ) : ℕ → ℕ
  | 0 => 1
  | level + 1 =>
    outputCount J jStar level * TreeClient.maskLength (targetLength J jStar level)
      (selectorDegree jStar level * (J - level * jStar))

/-- Renaming positions preserves the cap of a masked coordinate. -/
def renameMask {X Y : Type} (position : X ≃ Y) (e k : ℕ) :
    MaskCoordinate X e k ≃ MaskCoordinate Y e k where
  toFun s := ⟨s.val.map position.toEmbedding, by simpa using s.property⟩
  invFun s := ⟨s.val.map position.symm.toEmbedding, by simpa using s.property⟩
  left_inv s := by
    apply Subtype.ext
    change (s.val.map position.toEmbedding).map position.symm.toEmbedding = s.val
    have h : position.toEmbedding.trans position.symm.toEmbedding = Function.Embedding.refl X :=
      Function.Embedding.ext (fun x => position.symm_apply_apply x)
    rw [Finset.map_map, h, Finset.map_refl]
  right_inv s := by
    apply Subtype.ext
    change (s.val.map position.symm.toEmbedding).map position.toEmbedding = s.val
    have h : position.symm.toEmbedding.trans position.toEmbedding = Function.Embedding.refl Y :=
      Function.Embedding.ext (fun y => position.apply_symm_apply y)
    rw [Finset.map_map, h, Finset.map_refl]

/-- Enumerate the capped subsets of the numbered positions by size and then colex. -/
noncomputable def maskCoord {X : Type} {N : ℕ} (position : X ≃ Fin N) (e k : ℕ) :
    MaskCoordinate X e k ≃ Fin (TreeClient.maskLength N (e * k)) :=
  (renameMask position e k).trans (TreeClient.maskCoord N e k)

/-- Enumerate the masked outputs by the original output, then the capped position subset. -/
noncomputable def outputCoord {X O : Type} {N R : ℕ} (position : X ≃ Fin N)
    (output : O ≃ Fin R) (e k : ℕ) :
    O × MaskCoordinate X e k ≃ Fin (R * TreeClient.maskLength N (e * k)) :=
  (output.prodCongr (maskCoord position e k)).trans finProdFinEquiv

/-- The binary alphabet's natural encoding. -/
def rootLetterCoord : F2 ≃ Fin (2 ^ 1) :=
  (ZMod.finEquiv 2).symm.toEquiv

/-- The terminal word alphabet stores its letters in block order, low letter first. -/
noncomputable def childLetterCoord {Alphabet : Type} {m jStar : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m)) :
    (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ (m * lagrangeWidth jStar)) :=
  ((Equiv.arrowCongr (Equiv.refl _) letter).trans finFunctionFinEquiv).trans
    (finCongr (pow_mul 2 m (lagrangeWidth jStar)).symm)

theorem childLetterCoord_val {Alphabet : Type} {m jStar : ℕ} (letter : Alphabet ≃ Fin (2 ^ m))
    (σ : Fin (lagrangeWidth jStar) → Alphabet) :
    (childLetterCoord letter σ).val = ∑ i, (letter (σ i)).val * (2 ^ m) ^ (i : ℕ) := by
  change (finFunctionFinEquiv (fun i => letter (σ i))).val = _
  rw [finFunctionFinEquiv_apply]

/-- Split the seed in preorder into the node mask and the independent child seeds. -/
def splitSeed {Q : Type} {q : ℕ} (query : Q ≃ Fin q) (leftLength rightLength : ℕ) :
    Bits (q + (leftLength + rightLength)) ≃ (Q → F2) × Bits leftLength × Bits rightLength :=
  (Fin.appendEquiv q (leftLength + rightLength)).symm.trans
    ((Equiv.arrowCongr query.symm (Equiv.refl F2)).prodCongr
      (Fin.appendEquiv leftLength rightLength).symm)

theorem splitSeed_mask {Q : Type} {q : ℕ} (query : Q ≃ Fin q) (m n : ℕ)
    (ω : Bits (q + (m + n))) (s : Q) :
    (splitSeed query m n ω).1 s = ω (Fin.castAdd (m + n) (query s)) := rfl

theorem splitSeed_left {Q : Type} {q : ℕ} (query : Q ≃ Fin q) (m n : ℕ)
    (ω : Bits (q + (m + n))) (s : Fin m) :
    (splitSeed query m n ω).2.1 s = ω (Fin.natAdd q (Fin.castAdd n s)) := rfl

theorem splitSeed_right {Q : Type} {q : ℕ} (query : Q ≃ Fin q) (m n : ℕ)
    (ω : Bits (q + (m + n))) (s : Fin n) :
    (splitSeed query m n ω).2.2 s = ω (Fin.natAdd q (Fin.natAdd m s)) := rfl

end DesignPIR.Lib.TreeBuild
