import DesignPIR.Lib.TwoBuild.Encodings
import DesignPIR.Lib.Summaries.TraceInjective

/-! # Addresses of the padded tabulation -/

namespace DesignPIR.Lib.TwoBuild

open Summaries

/-- Read low-first Boolean digits as an integer. -/
def listCode (x : List Bool) : ℕ := Nat.ofDigits 2 (x.map Bool.toNat)

private theorem bool_digits_lt_two (x : List Bool) : ∀ d ∈ x.map Bool.toNat, d < 2 := by
  intro d hd
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
  cases b <;> decide

private theorem listCode_lt (x : List Bool) : listCode x < 2 ^ x.length := by
  simpa only [listCode, List.length_map] using
    Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2) (bool_digits_lt_two x)

private theorem listCode_inj_of_length_eq {x y : List Bool} (hlen : x.length = y.length)
    (h : listCode x = listCode y) : x = y := by
  have hinj : Function.Injective Bool.toNat := by
    intro a b
    cases a <;> cases b <;> simp
  apply List.map_injective_iff.mpr hinj
  exact Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2) (by simpa only [List.length_map])
    (bool_digits_lt_two x) (bool_digits_lt_two y) h

private theorem pathCode_fits (j jStar : ℕ) (h : 1 ≤ jStar) :
    pathCodeLength j jStar ≤ truncationConstant jStar * truncationBlocks j jStar := by
  have ht : 440 ≤ truncationConstant jStar := by
    unfold truncationConstant
    nlinarith
  have hsmall : truncationConstant jStar / 5 + 6 ≤ truncationConstant jStar := by omega
  exact (pathCodeLength_le j jStar).trans (Nat.mul_le_mul_right _ hsmall)

/-- The path code is the high field and the shared word is the low field.
Each field is extended by zeroes to its prescribed width. -/
noncomputable def pairAddress {Alphabet : Type} {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (hjStar : 1 ≤ jStar) (hLabels : labels.Valid)
    (hpath : Function.Injective (pathCode construction))
    (letterBits : ℕ) (encode : Alphabet ↪ Fin (2 ^ letterBits)) :
    TabulationPair Alphabet labels ↪ Fin (tabulationPairBound j jStar (2 ^ letterBits)) := by
  let d := truncationBlocks j jStar
  let path (η : Fin labels.count) : Fin (2 ^ (truncationConstant jStar * d)) :=
    ⟨listCode (pathCode construction η), (listCode_lt _).trans_le
      (Nat.pow_le_pow_right (by decide) (by simpa only [length_pathCode] using pathCode_fits j jStar hjStar))⟩
  let shared (p : TabulationPair Alphabet labels) : Fin ((2 ^ letterBits) ^ ((2 * jStar + 3) * d)) :=
    ⟨listCode (sharedWordCode letterBits encode p), (listCode_lt _).trans_le (by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [length_sharedWordCode]
      rw [mul_comm letterBits]
      exact Nat.mul_le_mul_right _ (hLabels.path_valid p.1).shared_card_le)⟩
  refine ⟨fun p => finProdFinEquiv (path p.1, shared p), ?_⟩
  intro p p' heq
  have hfields := finProdFinEquiv.injective heq
  have hpathCode := listCode_inj_of_length_eq (by simp only [length_pathCode])
    (congrArg (fun x => x.1.val) hfields)
  have hη : p.1 = p'.1 := hpath hpathCode
  have hsharedCode := listCode_inj_of_length_eq (by simp only [length_sharedWordCode, hη])
    (congrArg (fun x => x.2.val) hfields)
  apply pairCode_injective construction encode.injective hpath
  unfold pairCode
  rw [hpathCode, hsharedCode]

/-- Numeric pair address with the prescribed padded fields. -/
theorem pairAddress_val {Alphabet : Type} {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hjStar : 1 ≤ jStar) (hLabels : labels.Valid)
    (hpath : Function.Injective (pathCode construction)) (letterBits : ℕ)
    (encode : Alphabet ↪ Fin (2 ^ letterBits)) (p : TabulationPair Alphabet labels) :
    (pairAddress construction hjStar hLabels hpath letterBits encode p).val =
      listCode (sharedWordCode letterBits encode p) +
        (2 ^ letterBits) ^ ((2 * jStar + 3) * truncationBlocks j jStar) *
          listCode (pathCode construction p.1) := rfl

/-- A tuple of fixed-width summaries places its first block in the highest field. -/
def summaryTupleCode (d width : ℕ) : (Fin d → Bits width) ≃ Fin (2 ^ (d * width)) :=
  (Equiv.arrowCongr (Fin.revPerm) bitCode).trans
    ((radixCode (2 ^ width) d).trans (finCongr (by rw [← pow_mul, mul_comm width d])))

/-- Numeric offset inside a region, with terminal blocks in the path's order. -/
theorem summaryTupleCode_val (d width : ℕ) (h : Fin d → Bits width) :
    (summaryTupleCode d width h).val =
      ∑ i : Fin d, (bitCode (h (Fin.rev i))).val * (2 ^ width) ^ (i : ℕ) := by
  change (radixCode (2 ^ width) d (fun i => bitCode (h (Fin.rev i)))).val = _
  rw [radixCode_val]

/-- The pair address selects a region and concatenated summaries select a bit within it. -/
noncomputable def tabulationAddress {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (letterBits : ℕ)
    (pair : TabulationPair Alphabet labels ↪ Fin (tabulationPairBound j jStar (2 ^ letterBits))) :
    TabulationAddress Alphabet labels ↪
      Fin (tabulationPairBound j jStar (2 ^ letterBits) *
        2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet))) :=
  (pair.prodMap (summaryTupleCode _ _).toEmbedding).trans finProdFinEquiv.toEmbedding

theorem tabulationAddress_val {Alphabet : Type} [Fintype Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (letterBits : ℕ)
    (pair : TabulationPair Alphabet labels ↪ Fin (tabulationPairBound j jStar (2 ^ letterBits)))
    (addr : TabulationAddress Alphabet labels) :
    (tabulationAddress letterBits pair addr).val =
      (summaryTupleCode _ _ addr.2).val +
        2 ^ (truncationBlocks j jStar * summaryLength jStar (Fintype.card Alphabet)) * (pair addr.1).val := rfl

end DesignPIR.Lib.TwoBuild
