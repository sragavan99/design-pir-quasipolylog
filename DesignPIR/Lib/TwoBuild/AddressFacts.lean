import DesignPIR.Lib.TwoBuild.Binary
import DesignPIR.Lib.TwoBuild.Construction

/-! # Numerical formulas for the fixed two-server storage addresses -/

namespace DesignPIR.Lib.TwoBuild

open Summaries

/-- The right operand occupies the higher bits in a low-first digit list. -/
theorem listCode_append (x y : List Bool) :
    listCode (x ++ y) = listCode x + 2 ^ x.length * listCode y := by
  simp only [listCode, List.map_append, Nat.ofDigits_append, List.length_map]

theorem listCode_ofFn {m : ℕ} (f : Fin m → Bool) :
    listCode (List.ofFn f) = (bitCode (fun i => if f i then 1 else 0)).val := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, listCode, List.map_nil, Nat.ofDigits_nil, bitCode_val,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    rw [List.ofFn_succ]
    change (f 0).toNat + 2 * listCode (List.ofFn (fun i => f i.succ)) =
      (if f 0 then (1 : F2) else 0).val +
        2 * (bitCode (fun i => if f i.succ then 1 else 0)).val
    rw [ih]
    cases f 0 <;> rfl

/-- A fixed-width field contains the given number reduced modulo the field width. -/
theorem listCode_binaryDigits (width value : ℕ) :
    listCode (binaryDigits width value) = value % 2 ^ width := by
  let u : Fin (2 ^ width) := ⟨value % 2 ^ width, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have hu : bitCode.symm u = fun i => if value.testBit i.val then 1 else 0 := by
    funext i
    rw [bitCode_symm_apply]
    change (if (value % 2 ^ width).testBit i.val then (1 : F2) else 0) = _
    simp only [Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and]
  rw [binaryDigits, listCode_ofFn, ← hu, Equiv.apply_symm_apply]

theorem listCode_binaryDigits_of_lt {width value : ℕ} (h : value < 2 ^ width) :
    listCode (binaryDigits width value) = value := by
  rw [listCode_binaryDigits, Nat.mod_eq_of_lt h]

private theorem listCode_flatten_digits (letterBits : ℕ) {m : ℕ} (f : Fin m → Fin (2 ^ letterBits)) :
    listCode ((List.ofFn (fun i => binaryDigits letterBits (f i).val)).flatten) =
      (radixCode (2 ^ letterBits) m f).val := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.flatten_nil, listCode, List.map_nil, Nat.ofDigits_nil,
      radixCode_val, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, listCode_append, length_binaryDigits,
      listCode_binaryDigits_of_lt (f 0).isLt, ih]
    rfl

/-- The code of the shared word is a number in base the alphabet size, with letters read
at the shared positions in increasing order. -/
theorem listCode_sharedWordCode {Alphabet : Type} {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (letterBits : ℕ) (encode : Alphabet → Fin (2 ^ letterBits))
    (p : TabulationPair Alphabet labels) :
    listCode (sharedWordCode letterBits encode p) =
      (radixCode (2 ^ letterBits) (labels.path p.1).sharedPositions.card
        (fun i => encode (p.2 ((labels.path p.1).sharedPositions.orderIsoOfFin rfl i)))).val :=
  listCode_flatten_digits letterBits _

/-- The numeric address of a used bit is its pair region followed by the summary offset. -/
theorem canonicalAddress_val {j jStar : ℕ} (hjStar : 1 ≤ jStar)
    (hj : jStar < j) (T : Truncation j jStar) (addr : TabulationAddress F2 T.labels) :
    (canonicalAddress hjStar hj T addr).val =
      (summaryTupleCode _ _ addr.2).val +
        2 ^ (truncationBlocks j jStar * summaryLength jStar 2) *
          (listCode (sharedWordCode 1 binaryLetter addr.1) +
            2 ^ ((2 * jStar + 3) * truncationBlocks j jStar) *
              listCode (pathCode T.construction addr.1.1)) := by
  let pair := pairAddress T.construction hjStar T.dataValid.labels_valid
    (pathCode_injective T.construction hj T.usesNodes) 1 binaryLetter.toEmbedding
  change (tabulationAddress 1 pair addr).val = _
  rw [tabulationAddress_val]
  change _ + _ * (pairAddress T.construction hjStar T.dataValid.labels_valid
    (pathCode_injective T.construction hj T.usesNodes) 1 binaryLetter.toEmbedding addr.1).val = _
  simp only [pairAddress_val, ZMod.card, pow_one]
  rfl

end DesignPIR.Lib.TwoBuild
