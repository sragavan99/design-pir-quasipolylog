import DesignPIR.Lib.TwoServers.CanonicalContributions
import DesignPIR.Lib.TwoServers.SharedCode
import DesignPIR.Lib.Summaries.FieldLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Split a candidate pair into its packed path code and shared-word code -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries

/-- Split the pair code in register 0 at the shared width in register 1.
Register 3 holds the path code and 4 the compact shared word on return.
Register 2 holds the constant 1 and register 5 is scratch. -/
def pairSplitCode : Code Basis.standard 6 :=
  .seq (.op (Op.bin .shiftLeft 5 2 1)) <|
  .seq (.op (Op.bin .sub 5 5 2)) <|
  .seq (.op (Op.bin .and 4 0 5))
       (.op (Op.bin .shiftRight 3 0 1))

/-- The high and low fields are obtained in four instructions at any fitting word width. -/
theorem pairSplitCode_exec {W : ℕ} {x : Data 6}
    (hone : x.regs 2 = 1) (hbits : Fits W (2 ^ x.regs 1)) (hidx : Fits W (x.regs 0)) :
    ∃ y, Exec W pairSplitCode x y 4 ∧
      y.regs 3 = x.regs 0 / 2 ^ x.regs 1 ∧ y.regs 4 = x.regs 0 % 2 ^ x.regs 1 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.mem = x.mem := by
  have hmask : Fits W (2 ^ x.regs 1 - 1) := hbits.of_le (Nat.sub_le ..)
  have hsub : 1 ≤ 2 ^ x.regs 1 := Nat.one_le_two_pow
  have hlow := hidx.of_le (Nat.mod_le (x.regs 0) (2 ^ x.regs 1))
  have hhigh := hidx.of_le (Nat.div_le_self (x.regs 0) (2 ^ x.regs 1))
  unfold pairSplitCode
  wram_exec [hone, Nat.shiftLeft_eq, one_mul, hbits, hmask, hsub, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, hlow, hhigh]
  simp [Data.set]

/-- A valid numerical pair uses exactly the encoded shared word as the low field. -/
theorem canonicalPairIndex_fields {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) (p : TabulationPair F2 T.labels) :
    let r := 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar)
    (canonicalPairIndex hjStar hj T p).val % r =
      TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter p) ∧
    (canonicalPairIndex hjStar hj T p).val / r =
      TwoBuild.listCode (pathCode T.construction p.1) := by
  let w := (2 * jStar + 3) * truncationBlocks J jStar
  let shared := TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter p)
  let path := TwoBuild.listCode (pathCode T.construction p.1)
  have hl : shared < 2 ^ w := by
    have hlen : (sharedWordCode 1 TwoBuild.binaryLetter p).length ≤ w := by
      rw [length_sharedWordCode, Nat.mul_one]
      exact (T.dataValid.labels_valid.path_valid p.1).shared_card_le
    unfold shared TwoBuild.listCode
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right Nat.zero_lt_two hlen)
    rw [← List.length_map (f := Bool.toNat)]
    apply Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2)
    intro v hv
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    cases b <;> decide
  have hidx : (canonicalPairIndex hjStar hj T p).val = shared + 2 ^ w * path := by
    change (TwoBuild.pairAddress T.construction hjStar T.dataValid.labels_valid
      (pathCode_injective T.construction hj T.usesNodes) 1 TwoBuild.binaryLetter.toEmbedding p).val = _
    rw [TwoBuild.pairAddress_val]
    rfl
  change (canonicalPairIndex hjStar hj T p).val % 2 ^ w = shared ∧
    (canonicalPairIndex hjStar hj T p).val / 2 ^ w = path
  rw [hidx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hl, zero_add]
  exact ⟨rfl, rfl⟩

/-- The quotient and remainder uniquely identify an enumerated pair. -/
theorem canonicalPairAt_eq_of_fields {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) (k : Fin (scannedPairs J jStar)) (p : TabulationPair F2 T.labels)
    (hPath : k.val / 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) =
      TwoBuild.listCode (pathCode T.construction p.1))
    (hWord : k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) =
      TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter p)) :
    pairAt (canonicalPairIndex hjStar hj T) k = some p := by
  let radix := 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar)
  let i := canonicalPairIndex hjStar hj T p
  obtain ⟨hiWord, hiPath⟩ := canonicalPairIndex_fields hjStar hj T p
  have hIndex : i = k := Fin.ext (by
    calc
      i.val = i.val / radix * radix + i.val % radix := (Nat.div_add_mod' _ _).symm
      _ = k.val / radix * radix + k.val % radix := by
        rw [show i.val / radix = k.val / radix from hiPath.trans hPath.symm,
          show i.val % radix = k.val % radix from hiWord.trans hWord.symm]
      _ = k.val := Nat.div_add_mod' _ _)
  exact hIndex ▸ pairAt_apply _ p

/-- A candidate denotes a pair exactly when its path is canonical and its shared word fits
in the positions of that path. -/
theorem canonicalPairAt_isSome_iff {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) (k : Fin (scannedPairs J jStar)) :
    let radix := 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar)
    (pairAt (canonicalPairIndex hjStar hj T) k).isSome ↔
      ∃ η : Fin T.labels.count, k.val / radix = TwoBuild.listCode (pathCode T.construction η) ∧
        k.val % radix < 2 ^ (T.labels.path η).sharedPositions.card := by
  classical
  dsimp only
  constructor
  · intro h
    rw [pairAt] at h
    split at h
    next hIndex =>
      obtain ⟨p, rfl⟩ := hIndex
      obtain ⟨hWord, hPath⟩ := canonicalPairIndex_fields hjStar hj T p
      refine ⟨p.1, hPath, ?_⟩
      rw [hWord, shared_pair_word_eq]
      exact Fin.isLt _
    next => contradiction
  · rintro ⟨η, hPath, hWord⟩
    let code := TwoBuild.wordCode TwoBuild.binaryLetter (T.labels.path η).sharedPositions
    let gamma : Fin (2 ^ (T.labels.path η).sharedPositions.card) := ⟨_, hWord⟩
    let p : TabulationPair F2 T.labels := ⟨η, code.symm gamma⟩
    have h := canonicalPairAt_eq_of_fields hjStar hj T k p hPath (by
      rw [shared_pair_word_eq]
      exact (congrArg Fin.val (code.apply_symm_apply gamma)).symm)
    rw [h]
    rfl

/-- A binary field no wider than the hardware word is packed as that word. -/
theorem pack_binaryDigits_single {W width value : ℕ}
    (hwidth : 0 < width) (hW : width ≤ W) (hv : value < 2 ^ width) :
    pack W (bitsOfList (binaryDigits width value)) = [value] := by
  have hWpos := hwidth.trans_le hW
  have hlen : (pack W (bitsOfList (binaryDigits width value))).length = 1 := by
    rw [length_pack hWpos, length_binaryDigits]
    rcases hW.eq_or_lt with rfl | h
    · simp [packedWordCount, Nat.div_self hwidth]
    · simp [packedWordCount, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, hwidth.ne']
  apply List.ext_get (by simpa only [List.length_cons, List.length_nil] using hlen)
  intro k hk hsingle
  have hz : k = 0 := by rw [hlen] at hk; omega
  subst k
  change (pack W (bitsOfList (binaryDigits width value)))[0] = value
  rw [get_elem_pack _ _ hk]
  have hChunk : chunkBits W (bitsOfList (binaryDigits width value)) 0 = bitsOfWord W value := by
    funext i
    simp only [chunkBits, zero_mul, zero_add, bitsOfWord]
    by_cases hi : i.val < width
    · rw [dite_eq_left (by simpa only [length_binaryDigits] using hi)]
      simp only [bitsOfList, binaryDigits, List.getElem_ofFn, test_bit_eq_decide_word_bit]
      have hbit := word_bit_lt value i.val
      have hf : wordBit value i.val = 0 ∨ wordBit value i.val = 1 := by omega
      rcases hf with h | h <;> simp [h, Bool.toNat]
    · rw [dite_eq_right (by simpa only [length_binaryDigits] using hi)]
      have hbit : wordBit value i.val = 0 := by
        rw [word_bit_eq_div_mod, Nat.div_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
          Nat.zero_mod]
      simp [hbit]
  rw [hChunk, word_of_bits_bits_of_word _ _ (hv.trans_le (Nat.pow_le_pow_right two_pos hW))]

end DesignPIR.Lib.TwoServers
