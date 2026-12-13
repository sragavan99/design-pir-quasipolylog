import DesignPIR.Lib.TwoBuild.Address
import DesignPIR.Lib.TwoServers.Bounds
import DesignPIR.Lib.DepirTwo.Scheme

/-! # The numeric enumeration of the two-server tabulation probes -/

namespace DesignPIR.Lib.TwoServers

open Finset Summaries

private theorem listCode_lt (x : List Bool) : TwoBuild.listCode x < 2 ^ x.length := by
  unfold TwoBuild.listCode
  rw [← List.length_map (f := Bool.toNat)]
  apply Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2)
  intro d hd
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
  cases b <;> decide

/-- The numerical index of a used pair lies in the scanned prefix of the padded pair space.
The prefix drops the zero padding on the most significant path-code field. -/
theorem pairAddress_lt_scannedPairs {J jStar : ℕ} {labels : TruncationLabels J jStar}
    (C : TruncationConstruction labels) (hjStar : 1 ≤ jStar) (hLabels : labels.Valid)
    (hpath : Function.Injective (pathCode C)) (p : TabulationPair F2 labels) :
    (TwoBuild.pairAddress C hjStar hLabels hpath 1 TwoBuild.binaryLetter.toEmbedding p).val <
      scannedPairs J jStar := by
  let sharedWidth := (2 * jStar + 3) * truncationBlocks J jStar
  let shared := TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter.toEmbedding p)
  let path := TwoBuild.listCode (pathCode C p.1)
  have hs : shared < 2 ^ sharedWidth := by
    apply (listCode_lt _).trans_le
    apply Nat.pow_le_pow_right (by decide)
    rw [length_sharedWordCode, Nat.mul_one]
    exact (hLabels.path_valid p.1).shared_card_le
  have hp : path < 2 ^ pathCodeLength J jStar := by
    simpa only [length_pathCode] using listCode_lt (pathCode C p.1)
  rw [TwoBuild.pairAddress_val]
  change shared + 2 ^ sharedWidth * path < 2 ^ (pathCodeLength J jStar + sharedWidth)
  calc
    _ < 2 ^ sharedWidth + 2 ^ sharedWidth * path := Nat.add_lt_add_right hs _
    _ = 2 ^ sharedWidth * (path + 1) := by ring
    _ ≤ 2 ^ sharedWidth * 2 ^ pathCodeLength J jStar := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [← pow_add, Nat.add_comm sharedWidth]

/-- Inject the valid pairs into the shorter interval that the online server actually scans. -/
noncomputable def scannedPairIndex {J jStar : ℕ} {labels : TruncationLabels J jStar}
    (C : TruncationConstruction labels) (hjStar : 1 ≤ jStar) (hLabels : labels.Valid)
    (hpath : Function.Injective (pathCode C)) : TabulationPair F2 labels ↪ Fin (scannedPairs J jStar) where
  toFun p := ⟨(TwoBuild.pairAddress C hjStar hLabels hpath 1 TwoBuild.binaryLetter.toEmbedding p).val,
    pairAddress_lt_scannedPairs C hjStar hLabels hpath p⟩
  inj' _p _q eq := (TwoBuild.pairAddress C hjStar hLabels hpath 1 TwoBuild.binaryLetter.toEmbedding).injective
    (Fin.ext (congrArg (fun i : Fin (scannedPairs J jStar) => i.val) eq))

open Classical in
/-- The partial inverse of the coding used by the decoder, with unused codes mapped to `none`. -/
noncomputable def pairAt {α β : Type} (code : α ↪ β) (i : β) : Option α :=
  if h : ∃ p, code p = i then some h.choose else none

open Classical in
theorem pairAt_apply {α β : Type} (code : α ↪ β) (p : α) : pairAt code (code p) = some p := by
  let h : ∃ q, code q = code p := ⟨p, rfl⟩
  rw [pairAt, dite_eq_left h, code.injective h.choose_spec]

open Classical in
/-- Scanning every legal index with zero contribution at unused codes gives exactly the sum over
all valid pairs, in any order. -/
theorem sum_pairAt {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M]
    (code : α ↪ β) (value : α → M) :
    (∑ i : β, (pairAt code i).elim 0 value) = ∑ p : α, value p := by
  calc
    _ = ∑ i ∈ (univ : Finset α).map code, (pairAt code i).elim 0 value := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro i _ hnot
      have h : ¬ ∃ p, code p = i := by
        rintro ⟨p, rfl⟩
        exact hnot (Finset.mem_map_of_mem code (mem_univ p))
      rw [pairAt, dite_eq_right h]
      rfl
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun p _ => by rw [pairAt_apply]; rfl

open Classical in
/-- The answer sum for a fixed coordinate, written in the code order used by the online loop. -/
theorem answer_eq_scan {n J jStar : ℕ} {labels : TruncationLabels J jStar}
    {S : BlockSummaryFamily F2 labels} {h : labels.Valid} {P : PreprocessedPIRScheme n 2}
    (layout : DepirTwo.TabulatedSchemeLayout S h P) (C : TruncationConstruction labels)
    (hjStar : 1 ≤ jStar) (hpath : Function.Injective (pathCode C))
    (b : Fin 2) (stored : Bits (P.dlen b)) (q : Bits (P.qlen b))
    (c : TableCoordinate F2 (lagrangeAnswerDictionary J)) :
    P.answer b stored q (layout.answerCoord b c) =
      ∑ i : Fin (scannedPairs J jStar), (pairAt (scannedPairIndex C hjStar h hpath) i).elim 0
        (fun p => if tabulationCoordinate h p = c then
          stored (layout.address b (tabulationReadAddress S (fun u => q (layout.queryCoord b u)) p)) else 0) := by
  rw [layout.answer_eq, Finset.sum_filter, sum_pairAt]

end DesignPIR.Lib.TwoServers
