import DesignPIR.Lib.TwoServers.PackedPairInput
import DesignPIR.Lib.SummariesAlt.TraceDecodeAgreement
import DesignPIR.Lib.SummariesAlt.TraceGeometryAgreement

/-! # Identify the canonical path from the packed candidate -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM Summaries

private theorem pairPathDigits_eq {a b : List Bool} (hlen : a.length = b.length)
    (heq : TwoBuild.listCode a = TwoBuild.listCode b) : a = b := by
  have hd (l : List Bool) : ∀ d ∈ l.map Bool.toNat, d < 2 := by
    intro d hm
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm
    cases v <;> decide
  have hinj : Function.Injective Bool.toNat := by
    intro x y
    cases x <;> cases y <;> simp
  apply List.map_injective_iff.mpr hinj
  exact Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2) (by simpa only [List.length_map])
    (hd a) (hd b) heq

/-- At the nonterminal root, accepting the packed quotient identifies the exact frozen
trace for the geometry writer. -/
theorem canonicalPathCandidate {W H J jStar word : ℕ} {mem : ℕ → ℕ}
    (T : TwoBuild.Truncation J jStar) (hj : jStar < J)
    (hW : 0 < W) (hwidth : pathCodeLength J jStar ≤ W)
    (hword : word < 2 ^ pathCodeLength J jStar) (hm : mem H = word)
    (parsed : DecodedPath) :
    decodePath (fun p c => readField W H p c mem) jStar (J - jStar) 0 none = some parsed ↔
      ∃ η : Fin T.labels.count, word = TwoBuild.listCode (pathCode T.construction η) ∧
        parsed = decodedPathOfTrace (J - jStar) (T.construction.label η).val := by
  let candidate := binaryDigits (pathCodeLength J jStar) word
  have hpack := holds_packedPathWord hj hwidth hword hm
  have hs : Block.HoldsList H (pack W (bitsOfList ([] ++ candidate ++ []))) mem := by
    have he : [] ++ candidate ++ [] = candidate := by simp
    rw [he]
    exact hpack
  have hc : candidate.length = pathCodeLength J jStar := length_binaryDigits ..
  have hdecode := decodePath_packed_candidate T.construction T.valid T.usesNodes
    hj hW [] candidate [] hc hs parsed
  change (decodePath (fun p c => readField W H p c mem) jStar (J - jStar) 0 none = some parsed ↔ _) at hdecode
  rw [hdecode]
  constructor
  · rintro ⟨η, hcode, hparsed⟩
    refine ⟨η, ?_, hparsed⟩
    rw [← hcode]
    exact (TwoBuild.listCode_binaryDigits_of_lt hword).symm
  · rintro ⟨η, hcode, hparsed⟩
    refine ⟨η, pairPathDigits_eq (hc.trans (length_pathCode _ _).symm) ?_, hparsed⟩
    rw [show TwoBuild.listCode candidate = word from TwoBuild.listCode_binaryDigits_of_lt hword, hcode]

/-- The geometry writer's masks are the sets used by the shared-word width test and
coordinate ranker, and its array is in the path's terminal order. -/
theorem canonicalCandidateGeometry {J jStar : ℕ} (T : TwoBuild.Truncation J jStar)
    (η : Fin T.labels.count) :
    let path := T.labels.path η
    let decoded := decodedPathOfTrace (J - jStar) (T.construction.label η).val
    IsPositionMask decoded.answerMask path.answerSet ∧
    IsPositionMask decoded.sharedMask path.sharedPositions ∧
    decoded.geometryWords jStar =
      (List.ofFn fun ν => finsetPositionMask (path.terminalAnswerSet ν)) ++
      (List.ofFn fun ν => List.ofFn fun u => (path.terminalEmbedding ν u).val).flatten := by
  have hmask {n : ℕ} (s : Finset (Fin n)) : IsPositionMask (finsetPositionMask s) s := by
    intro p
    by_cases hm : p ∈ s
    · rw [ite_eq_left hm]
      exact (finsetPositionMask_bit s p).mpr hm
    · rw [ite_eq_right hm]
      have hne : RamKit.wordBit (finsetPositionMask s) p.val ≠ 1 :=
        fun h => hm ((finsetPositionMask_bit s p).mp h)
      have hlt : RamKit.wordBit (finsetPositionMask s) p.val < 2 := RamKit.word_bit_lt ..
      omega
  obtain ⟨ha, hs, hg⟩ := decodedPathOfLabel_geometry T.construction T.valid η
  exact ⟨ha.symm ▸ hmask _, hs.symm ▸ hmask _, hg⟩

/-- A parsed path and a passing shared-word padding check identify the same
candidate pair used by all three server roles. -/
theorem canonicalPairAt_of_path_word {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) (k : Fin (scannedPairs J jStar)) (η : Fin T.labels.count)
    (hPath : k.val / 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) =
      TwoBuild.listCode (pathCode T.construction η))
    (hWord : k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) <
      2 ^ (T.labels.path η).sharedPositions.card) :
    ∃ p, pairAt (canonicalPairIndex hjStar hj T) k = some p ∧ p.1 = η ∧
      k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) =
        TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter p) := by
  let code := TwoBuild.wordCode TwoBuild.binaryLetter (T.labels.path η).sharedPositions
  let gamma : Fin (2 ^ (T.labels.path η).sharedPositions.card) := ⟨_, hWord⟩
  let p : TabulationPair F2 T.labels := ⟨η, code.symm gamma⟩
  have hpword : gamma.val = TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter p) := by
    rw [shared_pair_word_eq]
    exact (congrArg Fin.val (code.apply_symm_apply gamma)).symm
  exact ⟨p, canonicalPairAt_eq_of_fields hjStar hj T k p hPath hpword, rfl, hpword⟩

/-- A failing padding test rejects the same candidate even when its path is valid. -/
theorem canonicalPairAt_none_of_word {J jStar : ℕ} (hjStar : 1 ≤ jStar) (hj : jStar < J)
    (T : TwoBuild.Truncation J jStar) (k : Fin (scannedPairs J jStar)) (η : Fin T.labels.count)
    (hPath : k.val / 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) =
      TwoBuild.listCode (pathCode T.construction η))
    (hWord : ¬ (k.val % 2 ^ ((2 * jStar + 3) * truncationBlocks J jStar) <
      2 ^ (T.labels.path η).sharedPositions.card)) :
    pairAt (canonicalPairIndex hjStar hj T) k = none := by
  cases hp : pairAt (canonicalPairIndex hjStar hj T) k with
  | none => rfl
  | some p =>
    exfalso
    have has : (pairAt (canonicalPairIndex hjStar hj T) k).isSome := by simp [hp]
    obtain ⟨ξ, hξ, hword⟩ := (canonicalPairAt_isSome_iff hjStar hj T k).mp has
    have hsame := (pathCode_injective T.construction hj T.usesNodes) (pairPathDigits_eq
      (by rw [length_pathCode, length_pathCode]) (hξ.symm.trans hPath))
    exact hWord (hsame ▸ hword)

end DesignPIR.Lib.TwoServers
