import DesignPIR.Lib.TwoServers.RegionArray
import DesignPIR.Lib.TwoServers.RegionWorkspace
import DesignPIR.Lib.SummariesAlt.TraceGeometryAgreement

/-! # Prepare the packed input to the two-server region tabulator -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries Tables

/-- The array builder uses the upper 32 registers. -/
def prepRegionArrayBank : Fin 32 → Fin 64 := Fin.natAdd 32

private theorem prepRegionArrayBank_injective : Function.Injective prepRegionArrayBank :=
  Fin.natAdd_injective 32 32

private def prepRegionArraySetupCode (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (.op (.const 32 3)) <|
  .seq (.op (.copy 33 26)) <|
  .seq (.op (.copy 34 27)) <|
  .seq (.op (.copy 35 23)) <|
  .seq (.op (.copy 36 14)) <|
  .seq (.op (.const 37 (lagrangeWidth jStar))) <|
  .seq (.op (.copy 38 10)) <|
  .seq (.op (.const 42 1)) <|
  .seq (.op (.bin .add 39 11 42)) <|
  .seq (.op (.bin .shiftLeft 39 42 39)) <|
  .seq (.op (.bin .sub 39 39 42)) <|
  .seq (.op (.bin .add 40 20 21)) <|
  .seq (.op (.bin .mul 41 36 37))
    (.op (.bin .shiftLeft 41 42 41))

/-- Load the array contract and enumerate terminal words in the verified high-first order. -/
def prepRegionArrayCode (jStar : ℕ) : Code Basis.standard 64 :=
  .seq (prepRegionArraySetupCode jStar) (regionArrayCode.rename prepRegionArrayBank)

def prepRegionArraySteps (W n jStar : ℕ) : ℕ :=
  let d := truncationBlocks (firstTreeStage n) jStar
  let w := lagrangeWidth jStar
  let count := (2 ^ w) ^ d
  12 * lagrangeWidth (firstTreeStage n) + 4 * packedWordCount W count +
    count * (26 * (d * w) + 31) + 41

/-- The packed word count is at most the number of array entries at every positive word width. -/
def prepRegionArrayUniformSteps (n jStar : ℕ) : ℕ :=
  let d := truncationBlocks (firstTreeStage n) jStar
  let w := lagrangeWidth jStar
  let count := (2 ^ w) ^ d
  12 * lagrangeWidth (firstTreeStage n) + 4 * count + count * (26 * (d * w) + 31) + 41

theorem prepRegionArraySteps_le_uniform {W n jStar : ℕ} (hW : 0 < W) :
    prepRegionArraySteps W n jStar ≤ prepRegionArrayUniformSteps n jStar := by
  have hc := packed_word_count_le hW ((2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar)
  dsimp only [prepRegionArraySteps, prepRegionArrayUniformSteps]
  omega

/-- A cutoff-dependent coefficient bounds the array build by the region size times the
number of terminals. -/
theorem prepRegionArrayUniformSteps_le {n jStar : ℕ} (hJ : jStar ≤ firstTreeStage n) :
    prepRegionArrayUniformSteps n jStar ≤
      (12 * (lagrangeWidth jStar + 1) + 26 * lagrangeWidth jStar + 76) *
        (truncationBlocks (firstTreeStage n) jStar * prepRegionBits n jStar) := by
  let J := firstTreeStage n
  let d := truncationBlocks J jStar
  let w := lagrangeWidth jStar
  let count := (2 ^ w) ^ d
  let B := prepRegionBits n jStar
  have hd : 1 ≤ d := Nat.one_le_two_pow
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have hCount : count ≤ B := prepRegion_arrayBits_le n jStar
  have hdB : 1 ≤ d * B := Nat.mul_pos hd hB
  have hBd : B ≤ d * B := Nat.le_mul_of_pos_left _ hd
  have hdd : d ≤ d * B := Nat.le_mul_of_pos_right _ hB
  have hroot : lagrangeWidth J ≤ (w + 1) * d := by
    change lagrangeWidth J ≤ (lagrangeWidth jStar + 1) * 2 ^ (J - jStar)
    have hs : jStar + 1 + (J - jStar) = J + 1 := by omega
    have ht : 2 ^ (jStar + 1) - 1 + 1 = 2 ^ (jStar + 1) :=
      Nat.sub_add_cancel (Nat.two_pow_pos _)
    simp only [lagrangeWidth, ht, ← pow_add, hs]
    exact Nat.sub_le ..
  have hinner : 26 * (d * w) + 31 ≤ (26 * w + 31) * d := by
    calc
      _ ≤ 26 * (d * w) + 31 * d := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _
      _ = _ := by ring
  change 12 * lagrangeWidth J + 4 * count + count * (26 * (d * w) + 31) + 41 ≤ _
  calc
    _ ≤ 12 * ((w + 1) * (d * B)) + 4 * (d * B) + B * ((26 * w + 31) * d) + 41 * (d * B) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (hroot.trans (Nat.mul_le_mul_left _ hdd)))
        (Nat.mul_le_mul_left _ (hCount.trans hBd)))
        (Nat.mul_le_mul hCount hinner)) (Nat.le_mul_of_pos_right _ hdB)
    _ = _ := by ring

/-- Retained geometry and shared-letter data for a valid pair. -/
structure PrepRegionArrayGeometry {n jStar : ℕ}
    {labels : TruncationLabels (firstTreeStage n) jStar} (W : ℕ) (x : Data 64)
    (p : TabulationPair F2 labels) : Prop where
  workspace : DecodedRegionWorkspace W n jStar (x.regs 23) (x.regs 25)
  sharedMaskFits : Fits (lagrangeWidth (firstTreeStage n)) (x.regs 26)
  sharedWordFits : Fits W (x.regs 27)
  sharedMaskBit : ∀ a : Fin (lagrangeWidth (firstTreeStage n)),
    wordBit (x.regs 26) a.val = 1 ↔ a ∈ (labels.path p.1).sharedPositions
  sharedLetterBit : ∀ a : (labels.path p.1).sharedPositions,
    wordBit (depositMask (x.regs 26) (x.regs 27) (lagrangeWidth (firstTreeStage n))).1 a.val.val =
      (p.2 a).val
  terminalPosition : ∀ (ν : Fin (truncationBlocks (firstTreeStage n) jStar)) (u : Fin (lagrangeWidth jStar)),
    x.mem (x.regs 23 + truncationBlocks (firstTreeStage n) jStar + (ν.val * lagrangeWidth jStar + u.val)) =
      ((labels.path p.1).terminalEmbedding ν u).val

private structure PrepRegionArrayRegisters (W n jStar : ℕ) (x : Data 64) (z : Data 32) : Prop where
  databaseBase : z.regs 0 = 3
  sharedMask : z.regs 1 = x.regs 26
  sharedWord : z.regs 2 = x.regs 27
  geometry : z.regs 3 = x.regs 23
  blocks : z.regs 4 = truncationBlocks (firstTreeStage n) jStar
  terminalWidth : z.regs 5 = lagrangeWidth jStar
  databaseLength : z.regs 6 = n
  rootWidth : z.regs 7 = lagrangeWidth (firstTreeStage n)
  output : z.regs 8 = prepRegionArrayBase W n jStar
  count : z.regs 9 = (2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar
  mem : z.mem = x.mem

private theorem prepRegionArraySetupCode_exec {W n jStar : ℕ} {x : Data 64}
    (h : RegionWorkspace W n jStar) (hr : PrepRegisters W n jStar x) :
    ∃ z, Exec W (prepRegionArraySetupCode jStar) x z 14 ∧
      PrepRegionArrayRegisters W n jStar x (z.comap prepRegionArrayBank) ∧
      ∀ r : Fin 64, r.val < 32 → z.regs r = x.regs r := by
  let d := truncationBlocks (firstTreeStage n) jStar
  let w := lagrangeWidth jStar
  have h1 : Fits W 1 := fits_one (by have := h.width_ge; omega)
  have h3 : Fits W 3 := (show Fits 2 3 by decide).mono h.width_ge
  have hroot : Fits W (lagrangeWidth (firstTreeStage n)) :=
    h.rootWidth_le.trans_lt Nat.lt_two_pow_self
  have hrootPow : Fits W (2 ^ (firstTreeStage n + 1)) := by
    have hW := h.width_ge
    have hp := Nat.lt_two_pow_self (n := W - 1)
    have he : W - 1 + 1 = W := by omega
    have hp' : 2 ^ W = 2 ^ (W - 1) * 2 := by rw [← pow_succ, he]
    have hwr := h.rootWidth_le
    unfold lagrangeWidth at hwr
    unfold Fits
    omega
  have hrootShift : Fits W (firstTreeStage n + 1) := hrootPow.of_le Nat.lt_two_pow_self.le
  have hcount : Fits W (2 ^ (d * w)) := by
    rw [Nat.mul_comm, pow_mul]
    exact h.padded_fits.of_le ((prepRegion_arrayBits_le n jStar).trans (prepRegionBits_le_payload n jStar))
  have hsize : Fits W (d * w) := hcount.of_le Nat.lt_two_pow_self.le
  have hterminal : Fits W w := hsize.of_le (Nat.le_mul_of_pos_left _ (by have := h.blocks_ge; omega))
  have hbase : Fits W (prepScratchBase W n jStar + prepRegionBits n jStar) :=
    h.workspace_fits.of_le RegionWorkspace.array_base_le_end
  have hroot' : Fits W (2 ^ (firstTreeStage n + 1) - 1) := hroot
  unfold prepRegionArraySetupCode
  wram_exec [hr.blocks_eq, hr.count_eq, hr.stage_eq, hr.scratch_eq, hr.regionBits_eq, h1, h3,
    hterminal, hrootShift, hrootPow, hroot', hbase, hsize, hcount, Nat.shiftLeft_eq, Nat.one_mul, d, w]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩, ?_⟩
  · simp [Data.comap, prepRegionArrayBank, Data.set, ← pow_mul, Nat.mul_comm]
  · intro r hr
    have hne (k : Fin 64) (hk : 32 ≤ k.val) : r ≠ k := by rintro rfl; omega
    simp (disch := exact hne _ (by decide)) only [Data.set, Function.update_of_ne]

private theorem pack_eq_of_cast_eq {W len len' : ℕ} {f : Bits len} {g : Bits len'}
    (hlen : len = len') (h : ∀ i, f i = g (Fin.cast hlen i)) : pack W f = pack W g := by
  subst len'
  exact congrArg (pack W) (funext (by simpa using h))

private theorem prepRegionArrayLocal_execWithin {W n jStar : ℕ} {x : Data 64} {z : Data 32}
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (p : TabulationPair F2 T.labels)
    (h : RegionWorkspace W n jStar) (hn : Fits W n)
    (hdb : Block.HoldsList 3 (pack W db) x.mem)
    (hg : PrepRegionArrayGeometry W x p) (hr : PrepRegionArrayRegisters W n jStar x z) :
    ∃ y, ExecWithin W regionArrayCode z y (prepRegionArraySteps W n jStar - 14) ∧
      PackedTableAt W y (prepRegionArrayBase W n jStar)
        (regionTablesHigh (TwoBuild.summaries T) p (DepirTwo.extendDatabase (TwoBuild.record n) db)
          TwoBuild.bitCode).1 ∧
      (∀ a, ¬(Block.mk (prepRegionArrayBase W n jStar)
        (packedWordCount W ((2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar))).Owns a →
          y.mem a = x.mem a) := by
  have hzlen := hr.databaseLength
  subst n
  let n := z.regs 6
  let d := truncationBlocks (firstTreeStage n) jStar
  let w := lagrangeWidth jStar
  let count := (2 ^ w) ^ d
  let A := prepRegionArrayBase W n jStar
  let B := prepRegionBits n jStar
  have hW : 0 < W := Nat.zero_lt_of_lt h.width_ge
  have hw : 0 < w := by
    have hp := Nat.one_lt_two_pow (n := jStar + 1) (by omega)
    change 0 < 2 ^ (jStar + 1) - 1
    omega
  have hcount : count ≤ B := prepRegion_arrayBits_le n jStar
  have hwords : packedWordCount W count ≤ count := packed_word_count_le hW count
  have hdbEnd : 3 + packedWordCount W n ≤ prepScratchBase W n jStar := by
    change _ ≤ 3 + packedWordCount W n + 1 + packedWordCount W (payloadLength false n jStar)
    omega
  have hfit : Fits W (A + packedWordCount W count) := by
    apply h.workspace_fits.of_le
    change prepScratchBase W n jStar + B + packedWordCount W count ≤ prepScratchBase W n jStar + 6 * B
    omega
  have hgeom : RegionArrayGeometry z p := by
    refine ⟨hr.blocks, hr.terminalWidth, hr.rootWidth, hr.count, ?_, ?_, ?_, ?_⟩
    · rw [hr.sharedMask]
      exact hg.sharedMaskFits
    · simpa only [hr.sharedMask] using hg.sharedMaskBit
    · simpa only [hr.sharedMask, hr.sharedWord, hr.rootWidth] using hg.sharedLetterBit
    · simpa only [hr.mem, hr.geometry, hr.blocks] using hg.terminalPosition
  have hbounds : RegionArrayBounds W z := by
    have hgeometryFit := h.geometry_fits hg.workspace
    have hgeometryEnd := hg.workspace.geometry_end
    have hgeometrySize : Fits W (d * w) := hgeometryFit.of_le (Nat.le_add_left _ _)
    refine ⟨hW, hr.rootWidth.symm ▸ h.rootWidth_le,
      hr.rootWidth.symm ▸ h.rootWidth_le.trans_lt Nat.lt_two_pow_self,
      hr.sharedMask.symm ▸ hg.sharedMaskFits.mono h.rootWidth_le,
      hr.sharedWord.symm ▸ hg.sharedWordFits, ?_, ?_, ?_, hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr.blocks]
      exact hgeometrySize.of_le (Nat.le_mul_of_pos_right _ hw)
    · simpa only [hr.blocks, hr.terminalWidth] using hgeometrySize
    · rw [hr.count]
      exact h.padded_fits.of_le (hcount.trans (prepRegionBits_le_payload n jStar))
    · rw [hr.databaseBase]
      exact h.prep_scratch_fits.of_le hdbEnd
    · simpa only [hr.geometry, hr.blocks, hr.terminalWidth] using hgeometryFit
    · simpa only [hr.output, hr.count] using hfit
    · rw [hr.blocks, hr.terminalWidth, hr.rootWidth]
      intro k hk
      have hν : k / w < d := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hk)
      let ν : Fin d := ⟨k / w, hν⟩
      let u : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
      have hk' : ν.val * w + u.val = k := Nat.div_add_mod' _ _
      rw [← hk', hr.mem, hr.geometry, hg.terminalPosition ν u]
      exact ((T.labels.path p.1).terminalEmbedding ν u).isLt
    · rw [hr.blocks, hr.terminalWidth, hr.geometry, hr.output]
      intro k hk ha
      exact (not_lt_of_ge ha.1) (lt_of_lt_of_le (Nat.add_lt_add_left hk _) hgeometryEnd)
    · rw [hr.output, hr.databaseBase]
      intro k hk ha
      exact (not_lt_of_ge ha.1) ((Nat.add_lt_add_left hk 3).trans_le
        (hdbEnd.trans (Nat.le_add_right _ _)))
  have hzdb : Block.HoldsList (z.regs 0) (pack W db) z.mem := by
    rwa [hr.databaseBase, hr.mem]
  obtain ⟨y, he, hy, hmem, _⟩ := regionArrayCode_execWithin hbounds hzdb
  rw [hr.rootWidth, hr.count, hr.blocks, hr.terminalWidth] at he
  have htable' := pack_eq_of_cast_eq (W := W) hgeom.entryCount
    (regionArrayBits_eq_regionTablesHigh (TwoBuild.summaries T) p
      (T.dataValid.labels_valid.path_valid p.1) hgeom db)
  rw [htable', hr.output] at hy
  refine ⟨y, he.mono ?_, ?_, ?_⟩
  · dsimp only [prepRegionArraySteps]
    omega
  · intro k hk
    rw [List.getD_eq_getElem _ _ hk]
    exact hy.get k hk
  · rw [hr.output, hr.count, hr.mem] at hmem
    exact hmem

/-- Compute the canonical packed array while preserving every lower register and every
memory word outside the array's packed span. -/
theorem prepRegionArrayCode_execWithin {W n jStar : ℕ} {x : Data 64}
    (T : TwoBuild.Truncation (firstTreeStage n) jStar)
    (db : Bits n) (p : TabulationPair F2 T.labels)
    (h : RegionWorkspace W n jStar) (hr : PrepRegisters W n jStar x) (hn : Fits W n)
    (hdb : Block.HoldsList 3 (pack W db) x.mem) (hg : PrepRegionArrayGeometry W x p) :
    ∃ y, ExecWithin W (prepRegionArrayCode jStar) x y (prepRegionArraySteps W n jStar) ∧
      PackedTableAt W y (prepRegionArrayBase W n jStar)
        (regionTablesHigh (TwoBuild.summaries T) p (DepirTwo.extendDatabase (TwoBuild.record n) db)
          TwoBuild.bitCode).1 ∧
      (∀ r : Fin 64, r.val < 32 → y.regs r = x.regs r) ∧
      (∀ a, ¬(Block.mk (prepRegionArrayBase W n jStar)
        (packedWordCount W ((2 ^ lagrangeWidth jStar) ^ truncationBlocks (firstTreeStage n) jStar))).Owns a →
          y.mem a = x.mem a) := by
  obtain ⟨z, hz, hzRegs, hzFrame⟩ := prepRegionArraySetupCode_exec h hr
  obtain ⟨y, he, ⟨hy, hm⟩, hyFrame⟩ := ExecWithin.rename_post prepRegionArrayBank_injective
    (prepRegionArrayLocal_execWithin T db p h hn hdb hg hzRegs)
  refine ⟨y, (hz.within.seq he).mono ?_, hy, ?_, hm⟩
  · dsimp only [prepRegionArraySteps]
    omega
  · intro r hlow
    exact (hyFrame r (fun k hk => by
      have heq := congrArg Fin.val hk
      change 32 + k.val = r.val at heq
      omega)).trans (hzFrame r hlow)

theorem finsetPositionMask_eq_bitCode_setMask {w : ℕ} (s : Finset (Fin w)) :
    finsetPositionMask s = (TwoBuild.bitCode (setMask s)).val := by
  rw [TwoBuild.bitCode_val]
  change finsetPositionMask s = wordOfBits (setMask s)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · let p : Fin w := ⟨i, hi⟩
    rw [test_bit_eq_decide_word_bit (finsetPositionMask s), test_bit_eq_decide_word_bit (wordOfBits _),
      word_bit_word_of_bits, dite_eq_left hi]
    by_cases hm : p ∈ s
    · rw [(finsetPositionMask_bit s p).mpr hm]
      simp [setMask, hm, p, ZMod.val_one]
    · have hn : wordBit (finsetPositionMask s) i ≠ 1 := fun hh => hm ((finsetPositionMask_bit s p).mp hh)
      simp [hn, setMask, hm, p]
  · rw [Nat.testBit_eq_false_of_lt ((finsetPositionMask_fits s).trans_le
        (Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hi))), test_bit_eq_decide_word_bit,
      word_bit_word_of_bits, dite_eq_right hi]
    decide

/-- The numerical path geometry supplies the binary array builder and the terminal
mask words for the factor builder. -/
theorem prepRegionArrayGeometry_of_decoded {W n jStar : ℕ} {x : Data 64}
    (T : TwoBuild.Truncation (firstTreeStage n) jStar) (p : TabulationPair F2 T.labels)
    (hspace : DecodedRegionWorkspace W n jStar (x.regs 23) (x.regs 25))
    (hWordFit : Fits W (x.regs 27))
    (hWord : x.regs 27 = TwoBuild.listCode (sharedWordCode 1 TwoBuild.binaryLetter p))
    (hMask : x.regs 26 = (decodedPathOfTrace (firstTreeStage n - jStar) (T.construction.label p.1).val).sharedMask)
    (hGeometry : Block.HoldsList (x.regs 23)
      ((decodedPathOfTrace (firstTreeStage n - jStar) (T.construction.label p.1).val).geometryWords jStar) x.mem) :
    PrepRegionArrayGeometry W x p ∧
      ∀ ν, x.mem (x.regs 23 + ν.val) = (TwoBuild.bitCode (setMask ((T.labels.path p.1).terminalAnswerSet ν))).val := by
  let path := T.labels.path p.1
  let d := truncationBlocks (firstTreeStage n) jStar
  let w := lagrangeWidth jStar
  obtain ⟨_, hMaskSpec, hGeometrySpec⟩ := decodedPathOfLabel_geometry T.construction T.valid p.1
  have hMask' : x.regs 26 = finsetPositionMask path.sharedPositions := hMask.trans hMaskSpec
  have hw : 0 < w := by
    have hp := Nat.one_lt_two_pow (n := jStar + 1) (by omega)
    change 0 < 2 ^ (jStar + 1) - 1
    omega
  let positions (i : Fin (d * w)) : ℕ :=
    path.terminalEmbedding
      ⟨i.val / w, (Nat.div_lt_iff_lt_mul hw).mpr (by simpa only [Nat.mul_comm w d] using i.isLt)⟩
      ⟨i.val % w, Nat.mod_lt _ hw⟩ |>.val
  have hIndex (ν : Fin d) (u : Fin w) : ν.val * w + u.val < d * w := by
    calc
      _ < (ν.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ d * w := Nat.mul_le_mul_right w ν.isLt
  have hPositions (ν : Fin d) (u : Fin w) :
      positions ⟨ν.val * w + u.val, hIndex ν u⟩ = (path.terminalEmbedding ν u).val := by
    have hν : (ν.val * w + u.val) / w = ν.val := by
      rw [Nat.mul_comm ν.val w, Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt u.isLt, zero_add]
    have hu : (ν.val * w + u.val) % w = u.val := by
      rw [Nat.mul_comm ν.val w, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
    have hν' : (⟨_, (Nat.div_lt_iff_lt_mul hw).mpr (by
        simpa only [Nat.mul_comm w d] using hIndex ν u)⟩ : Fin d) = ν := Fin.ext hν
    have hu' : (⟨_, Nat.mod_lt _ hw⟩ : Fin w) = u := Fin.ext hu
    change (path.terminalEmbedding _ _).val = _
    rw [hν', hu']
  have hFlat : List.ofFn positions =
      (List.ofFn fun ν : Fin d => List.ofFn fun u : Fin w => (path.terminalEmbedding ν u).val).flatten := by
    rw [List.ofFn_mul]
    simp only [hPositions]
  rw [hGeometrySpec, ← hFlat] at hGeometry
  refine ⟨⟨hspace, ?_, hWordFit, ?_, ?_, ?_⟩, ?_⟩
  · rw [hMask']
    exact finsetPositionMask_fits _
  · rw [hMask']
    exact finsetPositionMask_bit _
  · intro a
    rw [hMask', hWord, shared_pair_word_eq,
      depositMask_wordBit_finset path.sharedPositions (finsetPositionMask_bit _) a,
      show (TwoBuild.wordCode TwoBuild.binaryLetter path.sharedPositions p.2).val =
        wordOfBits (fun i => p.2 (path.sharedPositions.orderIsoOfFin rfl i)) from TwoBuild.wordCode_val _ _ _,
      word_bit_word_of_bits, dite_eq_left ((path.sharedPositions.orderIsoOfFin rfl).symm a).isLt]
    let e := path.sharedPositions.orderIsoOfFin (k := path.sharedPositions.card) rfl
    change (p.2 (e (e.symm a))).val = (p.2 a).val
    rw [e.apply_symm_apply]
  · intro ν u
    have hi := hIndex ν u
    have hh := hGeometry.get (d + (ν.val * w + u.val)) (by
      simp only [List.length_append, List.length_ofFn]
      omega)
    rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)] at hh
    simp only [List.getElem_ofFn, List.length_ofFn] at hh
    change x.mem (x.regs 23 + (d + (ν.val * w + u.val))) =
      positions ⟨d + (ν.val * w + u.val) - d, by omega⟩ at hh
    have he : positions ⟨d + (ν.val * w + u.val) - d, by omega⟩ =
        positions ⟨ν.val * w + u.val, hi⟩ :=
      congrArg positions (Fin.ext (Nat.add_sub_cancel_left d (ν.val * w + u.val)))
    simpa only [← Nat.add_assoc] using hh.trans (he.trans (hPositions ν u))
  · intro ν
    have hh := hGeometry.get ν.val (by
      simp only [List.length_append, List.length_ofFn]
      exact ν.isLt.trans_le (Nat.le_add_right _ _))
    rw [List.getElem_append_left (by simpa only [List.length_ofFn] using ν.isLt), List.getElem_ofFn,
      finsetPositionMask_eq_bitCode_setMask] at hh
    exact hh

end DesignPIR.Lib.TwoServers
