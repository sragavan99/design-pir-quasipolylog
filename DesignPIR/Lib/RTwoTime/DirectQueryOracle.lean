import DesignPIR.Lib.TwoServers.QueryOracle
import DesignPIR.Lib.RAddr.WideAnswerCoordinate
import DesignPIR.Lib.RAddr.WideLoweringStores
import DesignPIR.Lib.RAddr.WideSharedCode
import DesignPIR.Lib.RTwoTime.DirectEntryInterpreter

/-! Read a capped root query entry whose record and mask each occupy two words. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM Finset RamKit RAddr TwoServers SummariesAlt

open private entry_mask_positions from DesignPIR.Lib.TwoServers.QueryOracle
open private word_bit_full_mask from DesignPIR.Lib.TwoServers.SharedCode

private def directQuerySharedBank : Fin 21 → Fin 32 :=
  ![0, 8, 9, 2, 6, 3, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

private def directQueryRankBank : Fin 24 → Fin 32 :=
  ![0, 1, 2, 12, 10, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

private def directQueryFullMask : Code Basis.standard 32 :=
  .seq (.op (.width 8)) <|
  .seq (.op (.const 9 1)) <|
  .seq (.op (.bin .sub 8 8 9)) <|
  .seq (.op (.bin .shiftLeft 8 9 8)) <|
  .seq (.op (.bin .sub 9 8 9)) <|
  .seq (.op (.bin .add 8 8 9)) (.op (.copy 9 8))

private def directQueryRankSetup : Code Basis.standard 32 :=
  .op (.copy 25 6)

private def directQueryRead : Code Basis.standard 32 :=
  readBitCode 5 4 10 8 9 11

/-- The logical width, cap, low mask, low record and packed-query base are in r0–r4.
The high mask and record are in r6 and r7. The stage word is returned in r5. -/
def directQueryOracleCode : Code Basis.standard 32 :=
  .seq directQueryFullMask <|
  .seq (wideSharedCode.rename directQuerySharedBank) <|
  .branch (.lt 1 15) (.op (.const 5 0))
    (.seq directQueryRankSetup (.seq (wideAnswerCoordinateCode.rename directQueryRankBank) directQueryRead))

/-- The time does not depend on the physical word width. -/
def directQueryOracleCost (w k : ℕ) : ℕ :=
  35 * w + wideAnswerCoordinateSteps w k + 29

private theorem direct_query_full_mask_exec {W : ℕ} (x : Data 32) (hW : 0 < W) :
    ∃ y, ExecWithin W directQueryFullMask x y 7 ∧
      y.regs 8 = 2 ^ W - 1 ∧ y.regs 9 = 2 ^ W - 1 ∧ y.mem = x.mem := by
  let top := 2 ^ (W - 1)
  have h1 : Fits W 1 := fits_one hW.ne'
  have hpred : Fits W (W - 1) := (fits_self W).of_le (Nat.sub_le _ _)
  have ht : Fits W top := Nat.pow_lt_pow_right (by decide) (by omega)
  have ht' : Fits W (top - 1) := ht.of_le (Nat.sub_le _ _)
  have hmask : Fits W (2 ^ W - 1) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hshift : 1 <<< (W - 1) = top := by rw [Nat.shiftLeft_eq, one_mul]
  have he : top + (top - 1) = 2 ^ W - 1 := by
    have ht0 : 0 < top := Nat.two_pow_pos _
    have hp : 2 ^ W = top * 2 := by
      change 2 ^ W = 2 ^ (W - 1) * 2
      rw [← pow_succ, Nat.sub_add_cancel hW]
    omega
  let y := (x.set 8 (2 ^ W - 1)).set 9 (2 ^ W - 1)
  refine ⟨y, ?_, rfl, rfl, rfl⟩
  unfold directQueryFullMask
  wram_exec [h1, hpred, ht, ht', hmask, hshift, he]
  ext r
  · fin_cases r <;> rfl
  · rfl

private theorem projected_full_two_word {W w answer gamma : ℕ} (hw : w ≤ 2 * W) :
    projectedSharedWord (twoWordValue W (2 ^ W - 1) (2 ^ W - 1)) answer gamma w =
      projectedSharedWord (2 ^ w - 1) answer gamma w := by
  let mask := twoWordValue W (2 ^ W - 1) (2 ^ W - 1)
  have hmask : Fits W (2 ^ W - 1) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hbits (i : ℕ) (hi : i < w) : wordBit mask i = wordBit (2 ^ w - 1) i := by
    rw [word_bit_full_mask hi]
    change wordBit (twoWordValue W (2 ^ W - 1) (2 ^ W - 1)) i = 1
    rw [twoWordValue_wordBit hmask]
    split
    · exact word_bit_full_mask (by assumption)
    · exact word_bit_full_mask (by omega)
  have hprefix (i : ℕ) (hi : i ≤ w) :
      sharedPrefixCount mask i = sharedPrefixCount (2 ^ w - 1) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [sharedPrefixCount, sharedPrefixCount, ih (by omega), hbits i (by omega)]
  suffices ∀ i ≤ w, projectedSharedWord mask answer gamma i =
      projectedSharedWord (2 ^ w - 1) answer gamma i from this w le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [projectedSharedWord, projectedSharedWord, ih (by omega)]
    simp only [sharedDigit, hprefix i (by omega), hbits i (by omega)]

private theorem direct_query_projected_fits {W w k : ℕ} {u : Finset (Fin w)}
    (hu : u.card ≤ k) (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k))
    (z : Bits w) : Fits W (TwoBuild.wordCode TwoBuild.binaryLetter u (fun p => z p)).val := by
  have hu' : u.card ≤ w := by simpa using Finset.card_le_univ u
  have hscale : 2 ^ u.card ≤ TwoClient.tableLength w k := by
    apply (Nat.le_mul_of_pos_left _ (Nat.choose_pos hu')).trans
    exact single_le_sum (f := fun i => w.choose i * 2 ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hu))
  exact hfit.of_le ((Fin.isLt _).le.trans (hscale.trans (Nat.le_mul_of_pos_left _ (by omega))))

set_option maxHeartbeats 800000 in
/-- The two-word oracle reads the frozen query coordinate from the caller's packed query. -/
theorem direct_query_oracle_code_execBounded {W L J : ℕ} (x : Data 32)
    (u : Finset (Fin (lagrangeWidth J)))
    (z : Bits (lagrangeWidth J)) (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hw : x.regs 0 = lagrangeWidth J) (hk : x.regs 1 = lagrangeQueryCap J)
    (hmask : twoWordValue W (x.regs 2) (x.regs 6) = entryMask u)
    (hz : twoWordValue W (x.regs 3) (x.regs 7) = (TwoBuild.bitCode z).val)
    (hW : 0 < W) (hwidth : lagrangeWidth J ≤ 2 * W)
    (hmaskLow : Fits W (x.regs 2)) (hmaskHigh : Fits W (x.regs 6))
    (hzLow : Fits W (x.regs 3)) (hzHigh : Fits W (x.regs 7))
    (hcapFit : Fits W (lagrangeQueryCap J))
    (htableFit : Fits W (2 * (lagrangeWidth J + 1) *
      TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J)))
    (hpack : Block.HoldsList (x.regs 4) (WordRAM.pack W q) x.mem)
    (haddress : Fits W (x.regs 4 + (WordRAM.pack W q).length))
    (hbelow : x.regs 4 + (WordRAM.pack W q).length ≤ L) :
    ∃ y, ExecBounded W L directQueryOracleCode x y
        (directQueryOracleCost (lagrangeWidth J) (lagrangeQueryCap J)) ∧
      y.regs 5 = stageWord J (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z) u) ∧
      y.mem = x.mem ∧ (∀ i : Fin 32, i.val < 8 → i ≠ 5 → y.regs i = x.regs i) ∧ y.regs 31 = x.regs 31 := by
  let w := lagrangeWidth J
  let k := lagrangeQueryCap J
  let allBits := 2 ^ W - 1
  have htablePos : 1 ≤ TwoClient.tableLength w k := by
    have h := TwoClient.table_length_mono w (Nat.zero_le k)
    simpa [TwoClient.tableLength] using h
  have hwFit : Fits W w := htableFit.of_le
    ((show w ≤ 2 * (w + 1) by omega).trans (Nat.le_mul_of_pos_right _ htablePos))
  have hfullFit : Fits W allBits := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hmaskBits : IsPositionMask (twoWordValue W (x.regs 2) (x.regs 6)) u :=
    hmask ▸ entry_mask_positions u
  obtain ⟨a, ha, ha8, ha9, ham⟩ := direct_query_full_mask_exec x hW
  have haB : ExecBounded W L directQueryFullMask x a 7 :=
    ExecBounded.of_execWithin_regOnly (by decide) ha
  have ha0 : a.regs 0 = w := (ha.regs_eq (by decide)).trans hw
  have ha2 : a.regs 2 = x.regs 2 := ha.regs_eq (by decide)
  have ha3 : a.regs 3 = x.regs 3 := ha.regs_eq (by decide)
  have ha6 : a.regs 6 = x.regs 6 := ha.regs_eq (by decide)
  have ha7 : a.regs 7 = x.regs 7 := ha.regs_eq (by decide)
  have hinput : ∀ r : Fin 21, r.val < 7 → Fits W ((a.comap directQuerySharedBank).regs r) := by
    intro r hr
    fin_cases r
    · exact ha0.symm ▸ hwFit
    · exact ha8.symm ▸ hfullFit
    · exact ha9.symm ▸ hfullFit
    · exact ha2.symm ▸ hmaskLow
    · exact ha6.symm ▸ hmaskHigh
    · exact ha3.symm ▸ hzLow
    · exact ha7.symm ▸ hzHigh
    all_goals contradiction
  obtain ⟨b, hb, ⟨_, hproj, _, hcount, _, _, hbLo, hbHi, _, hbm⟩, _⟩ :=
    ExecWithin.rename_post (by decide : Function.Injective directQuerySharedBank)
      (wideSharedCode_exec (a.comap directQuerySharedBank) hW
        (show a.regs 0 ≤ 2 * W by rwa [ha0]) hinput)
  have hb' : ExecWithin W (wideSharedCode.rename directQuerySharedBank) a b (35 * w + 11) := by
    change ExecWithin W (wideSharedCode.rename directQuerySharedBank) a b (35 * a.regs 0 + 11) at hb
    rwa [ha0] at hb
  have hbB : ExecBounded W L (wideSharedCode.rename directQuerySharedBank) a b (35 * w + 11) :=
    ExecBounded.of_execWithin_regOnly (by decide) hb'
  have hb0 : b.regs 0 = w := (hb'.regs_eq (by decide)).trans ha0
  have hb1 : b.regs 1 = k := (hb'.regs_eq (by decide)).trans ((ha.regs_eq (by decide)).trans hk)
  have hb2 : b.regs 2 = x.regs 2 := (hb'.regs_eq (by decide)).trans ha2
  have hb6 : b.regs 6 = x.regs 6 := (hb'.regs_eq (by decide)).trans ha6
  have hb4 : b.regs 4 = x.regs 4 := (hb'.regs_eq (by decide)).trans (ha.regs_eq (by decide))
  have hbcount : b.regs 15 = u.card := by
    change b.regs 15 = sharedPrefixCount (twoWordValue W (a.regs 2) (a.regs 6)) (a.regs 0) at hcount
    rw [hcount, ha2, ha6, ha0]
    exact shared_prefix_count_eq_card_of_mask hmaskBits
  have hbproj : twoWordValue W (b.regs 12) (b.regs 13) =
      (TwoBuild.wordCode TwoBuild.binaryLetter u (fun p => z p)).val := by
    change twoWordValue W (b.regs 12) (b.regs 13) =
      projectedSharedWord (twoWordValue W (a.regs 8) (a.regs 9))
        (twoWordValue W (a.regs 2) (a.regs 6)) (twoWordValue W (a.regs 3) (a.regs 7)) (a.regs 0) at hproj
    rw [hproj, ha8, ha9, ha2, ha6, ha3, ha7, ha0, hz, projected_full_two_word hwidth]
    exact projected_shared_word_of_ambient_word hmaskBits z
  have hbranch : ∃ y, ExecBounded W L
      (.branch (.lt 1 15) (.op (.const 5 0))
        (.seq directQueryRankSetup (.seq (wideAnswerCoordinateCode.rename directQueryRankBank) directQueryRead)))
      b y (wideAnswerCoordinateSteps w k + 11) ∧
      y.regs 5 = stageWord J (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z) u) ∧
      y.mem = x.mem := by
    by_cases hu : u.card ≤ k
    · have hn : ¬ (Cond.lt 1 15).Holds b := by
        rw [Cond.holds_lt, hb1, hbcount]
        exact Nat.not_lt_of_ge hu
      have hu' : u ∈ lagrangeQueryDictionary J := mem_filter.mpr ⟨mem_univ _, hu⟩
      let c : TwoBuild.QueryCoord J := ⟨⟨u, hu'⟩, fun p => z p⟩
      let idx := TwoBuild.queryCoord J c
      have hprojFit := direct_query_projected_fits hu htableFit z
      have hb12 : b.regs 12 = (TwoBuild.wordCode TwoBuild.binaryLetter u (fun p => z p)).val := by
        have h := congrArg (· % 2 ^ W) hbproj
        rwa [twoWordValue_low (show Fits W (b.regs 12) from hbLo), Nat.mod_eq_of_lt hprojFit] at h
      let d := b.set 25 (b.regs 6)
      have hd : ExecWithin W directQueryRankSetup b d 1 := ExecWithin.copy
      have hdB : ExecBounded W L directQueryRankSetup b d 1 := ExecBounded.copy
      have hcoord := wide_answer_coordinate_code_exec (d.comap directQueryRankBank) c
        (w := w) (k := k) hb0 hb1 hb12 (fun p => by
          change wordBit (twoWordValue W (b.regs 2) (b.regs 6)) p.val = _
          rw [hb2, hb6]
          exact hmaskBits p) hcapFit (hb2.symm ▸ hmaskLow) (hb6.symm ▸ hmaskHigh) htableFit hW
      obtain ⟨e, he, ⟨heidx, hem, _, _, _, _⟩, _⟩ :=
        ExecWithin.rename_post (by decide : Function.Injective directQueryRankBank) hcoord
      have heB := ExecBounded.of_execWithin_regOnly (L := L)
        (show IsRegOnlyCode (wideAnswerCoordinateCode.rename directQueryRankBank) from by decide) he
      have he10 : e.regs 10 = idx.val := heidx
      have he4 : e.regs 4 = x.regs 4 :=
        (he.regs_eq (by decide)).trans ((hd.regs_eq (by decide)).trans hb4)
      have hemx : e.mem = x.mem := hem.trans (hbm.trans ham)
      have hifit : Fits W idx.val := htableFit.of_le (by
        have hi := idx.isLt
        change idx.val < Fintype.card (TableCoordinate F2 (cappedDictionary (X := Fin w) k)) at hi
        rw [TwoClient.card_table_coordinate] at hi
        exact hi.le.trans (Nat.le_mul_of_pos_left _ (by omega)))
      have hpack' : Block.HoldsList (e.regs 4) (WordRAM.pack W q) e.mem := by rwa [he4, hemx]
      have hbIndex := div_lt_pack_length hW q idx
      have haddr' : Fits W (e.regs 4 + idx.val / W) := by
        rw [he4]
        exact haddress.of_le (Nat.add_le_add_left hbIndex.le _)
      have heLower : e.regs 4 + idx.val / W < L := by
        rw [he4]
        exact (Nat.add_lt_add_left hbIndex _).trans_le hbelow
      obtain ⟨y, hy, hybit, _, _, hym, _⟩ := read_bit_code_execBounded_of_pack
        (x := e) (dst := 5) (base := 4) (index := 10) (width := 8) (addr := 9) (offset := 11)
        (by decide) hW idx he10 hifit hpack' haddr' heLower
      refine ⟨y, ?_, ?_, hym.trans hemx⟩
      · exact (ExecBounded.branch_neg hn (hdB.seq (heB.seq hy))).mono (by omega)
      · unfold EntryVector.ofBinary
        rw [stage_word_algebra_map_bit, tableRead, dite_eq_left hu']
        exact hybit
    · have hp : (Cond.lt 1 15).Holds b := by
        rw [Cond.holds_lt, hb1, hbcount]
        exact Nat.lt_of_not_ge hu
      have hu' : u ∉ lagrangeQueryDictionary J := fun h => hu (mem_filter.mp h).2
      have hc : ExecBounded (B := Basis.standard) W L (.op (.const 5 0)) b (b.set 5 0) 1 :=
        ExecBounded.const (fits_zero W)
      refine ⟨b.set 5 0, (ExecBounded.branch_pos hp hc).mono (by omega), ?_, hbm.trans ham⟩
      unfold EntryVector.ofBinary
      rw [tableRead, dite_eq_right hu', map_zero, stage_word_zero]
      rfl
  obtain ⟨y, hy, hyval, hym⟩ := hbranch
  have hrun : ExecBounded W L directQueryOracleCode x y (directQueryOracleCost w k) :=
    (haB.seq (hbB.seq hy)).mono (by unfold directQueryOracleCost; omega)
  refine ⟨y, hrun, hyval, hym, ?_, hrun.regs_eq (by decide)⟩
  intro i hi h5
  fin_cases i <;> first | exact hrun.regs_eq (by decide) | contradiction

/-- The wide query projection, ranking, and packed read fit a uniform stage bound. -/
theorem directQueryOracleCost_le_stage_pow {J : ℕ} (hJ : 1 ≤ J) :
    directQueryOracleCost (lagrangeWidth J) (lagrangeQueryCap J) ≤ 2 ^ (3 * J + 8) := by
  let p := 2 ^ J
  let w := lagrangeWidth J
  let k := lagrangeQueryCap J
  have hp : 1 ≤ p := Nat.one_le_two_pow
  have hJp : J ≤ p := Nat.lt_two_pow_self.le
  have hJ2 : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
  have hw : w ≤ 2 * p := by
    unfold w lagrangeWidth
    rw [pow_succ]
    dsimp [p]
    omega
  have hk : k ≤ 2 * (p * p) := by
    have hc := Nat.choose_le_pow J 2
    have hpow : J ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hJp _
    unfold k lagrangeQueryCap
    simp only [pow_two] at hc hpow hJ2
    omega
  have hp2 := Nat.mul_le_mul_left p hp
  have hscan := Nat.mul_le_mul hw (show 6 * k + 53 ≤ 65 * (p * p) by omega)
  have htail : 9 * k + 53 ≤ 71 * (p * p) := by omega
  have hp3 := Nat.mul_le_mul_left (p * p) hp
  have hpow : (2 : ℕ) ^ (3 * J + 8) = p ^ 3 * 256 := by
    rw [show 3 * J + 8 = J * 3 + 8 by omega,
      pow_add (2 : ℕ) (J * 3) 8, pow_mul (2 : ℕ) J 3]
    rfl
  rw [hpow]
  change directQueryOracleCost w k ≤ p ^ 3 * 256
  unfold directQueryOracleCost wideAnswerCoordinateSteps
  calc
    35 * w + (w * (6 * k + 18) + 9 * k + 24) + 29 =
        w * (6 * k + 53) + (9 * k + 53) := by ring
    _ ≤ (2 * p) * (65 * (p * p)) + 71 * (p * p) := Nat.add_le_add hscan htail
    _ ≤ p ^ 3 * 256 := by nlinarith

/-- The two mask words supplied by the interpreter and the oracle's result register. -/
def directQueryOracleSlots : DirectEntryOracleRegs 32 := ⟨2, 6, 5⟩

/-- The packed query and the two-word root record stay available across entry calls. -/
structure DirectQueryOracleState (W J base saved : ℕ) (z : Bits (lagrangeWidth J))
    (q : Bits (Fintype.card (TwoBuild.QueryCoord J))) (x : Data 32) : Prop where
  width : x.regs 0 = lagrangeWidth J
  cap : x.regs 1 = lagrangeQueryCap J
  recordWord : twoWordValue W (x.regs 3) (x.regs 7) = (TwoBuild.bitCode z).val
  recordLowFits : Fits W (x.regs 3)
  recordHighFits : Fits W (x.regs 7)
  queryBase : x.regs 4 = base
  packed : Block.HoldsList base (WordRAM.pack W q) x.mem
  caller : x.regs 31 = saved

/-- The oracle fits the interpreter's address frontier and its state survives stack writes
in an interval disjoint from the packed query. -/
theorem direct_query_oracle_specBounded
    {W L J cap base saved oracleBase oracleWords stack stackWords : ℕ}
    (z : Bits (lagrangeWidth J)) (q : Bits (Fintype.card (TwoBuild.QueryCoord J)))
    (hW : 0 < W) (hwidth : lagrangeWidth J ≤ 2 * W)
    (hcapFit : Fits W (lagrangeQueryCap J))
    (htableFit : Fits W (2 * (lagrangeWidth J + 1) *
      TwoClient.tableLength (lagrangeWidth J) (lagrangeQueryCap J)))
    (haddress : Fits W (base + (WordRAM.pack W q).length))
    (hbelow : base + (WordRAM.pack W q).length ≤ L)
    (hsep : Tables.DisjointWords base (WordRAM.pack W q).length stack stackWords) :
    DirectEntryOracleSpecBounded W L cap (directQueryOracleCost (lagrangeWidth J) (lagrangeQueryCap J))
      oracleBase oracleWords stack stackWords directQueryOracleCode directQueryOracleSlots
      (EntryVector.ofBinary (tableRead (fun c => q (TwoBuild.queryCoord J c)) z))
      (DirectQueryOracleState W J base saved z q) := by
  constructor
  · intro x u hx _
    let a := (x.set 2 (entryMask u % 2 ^ W)).set 6 (entryMask u / 2 ^ W)
    have ha4 : a.regs 4 = base := hx.queryBase
    have hp : Block.HoldsList (a.regs 4) (WordRAM.pack W q) a.mem := by
      rw [ha4]
      exact hx.packed
    have hmaskHi : Fits W (a.regs 6) := by
      change entryMask u / 2 ^ W < 2 ^ W
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).2
      rw [← pow_add, ← two_mul]
      exact entry_mask_fits hwidth u
    obtain ⟨y, hy, hv, hm, hregs, h31⟩ :=
      direct_query_oracle_code_execBounded (L := L) (x := a) u z q hx.width hx.cap
        (twoWordValue_split W (entryMask u)) hx.recordWord hW hwidth
        (Nat.mod_lt _ (Nat.two_pow_pos W)) hmaskHi hx.recordLowFits hx.recordHighFits
        hcapFit htableFit hp (by rwa [ha4]) (by rwa [ha4])
    have hy3 : y.regs 3 = x.regs 3 := hregs 3 (by decide) (by decide)
    have hy7 : y.regs 7 = x.regs 7 := hregs 7 (by decide) (by decide)
    refine ⟨y, hy, hv, ⟨?_, ?_, ?_, hy3.symm ▸ hx.recordLowFits, hy7.symm ▸ hx.recordHighFits,
      ?_, ?_, h31.trans hx.caller⟩, fun p _ => congrFun hm p⟩
    · exact (hregs 0 (by decide) (by decide)).trans hx.width
    · exact (hregs 1 (by decide) (by decide)).trans hx.cap
    · rw [hy3, hy7]
      exact hx.recordWord
    · exact (hregs 4 (by decide) (by decide)).trans hx.queryBase
    · rw [hm]
      exact hx.packed
  · intro x p v hx hstart hend _
    refine ⟨hx.width, hx.cap, hx.recordWord, hx.recordLowFits, hx.recordHighFits,
      hx.queryBase, hx.packed.frame ?_, hx.caller⟩
    intro a ha henda
    apply Data.write_mem_of_ne
    unfold Tables.DisjointWords at hsep
    omega

end DesignPIR.Lib.RTwoTime
